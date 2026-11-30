import PNP.LightLinearLogicConfluence

/-!
# Light Linear Logic (`LLL2`): Contraction-Rank-Independent Bound & `ELL2` Exponential Separation

This module establishes the quantitative normalization and separation theorems for Second-Order
Intuitionistic Light Linear / Light Affine Logic (`LLL2` / `ILAL2`):
1. **Contraction-rank-independent polynomial normalization (`lll_poly_normalization_bound`)**:
   Following Girard (1998) and Asperti–Roversi (2002) (alongside structural linear-substitution
   conventions informed by Olivier Laurent's Coq `Yalla` and Yves Lafont's 2004 soft/light
   geometry), every well-typed `LLL2` term `t` of AST size `S = termSize t` and box depth
   `d = boxDepth t` reduces to its unique normal form in at most `(2 * S) ^ (2 ^ (d + 1))`
   `LLLStep` reductions, completely independent of contraction rank.
2. **Multi-premise `!` separation (`lll_cannot_type_twoPremiseBang` vs. `ELL2`)**:
   We prove that `LLL2` cannot inhabit the two-premise `!`-promotion combinator
   `∀ α. !α ⊸ !α ⊸ !(α ⊗ α)` (or its tensor-pair variant), whereas minimal Second-Order
   Elementary Linear Logic `ELL2` (with multi-premise `ellBang`) types it at box depth `1` and
   generates families of size `O(n)` and depth `1` requiring at least `2 ^ n` reductions and
   producing normal forms of size at least `2 ^ n`.
-/

namespace PNP.LightLinearLogic

set_option autoImplicit false

/-! ## Section 1: Depth-0 Reductions (`Step0`) and `Step0a` Phase -/

section DepthZeroPhases

mutual
  /-- Unified depth-`0` reduction relation parameterized by phase flags `(hasA, hasB)`:
  * `hasA = true` enables multiplicative/additive/quantifier beta rules and eliminator commutations.
  * `hasB = true` enables `betaContract0` and `betaContract1`.
  * Weakening/box-box reductions and `weaken`/`contract` commutations are enabled whenever
    `hasA = true ∨ hasB = true` (which always holds for `Step0a`, `Step0b`, and `StepAt0`). -/
  inductive Step0 (hasA hasB : Bool) : LLLTerm → LLLTerm → Prop where
    | betaUnit (b : LLLTerm) : hasA = true → Step0 hasA hasB (.letUnit .unitVal b) b
    | betaLolli (ty : LLLTy) (b a : LLLTerm) :
        hasA = true → occCount 0 b ≤ 1 → Step0 hasA hasB (.app (.lam ty b) a) (substTop a b)
    | betaTensor (a b u : LLLTerm) :
        hasA = true → occCount 0 u ≤ 1 → occCount 1 u ≤ 1 →
        Step0 hasA hasB (.letPair (.pair a b) u) (substPair a b u)
    | betaOplusL (env : List LLLTerm) (ty : LLLTy) (v u₁ u₂ : LLLTerm) :
        hasA = true → occCount 0 u₁ ≤ 1 →
        (∀ i, i < env.length → occCount (i + 1) u₁ ≤ 1) →
        closedAt (env.length + 1) u₁ = true →
        Step0 hasA hasB (.caseSum env (.inl ty v) u₁ u₂) (substPrefix (v :: env) u₁)
    | betaOplusR (env : List LLLTerm) (ty : LLLTy) (v u₁ u₂ : LLLTerm) :
        hasA = true → occCount 0 u₂ ≤ 1 →
        (∀ i, i < env.length → occCount (i + 1) u₂ ≤ 1) →
        closedAt (env.length + 1) u₂ = true →
        Step0 hasA hasB (.caseSum env (.inr ty v) u₁ u₂) (substPrefix (v :: env) u₂)
    | betaForall (b : LLLTerm) (ty : LLLTy) :
        hasA = true → Step0 hasA hasB (.tApp (.tLam b) ty) (tySubstTermTop b ty)
    | betaWeaken0 (b₀ u : LLLTerm) :
        Step0 hasA hasB (.weakenBang (.lightProm none b₀) u) u
    | betaWeaken1 (s b₀ u : LLLTerm) :
        Step0 hasA hasB (.weakenBang (.lightProm (some s) b₀) u) (.weakenBang s u)
    | betaContract0 (b₀ u : LLLTerm) :
        hasB = true → occCount 0 u ≤ 1 → occCount 1 u ≤ 1 → closedAt 0 b₀ = true →
        Step0 hasA hasB (.contractBang (.lightProm none b₀) u)
          (substPair (.lightProm none b₀) (.lightProm none b₀) u)
    | betaContract1 (s b₀ u : LLLTerm) :
        hasB = true → occCount 0 u ≤ 1 → occCount 1 u ≤ 1 →
        occCount 0 b₀ ≤ 1 → closedAt 1 b₀ = true →
        Step0 hasA hasB (.contractBang (.lightProm (some s) b₀) u)
          (.contractBang s
            (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u))
    | betaLightLight0 (b₀ b : LLLTerm) :
        occCount 0 b ≤ 1 → closedAt 1 b = true → closedAt 0 b₀ = true →
        Step0 hasA hasB (.lightProm (some (.lightProm none b₀)) b) (.lightProm none (substTop b₀ b))
    | betaLightLight1 (s b₀ b : LLLTerm) :
        occCount 0 b ≤ 1 → closedAt 1 b = true → occCount 0 b₀ ≤ 1 → closedAt 1 b₀ = true →
        Step0 hasA hasB (.lightProm (some (.lightProm (some s) b₀)) b) (.lightProm (some s) (substTop b₀ b))
    | betaParaLight0 (vs₁ vs₂ : List LLLTerm) (b₀ b : LLLTerm) :
        occCount vs₁.length b ≤ 1 → closedAt 0 b₀ = true →
        Step0 hasA hasB (.paraProm (vs₁ ++ [.lightProm none b₀] ++ vs₂) b)
          (.paraProm (vs₁ ++ vs₂) (substSplice vs₁.length 0 b₀ b))
    | betaParaLight1 (vs₁ vs₂ : List LLLTerm) (s b₀ b : LLLTerm) :
        occCount vs₁.length b ≤ 1 → occCount 0 b₀ ≤ 1 → closedAt 1 b₀ = true →
        Step0 hasA hasB (.paraProm (vs₁ ++ [.lightProm (some s) b₀] ++ vs₂) b)
          (.paraProm (vs₁ ++ [s] ++ vs₂) (substSplice vs₁.length 1 b₀ b))
    | betaParaPara (vs₁ vs₂ innerArgs : List LLLTerm) (b₀ b : LLLTerm) :
        occCount vs₁.length b ≤ 1 →
        (∀ i, i < innerArgs.length → occCount i b₀ ≤ 1) →
        closedAt innerArgs.length b₀ = true →
        Step0 hasA hasB (.paraProm (vs₁ ++ [.paraProm innerArgs b₀] ++ vs₂) b)
          (.paraProm (vs₁ ++ innerArgs ++ vs₂) (substSplice vs₁.length innerArgs.length b₀ b))
    | commLetUnitWeak (s a b : LLLTerm) :
        hasA = true → Step0 hasA hasB (.letUnit (.weakenBang s a) b) (.weakenBang s (.letUnit a b))
    | commLetUnitCont (s a b : LLLTerm) :
        hasA = true →
        Step0 hasA hasB (.letUnit (.contractBang s a) b)
          (.contractBang s (.letUnit a (rename (fun x => x + 2) b)))
    | commAppWeak (s f a : LLLTerm) :
        hasA = true → Step0 hasA hasB (.app (.weakenBang s f) a) (.weakenBang s (.app f a))
    | commAppCont (s f a : LLLTerm) :
        hasA = true →
        Step0 hasA hasB (.app (.contractBang s f) a)
          (.contractBang s (.app f (rename (fun x => x + 2) a)))
    | commLetPairWeak (s p b : LLLTerm) :
        hasA = true → Step0 hasA hasB (.letPair (.weakenBang s p) b) (.weakenBang s (.letPair p b))
    | commLetPairCont (s p b : LLLTerm) :
        hasA = true →
        Step0 hasA hasB (.letPair (.contractBang s p) b)
          (.contractBang s (.letPair p (rename (liftRen 2 (fun x => x + 2)) b)))
    | commCaseSumWeak (env : List LLLTerm) (s scrut u₁ u₂ : LLLTerm) :
        hasA = true →
        Step0 hasA hasB (.caseSum env (.weakenBang s scrut) u₁ u₂)
          (.weakenBang s (.caseSum env scrut u₁ u₂))
    | commCaseSumCont (env : List LLLTerm) (s scrut u₁ u₂ : LLLTerm) :
        hasA = true →
        Step0 hasA hasB (.caseSum env (.contractBang s scrut) u₁ u₂)
          (.contractBang s (.caseSum (renameList (fun x => x + 2) env) scrut u₁ u₂))
    | commTAppWeak (s f : LLLTerm) (ty : LLLTy) :
        hasA = true → Step0 hasA hasB (.tApp (.weakenBang s f) ty) (.weakenBang s (.tApp f ty))
    | commTAppCont (s f : LLLTerm) (ty : LLLTy) :
        hasA = true → Step0 hasA hasB (.tApp (.contractBang s f) ty) (.contractBang s (.tApp f ty))
    | commWeakWeak (s s₁ u : LLLTerm) :
        Step0 hasA hasB (.weakenBang (.weakenBang s s₁) u) (.weakenBang s (.weakenBang s₁ u))
    | commWeakCont (s s₁ u : LLLTerm) :
        Step0 hasA hasB (.weakenBang (.contractBang s s₁) u)
          (.contractBang s (.weakenBang s₁ (rename (fun x => x + 2) u)))
    | commContWeak (s s₁ u : LLLTerm) :
        Step0 hasA hasB (.contractBang (.weakenBang s s₁) u) (.weakenBang s (.contractBang s₁ u))
    | commContCont (s s₁ u : LLLTerm) :
        Step0 hasA hasB (.contractBang (.contractBang s s₁) u)
          (.contractBang s (.contractBang s₁ (rename (liftRen 2 (fun x => x + 2)) u)))
    | stepLetUnitL {s s' b : LLLTerm} : Step0 hasA hasB s s' → Step0 hasA hasB (.letUnit s b) (.letUnit s' b)
    | stepLetUnitR {s b b' : LLLTerm} : Step0 hasA hasB b b' → Step0 hasA hasB (.letUnit s b) (.letUnit s b')
    | stepLam {ty : LLLTy} {b b' : LLLTerm} : Step0 hasA hasB b b' → Step0 hasA hasB (.lam ty b) (.lam ty b')
    | stepAppL {f f' a : LLLTerm} : Step0 hasA hasB f f' → Step0 hasA hasB (.app f a) (.app f' a)
    | stepAppR {f a a' : LLLTerm} : Step0 hasA hasB a a' → Step0 hasA hasB (.app f a) (.app f a')
    | stepPairL {a a' b : LLLTerm} : Step0 hasA hasB a a' → Step0 hasA hasB (.pair a b) (.pair a' b)
    | stepPairR {a b b' : LLLTerm} : Step0 hasA hasB b b' → Step0 hasA hasB (.pair a b) (.pair a b')
    | stepLetPairL {s s' b : LLLTerm} : Step0 hasA hasB s s' → Step0 hasA hasB (.letPair s b) (.letPair s' b)
    | stepLetPairR {s b b' : LLLTerm} : Step0 hasA hasB b b' → Step0 hasA hasB (.letPair s b) (.letPair s b')
    | stepInl {ty : LLLTy} {v v' : LLLTerm} : Step0 hasA hasB v v' → Step0 hasA hasB (.inl ty v) (.inl ty v')
    | stepInr {ty : LLLTy} {v v' : LLLTerm} : Step0 hasA hasB v v' → Step0 hasA hasB (.inr ty v) (.inr ty v')
    | stepCaseEnv {env env' : List LLLTerm} {s u₁ u₂ : LLLTerm} :
        Step0List hasA hasB env env' → Step0 hasA hasB (.caseSum env s u₁ u₂) (.caseSum env' s u₁ u₂)
    | stepCaseScrut {env : List LLLTerm} {s s' u₁ u₂ : LLLTerm} :
        Step0 hasA hasB s s' → Step0 hasA hasB (.caseSum env s u₁ u₂) (.caseSum env s' u₁ u₂)
    | stepCaseL {env : List LLLTerm} {s u₁ u₁' u₂ : LLLTerm} :
        Step0 hasA hasB u₁ u₁' → Step0 hasA hasB (.caseSum env s u₁ u₂) (.caseSum env s u₁' u₂)
    | stepCaseR {env : List LLLTerm} {s u₁ u₂ u₂' : LLLTerm} :
        Step0 hasA hasB u₂ u₂' → Step0 hasA hasB (.caseSum env s u₁ u₂) (.caseSum env s u₁ u₂')
    | stepTLam {b b' : LLLTerm} : Step0 hasA hasB b b' → Step0 hasA hasB (.tLam b) (.tLam b')
    | stepTApp {f f' : LLLTerm} {ty : LLLTy} : Step0 hasA hasB f f' → Step0 hasA hasB (.tApp f ty) (.tApp f' ty)
    | stepLightPromArg {s s' b : LLLTerm} :
        Step0 hasA hasB s s' → Step0 hasA hasB (.lightProm (some s) b) (.lightProm (some s') b)
    | stepParaPromArgs {args args' : List LLLTerm} {b : LLLTerm} :
        Step0List hasA hasB args args' → Step0 hasA hasB (.paraProm args b) (.paraProm args' b)
    | stepWeakenScrut {s s' b : LLLTerm} :
        Step0 hasA hasB s s' → Step0 hasA hasB (.weakenBang s b) (.weakenBang s' b)
    | stepWeakenBody {s b b' : LLLTerm} :
        Step0 hasA hasB b b' → Step0 hasA hasB (.weakenBang s b) (.weakenBang s b')
    | stepContractScrut {s s' b : LLLTerm} :
        Step0 hasA hasB s s' → Step0 hasA hasB (.contractBang s b) (.contractBang s' b)
    | stepContractBody {s b b' : LLLTerm} :
        Step0 hasA hasB b b' → Step0 hasA hasB (.contractBang s b) (.contractBang s b')

  /-- One `Step0 hasA hasB` step inside an element of a term list. -/
  inductive Step0List (hasA hasB : Bool) : List LLLTerm → List LLLTerm → Prop where
    | head {t t' : LLLTerm} {ts : List LLLTerm} :
        Step0 hasA hasB t t' → Step0List hasA hasB (t :: ts) (t' :: ts)
    | tail {t : LLLTerm} {ts ts' : List LLLTerm} :
        Step0List hasA hasB ts ts' → Step0List hasA hasB (t :: ts) (t :: ts')
end

/-- Phase `0a` depth-`0` reductions (no contraction beta). -/
abbrev Step0a : LLLTerm → LLLTerm → Prop := Step0 true false

/-- Phase `0a` list reductions. -/
abbrev Step0aList : List LLLTerm → List LLLTerm → Prop := Step0List true false

/-- Phase `0b` depth-`0` reductions (contractions, weakening/box-box, `wc` commutations). -/
abbrev Step0b : LLLTerm → LLLTerm → Prop := Step0 false true

/-- Phase `0b` list reductions. -/
abbrev Step0bList : List LLLTerm → List LLLTerm → Prop := Step0List false true

/-- Full depth-`0` `LLLStep` restriction (excluding `stepLightPromBody` and `stepParaPromBody`). -/
abbrev StepAt0 : LLLTerm → LLLTerm → Prop := Step0 true true

/-- Full depth-`0` list step. -/
abbrev StepAt0List : List LLLTerm → List LLLTerm → Prop := Step0List true true

mutual
  /-- Flag monotonicity for `Step0`. -/
  theorem step0_mono {hasA₁ hasB₁ hasA₂ hasB₂ : Bool}
      (hA : hasA₁ = true → hasA₂ = true) (hB : hasB₁ = true → hasB₂ = true) :
      ∀ {t t' : LLLTerm}, Step0 hasA₁ hasB₁ t t' → Step0 hasA₂ hasB₂ t t'
    | _, _, .betaUnit b h => .betaUnit b (hA h)
    | _, _, .betaLolli ty b a h h0 => .betaLolli ty b a (hA h) h0
    | _, _, .betaTensor a b u h h0 h1 => .betaTensor a b u (hA h) h0 h1
    | _, _, .betaOplusL env ty v u₁ u₂ h h0 hi hc => .betaOplusL env ty v u₁ u₂ (hA h) h0 hi hc
    | _, _, .betaOplusR env ty v u₁ u₂ h h0 hi hc => .betaOplusR env ty v u₁ u₂ (hA h) h0 hi hc
    | _, _, .betaForall b ty h => .betaForall b ty (hA h)
    | _, _, .betaWeaken0 b₀ u => .betaWeaken0 b₀ u
    | _, _, .betaWeaken1 s b₀ u => .betaWeaken1 s b₀ u
    | _, _, .betaContract0 b₀ u h h0 h1 hc => .betaContract0 b₀ u (hB h) h0 h1 hc
    | _, _, .betaContract1 s b₀ u h h0 h1 hb hc => .betaContract1 s b₀ u (hB h) h0 h1 hb hc
    | _, _, .betaLightLight0 b₀ b h0 h1 h2 => .betaLightLight0 b₀ b h0 h1 h2
    | _, _, .betaLightLight1 s b₀ b h0 h1 h2 h3 => .betaLightLight1 s b₀ b h0 h1 h2 h3
    | _, _, .betaParaLight0 vs₁ vs₂ b₀ b h0 h1 => .betaParaLight0 vs₁ vs₂ b₀ b h0 h1
    | _, _, .betaParaLight1 vs₁ vs₂ s b₀ b h0 h1 h2 => .betaParaLight1 vs₁ vs₂ s b₀ b h0 h1 h2
    | _, _, .betaParaPara vs₁ vs₂ iargs b₀ b h0 hi hc => .betaParaPara vs₁ vs₂ iargs b₀ b h0 hi hc
    | _, _, .commLetUnitWeak s a b h => .commLetUnitWeak s a b (hA h)
    | _, _, .commLetUnitCont s a b h => .commLetUnitCont s a b (hA h)
    | _, _, .commAppWeak s f a h => .commAppWeak s f a (hA h)
    | _, _, .commAppCont s f a h => .commAppCont s f a (hA h)
    | _, _, .commLetPairWeak s p b h => .commLetPairWeak s p b (hA h)
    | _, _, .commLetPairCont s p b h => .commLetPairCont s p b (hA h)
    | _, _, .commCaseSumWeak env s sc u₁ u₂ h => .commCaseSumWeak env s sc u₁ u₂ (hA h)
    | _, _, .commCaseSumCont env s sc u₁ u₂ h => .commCaseSumCont env s sc u₁ u₂ (hA h)
    | _, _, .commTAppWeak s f ty h => .commTAppWeak s f ty (hA h)
    | _, _, .commTAppCont s f ty h => .commTAppCont s f ty (hA h)
    | _, _, .commWeakWeak s s₁ u => .commWeakWeak s s₁ u
    | _, _, .commWeakCont s s₁ u => .commWeakCont s s₁ u
    | _, _, .commContWeak s s₁ u => .commContWeak s s₁ u
    | _, _, .commContCont s s₁ u => .commContCont s s₁ u
    | _, _, .stepLetUnitL h => .stepLetUnitL (step0_mono hA hB h)
    | _, _, .stepLetUnitR h => .stepLetUnitR (step0_mono hA hB h)
    | _, _, .stepLam h => .stepLam (step0_mono hA hB h)
    | _, _, .stepAppL h => .stepAppL (step0_mono hA hB h)
    | _, _, .stepAppR h => .stepAppR (step0_mono hA hB h)
    | _, _, .stepPairL h => .stepPairL (step0_mono hA hB h)
    | _, _, .stepPairR h => .stepPairR (step0_mono hA hB h)
    | _, _, .stepLetPairL h => .stepLetPairL (step0_mono hA hB h)
    | _, _, .stepLetPairR h => .stepLetPairR (step0_mono hA hB h)
    | _, _, .stepInl h => .stepInl (step0_mono hA hB h)
    | _, _, .stepInr h => .stepInr (step0_mono hA hB h)
    | _, _, .stepCaseEnv h => .stepCaseEnv (step0List_mono hA hB h)
    | _, _, .stepCaseScrut h => .stepCaseScrut (step0_mono hA hB h)
    | _, _, .stepCaseL h => .stepCaseL (step0_mono hA hB h)
    | _, _, .stepCaseR h => .stepCaseR (step0_mono hA hB h)
    | _, _, .stepTLam h => .stepTLam (step0_mono hA hB h)
    | _, _, .stepTApp h => .stepTApp (step0_mono hA hB h)
    | _, _, .stepLightPromArg h => .stepLightPromArg (step0_mono hA hB h)
    | _, _, .stepParaPromArgs h => .stepParaPromArgs (step0List_mono hA hB h)
    | _, _, .stepWeakenScrut h => .stepWeakenScrut (step0_mono hA hB h)
    | _, _, .stepWeakenBody h => .stepWeakenBody (step0_mono hA hB h)
    | _, _, .stepContractScrut h => .stepContractScrut (step0_mono hA hB h)
    | _, _, .stepContractBody h => .stepContractBody (step0_mono hA hB h)

  /-- List flag monotonicity for `Step0List`. -/
  theorem step0List_mono {hasA₁ hasB₁ hasA₂ hasB₂ : Bool}
      (hA : hasA₁ = true → hasA₂ = true) (hB : hasB₁ = true → hasB₂ = true) :
      ∀ {ts ts' : List LLLTerm}, Step0List hasA₁ hasB₁ ts ts' → Step0List hasA₂ hasB₂ ts ts'
    | _, _, .head h => .head (step0_mono hA hB h)
    | _, _, .tail h => .tail (step0List_mono hA hB h)
end

/-- Embed `Step0a` into `StepAt0`. -/
theorem step0a_to_stepAt0 {t t' : LLLTerm} (h : Step0a t t') : StepAt0 t t' :=
  step0_mono (fun h => h) (fun _ => rfl) h

/-- Embed `Step0b` into `StepAt0`. -/
theorem step0b_to_stepAt0 {t t' : LLLTerm} (h : Step0b t t') : StepAt0 t t' :=
  step0_mono (fun _ => rfl) (fun h => h) h

mutual
  /-- Embed `Step0 hasA hasB` into `LLLStep`. -/
  theorem step0_to_lllStep {hasA hasB : Bool} :
      ∀ {t t' : LLLTerm}, Step0 hasA hasB t t' → LLLStep t t'
    | _, _, .betaUnit b _ => .betaUnit b
    | _, _, .betaLolli ty b a _ h0 => .betaLolli ty b a h0
    | _, _, .betaTensor a b u _ h0 h1 => .betaTensor a b u h0 h1
    | _, _, .betaOplusL env ty v u₁ u₂ _ h0 hi hc => .betaOplusL env ty v u₁ u₂ h0 hi hc
    | _, _, .betaOplusR env ty v u₁ u₂ _ h0 hi hc => .betaOplusR env ty v u₁ u₂ h0 hi hc
    | _, _, .betaForall b ty _ => .betaForall b ty
    | _, _, .betaWeaken0 b₀ u => .betaWeaken0 b₀ u
    | _, _, .betaWeaken1 s b₀ u => .betaWeaken1 s b₀ u
    | _, _, .betaContract0 b₀ u _ h0 h1 hc => .betaContract0 b₀ u h0 h1 hc
    | _, _, .betaContract1 s b₀ u _ h0 h1 hb hc => .betaContract1 s b₀ u h0 h1 hb hc
    | _, _, .betaLightLight0 b₀ b h0 h1 h2 => .betaLightLight0 b₀ b h0 h1 h2
    | _, _, .betaLightLight1 s b₀ b h0 h1 h2 h3 => .betaLightLight1 s b₀ b h0 h1 h2 h3
    | _, _, .betaParaLight0 vs₁ vs₂ b₀ b h0 h1 => .betaParaLight0 vs₁ vs₂ b₀ b h0 h1
    | _, _, .betaParaLight1 vs₁ vs₂ s b₀ b h0 h1 h2 => .betaParaLight1 vs₁ vs₂ s b₀ b h0 h1 h2
    | _, _, .betaParaPara vs₁ vs₂ iargs b₀ b h0 hi hc => .betaParaPara vs₁ vs₂ iargs b₀ b h0 hi hc
    | _, _, .commLetUnitWeak s a b _ => .commLetUnitWeak s a b
    | _, _, .commLetUnitCont s a b _ => .commLetUnitCont s a b
    | _, _, .commAppWeak s f a _ => .commAppWeak s f a
    | _, _, .commAppCont s f a _ => .commAppCont s f a
    | _, _, .commLetPairWeak s p b _ => .commLetPairWeak s p b
    | _, _, .commLetPairCont s p b _ => .commLetPairCont s p b
    | _, _, .commCaseSumWeak env s sc u₁ u₂ _ => .commCaseSumWeak env s sc u₁ u₂
    | _, _, .commCaseSumCont env s sc u₁ u₂ _ => .commCaseSumCont env s sc u₁ u₂
    | _, _, .commTAppWeak s f ty _ => .commTAppWeak s f ty
    | _, _, .commTAppCont s f ty _ => .commTAppCont s f ty
    | _, _, .commWeakWeak s s₁ u => .commWeakWeak s s₁ u
    | _, _, .commWeakCont s s₁ u => .commWeakCont s s₁ u
    | _, _, .commContWeak s s₁ u => .commContWeak s s₁ u
    | _, _, .commContCont s s₁ u => .commContCont s s₁ u
    | _, _, .stepLetUnitL h => .stepLetUnitL (step0_to_lllStep h)
    | _, _, .stepLetUnitR h => .stepLetUnitR (step0_to_lllStep h)
    | _, _, .stepLam h => .stepLam (step0_to_lllStep h)
    | _, _, .stepAppL h => .stepAppL (step0_to_lllStep h)
    | _, _, .stepAppR h => .stepAppR (step0_to_lllStep h)
    | _, _, .stepPairL h => .stepPairL (step0_to_lllStep h)
    | _, _, .stepPairR h => .stepPairR (step0_to_lllStep h)
    | _, _, .stepLetPairL h => .stepLetPairL (step0_to_lllStep h)
    | _, _, .stepLetPairR h => .stepLetPairR (step0_to_lllStep h)
    | _, _, .stepInl h => .stepInl (step0_to_lllStep h)
    | _, _, .stepInr h => .stepInr (step0_to_lllStep h)
    | _, _, .stepCaseEnv h => .stepCaseEnv (step0List_to_lllStepList h)
    | _, _, .stepCaseScrut h => .stepCaseScrut (step0_to_lllStep h)
    | _, _, .stepCaseL h => .stepCaseL (step0_to_lllStep h)
    | _, _, .stepCaseR h => .stepCaseR (step0_to_lllStep h)
    | _, _, .stepTLam h => .stepTLam (step0_to_lllStep h)
    | _, _, .stepTApp h => .stepTApp (step0_to_lllStep h)
    | _, _, .stepLightPromArg h => .stepLightPromArg (step0_to_lllStep h)
    | _, _, .stepParaPromArgs h => .stepParaPromArgs (step0List_to_lllStepList h)
    | _, _, .stepWeakenScrut h => .stepWeakenScrut (step0_to_lllStep h)
    | _, _, .stepWeakenBody h => .stepWeakenBody (step0_to_lllStep h)
    | _, _, .stepContractScrut h => .stepContractScrut (step0_to_lllStep h)
    | _, _, .stepContractBody h => .stepContractBody (step0_to_lllStep h)

  /-- Embed `Step0List hasA hasB` into `LLLStepList`. -/
  theorem step0List_to_lllStepList {hasA hasB : Bool} :
      ∀ {ts ts' : List LLLTerm}, Step0List hasA hasB ts ts' → LLLStepList ts ts'
    | _, _, .head h => .head (step0_to_lllStep h)
    | _, _, .tail h => .tail (step0List_to_lllStepList h)
end

/-! ### Preservation of `boxDepth` and `termSize` Bounds under Substitution -/

mutual
  /-- Term-variable renaming preserves `termSize` and `boxDepth`. -/
  theorem termSize_boxDepth_rename (ρ : Nat → Nat) : ∀ t : LLLTerm,
      termSize (rename ρ t) = termSize t ∧ boxDepth (rename ρ t) = boxDepth t
    | .var _ => ⟨rfl, rfl⟩
    | .unitVal => ⟨rfl, rfl⟩
    | .letUnit s b => by
        have h1 := termSize_boxDepth_rename ρ s; have h2 := termSize_boxDepth_rename ρ b
        simp [rename, termSize, boxDepth, h1, h2]
    | .lam _ b => by
        have h := termSize_boxDepth_rename (liftRen 1 ρ) b
        simp [rename, termSize, boxDepth, h]
    | .app f a => by
        have h1 := termSize_boxDepth_rename ρ f; have h2 := termSize_boxDepth_rename ρ a
        simp [rename, termSize, boxDepth, h1, h2]
    | .pair a b => by
        have h1 := termSize_boxDepth_rename ρ a; have h2 := termSize_boxDepth_rename ρ b
        simp [rename, termSize, boxDepth, h1, h2]
    | .letPair s b => by
        have h1 := termSize_boxDepth_rename ρ s
        have h2 := termSize_boxDepth_rename (liftRen 2 ρ) b
        simp [rename, termSize, boxDepth, h1, h2]
    | .inl _ v => by
        have h := termSize_boxDepth_rename ρ v; simp [rename, termSize, boxDepth, h]
    | .inr _ v => by
        have h := termSize_boxDepth_rename ρ v; simp [rename, termSize, boxDepth, h]
    | .caseSum env s _ _ => by
        have h1 := termSizeList_boxDepthList_renameList ρ env
        have h2 := termSize_boxDepth_rename ρ s
        simp [rename, termSize, boxDepth, h1, h2]
    | .tLam b => by
        have h := termSize_boxDepth_rename ρ b; simp [rename, termSize, boxDepth, h]
    | .tApp f _ => by
        have h := termSize_boxDepth_rename ρ f; simp [rename, termSize, boxDepth, h]
    | .lightProm arg? _ => by
        have h := termSizeOpt_boxDepthOpt_renameOpt ρ arg?
        simp [rename, termSize, boxDepth, h]
    | .paraProm args _ => by
        have h := termSizeList_boxDepthList_renameList ρ args
        simp [rename, termSize, boxDepth, h]
    | .weakenBang s b => by
        have h1 := termSize_boxDepth_rename ρ s; have h2 := termSize_boxDepth_rename ρ b
        simp [rename, termSize, boxDepth, h1, h2]
    | .contractBang s b => by
        have h1 := termSize_boxDepth_rename ρ s
        have h2 := termSize_boxDepth_rename (liftRen 2 ρ) b
        simp [rename, termSize, boxDepth, h1, h2]

  /-- Optional subterm version of `termSize_boxDepth_rename`. -/
  theorem termSizeOpt_boxDepthOpt_renameOpt (ρ : Nat → Nat) : ∀ o : Option LLLTerm,
      termSizeOpt (renameOpt ρ o) = termSizeOpt o ∧ boxDepthOpt (renameOpt ρ o) = boxDepthOpt o
    | none => ⟨rfl, rfl⟩
    | some t => termSize_boxDepth_rename ρ t

  /-- List version of `termSize_boxDepth_rename`. -/
  theorem termSizeList_boxDepthList_renameList (ρ : Nat → Nat) : ∀ ts : List LLLTerm,
      termSizeList (renameList ρ ts) = termSizeList ts ∧
      boxDepthList (renameList ρ ts) = boxDepthList ts
    | [] => ⟨rfl, rfl⟩
    | t :: ts => by
        have h1 := termSize_boxDepth_rename ρ t
        have h2 := termSizeList_boxDepthList_renameList ρ ts
        simp [renameList, termSizeList, boxDepthList, h1, h2]
end

/-- Convenience projection: `termSize (rename ρ t) = termSize t`. -/
theorem termSize_rename (ρ : Nat → Nat) (t : LLLTerm) : termSize (rename ρ t) = termSize t :=
  (termSize_boxDepth_rename ρ t).1

/-- Convenience projection: `boxDepth (rename ρ t) = boxDepth t`. -/
theorem boxDepth_rename (ρ : Nat → Nat) (t : LLLTerm) : boxDepth (rename ρ t) = boxDepth t :=
  (termSize_boxDepth_rename ρ t).2

/-- Convenience projection: `boxDepthList (renameList ρ ts) = boxDepthList ts`. -/
theorem boxDepthList_renameList (ρ : Nat → Nat) (ts : List LLLTerm) :
    boxDepthList (renameList ρ ts) = boxDepthList ts :=
  (termSizeList_boxDepthList_renameList ρ ts).2

mutual
  /-- Type substitution in terms preserves `termSize` and `boxDepth`. -/
  theorem termSize_boxDepth_tySubstTerm (σ : Nat → LLLTy) : ∀ t : LLLTerm,
      termSize (tySubstTerm σ t) = termSize t ∧ boxDepth (tySubstTerm σ t) = boxDepth t
    | .var _ => ⟨rfl, rfl⟩
    | .unitVal => ⟨rfl, rfl⟩
    | .letUnit s b => by
        have h1 := termSize_boxDepth_tySubstTerm σ s; have h2 := termSize_boxDepth_tySubstTerm σ b
        simp [tySubstTerm, termSize, boxDepth, h1, h2]
    | .lam _ b => by
        have h := termSize_boxDepth_tySubstTerm σ b; simp [tySubstTerm, termSize, boxDepth, h]
    | .app f a => by
        have h1 := termSize_boxDepth_tySubstTerm σ f; have h2 := termSize_boxDepth_tySubstTerm σ a
        simp [tySubstTerm, termSize, boxDepth, h1, h2]
    | .pair a b => by
        have h1 := termSize_boxDepth_tySubstTerm σ a; have h2 := termSize_boxDepth_tySubstTerm σ b
        simp [tySubstTerm, termSize, boxDepth, h1, h2]
    | .letPair s b => by
        have h1 := termSize_boxDepth_tySubstTerm σ s; have h2 := termSize_boxDepth_tySubstTerm σ b
        simp [tySubstTerm, termSize, boxDepth, h1, h2]
    | .inl _ v => by
        have h := termSize_boxDepth_tySubstTerm σ v; simp [tySubstTerm, termSize, boxDepth, h]
    | .inr _ v => by
        have h := termSize_boxDepth_tySubstTerm σ v; simp [tySubstTerm, termSize, boxDepth, h]
    | .caseSum env s u₁ u₂ => by
        have he := termSizeList_boxDepthList_tySubstTermList σ env
        have hs := termSize_boxDepth_tySubstTerm σ s
        have h1 := termSize_boxDepth_tySubstTerm σ u₁
        have h2 := termSize_boxDepth_tySubstTerm σ u₂
        simp [tySubstTerm, termSize, boxDepth, he, hs, h1, h2]
    | .tLam b => by
        have h := termSize_boxDepth_tySubstTerm (liftTySubst σ) b
        simp [tySubstTerm, termSize, boxDepth, h]
    | .tApp f _ => by
        have h := termSize_boxDepth_tySubstTerm σ f; simp [tySubstTerm, termSize, boxDepth, h]
    | .lightProm arg? b => by
        have ho := termSizeOpt_boxDepthOpt_tySubstTermOpt σ arg?
        have hb := termSize_boxDepth_tySubstTerm σ b
        simp [tySubstTerm, termSize, boxDepth, ho, hb]
    | .paraProm args b => by
        have ha := termSizeList_boxDepthList_tySubstTermList σ args
        have hb := termSize_boxDepth_tySubstTerm σ b
        simp [tySubstTerm, termSize, boxDepth, ha, hb]
    | .weakenBang s b => by
        have h1 := termSize_boxDepth_tySubstTerm σ s; have h2 := termSize_boxDepth_tySubstTerm σ b
        simp [tySubstTerm, termSize, boxDepth, h1, h2]
    | .contractBang s b => by
        have h1 := termSize_boxDepth_tySubstTerm σ s; have h2 := termSize_boxDepth_tySubstTerm σ b
        simp [tySubstTerm, termSize, boxDepth, h1, h2]

  /-- Optional subterm version of `termSize_boxDepth_tySubstTerm`. -/
  theorem termSizeOpt_boxDepthOpt_tySubstTermOpt (σ : Nat → LLLTy) : ∀ o : Option LLLTerm,
      termSizeOpt (tySubstTermOpt σ o) = termSizeOpt o ∧
      boxDepthOpt (tySubstTermOpt σ o) = boxDepthOpt o
    | none => ⟨rfl, rfl⟩
    | some t => termSize_boxDepth_tySubstTerm σ t

  /-- List version of `termSize_boxDepth_tySubstTerm`. -/
  theorem termSizeList_boxDepthList_tySubstTermList (σ : Nat → LLLTy) : ∀ ts : List LLLTerm,
      termSizeList (tySubstTermList σ ts) = termSizeList ts ∧
      boxDepthList (tySubstTermList σ ts) = boxDepthList ts
    | [] => ⟨rfl, rfl⟩
    | t :: ts => by
        have h1 := termSize_boxDepth_tySubstTerm σ t
        have h2 := termSizeList_boxDepthList_tySubstTermList σ ts
        simp [tySubstTermList, termSizeList, boxDepthList, h1, h2]
end

/-- Shift a non-negative per-variable bound function across one binder (`0` maps to `0`). -/
def shift0 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => f x

/-- Sum `f i` for `i < n`. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f (i + 1))

/-- Linearity of `sumFin` under pointwise sum. -/
theorem sumFin_add (n : Nat) (f g : Nat → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]; omega

/-- Monotonicity of `sumFin`. -/
theorem sumFin_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n generalizing f g with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [sumFin]
      have h0 := h 0 (Nat.zero_lt_succ n)
      have hrest := ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1))
        (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      omega

/-- `sumFin` of a constant `0` function vanishes. -/
theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

/-- Pointwise evaluation of `sumFin` on a single indicator `if y == i then a else 0`. -/
theorem sumFin_single_ite {n y a : Nat} :
    sumFin n (fun i => if y == i then a else 0) ≤ a := by
  induction n generalizing y with
  | zero => exact Nat.zero_le a
  | succ n ih =>
      simp only [sumFin]
      cases y with
      | zero => simp [sumFin_zero]
      | succ y' =>
          have h0 : ((y' + 1 == (0 : Nat))) = false := rfl
          simpa [h0] using ih (y := y')

/-- Exact evaluation when `y < n`. -/
theorem sumFin_single_ite_eq {n y : Nat} (hy : y < n) (f : Nat → Nat) :
    sumFin n (fun i => (if i == y then 1 else 0) * f i) = f y := by
  induction n generalizing y f with
  | zero => exact absurd hy (Nat.not_lt_zero y)
  | succ n ih =>
      cases y with
      | zero => simp [sumFin, sumFin_zero]
      | succ y' =>
          have h0 : ((0 : Nat) == y' + 1) = false := rfl
          simpa [sumFin, h0] using ih (Nat.lt_of_succ_lt_succ hy) (fun j => f (j + 1))

/-- Helper for `deltaCount ≤ occCount`: exact identity `sumFin (k + 1)` at index `k`. -/
theorem sumFin_occ_beq_eq (k : Nat) (g : Nat → Nat) :
    sumFin (k + 1) (fun i => g i * (if k == i then 1 else 0)) = g k := by
  induction k generalizing g with
  | zero => simp [sumFin]
  | succ k ih =>
      have h0 : ((k + 1 == (0 : Nat))) = false := rfl
      simpa [sumFin, h0] using ih (fun j => g (j + 1))

/-- Scaling of `sumFin` on the right by a constant. -/
theorem sumFin_mul_const (n c : Nat) (f : Nat → Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n generalizing f with
  | zero => simp [sumFin]
  | succ n ih => simp [sumFin, ih, Nat.add_mul]

/-- Complementary sum identity for `{0, 1}`-valued indicators `d i ≤ 1`. -/
theorem sumFin_compl_sub (n : Nat) (d a : Nat → Nat) (hd : ∀ i, i < n → d i ≤ 1) :
    sumFin n (fun i => (1 - d i) * a i) =
    sumFin n a - sumFin n (fun i => d i * a i) := by
  induction n generalizing d a with
  | zero => rfl
  | succ n ih =>
      have hd0 : d 0 ≤ 1 := hd 0 (Nat.zero_lt_succ n)
      have htail := ih (fun i => d (i + 1)) (fun i => a (i + 1))
        (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi))
      have hle_tail : sumFin n (fun i => d (i + 1) * a (i + 1)) ≤ sumFin n (fun i => a (i + 1)) := by
        apply sumFin_le; intro i hi
        exact Nat.le_trans (Nat.mul_le_mul_right _ (hd (i + 1) (Nat.succ_lt_succ hi))) (by omega)
      have h0_eq : (1 - d 0) * a 0 = a 0 - d 0 * a 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd0 with h | h <;> simp [h]
      have h0_le : d 0 * a 0 ≤ a 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd0 with h | h <;> simp [h]
      simp only [sumFin]
      omega

mutual
  /-- Exact additive contribution of variable-level measure `f` across `subst` (excluding sealed
  `caseSum` branches and `lightProm`/`paraProm` box bodies). -/
  def substFullDelta (f : Nat → Nat) : LLLTerm → Nat
    | .var x => f x
    | .unitVal => 0
    | .letUnit s b => substFullDelta f s + substFullDelta f b
    | .lam _ b => substFullDelta (shift0 f) b
    | .app fn a => substFullDelta f fn + substFullDelta f a
    | .pair a b => substFullDelta f a + substFullDelta f b
    | .letPair s b => substFullDelta f s + substFullDelta (shift0 (shift0 f)) b
    | .inl _ v => substFullDelta f v
    | .inr _ v => substFullDelta f v
    | .caseSum env s _ _ => substFullDeltaList f env + substFullDelta f s
    | .tLam b => substFullDelta f b
    | .tApp fn _ => substFullDelta f fn
    | .lightProm arg? _ => substFullDeltaOpt f arg?
    | .paraProm args _ => substFullDeltaList f args
    | .weakenBang s b => substFullDelta f s + substFullDelta f b
    | .contractBang s b => substFullDelta f s + substFullDelta (shift0 (shift0 f)) b

  /-- Helper for `substFullDelta` on `Option LLLTerm`. -/
  def substFullDeltaOpt (f : Nat → Nat) : Option LLLTerm → Nat
    | none => 0
    | some t => substFullDelta f t

  /-- Helper for `substFullDelta` on `List LLLTerm`. -/
  def substFullDeltaList (f : Nat → Nat) : List LLLTerm → Nat
    | [] => 0
    | t :: ts => substFullDelta f t + substFullDeltaList f ts
end

mutual
  /-- `substFullDelta` bounded by `sumFin n (fun i => occCount i t * f i)` when `f x = 0` for `x ≥ n`. -/
  theorem substFullDelta_le_sumFin (n : Nat) (f : Nat → Nat)
      (hf : ∀ x, n ≤ x → f x = 0) :
      ∀ t : LLLTerm, substFullDelta f t ≤ sumFin n (fun i => occCount i t * f i)
    | .var x => by
        by_cases hx : x < n
        · induction n generalizing x f with
          | zero => exact absurd hx (Nat.not_lt_zero x)
          | succ n ih =>
              cases x with
              | zero => simp [substFullDelta, sumFin, occCount]
              | succ x' =>
                  have hz : ((0 : Nat) == x' + 1) = false := rfl
                  simp only [substFullDelta, sumFin, occCount, hz, Bool.false_eq_true, ↓reduceIte,
                    Nat.zero_mul, Nat.zero_add]
                  have hsub := ih (fun j => f (j + 1)) (fun y hy => hf (y + 1) (Nat.succ_le_succ hy)) x'
                    (Nat.lt_of_succ_lt_succ hx)
                  simpa [substFullDelta, occCount] using hsub
        · simp [substFullDelta, hf x (Nat.le_of_not_lt hx)]
    | .unitVal => by simp [substFullDelta]
    | .letUnit s b => by
        have h1 := substFullDelta_le_sumFin n f hf s
        have h2 := substFullDelta_le_sumFin n f hf b
        have heq : sumFin n (fun i => occCount i (.letUnit s b) * f i) =
            sumFin n (fun i => occCount i s * f i) + sumFin n (fun i => occCount i b * f i) := by
          simp only [occCount, Nat.add_mul, sumFin_add]
        simp only [substFullDelta]; omega
    | .lam _ b => by
        have hshift : ∀ x, n + 1 ≤ x → shift0 f x = 0 := by
          intro x hx; cases x with | zero => omega | succ x' => exact hf x' (by omega)
        have hb := substFullDelta_le_sumFin (n + 1) (shift0 f) hshift b
        have heq : sumFin (n + 1) (fun i => occCount i b * shift0 f i) =
            sumFin n (fun i => occCount (i + 1) b * f i) := by simp [sumFin, shift0]
        simpa [substFullDelta, occCount, heq] using hb
    | .app fn a => by
        have h1 := substFullDelta_le_sumFin n f hf fn
        have h2 := substFullDelta_le_sumFin n f hf a
        have heq : sumFin n (fun i => occCount i (.app fn a) * f i) =
            sumFin n (fun i => occCount i fn * f i) + sumFin n (fun i => occCount i a * f i) := by
          simp only [occCount, Nat.add_mul, sumFin_add]
        simp only [substFullDelta]; omega
    | .pair a b => by
        have h1 := substFullDelta_le_sumFin n f hf a
        have h2 := substFullDelta_le_sumFin n f hf b
        have heq : sumFin n (fun i => occCount i (.pair a b) * f i) =
            sumFin n (fun i => occCount i a * f i) + sumFin n (fun i => occCount i b * f i) := by
          simp only [occCount, Nat.add_mul, sumFin_add]
        simp only [substFullDelta]; omega
    | .letPair s b => by
        have hshift : ∀ x, n + 2 ≤ x → shift0 (shift0 f) x = 0 := by
          intro x hx; rcases x with _ | _ | x'' <;> first | omega | rfl | exact hf x'' (by omega)
        have h1 := substFullDelta_le_sumFin n f hf s
        have h2 := substFullDelta_le_sumFin (n + 2) (shift0 (shift0 f)) hshift b
        have heq2 : sumFin (n + 2) (fun i => occCount i b * shift0 (shift0 f) i) =
            sumFin n (fun i => occCount (i + 2) b * f i) := by simp [sumFin, shift0]
        have heq : sumFin n (fun i => occCount i (.letPair s b) * f i) =
            sumFin n (fun i => occCount i s * f i) + sumFin n (fun i => occCount (i + 2) b * f i) := by
          simp only [occCount, Nat.add_mul, sumFin_add]
        simp only [substFullDelta]; omega
    | .inl _ v => substFullDelta_le_sumFin n f hf v
    | .inr _ v => substFullDelta_le_sumFin n f hf v
    | .caseSum env s u₁ u₂ => by
        have h1 := substFullDeltaList_le_sumFin n f hf env
        have h2 := substFullDelta_le_sumFin n f hf s
        have heq : sumFin n (fun i => occCount i (.caseSum env s u₁ u₂) * f i) =
            sumFin n (fun i => occCountList i env * f i) + sumFin n (fun i => occCount i s * f i) := by
          simp only [occCount, Nat.add_mul, sumFin_add]
        simp only [substFullDelta]; omega
    | .tLam b => substFullDelta_le_sumFin n f hf b
    | .tApp fn _ => substFullDelta_le_sumFin n f hf fn
    | .lightProm arg? _ => substFullDeltaOpt_le_sumFin n f hf arg?
    | .paraProm args _ => substFullDeltaList_le_sumFin n f hf args
    | .weakenBang s b => by
        have h1 := substFullDelta_le_sumFin n f hf s
        have h2 := substFullDelta_le_sumFin n f hf b
        have heq : sumFin n (fun i => occCount i (.weakenBang s b) * f i) =
            sumFin n (fun i => occCount i s * f i) + sumFin n (fun i => occCount i b * f i) := by
          simp only [occCount, Nat.add_mul, sumFin_add]
        simp only [substFullDelta]; omega
    | .contractBang s b => by
        have hshift : ∀ x, n + 2 ≤ x → shift0 (shift0 f) x = 0 := by
          intro x hx; rcases x with _ | _ | x'' <;> first | omega | rfl | exact hf x'' (by omega)
        have h1 := substFullDelta_le_sumFin n f hf s
        have h2 := substFullDelta_le_sumFin (n + 2) (shift0 (shift0 f)) hshift b
        have heq2 : sumFin (n + 2) (fun i => occCount i b * shift0 (shift0 f) i) =
            sumFin n (fun i => occCount (i + 2) b * f i) := by simp [sumFin, shift0]
        have heq : sumFin n (fun i => occCount i (.contractBang s b) * f i) =
            sumFin n (fun i => occCount i s * f i) + sumFin n (fun i => occCount (i + 2) b * f i) := by
          simp only [occCount, Nat.add_mul, sumFin_add]
        simp only [substFullDelta]; omega

  /-- Optional subterm version of `substFullDelta_le_sumFin`. -/
  theorem substFullDeltaOpt_le_sumFin (n : Nat) (f : Nat → Nat)
      (hf : ∀ x, n ≤ x → f x = 0) :
      ∀ o : Option LLLTerm, substFullDeltaOpt f o ≤ sumFin n (fun i => occCountOpt i o * f i)
    | none => by simp [substFullDeltaOpt, occCountOpt]
    | some t => substFullDelta_le_sumFin n f hf t

  /-- List version of `substFullDelta_le_sumFin`. -/
  theorem substFullDeltaList_le_sumFin (n : Nat) (f : Nat → Nat)
      (hf : ∀ x, n ≤ x → f x = 0) :
      ∀ ts : List LLLTerm, substFullDeltaList f ts ≤ sumFin n (fun i => occCountList i ts * f i)
    | [] => by simp [substFullDeltaList, occCountList]
    | t :: ts => by
        have h1 := substFullDelta_le_sumFin n f hf t
        have h2 := substFullDeltaList_le_sumFin n f hf ts
        have heq : sumFin n (fun i => occCountList i (t :: ts) * f i) =
            sumFin n (fun i => occCount i t * f i) + sumFin n (fun i => occCountList i ts * f i) := by
          simp only [occCountList, Nat.add_mul, sumFin_add]
        simp only [substFullDeltaList]; omega
end

/-- `liftSubst 1 σ` size change matches `shift0`. -/
theorem termSize_liftSubst_one (σ : Nat → LLLTerm) (x : Nat) :
    termSize (liftSubst 1 σ x) - 1 = shift0 (fun y => termSize (σ y) - 1) x := by
  cases x with
  | zero => simp [liftSubst, shift0, termSize]
  | succ y =>
      have hlt : ¬(y + 1 < 1) := by omega
      simp [liftSubst, shift0, hlt, termSize_rename]

/-- `liftSubst 2 σ` size change matches `shift0 (shift0 _)`. -/
theorem termSize_liftSubst_two (σ : Nat → LLLTerm) (x : Nat) :
    termSize (liftSubst 2 σ x) - 1 = shift0 (shift0 (fun y => termSize (σ y) - 1)) x := by
  cases x with
  | zero => simp [liftSubst, shift0, termSize]
  | succ x' =>
      cases x' with
      | zero => simp [liftSubst, shift0, termSize]
      | succ y =>
          have hlt : ¬(y + 1 + 1 < 2) := by omega
          have hsub : y + 1 + 1 - 2 = y := by omega
          simp [liftSubst, shift0, hlt, hsub, termSize_rename]

mutual
  /-- Exact AST size of `subst σ t` expressed via `substFullDelta`. -/
  theorem termSize_subst_eq :
      ∀ (σ : Nat → LLLTerm) (t : LLLTerm),
      termSize (subst σ t) = termSize t + substFullDelta (fun x => termSize (σ x) - 1) t
    | σ, .var x => by have := termSize_pos (σ x); simp [subst, termSize, substFullDelta]; omega
    | _, .unitVal => rfl
    | σ, .letUnit s b => by
        simp [subst, termSize, substFullDelta, termSize_subst_eq σ s, termSize_subst_eq σ b]; omega
    | σ, .lam _ b => by
        have hb := termSize_subst_eq (liftSubst 1 σ) b
        have hfn : (fun x => termSize (liftSubst 1 σ x) - 1) =
            shift0 (fun y => termSize (σ y) - 1) := funext (termSize_liftSubst_one σ)
        simp only [subst, termSize, substFullDelta]; rw [hb, hfn]; omega
    | σ, .app fn a => by
        simp [subst, termSize, substFullDelta, termSize_subst_eq σ fn, termSize_subst_eq σ a]; omega
    | σ, .pair a b => by
        simp [subst, termSize, substFullDelta, termSize_subst_eq σ a, termSize_subst_eq σ b]; omega
    | σ, .letPair s b => by
        have hs := termSize_subst_eq σ s; have hb := termSize_subst_eq (liftSubst 2 σ) b
        have hfn : (fun x => termSize (liftSubst 2 σ x) - 1) =
            shift0 (shift0 (fun y => termSize (σ y) - 1)) := funext (termSize_liftSubst_two σ)
        simp only [subst, termSize, substFullDelta]; rw [hs, hb, hfn]; omega
    | σ, .inl _ v => by simp [subst, termSize, substFullDelta, termSize_subst_eq σ v]; omega
    | σ, .inr _ v => by simp [subst, termSize, substFullDelta, termSize_subst_eq σ v]; omega
    | σ, .caseSum env s _ _ => by
        simp [subst, termSize, substFullDelta, termSizeList_substList_eq σ env,
          termSize_subst_eq σ s]; omega
    | σ, .tLam b => by
        have hb := termSize_subst_eq (fun x => tyShiftTerm (σ x)) b
        have hfn : (fun x => termSize (tyShiftTerm (σ x)) - 1) =
            fun x => termSize (σ x) - 1 := by
          funext x; simp [tyShiftTerm, (termSize_boxDepth_tySubstTerm _ (σ x)).1]
        simp only [subst, termSize, substFullDelta]; rw [hb, hfn]; omega
    | σ, .tApp fn _ => by simp [subst, termSize, substFullDelta, termSize_subst_eq σ fn]; omega
    | σ, .lightProm arg? _ => by
        simp [subst, termSize, substFullDelta, termSizeOpt_substOpt_eq σ arg?]; omega
    | σ, .paraProm args _ => by
        simp [subst, termSize, substFullDelta, termSizeList_substList_eq σ args]; omega
    | σ, .weakenBang s b => by
        simp [subst, termSize, substFullDelta, termSize_subst_eq σ s, termSize_subst_eq σ b]; omega
    | σ, .contractBang s b => by
        have hs := termSize_subst_eq σ s; have hb := termSize_subst_eq (liftSubst 2 σ) b
        have hfn : (fun x => termSize (liftSubst 2 σ x) - 1) =
            shift0 (shift0 (fun y => termSize (σ y) - 1)) := funext (termSize_liftSubst_two σ)
        simp only [subst, termSize, substFullDelta]; rw [hs, hb, hfn]; omega

  /-- Exact `termSizeOpt` of `substOpt σ o`. -/
  theorem termSizeOpt_substOpt_eq :
      ∀ (σ : Nat → LLLTerm) (o : Option LLLTerm),
      termSizeOpt (substOpt σ o) = termSizeOpt o + substFullDeltaOpt (fun x => termSize (σ x) - 1) o
    | _, none => rfl
    | σ, some t => termSize_subst_eq σ t

  /-- Exact `termSizeList` of `substList σ ts`. -/
  theorem termSizeList_substList_eq :
      ∀ (σ : Nat → LLLTerm) (ts : List LLLTerm),
      termSizeList (substList σ ts) = termSizeList ts + substFullDeltaList (fun x => termSize (σ x) - 1) ts
    | _, [] => rfl
    | σ, t :: ts => by
        simp [substList, termSizeList, substFullDeltaList, termSize_subst_eq σ t,
          termSizeList_substList_eq σ ts]; omega
end

mutual
  /-- Pointwise upper bound on `boxDepth (subst σ t)`. -/
  theorem boxDepth_subst_le :
      ∀ (σ : Nat → LLLTerm) (t : LLLTerm) (D : Nat),
      (∀ x, occCount x t > 0 → boxDepth (σ x) ≤ D) → boxDepth t ≤ D → boxDepth (subst σ t) ≤ D
    | σ, .var x, D, hσ, _ => hσ x (by simp [occCount])
    | _, .unitVal, _, _, _ => Nat.zero_le _
    | σ, .letUnit s b, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        exact Nat.max_le.mpr
          ⟨boxDepth_subst_le σ s D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega),
           boxDepth_subst_le σ b D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega)⟩
    | σ, .lam _ b, D, hσ, hD => by
        apply boxDepth_subst_le (liftSubst 1 σ) b D _ hD
        intro x hx; cases x with
        | zero => simp [liftSubst, boxDepth]
        | succ y =>
            simp only [liftSubst, show ¬(y + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
              boxDepth_rename]
            exact hσ y (by simpa [occCount] using hx)
    | σ, .app fn a, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        exact Nat.max_le.mpr
          ⟨boxDepth_subst_le σ fn D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega),
           boxDepth_subst_le σ a D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega)⟩
    | σ, .pair a b, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        exact Nat.max_le.mpr
          ⟨boxDepth_subst_le σ a D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega),
           boxDepth_subst_le σ b D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega)⟩
    | σ, .letPair s b, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        refine Nat.max_le.mpr ⟨boxDepth_subst_le σ s D
            (fun x hx => hσ x (by simp [occCount]; omega)) (by omega), ?_⟩
        apply boxDepth_subst_le (liftSubst 2 σ) b D _ (by omega)
        intro x hx; cases x with
        | zero => simp [liftSubst, boxDepth]
        | succ x' =>
            cases x' with
            | zero => simp [liftSubst, boxDepth]
            | succ y =>
                have hlt : ¬(y + 1 + 1 < 2) := by omega
                have hsub : y + 1 + 1 - 2 = y := by omega
                have hocc : occCount (y + 1 + 1) b = occCount (y + 2) b := rfl
                simp only [liftSubst, hlt, ↓reduceIte, hsub, boxDepth_rename]
                exact hσ y (by simp only [occCount]; rw [← hocc]; omega)
    | σ, .inl _ v, D, hσ, hD => boxDepth_subst_le σ v D hσ hD
    | σ, .inr _ v, D, hσ, hD => boxDepth_subst_le σ v D hσ hD
    | σ, .caseSum env s _ _, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        exact Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨boxDepthList_substList_le σ env D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega),
           boxDepth_subst_le σ s D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega)⟩,
          Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    | σ, .tLam b, D, hσ, hD => by
        apply boxDepth_subst_le (fun x => tyShiftTerm (σ x)) b D _ hD
        intro x hx
        have h := hσ x (by simpa [occCount] using hx)
        simpa [tyShiftTerm, (termSize_boxDepth_tySubstTerm _ (σ x)).2] using h
    | σ, .tApp fn _, D, hσ, hD => boxDepth_subst_le σ fn D hσ hD
    | σ, .lightProm arg? _, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        exact Nat.max_le.mpr ⟨boxDepthOpt_substOpt_le σ arg? D hσ (by omega), by omega⟩
    | σ, .paraProm args _, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        exact Nat.max_le.mpr ⟨boxDepthList_substList_le σ args D hσ (by omega), by omega⟩
    | σ, .weakenBang s b, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        exact Nat.max_le.mpr
          ⟨boxDepth_subst_le σ s D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega),
           boxDepth_subst_le σ b D (fun x hx => hσ x (by simp [occCount]; omega)) (by omega)⟩
    | σ, .contractBang s b, D, hσ, hD => by
        simp only [boxDepth] at hD ⊢
        refine Nat.max_le.mpr ⟨boxDepth_subst_le σ s D
            (fun x hx => hσ x (by simp [occCount]; omega)) (by omega), ?_⟩
        apply boxDepth_subst_le (liftSubst 2 σ) b D _ (by omega)
        intro x hx; cases x with
        | zero => simp [liftSubst, boxDepth]
        | succ x' =>
            cases x' with
            | zero => simp [liftSubst, boxDepth]
            | succ y =>
                have hlt : ¬(y + 1 + 1 < 2) := by omega
                have hsub : y + 1 + 1 - 2 = y := by omega
                have hocc : occCount (y + 1 + 1) b = occCount (y + 2) b := rfl
                simp only [liftSubst, hlt, ↓reduceIte, hsub, boxDepth_rename]
                exact hσ y (by simp only [occCount]; rw [← hocc]; omega)

  /-- Optional subterm version of `boxDepth_subst_le`. -/
  theorem boxDepthOpt_substOpt_le :
      ∀ (σ : Nat → LLLTerm) (o : Option LLLTerm) (D : Nat),
      (∀ x, occCountOpt x o > 0 → boxDepth (σ x) ≤ D) →
      boxDepthOpt o ≤ D → boxDepthOpt (substOpt σ o) ≤ D
    | _, none, _, _, _ => Nat.zero_le _
    | σ, some t, D, hσ, hD => boxDepth_subst_le σ t D hσ hD

  /-- List version of `boxDepth_subst_le`. -/
  theorem boxDepthList_substList_le :
      ∀ (σ : Nat → LLLTerm) (ts : List LLLTerm) (D : Nat),
      (∀ x, occCountList x ts > 0 → boxDepth (σ x) ≤ D) →
      boxDepthList ts ≤ D → boxDepthList (substList σ ts) ≤ D
    | _, [], _, _, _ => Nat.zero_le _
    | σ, t :: ts, D, hσ, hD => by
        simp only [boxDepthList] at hD ⊢
        exact Nat.max_le.mpr
          ⟨boxDepth_subst_le σ t D (fun x hx => hσ x (by simp [occCountList]; omega)) (by omega),
           boxDepthList_substList_le σ ts D (fun x hx => hσ x (by simp [occCountList]; omega)) (by omega)⟩
end

/-- Term substitution function for `substTop`. -/
def substTopSigma (v : LLLTerm) : Nat → LLLTerm
  | 0 => v
  | y + 1 => .var y

/-- `substTop v b` agrees with `subst (substTopSigma v) b`. -/
theorem substTop_eq_subst (v b : LLLTerm) : substTop v b = subst (substTopSigma v) b := by
  congr 1

/-- Term substitution function for `substPair`. -/
def substPairSigma (v₀ v₁ : LLLTerm) : Nat → LLLTerm
  | 0 => v₀
  | 1 => v₁
  | y + 2 => .var y

/-- `substPair v₀ v₁ u` agrees with `subst (substPairSigma v₀ v₁) u`. -/
theorem substPair_eq_subst (v₀ v₁ u : LLLTerm) :
    substPair v₀ v₁ u = subst (substPairSigma v₀ v₁) u := by
  congr 1

/-- Term substitution function for `substContract1`. -/
def substContract1Sigma (v₀ v₁ : LLLTerm) : Nat → LLLTerm
  | 0 => v₀
  | 1 => v₁
  | y + 2 => .var (y + 2)

/-- `substContract1 v₀ v₁ u` agrees with `subst (substContract1Sigma v₀ v₁) u`. -/
theorem substContract1_eq_subst (v₀ v₁ u : LLLTerm) :
    substContract1 v₀ v₁ u = subst (substContract1Sigma v₀ v₁) u := by
  congr 1

/-- `substTop v b` increases `termSize` by at most `termSize v - 1` when `occCount 0 b ≤ 1`. -/
theorem termSize_substTop_le (v b : LLLTerm) (hocc : occCount 0 b ≤ 1) :
    termSize (substTop v b) ≤ termSize b + (termSize v - 1) := by
  rw [substTop_eq_subst, termSize_subst_eq]
  have hbnd := substFullDelta_le_sumFin 1 (fun x => termSize (substTopSigma v x) - 1)
    (fun x hx => by cases x with | zero => omega | succ y => simp [substTopSigma, termSize]) b
  simp only [sumFin] at hbnd
  have hev0 : substTopSigma v 0 = v := rfl
  rw [hev0] at hbnd
  have h1 : occCount 0 b * (termSize v - 1) ≤ termSize v - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ hocc) (by omega)
  omega

/-- `substPair v₀ v₁ u` increases `termSize` by at most `(termSize v₀ - 1) + (termSize v₁ - 1)`. -/
theorem termSize_substPair_le (v₀ v₁ u : LLLTerm) (h0 : occCount 0 u ≤ 1) (h1 : occCount 1 u ≤ 1) :
    termSize (substPair v₀ v₁ u) ≤ termSize u + (termSize v₀ - 1) + (termSize v₁ - 1) := by
  rw [substPair_eq_subst, termSize_subst_eq]
  have hbnd := substFullDelta_le_sumFin 2 (fun x => termSize (substPairSigma v₀ v₁ x) - 1)
    (fun x hx => by
      cases x with
      | zero => omega
      | succ x' => cases x' with | zero => omega | succ y => simp [substPairSigma, termSize]) u
  simp only [sumFin, Nat.zero_add] at hbnd
  have hev0 : substPairSigma v₀ v₁ 0 = v₀ := rfl
  have hev1 : substPairSigma v₀ v₁ 1 = v₁ := rfl
  rw [hev0, hev1] at hbnd
  have a0 : occCount 0 u * (termSize v₀ - 1) ≤ termSize v₀ - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ h0) (by omega)
  have a1 : occCount 1 u * (termSize v₁ - 1) ≤ termSize v₁ - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ h1) (by omega)
  omega

/-- `substContract1 v₀ v₁ u` increases `termSize` by at most `(termSize v₀ - 1) + (termSize v₁ - 1)`. -/
theorem termSize_substContract1_le (v₀ v₁ u : LLLTerm) (h0 : occCount 0 u ≤ 1) (h1 : occCount 1 u ≤ 1) :
    termSize (substContract1 v₀ v₁ u) ≤ termSize u + (termSize v₀ - 1) + (termSize v₁ - 1) := by
  rw [substContract1_eq_subst, termSize_subst_eq]
  have hbnd := substFullDelta_le_sumFin 2 (fun x => termSize (substContract1Sigma v₀ v₁ x) - 1)
    (fun x hx => by
      cases x with
      | zero => omega
      | succ x' => cases x' with | zero => omega | succ y => simp [substContract1Sigma, termSize]) u
  simp only [sumFin, Nat.zero_add] at hbnd
  have hev0 : substContract1Sigma v₀ v₁ 0 = v₀ := rfl
  have hev1 : substContract1Sigma v₀ v₁ 1 = v₁ := rfl
  rw [hev0, hev1] at hbnd
  have a0 : occCount 0 u * (termSize v₀ - 1) ≤ termSize v₀ - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ h0) (by omega)
  have a1 : occCount 1 u * (termSize v₁ - 1) ≤ termSize v₁ - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ h1) (by omega)
  omega

/-- Helper bounding `sumFin vs.length` over indexed term sizes in `vs`. -/
theorem sumFin_termSize_vs_le (vs : List LLLTerm) :
    sumFin vs.length (fun i =>
      termSize (if h : i < vs.length then vs[i] else .var (i - vs.length)) - 1) ≤ termSizeList vs := by
  induction vs with
  | nil => simp [sumFin, termSizeList]
  | cons w ws ih =>
      simp only [List.length_cons, sumFin, termSizeList]
      have h0 : termSize ((w :: ws)[0]) - 1 ≤ termSize w := by simp
      have htail :
          sumFin ws.length (fun i =>
            termSize (if h : i + 1 < ws.length + 1 then (w :: ws)[i + 1]
              else .var (i + 1 - (ws.length + 1))) - 1) ≤ termSizeList ws := by
        refine Nat.le_trans (sumFin_le (fun j hj => ?_)) ih
        simp [hj]
      have h0' :
          termSize (if h : 0 < ws.length + 1 then (w :: ws)[0]
            else .var (0 - (ws.length + 1))) - 1 ≤ termSize w := by simp
      omega

/-- `substPrefix vs u` adds at most `termSizeList vs` when every `i < vs.length` occurs linearly. -/
theorem termSize_substPrefix_le (vs : List LLLTerm) (u : LLLTerm)
    (hi : ∀ i, i < vs.length → occCount i u ≤ 1) :
    termSize (substPrefix vs u) ≤ termSize u + termSizeList vs := by
  have hdef : substPrefix vs u =
      subst (fun x => if h : x < vs.length then vs[x] else .var (x - vs.length)) u := rfl
  rw [hdef, termSize_subst_eq]
  have hbnd := substFullDelta_le_sumFin vs.length
    (fun x => termSize (if h : x < vs.length then vs[x] else .var (x - vs.length)) - 1)
    (fun x hx => by simp [Nat.not_lt_of_ge hx, termSize]) u
  have hlin : sumFin vs.length (fun i => occCount i u *
      (termSize (if h : i < vs.length then vs[i] else .var (i - vs.length)) - 1)) ≤
      sumFin vs.length (fun i =>
        termSize (if h : i < vs.length then vs[i] else .var (i - vs.length)) - 1) := by
    apply sumFin_le
    intro i hlt
    exact Nat.le_trans (Nat.mul_le_mul_right _ (hi i hlt)) (by omega)
  have hvs := sumFin_termSize_vs_le vs
  omega

/-- `substSplice i m v b` increases `termSize` by at most `termSize v - 1` when `occCount i b ≤ 1`. -/
theorem termSize_substSplice_le (i m : Nat) (v b : LLLTerm) (hi : occCount i b ≤ 1) :
    termSize (substSplice i m v b) ≤ termSize b + (termSize v - 1) := by
  rw [substSplice, termSize_subst_eq]
  have hbnd := substFullDelta_le_sumFin (i + 1)
    (fun x => termSize (if x < i then .var x else if x == i then rename (fun y => y + i) v
      else .var (x - 1 + m)) - 1)
    (fun x hx => by
      have h1 : ¬(x < i) := by omega
      have h2 : (x == i) = false := beq_false_of_ne (by omega)
      simp [h1, h2, termSize]) b
  have hsingle : sumFin (i + 1) (fun j => occCount j b *
      (termSize (if j < i then .var j else if j == i then rename (fun y => y + i) v
        else .var (j - 1 + m)) - 1)) ≤ termSize v - 1 := by
    have hle : sumFin (i + 1) (fun j => occCount j b *
        (termSize (if j < i then .var j else if j == i then rename (fun y => y + i) v
          else .var (j - 1 + m)) - 1)) ≤
        sumFin (i + 1) (fun j => if i == j then termSize v - 1 else 0) := by
      apply sumFin_le; intro j hj
      by_cases hji : j = i
      · subst hji; simp [termSize_rename]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hi) (by omega)
      · have hne : (i == j) = false := beq_false_of_ne (Ne.symm hji)
        have hlt : j < i := by omega
        simp [hlt, termSize, hne]
    exact Nat.le_trans hle sumFin_single_ite
  omega

/-- Element bound for `boxDepthList`. -/
theorem boxDepthList_getElem_le (env : List LLLTerm) (j : Nat) (hj : j < env.length) :
    boxDepth env[j] ≤ boxDepthList env := by
  induction env generalizing j with
  | nil => contradiction
  | cons e es ih =>
      cases j with
      | zero => simp only [List.getElem_cons_zero, boxDepthList]; exact Nat.le_max_left _ _
      | succ j' =>
          simp only [List.getElem_cons_succ, boxDepthList]
          exact Nat.le_trans (ih j' (Nat.lt_of_succ_lt_succ hj)) (Nat.le_max_right _ _)

mutual
  /-- Every `LLLStep` preserves or decreases `boxDepth`. -/
  theorem lllStep_preserves_boxDepth : ∀ {t t' : LLLTerm}, LLLStep t t' → boxDepth t' ≤ boxDepth t
    | _, _, .betaUnit _ => by simp [boxDepth]
    | _, _, .betaLolli _ b a _ => by
        simp only [boxDepth]
        apply boxDepth_subst_le
        · intro x _; cases x <;> simp [boxDepth, Nat.le_max_right]
        · exact Nat.le_max_left _ _
    | _, _, .betaTensor a b u _ _ => by
        simp only [boxDepth]
        apply boxDepth_subst_le
        · intro x _; rcases x with _ | _ | y
          · simp; omega
          · simp; omega
          · simp [boxDepth]
        · exact Nat.le_max_right _ _
    | _, _, .betaOplusL env ty v u₁ u₂ _ _ _ => by
        simp only [boxDepth]
        apply boxDepth_subst_le
        · intro x _
          by_cases hx : x < (v :: env).length
          · simp only [hx, ↓reduceDIte]
            cases x with
            | zero => simp; omega
            | succ j =>
                have hj : j < env.length := Nat.lt_of_succ_lt_succ hx
                have hel := boxDepthList_getElem_le env j hj
                have : boxDepth (v :: env)[j + 1] ≤ boxDepthList env := hel
                omega
          · have hnot : ¬(x < env.length + 1) := by simpa using hx
            simp [hnot, boxDepth]
        · omega
    | _, _, .betaOplusR env ty v u₁ u₂ _ _ _ => by
        simp only [boxDepth]
        apply boxDepth_subst_le
        · intro x _
          by_cases hx : x < (v :: env).length
          · simp only [hx, ↓reduceDIte]
            cases x with
            | zero => simp; omega
            | succ j =>
                have hj : j < env.length := Nat.lt_of_succ_lt_succ hx
                have hel := boxDepthList_getElem_le env j hj
                have : boxDepth (v :: env)[j + 1] ≤ boxDepthList env := hel
                omega
          · have hnot : ¬(x < env.length + 1) := by simpa using hx
            simp [hnot, boxDepth]
        · omega
    | _, _, .betaForall b ty => by
        simp [boxDepth, tySubstTermTop, (termSize_boxDepth_tySubstTerm _ b).2]
    | _, _, .betaWeaken0 _ _ => by simp [boxDepth, boxDepthOpt]; omega
    | _, _, .betaWeaken1 _ _ _ => by simp [boxDepth, boxDepthOpt]; omega
    | _, _, .betaContract0 _ _ _ _ _ => by
        simp only [boxDepth, boxDepthOpt]
        apply boxDepth_subst_le
        · intro x _; rcases x with _ | _ | y <;> simp [boxDepth, boxDepthOpt] <;> omega
        · exact Nat.le_max_right _ _
    | _, _, .betaContract1 _ _ _ _ _ _ _ => by
        simp only [boxDepth, boxDepthOpt]
        refine Nat.max_le.mpr ⟨by omega, ?_⟩
        apply boxDepth_subst_le
        · intro x _; rcases x with _ | _ | y <;> simp [boxDepth, boxDepthOpt] <;> omega
        · omega
    | _, _, .betaLightLight0 b₀ b _ _ _ => by
        simp only [boxDepth, boxDepthOpt]
        have hsub : boxDepth (substTop b₀ b) ≤ max (boxDepth b₀) (boxDepth b) :=
          boxDepth_subst_le _ b _ (fun x _ => by cases x <;> simp [boxDepth, Nat.le_max_left])
            (Nat.le_max_right _ _)
        omega
    | _, _, .betaLightLight1 _ b₀ b _ _ _ _ => by
        simp only [boxDepth, boxDepthOpt]
        have hsub : boxDepth (substTop b₀ b) ≤ max (boxDepth b₀) (boxDepth b) :=
          boxDepth_subst_le _ b _ (fun x _ => by cases x <;> simp [boxDepth, Nat.le_max_left])
            (Nat.le_max_right _ _)
        omega
    | _, _, .betaParaLight0 vs₁ vs₂ b₀ b _ _ => by
        simp only [boxDepth, boxDepthList_append, boxDepthList, boxDepthOpt]
        have hsub : boxDepth (substSplice vs₁.length 0 b₀ b) ≤ max (boxDepth b₀) (boxDepth b) :=
          boxDepth_subst_le _ b _ (fun x _ => by
            by_cases hx : x < vs₁.length
            · simp [hx, boxDepth]
            · by_cases heq : x = vs₁.length
              · subst heq; simp [hx, boxDepth_rename]; omega
              · simp [hx, beq_false_of_ne heq, boxDepth]) (Nat.le_max_right _ _)
        omega
    | _, _, .betaParaLight1 vs₁ vs₂ _ b₀ b _ _ _ => by
        simp only [boxDepth, boxDepthList_append, boxDepthList, boxDepthOpt]
        have hsub : boxDepth (substSplice vs₁.length 1 b₀ b) ≤ max (boxDepth b₀) (boxDepth b) :=
          boxDepth_subst_le _ b _ (fun x _ => by
            by_cases hx : x < vs₁.length
            · simp [hx, boxDepth]
            · by_cases heq : x = vs₁.length
              · subst heq; simp [hx, boxDepth_rename]; omega
              · simp [hx, beq_false_of_ne heq, boxDepth]) (Nat.le_max_right _ _)
        omega
    | _, _, .betaParaPara vs₁ vs₂ iargs b₀ b _ _ _ => by
        simp only [boxDepth, boxDepthList_append, boxDepthList]
        have hsub : boxDepth (substSplice vs₁.length iargs.length b₀ b) ≤
            max (boxDepth b₀) (boxDepth b) :=
          boxDepth_subst_le _ b _ (fun x _ => by
            by_cases hx : x < vs₁.length
            · simp [hx, boxDepth]
            · by_cases heq : x = vs₁.length
              · subst heq; simp [hx, boxDepth_rename]; omega
              · simp [hx, beq_false_of_ne heq, boxDepth]) (Nat.le_max_right _ _)
        omega
    | _, _, .commLetUnitWeak _ _ _ => by simp [boxDepth, Nat.max_assoc]
    | _, _, .commLetUnitCont _ _ _ => by simp [boxDepth, boxDepth_rename, Nat.max_assoc]
    | _, _, .commAppWeak _ _ _ => by simp [boxDepth, Nat.max_assoc]
    | _, _, .commAppCont _ _ _ => by simp [boxDepth, boxDepth_rename, Nat.max_assoc]
    | _, _, .commLetPairWeak _ _ _ => by simp [boxDepth, Nat.max_assoc]
    | _, _, .commLetPairCont _ _ _ => by simp [boxDepth, boxDepth_rename, Nat.max_assoc]
    | _, _, .commCaseSumWeak _ _ _ _ _ => by simp [boxDepth]; omega
    | _, _, .commCaseSumCont _ _ _ _ _ => by simp [boxDepth, boxDepthList_renameList]; omega
    | _, _, .commTAppWeak _ _ _ => by simp [boxDepth]
    | _, _, .commTAppCont _ _ _ => by simp [boxDepth]
    | _, _, .commWeakWeak _ _ _ => by simp [boxDepth, Nat.max_assoc]
    | _, _, .commWeakCont _ _ _ => by simp [boxDepth, boxDepth_rename, Nat.max_assoc]
    | _, _, .commContWeak _ _ _ => by simp [boxDepth, Nat.max_assoc]
    | _, _, .commContCont _ _ _ => by simp [boxDepth, boxDepth_rename, Nat.max_assoc]
    | _, _, .stepLetUnitL h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepLetUnitR h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepLam h => by simpa [boxDepth] using lllStep_preserves_boxDepth h
    | _, _, .stepAppL h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepAppR h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepPairL h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepPairR h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepLetPairL h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepLetPairR h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepInl h => by simpa [boxDepth] using lllStep_preserves_boxDepth h
    | _, _, .stepInr h => by simpa [boxDepth] using lllStep_preserves_boxDepth h
    | _, _, .stepCaseEnv h => by have := lllStepList_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepCaseScrut h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepCaseL h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepCaseR h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepTLam h => by simpa [boxDepth] using lllStep_preserves_boxDepth h
    | _, _, .stepTApp h => by simpa [boxDepth] using lllStep_preserves_boxDepth h
    | _, _, .stepLightPromArg h => by
        have := lllStep_preserves_boxDepth h; simp [boxDepth, boxDepthOpt]; omega
    | _, _, .stepLightPromBody h => by
        have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepParaPromArgs h => by
        have := lllStepList_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepParaPromBody h => by
        have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepWeakenScrut h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepWeakenBody h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepContractScrut h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega
    | _, _, .stepContractBody h => by have := lllStep_preserves_boxDepth h; simp [boxDepth]; omega

  /-- List version of `lllStep_preserves_boxDepth`. -/
  theorem lllStepList_preserves_boxDepth :
      ∀ {ts ts' : List LLLTerm}, LLLStepList ts ts' → boxDepthList ts' ≤ boxDepthList ts
    | _, _, .head h => by have := lllStep_preserves_boxDepth h; simp [boxDepthList]; omega
    | _, _, .tail h => by have := lllStepList_preserves_boxDepth h; simp [boxDepthList]; omega
end

/-- Multi-step `LLLSteps` preserves or decreases `boxDepth`. -/
theorem lllSteps_preserves_boxDepth {t nf : LLLTerm} {n : Nat} (h : LLLSteps t n nf) :
    boxDepth nf ≤ boxDepth t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih => exact Nat.le_trans ih (lllStep_preserves_boxDepth hs)

/-! ### Phase `0a` Measure (`size0`, `wc0`, `sbs0`, `commSlack0`) -/

mutual
  /-- Depth-`0` AST size (does not descend into box bodies of `lightProm` or `paraProm`). -/
  def size0 : LLLTerm → Nat
    | .var _ => 1
    | .unitVal => 1
    | .letUnit s b => 1 + size0 s + size0 b
    | .lam _ b => 1 + size0 b
    | .app f a => 1 + size0 f + size0 a
    | .pair a b => 1 + size0 a + size0 b
    | .letPair s b => 1 + size0 s + size0 b
    | .inl _ v => 1 + size0 v
    | .inr _ v => 1 + size0 v
    | .caseSum env s u₁ u₂ => 1 + size0List env + size0 s + size0 u₁ + size0 u₂
    | .tLam b => 1 + size0 b
    | .tApp f _ => 1 + size0 f
    | .lightProm arg? _ => 1 + size0Opt arg?
    | .paraProm args _ => 1 + size0List args
    | .weakenBang s b => 1 + size0 s + size0 b
    | .contractBang s b => 1 + size0 s + size0 b

  /-- Optional subterm depth-`0` size. -/
  def size0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => size0 t

  /-- Sum of `size0` across a list. -/
  def size0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => size0 t + size0List ts
end

mutual
  /-- Count of depth-`0` `weakenBang` and `contractBang` nodes. -/
  def wc0 : LLLTerm → Nat
    | .var _ => 0
    | .unitVal => 0
    | .letUnit s b => wc0 s + wc0 b
    | .lam _ b => wc0 b
    | .app f a => wc0 f + wc0 a
    | .pair a b => wc0 a + wc0 b
    | .letPair s b => wc0 s + wc0 b
    | .inl _ v => wc0 v
    | .inr _ v => wc0 v
    | .caseSum env s u₁ u₂ => wc0List env + wc0 s + wc0 u₁ + wc0 u₂
    | .tLam b => wc0 b
    | .tApp f _ => wc0 f
    | .lightProm arg? _ => wc0Opt arg?
    | .paraProm args _ => wc0List args
    | .weakenBang s b => 1 + wc0 s + wc0 b
    | .contractBang s b => 1 + wc0 s + wc0 b

  /-- Optional subterm `wc0`. -/
  def wc0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => wc0 t

  /-- Sum of `wc0` across a list. -/
  def wc0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => wc0 t + wc0List ts
end

mutual
  /-- Sum of `size0 b` over all depth-`0` `weakenBang _ b` and `contractBang _ b` nodes. -/
  def sbs0 : LLLTerm → Nat
    | .var _ => 0
    | .unitVal => 0
    | .letUnit s b => sbs0 s + sbs0 b
    | .lam _ b => sbs0 b
    | .app f a => sbs0 f + sbs0 a
    | .pair a b => sbs0 a + sbs0 b
    | .letPair s b => sbs0 s + sbs0 b
    | .inl _ v => sbs0 v
    | .inr _ v => sbs0 v
    | .caseSum env s u₁ u₂ => sbs0List env + sbs0 s + sbs0 u₁ + sbs0 u₂
    | .tLam b => sbs0 b
    | .tApp f _ => sbs0 f
    | .lightProm arg? _ => sbs0Opt arg?
    | .paraProm args _ => sbs0List args
    | .weakenBang s b => sbs0 s + sbs0 b + size0 b
    | .contractBang s b => sbs0 s + sbs0 b + size0 b

  /-- Optional subterm `sbs0`. -/
  def sbs0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => sbs0 t

  /-- Sum of `sbs0` across a list. -/
  def sbs0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => sbs0 t + sbs0List ts
end

/-- Commutation slack at depth `0`: `wc0 t * size0 t - sbs0 t`. -/
def commSlack0 (t : LLLTerm) : Nat := wc0 t * size0 t - sbs0 t

/-- Phase `0a` potential: `size0 t + commSlack0 t`. -/
def meas0a (t : LLLTerm) : Nat := size0 t + commSlack0 t

/-- Append decompositions for `size0List`. -/
theorem size0List_append (xs ys : List LLLTerm) :
    size0List (xs ++ ys) = size0List xs + size0List ys := by
  induction xs with | nil => simp [size0List] | cons a xs ih => simp [size0List, ih, Nat.add_assoc]

/-- Append decomposition for `wc0List`. -/
theorem wc0List_append (xs ys : List LLLTerm) :
    wc0List (xs ++ ys) = wc0List xs + wc0List ys := by
  induction xs with | nil => simp [wc0List] | cons a xs ih => simp [wc0List, ih, Nat.add_assoc]

/-- Append decomposition for `sbs0List`. -/
theorem sbs0List_append (xs ys : List LLLTerm) :
    sbs0List (xs ++ ys) = sbs0List xs + sbs0List ys := by
  induction xs with | nil => simp [sbs0List] | cons a xs ih => simp [sbs0List, ih, Nat.add_assoc]

/-- Elementary bilinear monotonicity helper for `sbs0 ≤ wc0 * size0`. -/
theorem nat_mul_pair_le {b1 b2 w1 w2 s1 s2 s : Nat}
    (hb1 : b1 ≤ w1 * s1) (hb2 : b2 ≤ w2 * s2) (hs1 : s1 ≤ s) (hs2 : s2 ≤ s) :
    b1 + b2 ≤ (w1 + w2) * s := by
  have h1 : b1 ≤ w1 * s := Nat.le_trans hb1 (Nat.mul_le_mul_left w1 hs1)
  have h2 : b2 ≤ w2 * s := Nat.le_trans hb2 (Nat.mul_le_mul_left w2 hs2)
  rw [Nat.add_mul]; omega

/-- Elementary bilinear monotonicity helper for `weakenBang`/`contractBang`. -/
theorem nat_mul_wc_le {b1 b2 w1 w2 s1 s2 s : Nat}
    (hb1 : b1 ≤ w1 * s1) (hb2 : b2 ≤ w2 * s2) (hs1 : s1 ≤ s) (hs2 : s2 ≤ s) :
    b1 + b2 + s2 ≤ (1 + w1 + w2) * s := by
  have h1 : b1 ≤ w1 * s := Nat.le_trans hb1 (Nat.mul_le_mul_left w1 hs1)
  have h2 : b2 ≤ w2 * s := Nat.le_trans hb2 (Nat.mul_le_mul_left w2 hs2)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

mutual
  /-- Structural bounds relating `size0`, `wc0`, `sbs0`, and `termSize`. -/
  theorem size0_bounds : ∀ t : LLLTerm,
      1 ≤ size0 t ∧ size0 t ≤ termSize t ∧ 2 * wc0 t + 1 ≤ size0 t ∧ sbs0 t ≤ wc0 t * size0 t
    | .var _ => by simp [size0, termSize, wc0, sbs0]
    | .unitVal => by simp [size0, termSize, wc0, sbs0]
    | .letUnit s b => by
        have h1 := size0_bounds s; have h2 := size0_bounds b
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          nat_mul_pair_le h1.2.2.2 h2.2.2.2 (by omega) (by omega)⟩
    | .lam _ b => by
        have h := size0_bounds b; simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          Nat.le_trans h.2.2.2 (Nat.mul_le_mul_left _ (by omega))⟩
    | .app f a => by
        have h1 := size0_bounds f; have h2 := size0_bounds a
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          nat_mul_pair_le h1.2.2.2 h2.2.2.2 (by omega) (by omega)⟩
    | .pair a b => by
        have h1 := size0_bounds a; have h2 := size0_bounds b
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          nat_mul_pair_le h1.2.2.2 h2.2.2.2 (by omega) (by omega)⟩
    | .letPair s b => by
        have h1 := size0_bounds s; have h2 := size0_bounds b
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          nat_mul_pair_le h1.2.2.2 h2.2.2.2 (by omega) (by omega)⟩
    | .inl _ v => by
        have h := size0_bounds v; simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          Nat.le_trans h.2.2.2 (Nat.mul_le_mul_left _ (by omega))⟩
    | .inr _ v => by
        have h := size0_bounds v; simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          Nat.le_trans h.2.2.2 (Nat.mul_le_mul_left _ (by omega))⟩
    | .caseSum env s u₁ u₂ => by
        have he := size0List_bounds env; have hs := size0_bounds s
        have h1 := size0_bounds u₁; have h2 := size0_bounds u₂
        simp only [size0, termSize, wc0, sbs0]
        refine ⟨by omega, by omega, by omega, ?_⟩
        have hb1 := nat_mul_pair_le he.2.2 hs.2.2.2 (s := 1 + size0List env + size0 s + size0 u₁ + size0 u₂)
          (by omega) (by omega)
        have hb2 := nat_mul_pair_le h1.2.2.2 h2.2.2.2 (s := 1 + size0List env + size0 s + size0 u₁ + size0 u₂)
          (by omega) (by omega)
        have hm := nat_mul_pair_le hb1 hb2 (s := 1 + size0List env + size0 s + size0 u₁ + size0 u₂)
          (Nat.le_refl _) (Nat.le_refl _)
        have hw : (wc0List env + wc0 s) + (wc0 u₁ + wc0 u₂) = wc0List env + wc0 s + wc0 u₁ + wc0 u₂ := by
          omega
        rw [← hw]; exact Nat.le_trans (by omega) hm
    | .tLam b => by
        have h := size0_bounds b; simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          Nat.le_trans h.2.2.2 (Nat.mul_le_mul_left _ (by omega))⟩
    | .tApp f _ => by
        have h := size0_bounds f; simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          Nat.le_trans h.2.2.2 (Nat.mul_le_mul_left _ (by omega))⟩
    | .lightProm arg? b => by
        have ho := size0Opt_bounds arg?; have hb := termSize_pos b
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          Nat.le_trans ho.2.2 (Nat.mul_le_mul_left _ (by omega))⟩
    | .paraProm args b => by
        have ha := size0List_bounds args; have hb := termSize_pos b
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          Nat.le_trans ha.2.2 (Nat.mul_le_mul_left _ (by omega))⟩
    | .weakenBang s b => by
        have h1 := size0_bounds s; have h2 := size0_bounds b
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          nat_mul_wc_le h1.2.2.2 h2.2.2.2 (by omega) (by omega)⟩
    | .contractBang s b => by
        have h1 := size0_bounds s; have h2 := size0_bounds b
        simp only [size0, termSize, wc0, sbs0]
        exact ⟨by omega, by omega, by omega,
          nat_mul_wc_le h1.2.2.2 h2.2.2.2 (by omega) (by omega)⟩

  /-- Optional subterm version of `size0_bounds`. -/
  theorem size0Opt_bounds : ∀ o : Option LLLTerm,
      size0Opt o ≤ termSizeOpt o ∧ 2 * wc0Opt o ≤ size0Opt o ∧ sbs0Opt o ≤ wc0Opt o * size0Opt o
    | none => by simp [size0Opt, termSizeOpt, wc0Opt, sbs0Opt]
    | some t => by
        have h := size0_bounds t; simp only [size0Opt, termSizeOpt, wc0Opt, sbs0Opt]
        exact ⟨h.2.1, by omega, h.2.2.2⟩

  /-- List version of `size0_bounds`. -/
  theorem size0List_bounds : ∀ ts : List LLLTerm,
      size0List ts ≤ termSizeList ts ∧ 2 * wc0List ts ≤ size0List ts ∧
      sbs0List ts ≤ wc0List ts * size0List ts
    | [] => by simp [size0List, termSizeList, wc0List, sbs0List]
    | t :: ts => by
        have h1 := size0_bounds t; have h2 := size0List_bounds ts
        simp only [size0List, termSizeList, wc0List, sbs0List]
        exact ⟨by omega, by omega,
          nat_mul_pair_le h1.2.2.2 h2.2.2 (by omega) (by omega)⟩
end

/-- `meas0a t` is bounded quadratically in `termSize t`. -/
theorem meas0a_le_quad (t : LLLTerm) :
    meas0a t ≤ termSize t + termSize t * termSize t / 2 := by
  have hb := size0_bounds t
  have hmul : 2 * (wc0 t * size0 t) ≤ termSize t * termSize t := by
    have h2w : 2 * wc0 t ≤ size0 t := by omega
    calc
      2 * (wc0 t * size0 t) = (2 * wc0 t) * size0 t := (Nat.mul_assoc 2 (wc0 t) (size0 t)).symm
      _ ≤ size0 t * size0 t := Nat.mul_le_mul_right _ h2w
      _ ≤ termSize t * termSize t := Nat.mul_le_mul hb.2.1 hb.2.1
  have hdiv : wc0 t * size0 t ≤ termSize t * termSize t / 2 := by omega
  simp only [meas0a, commSlack0]
  omega

mutual
  /-- Renaming preserves `size0`, `wc0`, and `sbs0`. -/
  theorem size0_wc0_sbs0_rename (ρ : Nat → Nat) : ∀ t : LLLTerm,
      size0 (rename ρ t) = size0 t ∧ wc0 (rename ρ t) = wc0 t ∧ sbs0 (rename ρ t) = sbs0 t
    | .var _ => ⟨rfl, rfl, rfl⟩
    | .unitVal => ⟨rfl, rfl, rfl⟩
    | .letUnit s b => by
        have h1 := size0_wc0_sbs0_rename ρ s; have h2 := size0_wc0_sbs0_rename ρ b
        simp [rename, size0, wc0, sbs0, h1, h2]
    | .lam _ b => by
        have h := size0_wc0_sbs0_rename (liftRen 1 ρ) b; simp [rename, size0, wc0, sbs0, h]
    | .app f a => by
        have h1 := size0_wc0_sbs0_rename ρ f; have h2 := size0_wc0_sbs0_rename ρ a
        simp [rename, size0, wc0, sbs0, h1, h2]
    | .pair a b => by
        have h1 := size0_wc0_sbs0_rename ρ a; have h2 := size0_wc0_sbs0_rename ρ b
        simp [rename, size0, wc0, sbs0, h1, h2]
    | .letPair s b => by
        have h1 := size0_wc0_sbs0_rename ρ s; have h2 := size0_wc0_sbs0_rename (liftRen 2 ρ) b
        simp [rename, size0, wc0, sbs0, h1, h2]
    | .inl _ v => by have h := size0_wc0_sbs0_rename ρ v; simp [rename, size0, wc0, sbs0, h]
    | .inr _ v => by have h := size0_wc0_sbs0_rename ρ v; simp [rename, size0, wc0, sbs0, h]
    | .caseSum env s _ _ => by
        have he := size0_wc0_sbs0_renameList ρ env; have hs := size0_wc0_sbs0_rename ρ s
        simp [rename, size0, wc0, sbs0, he, hs]
    | .tLam b => by have h := size0_wc0_sbs0_rename ρ b; simp [rename, size0, wc0, sbs0, h]
    | .tApp f _ => by have h := size0_wc0_sbs0_rename ρ f; simp [rename, size0, wc0, sbs0, h]
    | .lightProm arg? _ => by
        have h := size0_wc0_sbs0_renameOpt ρ arg?; simp [rename, size0, wc0, sbs0, h]
    | .paraProm args _ => by
        have h := size0_wc0_sbs0_renameList ρ args; simp [rename, size0, wc0, sbs0, h]
    | .weakenBang s b => by
        have h1 := size0_wc0_sbs0_rename ρ s; have h2 := size0_wc0_sbs0_rename ρ b
        simp [rename, size0, wc0, sbs0, h1, h2]
    | .contractBang s b => by
        have h1 := size0_wc0_sbs0_rename ρ s; have h2 := size0_wc0_sbs0_rename (liftRen 2 ρ) b
        simp [rename, size0, wc0, sbs0, h1, h2]

  /-- Optional subterm version of `size0_wc0_sbs0_rename`. -/
  theorem size0_wc0_sbs0_renameOpt (ρ : Nat → Nat) : ∀ o : Option LLLTerm,
      size0Opt (renameOpt ρ o) = size0Opt o ∧
      wc0Opt (renameOpt ρ o) = wc0Opt o ∧ sbs0Opt (renameOpt ρ o) = sbs0Opt o
    | none => ⟨rfl, rfl, rfl⟩
    | some t => size0_wc0_sbs0_rename ρ t

  /-- List version of `size0_wc0_sbs0_rename`. -/
  theorem size0_wc0_sbs0_renameList (ρ : Nat → Nat) : ∀ ts : List LLLTerm,
      size0List (renameList ρ ts) = size0List ts ∧
      wc0List (renameList ρ ts) = wc0List ts ∧ sbs0List (renameList ρ ts) = sbs0List ts
    | [] => ⟨rfl, rfl, rfl⟩
    | t :: ts => by
        have h1 := size0_wc0_sbs0_rename ρ t; have h2 := size0_wc0_sbs0_renameList ρ ts
        simp [renameList, size0List, wc0List, sbs0List, h1, h2]
end

mutual
  /-- Type substitution preserves `size0`, `wc0`, and `sbs0`. -/
  theorem size0_wc0_sbs0_tySubstTerm (σ : Nat → LLLTy) : ∀ t : LLLTerm,
      size0 (tySubstTerm σ t) = size0 t ∧ wc0 (tySubstTerm σ t) = wc0 t ∧ sbs0 (tySubstTerm σ t) = sbs0 t
    | .var _ => ⟨rfl, rfl, rfl⟩
    | .unitVal => ⟨rfl, rfl, rfl⟩
    | .letUnit s b => by
        have h1 := size0_wc0_sbs0_tySubstTerm σ s; have h2 := size0_wc0_sbs0_tySubstTerm σ b
        simp [tySubstTerm, size0, wc0, sbs0, h1, h2]
    | .lam _ b => by
        have h := size0_wc0_sbs0_tySubstTerm σ b; simp [tySubstTerm, size0, wc0, sbs0, h]
    | .app f a => by
        have h1 := size0_wc0_sbs0_tySubstTerm σ f; have h2 := size0_wc0_sbs0_tySubstTerm σ a
        simp [tySubstTerm, size0, wc0, sbs0, h1, h2]
    | .pair a b => by
        have h1 := size0_wc0_sbs0_tySubstTerm σ a; have h2 := size0_wc0_sbs0_tySubstTerm σ b
        simp [tySubstTerm, size0, wc0, sbs0, h1, h2]
    | .letPair s b => by
        have h1 := size0_wc0_sbs0_tySubstTerm σ s; have h2 := size0_wc0_sbs0_tySubstTerm σ b
        simp [tySubstTerm, size0, wc0, sbs0, h1, h2]
    | .inl _ v => by
        have h := size0_wc0_sbs0_tySubstTerm σ v; simp [tySubstTerm, size0, wc0, sbs0, h]
    | .inr _ v => by
        have h := size0_wc0_sbs0_tySubstTerm σ v; simp [tySubstTerm, size0, wc0, sbs0, h]
    | .caseSum env s u₁ u₂ => by
        have he := size0_wc0_sbs0_tySubstTermList σ env; have hs := size0_wc0_sbs0_tySubstTerm σ s
        have h1 := size0_wc0_sbs0_tySubstTerm σ u₁; have h2 := size0_wc0_sbs0_tySubstTerm σ u₂
        simp [tySubstTerm, size0, wc0, sbs0, he, hs, h1, h2]
    | .tLam b => by
        have h := size0_wc0_sbs0_tySubstTerm (liftTySubst σ) b; simp [tySubstTerm, size0, wc0, sbs0, h]
    | .tApp f _ => by
        have h := size0_wc0_sbs0_tySubstTerm σ f; simp [tySubstTerm, size0, wc0, sbs0, h]
    | .lightProm arg? _ => by
        have h := size0_wc0_sbs0_tySubstTermOpt σ arg?; simp [tySubstTerm, size0, wc0, sbs0, h]
    | .paraProm args _ => by
        have h := size0_wc0_sbs0_tySubstTermList σ args; simp [tySubstTerm, size0, wc0, sbs0, h]
    | .weakenBang s b => by
        have h1 := size0_wc0_sbs0_tySubstTerm σ s; have h2 := size0_wc0_sbs0_tySubstTerm σ b
        simp [tySubstTerm, size0, wc0, sbs0, h1, h2]
    | .contractBang s b => by
        have h1 := size0_wc0_sbs0_tySubstTerm σ s; have h2 := size0_wc0_sbs0_tySubstTerm σ b
        simp [tySubstTerm, size0, wc0, sbs0, h1, h2]

  /-- Optional subterm version of `size0_wc0_sbs0_tySubstTerm`. -/
  theorem size0_wc0_sbs0_tySubstTermOpt (σ : Nat → LLLTy) : ∀ o : Option LLLTerm,
      size0Opt (tySubstTermOpt σ o) = size0Opt o ∧
      wc0Opt (tySubstTermOpt σ o) = wc0Opt o ∧ sbs0Opt (tySubstTermOpt σ o) = sbs0Opt o
    | none => ⟨rfl, rfl, rfl⟩
    | some t => size0_wc0_sbs0_tySubstTerm σ t

  /-- List version of `size0_wc0_sbs0_tySubstTerm`. -/
  theorem size0_wc0_sbs0_tySubstTermList (σ : Nat → LLLTy) : ∀ ts : List LLLTerm,
      size0List (tySubstTermList σ ts) = size0List ts ∧
      wc0List (tySubstTermList σ ts) = wc0List ts ∧
      sbs0List (tySubstTermList σ ts) = sbs0List ts
    | [] => ⟨rfl, rfl, rfl⟩
    | t :: ts => by
        have h1 := size0_wc0_sbs0_tySubstTerm σ t; have h2 := size0_wc0_sbs0_tySubstTermList σ ts
        simp [tySubstTermList, size0List, wc0List, sbs0List, h1, h2]
end

/-- Variable indicator count for `substFullDelta`. -/
def deltaCount (x : Nat) (t : LLLTerm) : Nat :=
  substFullDelta (fun y => if x == y then 1 else 0) t

/-- `deltaCount x t ≤ occCount x t` for every `x` and `t`. -/
theorem deltaCount_le_occCount (x : Nat) (t : LLLTerm) : deltaCount x t ≤ occCount x t := by
  have h := substFullDelta_le_sumFin (x + 1) (fun y => if x == y then 1 else 0)
    (fun y hy => by have hne : (x == y) = false := beq_false_of_ne (by omega); simp [hne]) t
  rw [sumFin_occ_beq_eq x (fun i => occCount i t)] at h
  exact h

/-- Helper: `deltaCount` under `shift0` binder shift. -/
theorem deltaCount_shift_lam (ty : LLLTy) (b : LLLTerm) (i : Nat) :
    deltaCount i (.lam ty b) = deltaCount (i + 1) b := by
  simp only [deltaCount, substFullDelta]
  congr 1; funext x; cases x <;> simp [shift0]

/-- Helper: `deltaCount` under double `shift0` (`letPair` / `contractBang`). -/
theorem deltaCount_shift_two_eq (i : Nat) :
    shift0 (shift0 (fun y => if i == y then 1 else 0)) = fun y => if i + 2 == y then 1 else 0 := by
  funext x; rcases x with _ | _ | y <;> simp [shift0]

mutual
  /-- Exact decomposition `substFullDelta f t = sumFin n (fun i => deltaCount i t * f i)` when `f`
  vanishes for `x ≥ n`. -/
  theorem substFullDelta_eq_sumFin_delta (n : Nat) (f : Nat → Nat) (hf : ∀ x, n ≤ x → f x = 0) :
      ∀ t : LLLTerm, substFullDelta f t = sumFin n (fun i => deltaCount i t * f i)
    | .var x => by
        by_cases hx : x < n
        · have heq : (fun i => deltaCount i (.var x) * f i) =
              (fun i => (if i == x then 1 else 0) * f i) := by
            funext i; by_cases hix : i = x <;>
              simp [deltaCount, substFullDelta, hix, beq_false_of_ne, Ne.symm]
          simp only [substFullDelta]
          rw [heq, sumFin_single_ite_eq hx f]
        · have hz : sumFin n (fun i => deltaCount i (.var x) * f i) = 0 := by
            clear hf; induction n generalizing x f with
            | zero => rfl
            | succ n ih =>
                have hne : ((0 : Nat) == x) = false := beq_false_of_ne (by omega)
                simp only [sumFin, deltaCount, substFullDelta, hne, Bool.false_eq_true, ↓reduceIte,
                  Nat.zero_mul, Nat.zero_add]
                have hsub :
                    (fun i => (if (i + 1 == x) = true then 1 else 0) * f (i + 1)) =
                    fun i => (if (i == x - 1) = true then 1 else 0) * f (i + 1) := by
                  funext i; cases x with | zero => omega | succ y => simp
                rw [hsub]
                simpa [deltaCount, substFullDelta] using ih (fun j => f (j + 1)) (x - 1) (by omega)
          simp [substFullDelta, hf x (Nat.le_of_not_lt hx), hz]
    | .unitVal => by simp [substFullDelta, deltaCount, sumFin_zero]
    | .letUnit s b => by
        have h1 := substFullDelta_eq_sumFin_delta n f hf s
        have h2 := substFullDelta_eq_sumFin_delta n f hf b
        simp [substFullDelta, deltaCount, Nat.add_mul, sumFin_add, h1, h2]
    | .lam ty b => by
        have hshift : ∀ x, n + 1 ≤ x → shift0 f x = 0 := by
          intro x hx; cases x with | zero => omega | succ y => exact hf y (by omega)
        have hb := substFullDelta_eq_sumFin_delta (n + 1) (shift0 f) hshift b
        have heq : sumFin (n + 1) (fun i => deltaCount i b * shift0 f i) =
            sumFin n (fun i => deltaCount i (.lam ty b) * f i) := by
          simp only [sumFin, shift0, Nat.mul_zero, Nat.zero_add]
          congr 1; funext i; rw [deltaCount_shift_lam]
        simpa [substFullDelta, heq] using hb
    | .app fn a => by
        have h1 := substFullDelta_eq_sumFin_delta n f hf fn
        have h2 := substFullDelta_eq_sumFin_delta n f hf a
        simp [substFullDelta, deltaCount, Nat.add_mul, sumFin_add, h1, h2]
    | .pair a b => by
        have h1 := substFullDelta_eq_sumFin_delta n f hf a
        have h2 := substFullDelta_eq_sumFin_delta n f hf b
        simp [substFullDelta, deltaCount, Nat.add_mul, sumFin_add, h1, h2]
    | .letPair s b => by
        have hshift : ∀ x, n + 2 ≤ x → shift0 (shift0 f) x = 0 := by
          intro x hx; rcases x with _ | _ | y <;> first | omega | rfl | exact hf y (by omega)
        have h1 := substFullDelta_eq_sumFin_delta n f hf s
        have h2 := substFullDelta_eq_sumFin_delta (n + 2) (shift0 (shift0 f)) hshift b
        have h1' : sumFin n (fun i => deltaCount i (.letPair s b) * f i) =
            sumFin n (fun i => deltaCount i s * f i) +
            sumFin n (fun i => deltaCount (i + 2) b * f i) := by
          simp only [deltaCount, substFullDelta, deltaCount_shift_two_eq, Nat.add_mul, sumFin_add]
        have heq2 : sumFin (n + 2) (fun i => deltaCount i b * shift0 (shift0 f) i) =
            sumFin n (fun i => deltaCount (i + 2) b * f i) := by simp [sumFin, shift0]
        simp only [substFullDelta]; rw [h1, h2, heq2, h1']
    | .inl _ v => substFullDelta_eq_sumFin_delta n f hf v
    | .inr _ v => substFullDelta_eq_sumFin_delta n f hf v
    | .caseSum env s _ _ => by
        have h1 := substFullDeltaList_eq_sumFin_delta n f hf env
        have h2 := substFullDelta_eq_sumFin_delta n f hf s
        simp [substFullDelta, deltaCount, Nat.add_mul, sumFin_add, h1, h2]
    | .tLam b => substFullDelta_eq_sumFin_delta n f hf b
    | .tApp fn _ => substFullDelta_eq_sumFin_delta n f hf fn
    | .lightProm arg? _ => substFullDeltaOpt_eq_sumFin_delta n f hf arg?
    | .paraProm args _ => substFullDeltaList_eq_sumFin_delta n f hf args
    | .weakenBang s b => by
        have h1 := substFullDelta_eq_sumFin_delta n f hf s
        have h2 := substFullDelta_eq_sumFin_delta n f hf b
        simp [substFullDelta, deltaCount, Nat.add_mul, sumFin_add, h1, h2]
    | .contractBang s b => by
        have hshift : ∀ x, n + 2 ≤ x → shift0 (shift0 f) x = 0 := by
          intro x hx; rcases x with _ | _ | y <;> first | omega | rfl | exact hf y (by omega)
        have h1 := substFullDelta_eq_sumFin_delta n f hf s
        have h2 := substFullDelta_eq_sumFin_delta (n + 2) (shift0 (shift0 f)) hshift b
        have h1' : sumFin n (fun i => deltaCount i (.contractBang s b) * f i) =
            sumFin n (fun i => deltaCount i s * f i) +
            sumFin n (fun i => deltaCount (i + 2) b * f i) := by
          simp only [deltaCount, substFullDelta, deltaCount_shift_two_eq, Nat.add_mul, sumFin_add]
        have heq2 : sumFin (n + 2) (fun i => deltaCount i b * shift0 (shift0 f) i) =
            sumFin n (fun i => deltaCount (i + 2) b * f i) := by simp [sumFin, shift0]
        simp only [substFullDelta]; rw [h1, h2, heq2, h1']

  /-- Optional subterm version of `substFullDelta_eq_sumFin_delta`. -/
  theorem substFullDeltaOpt_eq_sumFin_delta (n : Nat) (f : Nat → Nat) (hf : ∀ x, n ≤ x → f x = 0) :
      ∀ o : Option LLLTerm, substFullDeltaOpt f o =
        sumFin n (fun i => substFullDeltaOpt (fun y => if i == y then 1 else 0) o * f i)
    | none => by simp [substFullDeltaOpt, sumFin_zero]
    | some t => substFullDelta_eq_sumFin_delta n f hf t

  /-- List version of `substFullDelta_eq_sumFin_delta`. -/
  theorem substFullDeltaList_eq_sumFin_delta (n : Nat) (f : Nat → Nat) (hf : ∀ x, n ≤ x → f x = 0) :
      ∀ ts : List LLLTerm, substFullDeltaList f ts =
        sumFin n (fun i => substFullDeltaList (fun y => if i == y then 1 else 0) ts * f i)
    | [] => by simp [substFullDeltaList, sumFin_zero]
    | t :: ts => by
        have h1 := substFullDelta_eq_sumFin_delta n f hf t
        have h2 := substFullDeltaList_eq_sumFin_delta n f hf ts
        simp [substFullDeltaList, deltaCount, Nat.add_mul, sumFin_add, h1, h2]
end

/-- `liftSubst 1` shift identities for `size0`, `wc0`, `sbs0`. -/
theorem size0_wc0_sbs0_liftSubst_one (σ : Nat → LLLTerm) (x : Nat) :
    (size0 (liftSubst 1 σ x) - 1 = shift0 (fun y => size0 (σ y) - 1) x) ∧
    (wc0 (liftSubst 1 σ x) = shift0 (fun y => wc0 (σ y)) x) ∧
    (sbs0 (liftSubst 1 σ x) = shift0 (fun y => sbs0 (σ y)) x) := by
  cases x with
  | zero => simp [liftSubst, shift0, size0, wc0, sbs0]
  | succ y =>
      have h := size0_wc0_sbs0_rename (fun z => z + 1) (σ y)
      have hlt : ¬(y + 1 < 1) := by omega
      simp [liftSubst, shift0, hlt, h]

/-- `liftSubst 2` shift identities for `size0`, `wc0`, `sbs0`. -/
theorem size0_wc0_sbs0_liftSubst_two (σ : Nat → LLLTerm) (x : Nat) :
    (size0 (liftSubst 2 σ x) - 1 = shift0 (shift0 (fun y => size0 (σ y) - 1)) x) ∧
    (wc0 (liftSubst 2 σ x) = shift0 (shift0 (fun y => wc0 (σ y))) x) ∧
    (sbs0 (liftSubst 2 σ x) = shift0 (shift0 (fun y => sbs0 (σ y))) x) := by
  cases x with
  | zero => simp [liftSubst, shift0, size0, wc0, sbs0]
  | succ x' =>
      cases x' with
      | zero => simp [liftSubst, shift0, size0, wc0, sbs0]
      | succ y =>
          have h := size0_wc0_sbs0_rename (fun z => z + 2) (σ y)
          have hlt : ¬(y + 1 + 1 < 2) := by omega
          have hsub : y + 1 + 1 - 2 = y := by omega
          simp [liftSubst, shift0, hlt, hsub, h]

mutual
  /-- Exact `size0`, `wc0`, and lower bound on `sbs0` for `subst σ t`. -/
  theorem size0_wc0_sbs0_subst :
      ∀ (σ : Nat → LLLTerm) (t : LLLTerm),
      size0 (subst σ t) = size0 t + substFullDelta (fun x => size0 (σ x) - 1) t ∧
      wc0 (subst σ t) = wc0 t + substFullDelta (fun x => wc0 (σ x)) t ∧
      sbs0 t + substFullDelta (fun x => sbs0 (σ x)) t ≤ sbs0 (subst σ t)
    | σ, .var x => by
        have hb := size0_bounds (σ x); simp [subst, size0, wc0, sbs0, substFullDelta]; omega
    | _, .unitVal => ⟨rfl, rfl, Nat.le_refl 0⟩
    | σ, .letUnit s b => by
        have h1 := size0_wc0_sbs0_subst σ s; have h2 := size0_wc0_sbs0_subst σ b
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .lam _ b => by
        have hb := size0_wc0_sbs0_subst (liftSubst 1 σ) b
        have e1 : (fun x => size0 (liftSubst 1 σ x) - 1) = shift0 (fun y => size0 (σ y) - 1) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_one σ x).1
        have e2 : (fun x => wc0 (liftSubst 1 σ x)) = shift0 (fun y => wc0 (σ y)) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_one σ x).2.1
        have e3 : (fun x => sbs0 (liftSubst 1 σ x)) = shift0 (fun y => sbs0 (σ y)) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_one σ x).2.2
        simp only [subst, size0, wc0, sbs0, substFullDelta]
        rw [e1, e2, e3] at hb; refine ⟨by omega, by omega, by omega⟩
    | σ, .app fn a => by
        have h1 := size0_wc0_sbs0_subst σ fn; have h2 := size0_wc0_sbs0_subst σ a
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .pair a b => by
        have h1 := size0_wc0_sbs0_subst σ a; have h2 := size0_wc0_sbs0_subst σ b
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .letPair s b => by
        have hs := size0_wc0_sbs0_subst σ s; have hb := size0_wc0_sbs0_subst (liftSubst 2 σ) b
        have e1 : (fun x => size0 (liftSubst 2 σ x) - 1) =
            shift0 (shift0 (fun y => size0 (σ y) - 1)) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_two σ x).1
        have e2 : (fun x => wc0 (liftSubst 2 σ x)) = shift0 (shift0 (fun y => wc0 (σ y))) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_two σ x).2.1
        have e3 : (fun x => sbs0 (liftSubst 2 σ x)) = shift0 (shift0 (fun y => sbs0 (σ y))) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_two σ x).2.2
        simp only [subst, size0, wc0, sbs0, substFullDelta]
        rw [e1, e2, e3] at hb; refine ⟨by omega, by omega, by omega⟩
    | σ, .inl _ v => by
        have h := size0_wc0_sbs0_subst σ v
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .inr _ v => by
        have h := size0_wc0_sbs0_subst σ v
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .caseSum env s _ _ => by
        have he := size0_wc0_sbs0_substList σ env; have hs := size0_wc0_sbs0_subst σ s
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .tLam b => by
        have hb := size0_wc0_sbs0_subst (fun x => tyShiftTerm (σ x)) b
        have e1 : (fun x => size0 (tyShiftTerm (σ x)) - 1) = fun x => size0 (σ x) - 1 := by
          funext x; simp [tyShiftTerm, (size0_wc0_sbs0_tySubstTerm _ (σ x)).1]
        have e2 : (fun x => wc0 (tyShiftTerm (σ x))) = fun x => wc0 (σ x) := by
          funext x; simp [tyShiftTerm, (size0_wc0_sbs0_tySubstTerm _ (σ x)).2.1]
        have e3 : (fun x => sbs0 (tyShiftTerm (σ x))) = fun x => sbs0 (σ x) := by
          funext x; simp [tyShiftTerm, (size0_wc0_sbs0_tySubstTerm _ (σ x)).2.2]
        simp only [subst, size0, wc0, sbs0, substFullDelta]
        rw [e1, e2, e3] at hb; refine ⟨by omega, by omega, by omega⟩
    | σ, .tApp fn _ => by
        have h := size0_wc0_sbs0_subst σ fn
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .lightProm arg? _ => by
        have ho := size0_wc0_sbs0_substOpt σ arg?
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .paraProm args _ => by
        have ha := size0_wc0_sbs0_substList σ args
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .weakenBang s b => by
        have h1 := size0_wc0_sbs0_subst σ s; have h2 := size0_wc0_sbs0_subst σ b
        simp only [subst, size0, wc0, sbs0, substFullDelta]; refine ⟨by omega, by omega, by omega⟩
    | σ, .contractBang s b => by
        have hs := size0_wc0_sbs0_subst σ s; have hb := size0_wc0_sbs0_subst (liftSubst 2 σ) b
        have e1 : (fun x => size0 (liftSubst 2 σ x) - 1) =
            shift0 (shift0 (fun y => size0 (σ y) - 1)) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_two σ x).1
        have e2 : (fun x => wc0 (liftSubst 2 σ x)) = shift0 (shift0 (fun y => wc0 (σ y))) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_two σ x).2.1
        have e3 : (fun x => sbs0 (liftSubst 2 σ x)) = shift0 (shift0 (fun y => sbs0 (σ y))) :=
          funext fun x => (size0_wc0_sbs0_liftSubst_two σ x).2.2
        simp only [subst, size0, wc0, sbs0, substFullDelta]
        rw [e1, e2, e3] at hb; refine ⟨by omega, by omega, by omega⟩

  /-- Optional subterm version of `size0_wc0_sbs0_subst`. -/
  theorem size0_wc0_sbs0_substOpt :
      ∀ (σ : Nat → LLLTerm) (o : Option LLLTerm),
      size0Opt (substOpt σ o) = size0Opt o + substFullDeltaOpt (fun x => size0 (σ x) - 1) o ∧
      wc0Opt (substOpt σ o) = wc0Opt o + substFullDeltaOpt (fun x => wc0 (σ x)) o ∧
      sbs0Opt o + substFullDeltaOpt (fun x => sbs0 (σ x)) o ≤ sbs0Opt (substOpt σ o)
    | _, none => ⟨rfl, rfl, Nat.le_refl 0⟩
    | σ, some t => size0_wc0_sbs0_subst σ t

  /-- List version of `size0_wc0_sbs0_subst`. -/
  theorem size0_wc0_sbs0_substList :
      ∀ (σ : Nat → LLLTerm) (ts : List LLLTerm),
      size0List (substList σ ts) = size0List ts + substFullDeltaList (fun x => size0 (σ x) - 1) ts ∧
      wc0List (substList σ ts) = wc0List ts + substFullDeltaList (fun x => wc0 (σ x)) ts ∧
      sbs0List ts + substFullDeltaList (fun x => sbs0 (σ x)) ts ≤ sbs0List (substList σ ts)
    | _, [] => ⟨rfl, rfl, Nat.le_refl 0⟩
    | σ, t :: ts => by
        have h1 := size0_wc0_sbs0_subst σ t; have h2 := size0_wc0_sbs0_substList σ ts
        simp only [substList, size0List, wc0List, sbs0List, substFullDeltaList]
        refine ⟨by omega, by omega, by omega⟩
end

/-- Lookup in `vs` falling back to shifted variables, used by `substPrefix`. -/
def getWithDefault (vs : List LLLTerm) (i : Nat) : LLLTerm :=
  if h : i < vs.length then vs[i] else .var (i - vs.length)

/-- Evaluating `sumFin vs.length (fun i => w (getWithDefault vs i))` equals summing `w` over `vs`. -/
theorem sumFin_getWithDefault_eq (w : LLLTerm → Nat) (vs : List LLLTerm) :
    sumFin vs.length (fun i => w (getWithDefault vs i)) =
    vs.foldr (fun v acc => w v + acc) 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.length_cons, sumFin, List.foldr_cons]
      have h0 : getWithDefault (v :: vs) 0 = v := by simp [getWithDefault]
      have htail : ∀ i, getWithDefault (v :: vs) (i + 1) = getWithDefault vs i := by
        intro i; by_cases hi : i < vs.length
        · simp [getWithDefault, hi]
        · simp [getWithDefault, hi]
      simp only [h0, htail]
      rw [ih]

/-- `getWithDefault vs i` has `size0 ≤ size0List vs` whenever `i < vs.length`. -/
theorem size0_getWithDefault_le (vs : List LLLTerm) (i : Nat) (hi : i < vs.length) :
    size0 (getWithDefault vs i) ≤ size0List vs := by
  induction vs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons v vs ih =>
      cases i with
      | zero => simp [getWithDefault, size0List]
      | succ j =>
          have htail : getWithDefault (v :: vs) (j + 1) = getWithDefault vs j := by
            have hj : j < vs.length := Nat.lt_of_succ_lt_succ hi
            simp [getWithDefault, hj]
          rw [htail]
          have ihj := ih j (Nat.lt_of_succ_lt_succ hi)
          simp only [size0List]; omega

/-- Fold sum identity for `wc0List` and `sbs0List`. -/
theorem foldr_wc0_eq (vs : List LLLTerm) : vs.foldr (fun v acc => wc0 v + acc) 0 = wc0List vs := by
  induction vs with | nil => rfl | cons v vs ih => simp [wc0List, ih]

/-- Fold sum identity for `sbs0List`. -/
theorem foldr_sbs0_eq (vs : List LLLTerm) : vs.foldr (fun v acc => sbs0 v + acc) 0 = sbs0List vs := by
  induction vs with | nil => rfl | cons v vs ih => simp [sbs0List, ih]

/-- Fold sum upper bound for `size0List`. -/
theorem foldr_size0_pred_le (vs : List LLLTerm) :
    vs.foldr (fun v acc => (size0 v - 1) + acc) 0 ≤ size0List vs := by
  induction vs with | nil => exact Nat.le_refl 0 | cons v vs ih => simp [size0List]; omega

/-- General linear-substitution Phase `0a` drop lemma parameterized by a list `vs` of linear
substituends substituted at indices `0 .. vs.length - 1`. -/
theorem step0a_subst_prefix_bounds (vs : List LLLTerm) (b : LLLTerm)
    (σ : Nat → LLLTerm)
    (hσ : ∀ x, σ x = getWithDefault vs x)
    (hlin : ∀ i, i < vs.length → occCount i b ≤ 1)
    (S_lhs W_lhs B_lhs : Nat)
    (hS : size0 b + size0List vs + 1 ≤ S_lhs)
    (hW : W_lhs = wc0 b + wc0List vs)
    (hB : B_lhs = sbs0 b + sbs0List vs)
    (hSlack : sbs0 b ≤ wc0 b * size0 b) :
    size0 (subst σ b) < S_lhs ∧
    wc0 (subst σ b) ≤ W_lhs ∧
    wc0 (subst σ b) * size0 (subst σ b) - sbs0 (subst σ b) ≤ W_lhs * S_lhs - B_lhs := by
  have hsub := size0_wc0_sbs0_subst σ b
  let gsz : Nat → Nat := fun x => size0 (σ x) - 1
  let gwc : Nat → Nat := fun x => wc0 (σ x)
  let gsbs : Nat → Nat := fun x => sbs0 (σ x)
  have hvan_sz : ∀ x, vs.length ≤ x → gsz x = 0 := fun x hx => by
    simp [gsz, hσ x, getWithDefault, Nat.not_lt_of_ge hx, size0]
  have hvan_wc : ∀ x, vs.length ≤ x → gwc x = 0 := fun x hx => by
    simp [gwc, hσ x, getWithDefault, Nat.not_lt_of_ge hx, wc0]
  have hvan_sbs : ∀ x, vs.length ≤ x → gsbs x = 0 := fun x hx => by
    simp [gsbs, hσ x, getWithDefault, Nat.not_lt_of_ge hx, sbs0]
  rw [substFullDelta_eq_sumFin_delta vs.length gsz hvan_sz b] at hsub
  rw [substFullDelta_eq_sumFin_delta vs.length gwc hvan_wc b] at hsub
  rw [substFullDelta_eq_sumFin_delta vs.length gsbs hvan_sbs b] at hsub
  have hsz_sum : sumFin vs.length (fun i => deltaCount i b * gsz i) ≤ size0List vs := by
    have h1 : sumFin vs.length (fun i => deltaCount i b * gsz i) ≤ sumFin vs.length gsz := by
      apply sumFin_le; intro i hi
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (deltaCount_le_occCount i b) (hlin i hi)))
        (by omega)
    have h2 : sumFin vs.length gsz = vs.foldr (fun v acc => (size0 v - 1) + acc) 0 := by
      have hg : gsz = fun i => size0 (getWithDefault vs i) - 1 := funext fun i => by simp [gsz, hσ i]
      rw [hg, sumFin_getWithDefault_eq (fun t => size0 t - 1) vs]
    exact Nat.le_trans h1 (by rw [h2]; exact foldr_size0_pred_le vs)
  have hsz_lt : size0 (subst σ b) < S_lhs := by omega
  have hsum_wc : sumFin vs.length gwc = wc0List vs := by
    have hg : gwc = fun i => wc0 (getWithDefault vs i) := funext fun i => by simp [gwc, hσ i]
    rw [hg, sumFin_getWithDefault_eq wc0 vs, foldr_wc0_eq]
  have hsum_sbs : sumFin vs.length gsbs = sbs0List vs := by
    have hg : gsbs = fun i => sbs0 (getWithDefault vs i) := funext fun i => by simp [gsbs, hσ i]
    rw [hg, sumFin_getWithDefault_eq sbs0 vs, foldr_sbs0_eq]
  have hd_le : ∀ i, i < vs.length → deltaCount i b ≤ 1 := fun i hi =>
    Nat.le_trans (deltaCount_le_occCount i b) (hlin i hi)
  have hle_wc : sumFin vs.length (fun i => deltaCount i b * gwc i) ≤ sumFin vs.length gwc := by
    apply sumFin_le; intro i hi
    exact Nat.le_trans (Nat.mul_le_mul_right _ (hd_le i hi)) (by omega)
  have hmem_sz : ∀ i, i < vs.length → size0 (σ i) ≤ S_lhs := fun i hi => by
    have := size0_getWithDefault_le vs i hi
    rw [← hσ i] at this; omega
  have hgap :
      sumFin vs.length gsbs - sumFin vs.length (fun i => deltaCount i b * gsbs i) ≤
      (sumFin vs.length gwc - sumFin vs.length (fun i => deltaCount i b * gwc i)) * S_lhs := by
    rw [← sumFin_compl_sub vs.length (fun i => deltaCount i b) gsbs hd_le,
      ← sumFin_compl_sub vs.length (fun i => deltaCount i b) gwc hd_le,
      ← sumFin_mul_const vs.length S_lhs (fun i => (1 - deltaCount i b) * gwc i)]
    apply sumFin_le; intro i hi
    have hmul_i : gsbs i ≤ gwc i * S_lhs :=
      Nat.le_trans (size0_bounds (σ i)).2.2.2 (Nat.mul_le_mul_left _ (hmem_sz i hi))
    have := Nat.mul_le_mul_left (1 - deltaCount i b) hmul_i
    simpa [Nat.mul_assoc] using this
  have hle_sbs_all : sumFin vs.length gsbs ≤ sumFin vs.length gwc * S_lhs := by
    rw [← sumFin_mul_const vs.length S_lhs gwc]
    apply sumFin_le; intro i hi
    exact Nat.le_trans (size0_bounds (σ i)).2.2.2 (Nat.mul_le_mul_left _ (hmem_sz i hi))
  have hw_le : wc0 (subst σ b) ≤ W_lhs := by omega
  have hslack_lhs : B_lhs ≤ W_lhs * S_lhs := by
    have hsb_mul : sbs0 b ≤ wc0 b * S_lhs := Nat.le_trans hSlack (Nat.mul_le_mul_left _ (by omega))
    have hmul_eq : W_lhs * S_lhs = wc0 b * S_lhs + sumFin vs.length gwc * S_lhs := by
      rw [hW, ← hsum_wc, Nat.add_mul]
    omega
  have hslack_rhs : wc0 (subst σ b) * size0 (subst σ b) ≤
      W_lhs * S_lhs - (sumFin vs.length gwc - sumFin vs.length (fun i => deltaCount i b * gwc i)) * S_lhs := by
    have hmul : wc0 (subst σ b) * size0 (subst σ b) ≤ wc0 (subst σ b) * S_lhs :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hsz_lt)
    have heq_w : wc0 (subst σ b) =
        W_lhs - (sumFin vs.length gwc - sumFin vs.length (fun i => deltaCount i b * gwc i)) := by
      omega
    conv at hmul => rhs; rw [heq_w, Nat.sub_mul]
    exact hmul
  refine ⟨hsz_lt, hw_le, ?_⟩
  omega

/-- Congruence monotonicity helper for additive depth-`0` contexts. -/
theorem slack_cong_add {S1' S1 S2 W1' W1 W2 B1' B1 B2 : Nat}
    (hS : S1' ≤ S1) (hW : W1' ≤ W1)
    (hB1' : B1' ≤ W1' * S1') (hB1 : B1 ≤ W1 * S1) (hB2 : B2 ≤ W2 * S2)
    (hSl : W1' * S1' - B1' ≤ W1 * S1 - B1)
    (hM : S1' + (W1' * S1' - B1') < S1 + (W1 * S1 - B1)) :
    S1' + S2 ≤ S1 + S2 ∧
    W1' + W2 ≤ W1 + W2 ∧
    (W1' + W2) * (S1' + S2) - (B1' + B2) ≤ (W1 + W2) * (S1 + S2) - (B1 + B2) ∧
    (S1' + S2) + ((W1' + W2) * (S1' + S2) - (B1' + B2)) <
      (S1 + S2) + ((W1 + W2) * (S1 + S2) - (B1 + B2)) := by
  have e1 : (W1 + W2) * (S1 + S2) = W1 * S1 + W1 * S2 + W2 * S1 + W2 * S2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have e2 : (W1' + W2) * (S1' + S2) = W1' * S1' + W1' * S2 + W2 * S1' + W2 * S2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have m1 : W1' * S2 ≤ W1 * S2 := Nat.mul_le_mul_right S2 hW
  have m2 : W2 * S1' ≤ W2 * S1 := Nat.mul_le_mul_left W2 hS
  rw [e1, e2]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Congruence monotonicity helper inside the body `b` of `weakenBang s b` or `contractBang s b`. -/
theorem slack_cong_wc_body {Ss Sb' Sb Ws Wb' Wb Bs Bb' Bb : Nat}
    (hS : Sb' ≤ Sb) (hW : Wb' ≤ Wb)
    (hBs : Bs ≤ Ws * Ss) (hBb' : Bb' ≤ Wb' * Sb') (hBb : Bb ≤ Wb * Sb)
    (hSl : Wb' * Sb' - Bb' ≤ Wb * Sb - Bb)
    (hM : Sb' + (Wb' * Sb' - Bb') < Sb + (Wb * Sb - Bb)) :
    1 + Ss + Sb' ≤ 1 + Ss + Sb ∧
    1 + Ws + Wb' ≤ 1 + Ws + Wb ∧
    (1 + Ws + Wb') * (1 + Ss + Sb') - (Bs + Bb' + Sb') ≤
      (1 + Ws + Wb) * (1 + Ss + Sb) - (Bs + Bb + Sb) ∧
    (1 + Ss + Sb') + ((1 + Ws + Wb') * (1 + Ss + Sb') - (Bs + Bb' + Sb')) <
      (1 + Ss + Sb) + ((1 + Ws + Wb) * (1 + Ss + Sb) - (Bs + Bb + Sb)) := by
  have e1 : (1 + Ws + Wb) * (1 + Ss + Sb) =
      1 + Ss + Sb + (Ws * 1 + Ws * Ss + Ws * Sb) + (Wb * (1 + Ss) + Wb * Sb) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have e2 : (1 + Ws + Wb') * (1 + Ss + Sb') =
      1 + Ss + Sb' + (Ws * 1 + Ws * Ss + Ws * Sb') + (Wb' * (1 + Ss) + Wb' * Sb') := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have m1 : Ws * Sb' ≤ Ws * Sb := Nat.mul_le_mul_left Ws hS
  have m2 : Wb' * (1 + Ss) ≤ Wb * (1 + Ss) := Nat.mul_le_mul_right (1 + Ss) hW
  rw [e1, e2]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Helper absorbing unused branch slack on `betaOplusL` / `betaOplusR`. -/
theorem slack_drop_unused {Sr Ss Slhs Wr Ws Wu Br Bs Bu : Nat}
    (hSr : Sr < Ss) (hSs : Ss ≤ Slhs) (hWr : Wr ≤ Ws)
    (hBr : Br ≤ Wr * Sr) (hBs : Bs ≤ Ws * Ss) (hBu : Bu ≤ Wu * Slhs)
    (hSl : Wr * Sr - Br ≤ Ws * Ss - Bs) :
    Sr < Slhs ∧ Wr ≤ Ws + Wu ∧
    Wr * Sr - Br ≤ (Ws + Wu) * Slhs - (Bs + Bu) := by
  have hws : Ws * Ss ≤ Ws * Slhs := Nat.mul_le_mul_left Ws hSs
  have hmul : (Ws + Wu) * Slhs = Ws * Slhs + Wu * Slhs := Nat.add_mul Ws Wu Slhs
  rw [hmul]
  exact ⟨by omega, by omega, by omega⟩

mutual
  /-- Every `Step0a` step preserves or reduces `termSize`. -/
  theorem step0a_preserves_termSize : ∀ {t t' : LLLTerm}, Step0a t t' → termSize t' ≤ termSize t
    | _, _, .betaUnit _ _ => by simp [termSize]
    | _, _, .betaLolli _ b a _ h0 => by
        have h := termSize_substTop_le a b h0; simp [termSize]; omega
    | _, _, .betaTensor a b u _ h0 h1 => by
        have h := termSize_substPair_le a b u h0 h1; simp [termSize]; omega
    | _, _, .betaOplusL env _ v u₁ _ _ _ hi _ => by
        have h := termSize_substPrefix_le (v :: env) u₁ (fun i hlt => by
          cases i with
          | zero => assumption
          | succ j => exact hi j (Nat.lt_of_succ_lt_succ hlt))
        simp [termSize, termSizeList] at h ⊢; omega
    | _, _, .betaOplusR env _ v _ u₂ _ _ hi _ => by
        have h := termSize_substPrefix_le (v :: env) u₂ (fun i hlt => by
          cases i with
          | zero => assumption
          | succ j => exact hi j (Nat.lt_of_succ_lt_succ hlt))
        simp [termSize, termSizeList] at h ⊢; omega
    | _, _, .betaForall b ty _ => by
        simp [termSize, tySubstTermTop, (termSize_boxDepth_tySubstTerm _ b).1]; omega
    | _, _, .betaWeaken0 _ _ => by simp [termSize]
    | _, _, .betaWeaken1 _ _ _ => by simp [termSize, termSizeOpt]; omega
    | _, _, .betaLightLight0 b₀ b h0 _ _ => by
        have h := termSize_substTop_le b₀ b h0; have := termSize_pos b₀
        simp [termSize, termSizeOpt]; omega
    | _, _, .betaLightLight1 _ b₀ b h0 _ _ _ => by
        have h := termSize_substTop_le b₀ b h0; have := termSize_pos b₀
        simp [termSize, termSizeOpt]; omega
    | _, _, .betaParaLight0 vs₁ vs₂ b₀ b h0 _ => by
        have h := termSize_substSplice_le vs₁.length 0 b₀ b h0
        have := termSize_pos b₀
        simp [termSize, termSizeList_append, termSizeList, termSizeOpt]; omega
    | _, _, .betaParaLight1 vs₁ vs₂ s b₀ b h0 _ _ => by
        have h := termSize_substSplice_le vs₁.length 1 b₀ b h0
        have := termSize_pos b₀
        simp [termSize, termSizeList_append, termSizeList, termSizeOpt]; omega
    | _, _, .betaParaPara vs₁ vs₂ iargs b₀ b h0 _ _ => by
        have h := termSize_substSplice_le vs₁.length iargs.length b₀ b h0
        have := termSize_pos b₀
        simp [termSize, termSizeList_append, termSizeList]; omega
    | _, _, .commLetUnitWeak _ _ _ _ => by simp [termSize]; omega
    | _, _, .commLetUnitCont _ _ b _ => by simp [termSize, termSize_rename]; omega
    | _, _, .commAppWeak _ _ _ _ => by simp [termSize]; omega
    | _, _, .commAppCont _ _ a _ => by simp [termSize, termSize_rename]; omega
    | _, _, .commLetPairWeak _ _ _ _ => by simp [termSize]; omega
    | _, _, .commLetPairCont _ _ b _ => by simp [termSize, termSize_rename]; omega
    | _, _, .commCaseSumWeak _ _ _ _ _ _ => by simp [termSize]; omega
    | _, _, .commCaseSumCont env _ _ _ _ _ => by
        simp [termSize, (termSizeList_boxDepthList_renameList (fun x => x + 2) env).1]; omega
    | _, _, .commTAppWeak _ _ _ _ => by simp [termSize]; omega
    | _, _, .commTAppCont _ _ _ _ => by simp [termSize]; omega
    | _, _, .commWeakWeak _ _ _ => by simp [termSize]; omega
    | _, _, .commWeakCont _ _ u => by simp [termSize, termSize_rename]; omega
    | _, _, .commContWeak _ _ _ => by simp [termSize]; omega
    | _, _, .commContCont _ _ u => by simp [termSize, termSize_rename]; omega
    | _, _, .stepLetUnitL h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepLetUnitR h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepLam h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepAppL h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepAppR h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepPairL h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepPairR h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepLetPairL h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepLetPairR h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepInl h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepInr h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepCaseEnv h => by have := step0aList_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepCaseScrut h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepCaseL h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepCaseR h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepTLam h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepTApp h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepLightPromArg h => by
        have := step0a_preserves_termSize h; simp [termSize, termSizeOpt]; omega
    | _, _, .stepParaPromArgs h => by
        have := step0aList_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepWeakenScrut h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepWeakenBody h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepContractScrut h => by have := step0a_preserves_termSize h; simp [termSize]; omega
    | _, _, .stepContractBody h => by have := step0a_preserves_termSize h; simp [termSize]; omega

  /-- List version of `step0a_preserves_termSize`. -/
  theorem step0aList_preserves_termSize :
      ∀ {ts ts' : List LLLTerm}, Step0aList ts ts' → termSizeList ts' ≤ termSizeList ts
    | _, _, .head h => by have := step0a_preserves_termSize h; simp [termSizeList]; omega
    | _, _, .tail h => by have := step0aList_preserves_termSize h; simp [termSizeList]; omega
end

/-- Combined Phase `0a` descent predicate on depth-`0` metrics. -/
def Phase0aDrop (t t' : LLLTerm) : Prop :=
  size0 t' ≤ size0 t ∧ wc0 t' ≤ wc0 t ∧ commSlack0 t' ≤ commSlack0 t ∧ meas0a t' < meas0a t

/-- List version of `Phase0aDrop`. -/
def Phase0aDropList (ts ts' : List LLLTerm) : Prop :=
  size0List ts' ≤ size0List ts ∧ wc0List ts' ≤ wc0List ts ∧
  (wc0List ts' * size0List ts' - sbs0List ts' ≤ wc0List ts * size0List ts - sbs0List ts) ∧
  (size0List ts' + (wc0List ts' * size0List ts' - sbs0List ts') <
    size0List ts + (wc0List ts * size0List ts - sbs0List ts))

/-- Monotonicity helper deriving `Phase0aDrop` when `size0` drops strictly while `wc0` does not
increase and `sbs0` does not decrease. -/
theorem phase0aDrop_of_sbs_le {t t' : LLLTerm}
    (hS : size0 t' < size0 t) (hW : wc0 t' ≤ wc0 t) (hB : sbs0 t ≤ sbs0 t') :
    Phase0aDrop t t' := by
  have hmul : wc0 t' * size0 t' ≤ wc0 t * size0 t := Nat.mul_le_mul hW (Nat.le_of_lt hS)
  simp only [Phase0aDrop, meas0a, commSlack0]
  exact ⟨Nat.le_of_lt hS, hW, by omega, by omega⟩

/-- Monotonicity helper deriving `Phase0aDrop` for weakening/contraction commutation steps where
`size0` and `wc0` are preserved and `sbs0` increases strictly. -/
theorem phase0aDrop_of_comm {t t' : LLLTerm}
    (hS : size0 t' = size0 t) (hW : wc0 t' = wc0 t) (hB : sbs0 t < sbs0 t') :
    Phase0aDrop t t' := by
  have ht' := size0_bounds t'
  simp only [Phase0aDrop, meas0a, commSlack0, hS, hW]
  rw [← hS, ← hW]
  exact ⟨Nat.le_refl _, Nat.le_refl _, by omega, by omega⟩

mutual
  /-- Every `Step0a` step strictly decreases `meas0a` while preserving `size0`, `wc0`, and
  `commSlack0` monotonically. -/
  theorem step0a_decreases_meas0a : ∀ {t t' : LLLTerm}, Step0a t t' → Phase0aDrop t t'
    | _, _, .betaUnit b _ => by
        have hb := size0_bounds b
        have hmul : wc0 b * size0 b ≤ wc0 b * (1 + 1 + size0 b) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, Nat.zero_add]
        omega
    | _, _, .betaLolli ty b a _ h0 => by
        rw [substTop_eq_subst]
        have hszL : size0List [a] = size0 a := by simp [size0List]
        have hwcL : wc0List [a] = wc0 a := by simp [wc0List]
        have hsbsL : sbs0List [a] = sbs0 a := by simp [sbs0List]
        have hp := step0a_subst_prefix_bounds [a] b (substTopSigma a)
          (fun x => by cases x <;> simp [substTopSigma, getWithDefault])
          (fun i hi => by
            simp only [List.length_cons, List.length_nil] at hi
            cases i with | zero => exact h0 | succ _ => omega)
          (size0 (.app (.lam ty b) a)) (wc0 (.app (.lam ty b) a)) (sbs0 (.app (.lam ty b) a))
          (by simp only [size0, hszL]; omega)
          (by simp only [wc0, hwcL])
          (by simp only [sbs0, hsbsL])
          (size0_bounds b).2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0] at hp ⊢
        exact ⟨Nat.le_of_lt hp.1, hp.2.1, hp.2.2, by omega⟩
    | _, _, .betaTensor a b u _ h0 h1 => by
        rw [substPair_eq_subst]
        have hszL : size0List [a, b] = size0 a + size0 b := by simp [size0List]
        have hwcL : wc0List [a, b] = wc0 a + wc0 b := by simp [wc0List]
        have hsbsL : sbs0List [a, b] = sbs0 a + sbs0 b := by simp [sbs0List]
        have hp := step0a_subst_prefix_bounds [a, b] u (substPairSigma a b)
          (fun x => by
            cases x with
            | zero => rfl
            | succ x' =>
                cases x' with
                | zero => rfl
                | succ y =>
                    have hx : ¬(y + 1 + 1 < ([a, b] : List LLLTerm).length) := by simp
                    simp only [substPairSigma, getWithDefault]
                    split
                    · contradiction
                    · simp [List.length])
          (fun i hi => by
            simp only [List.length_cons, List.length_nil] at hi
            cases i with | zero => exact h0 | succ i' => cases i' with | zero => exact h1 | succ _ => omega)
          (size0 (.letPair (.pair a b) u)) (wc0 (.letPair (.pair a b) u)) (sbs0 (.letPair (.pair a b) u))
          (by simp only [size0, hszL]; omega)
          (by simp only [wc0, hwcL]; omega)
          (by simp only [sbs0, hsbsL]; omega)
          (size0_bounds u).2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0] at hp ⊢
        exact ⟨Nat.le_of_lt hp.1, hp.2.1, hp.2.2, by omega⟩
    | _, _, .betaOplusL env ty v u₁ u₂ _ h0 hi _ => by
        have hszL : size0List (v :: env) = size0 v + size0List env := by simp [size0List]
        have hwcL : wc0List (v :: env) = wc0 v + wc0List env := by simp [wc0List]
        have hsbsL : sbs0List (v :: env) = sbs0 v + sbs0List env := by simp [sbs0List]
        have hp := step0a_subst_prefix_bounds (v :: env) u₁ (getWithDefault (v :: env))
          (fun _ => rfl)
          (fun i hlt => by
            cases i with | zero => exact h0 | succ j => exact hi j (Nat.lt_of_succ_lt_succ hlt))
          (size0 u₁ + size0List (v :: env) + 1) (wc0 u₁ + wc0List (v :: env))
          (sbs0 u₁ + sbs0List (v :: env))
          (Nat.le_refl _) rfl rfl (size0_bounds u₁).2.2.2
        have hu2 := size0_bounds u₂
        have hdrop := slack_drop_unused
          (Slhs := size0 (.caseSum env (.inl ty v) u₁ u₂)) (Wu := wc0 u₂) (Bu := sbs0 u₂)
          hp.1 (by simp only [size0, hszL]; omega) hp.2.1
          (size0_bounds (subst (getWithDefault (v :: env)) u₁)).2.2.2
          (by
            have h1 := (size0_bounds u₁).2.2.2; have h2 := (size0List_bounds (v :: env)).2.2
            exact nat_mul_pair_le h1 h2 (by omega) (by omega))
          (Nat.le_trans hu2.2.2.2 (Nat.mul_le_mul_left _ (by simp only [size0]; omega))) hp.2.2
        have hsub : substPrefix (v :: env) u₁ = subst (getWithDefault (v :: env)) u₁ := rfl
        rw [hsub]
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, hwcL, hsbsL] at hdrop ⊢
        have hmuleq :
            (wc0 u₁ + (wc0 v + wc0List env) + wc0 u₂) *
              (1 + size0List env + (1 + size0 v) + size0 u₁ + size0 u₂) =
            (wc0List env + wc0 v + wc0 u₁ + wc0 u₂) *
              (1 + size0List env + (1 + size0 v) + size0 u₁ + size0 u₂) := by
          congr 1 <;> omega
        rw [hmuleq] at hdrop
        exact ⟨Nat.le_of_lt hdrop.1, by omega, by omega, by omega⟩
    | _, _, .betaOplusR env ty v u₁ u₂ _ h0 hi _ => by
        have hszL : size0List (v :: env) = size0 v + size0List env := by simp [size0List]
        have hwcL : wc0List (v :: env) = wc0 v + wc0List env := by simp [wc0List]
        have hsbsL : sbs0List (v :: env) = sbs0 v + sbs0List env := by simp [sbs0List]
        have hp := step0a_subst_prefix_bounds (v :: env) u₂ (getWithDefault (v :: env))
          (fun _ => rfl)
          (fun i hlt => by
            cases i with | zero => exact h0 | succ j => exact hi j (Nat.lt_of_succ_lt_succ hlt))
          (size0 u₂ + size0List (v :: env) + 1) (wc0 u₂ + wc0List (v :: env))
          (sbs0 u₂ + sbs0List (v :: env))
          (Nat.le_refl _) rfl rfl (size0_bounds u₂).2.2.2
        have hu1 := size0_bounds u₁
        have hdrop := slack_drop_unused
          (Slhs := size0 (.caseSum env (.inr ty v) u₁ u₂)) (Wu := wc0 u₁) (Bu := sbs0 u₁)
          hp.1 (by simp only [size0, hszL]; omega) hp.2.1
          (size0_bounds (subst (getWithDefault (v :: env)) u₂)).2.2.2
          (by
            have h1 := (size0_bounds u₂).2.2.2; have h2 := (size0List_bounds (v :: env)).2.2
            exact nat_mul_pair_le h1 h2 (by omega) (by omega))
          (Nat.le_trans hu1.2.2.2 (Nat.mul_le_mul_left _ (by simp only [size0]; omega))) hp.2.2
        have hsub : substPrefix (v :: env) u₂ = subst (getWithDefault (v :: env)) u₂ := rfl
        rw [hsub]
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, hwcL, hsbsL] at hdrop ⊢
        have hmuleq :
            (wc0 u₂ + (wc0 v + wc0List env) + wc0 u₁) *
              (1 + size0List env + (1 + size0 v) + size0 u₁ + size0 u₂) =
            (wc0List env + wc0 v + wc0 u₁ + wc0 u₂) *
              (1 + size0List env + (1 + size0 v) + size0 u₁ + size0 u₂) := by
          congr 1 <;> omega
        rw [hmuleq] at hdrop
        exact ⟨Nat.le_of_lt hdrop.1, by omega, by omega, by omega⟩
    | _, _, .betaForall b ty _ => by
        have hm : size0 (tySubstTermTop b ty) = size0 b ∧
            wc0 (tySubstTermTop b ty) = wc0 b ∧ sbs0 (tySubstTermTop b ty) = sbs0 b :=
          size0_wc0_sbs0_tySubstTerm _ b
        have hmul : wc0 b * size0 b ≤ wc0 b * (1 + (1 + size0 b)) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, hm]
        omega
    | _, _, .betaWeaken0 _ u => by
        have hu := size0_bounds u
        have hmul : (1 + wc0 u) * (2 + size0 u) = 2 + 2 * wc0 u + size0 u + wc0 u * size0 u := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.one_mul, Nat.mul_add]; omega
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, size0Opt, wc0Opt, sbs0Opt]
        rw [show 1 + (1 + 0) + size0 u = 2 + size0 u by omega,
          show 1 + 0 + wc0 u = 1 + wc0 u by omega, hmul]
        omega
    | _, _, .betaWeaken1 s _ u => by
        have hmul : (1 + wc0 s + wc0 u) * (1 + size0 s + size0 u) ≤
            (1 + wc0 s + wc0 u) * (1 + (1 + size0 s) + size0 u) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, size0Opt, wc0Opt, sbs0Opt]
        omega
    | _, _, .betaLightLight0 _ _ _ _ _ => by
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, size0Opt, wc0Opt, sbs0Opt]
        omega
    | _, _, .betaLightLight1 _ _ _ _ _ _ _ => by
        exact phase0aDrop_of_sbs_le
          (by simp [size0, size0Opt])
          (by simp [wc0, wc0Opt])
          (by simp [sbs0, sbs0Opt])
    | _, _, .betaParaLight0 _ _ _ _ _ _ => by
        exact phase0aDrop_of_sbs_le
          (by simp [size0, size0List_append, size0List, size0Opt])
          (by simp [wc0, wc0List_append, wc0List, wc0Opt])
          (by simp [sbs0, sbs0List_append, sbs0List, sbs0Opt])
    | _, _, .betaParaLight1 _ _ _ _ _ _ _ _ => by
        exact phase0aDrop_of_sbs_le
          (by simp [size0, size0List_append, size0List, size0Opt])
          (by simp [wc0, wc0List_append, wc0List, wc0Opt])
          (by simp [sbs0, sbs0List_append, sbs0List, sbs0Opt])
    | _, _, .betaParaPara _ _ _ _ _ _ _ _ => by
        exact phase0aDrop_of_sbs_le
          (by simp [size0, size0List_append, size0List])
          (by simp [wc0, wc0List_append, wc0List])
          (by simp [sbs0, sbs0List_append, sbs0List])
    | _, _, .commLetUnitWeak _ _ _ _ => by
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]; omega) (by simp [sbs0, size0]; omega)
    | _, _, .commLetUnitCont _ _ b _ => by
        have hm := size0_wc0_sbs0_rename (fun x => x + 2) b
        exact phase0aDrop_of_comm
          (by simp [size0, hm]; omega) (by simp [wc0, hm]; omega) (by simp [sbs0, size0, hm]; omega)
    | _, _, .commAppWeak _ _ _ _ => by
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]; omega) (by simp [sbs0, size0]; omega)
    | _, _, .commAppCont _ _ a _ => by
        have hm := size0_wc0_sbs0_rename (fun x => x + 2) a
        exact phase0aDrop_of_comm
          (by simp [size0, hm]; omega) (by simp [wc0, hm]; omega) (by simp [sbs0, size0, hm]; omega)
    | _, _, .commLetPairWeak _ _ _ _ => by
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]; omega) (by simp [sbs0, size0]; omega)
    | _, _, .commLetPairCont _ _ b _ => by
        have hm := size0_wc0_sbs0_rename (liftRen 2 (fun x => x + 2)) b
        exact phase0aDrop_of_comm
          (by simp [size0, hm]; omega) (by simp [wc0, hm]; omega) (by simp [sbs0, size0, hm]; omega)
    | _, _, .commCaseSumWeak _ _ _ _ _ _ => by
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]; omega)
          (by simp [sbs0, size0]; omega)
    | _, _, .commCaseSumCont env _ _ _ _ _ => by
        have hm := size0_wc0_sbs0_renameList (fun x => x + 2) env
        exact phase0aDrop_of_comm
          (by simp [size0, hm]; omega) (by simp [wc0, hm]; omega)
          (by simp [sbs0, size0, hm]; omega)
    | _, _, .commTAppWeak _ _ _ _ => by
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]) (by simp [sbs0, size0])
    | _, _, .commTAppCont _ _ _ _ => by
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]) (by simp [sbs0, size0])
    | _, _, .commWeakWeak _ s₁ _ => by
        have _h1 := size0_bounds s₁
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]; omega) (by simp [sbs0, size0]; omega)
    | _, _, .commWeakCont _ s₁ u => by
        have hm := size0_wc0_sbs0_rename (fun x => x + 2) u
        have _h1 := size0_bounds s₁
        exact phase0aDrop_of_comm
          (by simp [size0, hm]; omega) (by simp [wc0, hm]; omega) (by simp [sbs0, size0, hm]; omega)
    | _, _, .commContWeak _ s₁ _ => by
        have _h1 := size0_bounds s₁
        exact phase0aDrop_of_comm
          (by simp [size0]; omega) (by simp [wc0]; omega) (by simp [sbs0, size0]; omega)
    | _, _, .commContCont _ s₁ u => by
        have hm := size0_wc0_sbs0_rename (liftRen 2 (fun x => x + 2)) u
        have _h1 := size0_bounds s₁
        exact phase0aDrop_of_comm
          (by simp [size0, hm]; omega) (by simp [wc0, hm]; omega) (by simp [sbs0, size0, hm]; omega)
    | _, _, .stepLetUnitL (s := s) (s' := s') (b := b) h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hs' := size0_bounds s'; have hb := size0_bounds b
        have hc := slack_cong_add ih.1 ih.2.1 hs'.2.2.2 hs.2.2.2
          (Nat.le_trans hb.2.2.2 (Nat.mul_le_mul_left (wc0 b) (by omega : size0 b ≤ 1 + size0 b)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepLetUnitR (s := s) (b := b) (b' := b') h => by
        have ih := step0a_decreases_meas0a h
        have hb := size0_bounds b; have hb' := size0_bounds b'; have hs := size0_bounds s
        have hc := slack_cong_add ih.1 ih.2.1 hb'.2.2.2 hb.2.2.2
          (Nat.le_trans hs.2.2.2 (Nat.mul_le_mul_left (wc0 s) (by omega : size0 s ≤ 1 + size0 s)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepLam (b := b) (b' := b') h => by
        have ih := step0a_decreases_meas0a h
        have hb := size0_bounds b; have hb' := size0_bounds b'
        have hc := slack_cong_add ih.1 ih.2.1 hb'.2.2.2 hb.2.2.2
          (S2 := 1) (W2 := 0) (B2 := 0) (Nat.le_refl 0) ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        exact ⟨by omega, by omega, by simpa [Nat.add_comm] using hc.2.2.1, by simpa [Nat.add_comm] using hc.2.2.2⟩
    | _, _, .stepAppL (f := f) (f' := f') (a := a) h => by
        have ih := step0a_decreases_meas0a h
        have hf := size0_bounds f; have hf' := size0_bounds f'; have ha := size0_bounds a
        have hc := slack_cong_add ih.1 ih.2.1 hf'.2.2.2 hf.2.2.2
          (Nat.le_trans ha.2.2.2 (Nat.mul_le_mul_left (wc0 a) (by omega : size0 a ≤ 1 + size0 a)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepAppR (f := f) (a := a) (a' := a') h => by
        have ih := step0a_decreases_meas0a h
        have ha := size0_bounds a; have ha' := size0_bounds a'; have hf := size0_bounds f
        have hc := slack_cong_add ih.1 ih.2.1 ha'.2.2.2 ha.2.2.2
          (Nat.le_trans hf.2.2.2 (Nat.mul_le_mul_left (wc0 f) (by omega : size0 f ≤ 1 + size0 f)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepPairL (a := a) (a' := a') (b := b) h => by
        have ih := step0a_decreases_meas0a h
        have ha := size0_bounds a; have ha' := size0_bounds a'; have hb := size0_bounds b
        have hc := slack_cong_add ih.1 ih.2.1 ha'.2.2.2 ha.2.2.2
          (Nat.le_trans hb.2.2.2 (Nat.mul_le_mul_left (wc0 b) (by omega : size0 b ≤ 1 + size0 b)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepPairR (a := a) (b := b) (b' := b') h => by
        have ih := step0a_decreases_meas0a h
        have hb := size0_bounds b; have hb' := size0_bounds b'; have ha := size0_bounds a
        have hc := slack_cong_add ih.1 ih.2.1 hb'.2.2.2 hb.2.2.2
          (Nat.le_trans ha.2.2.2 (Nat.mul_le_mul_left (wc0 a) (by omega : size0 a ≤ 1 + size0 a)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepLetPairL (s := s) (s' := s') (b := b) h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hs' := size0_bounds s'; have hb := size0_bounds b
        have hc := slack_cong_add ih.1 ih.2.1 hs'.2.2.2 hs.2.2.2
          (Nat.le_trans hb.2.2.2 (Nat.mul_le_mul_left (wc0 b) (by omega : size0 b ≤ 1 + size0 b)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepLetPairR (s := s) (b := b) (b' := b') h => by
        have ih := step0a_decreases_meas0a h
        have hb := size0_bounds b; have hb' := size0_bounds b'; have hs := size0_bounds s
        have hc := slack_cong_add ih.1 ih.2.1 hb'.2.2.2 hb.2.2.2
          (Nat.le_trans hs.2.2.2 (Nat.mul_le_mul_left (wc0 s) (by omega : size0 s ≤ 1 + size0 s)))
          ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepInl (v := v) (v' := v') h => by
        have ih := step0a_decreases_meas0a h
        have hv := size0_bounds v; have hv' := size0_bounds v'
        have hc := slack_cong_add ih.1 ih.2.1 hv'.2.2.2 hv.2.2.2
          (S2 := 1) (W2 := 0) (B2 := 0) (Nat.le_refl 0) ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        exact ⟨by omega, by omega, by simpa [Nat.add_comm] using hc.2.2.1, by simpa [Nat.add_comm] using hc.2.2.2⟩
    | _, _, .stepInr (v := v) (v' := v') h => by
        have ih := step0a_decreases_meas0a h
        have hv := size0_bounds v; have hv' := size0_bounds v'
        have hc := slack_cong_add ih.1 ih.2.1 hv'.2.2.2 hv.2.2.2
          (S2 := 1) (W2 := 0) (B2 := 0) (Nat.le_refl 0) ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        exact ⟨by omega, by omega, by simpa [Nat.add_comm] using hc.2.2.1, by simpa [Nat.add_comm] using hc.2.2.2⟩
    | _, _, .stepCaseEnv (env := env) (env' := env') (s := s) (u₁ := u₁) (u₂ := u₂) h => by
        have ih := step0aList_decreases_meas0a h
        have he := size0List_bounds env; have he' := size0List_bounds env'
        have hs := size0_bounds s; have h1 := size0_bounds u₁; have h2 := size0_bounds u₂
        have hBsib : sbs0 s + sbs0 u₁ + sbs0 u₂ ≤
            (wc0 s + wc0 u₁ + wc0 u₂) * (1 + size0 s + size0 u₁ + size0 u₂) := by
          have x1 := nat_mul_pair_le hs.2.2.2 h1.2.2.2 (s := 1 + size0 s + size0 u₁ + size0 u₂) (by omega) (by omega)
          have x2 := nat_mul_pair_le x1 h2.2.2.2 (s := 1 + size0 s + size0 u₁ + size0 u₂) (Nat.le_refl _) (by omega)
          simpa [Nat.add_assoc] using x2
        have hc := slack_cong_add ih.1 ih.2.1 he'.2.2 he.2.2 hBsib ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepCaseScrut (env := env) (s := s) (s' := s') (u₁ := u₁) (u₂ := u₂) h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hs' := size0_bounds s'
        have he := size0List_bounds env; have h1 := size0_bounds u₁; have h2 := size0_bounds u₂
        have hBsib : sbs0List env + sbs0 u₁ + sbs0 u₂ ≤
            (wc0List env + wc0 u₁ + wc0 u₂) * (1 + size0List env + size0 u₁ + size0 u₂) := by
          have x1 := nat_mul_pair_le he.2.2 h1.2.2.2
            (s := 1 + size0List env + size0 u₁ + size0 u₂) (by omega) (by omega)
          have x2 := nat_mul_pair_le x1 h2.2.2.2
            (s := 1 + size0List env + size0 u₁ + size0 u₂) (Nat.le_refl _) (by omega)
          simpa [Nat.add_assoc] using x2
        have hc := slack_cong_add ih.1 ih.2.1 hs'.2.2.2 hs.2.2.2 hBsib ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepCaseL (env := env) (s := s) (u₁ := u₁) (u₁' := u₁') (u₂ := u₂) h => by
        have ih := step0a_decreases_meas0a h
        have h1 := size0_bounds u₁; have h1' := size0_bounds u₁'
        have he := size0List_bounds env; have hs := size0_bounds s; have h2 := size0_bounds u₂
        have hBsib : sbs0List env + sbs0 s + sbs0 u₂ ≤
            (wc0List env + wc0 s + wc0 u₂) * (1 + size0List env + size0 s + size0 u₂) := by
          have x1 := nat_mul_pair_le he.2.2 hs.2.2.2
            (s := 1 + size0List env + size0 s + size0 u₂) (by omega) (by omega)
          have x2 := nat_mul_pair_le x1 h2.2.2.2
            (s := 1 + size0List env + size0 s + size0 u₂) (Nat.le_refl _) (by omega)
          simpa [Nat.add_assoc] using x2
        have hc := slack_cong_add ih.1 ih.2.1 h1'.2.2.2 h1.2.2.2 hBsib ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepCaseR (env := env) (s := s) (u₁ := u₁) (u₂ := u₂) (u₂' := u₂') h => by
        have ih := step0a_decreases_meas0a h
        have h2 := size0_bounds u₂; have h2' := size0_bounds u₂'
        have he := size0List_bounds env; have hs := size0_bounds s; have h1 := size0_bounds u₁
        have hBsib : sbs0List env + sbs0 s + sbs0 u₁ ≤
            (wc0List env + wc0 s + wc0 u₁) * (1 + size0List env + size0 s + size0 u₁) := by
          have x1 := nat_mul_pair_le he.2.2 hs.2.2.2
            (s := 1 + size0List env + size0 s + size0 u₁) (by omega) (by omega)
          have x2 := nat_mul_pair_le x1 h1.2.2.2
            (s := 1 + size0List env + size0 s + size0 u₁) (Nat.le_refl _) (by omega)
          simpa [Nat.add_assoc] using x2
        have hc := slack_cong_add ih.1 ih.2.1 h2'.2.2.2 h2.2.2.2 hBsib ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepTLam (b := b) (b' := b') h => by
        have ih := step0a_decreases_meas0a h
        have hb := size0_bounds b; have hb' := size0_bounds b'
        have hc := slack_cong_add ih.1 ih.2.1 hb'.2.2.2 hb.2.2.2
          (S2 := 1) (W2 := 0) (B2 := 0) (Nat.le_refl 0) ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        exact ⟨by omega, by omega, by simpa [Nat.add_comm] using hc.2.2.1, by simpa [Nat.add_comm] using hc.2.2.2⟩
    | _, _, .stepTApp (f := f) (f' := f') h => by
        have ih := step0a_decreases_meas0a h
        have hf := size0_bounds f; have hf' := size0_bounds f'
        have hc := slack_cong_add ih.1 ih.2.1 hf'.2.2.2 hf.2.2.2
          (S2 := 1) (W2 := 0) (B2 := 0) (Nat.le_refl 0) ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        exact ⟨by omega, by omega, by simpa [Nat.add_comm] using hc.2.2.1, by simpa [Nat.add_comm] using hc.2.2.2⟩
    | _, _, .stepLightPromArg (s := s) (s' := s') h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hs' := size0_bounds s'
        have hc := slack_cong_add ih.1 ih.2.1 hs'.2.2.2 hs.2.2.2
          (S2 := 1) (W2 := 0) (B2 := 0) (Nat.le_refl 0) ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0, size0Opt, wc0Opt, sbs0Opt] at hc ⊢
        exact ⟨by omega, by omega, by simpa [Nat.add_comm] using hc.2.2.1, by simpa [Nat.add_comm] using hc.2.2.2⟩
    | _, _, .stepParaPromArgs (args := args) (args' := args') h => by
        have ih := step0aList_decreases_meas0a h
        have ha := size0List_bounds args; have ha' := size0List_bounds args'
        have hc := slack_cong_add ih.1 ih.2.1 ha'.2.2 ha.2.2
          (S2 := 1) (W2 := 0) (B2 := 0) (Nat.le_refl 0) ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        exact ⟨by omega, by omega, by simpa [Nat.add_comm] using hc.2.2.1, by simpa [Nat.add_comm] using hc.2.2.2⟩
    | _, _, .stepWeakenScrut (s := s) (s' := s') (b := b) h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hs' := size0_bounds s'; have hb := size0_bounds b
        have hBsib : sbs0 b + size0 b ≤ (1 + wc0 b) * (1 + size0 b) := by
          have h2 : wc0 b * size0 b ≤ wc0 b * (1 + size0 b) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hc := slack_cong_add ih.1 ih.2.1 hs'.2.2.2 hs.2.2.2 hBsib ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepWeakenBody (s := s) (b := b) (b' := b') h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hb := size0_bounds b; have hb' := size0_bounds b'
        have hc := slack_cong_wc_body ih.1 ih.2.1 hs.2.2.2 hb'.2.2.2 hb.2.2.2 ih.2.2.1 ih.2.2.2
        simpa [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] using hc
    | _, _, .stepContractScrut (s := s) (s' := s') (b := b) h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hs' := size0_bounds s'; have hb := size0_bounds b
        have hBsib : sbs0 b + size0 b ≤ (1 + wc0 b) * (1 + size0 b) := by
          have h2 : wc0 b * size0 b ≤ wc0 b * (1 + size0 b) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hc := slack_cong_add ih.1 ih.2.1 hs'.2.2.2 hs.2.2.2 hBsib ih.2.2.1 ih.2.2.2
        simp only [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] at hc ⊢
        refine ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
    | _, _, .stepContractBody (s := s) (b := b) (b' := b') h => by
        have ih := step0a_decreases_meas0a h
        have hs := size0_bounds s; have hb := size0_bounds b; have hb' := size0_bounds b'
        have hc := slack_cong_wc_body ih.1 ih.2.1 hs.2.2.2 hb'.2.2.2 hb.2.2.2 ih.2.2.1 ih.2.2.2
        simpa [Phase0aDrop, meas0a, commSlack0, size0, wc0, sbs0] using hc

  /-- List version of `step0a_decreases_meas0a`. -/
  theorem step0aList_decreases_meas0a :
      ∀ {ts ts' : List LLLTerm}, Step0aList ts ts' → Phase0aDropList ts ts'
    | _, _, .head (t := t) (t' := t') (ts := ts) h => by
        have ih := step0a_decreases_meas0a h
        have ht := size0_bounds t; have ht' := size0_bounds t'; have hts := size0List_bounds ts
        have hc := slack_cong_add ih.1 ih.2.1 ht'.2.2.2 ht.2.2.2 hts.2.2 ih.2.2.1 ih.2.2.2
        simpa [Phase0aDropList, size0List, wc0List, sbs0List] using hc
    | _, _, .tail (t := t) (ts := ts) (ts' := ts') h => by
        have ih := step0aList_decreases_meas0a h
        have hts := size0List_bounds ts; have hts' := size0List_bounds ts'; have ht := size0_bounds t
        have hc := slack_cong_add ih.1 ih.2.1 hts'.2.2 hts.2.2 ht.2.2.2 ih.2.2.1 ih.2.2.2
        simp only [Phase0aDropList, size0List, wc0List, sbs0List] at hc ⊢
        exact ⟨by omega, by omega,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.1,
          by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.2.2.2⟩
end

/-! ### Decidable Redex Finder `findStep0?` and Constructive `Phase 0a` Normalization -/

/-- Decidable linear-occurrence check over `[0 .. k - 1]`. -/
def checkOccRange (k : Nat) (b : LLLTerm) : Bool :=
  (List.range k).all (fun i => decide (occCount i b ≤ 1))

/-- Soundness and completeness of `checkOccRange`. -/
theorem checkOccRange_iff (k : Nat) (b : LLLTerm) :
    checkOccRange k b = true ↔ ∀ i, i < k → occCount i b ≤ 1 := by
  simp only [checkOccRange, List.all_eq_true, List.mem_range, decide_eq_true_eq]

/-- Search `rest` (after prefix `pfx`) for a `betaParaLight0`, `betaParaLight1`, or `betaParaPara`
redex in `paraProm (pfx ++ rest) b`. -/
def findParaBox? (b : LLLTerm) : List LLLTerm → List LLLTerm → Option LLLTerm
  | _, [] => none
  | pfx, a :: rest =>
      if occCount pfx.length b ≤ 1 then
        match a with
        | .lightProm none b₀ =>
            if closedAt 0 b₀ then some (.paraProm (pfx ++ rest) (substSplice pfx.length 0 b₀ b))
            else findParaBox? b (pfx ++ [a]) rest
        | .lightProm (some s) b₀ =>
            if occCount 0 b₀ ≤ 1 && closedAt 1 b₀ then
              some (.paraProm (pfx ++ [s] ++ rest) (substSplice pfx.length 1 b₀ b))
            else findParaBox? b (pfx ++ [a]) rest
        | .paraProm iargs b₀ =>
            if checkOccRange iargs.length b₀ && closedAt iargs.length b₀ then
              some (.paraProm (pfx ++ iargs ++ rest) (substSplice pfx.length iargs.length b₀ b))
            else findParaBox? b (pfx ++ [a]) rest
        | _ => findParaBox? b (pfx ++ [a]) rest
      else findParaBox? b (pfx ++ [a]) rest

/-- Soundness of `findParaBox?` for any `(hasA, hasB)`. -/
theorem findParaBox?_some {hasA hasB : Bool} (b : LLLTerm) :
    ∀ (pfx rest : List LLLTerm) {r : LLLTerm},
    findParaBox? b pfx rest = some r → Step0 hasA hasB (.paraProm (pfx ++ rest) b) r
  | _, [], _, h => by simp [findParaBox?] at h
  | pfx, a :: rest, r, h => by
      simp only [findParaBox?] at h
      split at h
      · rename_i hocc
        cases ha : a with
        | lightProm arg? b₀ =>
            rw [ha] at h
            cases arg? with
            | none =>
                dsimp only at h; split at h
                · rename_i hc
                  cases h
                  simpa [List.append_assoc] using Step0.betaParaLight0 pfx rest b₀ b hocc hc
                · simpa [List.append_assoc, ha] using
                    findParaBox?_some (hasA := hasA) (hasB := hasB) b (pfx ++ [a]) rest
                      (by rw [← ha] at h; exact h)
            | some s =>
                dsimp only at h; split at h
                · rename_i hc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  cases h
                  simpa [List.append_assoc] using Step0.betaParaLight1 pfx rest s b₀ b hocc hc.1 hc.2
                · simpa [List.append_assoc, ha] using
                    findParaBox?_some (hasA := hasA) (hasB := hasB) b (pfx ++ [a]) rest
                      (by rw [← ha] at h; exact h)
        | paraProm iargs b₀ =>
            rw [ha] at h; dsimp only at h; split at h
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              cases h
              simpa [List.append_assoc] using Step0.betaParaPara pfx rest iargs b₀ b hocc
                ((checkOccRange_iff _ _).mp hc.1) hc.2
            · simpa [List.append_assoc, ha] using
                findParaBox?_some (hasA := hasA) (hasB := hasB) b (pfx ++ [a]) rest
                  (by rw [← ha] at h; exact h)
        | _ =>
            rw [ha] at h; dsimp only at h
            simpa [List.append_assoc, ha] using
              findParaBox?_some (hasA := hasA) (hasB := hasB) b (pfx ++ [a]) rest
                (by rw [← ha] at h; exact h)
      · simpa [List.append_assoc] using findParaBox?_some b (pfx ++ [a]) rest h

/-- List splitting helper for `findParaBox?_none`. -/
theorem list_split_drop_prefix {α : Type} :
    ∀ (pfx rest xs₁ xs₂ : List α),
    pfx ++ rest = xs₁ ++ xs₂ → pfx.length ≤ xs₁.length →
    ∃ tail₁, xs₁ = pfx ++ tail₁ ∧ rest = tail₁ ++ xs₂
  | [], _, xs₁, _, heq, _ => ⟨xs₁, rfl, heq⟩
  | p :: ps, rest, [], _, _, hlen => by simp at hlen
  | p :: ps, rest, x :: xs, xs₂, heq, hlen => by
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      rcases list_split_drop_prefix ps rest xs xs₂ htail (by simp at hlen; omega) with ⟨t, rfl, rfl⟩
      exact ⟨t, rfl, rfl⟩

/-- Completeness of `findParaBox?` when returning `none`. -/
theorem findParaBox?_none (b : LLLTerm) :
    ∀ (pfx rest : List LLLTerm), findParaBox? b pfx rest = none →
    ∀ (vs₁ : List LLLTerm) (a : LLLTerm) (vs₂ : List LLLTerm),
    pfx ++ rest = vs₁ ++ [a] ++ vs₂ → pfx.length ≤ vs₁.length →
    ¬ (occCount vs₁.length b ≤ 1 ∧
      ((∃ b₀, a = .lightProm none b₀ ∧ closedAt 0 b₀ = true) ∨
       (∃ s b₀, a = .lightProm (some s) b₀ ∧ occCount 0 b₀ ≤ 1 ∧ closedAt 1 b₀ = true) ∨
       (∃ iargs b₀, a = .paraProm iargs b₀ ∧
         (∀ i, i < iargs.length → occCount i b₀ ≤ 1) ∧ closedAt iargs.length b₀ = true)))
  | _, [], h, vs₁, a, vs₂, heq, hlen => by
      have := congrArg List.length heq
      simp at this; omega
  | pfx, x :: rest, h, vs₁, a, vs₂, heq, hlen => by
      have hsplit := list_split_drop_prefix pfx (x :: rest) vs₁ ([a] ++ vs₂)
        (by simpa [List.append_assoc] using heq) hlen
      rcases hsplit with ⟨tail₁, rfl, hrest⟩
      cases tail₁ with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hrest
          rcases hrest with ⟨rfl, rfl⟩
          intro ⟨hocc, hbox⟩
          simp only [List.append_nil] at hocc
          simp only [findParaBox?] at h
          rcases hbox with ⟨b₀, rfl, hc⟩ | ⟨s, b₀, rfl, h0, hc⟩ | ⟨iargs, b₀, rfl, hi, hc⟩
          · simp [hocc, hc] at h
          · simp [hocc, h0, hc] at h
          · simp [hocc, (checkOccRange_iff _ _).mpr hi, hc] at h
      | cons t ts =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          rcases hrest with ⟨hxt, htail⟩
          subst hxt
          have hsub : findParaBox? b (pfx ++ [x]) rest = none := by
            simp only [findParaBox?] at h
            split at h
            · split at h
              · split at h <;> simp_all
              · split at h <;> simp_all
              · split at h <;> simp_all
              · exact h
            · exact h
          have hrec := findParaBox?_none b (pfx ++ [x]) rest hsub (pfx ++ [x] ++ ts) a vs₂
            (by simpa [List.append_assoc] using htail) (by simp)
          simpa [List.length_append, Nat.add_assoc] using hrec

mutual
  /-- Computable redex finder for `Step0 hasA hasB`. -/
  def findStep0? (hasA hasB : Bool) : LLLTerm → Option LLLTerm
    | .var _ => none
    | .unitVal => none
    | .letUnit s b =>
        match (if hasA then match s with
          | .unitVal => some b
          | .weakenBang sc a => some (.weakenBang sc (.letUnit a b))
          | .contractBang sc a => some (.contractBang sc (.letUnit a (rename (fun x => x + 2) b)))
          | _ => none else none) with
        | some r => some r
        | none =>
            match findStep0? hasA hasB s with
            | some s' => some (.letUnit s' b)
            | none => match findStep0? hasA hasB b with
              | some b' => some (.letUnit s b')
              | none => none
    | .lam ty b =>
        match findStep0? hasA hasB b with
        | some b' => some (.lam ty b')
        | none => none
    | .app f a =>
        match (if hasA then match f with
          | .lam _ b => if occCount 0 b ≤ 1 then some (substTop a b) else none
          | .weakenBang sc fn => some (.weakenBang sc (.app fn a))
          | .contractBang sc fn => some (.contractBang sc (.app fn (rename (fun x => x + 2) a)))
          | _ => none else none) with
        | some r => some r
        | none =>
            match findStep0? hasA hasB f with
            | some f' => some (.app f' a)
            | none => match findStep0? hasA hasB a with
              | some a' => some (.app f a')
              | none => none
    | .pair a b =>
        match findStep0? hasA hasB a with
        | some a' => some (.pair a' b)
        | none => match findStep0? hasA hasB b with
          | some b' => some (.pair a b')
          | none => none
    | .letPair s b =>
        match (if hasA then match s with
          | .pair x y =>
              if occCount 0 b ≤ 1 && occCount 1 b ≤ 1 then some (substPair x y b) else none
          | .weakenBang sc p => some (.weakenBang sc (.letPair p b))
          | .contractBang sc p =>
              some (.contractBang sc (.letPair p (rename (liftRen 2 (fun x => x + 2)) b)))
          | _ => none else none) with
        | some r => some r
        | none =>
            match findStep0? hasA hasB s with
            | some s' => some (.letPair s' b)
            | none => match findStep0? hasA hasB b with
              | some b' => some (.letPair s b')
              | none => none
    | .inl ty v =>
        match findStep0? hasA hasB v with
        | some v' => some (.inl ty v')
        | none => none
    | .inr ty v =>
        match findStep0? hasA hasB v with
        | some v' => some (.inr ty v')
        | none => none
    | .caseSum env s u₁ u₂ =>
        match (if hasA then match s with
          | .inl _ v =>
              if occCount 0 u₁ ≤ 1 &&
                  (List.range env.length).all (fun i => decide (occCount (i + 1) u₁ ≤ 1)) &&
                  closedAt (env.length + 1) u₁ then
                some (substPrefix (v :: env) u₁)
              else none
          | .inr _ v =>
              if occCount 0 u₂ ≤ 1 &&
                  (List.range env.length).all (fun i => decide (occCount (i + 1) u₂ ≤ 1)) &&
                  closedAt (env.length + 1) u₂ then
                some (substPrefix (v :: env) u₂)
              else none
          | .weakenBang sc scr => some (.weakenBang sc (.caseSum env scr u₁ u₂))
          | .contractBang sc scr =>
              some (.contractBang sc (.caseSum (renameList (fun x => x + 2) env) scr u₁ u₂))
          | _ => none else none) with
        | some r => some r
        | none =>
            match findStep0List? hasA hasB env with
            | some env' => some (.caseSum env' s u₁ u₂)
            | none => match findStep0? hasA hasB s with
              | some s' => some (.caseSum env s' u₁ u₂)
              | none => match findStep0? hasA hasB u₁ with
                | some u₁' => some (.caseSum env s u₁' u₂)
                | none => match findStep0? hasA hasB u₂ with
                  | some u₂' => some (.caseSum env s u₁ u₂')
                  | none => none
    | .tLam b =>
        match findStep0? hasA hasB b with
        | some b' => some (.tLam b')
        | none => none
    | .tApp f ty =>
        match (if hasA then match f with
          | .tLam b => some (tySubstTermTop b ty)
          | .weakenBang sc fn => some (.weakenBang sc (.tApp fn ty))
          | .contractBang sc fn => some (.contractBang sc (.tApp fn ty))
          | _ => none else none) with
        | some r => some r
        | none => match findStep0? hasA hasB f with
          | some f' => some (.tApp f' ty)
          | none => none
    | .lightProm none _ => none
    | .lightProm (some s) b =>
        let root := match s with
          | .lightProm none b₀ =>
              if occCount 0 b ≤ 1 && closedAt 1 b && closedAt 0 b₀ then
                some (.lightProm none (substTop b₀ b))
              else none
          | .lightProm (some s₀) b₀ =>
              if occCount 0 b ≤ 1 && closedAt 1 b && occCount 0 b₀ ≤ 1 && closedAt 1 b₀ then
                some (.lightProm (some s₀) (substTop b₀ b))
              else none
          | _ => none
        match root with
        | some r => some r
        | none => match findStep0? hasA hasB s with
          | some s' => some (.lightProm (some s') b)
          | none => none
    | .paraProm args b =>
        match findParaBox? b [] args with
        | some r => some r
        | none => match findStep0List? hasA hasB args with
          | some args' => some (.paraProm args' b)
          | none => none
    | .weakenBang s b =>
        let root := match s with
          | .lightProm none _ => some b
          | .lightProm (some s₀) _ => some (.weakenBang s₀ b)
          | .weakenBang sc s₁ => some (.weakenBang sc (.weakenBang s₁ b))
          | .contractBang sc s₁ =>
              some (.contractBang sc (.weakenBang s₁ (rename (fun x => x + 2) b)))
          | _ => none
        match root with
        | some r => some r
        | none => match findStep0? hasA hasB s with
          | some s' => some (.weakenBang s' b)
          | none => match findStep0? hasA hasB b with
            | some b' => some (.weakenBang s b')
            | none => none
    | .contractBang s b =>
        let root := match s with
          | .lightProm none b₀ =>
              if hasB && occCount 0 b ≤ 1 && occCount 1 b ≤ 1 && closedAt 0 b₀ then
                some (substPair (.lightProm none b₀) (.lightProm none b₀) b)
              else none
          | .lightProm (some s₀) b₀ =>
              if hasB && occCount 0 b ≤ 1 && occCount 1 b ≤ 1 && occCount 0 b₀ ≤ 1 && closedAt 1 b₀ then
                some (.contractBang s₀
                  (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) b))
              else none
          | .weakenBang sc s₁ => some (.weakenBang sc (.contractBang s₁ b))
          | .contractBang sc s₁ =>
              some (.contractBang sc (.contractBang s₁ (rename (liftRen 2 (fun x => x + 2)) b)))
          | _ => none
        match root with
        | some r => some r
        | none => match findStep0? hasA hasB s with
          | some s' => some (.contractBang s' b)
          | none => match findStep0? hasA hasB b with
            | some b' => some (.contractBang s b')
            | none => none

  /-- List version of `findStep0?`. -/
  def findStep0List? (hasA hasB : Bool) : List LLLTerm → Option (List LLLTerm)
    | [] => none
    | t :: ts =>
        match findStep0? hasA hasB t with
        | some t' => some (t' :: ts)
        | none => match findStep0List? hasA hasB ts with
          | some ts' => some (t :: ts')
          | none => none
end

/-- Helper unpacking `(List.range n).all (fun i => decide (occCount (i + 1) u ≤ 1))`. -/
theorem checkCaseRange_iff (n : Nat) (u : LLLTerm) :
    (List.range n).all (fun i => decide (occCount (i + 1) u ≤ 1)) = true ↔
    ∀ i, i < n → occCount (i + 1) u ≤ 1 := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]

mutual
  /-- Soundness of `findStep0?`: whenever it returns `some t'`, `Step0 hasA hasB t t'` holds. -/
  theorem findStep0?_some {hasA hasB : Bool} :
      ∀ (t : LLLTerm) {t' : LLLTerm}, findStep0? hasA hasB t = some t' → Step0 hasA hasB t t'
    | .var _, _, h => by simp [findStep0?] at h
    | .unitVal, _, h => by simp [findStep0?] at h
    | .letUnit s b, t', h => by
        simp only [findStep0?] at h
        split at h
        · rename_i r heq
          cases h; cases hasA <;> simp at heq
          cases s with
          | unitVal => cases heq; exact .betaUnit b rfl
          | weakenBang sc a => cases heq; exact .commLetUnitWeak sc a b rfl
          | contractBang sc a => cases heq; exact .commLetUnitCont sc a b rfl
          | _ => simp at heq
        · split at h
          · rename_i s' hs'; cases h; exact .stepLetUnitL (findStep0?_some s hs')
          · split at h
            · rename_i b' hb'; cases h; exact .stepLetUnitR (findStep0?_some b hb')
            · cases h
    | .lam ty b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i b' hb'; cases h; exact .stepLam (findStep0?_some b hb')
        · cases h
    | .app f a, t', h => by
        simp only [findStep0?] at h
        split at h
        · rename_i r heq; cases h; cases hasA <;> simp at heq
          cases f with
          | lam ty b =>
              dsimp only at heq; split at heq
              · cases heq; exact .betaLolli ty b a rfl (by assumption)
              · cases heq
          | weakenBang sc fn => cases heq; exact .commAppWeak sc fn a rfl
          | contractBang sc fn => cases heq; exact .commAppCont sc fn a rfl
          | _ => simp at heq
        · split at h
          · rename_i f' hf'; cases h; exact .stepAppL (findStep0?_some f hf')
          · split at h
            · rename_i a' ha'; cases h; exact .stepAppR (findStep0?_some a ha')
            · cases h
    | .pair a b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i a' ha'; cases h; exact .stepPairL (findStep0?_some a ha')
        · split at h
          · rename_i b' hb'; cases h; exact .stepPairR (findStep0?_some b hb')
          · cases h
    | .letPair s b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i r heq; cases h; cases hasA <;> simp at heq
          cases s with
          | pair x y =>
              dsimp only at heq; split at heq
              · rename_i hc
                cases heq; exact .betaTensor x y b rfl hc.1 hc.2
              · cases heq
          | weakenBang sc p => cases heq; exact .commLetPairWeak sc p b rfl
          | contractBang sc p => cases heq; exact .commLetPairCont sc p b rfl
          | _ => simp at heq
        · split at h
          · rename_i s' hs'; cases h; exact .stepLetPairL (findStep0?_some s hs')
          · split at h
            · rename_i b' hb'; cases h; exact .stepLetPairR (findStep0?_some b hb')
            · cases h
    | .inl ty v, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i v' hv'; cases h; exact .stepInl (findStep0?_some v hv')
        · cases h
    | .inr ty v, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i v' hv'; cases h; exact .stepInr (findStep0?_some v hv')
        · cases h
    | .caseSum env s u₁ u₂, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i r heq; cases h; cases hasA <;> simp at heq
          cases s with
          | inl ty v =>
              dsimp only at heq; split at heq
              · rename_i hc
                cases heq
                exact .betaOplusL env ty v u₁ u₂ rfl hc.1.1 hc.1.2 hc.2
              · cases heq
          | inr ty v =>
              dsimp only at heq; split at heq
              · rename_i hc
                cases heq
                exact .betaOplusR env ty v u₁ u₂ rfl hc.1.1 hc.1.2 hc.2
              · cases heq
          | weakenBang sc scr => cases heq; exact .commCaseSumWeak env sc scr u₁ u₂ rfl
          | contractBang sc scr => cases heq; exact .commCaseSumCont env sc scr u₁ u₂ rfl
          | _ => simp at heq
        · split at h
          · rename_i env' henv'; cases h; exact .stepCaseEnv (findStep0List?_some env henv')
          · split at h
            · rename_i s' hs'; cases h; exact .stepCaseScrut (findStep0?_some s hs')
            · split at h
              · rename_i u₁' hu₁'; cases h; exact .stepCaseL (findStep0?_some u₁ hu₁')
              · split at h
                · rename_i u₂' hu₂'; cases h; exact .stepCaseR (findStep0?_some u₂ hu₂')
                · cases h
    | .tLam b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i b' hb'; cases h; exact .stepTLam (findStep0?_some b hb')
        · cases h
    | .tApp f ty, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i r heq; cases h; cases hasA <;> simp at heq
          cases f with
          | tLam b => cases heq; exact .betaForall b ty rfl
          | weakenBang sc fn => cases heq; exact .commTAppWeak sc fn ty rfl
          | contractBang sc fn => cases heq; exact .commTAppCont sc fn ty rfl
          | _ => simp at heq
        · split at h
          · rename_i f' hf'; cases h; exact .stepTApp (findStep0?_some f hf')
          · cases h
    | .lightProm none _, _, h => by simp [findStep0?] at h
    | .lightProm (some s) b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i r heq; cases h
          cases s with
          | lightProm arg₀ b₀ =>
              cases arg₀ with
              | none =>
                  dsimp only at heq; split at heq
                  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                    cases heq; exact .betaLightLight0 b₀ b hc.1.1 hc.1.2 hc.2
                  · cases heq
              | some s₀ =>
                  dsimp only at heq; split at heq
                  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                    cases heq; exact .betaLightLight1 s₀ b₀ b hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
                  · cases heq
          | _ => simp at heq
        · split at h
          · rename_i s' hs'; cases h; exact .stepLightPromArg (findStep0?_some s hs')
          · cases h
    | .paraProm args b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i r hr; cases h; simpa using findParaBox?_some b [] args hr
        · split at h
          · rename_i args' hargs'; cases h; exact .stepParaPromArgs (findStep0List?_some args hargs')
          · cases h
    | .weakenBang s b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i r heq; cases h
          cases s with
          | lightProm arg₀ b₀ =>
              cases arg₀ with
              | none => cases heq; exact .betaWeaken0 b₀ b
              | some s₀ => cases heq; exact .betaWeaken1 s₀ b₀ b
          | weakenBang sc s₁ => cases heq; exact .commWeakWeak sc s₁ b
          | contractBang sc s₁ => cases heq; exact .commWeakCont sc s₁ b
          | _ => simp at heq
        · split at h
          · rename_i s' hs'; cases h; exact .stepWeakenScrut (findStep0?_some s hs')
          · split at h
            · rename_i b' hb'; cases h; exact .stepWeakenBody (findStep0?_some b hb')
            · cases h
    | .contractBang s b, t', h => by
        simp only [findStep0?] at h; split at h
        · rename_i r heq; cases h
          cases s with
          | lightProm arg₀ b₀ =>
              cases arg₀ with
              | none =>
                  dsimp only at heq; split at heq
                  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                    cases heq; exact .betaContract0 b₀ b hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
                  · cases heq
              | some s₀ =>
                  dsimp only at heq; split at heq
                  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                    cases heq; exact .betaContract1 s₀ b₀ b hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
                  · cases heq
          | weakenBang sc s₁ => cases heq; exact .commContWeak sc s₁ b
          | contractBang sc s₁ => cases heq; exact .commContCont sc s₁ b
          | _ => simp at heq
        · split at h
          · rename_i s' hs'; cases h; exact .stepContractScrut (findStep0?_some s hs')
          · split at h
            · rename_i b' hb'; cases h; exact .stepContractBody (findStep0?_some b hb')
            · cases h

  /-- List version of `findStep0?_some`. -/
  theorem findStep0List?_some {hasA hasB : Bool} :
      ∀ (ts : List LLLTerm) {ts' : List LLLTerm},
      findStep0List? hasA hasB ts = some ts' → Step0List hasA hasB ts ts'
    | [], _, h => by simp [findStep0List?] at h
    | t :: ts, ts', h => by
        simp only [findStep0List?] at h; split at h
        · rename_i t' ht'; cases h; exact .head (findStep0?_some t ht')
        · split at h
          · rename_i ts'' hts''; cases h; exact .tail (findStep0List?_some ts hts'')
          · cases h
end

mutual
  /-- Completeness helper: if `Step0 hasA hasB t t'` holds, `findStep0? hasA hasB t` cannot be `none`. -/
  theorem step0_absurd_findStep0_none {hasA hasB : Bool} :
      ∀ {t t' : LLLTerm}, Step0 hasA hasB t t' → findStep0? hasA hasB t = none → False
    | _, _, .betaUnit _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .betaLolli _ _ _ hA h0, h => by simp [findStep0?, hA, h0] at h
    | _, _, .betaTensor _ _ _ hA h0 h1, h => by simp [findStep0?, hA, h0, h1] at h
    | _, _, .betaOplusL _ _ _ _ _ hA h0 hi hc, h => by
        simp [findStep0?, hA, h0, (checkCaseRange_iff _ _).mpr hi, hc] at h
    | _, _, .betaOplusR _ _ _ _ _ hA h0 hi hc, h => by
        simp [findStep0?, hA, h0, (checkCaseRange_iff _ _).mpr hi, hc] at h
    | _, _, .betaForall _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .betaWeaken0 _ _, h => by simp [findStep0?] at h
    | _, _, .betaWeaken1 _ _ _, h => by simp [findStep0?] at h
    | _, _, .betaContract0 _ _ hB h0 h1 hc, h => by simp [findStep0?, hB, h0, h1, hc] at h
    | _, _, .betaContract1 _ _ _ hB h0 h1 hb hc, h => by simp [findStep0?, hB, h0, h1, hb, hc] at h
    | _, _, .betaLightLight0 _ _ h0 h1 h2, h => by simp [findStep0?, h0, h1, h2] at h
    | _, _, .betaLightLight1 _ _ _ h0 h1 h2 h3, h => by simp [findStep0?, h0, h1, h2, h3] at h
    | _, _, .betaParaLight0 vs₁ vs₂ b₀ b h0 hc, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · rename_i hnone
          exact findParaBox?_none b [] (vs₁ ++ [.lightProm none b₀] ++ vs₂) hnone vs₁ _ vs₂ rfl
            (Nat.zero_le _) ⟨h0, Or.inl ⟨b₀, rfl, hc⟩⟩
    | _, _, .betaParaLight1 vs₁ vs₂ s b₀ b h0 h1 hc, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · rename_i hnone
          exact findParaBox?_none b [] (vs₁ ++ [.lightProm (some s) b₀] ++ vs₂) hnone vs₁ _ vs₂ rfl
            (Nat.zero_le _) ⟨h0, Or.inr (Or.inl ⟨s, b₀, rfl, h1, hc⟩)⟩
    | _, _, .betaParaPara vs₁ vs₂ iargs b₀ b h0 hi hc, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · rename_i hnone
          exact findParaBox?_none b [] (vs₁ ++ [.paraProm iargs b₀] ++ vs₂) hnone vs₁ _ vs₂ rfl
            (Nat.zero_le _) ⟨h0, Or.inr (Or.inr ⟨iargs, b₀, rfl, hi, hc⟩)⟩
    | _, _, .commLetUnitWeak _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commLetUnitCont _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commAppWeak _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commAppCont _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commLetPairWeak _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commLetPairCont _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commCaseSumWeak _ _ _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commCaseSumCont _ _ _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commTAppWeak _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commTAppCont _ _ _ hA, h => by simp [findStep0?, hA] at h
    | _, _, .commWeakWeak _ _ _, h => by simp [findStep0?] at h
    | _, _, .commWeakCont _ _ _, h => by simp [findStep0?] at h
    | _, _, .commContWeak _ _ _, h => by simp [findStep0?] at h
    | _, _, .commContCont _ _ _, h => by simp [findStep0?] at h
    | _, _, .stepLetUnitL hs, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hs (by assumption)
    | _, _, .stepLetUnitR hb, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact step0_absurd_findStep0_none hb (by assumption)
    | _, _, .stepLam hb, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · exact step0_absurd_findStep0_none hb (by assumption)
    | _, _, .stepAppL hf, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hf (by assumption)
    | _, _, .stepAppR ha, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact step0_absurd_findStep0_none ha (by assumption)
    | _, _, .stepPairL ha, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · exact step0_absurd_findStep0_none ha (by assumption)
    | _, _, .stepPairR hb, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hb (by assumption)
    | _, _, .stepLetPairL hs, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hs (by assumption)
    | _, _, .stepLetPairR hb, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact step0_absurd_findStep0_none hb (by assumption)
    | _, _, .stepInl hv, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · exact step0_absurd_findStep0_none hv (by assumption)
    | _, _, .stepInr hv, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · exact step0_absurd_findStep0_none hv (by assumption)
    | _, _, .stepCaseEnv he, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0List_absurd_findStep0List_none he (by assumption)
    | _, _, .stepCaseScrut hs, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact step0_absurd_findStep0_none hs (by assumption)
    | _, _, .stepCaseL hu₁, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · exact step0_absurd_findStep0_none hu₁ (by assumption)
    | _, _, .stepCaseR hu₂, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · exact step0_absurd_findStep0_none hu₂ (by assumption)
    | _, _, .stepTLam hb, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · exact step0_absurd_findStep0_none hb (by assumption)
    | _, _, .stepTApp hf, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hf (by assumption)
    | _, _, .stepLightPromArg hs, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hs (by assumption)
    | _, _, .stepParaPromArgs ha, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0List_absurd_findStep0List_none ha (by assumption)
    | _, _, .stepWeakenScrut hs, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hs (by assumption)
    | _, _, .stepWeakenBody hb, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact step0_absurd_findStep0_none hb (by assumption)
    | _, _, .stepContractScrut hs, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0_absurd_findStep0_none hs (by assumption)
    | _, _, .stepContractBody hb, h => by
        simp only [findStep0?] at h; split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact step0_absurd_findStep0_none hb (by assumption)

  /-- List completeness helper for `findStep0List?`. -/
  theorem step0List_absurd_findStep0List_none {hasA hasB : Bool} :
      ∀ {ts ts' : List LLLTerm}, Step0List hasA hasB ts ts' → findStep0List? hasA hasB ts = none → False
    | _, _, .head ht, h => by
        simp only [findStep0List?] at h; split at h
        · cases h
        · exact step0_absurd_findStep0_none ht (by assumption)
    | _, _, .tail hts, h => by
        simp only [findStep0List?] at h; split at h
        · cases h
        · split at h
          · cases h
          · exact step0List_absurd_findStep0List_none hts (by assumption)
end

/-- Completeness of `findStep0?`: returning `none` yields `NormalForm (Step0 hasA hasB) t`. -/
theorem findStep0?_none {hasA hasB : Bool} {t : LLLTerm}
    (h : findStep0? hasA hasB t = none) : NormalForm (Step0 hasA hasB) t :=
  fun _ hstep => step0_absurd_findStep0_none hstep h

/-- Iterative Phase `0a` reduction driver. -/
def iterStep0a : Nat → LLLTerm → LLLTerm × Nat
  | 0, t => (t, 0)
  | gas + 1, t =>
      match findStep0? true false t with
      | none => (t, 0)
      | some t' =>
          let res := iterStep0a gas t'
          (res.1, res.2 + 1)

/-- Correctness and quadratic step bound for `iterStep0a`. -/
theorem iterStep0a_spec : ∀ (gas : Nat) (t : LLLTerm), meas0a t ≤ gas →
    let res := iterStep0a gas t
    LLLSteps t res.2 res.1 ∧
    findStep0? true false res.1 = none ∧
    NormalForm Step0a res.1 ∧
    termSize res.1 ≤ termSize t ∧
    boxDepth res.1 ≤ boxDepth t ∧
    res.2 ≤ meas0a t
  | 0, t, hgas => by
      have hm := (size0_bounds t).1
      simp only [meas0a] at hgas; omega
  | gas + 1, t, hgas => by
      cases hfind : findStep0? true false t with
      | none =>
          simp only [iterStep0a]; rw [hfind]
          exact ⟨.refl t, hfind, findStep0?_none hfind, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩
      | some t' =>
          have hstep : Step0a t t' := findStep0?_some t hfind
          have hdec := (step0a_decreases_meas0a hstep).2.2.2
          have hsz := step0a_preserves_termSize hstep
          have hlstep : LLLStep t t' := step0_to_lllStep hstep
          have hbd := lllStep_preserves_boxDepth hlstep
          have hih := iterStep0a_spec gas t' (by omega)
          simp only [iterStep0a]; rw [hfind]; dsimp only
          exact ⟨.step hlstep hih.1, hih.2.1, hih.2.2.1,
            Nat.le_trans hih.2.2.2.1 hsz, Nat.le_trans hih.2.2.2.2.1 hbd, by omega⟩

end DepthZeroPhases

end PNP.LightLinearLogic

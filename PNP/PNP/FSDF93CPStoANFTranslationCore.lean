/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FSDF93ANFSyntaxAndCEKCore

/-!
# One-Pass Linear-Time A-Normalization (`toANF`) and Direct `A`-Reduction Algebra

This module implements the core compilation and term-rewriting theory of Cormac Flanagan,
Amr Sabry, Bruce F. Duba, and Matthias Felleisen, *"The essence of compiling with continuations"*
(PLDI '93, pp. 237–247, June 1993, `doi:10.1145/155090.155113`).

## Main Components

1. **One-Pass Linear-Time A-Normalization (`norm`, `toANF`):**
   - First-order continuation-target representation `ANFTarget` (`.tail`, `.bind body`,
     `.joinCall j`) corresponding directly to the administrative-free CPS + un-CPS fusion of
     Flanagan et al. (1993, Figure 9), extended with join-point `let`-continuations for `if0`
     (Section 5) so that continuation bodies are never duplicated across conditional branches.
   - Structural ANF soundness (`IsStrictANFSrc`, `anfToSrc_isStrictANF`, `toANF_isStrictANF`):
     every argument to `app`, `binOp`, and `if0` in `anfToSrc (toANF e)` is a syntactic value, and
     every intermediate computation is named by `letE`.
2. **Linear Size Bound & Exponential-Blowup Contrast:**
   - Full-language linear size theorem (`anfSize_toANF_le`): `anfSize (toANF e) ≤ 14 * srcSize e + 3`
     for every `e : SrcExpr`, including arbitrarily nested `if0` expressions.
   - Tighter bound (`anfSize_toANF_if0Free_le`) on the `if0`-free `let`/arithmetic/application
     fragment: `anfSize (toANF e) ≤ 5 * srcSize e + 3`.
   - Contrast with naive context-duplicating `if0` normalization (`nestedIf0Chain`,
     `naiveIf0Size_ge_pow`, `toANF_nestedIf0Chain_linear`): naive duplication grows as `≥ 2^n`
     while join-point `toANF` stays strictly linear (`O(n)`).
3. **Exact Syntactic Idempotence on ANF (`toANF_anfToSrc`, `toANF_idempotent`):**
   - Proves `toANF (anfToSrc a) = a` for every `a : ANFExpr`, hence
     `toANF (anfToSrc (toANF e)) = toANF e` with zero administrative redexes left behind.
4. **Direct `A`-Reduction Algebra (`ARedHead`, `ARed`, `ARedStar`):**
   - Full `A`-normalizing rewrite system: `let`-flattening (`aLet`), `let`-hoisting across
     application/arithmetic/`if0` contexts (`aAppL`, `aAppR`, `aBinL`, `aBinR`, `aIf0`),
     `if0`-hoisting (`aIf0Let`, `aIf0AppL`, `aIf0AppR`, `aIf0BinL`, `aIf0BinR`, `aIf0If0`), and
     atomic `β_v` (`aBetaAtom`: `let x = a in e ↦ e[x := a]`), closed under all term contexts.
   - Polynomial weight measure `aWeight : SrcExpr → Nat` proving **Strong Normalization**
     (`aRed_strongly_normalizing`), full critical-pair **Local Confluence**
     (`aRed_locally_confluent`), **Newman's Lemma** (`newman_lemma`), **Confluence / Church–Rosser**
     (`aRed_confluent`), and **Unique `A`-Normal Forms** (`aRed_unique_nf`).
   - Operational soundness (`aRed_preserves_srcEnvEval`): every `A`-reduction step preserves
     observable CBV semantics.

## Prior Art

The direct one-pass `toANF` translation and the `A`-reduction calculus are due to Flanagan, Sabry,
Duba, and Felleisen (PLDI '93, `doi:10.1145/155090.155113`) and Sabry and Felleisen (1993).
Join-point continuations and non-duplicating `if` compilation were further developed by Kennedy
(ICFP '07) and Maurer, Downen, Ariola, and Peyton Jones (PLDI '17). Prior formalizations of ANF
translations and `A`-reductions exist in Coq/Rocq (including CertiCoq), Isabelle/HOL, and Lean.
-/

set_option autoImplicit false

namespace PNP.FSDF93CPStoANFTranslationCore

open PNP.FSDF93ANFSyntaxAndCEKCore

/-! ## Section 1: Strict ANF Predicate on Source Syntax -/

mutual
  /-- Structural predicate asserting that a source expression `e : SrcExpr` is a strict ANF
  atomic value (`var`, `natLit`, or `lam` with strict-ANF body). -/
  inductive IsStrictANFVal : SrcExpr → Prop where
    | var (i : Nat) : IsStrictANFVal (.var i)
    | natLit (n : Nat) : IsStrictANFVal (.natLit n)
    | lam {body : SrcExpr} (hb : IsStrictANFSrc body) : IsStrictANFVal (.lam body)

  /-- Simple computation allowed on the RHS of a `letE` in strict ANF. -/
  inductive IsStrictANFComp : SrcExpr → Prop where
    | val {v : SrcExpr} (hv : IsStrictANFVal v) : IsStrictANFComp v
    | app {v₁ v₂ : SrcExpr} (h₁ : IsStrictANFVal v₁) (h₂ : IsStrictANFVal v₂) :
        IsStrictANFComp (.app v₁ v₂)
    | binOp (op : BinOp) {v₁ v₂ : SrcExpr} (h₁ : IsStrictANFVal v₁) (h₂ : IsStrictANFVal v₂) :
        IsStrictANFComp (.binOp op v₁ v₂)

  /-- Top-level strict ANF predicate on `SrcExpr`: every argument of `app`, `binOp`, and `if0` is
  a syntactic value (`IsStrictANFVal`), every `letE` RHS is a simple computation, and every `lam`
  body is in strict ANF. -/
  inductive IsStrictANFSrc : SrcExpr → Prop where
    | ret {v : SrcExpr} (hv : IsStrictANFVal v) : IsStrictANFSrc v
    | letE {c body : SrcExpr} (hc : IsStrictANFComp c) (hb : IsStrictANFSrc body) :
        IsStrictANFSrc (.letE c body)
    | if0 {v e₁ e₂ : SrcExpr} (hv : IsStrictANFVal v)
        (h₁ : IsStrictANFSrc e₁) (h₂ : IsStrictANFSrc e₂) :
        IsStrictANFSrc (.if0 v e₁ e₂)
    | tailApp {v₁ v₂ : SrcExpr} (h₁ : IsStrictANFVal v₁) (h₂ : IsStrictANFVal v₂) :
        IsStrictANFSrc (.app v₁ v₂)
end

/-- Every `IsStrictANFVal` expression is a syntactic CBV value (`IsSrcVal`). -/
theorem IsStrictANFVal.toIsSrcVal {e : SrcExpr} (h : IsStrictANFVal e) : IsSrcVal e := by
  cases h with
  | var i => exact .var i
  | natLit n => exact .natLit n
  | lam _ => exact .lam _

mutual
  /-- Every `ANFVal` embeds via `anfValToSrc` into a strict ANF value. -/
  theorem anfValToSrc_isStrictANF : (v : ANFVal) → IsStrictANFVal (anfValToSrc v)
    | .var i => .var i
    | .nat n => .natLit n
    | .lam b => .lam (anfToSrc_isStrictANF b)

  /-- Every `ANFComp` embeds via `anfCompToSrc` into a strict ANF simple computation. -/
  theorem anfCompToSrc_isStrictANF : (c : ANFComp) → IsStrictANFComp (anfCompToSrc c)
    | .val v => .val (anfValToSrc_isStrictANF v)
    | .app v₁ v₂ => .app (anfValToSrc_isStrictANF v₁) (anfValToSrc_isStrictANF v₂)
    | .binOp op v₁ v₂ => .binOp op (anfValToSrc_isStrictANF v₁) (anfValToSrc_isStrictANF v₂)

  /-- Every `ANFExpr` embeds via `anfToSrc` into a strict ANF source expression. -/
  theorem anfToSrc_isStrictANF : (a : ANFExpr) → IsStrictANFSrc (anfToSrc a)
    | .ret v => .ret (anfValToSrc_isStrictANF v)
    | .letC c b => .letE (anfCompToSrc_isStrictANF c) (anfToSrc_isStrictANF b)
    | .if0 v e₁ e₂ =>
        .if0 (anfValToSrc_isStrictANF v) (anfToSrc_isStrictANF e₁) (anfToSrc_isStrictANF e₂)
    | .tailApp v₁ v₂ => .tailApp (anfValToSrc_isStrictANF v₁) (anfValToSrc_isStrictANF v₂)
end

/-! ## Section 2: One-Pass Linear-Time A-Normalization (`norm`, `toANF`) -/

/-- Reified first-order continuation target for the one-pass A-normalizer `norm`:
- `.tail`: tail position (return or tail call directly),
- `.bind body`: bind the expression's result as de Bruijn index `0` in `body`,
- `.joinCall j`: jump to the join-point continuation closure bound at de Bruijn index `j`. -/
inductive ANFTarget where
  | tail
  | bind (body : ANFExpr)
  | joinCall (jIdx : Nat)
  deriving DecidableEq, Repr

/-- Shifts an `ANFTarget` upward by `d` ambient binders (preserving binder `0` inside `.bind`). -/
def ANFTarget.shift (d : Nat) : ANFTarget → ANFTarget
  | .tail => .tail
  | .bind body => .bind (anfShift d 1 body)
  | .joinCall j => .joinCall (j + d)

/-- Shifting a target by `0` is the identity. -/
@[simp] theorem ANFTarget.shift_zero (t : ANFTarget) : t.shift 0 = t := by
  cases t with
  | tail => rfl
  | bind b => simp [ANFTarget.shift]
  | joinCall j => simp [ANFTarget.shift]

/-- Plugs an atomic `ANFVal` into an `ANFTarget`. -/
def applyTargetVal (v : ANFVal) : ANFTarget → ANFExpr
  | .tail => .ret v
  | .bind body => .letC (.val v) body
  | .joinCall j => .tailApp (.var j) v

/-- Plugs a simple `ANFComp` into an `ANFTarget` without creating redundant administrative `let`s. -/
def applyTargetComp (c : ANFComp) : ANFTarget → ANFExpr
  | .tail =>
      match c with
      | .val v => .ret v
      | .app v₁ v₂ => .tailApp v₁ v₂
      | .binOp op v₁ v₂ => .letC (.binOp op v₁ v₂) (.ret (.var 0))
  | .bind body => .letC c body
  | .joinCall j =>
      match c with
      | .val v => .tailApp (.var j) v
      | .app v₁ v₂ => .letC (.app v₁ v₂) (.tailApp (.var (j + 1)) (.var 0))
      | .binOp op v₁ v₂ => .letC (.binOp op v₁ v₂) (.tailApp (.var (j + 1)) (.var 0))

/-- One-pass target-directed A-normalizer (Flanagan et al. 1993, Figure 9 + Section 5 join points):
normalizes `e : SrcExpr` directly into `ANFExpr` for continuation target `t : ANFTarget` without
duplicating continuation bodies across `if0` branches. -/
def norm (e : SrcExpr) (t : ANFTarget) : ANFExpr :=
  match e with
  | .var i => applyTargetVal (.var i) t
  | .natLit n => applyTargetVal (.nat n) t
  | .lam b => applyTargetVal (.lam (norm b .tail)) t
  | .app e₁ e₂ =>
      match e₁, e₂ with
      | .var i₁, .var i₂ => applyTargetComp (.app (.var i₁) (.var i₂)) t
      | .var i₁, .natLit n₂ => applyTargetComp (.app (.var i₁) (.nat n₂)) t
      | .var i₁, .lam b₂ => applyTargetComp (.app (.var i₁) (.lam (norm b₂ .tail))) t
      | .natLit n₁, .var i₂ => applyTargetComp (.app (.nat n₁) (.var i₂)) t
      | .natLit n₁, .natLit n₂ => applyTargetComp (.app (.nat n₁) (.nat n₂)) t
      | .natLit n₁, .lam b₂ => applyTargetComp (.app (.nat n₁) (.lam (norm b₂ .tail))) t
      | .lam b₁, .var i₂ => applyTargetComp (.app (.lam (norm b₁ .tail)) (.var i₂)) t
      | .lam b₁, .natLit n₂ => applyTargetComp (.app (.lam (norm b₁ .tail)) (.nat n₂)) t
      | .lam b₁, .lam b₂ =>
          applyTargetComp (.app (.lam (norm b₁ .tail)) (.lam (norm b₂ .tail))) t
      | .var i₁, e₂ =>
          norm e₂ (.bind (applyTargetComp (.app (.var (i₁ + 1)) (.var 0)) (t.shift 1)))
      | .natLit n₁, e₂ =>
          norm e₂ (.bind (applyTargetComp (.app (.nat n₁) (.var 0)) (t.shift 1)))
      | .lam b₁, e₂ =>
          norm e₂ (.bind (applyTargetComp
            (.app (.lam (anfShift 1 1 (norm b₁ .tail))) (.var 0)) (t.shift 1)))
      | e₁, .var i₂ =>
          norm e₁ (.bind (applyTargetComp (.app (.var 0) (.var (i₂ + 1))) (t.shift 1)))
      | e₁, .natLit n₂ =>
          norm e₁ (.bind (applyTargetComp (.app (.var 0) (.nat n₂)) (t.shift 1)))
      | e₁, .lam b₂ =>
          norm e₁ (.bind (applyTargetComp
            (.app (.var 0) (.lam (anfShift 1 1 (norm b₂ .tail)))) (t.shift 1)))
      | e₁, e₂ =>
          norm e₁ (.bind (norm (e₂.shift 1 0)
            (.bind (applyTargetComp (.app (.var 1) (.var 0)) (t.shift 2)))))
  | .binOp op e₁ e₂ =>
      match e₁, e₂ with
      | .var i₁, .var i₂ => applyTargetComp (.binOp op (.var i₁) (.var i₂)) t
      | .var i₁, .natLit n₂ => applyTargetComp (.binOp op (.var i₁) (.nat n₂)) t
      | .var i₁, .lam b₂ => applyTargetComp (.binOp op (.var i₁) (.lam (norm b₂ .tail))) t
      | .natLit n₁, .var i₂ => applyTargetComp (.binOp op (.nat n₁) (.var i₂)) t
      | .natLit n₁, .natLit n₂ => applyTargetComp (.binOp op (.nat n₁) (.nat n₂)) t
      | .natLit n₁, .lam b₂ => applyTargetComp (.binOp op (.nat n₁) (.lam (norm b₂ .tail))) t
      | .lam b₁, .var i₂ => applyTargetComp (.binOp op (.lam (norm b₁ .tail)) (.var i₂)) t
      | .lam b₁, .natLit n₂ => applyTargetComp (.binOp op (.lam (norm b₁ .tail)) (.nat n₂)) t
      | .lam b₁, .lam b₂ =>
          applyTargetComp (.binOp op (.lam (norm b₁ .tail)) (.lam (norm b₂ .tail))) t
      | .var i₁, e₂ =>
          norm e₂ (.bind (applyTargetComp (.binOp op (.var (i₁ + 1)) (.var 0)) (t.shift 1)))
      | .natLit n₁, e₂ =>
          norm e₂ (.bind (applyTargetComp (.binOp op (.nat n₁) (.var 0)) (t.shift 1)))
      | .lam b₁, e₂ =>
          norm e₂ (.bind (applyTargetComp
            (.binOp op (.lam (anfShift 1 1 (norm b₁ .tail))) (.var 0)) (t.shift 1)))
      | e₁, .var i₂ =>
          norm e₁ (.bind (applyTargetComp (.binOp op (.var 0) (.var (i₂ + 1))) (t.shift 1)))
      | e₁, .natLit n₂ =>
          norm e₁ (.bind (applyTargetComp (.binOp op (.var 0) (.nat n₂)) (t.shift 1)))
      | e₁, .lam b₂ =>
          norm e₁ (.bind (applyTargetComp
            (.binOp op (.var 0) (.lam (anfShift 1 1 (norm b₂ .tail)))) (t.shift 1)))
      | e₁, e₂ =>
          norm e₁ (.bind (norm (e₂.shift 1 0)
            (.bind (applyTargetComp (.binOp op (.var 1) (.var 0)) (t.shift 2)))))
  | .letE r b =>
      norm r (.bind (norm b (t.shift 1)))
  | .if0 c e₁ e₂ =>
      match t with
      | .tail =>
          match c with
          | .var i => .if0 (.var i) (norm e₁ .tail) (norm e₂ .tail)
          | .natLit n => .if0 (.nat n) (norm e₁ .tail) (norm e₂ .tail)
          | .lam b => .if0 (.lam (norm b .tail)) (norm e₁ .tail) (norm e₂ .tail)
          | c => norm c (.bind (.if0 (.var 0) (norm (e₁.shift 1 0) .tail)
              (norm (e₂.shift 1 0) .tail)))
      | .joinCall j =>
          match c with
          | .var i => .if0 (.var i) (norm e₁ (.joinCall j)) (norm e₂ (.joinCall j))
          | .natLit n => .if0 (.nat n) (norm e₁ (.joinCall j)) (norm e₂ (.joinCall j))
          | .lam b => .if0 (.lam (norm b .tail)) (norm e₁ (.joinCall j)) (norm e₂ (.joinCall j))
          | c => norm c (.bind (.if0 (.var 0)
              (norm (e₁.shift 1 0) (.joinCall (j + 1)))
              (norm (e₂.shift 1 0) (.joinCall (j + 1)))))
      | .bind body =>
          match c with
          | .var i =>
              .letC (.val (.lam body))
                (.if0 (.var (i + 1)) (norm (e₁.shift 1 0) (.joinCall 0))
                  (norm (e₂.shift 1 0) (.joinCall 0)))
          | .natLit n =>
              .letC (.val (.lam body))
                (.if0 (.nat n) (norm (e₁.shift 1 0) (.joinCall 0))
                  (norm (e₂.shift 1 0) (.joinCall 0)))
          | .lam b =>
              .letC (.val (.lam body))
                (.if0 (.lam (anfShift 1 1 (norm b .tail)))
                  (norm (e₁.shift 1 0) (.joinCall 0))
                  (norm (e₂.shift 1 0) (.joinCall 0)))
          | c =>
              norm c (.bind (.letC (.val (.lam (anfShift 1 1 body)))
                (.if0 (.var 1) (norm (e₁.shift 2 0) (.joinCall 0))
                  (norm (e₂.shift 2 0) (.joinCall 0)))))
termination_by srcSize e
decreasing_by all_goals simp [srcSize] <;> omega

/-- Top-level one-pass linear-time A-normalization compiler `toANF : SrcExpr → ANFExpr`. -/
def toANF (e : SrcExpr) : ANFExpr :=
  norm e .tail

/-- Every output of `toANF` embeds into a strict A-Normal Form source expression. -/
theorem toANF_isStrictANF (e : SrcExpr) : IsStrictANFSrc (anfToSrc (toANF e)) :=
  anfToSrc_isStrictANF (toANF e)

/-! ### Helper Unfolding Lemmas for `norm` on Values -/

/-- Translating an `ANFVal` embedded into `SrcExpr` via `norm` is `applyTargetVal`. -/
theorem norm_anfValToSrc (v : ANFVal) (t : ANFTarget)
    (hId : ∀ b : ANFExpr, anfSize b < anfValSize v → norm (anfToSrc b) .tail = b) :
    norm (anfValToSrc v) t = applyTargetVal v t := by
  cases v with
  | var i => simp [anfValToSrc, norm]
  | nat n => simp [anfValToSrc, norm]
  | lam b =>
      simp only [anfValToSrc]
      rw [norm]
      have hb : norm (anfToSrc b) .tail = b := hId b (by simp [anfValSize])
      rw [hb]

/-- Strong-induction helper for `norm_tail_anfToSrc`. -/
theorem norm_tail_anfToSrc_aux (k : Nat) :
    ∀ a : ANFExpr, anfSize a ≤ k → norm (anfToSrc a) .tail = a := by
  induction k with
  | zero =>
      intro a ha
      cases a <;> simp [anfSize] at ha
  | succ k ih =>
      intro a ha
      cases a with
      | ret v =>
          cases v with
          | var i => simp [anfToSrc, anfValToSrc, norm, applyTargetVal]
          | nat n => simp [anfToSrc, anfValToSrc, norm, applyTargetVal]
          | lam b =>
              simp only [anfToSrc, anfValToSrc]
              rw [norm]
              simp only [applyTargetVal]
              congr 2
              exact ih b (by simp [anfSize, anfValSize] at ha; omega)
      | tailApp v₁ v₂ =>
          cases v₁ with
          | var i₁ =>
              cases v₂ with
              | var i₂ => simp [anfToSrc, anfValToSrc, norm, applyTargetComp]
              | nat n₂ => simp [anfToSrc, anfValToSrc, norm, applyTargetComp]
              | lam b₂ =>
                  simp only [anfToSrc, anfValToSrc]
                  rw [norm]; simp only [applyTargetComp]
                  congr 2; exact ih b₂ (by simp [anfSize, anfValSize] at ha; omega)
          | nat n₁ =>
              cases v₂ with
              | var i₂ => simp [anfToSrc, anfValToSrc, norm, applyTargetComp]
              | nat n₂ => simp [anfToSrc, anfValToSrc, norm, applyTargetComp]
              | lam b₂ =>
                  simp only [anfToSrc, anfValToSrc]
                  rw [norm]; simp only [applyTargetComp]
                  congr 2; exact ih b₂ (by simp [anfSize, anfValSize] at ha; omega)
          | lam b₁ =>
              cases v₂ with
              | var i₂ =>
                  simp only [anfToSrc, anfValToSrc]
                  rw [norm]; simp only [applyTargetComp]
                  congr 2; exact ih b₁ (by simp [anfSize, anfValSize] at ha; omega)
              | nat n₂ =>
                  simp only [anfToSrc, anfValToSrc]
                  rw [norm]; simp only [applyTargetComp]
                  congr 2; exact ih b₁ (by simp [anfSize, anfValSize] at ha; omega)
              | lam b₂ =>
                  simp only [anfToSrc, anfValToSrc]
                  rw [norm]; simp only [applyTargetComp]
                  rw [ih b₁ (by simp [anfSize, anfValSize] at ha; omega),
                      ih b₂ (by simp [anfSize, anfValSize] at ha; omega)]
      | if0 v e₁ e₂ =>
          have h1 : norm (anfToSrc e₁) .tail = e₁ :=
            ih e₁ (by simp [anfSize] at ha; omega)
          have h2 : norm (anfToSrc e₂) .tail = e₂ :=
            ih e₂ (by simp [anfSize] at ha; omega)
          cases v with
          | var i => simp only [anfToSrc, anfValToSrc]; rw [norm]; simp [h1, h2]
          | nat n => simp only [anfToSrc, anfValToSrc]; rw [norm]; simp [h1, h2]
          | lam b =>
              have hb : norm (anfToSrc b) .tail = b :=
                ih b (by simp [anfSize, anfValSize] at ha; omega)
              simp only [anfToSrc, anfValToSrc]; rw [norm]; simp [hb, h1, h2]
      | letC c body =>
          simp only [anfToSrc]
          rw [norm]
          change norm (anfCompToSrc c) (.bind (norm (anfToSrc body) .tail)) = .letC c body
          rw [ih body (by simp [anfSize] at ha; omega)]
          cases c with
          | val v =>
              cases v with
              | var i => simp [anfCompToSrc, anfValToSrc, norm, applyTargetVal]
              | nat n => simp [anfCompToSrc, anfValToSrc, norm, applyTargetVal]
              | lam b =>
                  simp only [anfCompToSrc, anfValToSrc]
                  rw [norm]; simp only [applyTargetVal]
                  rw [ih b (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
          | app v₁ v₂ =>
              cases v₁ with
              | var i₁ =>
                  cases v₂ with
                  | var i₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | nat n₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | lam b₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₂ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
              | nat n₁ =>
                  cases v₂ with
                  | var i₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | nat n₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | lam b₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₂ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
              | lam b₁ =>
                  cases v₂ with
                  | var i₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₁ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
                  | nat n₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₁ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
                  | lam b₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₁ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega),
                          ih b₂ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
          | binOp op v₁ v₂ =>
              cases v₁ with
              | var i₁ =>
                  cases v₂ with
                  | var i₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | nat n₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | lam b₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₂ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
              | nat n₁ =>
                  cases v₂ with
                  | var i₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | nat n₂ => simp [anfCompToSrc, anfValToSrc, norm, applyTargetComp]
                  | lam b₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₂ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
              | lam b₁ =>
                  cases v₂ with
                  | var i₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₁ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
                  | nat n₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₁ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]
                  | lam b₂ =>
                      simp only [anfCompToSrc, anfValToSrc]; rw [norm]; simp only [applyTargetComp]
                      rw [ih b₁ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega),
                          ih b₂ (by simp [anfSize, anfCompSize, anfValSize] at ha; omega)]

/-- Exact syntactic idempotence of `norm · .tail` on `anfToSrc`: normalizing any already-ANF term
recovers the exact same `ANFExpr` with zero administrative redexes. -/
theorem norm_tail_anfToSrc (a : ANFExpr) : norm (anfToSrc a) .tail = a :=
  norm_tail_anfToSrc_aux (anfSize a) a (Nat.le_refl _)

/-- Exact syntactic idempotence of `toANF` on `anfToSrc`. -/
theorem toANF_anfToSrc (a : ANFExpr) : toANF (anfToSrc a) = a :=
  norm_tail_anfToSrc a

/-- Corollary: `toANF` is strictly idempotent (`toANF (anfToSrc (toANF e)) = toANF e`). -/
theorem toANF_idempotent (e : SrcExpr) : toANF (anfToSrc (toANF e)) = toANF e :=
  toANF_anfToSrc (toANF e)

/-! ## Section 3: Linear Size Bound & Exponential-Blowup Contrast -/

/-- Size accounting of a continuation target `ANFTarget`. -/
def targetSize : ANFTarget → Nat
  | .tail => 3
  | .bind body => anfSize body + 1
  | .joinCall _ => 4

/-- Unfolding lemma for `targetSize (.bind body)` without unfolding symbolic `targetSize t`. -/
@[simp] theorem targetSize_bind (body : ANFExpr) : targetSize (.bind body) = anfSize body + 1 := rfl

/-- Unfolding lemma for `targetSize .tail`. -/
@[simp] theorem targetSize_tail : targetSize .tail = 3 := rfl

/-- Unfolding lemma for `targetSize (.joinCall j)`. -/
@[simp] theorem targetSize_joinCall (j : Nat) : targetSize (.joinCall j) = 4 := rfl

/-- Shifting preserves `targetSize` exactly. -/
@[simp] theorem targetSize_shift (d : Nat) (t : ANFTarget) : targetSize (t.shift d) = targetSize t := by
  cases t with
  | tail => rfl
  | bind body => simp [ANFTarget.shift, targetSize]
  | joinCall j => rfl

/-- Exact size bound for `applyTargetVal`. -/
theorem anfSize_applyTargetVal_le (v : ANFVal) (t : ANFTarget) :
    anfSize (applyTargetVal v t) ≤ anfValSize v + targetSize t + 1 := by
  cases t <;> simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, targetSize] <;> omega

/-- Exact size bound for `applyTargetComp`. -/
theorem anfSize_applyTargetComp_le (c : ANFComp) (t : ANFTarget) :
    anfSize (applyTargetComp c t) ≤ anfCompSize c + targetSize t := by
  cases t <;> cases c <;>
    simp only [applyTargetComp, anfSize, anfCompSize, anfValSize, targetSize] <;> omega

/-- Core linear size bound for `norm` across the entire language (including arbitrarily nested
`if0` expressions): `anfSize (norm e t) ≤ 14 * srcSize e + targetSize t`. -/
theorem anfSize_norm_le : (e : SrcExpr) → (t : ANFTarget) →
    anfSize (norm e t) ≤ 14 * srcSize e + targetSize t
  | .var i, t => by
      rw [norm]
      have h := anfSize_applyTargetVal_le (.var i) t
      simp only [anfValSize, srcSize] at h ⊢; omega
  | .natLit n, t => by
      rw [norm]
      have h := anfSize_applyTargetVal_le (.nat n) t
      simp only [anfValSize, srcSize] at h ⊢; omega
  | .lam b, t => by
      rw [norm]
      have h := anfSize_applyTargetVal_le (.lam (norm b .tail)) t
      have ih := anfSize_norm_le b .tail
      simp only [anfValSize, targetSize, srcSize] at h ih ⊢; omega
  | .letE r b, t => by
      rw [norm]
      have ihr := anfSize_norm_le r (.bind (norm b (t.shift 1)))
      have ihb := anfSize_norm_le b (t.shift 1)
      rw [targetSize_shift] at ihb
      dsimp only [targetSize] at ihr
      simp only [srcSize]; omega
  | .app e₁ e₂, t => by
      have ih₁ : ∀ t', anfSize (norm e₁ t') ≤ 14 * srcSize e₁ + targetSize t' :=
        fun t' => anfSize_norm_le e₁ t'
      have ih₂ : ∀ t', anfSize (norm e₂ t') ≤ 14 * srcSize e₂ + targetSize t' :=
        fun t' => anfSize_norm_le e₂ t'
      have ih₂s : ∀ t', anfSize (norm (e₂.shift 1 0) t') ≤ 14 * srcSize e₂ + targetSize t' :=
        fun t' => by simpa [srcSize_shift] using anfSize_norm_le (e₂.shift 1 0) t'
      cases e₁ <;> cases e₂ <;> rw [norm]
      all_goals
        first
        | (intros; contradiction)
        | (refine Nat.le_trans (anfSize_applyTargetComp_le _ _) ?_
           have h1 := ih₁ .tail; have h2 := ih₂ .tail
           try (rw [norm] at h1)
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, targetSize_tail, srcSize]
             at h1 h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₂ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h1 := ih₁ .tail
           try (rw [norm] at h1)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h1 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h2 := ih₂ .tail
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           have h2 := ih₂s (.bind (applyTargetComp (.app (.var 1) (.var 0)) (t.shift 2)))
           rw [targetSize_bind] at h2
           have hc := anfSize_applyTargetComp_le (.app (.var 1) (.var 0)) (t.shift 2)
           rw [targetSize_shift] at hc
           simp only [anfCompSize, anfValSize, srcSize] at h2 hc ⊢
           omega)
  | .binOp op e₁ e₂, t => by
      have ih₁ : ∀ t', anfSize (norm e₁ t') ≤ 14 * srcSize e₁ + targetSize t' :=
        fun t' => anfSize_norm_le e₁ t'
      have ih₂ : ∀ t', anfSize (norm e₂ t') ≤ 14 * srcSize e₂ + targetSize t' :=
        fun t' => anfSize_norm_le e₂ t'
      have ih₂s : ∀ t', anfSize (norm (e₂.shift 1 0) t') ≤ 14 * srcSize e₂ + targetSize t' :=
        fun t' => by simpa [srcSize_shift] using anfSize_norm_le (e₂.shift 1 0) t'
      cases e₁ <;> cases e₂ <;> rw [norm]
      all_goals
        first
        | (intros; contradiction)
        | (refine Nat.le_trans (anfSize_applyTargetComp_le _ _) ?_
           have h1 := ih₁ .tail; have h2 := ih₂ .tail
           try (rw [norm] at h1)
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, targetSize_tail, srcSize]
             at h1 h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₂ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h1 := ih₁ .tail
           try (rw [norm] at h1)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h1 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h2 := ih₂ .tail
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           have h2 := ih₂s (.bind (applyTargetComp (.binOp op (.var 1) (.var 0)) (t.shift 2)))
           rw [targetSize_bind] at h2
           have hc := anfSize_applyTargetComp_le (.binOp op (.var 1) (.var 0)) (t.shift 2)
           rw [targetSize_shift] at hc
           simp only [anfCompSize, anfValSize, srcSize] at h2 hc ⊢
           omega)
  | .if0 c e₁ e₂, t => by
      have ihc : ∀ t', anfSize (norm c t') ≤ 14 * srcSize c + targetSize t' :=
        fun t' => anfSize_norm_le c t'
      have ih₁ : ∀ d t', anfSize (norm (e₁.shift d 0) t') ≤ 14 * srcSize e₁ + targetSize t' :=
        fun d t' => by simpa [srcSize_shift] using anfSize_norm_le (e₁.shift d 0) t'
      have ih₂ : ∀ d t', anfSize (norm (e₂.shift d 0) t') ≤ 14 * srcSize e₂ + targetSize t' :=
        fun d t' => by simpa [srcSize_shift] using anfSize_norm_le (e₂.shift d 0) t'
      cases t with
      | tail =>
          cases c <;> rw [norm]
          all_goals
            first
            | (intros; contradiction)
            | (have hc := ihc .tail; try (rw [norm] at hc)
               have h1 := ih₁ 0 .tail; have h2 := ih₂ 0 .tail
               simp only [SrcExpr.shift_zero, applyTargetVal, anfSize, anfValSize, targetSize_tail,
                 srcSize] at hc h1 h2 ⊢
               omega)
            | (refine Nat.le_trans (ihc _) ?_
               have h1 := ih₁ 1 .tail; have h2 := ih₂ 1 .tail
               simp only [anfSize, anfValSize, targetSize_bind, targetSize_tail, srcSize]
                 at h1 h2 ⊢
               omega)
      | joinCall j =>
          cases c <;> rw [norm]
          all_goals
            first
            | (intros; contradiction)
            | (have hc := ihc .tail; try (rw [norm] at hc)
               have h1 := ih₁ 0 (.joinCall j); have h2 := ih₂ 0 (.joinCall j)
               simp only [SrcExpr.shift_zero, applyTargetVal, anfSize, anfValSize, targetSize_tail,
                 targetSize_joinCall, srcSize] at hc h1 h2 ⊢
               omega)
            | (refine Nat.le_trans (ihc _) ?_
               have h1 := ih₁ 1 (.joinCall (j + 1)); have h2 := ih₂ 1 (.joinCall (j + 1))
               simp only [anfSize, anfValSize, targetSize_bind, targetSize_joinCall, srcSize]
                 at h1 h2 ⊢
               omega)
      | bind body =>
          cases c <;> rw [norm]
          all_goals
            first
            | (intros; contradiction)
            | (have hc := ihc .tail; try (rw [norm] at hc)
               have h1 := ih₁ 1 (.joinCall 0); have h2 := ih₂ 1 (.joinCall 0)
               simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
                 targetSize_tail, targetSize_bind, targetSize_joinCall, srcSize] at hc h1 h2 ⊢
               omega)
            | (refine Nat.le_trans (ihc _) ?_
               have h1 := ih₁ 2 (.joinCall 0); have h2 := ih₂ 2 (.joinCall 0)
               simp only [anfSize, anfCompSize, anfValSize, anfSize_shift, targetSize_bind,
                 targetSize_joinCall, srcSize] at h1 h2 ⊢
               omega)
termination_by e _ => srcSize e
decreasing_by all_goals (try simp only [srcSize_shift]); simp only [srcSize]; omega

/-- Full-language linear size bound for `toANF`: `anfSize (toANF e) ≤ 14 * srcSize e + 3`. -/
theorem anfSize_toANF_le (e : SrcExpr) : anfSize (toANF e) ≤ 14 * srcSize e + 3 :=
  anfSize_norm_le e .tail

/-- Predicate identifying the `if0`-free (`let`/arithmetic/application/`lam`) fragment. -/
def IsIf0Free : SrcExpr → Prop
  | .var _ => True
  | .natLit _ => True
  | .lam b => IsIf0Free b
  | .app e₁ e₂ => IsIf0Free e₁ ∧ IsIf0Free e₂
  | .binOp _ e₁ e₂ => IsIf0Free e₁ ∧ IsIf0Free e₂
  | .if0 _ _ _ => False
  | .letE r b => IsIf0Free r ∧ IsIf0Free b

/-- Shifting preserves `IsIf0Free`. -/
theorem isIf0Free_rename {ρ : Nat → Nat} {e : SrcExpr} (h : IsIf0Free e) :
    IsIf0Free (e.rename ρ) := by
  induction e generalizing ρ with
  | var _ => trivial
  | natLit _ => trivial
  | lam b ih => exact ih h
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | binOp _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | if0 _ _ _ => exact False.elim h
  | letE _ _ ihr ihb => exact ⟨ihr h.1, ihb h.2⟩

/-- Sharper linear size bound (`≤ 5 * srcSize e + targetSize t`) on the `if0`-free fragment. -/
theorem anfSize_norm_if0Free_le : (e : SrcExpr) → IsIf0Free e → (t : ANFTarget) →
    anfSize (norm e t) ≤ 5 * srcSize e + targetSize t
  | .var i, _, t => by
      rw [norm]
      have h := anfSize_applyTargetVal_le (.var i) t
      simp only [anfValSize, srcSize] at h ⊢; omega
  | .natLit n, _, t => by
      rw [norm]
      have h := anfSize_applyTargetVal_le (.nat n) t
      simp only [anfValSize, srcSize] at h ⊢; omega
  | .lam b, hfree, t => by
      rw [norm]
      have h := anfSize_applyTargetVal_le (.lam (norm b .tail)) t
      have ih := anfSize_norm_if0Free_le b hfree .tail
      simp only [anfValSize, targetSize, srcSize] at h ih ⊢; omega
  | .letE r b, hfree, t => by
      rw [norm]
      have ihr := anfSize_norm_if0Free_le r hfree.1 (.bind (norm b (t.shift 1)))
      have ihb := anfSize_norm_if0Free_le b hfree.2 (t.shift 1)
      rw [targetSize_shift] at ihb
      dsimp only [targetSize] at ihr
      simp only [srcSize]; omega
  | .if0 _ _ _, hfree, _ => False.elim hfree
  | .app e₁ e₂, hfree, t => by
      rcases hfree with ⟨hf₁, hf₂⟩
      have ih₁ : ∀ t', anfSize (norm e₁ t') ≤ 5 * srcSize e₁ + targetSize t' :=
        fun t' => anfSize_norm_if0Free_le e₁ hf₁ t'
      have ih₂ : ∀ t', anfSize (norm e₂ t') ≤ 5 * srcSize e₂ + targetSize t' :=
        fun t' => anfSize_norm_if0Free_le e₂ hf₂ t'
      have ih₂s : ∀ t', anfSize (norm (e₂.shift 1 0) t') ≤ 5 * srcSize e₂ + targetSize t' :=
        fun t' => by
          simpa [srcSize_shift] using anfSize_norm_if0Free_le (e₂.shift 1 0) (isIf0Free_rename hf₂) t'
      cases e₁ <;> cases e₂ <;> rw [norm]
      all_goals
        first
        | (intros; contradiction)
        | exact False.elim hf₁
        | exact False.elim hf₂
        | (refine Nat.le_trans (anfSize_applyTargetComp_le _ _) ?_
           have h1 := ih₁ .tail; have h2 := ih₂ .tail
           try (rw [norm] at h1)
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, targetSize_tail, srcSize]
             at h1 h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₂ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h1 := ih₁ .tail
           try (rw [norm] at h1)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h1 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h2 := ih₂ .tail
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           have h2 := ih₂s (.bind (applyTargetComp (.app (.var 1) (.var 0)) (t.shift 2)))
           rw [targetSize_bind] at h2
           have hc := anfSize_applyTargetComp_le (.app (.var 1) (.var 0)) (t.shift 2)
           rw [targetSize_shift] at hc
           simp only [anfCompSize, anfValSize, srcSize] at h2 hc ⊢
           omega)
  | .binOp op e₁ e₂, hfree, t => by
      rcases hfree with ⟨hf₁, hf₂⟩
      have ih₁ : ∀ t', anfSize (norm e₁ t') ≤ 5 * srcSize e₁ + targetSize t' :=
        fun t' => anfSize_norm_if0Free_le e₁ hf₁ t'
      have ih₂ : ∀ t', anfSize (norm e₂ t') ≤ 5 * srcSize e₂ + targetSize t' :=
        fun t' => anfSize_norm_if0Free_le e₂ hf₂ t'
      have ih₂s : ∀ t', anfSize (norm (e₂.shift 1 0) t') ≤ 5 * srcSize e₂ + targetSize t' :=
        fun t' => by
          simpa [srcSize_shift] using anfSize_norm_if0Free_le (e₂.shift 1 0) (isIf0Free_rename hf₂) t'
      cases e₁ <;> cases e₂ <;> rw [norm]
      all_goals
        first
        | (intros; contradiction)
        | exact False.elim hf₁
        | exact False.elim hf₂
        | (refine Nat.le_trans (anfSize_applyTargetComp_le _ _) ?_
           have h1 := ih₁ .tail; have h2 := ih₂ .tail
           try (rw [norm] at h1)
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, targetSize_tail, srcSize]
             at h1 h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₂ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h1 := ih₁ .tail
           try (rw [norm] at h1)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h1 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           refine Nat.le_trans
             (Nat.add_le_add_left (Nat.succ_le_succ (anfSize_applyTargetComp_le _ _)) _) ?_
           rw [targetSize_shift]
           have h2 := ih₂ .tail
           try (rw [norm] at h2)
           simp only [applyTargetVal, anfSize, anfCompSize, anfValSize, anfSize_shift,
             targetSize_tail, srcSize] at h2 ⊢
           omega)
        | (refine Nat.le_trans (ih₁ _) ?_
           rw [targetSize_bind]
           have h2 := ih₂s (.bind (applyTargetComp (.binOp op (.var 1) (.var 0)) (t.shift 2)))
           rw [targetSize_bind] at h2
           have hc := anfSize_applyTargetComp_le (.binOp op (.var 1) (.var 0)) (t.shift 2)
           rw [targetSize_shift] at hc
           simp only [anfCompSize, anfValSize, srcSize] at h2 hc ⊢
           omega)
termination_by e _ _ => srcSize e
decreasing_by all_goals (try simp only [srcSize_shift]); simp only [srcSize]; omega

/-- Sharper linear size bound on the `if0`-free `let`/arithmetic/application fragment:
`anfSize (toANF e) ≤ 5 * srcSize e + 3`. -/
theorem anfSize_toANF_if0Free_le {e : SrcExpr} (h : IsIf0Free e) :
    anfSize (toANF e) ≤ 5 * srcSize e + 3 :=
  anfSize_norm_if0Free_le e h .tail

/-- Benchmark family of `n` sequentially nested `let`-bound `if0` expressions (Flanagan et al.
1993, Section 5): `let x₁ = (if0 0 1 2) in let x₂ = (if0 0 1 2) in ... in 0`. -/
def nestedIf0Chain : Nat → SrcExpr
  | 0 => .natLit 0
  | n + 1 => .letE (.if0 (.natLit 0) (.natLit 1) (.natLit 2)) (nestedIf0Chain n)

/-- Exact source AST size of `nestedIf0Chain n`: strictly linear (`5 * n + 1`). -/
theorem srcSize_nestedIf0Chain (n : Nat) : srcSize (nestedIf0Chain n) = 5 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nestedIf0Chain, srcSize, ih]; omega

/-- Output AST size of a naive context-duplicating `if0` normalizer (which duplicates the
continuation across both branches of every `if0`) on `nestedIf0Chain n`. -/
def naiveIf0DupSize : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * naiveIf0DupSize n + 1

/-- Naive context-duplicating `if0` normalization suffers exponential `≥ 2^n` code blowup. -/
theorem naiveIf0DupSize_ge_pow (n : Nat) : 2 ^ n ≤ naiveIf0DupSize n := by
  induction n with
  | zero => simp [naiveIf0DupSize]
  | succ n ih =>
      simp only [naiveIf0DupSize, Nat.pow_succ]
      omega

/-- In stark contrast to naive `if0` duplication (`≥ 2^n`), join-point `toANF` compiles
`nestedIf0Chain n` in strictly linear size `≤ 70 * n + 17`. -/
theorem toANF_nestedIf0Chain_linear (n : Nat) :
    anfSize (toANF (nestedIf0Chain n)) ≤ 70 * n + 17 := by
  have h := anfSize_toANF_le (nestedIf0Chain n)
  rw [srcSize_nestedIf0Chain] at h
  omega

/-! ## Section 4: Direct `A`-Reduction Algebra (`ARedHead`, `ARed`, `ARedStar`) -/

/-- Root `A`-reduction rules (Flanagan–Sabry–Duba–Felleisen 1993):
- `let`-flattening (`aLet`),
- `let`-hoisting across CBV contexts (`aAppL`, `aAppR`, `aBinL`, `aBinR`, `aIf0`),
- `if0`-hoisting across CBV contexts (`aIf0Let`, `aIf0AppL`, `aIf0AppR`, `aIf0BinL`, `aIf0BinR`,
  `aIf0If0`),
- atomic value `β_v` contraction (`aBetaAtom`: `let x = a in e ↦ e[x := a]` for `IsSrcAtom a`). -/
inductive ARedHead : SrcExpr → SrcExpr → Prop where
  | aLet (m n p : SrcExpr) :
      ARedHead (.letE (.letE m n) p) (.letE m (.letE n (p.shift 1 1)))
  | aAppL (m n e₂ : SrcExpr) :
      ARedHead (.app (.letE m n) e₂) (.letE m (.app n (e₂.shift 1 0)))
  | aAppR (v m n : SrcExpr) (hv : IsSrcVal v) :
      ARedHead (.app v (.letE m n)) (.letE m (.app (v.shift 1 0) n))
  | aBinL (op : BinOp) (m n e₂ : SrcExpr) :
      ARedHead (.binOp op (.letE m n) e₂) (.letE m (.binOp op n (e₂.shift 1 0)))
  | aBinR (op : BinOp) (v m n : SrcExpr) (hv : IsSrcVal v) :
      ARedHead (.binOp op v (.letE m n)) (.letE m (.binOp op (v.shift 1 0) n))
  | aIf0 (m n e₁ e₂ : SrcExpr) :
      ARedHead (.if0 (.letE m n) e₁ e₂) (.letE m (.if0 n (e₁.shift 1 0) (e₂.shift 1 0)))
  | aIf0Let (c a b p : SrcExpr) :
      ARedHead (.letE (.if0 c a b) p) (.if0 c (.letE a p) (.letE b p))
  | aIf0AppL (c a b e₂ : SrcExpr) :
      ARedHead (.app (.if0 c a b) e₂) (.if0 c (.app a e₂) (.app b e₂))
  | aIf0AppR (v c a b : SrcExpr) (hv : IsSrcVal v) :
      ARedHead (.app v (.if0 c a b)) (.if0 c (.app v a) (.app v b))
  | aIf0BinL (op : BinOp) (c a b e₂ : SrcExpr) :
      ARedHead (.binOp op (.if0 c a b) e₂) (.if0 c (.binOp op a e₂) (.binOp op b e₂))
  | aIf0BinR (op : BinOp) (v c a b : SrcExpr) (hv : IsSrcVal v) :
      ARedHead (.binOp op v (.if0 c a b)) (.if0 c (.binOp op v a) (.binOp op v b))
  | aIf0If0 (c a b e₁ e₂ : SrcExpr) :
      ARedHead (.if0 (.if0 c a b) e₁ e₂) (.if0 c (.if0 a e₁ e₂) (.if0 b e₁ e₂))
  | aBetaAtom (a b : SrcExpr) (ha : IsSrcAtom a) :
      ARedHead (.letE a b) (b.subst0 a)

/-- Full contextual one-step `A`-reduction relation on `SrcExpr`. -/
inductive ARed : SrcExpr → SrcExpr → Prop where
  | head {e e' : SrcExpr} (h : ARedHead e e') : ARed e e'
  | congLam {b b' : SrcExpr} (h : ARed b b') : ARed (.lam b) (.lam b')
  | congAppL {e₁ e₁' e₂ : SrcExpr} (h : ARed e₁ e₁') : ARed (.app e₁ e₂) (.app e₁' e₂)
  | congAppR {e₁ e₂ e₂' : SrcExpr} (h : ARed e₂ e₂') : ARed (.app e₁ e₂) (.app e₁ e₂')
  | congBinL {op : BinOp} {e₁ e₁' e₂ : SrcExpr} (h : ARed e₁ e₁') :
      ARed (.binOp op e₁ e₂) (.binOp op e₁' e₂)
  | congBinR {op : BinOp} {e₁ e₂ e₂' : SrcExpr} (h : ARed e₂ e₂') :
      ARed (.binOp op e₁ e₂) (.binOp op e₁ e₂')
  | congIf0C {c c' e₁ e₂ : SrcExpr} (h : ARed c c') : ARed (.if0 c e₁ e₂) (.if0 c' e₁ e₂)
  | congIf0Z {c e₁ e₁' e₂ : SrcExpr} (h : ARed e₁ e₁') : ARed (.if0 c e₁ e₂) (.if0 c e₁' e₂)
  | congIf0S {c e₁ e₂ e₂' : SrcExpr} (h : ARed e₂ e₂') : ARed (.if0 c e₁ e₂) (.if0 c e₁ e₂')
  | congLetR {r r' b : SrcExpr} (h : ARed r r') : ARed (.letE r b) (.letE r' b)
  | congLetB {r b b' : SrcExpr} (h : ARed b b') : ARed (.letE r b) (.letE r b')

/-- Reflexive-transitive closure of `ARed`. -/
inductive ARedStar : SrcExpr → SrcExpr → Prop where
  | refl (e : SrcExpr) : ARedStar e e
  | step {e₁ e₂ e₃ : SrcExpr} (h : ARed e₁ e₂) (hs : ARedStar e₂ e₃) : ARedStar e₁ e₃

/-- Single `ARed` step lifts into `ARedStar`. -/
theorem ARedStar.single {e₁ e₂ : SrcExpr} (h : ARed e₁ e₂) : ARedStar e₁ e₂ :=
  .step h (.refl e₂)

/-- Transitivity of `ARedStar`. -/
theorem ARedStar.trans {e₁ e₂ e₃ : SrcExpr} (h₁ : ARedStar e₁ e₂) (h₂ : ARedStar e₂ e₃) :
    ARedStar e₁ e₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- Congruence of `ARedStar` under `.lam`. -/
theorem ARedStar.congLam {b b' : SrcExpr} (h : ARedStar b b') : ARedStar (.lam b) (.lam b') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.congLam hs) ih

/-- Congruence of `ARedStar` in both arguments of `.app`. -/
theorem ARedStar.congApp {e₁ e₁' e₂ e₂' : SrcExpr}
    (h₁ : ARedStar e₁ e₁') (h₂ : ARedStar e₂ e₂') : ARedStar (.app e₁ e₂) (.app e₁' e₂') := by
  have hl : ARedStar (.app e₁ e₂) (.app e₁' e₂) := by
    clear h₂
    induction h₁ with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congAppL hs) ih
  have hr : ARedStar (.app e₁' e₂) (.app e₁' e₂') := by
    clear h₁ hl
    induction h₂ with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congAppR hs) ih
  exact hl.trans hr

/-- Congruence of `ARedStar` in both arguments of `.binOp`. -/
theorem ARedStar.congBinOp (op : BinOp) {e₁ e₁' e₂ e₂' : SrcExpr}
    (h₁ : ARedStar e₁ e₁') (h₂ : ARedStar e₂ e₂') :
    ARedStar (.binOp op e₁ e₂) (.binOp op e₁' e₂') := by
  have hl : ARedStar (.binOp op e₁ e₂) (.binOp op e₁' e₂) := by
    clear h₂
    induction h₁ with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congBinL hs) ih
  have hr : ARedStar (.binOp op e₁' e₂) (.binOp op e₁' e₂') := by
    clear h₁ hl
    induction h₂ with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congBinR hs) ih
  exact hl.trans hr

/-- Congruence of `ARedStar` in all three subterms of `.if0`. -/
theorem ARedStar.congIf0 {c c' e₁ e₁' e₂ e₂' : SrcExpr}
    (hc : ARedStar c c') (h₁ : ARedStar e₁ e₁') (h₂ : ARedStar e₂ e₂') :
    ARedStar (.if0 c e₁ e₂) (.if0 c' e₁' e₂') := by
  have h1 : ARedStar (.if0 c e₁ e₂) (.if0 c' e₁ e₂) := by
    clear h₁ h₂
    induction hc with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congIf0C hs) ih
  have h2 : ARedStar (.if0 c' e₁ e₂) (.if0 c' e₁' e₂) := by
    clear hc h₂ h1
    induction h₁ with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congIf0Z hs) ih
  have h3 : ARedStar (.if0 c' e₁' e₂) (.if0 c' e₁' e₂') := by
    clear hc h₁ h1 h2
    induction h₂ with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congIf0S hs) ih
  exact (h1.trans h2).trans h3

/-- Congruence of `ARedStar` in both subterms of `.letE`. -/
theorem ARedStar.congLet {r r' b b' : SrcExpr}
    (hr : ARedStar r r') (hb : ARedStar b b') : ARedStar (.letE r b) (.letE r' b') := by
  have h1 : ARedStar (.letE r b) (.letE r' b) := by
    clear hb
    induction hr with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congLetR hs) ih
  have h2 : ARedStar (.letE r' b) (.letE r' b') := by
    clear hr h1
    induction hb with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (.congLetB hs) ih
  exact h1.trans h2

/-- Common-reduct joinability predicate for `ARed`. -/
def AJoinable (e₁ e₂ : SrcExpr) : Prop :=
  ∃ e₃, ARedStar e₁ e₃ ∧ ARedStar e₂ e₃

/-- Reflexivity of `AJoinable`. -/
theorem AJoinable.refl (e : SrcExpr) : AJoinable e e :=
  ⟨e, .refl e, .refl e⟩

/-- Symmetry of `AJoinable`. -/
theorem AJoinable.symm {e₁ e₂ : SrcExpr} (h : AJoinable e₁ e₂) : AJoinable e₂ e₁ :=
  let ⟨e₃, h₁, h₂⟩ := h; ⟨e₃, h₂, h₁⟩

/-- Atoms (`var` and `natLit`) are completely irreducible under `ARed`. -/
theorem aRed_not_atom {e e' : SrcExpr} (ha : IsSrcAtom e) (h : ARed e e') : False := by
  cases ha with
  | var i => cases h with | head hh => cases hh
  | natLit n => cases h with | head hh => cases hh

/-- `ARed` preserves `IsSrcVal`. -/
theorem isSrcVal_aRed {v v' : SrcExpr} (hv : IsSrcVal v) (h : ARed v v') : IsSrcVal v' := by
  cases hv with
  | var i => exact False.elim (aRed_not_atom (.var i) h)
  | natLit n => exact False.elim (aRed_not_atom (.natLit n) h)
  | lam b =>
      cases h with
      | head hh => cases hh
      | congLam _ => exact .lam _

/-! ### Polynomial Termination Measure & Strong Normalization of `ARed` -/

/-- Multiplicative polynomial weight function proving Strong Normalization of all 13 `A`-reduction
rules simultaneously:
- atoms (`var`, `natLit`) have weight `2`,
- `lam` has weight `aWeight b + 2`,
- `letE m n` has weight `aWeight m * (aWeight n + 1)`,
- `app`/`binOp` have weight `2 * aWeight e₁ * aWeight e₂`,
- `if0 c a b` has weight `2 * aWeight c * (aWeight a + aWeight b + 1)`. -/
def aWeight : SrcExpr → Nat
  | .var _ => 2
  | .natLit _ => 2
  | .lam b => aWeight b + 2
  | .letE m n => aWeight m * (aWeight n + 1)
  | .app e₁ e₂ => 2 * aWeight e₁ * aWeight e₂
  | .binOp _ e₁ e₂ => 2 * aWeight e₁ * aWeight e₂
  | .if0 c a b => 2 * aWeight c * (aWeight a + aWeight b + 1)

/-- Every term has `aWeight e ≥ 2`. -/
theorem aWeight_ge_two (e : SrcExpr) : 2 ≤ aWeight e := by
  induction e with
  | var _ => simp [aWeight]
  | natLit _ => simp [aWeight]
  | lam b ih => simp only [aWeight]; omega
  | letE m n ihm ihn =>
      simp only [aWeight]
      have : 2 * 3 ≤ aWeight m * (aWeight n + 1) := Nat.mul_le_mul ihm (by omega)
      omega
  | app e₁ e₂ ih₁ ih₂ =>
      simp only [aWeight]
      have : 2 * 2 ≤ aWeight e₁ * aWeight e₂ := Nat.mul_le_mul ih₁ ih₂
      rw [Nat.mul_assoc]; omega
  | binOp _ e₁ e₂ ih₁ ih₂ =>
      simp only [aWeight]
      have : 2 * 2 ≤ aWeight e₁ * aWeight e₂ := Nat.mul_le_mul ih₁ ih₂
      rw [Nat.mul_assoc]; omega
  | if0 c a b ihc iha ihb =>
      simp only [aWeight]
      have : 2 * 5 ≤ aWeight c * (aWeight a + aWeight b + 1) := Nat.mul_le_mul ihc (by omega)
      rw [Nat.mul_assoc]; omega

/-- Renaming preserves `aWeight` identically. -/
@[simp] theorem aWeight_rename (ρ : Nat → Nat) (e : SrcExpr) :
    aWeight (e.rename ρ) = aWeight e := by
  induction e generalizing ρ with
  | var _ => rfl
  | natLit _ => rfl
  | lam b ih => simp [SrcExpr.rename, aWeight, ih]
  | letE m n ihm ihn => simp [SrcExpr.rename, aWeight, ihm, ihn]
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, aWeight, ih₁, ih₂]
  | binOp _ e₁ e₂ ih₁ ih₂ => simp [SrcExpr.rename, aWeight, ih₁, ih₂]
  | if0 c a b ihc iha ihb => simp [SrcExpr.rename, aWeight, ihc, iha, ihb]

/-- Shifting preserves `aWeight` identically. -/
@[simp] theorem aWeight_shift (d c : Nat) (e : SrcExpr) :
    aWeight (e.shift d c) = aWeight e :=
  aWeight_rename _ e

/-- Every atomic source expression has weight `2`. -/
theorem aWeight_of_atom {e : SrcExpr} (ha : IsSrcAtom e) : aWeight e = 2 := by
  cases ha <;> rfl

/-- Shifting preserves `IsSrcAtom`. -/
theorem isSrcAtom_shift {e : SrcExpr} (d c : Nat) (ha : IsSrcAtom e) : IsSrcAtom (e.shift d c) := by
  cases ha with
  | var i => exact .var _
  | natLit n => exact .natLit n

/-- Lifting an atomic substitution preserves atomicity at every index. -/
theorem liftSrcSubst_atom_aux {σ : Nat → SrcExpr} (hσ : ∀ i, IsSrcAtom (σ i)) (i : Nat) :
    IsSrcAtom (liftSrcSubst σ i) := by
  cases i with
  | zero => exact .var 0
  | succ k => exact isSrcAtom_shift 1 0 (hσ k)

/-- Parallel substitution by atomic values preserves `aWeight` identically. -/
theorem aWeight_subst_atom {σ : Nat → SrcExpr} (hσ : ∀ i, IsSrcAtom (σ i)) (e : SrcExpr) :
    aWeight (e.subst σ) = aWeight e := by
  induction e generalizing σ with
  | var i => exact aWeight_of_atom (hσ i)
  | natLit _ => rfl
  | lam b ih =>
      simp only [SrcExpr.subst, aWeight]
      congr 1
      exact ih (liftSrcSubst_atom_aux hσ)
  | letE m n ihm ihn =>
      simp only [SrcExpr.subst, aWeight, ihm hσ]
      congr 2
      exact ihn (liftSrcSubst_atom_aux hσ)
  | app e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, aWeight, ih₁ hσ, ih₂ hσ]
  | binOp _ e₁ e₂ ih₁ ih₂ => simp [SrcExpr.subst, aWeight, ih₁ hσ, ih₂ hσ]
  | if0 c a b ihc iha ihb => simp [SrcExpr.subst, aWeight, ihc hσ, iha hσ, ihb hσ]

/-- Single-variable atomic substitution preserves `aWeight` identically. -/
theorem aWeight_subst0_atom {a : SrcExpr} (ha : IsSrcAtom a) (b : SrcExpr) :
    aWeight (b.subst0 a) = aWeight b :=
  aWeight_subst_atom (fun i => by cases i with | zero => exact ha | succ k => exact .var k) b

/-- Every root `ARedHead` step strictly decreases `aWeight`. -/
theorem aWeight_head_lt {e e' : SrcExpr} (h : ARedHead e e') : aWeight e' < aWeight e := by
  cases h with
  | aLet m n p =>
      have hm := aWeight_ge_two m
      have hp := aWeight_ge_two p
      simp only [aWeight, aWeight_shift]
      have hdiff : aWeight m * (aWeight n + 1) * (aWeight p + 1) =
          aWeight m * (aWeight n * (aWeight p + 1) + 1) + aWeight m * aWeight p := by
        calc
          aWeight m * (aWeight n + 1) * (aWeight p + 1)
              = aWeight m * ((aWeight n + 1) * (aWeight p + 1)) := by rw [Nat.mul_assoc]
          _ = aWeight m * (aWeight n * (aWeight p + 1) + (aWeight p + 1)) := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = aWeight m * (aWeight n * (aWeight p + 1) + 1 + aWeight p) := by
              congr 1; omega
          _ = aWeight m * (aWeight n * (aWeight p + 1) + 1) + aWeight m * aWeight p := by
              rw [Nat.mul_add]
      have hpos : 0 < aWeight m * aWeight p := Nat.mul_pos (by omega) (by omega)
      omega
  | aAppL m n e₂ =>
      have hm := aWeight_ge_two m
      have h2 := aWeight_ge_two e₂
      simp only [aWeight, aWeight_shift]
      have h1 : 2 * (aWeight m * (aWeight n + 1)) * aWeight e₂ =
          aWeight m * (2 * aWeight n * aWeight e₂ + 1) + aWeight m * (2 * aWeight e₂ - 1) := by
        have hsub : 2 * aWeight e₂ = 1 + (2 * aWeight e₂ - 1) := by omega
        calc
          2 * (aWeight m * (aWeight n + 1)) * aWeight e₂
              = aWeight m * (2 * (aWeight n + 1) * aWeight e₂) := by
                  rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = aWeight m * (2 * aWeight n * aWeight e₂ + 2 * aWeight e₂) := by
                  congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          _ = aWeight m * (2 * aWeight n * aWeight e₂ + 1 + (2 * aWeight e₂ - 1)) := by
                  congr 1; omega
          _ = aWeight m * (2 * aWeight n * aWeight e₂ + 1) + aWeight m * (2 * aWeight e₂ - 1) := by
                  rw [Nat.mul_add]
      have hpos : 0 < aWeight m * (2 * aWeight e₂ - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aAppR v m n _ =>
      have hm := aWeight_ge_two m
      have hv := aWeight_ge_two v
      simp only [aWeight, aWeight_shift]
      have h1 : 2 * aWeight v * (aWeight m * (aWeight n + 1)) =
          aWeight m * (2 * aWeight v * aWeight n + 1) + aWeight m * (2 * aWeight v - 1) := by
        calc
          2 * aWeight v * (aWeight m * (aWeight n + 1))
              = aWeight m * (2 * aWeight v * (aWeight n + 1)) := by
                  rw [Nat.mul_left_comm]
          _ = aWeight m * (2 * aWeight v * aWeight n + 2 * aWeight v) := by
                  rw [Nat.mul_add, Nat.mul_one]
          _ = aWeight m * (2 * aWeight v * aWeight n + 1 + (2 * aWeight v - 1)) := by
                  congr 1; omega
          _ = aWeight m * (2 * aWeight v * aWeight n + 1) + aWeight m * (2 * aWeight v - 1) := by
                  rw [Nat.mul_add]
      have hpos : 0 < aWeight m * (2 * aWeight v - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aBinL op m n e₂ =>
      have hm := aWeight_ge_two m
      have h2 := aWeight_ge_two e₂
      simp only [aWeight, aWeight_shift]
      have h1 : 2 * (aWeight m * (aWeight n + 1)) * aWeight e₂ =
          aWeight m * (2 * aWeight n * aWeight e₂ + 1) + aWeight m * (2 * aWeight e₂ - 1) := by
        calc
          2 * (aWeight m * (aWeight n + 1)) * aWeight e₂
              = aWeight m * (2 * (aWeight n + 1) * aWeight e₂) := by
                  rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = aWeight m * (2 * aWeight n * aWeight e₂ + 2 * aWeight e₂) := by
                  congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          _ = aWeight m * (2 * aWeight n * aWeight e₂ + 1 + (2 * aWeight e₂ - 1)) := by
                  congr 1; omega
          _ = aWeight m * (2 * aWeight n * aWeight e₂ + 1) + aWeight m * (2 * aWeight e₂ - 1) := by
                  rw [Nat.mul_add]
      have hpos : 0 < aWeight m * (2 * aWeight e₂ - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aBinR op v m n _ =>
      have hm := aWeight_ge_two m
      have hv := aWeight_ge_two v
      simp only [aWeight, aWeight_shift]
      have h1 : 2 * aWeight v * (aWeight m * (aWeight n + 1)) =
          aWeight m * (2 * aWeight v * aWeight n + 1) + aWeight m * (2 * aWeight v - 1) := by
        calc
          2 * aWeight v * (aWeight m * (aWeight n + 1))
              = aWeight m * (2 * aWeight v * (aWeight n + 1)) := by rw [Nat.mul_left_comm]
          _ = aWeight m * (2 * aWeight v * aWeight n + 2 * aWeight v) := by
                  rw [Nat.mul_add, Nat.mul_one]
          _ = aWeight m * (2 * aWeight v * aWeight n + 1 + (2 * aWeight v - 1)) := by
                  congr 1; omega
          _ = aWeight m * (2 * aWeight v * aWeight n + 1) + aWeight m * (2 * aWeight v - 1) := by
                  rw [Nat.mul_add]
      have hpos : 0 < aWeight m * (2 * aWeight v - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aIf0 m n e₁ e₂ =>
      have hm := aWeight_ge_two m
      have h1 := aWeight_ge_two e₁
      have h2 := aWeight_ge_two e₂
      simp only [aWeight, aWeight_shift]
      set S := aWeight e₁ + aWeight e₂ + 1 with hSdef
      have hS : 5 ≤ S := by omega
      have heq : 2 * (aWeight m * (aWeight n + 1)) * S =
          aWeight m * (2 * aWeight n * S + 1) + aWeight m * (2 * S - 1) := by
        calc
          2 * (aWeight m * (aWeight n + 1)) * S
              = aWeight m * (2 * (aWeight n + 1) * S) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = aWeight m * ((2 * aWeight n + 2) * S) := by congr 2
          _ = aWeight m * (2 * aWeight n * S + 2 * S) := by rw [Nat.add_mul]
          _ = aWeight m * (2 * aWeight n * S + 1 + (2 * S - 1)) := by congr 1; omega
          _ = aWeight m * (2 * aWeight n * S + 1) + aWeight m * (2 * S - 1) := by rw [Nat.mul_add]
      have hpos : 0 < aWeight m * (2 * S - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aIf0Let c a b p =>
      have hc := aWeight_ge_two c
      have hp := aWeight_ge_two p
      simp only [aWeight]
      have heq : 2 * aWeight c * (aWeight a + aWeight b + 1) * (aWeight p + 1) =
          2 * aWeight c * (aWeight a * (aWeight p + 1) + aWeight b * (aWeight p + 1) + 1) +
            2 * aWeight c * aWeight p := by
        calc
          2 * aWeight c * (aWeight a + aWeight b + 1) * (aWeight p + 1)
              = 2 * aWeight c * ((aWeight a + aWeight b + 1) * (aWeight p + 1)) := by
                  rw [Nat.mul_assoc]
          _ = 2 * aWeight c * ((aWeight a + aWeight b) * (aWeight p + 1) + (aWeight p + 1)) := by
                  rw [Nat.add_mul, Nat.one_mul]
          _ = 2 * aWeight c * (aWeight a * (aWeight p + 1) + aWeight b * (aWeight p + 1) + 1 +
                aWeight p) := by
                  rw [Nat.add_mul]; congr 1; omega
          _ = 2 * aWeight c * (aWeight a * (aWeight p + 1) + aWeight b * (aWeight p + 1) + 1) +
                2 * aWeight c * aWeight p := by rw [Nat.mul_add]
      have hpos : 0 < 2 * aWeight c * aWeight p := Nat.mul_pos (by omega) (by omega)
      omega
  | aIf0AppL c a b e₂ =>
      have hc := aWeight_ge_two c
      have h2 := aWeight_ge_two e₂
      simp only [aWeight]
      have heq : 2 * (2 * aWeight c * (aWeight a + aWeight b + 1)) * aWeight e₂ =
          2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ + 1) +
            2 * aWeight c * (2 * aWeight e₂ - 1) := by
        calc
          2 * (2 * aWeight c * (aWeight a + aWeight b + 1)) * aWeight e₂
              = 2 * aWeight c * (2 * (aWeight a + aWeight b + 1) * aWeight e₂) := by
                  rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = 2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ +
                2 * aWeight e₂) := by
                  congr 1
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
          _ = 2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ + 1 +
                (2 * aWeight e₂ - 1)) := by congr 1; omega
          _ = 2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ + 1) +
                2 * aWeight c * (2 * aWeight e₂ - 1) := by rw [Nat.mul_add]
      have hpos : 0 < 2 * aWeight c * (2 * aWeight e₂ - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aIf0AppR v c a b _ =>
      have hc := aWeight_ge_two c
      have hv := aWeight_ge_two v
      simp only [aWeight]
      have heq : 2 * aWeight v * (2 * aWeight c * (aWeight a + aWeight b + 1)) =
          2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b + 1) +
            2 * aWeight c * (2 * aWeight v - 1) := by
        calc
          2 * aWeight v * (2 * aWeight c * (aWeight a + aWeight b + 1))
              = 2 * aWeight c * (2 * aWeight v * (aWeight a + aWeight b + 1)) := by
                  rw [Nat.mul_left_comm]
          _ = 2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b +
                2 * aWeight v) := by
                  congr 1; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          _ = 2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b + 1 +
                (2 * aWeight v - 1)) := by congr 1; omega
          _ = 2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b + 1) +
                2 * aWeight c * (2 * aWeight v - 1) := by rw [Nat.mul_add]
      have hpos : 0 < 2 * aWeight c * (2 * aWeight v - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aIf0BinL op c a b e₂ =>
      have hc := aWeight_ge_two c
      have h2 := aWeight_ge_two e₂
      simp only [aWeight]
      have heq : 2 * (2 * aWeight c * (aWeight a + aWeight b + 1)) * aWeight e₂ =
          2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ + 1) +
            2 * aWeight c * (2 * aWeight e₂ - 1) := by
        calc
          2 * (2 * aWeight c * (aWeight a + aWeight b + 1)) * aWeight e₂
              = 2 * aWeight c * (2 * (aWeight a + aWeight b + 1) * aWeight e₂) := by
                  rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = 2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ +
                2 * aWeight e₂) := by
                  congr 1
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
          _ = 2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ + 1 +
                (2 * aWeight e₂ - 1)) := by congr 1; omega
          _ = 2 * aWeight c * (2 * aWeight a * aWeight e₂ + 2 * aWeight b * aWeight e₂ + 1) +
                2 * aWeight c * (2 * aWeight e₂ - 1) := by rw [Nat.mul_add]
      have hpos : 0 < 2 * aWeight c * (2 * aWeight e₂ - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aIf0BinR op v c a b _ =>
      have hc := aWeight_ge_two c
      have hv := aWeight_ge_two v
      simp only [aWeight]
      have heq : 2 * aWeight v * (2 * aWeight c * (aWeight a + aWeight b + 1)) =
          2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b + 1) +
            2 * aWeight c * (2 * aWeight v - 1) := by
        calc
          2 * aWeight v * (2 * aWeight c * (aWeight a + aWeight b + 1))
              = 2 * aWeight c * (2 * aWeight v * (aWeight a + aWeight b + 1)) := by
                  rw [Nat.mul_left_comm]
          _ = 2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b +
                2 * aWeight v) := by
                  congr 1; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          _ = 2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b + 1 +
                (2 * aWeight v - 1)) := by congr 1; omega
          _ = 2 * aWeight c * (2 * aWeight v * aWeight a + 2 * aWeight v * aWeight b + 1) +
                2 * aWeight c * (2 * aWeight v - 1) := by rw [Nat.mul_add]
      have hpos : 0 < 2 * aWeight c * (2 * aWeight v - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aIf0If0 c a b e₁ e₂ =>
      have hc := aWeight_ge_two c
      have h1 := aWeight_ge_two e₁
      have h2 := aWeight_ge_two e₂
      simp only [aWeight]
      set S := aWeight e₁ + aWeight e₂ + 1 with hSdef
      have hS : 5 ≤ S := by omega
      have heq : 2 * (2 * aWeight c * (aWeight a + aWeight b + 1)) * S =
          2 * aWeight c * (2 * aWeight a * S + 2 * aWeight b * S + 1) +
            2 * aWeight c * (2 * S - 1) := by
        calc
          2 * (2 * aWeight c * (aWeight a + aWeight b + 1)) * S
              = 2 * aWeight c * (2 * (aWeight a + aWeight b + 1) * S) := by
                  rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = 2 * aWeight c * ((2 * aWeight a + 2 * aWeight b + 2) * S) := by congr 2; omega
          _ = 2 * aWeight c * (2 * aWeight a * S + 2 * aWeight b * S + 2 * S) := by
                  rw [Nat.add_mul, Nat.add_mul]
          _ = 2 * aWeight c * (2 * aWeight a * S + 2 * aWeight b * S + 1 + (2 * S - 1)) := by
                  congr 1; omega
          _ = 2 * aWeight c * (2 * aWeight a * S + 2 * aWeight b * S + 1) +
                2 * aWeight c * (2 * S - 1) := by rw [Nat.mul_add]
      have hpos : 0 < 2 * aWeight c * (2 * S - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | aBetaAtom a b ha =>
      rw [aWeight_subst0_atom ha]
      cases ha <;> simp only [aWeight] <;> omega

/-- Every contextual `ARed` step strictly decreases `aWeight`. -/
theorem aWeight_lt_of_aRed {e e' : SrcExpr} (h : ARed e e') : aWeight e' < aWeight e := by
  induction h with
  | head hh => exact aWeight_head_lt hh
  | congLam _ ih => simp only [aWeight]; omega
  | @congAppL e₁ e₁' e₂ _ ih =>
      have h2 := aWeight_ge_two e₂
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ih (by omega)) (by omega)
  | @congAppR e₁ e₂ e₂' _ ih =>
      have h1 := aWeight_ge_two e₁
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_left ih (by omega)
  | @congBinL op e₁ e₁' e₂ _ ih =>
      have h2 := aWeight_ge_two e₂
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ih (by omega)) (by omega)
  | @congBinR op e₁ e₂ e₂' _ ih =>
      have h1 := aWeight_ge_two e₁
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_left ih (by omega)
  | @congIf0C c c' e₁ e₂ _ ih =>
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ih (by omega)) (by omega)
  | @congIf0Z c e₁ e₁' e₂ _ ih =>
      have hc := aWeight_ge_two c
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  | @congIf0S c e₁ e₂ e₂' _ ih =>
      have hc := aWeight_ge_two c
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  | @congLetR r r' b _ ih =>
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_right ih (by omega)
  | @congLetB r b b' _ ih =>
      have hr := aWeight_ge_two r
      simp only [aWeight]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- **Strong Normalization of `A`-Reductions:** every source expression `e` is strongly normalizing
under `ARed` (every `ARed`-reduction sequence from `e` terminates in finitely many steps). -/
theorem aRed_strongly_normalizing (e : SrcExpr) : Acc (fun y x => ARed x y) e := by
  have hwf : WellFounded (InvImage Nat.lt aWeight) := InvImage.wf aWeight Nat.lt_wfRel.wf
  induction e using hwf.induction with
  | h x ih =>
      exact Acc.intro x (fun y hxy => ih y (aWeight_lt_of_aRed hxy))

/-! ### Renaming & Atomic-Substitution Stability of `ARed` -/

/-- Shifting a term by `shift 1 0` commutes with renaming under `liftRen ρ`. -/
theorem SrcExpr.rename_shift10 (ρ : Nat → Nat) (e : SrcExpr) :
    (e.shift 1 0).rename (liftRen ρ) = (e.rename ρ).shift 1 0 := by
  simp only [SrcExpr.shift, SrcExpr.rename_comp]
  apply e.rename_congr
  intro i; simp [Function.comp, shiftRen, liftRen]

/-- Shifting a term by `shift 1 1` commutes with renaming under `liftRen (liftRen ρ)`. -/
theorem SrcExpr.rename_shift11 (ρ : Nat → Nat) (e : SrcExpr) :
    (e.shift 1 1).rename (liftRen (liftRen ρ)) = (e.rename (liftRen ρ)).shift 1 1 := by
  simp only [SrcExpr.shift, SrcExpr.rename_comp]
  apply e.rename_congr
  intro i
  cases i with
  | zero => rfl
  | succ k => simp [Function.comp, shiftRen, liftRen]

/-- Shifting by `shift 1 1` then `shift 1 0` under a binder equals `shift 1 0` then `shift 1 1`
(key de Bruijn commuting identity for `A`-let associativity). -/
theorem SrcExpr.shift10_shift10_eq_shift11 (e : SrcExpr) :
    (e.shift 1 0).shift 1 1 = (e.shift 1 0).shift 1 0 := by
  simp only [SrcExpr.shift, SrcExpr.rename_comp]
  apply e.rename_congr
  intro i; simp [Function.comp, shiftRen]

/-- Commutation of `shift 1 1` with `shift 1 2` (key de Bruijn identity for nested `aLet`). -/
theorem SrcExpr.shift11_shift12 (e : SrcExpr) :
    (e.shift 1 1).shift 1 2 = (e.shift 1 1).shift 1 1 := by
  simp only [SrcExpr.shift, SrcExpr.rename_comp]
  apply e.rename_congr
  intro i
  cases i with
  | zero => rfl
  | succ k => simp [Function.comp, shiftRen]

/-- Renaming commutes with `subst0`. -/
theorem SrcExpr.rename_subst0 (ρ : Nat → Nat) (e s : SrcExpr) :
    (e.subst0 s).rename ρ = (e.rename (liftRen ρ)).subst0 (s.rename ρ) := by
  simp only [SrcExpr.subst0, SrcExpr.rename_subst, SrcExpr.subst_rename]
  apply e.subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Parallel substitution commutes with `shift 1 0` under `liftSrcSubst`. -/
theorem SrcExpr.subst_shift10 (σ : Nat → SrcExpr) (e : SrcExpr) :
    (e.shift 1 0).subst (liftSrcSubst σ) = (e.subst σ).shift 1 0 := by
  simp only [SrcExpr.shift, SrcExpr.subst_rename, SrcExpr.rename_subst]
  apply e.subst_congr
  intro i; simp [Function.comp, shiftRen, liftSrcSubst, SrcExpr.shift]

/-- Parallel substitution commutes with `shift 1 1` under twice-lifted `liftSrcSubst`. -/
theorem SrcExpr.subst_shift11 (σ : Nat → SrcExpr) (e : SrcExpr) :
    (e.shift 1 1).subst (liftSrcSubst (liftSrcSubst σ)) =
      (e.subst (liftSrcSubst σ)).shift 1 1 := by
  simp only [SrcExpr.shift, SrcExpr.subst_rename, SrcExpr.rename_subst]
  apply e.subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ k =>
      simp only [Function.comp, shiftRen, liftSrcSubst, SrcExpr.shift]
      have hk : ¬ (k + 1 < 1) := by omega
      simp only [hk, ↓reduceIte]
      rw [SrcExpr.rename_comp, SrcExpr.rename_comp]
      apply (σ k).rename_congr
      intro j; simp [Function.comp, shiftRen]

/-- Parallel substitution commutes with `subst0`. -/
theorem SrcExpr.subst_subst0 (σ : Nat → SrcExpr) (e s : SrcExpr) :
    (e.subst0 s).subst σ = (e.subst (liftSrcSubst σ)).subst0 (s.subst σ) := by
  simp only [SrcExpr.subst0, SrcExpr.subst_comp]
  apply e.subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ k =>
      simp only [liftSrcSubst, subst0Env, SrcExpr.subst]
      exact (SrcExpr.subst0_shift1 (s.subst σ) (σ k)).symm

/-- Lifting an atomic substitution preserves atomicity at every index. -/
theorem liftSrcSubst_atom {σ : Nat → SrcExpr} (hσ : ∀ i, IsSrcAtom (σ i)) (i : Nat) :
    IsSrcAtom (liftSrcSubst σ i) :=
  liftSrcSubst_atom_aux hσ i

/-- Root `ARedHead` is preserved under any atomic parallel substitution. -/
theorem ARedHead.subst_atom {σ : Nat → SrcExpr} (hσ : ∀ i, IsSrcAtom (σ i))
    {e e' : SrcExpr} (h : ARedHead e e') : ARedHead (e.subst σ) (e'.subst σ) := by
  have hval : ∀ i, IsSrcVal (σ i) := fun i => (hσ i).toVal
  cases h with
  | aLet m n p =>
      simp only [SrcExpr.subst]
      rw [SrcExpr.subst_shift11]
      exact .aLet _ _ _
  | aAppL m n e₂ =>
      simp only [SrcExpr.subst]
      rw [SrcExpr.subst_shift10]
      exact .aAppL _ _ _
  | aAppR v m n hv =>
      simp only [SrcExpr.subst]
      rw [SrcExpr.subst_shift10]
      exact .aAppR _ _ _ (hv.subst hval)
  | aBinL op m n e₂ =>
      simp only [SrcExpr.subst]
      rw [SrcExpr.subst_shift10]
      exact .aBinL _ _ _ _
  | aBinR op v m n hv =>
      simp only [SrcExpr.subst]
      rw [SrcExpr.subst_shift10]
      exact .aBinR _ _ _ _ (hv.subst hval)
  | aIf0 m n e₁ e₂ =>
      simp only [SrcExpr.subst]
      rw [SrcExpr.subst_shift10, SrcExpr.subst_shift10]
      exact .aIf0 _ _ _ _
  | aIf0Let c a b p => exact .aIf0Let _ _ _ _
  | aIf0AppL c a b e₂ => exact .aIf0AppL _ _ _ _
  | aIf0AppR v c a b hv => exact .aIf0AppR _ _ _ _ (hv.subst hval)
  | aIf0BinL op c a b e₂ => exact .aIf0BinL _ _ _ _ _
  | aIf0BinR op v c a b hv => exact .aIf0BinR _ _ _ _ _ (hv.subst hval)
  | aIf0If0 c a b e₁ e₂ => exact .aIf0If0 _ _ _ _ _
  | aBetaAtom a b ha =>
      simp only [SrcExpr.subst]
      rw [SrcExpr.subst_subst0]
      have ha' : IsSrcAtom (a.subst σ) := by
        cases ha with
        | var i => exact hσ i
        | natLit n => exact .natLit n
      exact .aBetaAtom _ _ ha'

/-- Full contextual `ARed` is preserved under any atomic parallel substitution. -/
theorem ARed.subst_atom {σ : Nat → SrcExpr} (hσ : ∀ i, IsSrcAtom (σ i))
    {e e' : SrcExpr} (h : ARed e e') : ARed (e.subst σ) (e'.subst σ) := by
  induction h generalizing σ with
  | head hh => exact .head (hh.subst_atom hσ)
  | congLam _ ih => exact .congLam (ih (liftSrcSubst_atom hσ))
  | congAppL _ ih => exact .congAppL (ih hσ)
  | congAppR _ ih => exact .congAppR (ih hσ)
  | congBinL _ ih => exact .congBinL (ih hσ)
  | congBinR _ ih => exact .congBinR (ih hσ)
  | congIf0C _ ih => exact .congIf0C (ih hσ)
  | congIf0Z _ ih => exact .congIf0Z (ih hσ)
  | congIf0S _ ih => exact .congIf0S (ih hσ)
  | congLetR _ ih => exact .congLetR (ih hσ)
  | congLetB _ ih => exact .congLetB (ih (liftSrcSubst_atom hσ))

/-- `ARed` is preserved under de Bruijn renaming. -/
theorem ARed.rename (ρ : Nat → Nat) {e e' : SrcExpr} (h : ARed e e') :
    ARed (e.rename ρ) (e'.rename ρ) := by
  rw [SrcExpr.rename_eq_subst, SrcExpr.rename_eq_subst]
  exact h.subst_atom (fun i => .var (ρ i))

/-- `ARed` is preserved under de Bruijn shifting. -/
theorem ARed.shift (d c : Nat) {e e' : SrcExpr} (h : ARed e e') :
    ARed (e.shift d c) (e'.shift d c) :=
  h.rename _

/-- `ARed` is preserved under single-variable atomic substitution `subst0`. -/
theorem ARed.subst0_atom {a : SrcExpr} (ha : IsSrcAtom a) {e e' : SrcExpr} (h : ARed e e') :
    ARed (e.subst0 a) (e'.subst0 a) :=
  h.subst_atom (fun i => by cases i with | zero => exact ha | succ k => exact .var k)

/-! ### Local Confluence, Newman's Lemma, Full Confluence, & Unique `A`-Normal Forms -/

/-- Critical-pair resolution: whenever a root `ARedHead` step and any `ARed` step diverge from the
same term `e`, their reducts are `AJoinable`. -/
theorem aRed_head_joinable {e e₁ e₂ : SrcExpr} (h₁ : ARedHead e e₁) (h₂ : ARed e e₂) :
    AJoinable e₁ e₂ := by
  cases h₁ with
  | aLet m n p =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aLet => exact .refl _
          | aBetaAtom _ _ ha => cases ha
      | congLetB hb =>
          exact ⟨.letE m (.letE n _),
            .single (.congLetB (.congLetB (hb.shift 1 1))),
            .single (.head (.aLet _ _ _))⟩
      | congLetR hr =>
          cases hr with
          | head hhr =>
              cases hhr with
              | aLet m₁ n₁ =>
                  refine ⟨.letE m₁ (.letE n₁ (.letE (n.shift 1 1) ((p.shift 1 1).shift 1 1))),
                    ?_, ?_⟩
                  · have hsh : (SrcExpr.letE n (p.shift 1 1)).shift 1 1 =
                        .letE (n.shift 1 1) ((p.shift 1 1).shift 1 1) := by
                      simp only [SrcExpr.shift, SrcExpr.rename]
                      congr 1
                      rw [← SrcExpr.shift, show (p.shift 1 1).rename (liftRen (shiftRen 1 1)) =
                        (p.shift 1 1).shift 1 2 from
                        (p.shift 1 1).rename_congr (liftRen_shiftRen 1 1)]
                      exact SrcExpr.shift11_shift12 p
                    rw [← hsh]
                    exact .single (.head (.aLet _ _ _))
                  · refine .step (.head (.aLet _ _ _)) ?_
                    exact .single (.congLetB (.head (.aLet _ _ _)))
              | aIf0Let c a b =>
                  refine ⟨.if0 c (.letE a (.letE n (p.shift 1 1)))
                    (.letE b (.letE n (p.shift 1 1))), ?_, ?_⟩
                  · exact .single (.head (.aIf0Let _ _ _ _))
                  · refine .step (.head (.aIf0Let _ _ _ _)) ?_
                    exact .congIf0 (.refl c) (.single (.head (.aLet _ _ _)))
                      (.single (.head (.aLet _ _ _)))
              | aBetaAtom _ _ ha =>
                  refine ⟨.letE (n.subst0 m) p, ?_, .refl _⟩
                  have hsub : (SrcExpr.letE n (p.shift 1 1)).subst0 m = .letE (n.subst0 m) p := by
                    simp only [SrcExpr.subst0, SrcExpr.subst]
                    rw [SrcExpr.subst_lift_shift11]
                  rw [← hsub]
                  exact .single (.head (.aBetaAtom _ _ ha))
          | congLetR hm =>
              exact ⟨.letE _ (.letE n (p.shift 1 1)),
                .single (.congLetR hm), .single (.head (.aLet _ _ _))⟩
          | congLetB hn =>
              exact ⟨.letE m (.letE _ (p.shift 1 1)),
                .single (.congLetB (.congLetR hn)), .single (.head (.aLet _ _ _))⟩
  | aAppL m n e₂ =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aAppL => exact .refl _
          | aAppR _ _ _ hv => cases hv
          | aIf0AppR _ _ _ _ hv => cases hv
      | congAppR he₂ =>
          exact ⟨.letE m (.app n _),
            .single (.congLetB (.congAppR (he₂.shift 1 0))), .single (.head (.aAppL _ _ _))⟩
      | congAppL hl =>
          cases hl with
          | head hhl =>
              cases hhl with
              | aLet m₁ n₁ =>
                  refine ⟨.letE m₁ (.letE n₁ (.app (n.shift 1 1) ((e₂.shift 1 0).shift 1 0))),
                    ?_, ?_⟩
                  · have hsh : (SrcExpr.app n (e₂.shift 1 0)).shift 1 1 =
                        .app (n.shift 1 1) ((e₂.shift 1 0).shift 1 0) := by
                      change SrcExpr.app (n.shift 1 1) ((e₂.shift 1 0).shift 1 1) = _
                      rw [SrcExpr.shift10_shift10_eq_shift11]
                    rw [← hsh]
                    exact .single (.head (.aLet _ _ _))
                  · refine .step (.head (.aAppL _ _ _)) ?_
                    exact .single (.congLetB (.head (.aAppL _ _ _)))
              | aIf0Let c a b =>
                  refine ⟨.if0 c (.letE a (.app n (e₂.shift 1 0)))
                    (.letE b (.app n (e₂.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0Let _ _ _ _))
                  · refine .step (.head (.aIf0AppL _ _ _ _)) ?_
                    exact .congIf0 (.refl c) (.single (.head (.aAppL _ _ _)))
                      (.single (.head (.aAppL _ _ _)))
              | aBetaAtom _ _ ha =>
                  refine ⟨.app (n.subst0 m) e₂, ?_, .refl _⟩
                  have hsub : (SrcExpr.app n (e₂.shift 1 0)).subst0 m = .app (n.subst0 m) e₂ := by
                    simp only [SrcExpr.subst0, SrcExpr.subst]
                    exact congrArg (SrcExpr.app _) (SrcExpr.subst0_shift1 m e₂)
                  rw [← hsub]
                  exact .single (.head (.aBetaAtom _ _ ha))
          | congLetR hm =>
              exact ⟨.letE _ (.app n (e₂.shift 1 0)),
                .single (.congLetR hm), .single (.head (.aAppL _ _ _))⟩
          | congLetB hn =>
              exact ⟨.letE m (.app _ (e₂.shift 1 0)),
                .single (.congLetB (.congAppL hn)), .single (.head (.aAppL _ _ _))⟩
  | aAppR v m n hv =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aAppL => cases hv
          | aAppR => exact .refl _
          | aIf0AppL => cases hv
      | congAppL hvl =>
          exact ⟨.letE m (.app _ n),
            .single (.congLetB (.congAppL (hvl.shift 1 0))),
            .single (.head (.aAppR _ _ _ (isSrcVal_aRed hv hvl)))⟩
      | congAppR hr =>
          cases hr with
          | head hhr =>
              cases hhr with
              | aLet m₁ n₁ =>
                  refine ⟨.letE m₁ (.letE n₁ (.app ((v.shift 1 0).shift 1 0) (n.shift 1 1))),
                    ?_, ?_⟩
                  · have hsh : (SrcExpr.app (v.shift 1 0) n).shift 1 1 =
                        .app ((v.shift 1 0).shift 1 0) (n.shift 1 1) := by
                      change SrcExpr.app ((v.shift 1 0).shift 1 1) (n.shift 1 1) = _
                      rw [SrcExpr.shift10_shift10_eq_shift11]
                    rw [← hsh]
                    exact .single (.head (.aLet _ _ _))
                  · refine .step (.head (.aAppR _ _ _ hv)) ?_
                    exact .single (.congLetB (.head (.aAppR _ _ _ (hv.shift 1 0))))
              | aIf0Let c a b =>
                  refine ⟨.if0 c (.letE a (.app (v.shift 1 0) n))
                    (.letE b (.app (v.shift 1 0) n)), ?_, ?_⟩
                  · exact .single (.head (.aIf0Let _ _ _ _))
                  · refine .step (.head (.aIf0AppR _ _ _ _ hv)) ?_
                    exact .congIf0 (.refl c) (.single (.head (.aAppR _ _ _ hv)))
                      (.single (.head (.aAppR _ _ _ hv)))
              | aBetaAtom _ _ ha =>
                  refine ⟨.app v (n.subst0 m), ?_, .refl _⟩
                  have hsub : (SrcExpr.app (v.shift 1 0) n).subst0 m = .app v (n.subst0 m) := by
                    simp only [SrcExpr.subst0, SrcExpr.subst]
                    exact congrArg (fun x => SrcExpr.app x _) (SrcExpr.subst0_shift1 m v)
                  rw [← hsub]
                  exact .single (.head (.aBetaAtom _ _ ha))
          | congLetR hm =>
              exact ⟨.letE _ (.app (v.shift 1 0) n),
                .single (.congLetR hm), .single (.head (.aAppR _ _ _ hv))⟩
          | congLetB hn =>
              exact ⟨.letE m (.app (v.shift 1 0) _),
                .single (.congLetB (.congAppR hn)), .single (.head (.aAppR _ _ _ hv))⟩
  | aBinL op m n e₂ =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aBinL => exact .refl _
          | aBinR _ _ _ _ hv => cases hv
          | aIf0BinR _ _ _ _ _ hv => cases hv
      | congBinR he₂ =>
          exact ⟨.letE m (.binOp op n _),
            .single (.congLetB (.congBinR (he₂.shift 1 0))), .single (.head (.aBinL _ _ _ _))⟩
      | congBinL hl =>
          cases hl with
          | head hhl =>
              cases hhl with
              | aLet m₁ n₁ =>
                  refine ⟨.letE m₁ (.letE n₁ (.binOp op (n.shift 1 1)
                    ((e₂.shift 1 0).shift 1 0))), ?_, ?_⟩
                  · have hsh : (SrcExpr.binOp op n (e₂.shift 1 0)).shift 1 1 =
                        .binOp op (n.shift 1 1) ((e₂.shift 1 0).shift 1 0) := by
                      change SrcExpr.binOp op (n.shift 1 1) ((e₂.shift 1 0).shift 1 1) = _
                      rw [SrcExpr.shift10_shift10_eq_shift11]
                    rw [← hsh]
                    exact .single (.head (.aLet _ _ _))
                  · refine .step (.head (.aBinL _ _ _ _)) ?_
                    exact .single (.congLetB (.head (.aBinL _ _ _ _)))
              | aIf0Let c a b =>
                  refine ⟨.if0 c (.letE a (.binOp op n (e₂.shift 1 0)))
                    (.letE b (.binOp op n (e₂.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0Let _ _ _ _))
                  · refine .step (.head (.aIf0BinL _ _ _ _ _)) ?_
                    exact .congIf0 (.refl c) (.single (.head (.aBinL _ _ _ _)))
                      (.single (.head (.aBinL _ _ _ _)))
              | aBetaAtom _ _ ha =>
                  refine ⟨.binOp op (n.subst0 m) e₂, ?_, .refl _⟩
                  have hsub : (SrcExpr.binOp op n (e₂.shift 1 0)).subst0 m =
                      .binOp op (n.subst0 m) e₂ := by
                    simp only [SrcExpr.subst0, SrcExpr.subst]
                    exact congrArg (SrcExpr.binOp op _) (SrcExpr.subst0_shift1 m e₂)
                  rw [← hsub]
                  exact .single (.head (.aBetaAtom _ _ ha))
          | congLetR hm =>
              exact ⟨.letE _ (.binOp op n (e₂.shift 1 0)),
                .single (.congLetR hm), .single (.head (.aBinL _ _ _ _))⟩
          | congLetB hn =>
              exact ⟨.letE m (.binOp op _ (e₂.shift 1 0)),
                .single (.congLetB (.congBinL hn)), .single (.head (.aBinL _ _ _ _))⟩
  | aBinR op v m n hv =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aBinL => cases hv
          | aBinR => exact .refl _
          | aIf0BinL => cases hv
      | congBinL hvl =>
          exact ⟨.letE m (.binOp op _ n),
            .single (.congLetB (.congBinL (hvl.shift 1 0))),
            .single (.head (.aBinR _ _ _ _ (isSrcVal_aRed hv hvl)))⟩
      | congBinR hr =>
          cases hr with
          | head hhr =>
              cases hhr with
              | aLet m₁ n₁ =>
                  refine ⟨.letE m₁ (.letE n₁ (.binOp op ((v.shift 1 0).shift 1 0)
                    (n.shift 1 1))), ?_, ?_⟩
                  · have hsh : (SrcExpr.binOp op (v.shift 1 0) n).shift 1 1 =
                        .binOp op ((v.shift 1 0).shift 1 0) (n.shift 1 1) := by
                      change SrcExpr.binOp op ((v.shift 1 0).shift 1 1) (n.shift 1 1) = _
                      rw [SrcExpr.shift10_shift10_eq_shift11]
                    rw [← hsh]
                    exact .single (.head (.aLet _ _ _))
                  · refine .step (.head (.aBinR _ _ _ _ hv)) ?_
                    exact .single (.congLetB (.head (.aBinR _ _ _ _ (hv.shift 1 0))))
              | aIf0Let c a b =>
                  refine ⟨.if0 c (.letE a (.binOp op (v.shift 1 0) n))
                    (.letE b (.binOp op (v.shift 1 0) n)), ?_, ?_⟩
                  · exact .single (.head (.aIf0Let _ _ _ _))
                  · refine .step (.head (.aIf0BinR _ _ _ _ _ hv)) ?_
                    exact .congIf0 (.refl c) (.single (.head (.aBinR _ _ _ _ hv)))
                      (.single (.head (.aBinR _ _ _ _ hv)))
              | aBetaAtom _ _ ha =>
                  refine ⟨.binOp op v (n.subst0 m), ?_, .refl _⟩
                  have hsub : (SrcExpr.binOp op (v.shift 1 0) n).subst0 m =
                      .binOp op v (n.subst0 m) := by
                    simp only [SrcExpr.subst0, SrcExpr.subst]
                    exact congrArg (fun x => SrcExpr.binOp op x _) (SrcExpr.subst0_shift1 m v)
                  rw [← hsub]
                  exact .single (.head (.aBetaAtom _ _ ha))
          | congLetR hm =>
              exact ⟨.letE _ (.binOp op (v.shift 1 0) n),
                .single (.congLetR hm), .single (.head (.aBinR _ _ _ _ hv))⟩
          | congLetB hn =>
              exact ⟨.letE m (.binOp op (v.shift 1 0) _),
                .single (.congLetB (.congBinR hn)), .single (.head (.aBinR _ _ _ _ hv))⟩
  | aIf0 m n e₁ e₂ =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aIf0 => exact .refl _
      | congIf0Z h₁ =>
          exact ⟨.letE m (.if0 n _ (e₂.shift 1 0)),
            .single (.congLetB (.congIf0Z (h₁.shift 1 0))), .single (.head (.aIf0 _ _ _ _))⟩
      | congIf0S h₂' =>
          exact ⟨.letE m (.if0 n (e₁.shift 1 0) _),
            .single (.congLetB (.congIf0S (h₂'.shift 1 0))), .single (.head (.aIf0 _ _ _ _))⟩
      | congIf0C hc =>
          cases hc with
          | head hhc =>
              cases hhc with
              | aLet m₁ n₁ =>
                  refine ⟨.letE m₁ (.letE n₁ (.if0 (n.shift 1 1)
                    ((e₁.shift 1 0).shift 1 0) ((e₂.shift 1 0).shift 1 0))), ?_, ?_⟩
                  · have hsh : (SrcExpr.if0 n (e₁.shift 1 0) (e₂.shift 1 0)).shift 1 1 =
                        .if0 (n.shift 1 1) ((e₁.shift 1 0).shift 1 0) ((e₂.shift 1 0).shift 1 0) := by
                      change SrcExpr.if0 (n.shift 1 1) ((e₁.shift 1 0).shift 1 1)
                        ((e₂.shift 1 0).shift 1 1) = _
                      rw [SrcExpr.shift10_shift10_eq_shift11, SrcExpr.shift10_shift10_eq_shift11]
                    rw [← hsh]
                    exact .single (.head (.aLet _ _ _))
                  · refine .step (.head (.aIf0 _ _ _ _)) ?_
                    exact .single (.congLetB (.head (.aIf0 _ _ _ _)))
              | aIf0Let c a b =>
                  refine ⟨.if0 c (.letE a (.if0 n (e₁.shift 1 0) (e₂.shift 1 0)))
                    (.letE b (.if0 n (e₁.shift 1 0) (e₂.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0Let _ _ _ _))
                  · refine .step (.head (.aIf0If0 _ _ _ _ _)) ?_
                    exact .congIf0 (.refl c) (.single (.head (.aIf0 _ _ _ _)))
                      (.single (.head (.aIf0 _ _ _ _)))
              | aBetaAtom _ _ ha =>
                  refine ⟨.if0 (n.subst0 m) e₁ e₂, ?_, .refl _⟩
                  have hsub : (SrcExpr.if0 n (e₁.shift 1 0) (e₂.shift 1 0)).subst0 m =
                      .if0 (n.subst0 m) e₁ e₂ := by
                    simp only [SrcExpr.subst0, SrcExpr.subst]
                    rw [show (e₁.shift 1 0).subst (subst0Env m) = e₁ from SrcExpr.subst0_shift1 m e₁,
                        show (e₂.shift 1 0).subst (subst0Env m) = e₂ from SrcExpr.subst0_shift1 m e₂]
                  rw [← hsub]
                  exact .single (.head (.aBetaAtom _ _ ha))
          | congLetR hm =>
              exact ⟨.letE _ (.if0 n (e₁.shift 1 0) (e₂.shift 1 0)),
                .single (.congLetR hm), .single (.head (.aIf0 _ _ _ _))⟩
          | congLetB hn =>
              exact ⟨.letE m (.if0 _ (e₁.shift 1 0) (e₂.shift 1 0)),
                .single (.congLetB (.congIf0C hn)), .single (.head (.aIf0 _ _ _ _))⟩
  | aIf0Let c a b p =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aIf0Let => exact .refl _
          | aBetaAtom _ _ ha => cases ha
      | congLetB hp =>
          exact ⟨.if0 c (.letE a _) (.letE b _),
            .congIf0 (.refl c) (.single (.congLetB hp)) (.single (.congLetB hp)),
            .single (.head (.aIf0Let _ _ _ _))⟩
      | congLetR hr =>
          cases hr with
          | head hhr =>
              cases hhr with
              | aIf0 m n =>
                  refine ⟨.letE m (.if0 n (.letE (a.shift 1 0) (p.shift 1 1))
                    (.letE (b.shift 1 0) (p.shift 1 1))), ?_, ?_⟩
                  · have hst : ARed (.if0 (.letE m n) (.letE a p) (.letE b p))
                        (.letE m (.if0 n ((SrcExpr.letE a p).shift 1 0)
                          ((SrcExpr.letE b p).shift 1 0))) := .head (.aIf0 _ _ _ _)
                    have hsh : ∀ x : SrcExpr,
                        (SrcExpr.letE x p).shift 1 0 = .letE (x.shift 1 0) (p.shift 1 1) := by
                      intro x
                      simp only [SrcExpr.shift, SrcExpr.rename]
                      congr 1
                      exact p.rename_congr (liftRen_shiftRen 1 0)
                    rw [hsh a, hsh b] at hst
                    exact .single hst
                  · refine .step (.head (.aLet _ _ _)) ?_
                    exact .single (.congLetB (.head (.aIf0Let _ _ _ _)))
              | aIf0If0 c₁ x y =>
                  refine ⟨.if0 c₁ (.if0 x (.letE a p) (.letE b p))
                    (.if0 y (.letE a p) (.letE b p)), ?_, ?_⟩
                  · exact .single (.head (.aIf0If0 _ _ _ _ _))
                  · refine .step (.head (.aIf0Let _ _ _ _)) ?_
                    exact .congIf0 (.refl c₁) (.single (.head (.aIf0Let _ _ _ _)))
                      (.single (.head (.aIf0Let _ _ _ _)))
          | congIf0C hc =>
              exact ⟨.if0 _ (.letE a p) (.letE b p),
                .single (.congIf0C hc), .single (.head (.aIf0Let _ _ _ _))⟩
          | congIf0Z ha =>
              exact ⟨.if0 c (.letE _ p) (.letE b p),
                .single (.congIf0Z (.congLetR ha)), .single (.head (.aIf0Let _ _ _ _))⟩
          | congIf0S hb =>
              exact ⟨.if0 c (.letE a p) (.letE _ p),
                .single (.congIf0S (.congLetR hb)), .single (.head (.aIf0Let _ _ _ _))⟩
  | aIf0AppL c a b e₂ =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aIf0AppL => exact .refl _
          | aAppR _ _ _ hv => cases hv
          | aIf0AppR _ _ _ _ hv => cases hv
      | congAppR he₂ =>
          exact ⟨.if0 c (.app a _) (.app b _),
            .congIf0 (.refl c) (.single (.congAppR he₂)) (.single (.congAppR he₂)),
            .single (.head (.aIf0AppL _ _ _ _))⟩
      | congAppL hl =>
          cases hl with
          | head hhl =>
              cases hhl with
              | aIf0 m n =>
                  refine ⟨.letE m (.if0 n (.app (a.shift 1 0) (e₂.shift 1 0))
                    (.app (b.shift 1 0) (e₂.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0 _ _ _ _))
                  · refine .step (.head (.aAppL _ _ _)) ?_
                    exact .single (.congLetB (.head (.aIf0AppL _ _ _ _)))
              | aIf0If0 c₁ x y =>
                  refine ⟨.if0 c₁ (.if0 x (.app a e₂) (.app b e₂))
                    (.if0 y (.app a e₂) (.app b e₂)), ?_, ?_⟩
                  · exact .single (.head (.aIf0If0 _ _ _ _ _))
                  · refine .step (.head (.aIf0AppL _ _ _ _)) ?_
                    exact .congIf0 (.refl c₁) (.single (.head (.aIf0AppL _ _ _ _)))
                      (.single (.head (.aIf0AppL _ _ _ _)))
          | congIf0C hc =>
              exact ⟨.if0 _ (.app a e₂) (.app b e₂),
                .single (.congIf0C hc), .single (.head (.aIf0AppL _ _ _ _))⟩
          | congIf0Z ha =>
              exact ⟨.if0 c (.app _ e₂) (.app b e₂),
                .single (.congIf0Z (.congAppL ha)), .single (.head (.aIf0AppL _ _ _ _))⟩
          | congIf0S hb =>
              exact ⟨.if0 c (.app a e₂) (.app _ e₂),
                .single (.congIf0S (.congAppL hb)), .single (.head (.aIf0AppL _ _ _ _))⟩
  | aIf0AppR v c a b hv =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aAppL => cases hv
          | aIf0AppL => cases hv
          | aIf0AppR => exact .refl _
      | congAppL hvl =>
          exact ⟨.if0 c (.app _ a) (.app _ b),
            .congIf0 (.refl c) (.single (.congAppL hvl)) (.single (.congAppL hvl)),
            .single (.head (.aIf0AppR _ _ _ _ (isSrcVal_aRed hv hvl)))⟩
      | congAppR hr =>
          cases hr with
          | head hhr =>
              cases hhr with
              | aIf0 m n =>
                  refine ⟨.letE m (.if0 n (.app (v.shift 1 0) (a.shift 1 0))
                    (.app (v.shift 1 0) (b.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0 _ _ _ _))
                  · refine .step (.head (.aAppR _ _ _ hv)) ?_
                    exact .single (.congLetB (.head (.aIf0AppR _ _ _ _ (hv.shift 1 0))))
              | aIf0If0 c₁ x y =>
                  refine ⟨.if0 c₁ (.if0 x (.app v a) (.app v b))
                    (.if0 y (.app v a) (.app v b)), ?_, ?_⟩
                  · exact .single (.head (.aIf0If0 _ _ _ _ _))
                  · refine .step (.head (.aIf0AppR _ _ _ _ hv)) ?_
                    exact .congIf0 (.refl c₁) (.single (.head (.aIf0AppR _ _ _ _ hv)))
                      (.single (.head (.aIf0AppR _ _ _ _ hv)))
          | congIf0C hc =>
              exact ⟨.if0 _ (.app v a) (.app v b),
                .single (.congIf0C hc), .single (.head (.aIf0AppR _ _ _ _ hv))⟩
          | congIf0Z ha =>
              exact ⟨.if0 c (.app v _) (.app v b),
                .single (.congIf0Z (.congAppR ha)), .single (.head (.aIf0AppR _ _ _ _ hv))⟩
          | congIf0S hb =>
              exact ⟨.if0 c (.app v a) (.app v _),
                .single (.congIf0S (.congAppR hb)), .single (.head (.aIf0AppR _ _ _ _ hv))⟩
  | aIf0BinL op c a b e₂ =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aIf0BinL => exact .refl _
          | aBinR _ _ _ _ hv => cases hv
          | aIf0BinR _ _ _ _ _ hv => cases hv
      | congBinR he₂ =>
          exact ⟨.if0 c (.binOp op a _) (.binOp op b _),
            .congIf0 (.refl c) (.single (.congBinR he₂)) (.single (.congBinR he₂)),
            .single (.head (.aIf0BinL _ _ _ _ _))⟩
      | congBinL hl =>
          cases hl with
          | head hhl =>
              cases hhl with
              | aIf0 m n =>
                  refine ⟨.letE m (.if0 n (.binOp op (a.shift 1 0) (e₂.shift 1 0))
                    (.binOp op (b.shift 1 0) (e₂.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0 _ _ _ _))
                  · refine .step (.head (.aBinL _ _ _ _)) ?_
                    exact .single (.congLetB (.head (.aIf0BinL _ _ _ _ _)))
              | aIf0If0 c₁ x y =>
                  refine ⟨.if0 c₁ (.if0 x (.binOp op a e₂) (.binOp op b e₂))
                    (.if0 y (.binOp op a e₂) (.binOp op b e₂)), ?_, ?_⟩
                  · exact .single (.head (.aIf0If0 _ _ _ _ _))
                  · refine .step (.head (.aIf0BinL _ _ _ _ _)) ?_
                    exact .congIf0 (.refl c₁) (.single (.head (.aIf0BinL _ _ _ _ _)))
                      (.single (.head (.aIf0BinL _ _ _ _ _)))
          | congIf0C hc =>
              exact ⟨.if0 _ (.binOp op a e₂) (.binOp op b e₂),
                .single (.congIf0C hc), .single (.head (.aIf0BinL _ _ _ _ _))⟩
          | congIf0Z ha =>
              exact ⟨.if0 c (.binOp op _ e₂) (.binOp op b e₂),
                .single (.congIf0Z (.congBinL ha)), .single (.head (.aIf0BinL _ _ _ _ _))⟩
          | congIf0S hb =>
              exact ⟨.if0 c (.binOp op a e₂) (.binOp op _ e₂),
                .single (.congIf0S (.congBinL hb)), .single (.head (.aIf0BinL _ _ _ _ _))⟩
  | aIf0BinR op v c a b hv =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aBinL => cases hv
          | aIf0BinL => cases hv
          | aIf0BinR => exact .refl _
      | congBinL hvl =>
          exact ⟨.if0 c (.binOp op _ a) (.binOp op _ b),
            .congIf0 (.refl c) (.single (.congBinL hvl)) (.single (.congBinL hvl)),
            .single (.head (.aIf0BinR _ _ _ _ _ (isSrcVal_aRed hv hvl)))⟩
      | congBinR hr =>
          cases hr with
          | head hhr =>
              cases hhr with
              | aIf0 m n =>
                  refine ⟨.letE m (.if0 n (.binOp op (v.shift 1 0) (a.shift 1 0))
                    (.binOp op (v.shift 1 0) (b.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0 _ _ _ _))
                  · refine .step (.head (.aBinR _ _ _ _ hv)) ?_
                    exact .single (.congLetB (.head (.aIf0BinR _ _ _ _ _ (hv.shift 1 0))))
              | aIf0If0 c₁ x y =>
                  refine ⟨.if0 c₁ (.if0 x (.binOp op v a) (.binOp op v b))
                    (.if0 y (.binOp op v a) (.binOp op v b)), ?_, ?_⟩
                  · exact .single (.head (.aIf0If0 _ _ _ _ _))
                  · refine .step (.head (.aIf0BinR _ _ _ _ _ hv)) ?_
                    exact .congIf0 (.refl c₁) (.single (.head (.aIf0BinR _ _ _ _ _ hv)))
                      (.single (.head (.aIf0BinR _ _ _ _ _ hv)))
          | congIf0C hc =>
              exact ⟨.if0 _ (.binOp op v a) (.binOp op v b),
                .single (.congIf0C hc), .single (.head (.aIf0BinR _ _ _ _ _ hv))⟩
          | congIf0Z ha =>
              exact ⟨.if0 c (.binOp op v _) (.binOp op v b),
                .single (.congIf0Z (.congBinR ha)), .single (.head (.aIf0BinR _ _ _ _ _ hv))⟩
          | congIf0S hb =>
              exact ⟨.if0 c (.binOp op v a) (.binOp op v _),
                .single (.congIf0S (.congBinR hb)), .single (.head (.aIf0BinR _ _ _ _ _ hv))⟩
  | aIf0If0 c a b e₁ e₂ =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aIf0If0 => exact .refl _
      | congIf0Z h₁ =>
          exact ⟨.if0 c (.if0 a _ e₂) (.if0 b _ e₂),
            .congIf0 (.refl c) (.single (.congIf0Z h₁)) (.single (.congIf0Z h₁)),
            .single (.head (.aIf0If0 _ _ _ _ _))⟩
      | congIf0S h₂' =>
          exact ⟨.if0 c (.if0 a e₁ _) (.if0 b e₁ _),
            .congIf0 (.refl c) (.single (.congIf0S h₂')) (.single (.congIf0S h₂')),
            .single (.head (.aIf0If0 _ _ _ _ _))⟩
      | congIf0C hc =>
          cases hc with
          | head hhc =>
              cases hhc with
              | aIf0 m n =>
                  refine ⟨.letE m (.if0 n (.if0 (a.shift 1 0) (e₁.shift 1 0) (e₂.shift 1 0))
                    (.if0 (b.shift 1 0) (e₁.shift 1 0) (e₂.shift 1 0))), ?_, ?_⟩
                  · exact .single (.head (.aIf0 _ _ _ _))
                  · refine .step (.head (.aIf0 _ _ _ _)) ?_
                    exact .single (.congLetB (.head (.aIf0If0 _ _ _ _ _)))
              | aIf0If0 c₁ x y =>
                  refine ⟨.if0 c₁ (.if0 x (.if0 a e₁ e₂) (.if0 b e₁ e₂))
                    (.if0 y (.if0 a e₁ e₂) (.if0 b e₁ e₂)), ?_, ?_⟩
                  · exact .single (.head (.aIf0If0 _ _ _ _ _))
                  · refine .step (.head (.aIf0If0 _ _ _ _ _)) ?_
                    exact .congIf0 (.refl c₁) (.single (.head (.aIf0If0 _ _ _ _ _)))
                      (.single (.head (.aIf0If0 _ _ _ _ _)))
          | congIf0C hc' =>
              exact ⟨.if0 _ (.if0 a e₁ e₂) (.if0 b e₁ e₂),
                .single (.congIf0C hc'), .single (.head (.aIf0If0 _ _ _ _ _))⟩
          | congIf0Z ha =>
              exact ⟨.if0 c (.if0 _ e₁ e₂) (.if0 b e₁ e₂),
                .single (.congIf0Z (.congIf0C ha)), .single (.head (.aIf0If0 _ _ _ _ _))⟩
          | congIf0S hb =>
              exact ⟨.if0 c (.if0 a e₁ e₂) (.if0 _ e₁ e₂),
                .single (.congIf0S (.congIf0C hb)), .single (.head (.aIf0If0 _ _ _ _ _))⟩
  | aBetaAtom a b ha =>
      cases h₂ with
      | head hh =>
          cases hh with
          | aLet => cases ha
          | aIf0Let => cases ha
          | aBetaAtom => exact .refl _
      | congLetR hr => exact False.elim (aRed_not_atom ha hr)
      | congLetB hb =>
          exact ⟨_, .single (hb.subst0_atom ha), .single (.head (.aBetaAtom _ _ ha))⟩

/-- **Local Confluence of `A`-Reductions:** any two one-step `ARed` reducts of `e` join under
`ARedStar`. -/
theorem aRed_locally_confluent {e e₁ e₂ : SrcExpr} (h₁ : ARed e e₁) (h₂ : ARed e e₂) :
    AJoinable e₁ e₂ := by
  induction h₁ generalizing e₂ with
  | head hh => exact aRed_head_joinable hh h₂
  | congLam h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congLam h)).symm
      | congLam h' =>
          obtain ⟨b₃, hb₁, hb₂⟩ := ih h'
          exact ⟨.lam b₃, hb₁.congLam, hb₂.congLam⟩
  | congAppL h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congAppL h)).symm
      | congAppL h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.app u _, hu₁.congApp (.refl _), hu₂.congApp (.refl _)⟩
      | congAppR h' =>
          exact ⟨.app _ _, .single (.congAppR h'), .single (.congAppL h)⟩
  | congAppR h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congAppR h)).symm
      | congAppL h' =>
          exact ⟨.app _ _, .single (.congAppL h'), .single (.congAppR h)⟩
      | congAppR h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.app _ u, (ARedStar.refl _).congApp hu₁, (ARedStar.refl _).congApp hu₂⟩
  | congBinL h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congBinL h)).symm
      | congBinL h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.binOp _ u _, hu₁.congBinOp _ (.refl _), hu₂.congBinOp _ (.refl _)⟩
      | congBinR h' =>
          exact ⟨.binOp _ _ _, .single (.congBinR h'), .single (.congBinL h)⟩
  | congBinR h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congBinR h)).symm
      | congBinL h' =>
          exact ⟨.binOp _ _ _, .single (.congBinL h'), .single (.congBinR h)⟩
      | congBinR h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.binOp _ _ u, (ARedStar.refl _).congBinOp _ hu₁, (ARedStar.refl _).congBinOp _ hu₂⟩
  | congIf0C h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congIf0C h)).symm
      | congIf0C h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.if0 u _ _, hu₁.congIf0 (.refl _) (.refl _), hu₂.congIf0 (.refl _) (.refl _)⟩
      | congIf0Z h' => exact ⟨.if0 _ _ _, .single (.congIf0Z h'), .single (.congIf0C h)⟩
      | congIf0S h' => exact ⟨.if0 _ _ _, .single (.congIf0S h'), .single (.congIf0C h)⟩
  | congIf0Z h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congIf0Z h)).symm
      | congIf0C h' => exact ⟨.if0 _ _ _, .single (.congIf0C h'), .single (.congIf0Z h)⟩
      | congIf0Z h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.if0 _ u _, (ARedStar.refl _).congIf0 hu₁ (.refl _),
            (ARedStar.refl _).congIf0 hu₂ (.refl _)⟩
      | congIf0S h' => exact ⟨.if0 _ _ _, .single (.congIf0S h'), .single (.congIf0Z h)⟩
  | congIf0S h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congIf0S h)).symm
      | congIf0C h' => exact ⟨.if0 _ _ _, .single (.congIf0C h'), .single (.congIf0S h)⟩
      | congIf0Z h' => exact ⟨.if0 _ _ _, .single (.congIf0Z h'), .single (.congIf0S h)⟩
      | congIf0S h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.if0 _ _ u, (ARedStar.refl _).congIf0 (.refl _) hu₁,
            (ARedStar.refl _).congIf0 (.refl _) hu₂⟩
  | congLetR h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congLetR h)).symm
      | congLetR h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.letE u _, hu₁.congLet (.refl _), hu₂.congLet (.refl _)⟩
      | congLetB h' => exact ⟨.letE _ _, .single (.congLetB h'), .single (.congLetR h)⟩
  | congLetB h ih =>
      cases h₂ with
      | head hh => exact (aRed_head_joinable hh (.congLetB h)).symm
      | congLetR h' => exact ⟨.letE _ _, .single (.congLetR h'), .single (.congLetB h)⟩
      | congLetB h' =>
          obtain ⟨u, hu₁, hu₂⟩ := ih h'
          exact ⟨.letE _ u, (ARedStar.refl _).congLet hu₁, (ARedStar.refl _).congLet hu₂⟩

/-- **Newman's Lemma** specialized to `ARed`: Strong Normalization plus Local Confluence implies
full Confluence (Church–Rosser). -/
theorem newman_lemma {e e₁ e₂ : SrcExpr} (h₁ : ARedStar e e₁) (h₂ : ARedStar e e₂) :
    AJoinable e₁ e₂ := by
  have hacc := aRed_strongly_normalizing e
  induction hacc generalizing e₁ e₂ with
  | intro x _ ih =>
      cases h₁ with
      | refl _ => exact ⟨e₂, h₂, .refl e₂⟩
      | @step _ y₁ _ hxy₁ hy₁e₁ =>
          cases h₂ with
          | refl _ => exact ⟨e₁, .refl e₁, .step hxy₁ hy₁e₁⟩
          | @step _ y₂ _ hxy₂ hy₂e₂ =>
              obtain ⟨z, hy₁z, hy₂z⟩ := aRed_locally_confluent hxy₁ hxy₂
              obtain ⟨u₁, he₁u₁, hzu₁⟩ := ih y₁ hxy₁ hy₁e₁ hy₁z
              obtain ⟨u₂, hu₁u₂, he₂u₂⟩ := ih y₂ hxy₂ (hy₂z.trans hzu₁) hy₂e₂
              exact ⟨u₂, he₁u₁.trans hu₁u₂, he₂u₂⟩

/-- **Confluence (Church–Rosser) of `A`-Reductions.** -/
theorem aRed_confluent {e e₁ e₂ : SrcExpr} (h₁ : ARedStar e e₁) (h₂ : ARedStar e e₂) :
    AJoinable e₁ e₂ :=
  newman_lemma h₁ h₂

/-- A source expression is an `A`-normal form when no `ARed` step applies to it. -/
def IsANormalForm (e : SrcExpr) : Prop :=
  ∀ e', ¬ ARed e e'

/-- An `A`-normal form reduces under `ARedStar` only to itself. -/
theorem aRedStar_of_nf {e e' : SrcExpr} (hnf : IsANormalForm e) (h : ARedStar e e') : e' = e := by
  cases h with
  | refl _ => rfl
  | step hs _ => exact False.elim (hnf _ hs)

/-- **Unique `A`-Normal Forms:** every `SrcExpr` reduces under `ARedStar` to at most one
`A`-normal form. -/
theorem aRed_unique_nf {e nf₁ nf₂ : SrcExpr}
    (h₁ : ARedStar e nf₁) (hnf₁ : IsANormalForm nf₁)
    (h₂ : ARedStar e nf₂) (hnf₂ : IsANormalForm nf₂) : nf₁ = nf₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := aRed_confluent h₁ h₂
  have h1 := aRedStar_of_nf hnf₁ hz₁
  have h2 := aRedStar_of_nf hnf₂ hz₂
  exact h1.symm.trans h2

/-! ### Operational Soundness of `A`-Reductions (`ARedHead` preserves `SrcEval`) -/

/-- A syntactic CBV value evaluates under `SrcEval` exclusively to itself. -/
theorem srcEval_val_iff {v w : SrcExpr} (hv : IsSrcVal v) : SrcEval v w ↔ w = v :=
  ⟨fun h => srcEval_det h (.val hv), fun h => h.symm ▸ .val hv⟩

/-- Full call-by-value `β_v` soundness for `let`-bindings: for any syntactic value `v`,
`letE v b` and `b.subst0 v` have identical `SrcEval` semantics. -/
theorem srcEval_letV_iff {v b w : SrcExpr} (hv : IsSrcVal v) :
    SrcEval (.letE v b) w ↔ SrcEval (b.subst0 v) w := by
  constructor
  · intro h
    cases h with
    | val hv' => cases hv'
    | letE hr hb =>
        have hEq := (srcEval_val_iff hv).mp hr
        subst hEq; exact hb
  · intro hb
    exact .letE (.val hv) hb

/-- **Exact Operational Soundness of All 13 Root `A`-Reductions:** every `ARedHead e e'` step
preserves big-step CBV evaluation `SrcEval` in both directions (`SrcEval e w ↔ SrcEval e' w`). -/
theorem aRedHead_preserves_srcEval {e e' : SrcExpr} (h : ARedHead e e') (w : SrcExpr) :
    SrcEval e w ↔ SrcEval e' w := by
  cases h with
  | aLet m n p =>
      have hsub : ∀ vm, (SrcExpr.letE n (p.shift 1 1)).subst0 vm = .letE (n.subst0 vm) p := by
        intro vm
        simp only [SrcExpr.subst0, SrcExpr.subst]
        rw [SrcExpr.subst_lift_shift11]
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | letE hr hb =>
            cases hr with
            | val hv => cases hv
            | letE hm hn =>
                refine .letE hm ?_
                rw [hsub]
                exact .letE hn hb
      · intro he
        cases he with
        | val hv => cases hv
        | letE hm hrest =>
            rw [hsub] at hrest
            cases hrest with
            | val hv => cases hv
            | letE hn hp => exact .letE (.letE hm hn) hp
  | aAppL m n e₂ =>
      have hsub : ∀ vm, (SrcExpr.app n (e₂.shift 1 0)).subst0 vm = .app (n.subst0 vm) e₂ := by
        intro vm
        simp only [SrcExpr.subst0, SrcExpr.subst]
        exact congrArg (SrcExpr.app _) (SrcExpr.subst0_shift1 vm e₂)
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | app h₁ h₂ h₃ =>
            cases h₁ with
            | letE hm hn =>
                refine .letE hm ?_
                rw [hsub]
                exact .app hn h₂ h₃
      · intro he
        cases he with
        | val hv => cases hv
        | letE hm hrest =>
            rw [hsub] at hrest
            cases hrest with
            | val hv => cases hv
            | app hn h₂ h₃ => exact .app (.letE hm hn) h₂ h₃
  | aAppR v m n hv =>
      have hsub : ∀ vm, (SrcExpr.app (v.shift 1 0) n).subst0 vm = .app v (n.subst0 vm) := by
        intro vm
        simp only [SrcExpr.subst0, SrcExpr.subst]
        exact congrArg (fun x => SrcExpr.app x _) (SrcExpr.subst0_shift1 vm v)
      constructor
      · intro he
        cases he with
        | val hv' => cases hv'
        | app h₁ h₂ h₃ =>
            cases h₂ with
            | val hv' => cases hv'
            | letE hm hn =>
                refine .letE hm ?_
                rw [hsub]
                exact .app h₁ hn h₃
      · intro he
        cases he with
        | val hv' => cases hv'
        | letE hm hrest =>
            rw [hsub] at hrest
            cases hrest with
            | val hv' => cases hv'
            | app h₁ hn h₃ => exact .app h₁ (.letE hm hn) h₃
  | aBinL op m n e₂ =>
      have hsub : ∀ vm, (SrcExpr.binOp op n (e₂.shift 1 0)).subst0 vm =
          .binOp op (n.subst0 vm) e₂ := by
        intro vm
        simp only [SrcExpr.subst0, SrcExpr.subst]
        exact congrArg (SrcExpr.binOp op _) (SrcExpr.subst0_shift1 vm e₂)
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | binOp h₁ h₂ =>
            cases h₁ with
            | letE hm hn =>
                refine .letE hm ?_
                rw [hsub]
                exact .binOp hn h₂
      · intro he
        cases he with
        | val hv => cases hv
        | letE hm hrest =>
            rw [hsub] at hrest
            cases hrest with
            | val hv => cases hv
            | binOp hn h₂ => exact .binOp (.letE hm hn) h₂
  | aBinR op v m n hv =>
      have hsub : ∀ vm, (SrcExpr.binOp op (v.shift 1 0) n).subst0 vm =
          .binOp op v (n.subst0 vm) := by
        intro vm
        simp only [SrcExpr.subst0, SrcExpr.subst]
        exact congrArg (fun x => SrcExpr.binOp op x _) (SrcExpr.subst0_shift1 vm v)
      constructor
      · intro he
        cases he with
        | val hv' => cases hv'
        | binOp h₁ h₂ =>
            cases h₂ with
            | letE hm hn =>
                refine .letE hm ?_
                rw [hsub]
                exact .binOp h₁ hn
      · intro he
        cases he with
        | val hv' => cases hv'
        | letE hm hrest =>
            rw [hsub] at hrest
            cases hrest with
            | val hv' => cases hv'
            | binOp h₁ hn => exact .binOp h₁ (.letE hm hn)
  | aIf0 m n e₁ e₂ =>
      have hsub : ∀ vm, (SrcExpr.if0 n (e₁.shift 1 0) (e₂.shift 1 0)).subst0 vm =
          .if0 (n.subst0 vm) e₁ e₂ := by
        intro vm
        simp only [SrcExpr.subst0, SrcExpr.subst]
        rw [show (e₁.shift 1 0).subst (subst0Env vm) = e₁ from SrcExpr.subst0_shift1 vm e₁,
            show (e₂.shift 1 0).subst (subst0Env vm) = e₂ from SrcExpr.subst0_shift1 vm e₂]
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | if0Zero hc h₁ =>
            cases hc with
            | letE hm hn =>
                refine .letE hm ?_
                rw [hsub]
                exact .if0Zero hn h₁
        | if0Succ hc h₂ =>
            cases hc with
            | letE hm hn =>
                refine .letE hm ?_
                rw [hsub]
                exact .if0Succ hn h₂
      · intro he
        cases he with
        | val hv => cases hv
        | letE hm hrest =>
            rw [hsub] at hrest
            cases hrest with
            | val hv => cases hv
            | if0Zero hn h₁ => exact .if0Zero (.letE hm hn) h₁
            | if0Succ hn h₂ => exact .if0Succ (.letE hm hn) h₂
  | aIf0Let c a b p =>
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | letE hr hp =>
            cases hr with
            | val hv => cases hv
            | if0Zero hc ha => exact .if0Zero hc (.letE ha hp)
            | if0Succ hc hb => exact .if0Succ hc (.letE hb hp)
      · intro he
        cases he with
        | val hv => cases hv
        | if0Zero hc h₁ =>
            cases h₁ with
            | val hv => cases hv
            | letE ha hp => exact .letE (.if0Zero hc ha) hp
        | if0Succ hc h₂ =>
            cases h₂ with
            | val hv => cases hv
            | letE hb hp => exact .letE (.if0Succ hc hb) hp
  | aIf0AppL c a b e₂ =>
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | app h₁ h₂ h₃ =>
            cases h₁ with
            | if0Zero hc ha => exact .if0Zero hc (.app ha h₂ h₃)
            | if0Succ hc hb => exact .if0Succ hc (.app hb h₂ h₃)
      · intro he
        cases he with
        | val hv => cases hv
        | if0Zero hc h₁ =>
            cases h₁ with
            | val hv => cases hv
            | app ha h₂ h₃ => exact .app (.if0Zero hc ha) h₂ h₃
        | if0Succ hc h₂ =>
            cases h₂ with
            | val hv => cases hv
            | app hb h₂' h₃ => exact .app (.if0Succ hc hb) h₂' h₃
  | aIf0AppR v c a b hv =>
      constructor
      · intro he
        cases he with
        | val hv' => cases hv'
        | app h₁ h₂ h₃ =>
            cases h₂ with
            | val hv' => cases hv'
            | if0Zero hc ha => exact .if0Zero hc (.app h₁ ha h₃)
            | if0Succ hc hb => exact .if0Succ hc (.app h₁ hb h₃)
      · intro he
        cases he with
        | val hv' => cases hv'
        | if0Zero hc h₁ =>
            cases h₁ with
            | val hv' => cases hv'
            | app h₁' ha h₃ => exact .app h₁' (.if0Zero hc ha) h₃
        | if0Succ hc h₂ =>
            cases h₂ with
            | val hv' => cases hv'
            | app h₁' hb h₃ => exact .app h₁' (.if0Succ hc hb) h₃
  | aIf0BinL op c a b e₂ =>
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | binOp h₁ h₂ =>
            cases h₁ with
            | if0Zero hc ha => exact .if0Zero hc (.binOp ha h₂)
            | if0Succ hc hb => exact .if0Succ hc (.binOp hb h₂)
      · intro he
        cases he with
        | val hv => cases hv
        | if0Zero hc h₁ =>
            cases h₁ with
            | val hv => cases hv
            | binOp ha h₂ => exact .binOp (.if0Zero hc ha) h₂
        | if0Succ hc h₂ =>
            cases h₂ with
            | val hv => cases hv
            | binOp hb h₂' => exact .binOp (.if0Succ hc hb) h₂'
  | aIf0BinR op v c a b hv =>
      constructor
      · intro he
        cases he with
        | val hv' => cases hv'
        | binOp h₁ h₂ =>
            cases h₂ with
            | if0Zero hc ha => exact .if0Zero hc (.binOp h₁ ha)
            | if0Succ hc hb => exact .if0Succ hc (.binOp h₁ hb)
      · intro he
        cases he with
        | val hv' => cases hv'
        | if0Zero hc h₁ =>
            cases h₁ with
            | val hv' => cases hv'
            | binOp h₁' ha => exact .binOp h₁' (.if0Zero hc ha)
        | if0Succ hc h₂ =>
            cases h₂ with
            | val hv' => cases hv'
            | binOp h₁' hb => exact .binOp h₁' (.if0Succ hc hb)
  | aIf0If0 c a b e₁ e₂ =>
      constructor
      · intro he
        cases he with
        | val hv => cases hv
        | if0Zero hc h₁ =>
            cases hc with
            | if0Zero hc' ha => exact .if0Zero hc' (.if0Zero ha h₁)
            | if0Succ hc' hb => exact .if0Succ hc' (.if0Zero hb h₁)
        | if0Succ hc h₂ =>
            cases hc with
            | if0Zero hc' ha => exact .if0Zero hc' (.if0Succ ha h₂)
            | if0Succ hc' hb => exact .if0Succ hc' (.if0Succ hb h₂)
      · intro he
        cases he with
        | val hv => cases hv
        | if0Zero hc h₁ =>
            cases h₁ with
            | val hv => cases hv
            | if0Zero ha h₁' => exact .if0Zero (.if0Zero hc ha) h₁'
            | if0Succ ha h₂' => exact .if0Succ (.if0Zero hc ha) h₂'
        | if0Succ hc h₂ =>
            cases h₂ with
            | val hv => cases hv
            | if0Zero hb h₁' => exact .if0Zero (.if0Succ hc hb) h₁'
            | if0Succ hb h₂' => exact .if0Succ (.if0Succ hc hb) h₂'
  | aBetaAtom a b ha => exact srcEval_letV_iff ha.toVal

end PNP.FSDF93CPStoANFTranslationCore

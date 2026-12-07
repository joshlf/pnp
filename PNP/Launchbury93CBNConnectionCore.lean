/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Launchbury93HeapLazyCore

/-!
# Launchbury (1993) Call-by-Need vs. Call-by-Name Connection: Soundness & Completeness

This module establishes the operational correspondence between John Launchbury's
big-step call-by-need semantics (`NeedEvalCost` / `NeedEval` from
`PNP.Launchbury93HeapLazyCore`; POPL '93, pp. 144–154, `doi:10.1145/158511.158618`)
and standard big-step / weak-head call-by-name evaluation (`CBNEval` / `WHStep`).

## Key Components

1. **Locally Nameless / De Bruijn Call-by-Name Terms (`CBNExpr`):**
   Bound lambda parameters use de Bruijn indices (`bvar i`), while unbound heap
   variables remain named (`fvar x`). This makes alpha-equivalent `LExpr` terms
   unwind to syntactically identical `CBNExpr` terms (`=`), avoiding alpha-quotient
   boilerplate.
2. **Big-Step Call-by-Name (`CBNEvalCost`, `CBNEval`) and Weak-Head Reduction (`WHStep`, `WHStepN`):**
   - Exact equivalence `cbnEval_iff_whStepN` between big-step CBN and finite
     weak-head reduction sequences to values, plus exact determinism of both.
   - Substitution closure of `WHStep` under `substBVar` and locally closed `substFVar`.
3. **Parallel Weak-Head Refinement (`ParWH`, `ParWHStar`):**
   Captures memoization updates (`x ↦ e` replaced by `x ↦ z` where `e` weak-head
   evaluates to `z`), proving both:
   - **Backward Simulation (`parWHStar_cbnEval_backward`):** if `ParWHStar t₁ t₂`
     and `CBNEval t₂ v₂`, then `∃ v₁, CBNEval t₁ v₁ ∧ ParWHStar v₁ v₂`.
   - **Step-Non-Increasing Forward Simulation (`parWHStar_whStepN_forward`):** if
     `WHStepN n t₁ v₁` (to a value) and `ParWHStar t₁ t₂`, then `∃ n' ≤ n, v₂`,
     `WHStepN n' t₂ v₂` and `ParWHStar v₁ v₂`.
4. **Acyclic Heap Unwinding (`unwind Γ env e`) & Head-Expansion Rank (`headRank`):**
   - Well-founded substitutive readback of `(Γ, e)` into `CBNExpr`, satisfying
     substitution compatibility (`unwind_substVar_eq_substBVar`), binder-freshening
     invariance (`unwind_freshenBinders`), and heap-update factorization
     (`unwind_update_eq_substFVar`).
   - Exact head-expansion measure `headRank (heapRank Γ) e` decreasing by `1` on
     every head `var` dereference and every head `letE` allocation.
5. **Main Theorems — Soundness & Completeness of Call-by-Need w.r.t. Call-by-Name:**
   - **Soundness (`needEvalCost_sound_cbn`):** every well-formed acyclic call-by-need
     evaluation `(Γ, next, e) ⇓ (Δ, next', z)` corresponds to a valid call-by-name
     evaluation `CBNEval (unwind Γ [] e) v` with `ParWHStar v (unwind Δ [] z)` and
     monotone heap refinement `HeapParWH Γ Δ next` (and exact equality `v = natLit n`
     at observable `Nat` results, `needEval_sound_cbn_nat`).
   - **Completeness (`cbnEval_complete_need`):** conversely, if `CBNEval (unwind Γ [] e) v`
     for a well-formed acyclic `(Γ, e)`, then `(Γ, next, e)` evaluates in call-by-need
     to `(Δ, next', z)` with `ParWHStar v (unwind Δ [] z)` (and exact equality `z = natLit n`
     at observable `Nat` results, `cbnEval_complete_need_nat`).

## Prior Art & Honest Scope Disclosure

The soundness and completeness of call-by-need with respect to call-by-name were first
proved denotationally by Launchbury (POPL 1993, `doi:10.1145/158511.158618`) and
mechanized in Isabelle/HOL by Breitner (AFP `Launchbury`, 2013); operational
correspondences were developed by Sestoft (1997) and Ariola & Felleisen (1997).
This module proves soundness and completeness purely operationally for acyclic heaps
and non-recursive `letE` expressions via `ParWHStar` simulation; cyclic `letrec`
unwinding requires coinductive / denotational semantics and is outside `unwind`'s
acyclic domain (cyclic black-holing is analyzed separately in
`PNP.Launchbury93AdequacyAndMemoTheorem`).
-/

namespace PNP.Launchbury93CBNConnectionCore

open PNP.Launchbury93HeapLazyCore

/-! ## Locally Nameless Call-by-Name Syntax (`CBNExpr`) and De Bruijn Operations -/

/-- Call-by-name lambda-calculus + natural-number arithmetic syntax with de Bruijn indices
for lambda-bound variables (`bvar`) and named free variables (`fvar`). -/
inductive CBNExpr : Type
  | bvar (i : Nat)
  | fvar (x : Var)
  | lam (body : CBNExpr)
  | app (e₁ e₂ : CBNExpr)
  | natLit (n : Nat)
  | add (e₁ e₂ : CBNExpr)
  deriving DecidableEq, Repr, BEq

/-- Recognizes call-by-name weak head normal form values (`lam` and `natLit`). -/
def CBNExpr.isVal : CBNExpr → Bool
  | .lam _ => true
  | .natLit _ => true
  | _ => false

/-- Predicate asserting that every de Bruijn index in `t` is strictly below `k`. -/
def CBNExpr.closedAt (k : Nat) : CBNExpr → Prop
  | .bvar i => i < k
  | .fvar _ => True
  | .lam b => b.closedAt (k + 1)
  | .app e₁ e₂ => e₁.closedAt k ∧ e₂.closedAt k
  | .natLit _ => True
  | .add e₁ e₂ => e₁.closedAt k ∧ e₂.closedAt k

/-- List of named free variables (`fvar`) occurring in a `CBNExpr`. -/
def CBNExpr.fvars : CBNExpr → List Var
  | .bvar _ => []
  | .fvar x => [x]
  | .lam b => b.fvars
  | .app e₁ e₂ => e₁.fvars ++ e₂.fvars
  | .natLit _ => []
  | .add e₁ e₂ => e₁.fvars ++ e₂.fvars

/-- Monotonicity of `CBNExpr.closedAt` in the binder depth. -/
theorem CBNExpr.closedAt.mono {t : CBNExpr} {k₁ k₂ : Nat}
    (h : t.closedAt k₁) (hle : k₁ ≤ k₂) : t.closedAt k₂ := by
  induction t generalizing k₁ k₂ with
  | bvar i => exact Nat.lt_of_lt_of_le h hle
  | fvar _ => trivial
  | lam b ih => exact ih h (Nat.add_le_add_right hle 1)
  | app e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1 hle, ih₂ h.2 hle⟩
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1 hle, ih₂ h.2 hle⟩

/-- Shifts all de Bruijn indices `≥ cutoff` upward by `d`. -/
def shift (cutoff d : Nat) : CBNExpr → CBNExpr
  | .bvar i => if i < cutoff then .bvar i else .bvar (i + d)
  | .fvar x => .fvar x
  | .lam b => .lam (shift (cutoff + 1) d b)
  | .app e₁ e₂ => .app (shift cutoff d e₁) (shift cutoff d e₂)
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (shift cutoff d e₁) (shift cutoff d e₂)

/-- Substitutes `s` for de Bruijn index `k` in `t`, shifting indices `> k` down by `1`. -/
def substBVar (k : Nat) (s : CBNExpr) : CBNExpr → CBNExpr
  | .bvar i =>
      if i < k then .bvar i
      else if i = k then s
      else .bvar (i - 1)
  | .fvar x => .fvar x
  | .lam b => .lam (substBVar (k + 1) (shift 0 1 s) b)
  | .app e₁ e₂ => .app (substBVar k s e₁) (substBVar k s e₂)
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (substBVar k s e₁) (substBVar k s e₂)

/-- Substitutes a locally closed `CBNExpr` `s` for named free variable `x` in `t`. -/
def substFVar (x : Var) (s : CBNExpr) : CBNExpr → CBNExpr
  | .bvar i => .bvar i
  | .fvar y => if y = x then s else .fvar y
  | .lam b => .lam (substFVar x s b)
  | .app e₁ e₂ => .app (substFVar x s e₁) (substFVar x s e₂)
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (substFVar x s e₁) (substFVar x s e₂)

/-- Shifting by `0` is the identity. -/
@[simp] theorem shift_zero (c : Nat) (t : CBNExpr) : shift c 0 t = t := by
  induction t generalizing c with
  | bvar i => by_cases h : i < c <;> simp [shift, h]
  | fvar _ => rfl
  | lam b ih => simp [shift, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [shift, ih₁, ih₂]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [shift, ih₁, ih₂]

/-- Shifting at or above `c` leaves any `closedAt c` expression unchanged. -/
theorem shift_closedAt {t : CBNExpr} {c d : Nat} (h : t.closedAt c) :
    shift c d t = t := by
  induction t generalizing c with
  | bvar i =>
      change i < c at h
      simp [shift, h]
  | fvar _ => rfl
  | lam b ih => simp [shift, ih h]
  | app e₁ e₂ ih₁ ih₂ => simp [shift, ih₁ h.1, ih₂ h.2]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [shift, ih₁ h.1, ih₂ h.2]

/-- Shifting a locally closed term (`closedAt 0`) at any cutoff is the identity. -/
theorem shift_of_closedAt_zero {t : CBNExpr} {c d : Nat} (h : t.closedAt 0) :
    shift c d t = t :=
  shift_closedAt (h.mono (Nat.zero_le c))

/-- Shifting preserves `closedAt` with shifted depth. -/
theorem shift_preserves_closedAt {t : CBNExpr} {c d k : Nat} (h : t.closedAt k) :
    (shift c d t).closedAt (k + d) := by
  induction t generalizing c k with
  | bvar i =>
      by_cases hic : i < c
      · simp only [shift, hic, ↓reduceIte, CBNExpr.closedAt]
        exact Nat.lt_of_lt_of_le h (Nat.le_add_right k d)
      · simp only [shift, hic, ↓reduceIte, CBNExpr.closedAt]
        exact Nat.add_lt_add_right h d
  | fvar _ => trivial
  | lam b ih =>
      have := ih h (c := c + 1)
      have heq : k + 1 + d = k + d + 1 := by omega
      rw [heq] at this
      exact this
  | app e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Commutation of two shifts with `c₁ ≤ c₂`. -/
theorem shift_shift (t : CBNExpr) {c₁ c₂ d₁ d₂ : Nat} (h : c₁ ≤ c₂) :
    shift c₁ d₁ (shift c₂ d₂ t) = shift (c₂ + d₁) d₂ (shift c₁ d₁ t) := by
  induction t generalizing c₁ c₂ with
  | bvar i =>
      simp only [shift]
      by_cases h1 : i < c₁
      · have h2 : i < c₂ := Nat.lt_of_lt_of_le h1 h
        have h3 : i < c₂ + d₁ := by omega
        simp [h1, h2, h3, shift]
      · by_cases h2 : i < c₂
        · have h3 : i + d₁ < c₂ + d₁ := by omega
          simp [h1, h2, h3, shift]
        · have h3 : ¬ i + d₁ < c₂ + d₁ := by omega
          have h4 : ¬ i + d₂ < c₁ := by omega
          simp only [h1, h2, ↓reduceIte, shift, h3, h4]
          congr 1; omega
  | fvar _ => rfl
  | lam b ih =>
      simp only [shift]
      have h' : c₁ + 1 ≤ c₂ + 1 := Nat.add_le_add_right h 1
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      rw [ih h', heq]
  | app e₁ e₂ ih₁ ih₂ => simp [shift, ih₁ h, ih₂ h]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [shift, ih₁ h, ih₂ h]

/-- Substituting at index `k` into a `closedAt k` term leaves it unchanged. -/
theorem substBVar_closedAt {t s : CBNExpr} {k : Nat} (h : t.closedAt k) :
    substBVar k s t = t := by
  induction t generalizing k s with
  | bvar i =>
      change i < k at h
      simp [substBVar, h]
  | fvar _ => rfl
  | lam b ih => simp [substBVar, ih h]
  | app e₁ e₂ ih₁ ih₂ => simp [substBVar, ih₁ h.1, ih₂ h.2]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substBVar, ih₁ h.1, ih₂ h.2]

/-- Substituting at `k` after shifting by `1` at `k` cancels the shift. -/
theorem substBVar_shift_cancel (t s : CBNExpr) (k : Nat) :
    substBVar k s (shift k 1 t) = t := by
  induction t generalizing k s with
  | bvar i =>
      simp only [shift]
      by_cases h : i < k
      · simp [h, substBVar]
      · have h1 : ¬ i + 1 < k := by omega
        have h2 : ¬ i + 1 = k := by omega
        simp [h, substBVar, h1, h2]
  | fvar _ => rfl
  | lam b ih => simp [shift, substBVar, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [shift, substBVar, ih₁, ih₂]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [shift, substBVar, ih₁, ih₂]

/-- `substBVar j` preserves `closedAt` (decrementing binder depth from `k + 1` to `k`) for any `j ≤ k`. -/
theorem substBVar_preserves_closedAt {t s : CBNExpr} {j k : Nat}
    (ht : t.closedAt (k + 1)) (hs : s.closedAt k) (hjk : j ≤ k) :
    (substBVar j s t).closedAt k := by
  induction t generalizing j k s with
  | bvar i =>
      simp only [substBVar]
      by_cases h1 : i < j
      · simp only [h1, ↓reduceIte, CBNExpr.closedAt]
        exact Nat.lt_of_lt_of_le h1 hjk
      · by_cases h2 : i = j
        · subst h2
          simp only [Nat.lt_irrefl, ↓reduceIte]
          exact hs
        · simp only [h1, h2, ↓reduceIte, CBNExpr.closedAt]
          change i < k + 1 at ht
          omega
  | fvar _ => trivial
  | lam b ih =>
      exact ih ht (shift_preserves_closedAt hs) (Nat.add_le_add_right hjk 1)
  | app e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ ht.1 hs hjk, ih₂ ht.2 hs hjk⟩
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ ht.1 hs hjk, ih₂ ht.2 hs hjk⟩

/-- Shifting distributes over `substBVar` when `c ≤ k`. -/
theorem shift_substBVar_ge (t s : CBNExpr) {c d k : Nat} (h : c ≤ k) :
    shift c d (substBVar k s t) = substBVar (k + d) (shift c d s) (shift c d t) := by
  induction t generalizing c k s with
  | bvar i =>
      simp only [substBVar, shift]
      by_cases hic : i < c
      · have hik : i < k := Nat.lt_of_lt_of_le hic h
        have hikd : i < k + d := by omega
        simp [hic, hik, hikd, shift, substBVar]
      · by_cases hik : i < k
        · have hikd : i + d < k + d := by omega
          simp [hic, hik, hikd, shift, substBVar]
        · by_cases heq : i = k
          · subst heq
            have h1 : ¬ i + d < i + d := Nat.lt_irrefl _
            simp [hic, h1, substBVar]
          · have h1 : ¬ i + d < k + d := by omega
            have h2 : ¬ i + d = k + d := by omega
            have h3 : ¬ i - 1 < c := by omega
            simp only [hic, hik, heq, ↓reduceIte, shift, substBVar, h1, h2, h3]
            congr 1; omega
  | fvar _ => rfl
  | lam b ih =>
      simp only [shift, substBVar]
      have h' : c + 1 ≤ k + 1 := Nat.add_le_add_right h 1
      have heq : k + 1 + d = k + d + 1 := by omega
      rw [ih (shift 0 1 s) h', heq, shift_shift s (Nat.zero_le c)]
  | app e₁ e₂ ih₁ ih₂ => simp [shift, substBVar, ih₁ s h, ih₂ s h]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [shift, substBVar, ih₁ s h, ih₂ s h]

/-- Standard de Bruijn substitution commutation lemma (`j ≤ k`). -/
theorem substBVar_substBVar (t u s : CBNExpr) {j k : Nat} (h : j ≤ k) :
    substBVar k s (substBVar j u t) =
      substBVar j (substBVar k s u) (substBVar (k + 1) (shift j 1 s) t) := by
  induction t generalizing j k u s with
  | bvar i =>
      simp only [substBVar]
      by_cases hij : i < j
      · have hik1 : i < k + 1 := by omega
        have hik : i < k := by omega
        simp [hij, hik, hik1, substBVar]
      · by_cases heqj : i = j
        · subst heqj
          have hik1 : i < k + 1 := by omega
          simp [hij, hik1, substBVar]
        · by_cases hik1 : i < k + 1
          · have hsubk : i - 1 < k := by omega
            simp [hij, heqj, hik1, hsubk, substBVar]
          · by_cases heqk1 : i = k + 1
            · subst heqk1
              have hsubeq : k + 1 - 1 = k := by omega
              simp only [hij, heqj, hik1, ↓reduceIte, substBVar, hsubeq, Nat.lt_irrefl]
              exact (substBVar_shift_cancel s (substBVar k s u) j).symm
            · have h1 : ¬ i - 1 < k := by omega
              have h2 : ¬ i - 1 = k := by omega
              have h3 : ¬ i - 1 < j := by omega
              have h4 : ¬ i - 1 = j := by omega
              simp only [hij, heqj, hik1, heqk1, ↓reduceIte, substBVar, h1, h2, h3, h4]
  | fvar _ => rfl
  | lam b ih =>
      simp only [substBVar]
      have h' : j + 1 ≤ k + 1 := Nat.add_le_add_right h 1
      rw [ih (shift 0 1 u) (shift 0 1 s) h',
          ← shift_substBVar_ge u s (Nat.zero_le k),
          ← shift_shift s (Nat.zero_le j)]
  | app e₁ e₂ ih₁ ih₂ => simp [substBVar, ih₁ u s h, ih₂ u s h]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substBVar, ih₁ u s h, ih₂ u s h]

/-- `substFVar` commutes with `shift` when the substituted term `s` is locally closed. -/
theorem shift_substFVar {x : Var} {s : CBNExpr} (hs : s.closedAt 0) (c d : Nat) (t : CBNExpr) :
    shift c d (substFVar x s t) = substFVar x s (shift c d t) := by
  induction t generalizing c with
  | bvar i => by_cases h : i < c <;> simp [shift, substFVar, h]
  | fvar y =>
      by_cases h : y = x
      · subst h; simp [substFVar, shift, shift_of_closedAt_zero hs]
      · simp [substFVar, h, shift]
  | lam b ih => simp [shift, substFVar, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [shift, substFVar, ih₁, ih₂]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [shift, substFVar, ih₁, ih₂]

/-- `substFVar` commutes with `substBVar` when the substituted term `s` is locally closed. -/
theorem substFVar_substBVar {x : Var} {s : CBNExpr} (hs : s.closedAt 0)
    (k : Nat) (u t : CBNExpr) :
    substFVar x s (substBVar k u t) = substBVar k (substFVar x s u) (substFVar x s t) := by
  induction t generalizing k u with
  | bvar i =>
      by_cases h1 : i < k
      · simp [substBVar, substFVar, h1]
      · by_cases h2 : i = k <;> simp [substBVar, substFVar, h1, h2]
  | fvar y =>
      by_cases h : y = x
      · subst h
        simp only [substBVar, substFVar, ↓reduceIte]
        exact (substBVar_closedAt (hs.mono (Nat.zero_le k))).symm
      · simp [substBVar, substFVar, h]
  | lam b ih =>
      simp only [substBVar, substFVar]
      rw [ih (k + 1) (shift 0 1 u), shift_substFVar hs]
  | app e₁ e₂ ih₁ ih₂ => simp [substBVar, substFVar, ih₁, ih₂]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substBVar, substFVar, ih₁, ih₂]

/-- `substFVar x s` is the identity when `x ∉ t.fvars`. -/
theorem substFVar_of_not_mem {x : Var} {s t : CBNExpr} (h : x ∉ t.fvars) :
    substFVar x s t = t := by
  induction t with
  | bvar _ => rfl
  | fvar y =>
      simp only [CBNExpr.fvars, List.mem_singleton] at h
      have hne : y ≠ x := fun hyx => h hyx.symm
      simp [substFVar, hne]
  | lam b ih => simp [substFVar, ih h]
  | app e₁ e₂ ih₁ ih₂ =>
      simp only [CBNExpr.fvars, List.mem_append, not_or] at h
      simp [substFVar, ih₁ h.1, ih₂ h.2]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [CBNExpr.fvars, List.mem_append, not_or] at h
      simp [substFVar, ih₁ h.1, ih₂ h.2]

/-- Free-variable containment under `substBVar`. -/
theorem mem_fvars_substBVar_subset {k : Nat} {s t : CBNExpr} {v : Var}
    (hv : v ∈ (substBVar k s t).fvars) : v ∈ s.fvars ∨ v ∈ t.fvars := by
  have hsh : ∀ c d u, (shift c d u).fvars = u.fvars := by
    intro c d u
    induction u generalizing c with
    | bvar i => by_cases h : i < c <;> simp [shift, h, CBNExpr.fvars]
    | fvar _ => rfl
    | lam b ih => exact ih (c + 1)
    | app e₁ e₂ ih₁ ih₂ => simp [shift, CBNExpr.fvars, ih₁, ih₂]
    | natLit _ => rfl
    | add e₁ e₂ ih₁ ih₂ => simp [shift, CBNExpr.fvars, ih₁, ih₂]
  induction t generalizing k s with
  | bvar i =>
      simp only [substBVar] at hv
      by_cases h1 : i < k
      · simp [h1, CBNExpr.fvars] at hv
      · by_cases h2 : i = k
        · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte] at hv; exact Or.inl hv
        · simp [h1, h2, CBNExpr.fvars] at hv
  | fvar y => exact Or.inr hv
  | lam b ih =>
      rcases ih hv with hs | hb
      · rw [hsh] at hs; exact Or.inl hs
      · exact Or.inr hb
  | app e₁ e₂ ih₁ ih₂ =>
      simp only [substBVar, CBNExpr.fvars, List.mem_append] at hv ⊢
      rcases hv with h1 | h2
      · rcases ih₁ h1 with hs | he1
        · exact Or.inl hs
        · exact Or.inr (Or.inl he1)
      · rcases ih₂ h2 with hs | he2
        · exact Or.inl hs
        · exact Or.inr (Or.inr he2)
  | natLit _ => simp [substBVar, CBNExpr.fvars] at hv
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [substBVar, CBNExpr.fvars, List.mem_append] at hv ⊢
      rcases hv with h1 | h2
      · rcases ih₁ h1 with hs | he1
        · exact Or.inl hs
        · exact Or.inr (Or.inl he1)
      · rcases ih₂ h2 with hs | he2
        · exact Or.inl hs
        · exact Or.inr (Or.inr he2)

/-! ## Big-Step Call-by-Name (`CBNEvalCost`, `CBNEval`) and Weak-Head Reduction (`WHStep`) -/

/-- Big-step call-by-name evaluation on `CBNExpr` tracking exact derivation steps `c`. -/
inductive CBNEvalCost : CBNExpr → CBNExpr → Nat → Prop
  | lam (b : CBNExpr) : CBNEvalCost (.lam b) (.lam b) 1
  | lit (n : Nat) : CBNEvalCost (.natLit n) (.natLit n) 1
  | add {e₁ e₂ : CBNExpr} {n₁ n₂ c₁ c₂ : Nat} :
      CBNEvalCost e₁ (.natLit n₁) c₁ →
      CBNEvalCost e₂ (.natLit n₂) c₂ →
      CBNEvalCost (.add e₁ e₂) (.natLit (n₁ + n₂)) (1 + c₁ + c₂)
  | app {e₁ e₂ b v : CBNExpr} {c₁ c₂ : Nat} :
      CBNEvalCost e₁ (.lam b) c₁ →
      CBNEvalCost (substBVar 0 e₂ b) v c₂ →
      CBNEvalCost (.app e₁ e₂) v (1 + c₁ + c₂)

/-- Uncosted big-step call-by-name evaluation judgment. -/
def CBNEval (e v : CBNExpr) : Prop :=
  ∃ c, CBNEvalCost e v c

/-- Single-step weak-head call-by-name reduction on `CBNExpr`. -/
inductive WHStep : CBNExpr → CBNExpr → Prop
  | beta (b a : CBNExpr) : WHStep (.app (.lam b) a) (substBVar 0 a b)
  | appL {f f' : CBNExpr} (a : CBNExpr) : WHStep f f' → WHStep (.app f a) (.app f' a)
  | add (m n : Nat) : WHStep (.add (.natLit m) (.natLit n)) (.natLit (m + n))
  | addL {a a' : CBNExpr} (b : CBNExpr) : WHStep a a' → WHStep (.add a b) (.add a' b)
  | addR (m : Nat) {b b' : CBNExpr} : WHStep b b' → WHStep (.add (.natLit m) b) (.add (.natLit m) b')

/-- Exact `n`-step weak-head call-by-name reduction sequence. -/
inductive WHStepN : Nat → CBNExpr → CBNExpr → Prop
  | zero (t : CBNExpr) : WHStepN 0 t t
  | succ {n : Nat} {t₁ t₂ t₃ : CBNExpr} :
      WHStep t₁ t₂ → WHStepN n t₂ t₃ → WHStepN (n + 1) t₁ t₃

/-- Every result of `CBNEvalCost` is a CBN value. -/
theorem cbnEvalCost_isVal {e v : CBNExpr} {c : Nat} (h : CBNEvalCost e v c) :
    v.isVal = true := by
  induction h with
  | lam => rfl
  | lit => rfl
  | add => rfl
  | app _ _ _ ih₂ => exact ih₂

/-- Every CBN value has no outgoing `WHStep`. -/
theorem whStep_not_of_isVal {v t : CBNExpr} (hv : v.isVal = true) (h : WHStep v t) : False := by
  cases v <;> simp [CBNExpr.isVal] at hv <;> cases h

/-- Exact determinism of single-step weak-head CBN reduction. -/
theorem whStep_det {t u₁ u₂ : CBNExpr} (h₁ : WHStep t u₁) (h₂ : WHStep t u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | beta b a =>
      cases h₂ with
      | beta => rfl
      | appL _ h => cases h
  | appL a hf ih =>
      cases h₂ with
      | beta => cases hf
      | appL _ hf' => exact congrArg (·.app a) (ih hf')
  | add m n =>
      cases h₂ with
      | add => rfl
      | addL _ h => cases h
      | addR _ h => cases h
  | addL b ha ih =>
      cases h₂ with
      | add => cases ha
      | addL _ ha' => exact congrArg (·.add b) (ih ha')
      | addR _ _ => cases ha
  | addR m hb ih =>
      cases h₂ with
      | add => cases hb
      | addL _ h => cases h
      | addR _ hb' => exact congrArg (CBNExpr.add (.natLit m)) (ih hb')

/-- Transitivity (concatenation) of `WHStepN`. -/
theorem whStepN_trans {n₁ n₂ : Nat} {t₁ t₂ t₃ : CBNExpr}
    (h₁ : WHStepN n₁ t₁ t₂) (h₂ : WHStepN n₂ t₂ t₃) : WHStepN (n₁ + n₂) t₁ t₃ := by
  induction h₁ with
  | zero => simp [h₂]
  | @succ n₀ _ _ _ hstep _ ih =>
      have heq : n₀ + 1 + n₂ = (n₀ + n₂) + 1 := by omega
      rw [heq]
      exact .succ hstep (ih h₂)

/-- Lifting `WHStepN` into the function position of `app`. -/
theorem whStepN_appL {n : Nat} {f f' : CBNExpr} (a : CBNExpr) (h : WHStepN n f f') :
    WHStepN n (.app f a) (.app f' a) := by
  induction h with
  | zero => exact .zero _
  | succ hs _ ih => exact .succ (.appL a hs) ih

/-- Lifting `WHStepN` into the left operand of `add`. -/
theorem whStepN_addL {n : Nat} {a a' : CBNExpr} (b : CBNExpr) (h : WHStepN n a a') :
    WHStepN n (.add a b) (.add a' b) := by
  induction h with
  | zero => exact .zero _
  | succ hs _ ih => exact .succ (.addL b hs) ih

/-- Lifting `WHStepN` into the right operand of `add (natLit m)`. -/
theorem whStepN_addR (m : Nat) {n : Nat} {b b' : CBNExpr} (h : WHStepN n b b') :
    WHStepN n (.add (.natLit m) b) (.add (.natLit m) b') := by
  induction h with
  | zero => exact .zero _
  | succ hs _ ih => exact .succ (.addR m hs) ih

/-- Determinism of `WHStepN` terminating at CBN values (unique value and unique step count). -/
theorem whStepN_val_det {n₁ n₂ : Nat} {t v₁ v₂ : CBNExpr}
    (h₁ : WHStepN n₁ t v₁) (hv₁ : v₁.isVal = true)
    (h₂ : WHStepN n₂ t v₂) (hv₂ : v₂.isVal = true) :
    n₁ = n₂ ∧ v₁ = v₂ := by
  induction h₁ generalizing n₂ with
  | zero t =>
      cases h₂ with
      | zero => exact ⟨rfl, rfl⟩
      | succ hs _ => exact False.elim (whStep_not_of_isVal hv₁ hs)
  | succ hs₁ _ ih =>
      cases h₂ with
      | zero => exact False.elim (whStep_not_of_isVal hv₂ hs₁)
      | succ hs₂ h₂' =>
          have heq := whStep_det hs₁ hs₂
          subst heq
          obtain ⟨rfl, rfl⟩ := ih hv₁ h₂'
          exact ⟨rfl, rfl⟩

/-- Prepending a single `WHStep` preserves `CBNEval`. -/
theorem whStep_cbnEval_prepend {t₁ t₂ v : CBNExpr} (hs : WHStep t₁ t₂) (he : CBNEval t₂ v) :
    CBNEval t₁ v := by
  induction hs generalizing v with
  | beta b a =>
      rcases he with ⟨c, hc⟩
      exact ⟨1 + 1 + c, .app (.lam b) hc⟩
  | appL a hf ih =>
      rcases he with ⟨c, hc⟩
      cases hc with
      | app hc₁ hc₂ =>
          obtain ⟨c₁', hc₁'⟩ := ih ⟨_, hc₁⟩
          exact ⟨1 + c₁' + _, .app hc₁' hc₂⟩
  | add m n =>
      rcases he with ⟨c, hc⟩
      cases hc
      exact ⟨1 + 1 + 1, .add (.lit m) (.lit n)⟩
  | addL b ha ih =>
      rcases he with ⟨c, hc⟩
      cases hc with
      | add hc₁ hc₂ =>
          obtain ⟨c₁', hc₁'⟩ := ih ⟨_, hc₁⟩
          exact ⟨1 + c₁' + _, .add hc₁' hc₂⟩
  | addR m hb ih =>
      rcases he with ⟨c, hc⟩
      cases hc with
      | add hc₁ hc₂ =>
          cases hc₁
          obtain ⟨c₂', hc₂'⟩ := ih ⟨_, hc₂⟩
          exact ⟨1 + 1 + c₂', .add (.lit m) hc₂'⟩

/-- Big-step `CBNEval` implies finite weak-head reduction `WHStepN` to the same value. -/
theorem cbnEval_to_whStepN {e v : CBNExpr} (h : CBNEval e v) :
    ∃ n, WHStepN n e v ∧ v.isVal = true := by
  rcases h with ⟨c, hc⟩
  induction hc with
  | lam b => exact ⟨0, .zero _, rfl⟩
  | lit n => exact ⟨0, .zero _, rfl⟩
  | @add e₁ e₂ n₁ n₂ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁, _⟩ := ih₁
      obtain ⟨k₂, hk₂, _⟩ := ih₂
      refine ⟨k₁ + (k₂ + 1), ?_, rfl⟩
      exact whStepN_trans (whStepN_addL e₂ hk₁)
        (whStepN_trans (whStepN_addR n₁ hk₂) (.succ (.add n₁ n₂) (.zero _)))
  | @app e₁ e₂ b v _ _ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁, _⟩ := ih₁
      obtain ⟨k₂, hk₂, hv⟩ := ih₂
      refine ⟨k₁ + (k₂ + 1), ?_, hv⟩
      exact whStepN_trans (whStepN_appL e₂ hk₁) (.succ (.beta b e₂) hk₂)

/-- Finite weak-head reduction `WHStepN` to a value implies big-step `CBNEval`. -/
theorem whStepN_to_cbnEval {n : Nat} {e v : CBNExpr}
    (h : WHStepN n e v) (hv : v.isVal = true) : CBNEval e v := by
  induction h with
  | zero t =>
      cases t <;> simp [CBNExpr.isVal] at hv
      · exact ⟨1, .lam _⟩
      · exact ⟨1, .lit _⟩
  | succ hs _ ih => exact whStep_cbnEval_prepend hs (ih hv)

/-- **Exact Big-Step / Small-Step Equivalence for Call-by-Name:**
`CBNEval e v` holds iff `e` weak-head reduces in finitely many steps to value `v`. -/
theorem cbnEval_iff_whStepN (e v : CBNExpr) :
    CBNEval e v ↔ ∃ n, WHStepN n e v ∧ v.isVal = true :=
  ⟨cbnEval_to_whStepN, fun ⟨_, h, hv⟩ => whStepN_to_cbnEval h hv⟩

/-- Determinism of big-step `CBNEvalCost`. -/
theorem cbnEvalCost_det {e v₁ v₂ : CBNExpr} {c₁ c₂ : Nat}
    (h₁ : CBNEvalCost e v₁ c₁) (h₂ : CBNEvalCost e v₂ c₂) :
    v₁ = v₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing v₂ c₂ with
  | lam => cases h₂; exact ⟨rfl, rfl⟩
  | lit => cases h₂; exact ⟨rfl, rfl⟩
  | add _ _ ih₁ ih₂ =>
      cases h₂ with
      | add ha hb =>
          obtain ⟨hva, rfl⟩ := ih₁ ha
          injection hva with hn₁; subst hn₁
          obtain ⟨hvb, rfl⟩ := ih₂ hb
          injection hvb with hn₂; subst hn₂
          exact ⟨rfl, rfl⟩
  | app _ _ ih₁ ih₂ =>
      cases h₂ with
      | app ha hb =>
          obtain ⟨hva, rfl⟩ := ih₁ ha
          injection hva with hbody; subst hbody
          obtain ⟨rfl, rfl⟩ := ih₂ hb
          exact ⟨rfl, rfl⟩

/-- Determinism of `CBNEval`. -/
theorem cbnEval_det {e v₁ v₂ : CBNExpr} (h₁ : CBNEval e v₁) (h₂ : CBNEval e v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨_, hc₁⟩
  rcases h₂ with ⟨_, hc₂⟩
  exact (cbnEvalCost_det hc₁ hc₂).1

/-- Inversion of `WHStepN` on an `add` expression terminating at a value. -/
theorem whStepN_add_inv {n : Nat} {a b v : CBNExpr}
    (h : WHStepN n (.add a b) v) (hv : v.isVal = true) :
    ∃ n₁ n₂ m₁ m₂, n = n₁ + n₂ + 1 ∧
      WHStepN n₁ a (.natLit m₁) ∧ WHStepN n₂ b (.natLit m₂) ∧ v = .natLit (m₁ + m₂) := by
  have he : CBNEval (.add a b) v := whStepN_to_cbnEval h hv
  rcases he with ⟨_, hc⟩
  cases hc with
  | @add _ _ m₁ m₂ _ _ h₁ h₂ =>
      obtain ⟨n₁, hn₁, _⟩ := cbnEval_to_whStepN ⟨_, h₁⟩
      obtain ⟨n₂, hn₂, _⟩ := cbnEval_to_whStepN ⟨_, h₂⟩
      have htot : WHStepN (n₁ + (n₂ + 1)) (.add a b) (.natLit (m₁ + m₂)) :=
        whStepN_trans (whStepN_addL b hn₁)
          (whStepN_trans (whStepN_addR m₁ hn₂) (.succ (.add m₁ m₂) (.zero _)))
      obtain ⟨heqn, _⟩ := whStepN_val_det h hv htot rfl
      exact ⟨n₁, n₂, m₁, m₂, by omega, hn₁, hn₂, rfl⟩

/-- Inversion of `WHStepN` on an `app` expression terminating at a value. -/
theorem whStepN_app_inv {n : Nat} {f a v : CBNExpr}
    (h : WHStepN n (.app f a) v) (hv : v.isVal = true) :
    ∃ n₁ n₂ b, n = n₁ + 1 + n₂ ∧
      WHStepN n₁ f (.lam b) ∧ WHStepN n₂ (substBVar 0 a b) v := by
  have he : CBNEval (.app f a) v := whStepN_to_cbnEval h hv
  rcases he with ⟨_, hc⟩
  cases hc with
  | @app _ _ b _ _ _ h₁ h₂ =>
      obtain ⟨n₁, hn₁, _⟩ := cbnEval_to_whStepN ⟨_, h₁⟩
      obtain ⟨n₂, hn₂, _⟩ := cbnEval_to_whStepN ⟨_, h₂⟩
      have htot : WHStepN (n₁ + (n₂ + 1)) (.app f a) v :=
        whStepN_trans (whStepN_appL a hn₁) (.succ (.beta b a) hn₂)
      obtain ⟨heqn, _⟩ := whStepN_val_det h hv htot hv
      exact ⟨n₁, n₂, b, by omega, hn₁, hn₂⟩

/-- `WHStep` is closed under `shift`. -/
theorem whStep_shift (c d : Nat) {t₁ t₂ : CBNExpr} (h : WHStep t₁ t₂) :
    WHStep (shift c d t₁) (shift c d t₂) := by
  induction h generalizing c with
  | beta b a =>
      simp only [shift]
      have heq := shift_substBVar_ge b a (c := c) (d := d) (k := 0)
      -- Wait: `c` can be `> 0`, use `shift_substBVar_le` when `0 ≤ c`!
      have hcomm : shift c d (substBVar 0 a b) = substBVar 0 (shift c d a) (shift (c + 1) d b) := by
        clear heq
        suffices ∀ k (u t : CBNExpr), k ≤ c →
            shift c d (substBVar k u t) = substBVar k (shift c d u) (shift (c + 1) d t) from
          this 0 a b (Nat.zero_le c)
        intro k u t
        induction t generalizing c k u with
        | bvar i =>
            intro hkc
            simp only [substBVar, shift]
            by_cases hik : i < k
            · have hic : i < c := Nat.lt_of_lt_of_le hik hkc
              have hic1 : i < c + 1 := by omega
              simp [hik, hic, hic1, shift, substBVar]
            · by_cases heq : i = k
              · subst heq
                have hic1 : i < c + 1 := by omega
                simp [hik, hic1, substBVar]
              · by_cases hic1 : i < c + 1
                · have hsub : i - 1 < c := by omega
                  simp [hik, heq, hic1, hsub, shift, substBVar]
                · have hsub : ¬ i - 1 < c := by omega
                  have h1 : ¬ i + d < k := by omega
                  have h2 : ¬ i + d = k := by omega
                  simp only [hik, heq, hic1, ↓reduceIte, shift, substBVar, hsub, h1, h2]
                  congr 1; omega
        | fvar _ => intro _; rfl
        | lam b' ih =>
            intro hkc
            simp only [shift, substBVar]
            rw [ih (c + 1) (k + 1) (shift 0 1 u) (Nat.add_le_add_right hkc 1),
                shift_shift u (Nat.zero_le c)]
        | app e₁ e₂ ih₁ ih₂ =>
            intro hkc; simp [shift, substBVar, ih₁ c k u hkc, ih₂ c k u hkc]
        | natLit _ => intro _; rfl
        | add e₁ e₂ ih₁ ih₂ =>
            intro hkc; simp [shift, substBVar, ih₁ c k u hkc, ih₂ c k u hkc]
      rw [hcomm]
      exact .beta _ _
  | appL a _ ih => exact .appL _ (ih c)
  | add m n => exact .add m n
  | addL b _ ih => exact .addL _ (ih c)
  | addR m _ ih => exact .addR m (ih c)

/-- `WHStep` is closed under `substBVar`. -/
theorem whStep_substBVar (k : Nat) (s : CBNExpr) {t₁ t₂ : CBNExpr} (h : WHStep t₁ t₂) :
    WHStep (substBVar k s t₁) (substBVar k s t₂) := by
  induction h generalizing k s with
  | beta b a =>
      simp only [substBVar]
      rw [substBVar_substBVar b a s (Nat.zero_le k)]
      exact .beta _ _
  | appL a _ ih => exact .appL _ (ih k s)
  | add m n => exact .add m n
  | addL b _ ih => exact .addL _ (ih k s)
  | addR m _ ih => exact .addR m (ih k s)

/-- `WHStep` is closed under locally closed `substFVar`. -/
theorem whStep_substFVar {x : Var} {s : CBNExpr} (hs : s.closedAt 0)
    {t₁ t₂ : CBNExpr} (h : WHStep t₁ t₂) :
    WHStep (substFVar x s t₁) (substFVar x s t₂) := by
  induction h with
  | beta b a =>
      simp only [substFVar]
      rw [substFVar_substBVar hs 0 a b]
      exact .beta _ _
  | appL a _ ih => exact .appL _ ih
  | add m n => exact .add m n
  | addL b _ ih => exact .addL _ ih
  | addR m _ ih => exact .addR m ih

/-! ## Parallel Weak-Head Refinement (`ParWH`, `ParWHStar`) & Bidirectional Simulation -/

/-- Parallel weak-head refinement relation capturing memoization updates inside arbitrary
subterms (including under lambdas and in unforced arguments). -/
inductive ParWH : CBNExpr → CBNExpr → Prop
  | bvar (i : Nat) : ParWH (.bvar i) (.bvar i)
  | fvar (x : Var) : ParWH (.fvar x) (.fvar x)
  | natLit (n : Nat) : ParWH (.natLit n) (.natLit n)
  | lam {b₁ b₂ : CBNExpr} : ParWH b₁ b₂ → ParWH (.lam b₁) (.lam b₂)
  | app {f₁ f₂ a₁ a₂ : CBNExpr} : ParWH f₁ f₂ → ParWH a₁ a₂ → ParWH (.app f₁ a₁) (.app f₂ a₂)
  | add {a₁ a₂ b₁ b₂ : CBNExpr} : ParWH a₁ a₂ → ParWH b₁ b₂ → ParWH (.add a₁ b₁) (.add a₂ b₂)
  | wh {t₁ t₂ t₃ : CBNExpr} : WHStep t₁ t₂ → ParWH t₂ t₃ → ParWH t₁ t₃

/-- Reflexive-transitive closure of `ParWH`. -/
abbrev ParWHStar : CBNExpr → CBNExpr → Prop :=
  Relation.ReflTransGen ParWH

/-- Reflexivity of `ParWH`. -/
theorem parWH_refl (t : CBNExpr) : ParWH t t := by
  induction t with
  | bvar i => exact .bvar i
  | fvar x => exact .fvar x
  | lam b ih => exact .lam ih
  | app f a ihf iha => exact .app ihf iha
  | natLit n => exact .natLit n
  | add a b iha ihb => exact .add iha ihb

/-- Every `WHStepN` sequence induces a `ParWH` refinement. -/
theorem parWH_of_whStepN {n : Nat} {t₁ t₂ : CBNExpr} (h : WHStepN n t₁ t₂) : ParWH t₁ t₂ := by
  induction h with
  | zero t => exact parWH_refl t
  | succ hs _ ih => exact .wh hs ih

/-- Every `CBNEval` derivation induces `ParWHStar`. -/
theorem parWHStar_of_cbnEval {e v : CBNExpr} (h : CBNEval e v) : ParWHStar e v := by
  obtain ⟨_, hn, _⟩ := cbnEval_to_whStepN h
  exact Relation.ReflTransGen.single (parWH_of_whStepN hn)

/-- `ParWH` is closed under `shift`. -/
theorem parWH_shift (c d : Nat) {t₁ t₂ : CBNExpr} (h : ParWH t₁ t₂) :
    ParWH (shift c d t₁) (shift c d t₂) := by
  induction h generalizing c with
  | bvar i => by_cases h : i < c <;> simp [shift, h] <;> exact .bvar _
  | fvar x => exact .fvar x
  | natLit n => exact .natLit n
  | lam _ ih => exact .lam (ih (c + 1))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ c) (ih₂ c)
  | add _ _ ih₁ ih₂ => exact .add (ih₁ c) (ih₂ c)
  | wh hs _ ih => exact .wh (whStep_shift c d hs) (ih c)

/-- `ParWH` is closed under simultaneous `substBVar`. -/
theorem parWH_substBVar {k : Nat} {s₁ s₂ t₁ t₂ : CBNExpr}
    (hs : ParWH s₁ s₂) (ht : ParWH t₁ t₂) :
    ParWH (substBVar k s₁ t₁) (substBVar k s₂ t₂) := by
  induction ht generalizing k s₁ s₂ with
  | bvar i =>
      simp only [substBVar]
      by_cases h1 : i < k
      · simp [h1]; exact .bvar i
      · by_cases h2 : i = k
        · subst h2; simp; exact hs
        · simp [h1, h2]; exact .bvar (i - 1)
  | fvar x => exact .fvar x
  | natLit n => exact .natLit n
  | lam _ ih => exact .lam (ih (parWH_shift 0 1 hs))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hs) (ih₂ hs)
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hs) (ih₂ hs)
  | wh hstep _ ih => exact .wh (whStep_substBVar k s₁ hstep) (ih hs)

/-- `ParWH` is closed under simultaneous locally closed `substFVar`. -/
theorem parWH_substFVar {x : Var} {s₁ s₂ t₁ t₂ : CBNExpr}
    (hs₁ : s₁.closedAt 0) (hs : ParWH s₁ s₂) (ht : ParWH t₁ t₂) :
    ParWH (substFVar x s₁ t₁) (substFVar x s₂ t₂) := by
  induction ht with
  | bvar i => exact .bvar i
  | fvar y =>
      by_cases h : y = x
      · subst h; simp [substFVar]; exact hs
      · simp [substFVar, h]; exact .fvar y
  | natLit n => exact .natLit n
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | wh hstep _ ih => exact .wh (whStep_substFVar hs₁ hstep) ih

/-- Congruence of `ParWHStar` under `lam`. -/
theorem parWHStar_lam {b₁ b₂ : CBNExpr} (h : ParWHStar b₁ b₂) :
    ParWHStar (.lam b₁) (.lam b₂) :=
  h.lift CBNExpr.lam (fun _ _ hp => .lam hp)

/-- Congruence of `ParWHStar` under `app`. -/
theorem parWHStar_app {f₁ f₂ a₁ a₂ : CBNExpr} (hf : ParWHStar f₁ f₂) (ha : ParWHStar a₁ a₂) :
    ParWHStar (.app f₁ a₁) (.app f₂ a₂) :=
  (hf.lift (fun f => CBNExpr.app f a₁) (fun _ _ hp => ParWH.app hp (parWH_refl a₁))).trans
    (ha.lift (fun a => CBNExpr.app f₂ a) (fun _ _ hp => ParWH.app (parWH_refl f₂) hp))

/-- Congruence of `ParWHStar` under `add`. -/
theorem parWHStar_add {a₁ a₂ b₁ b₂ : CBNExpr} (ha : ParWHStar a₁ a₂) (hb : ParWHStar b₁ b₂) :
    ParWHStar (.add a₁ b₁) (.add a₂ b₂) :=
  (ha.lift (fun a => CBNExpr.add a b₁) (fun _ _ hp => ParWH.add hp (parWH_refl b₁))).trans
    (hb.lift (fun b => CBNExpr.add a₂ b) (fun _ _ hp => ParWH.add (parWH_refl a₂) hp))

/-- Closure of `ParWHStar` under simultaneous `substBVar`. -/
theorem parWHStar_substBVar {k : Nat} {s₁ s₂ t₁ t₂ : CBNExpr}
    (hs : ParWHStar s₁ s₂) (ht : ParWHStar t₁ t₂) :
    ParWHStar (substBVar k s₁ t₁) (substBVar k s₂ t₂) :=
  (hs.lift (fun s => substBVar k s t₁) (fun _ _ hp => parWH_substBVar hp (parWH_refl t₁))).trans
    (ht.lift (fun t => substBVar k s₂ t) (fun _ _ hp => parWH_substBVar (parWH_refl s₂) hp))

/-- `WHStep` preserves `closedAt k`. -/
theorem whStep_preserves_closedAt {k : Nat} {t₁ t₂ : CBNExpr}
    (ht : t₁.closedAt k) (h : WHStep t₁ t₂) : t₂.closedAt k := by
  induction h generalizing k with
  | beta b a => exact substBVar_preserves_closedAt ht.1 ht.2 (Nat.zero_le k)
  | appL a _ ih => exact ⟨ih ht.1, ht.2⟩
  | add _ _ => trivial
  | addL b _ ih => exact ⟨ih ht.1, ht.2⟩
  | addR _ _ ih => exact ⟨trivial, ih ht.2⟩

/-- `ParWH` preserves `closedAt k`. -/
theorem parWH_preserves_closedAt {k : Nat} {t₁ t₂ : CBNExpr}
    (ht : t₁.closedAt k) (h : ParWH t₁ t₂) : t₂.closedAt k := by
  induction h generalizing k with
  | bvar _ => exact ht
  | fvar _ => trivial
  | natLit _ => trivial
  | lam _ ih => exact ih ht
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | add _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | wh hs _ ih => exact ih (whStep_preserves_closedAt ht hs)

/-- `ParWHStar` preserves `closedAt k`. -/
theorem parWHStar_preserves_closedAt {k : Nat} {t₁ t₂ : CBNExpr}
    (ht : t₁.closedAt k) (h : ParWHStar t₁ t₂) : t₂.closedAt k := by
  induction h with
  | refl => exact ht
  | tail _ hp ih => exact parWH_preserves_closedAt ih hp

/-- Closure of `ParWHStar` under simultaneous locally closed `substFVar`. -/
theorem parWHStar_substFVar {x : Var} {s₁ s₂ t₁ t₂ : CBNExpr}
    (hs₁ : s₁.closedAt 0) (hs : ParWHStar s₁ s₂) (ht : ParWHStar t₁ t₂) :
    ParWHStar (substFVar x s₁ t₁) (substFVar x s₂ t₂) := by
  have h1 : ParWHStar (substFVar x s₁ t₁) (substFVar x s₂ t₁) := by
    induction hs with
    | refl => exact .refl
    | @tail b c hsb hbc ih =>
        have hb0 : b.closedAt 0 := parWHStar_preserves_closedAt hs₁ hsb
        exact Relation.ReflTransGen.trans ih (.single (parWH_substFVar hb0 hbc (parWH_refl t₁)))
  have hs₂ : s₂.closedAt 0 := parWHStar_preserves_closedAt hs₁ hs
  have h2 : ParWHStar (substFVar x s₂ t₁) (substFVar x s₂ t₂) :=
    ht.lift (substFVar x s₂) (fun _ _ hp => parWH_substFVar hs₂ (parWH_refl s₂) hp)
  exact h1.trans h2

/-- A `natLit` can only `ParWH`-refine to the exact same `natLit`. -/
theorem parWH_natLit_left {n : Nat} {t : CBNExpr} (h : ParWH (.natLit n) t) : t = .natLit n := by
  cases h with
  | natLit => rfl
  | wh hs _ => cases hs

/-- A `natLit` can only `ParWHStar`-refine to the exact same `natLit`. -/
theorem parWHStar_natLit_left {n : Nat} {t : CBNExpr} (h : ParWHStar (.natLit n) t) :
    t = .natLit n := by
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact parWH_natLit_left hp

/-- A `lam` can only `ParWH`-refine to a `lam` with `ParWH`-related body. -/
theorem parWH_lam_left {b₁ t : CBNExpr} (h : ParWH (.lam b₁) t) :
    ∃ b₂, t = .lam b₂ ∧ ParWH b₁ b₂ := by
  cases h with
  | lam hb => exact ⟨_, rfl, hb⟩
  | wh hs _ => cases hs

/-- A `lam` can only `ParWHStar`-refine to a `lam` with `ParWHStar`-related body. -/
theorem parWHStar_lam_left {b₁ t : CBNExpr} (h : ParWHStar (.lam b₁) t) :
    ∃ b₂, t = .lam b₂ ∧ ParWHStar b₁ b₂ := by
  induction h with
  | refl => exact ⟨b₁, rfl, .refl⟩
  | tail _ hp ih =>
      rcases ih with ⟨bm, rfl, hbm⟩
      rcases parWH_lam_left hp with ⟨b₂, rfl, hmb₂⟩
      exact ⟨b₂, rfl, hbm.tail hmb₂⟩

/-- A CBN value `v` that `ParWHStar`-refines to `natLit n` must equal `natLit n`. -/
theorem parWHStar_val_natLit_right {v : CBNExpr} {n : Nat}
    (hv : v.isVal = true) (h : ParWHStar v (.natLit n)) : v = .natLit n := by
  cases v <;> simp [CBNExpr.isVal] at hv
  · rcases parWHStar_lam_left h with ⟨_, heq, _⟩; cases heq
  · exact (parWHStar_natLit_left h).symm

/-- A CBN value `v` that `ParWHStar`-refines to `lam b₂` must be `lam b₁` with `ParWHStar b₁ b₂`. -/
theorem parWHStar_val_lam_right {v b₂ : CBNExpr}
    (hv : v.isVal = true) (h : ParWHStar v (.lam b₂)) :
    ∃ b₁, v = .lam b₁ ∧ ParWHStar b₁ b₂ := by
  cases v <;> simp [CBNExpr.isVal] at hv
  · rcases parWHStar_lam_left h with ⟨b', heq, hb⟩
    injection heq with hbb; subst hbb
    exact ⟨_, rfl, hb⟩
  · have := parWHStar_natLit_left h; cases this

/-- Single-step backward simulation: `ParWH t₁ t₂` and `CBNEval t₂ v₂` yield `CBNEval t₁ v₁`
with `ParWH v₁ v₂`. -/
theorem parWH_cbnEval_backward {t₁ t₂ v₂ : CBNExpr}
    (he : CBNEval t₂ v₂) (hp : ParWH t₁ t₂) :
    ∃ v₁, CBNEval t₁ v₁ ∧ ParWH v₁ v₂ := by
  rcases he with ⟨c, hc⟩
  induction hc generalizing t₁ with
  | lam b₂ =>
      generalize heq : CBNExpr.lam b₂ = u at hp
      induction hp with
      | lam hb =>
          injection heq with hbb; subst hbb
          exact ⟨.lam _, ⟨1, .lam _⟩, .lam hb⟩
      | wh hs _ ih =>
          obtain ⟨v₁, hv₁, hp₁⟩ := ih heq
          exact ⟨v₁, whStep_cbnEval_prepend hs hv₁, hp₁⟩
      | _ => cases heq
  | lit n =>
      generalize heq : CBNExpr.natLit n = u at hp
      induction hp with
      | natLit =>
          injection heq with hn; subst hn
          exact ⟨.natLit n, ⟨1, .lit n⟩, .natLit n⟩
      | wh hs _ ih =>
          obtain ⟨v₁, hv₁, hp₁⟩ := ih heq
          exact ⟨v₁, whStep_cbnEval_prepend hs hv₁, hp₁⟩
      | _ => cases heq
  | @add a₂ b₂ m n _ _ _ _ ih₁ ih₂ =>
      generalize heq : CBNExpr.add a₂ b₂ = u at hp
      induction hp with
      | add ha hb =>
          injection heq with hae hbe; subst hae; subst hbe
          obtain ⟨va, hva, hpa⟩ := ih₁ ha
          have hval_a : va.isVal = true := by rcases hva with ⟨_, hca⟩; exact cbnEvalCost_isVal hca
          have hva_eq : va = .natLit m :=
            parWHStar_val_natLit_right hval_a (.single hpa)
          subst hva_eq
          obtain ⟨vb, hvb, hpb⟩ := ih₂ hb
          have hval_b : vb.isVal = true := by rcases hvb with ⟨_, hcb⟩; exact cbnEvalCost_isVal hcb
          have hvb_eq : vb = .natLit n :=
            parWHStar_val_natLit_right hval_b (.single hpb)
          subst hvb_eq
          rcases hva with ⟨ca, hca⟩
          rcases hvb with ⟨cb, hcb⟩
          exact ⟨.natLit (m + n), ⟨1 + ca + cb, .add hca hcb⟩, .natLit _⟩
      | wh hs _ ih =>
          obtain ⟨v₁, hv₁, hp₁⟩ := ih heq
          exact ⟨v₁, whStep_cbnEval_prepend hs hv₁, hp₁⟩
      | _ => cases heq
  | @app f₂ a₂ b₂ v₂ _ _ _ _ ih₁ ih₂ =>
      generalize heq : CBNExpr.app f₂ a₂ = u at hp
      induction hp with
      | app hf ha =>
          injection heq with hfe hae; subst hfe; subst hae
          obtain ⟨vf, hvf, hpf⟩ := ih₁ hf
          have hval_f : vf.isVal = true := by rcases hvf with ⟨_, hcf⟩; exact cbnEvalCost_isVal hcf
          have ⟨b₁, hvf_eq, hpb⟩ : ∃ b₁, vf = .lam b₁ ∧ ParWH b₁ b₂ := by
            cases vf <;> simp [CBNExpr.isVal] at hval_f
            · rcases parWH_lam_left hpf with ⟨_, heq', hb⟩
              injection heq' with hbb; subst hbb; exact ⟨_, rfl, hb⟩
            · have := parWH_natLit_left hpf; cases this
          subst hvf_eq
          obtain ⟨v₁, hv₁, hp₁⟩ := ih₂ (parWH_substBVar ha hpb)
          rcases hvf with ⟨cf, hcf⟩
          rcases hv₁ with ⟨c₁, hc₁⟩
          exact ⟨v₁, ⟨1 + cf + c₁, .app hcf hc₁⟩, hp₁⟩
      | wh hs _ ih =>
          obtain ⟨v₁, hv₁, hp₁⟩ := ih heq
          exact ⟨v₁, whStep_cbnEval_prepend hs hv₁, hp₁⟩
      | _ => cases heq

/-- **Multi-Step Backward Simulation (`ParWHStar`):** If `ParWHStar t₁ t₂` and `CBNEval t₂ v₂`,
then there exists `v₁` with `CBNEval t₁ v₁` and `ParWHStar v₁ v₂`. -/
theorem parWHStar_cbnEval_backward {t₁ t₂ v₂ : CBNExpr}
    (hp : ParWHStar t₁ t₂) (he : CBNEval t₂ v₂) :
    ∃ v₁, CBNEval t₁ v₁ ∧ ParWHStar v₁ v₂ := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨v₂, he, .refl⟩
  | @head a b hab _ ih =>
      obtain ⟨vb, hvb, hpvb⟩ := ih
      obtain ⟨va, hva, hpva⟩ := parWH_cbnEval_backward hvb hab
      exact ⟨va, hva, Relation.ReflTransGen.head hpva hpvb⟩

/-- Single-step forward simulation with step-count non-increase (`n' ≤ n`):
if `WHStepN n t₁ v₁` (to a value) and `ParWH t₁ t₂`, then `∃ n' ≤ n, v₂` with
`WHStepN n' t₂ v₂`, `v₂.isVal = true`, and `ParWH v₁ v₂`. -/
theorem parWH_whStepN_forward :
    ∀ n {t₁ t₂ v₁ : CBNExpr},
      WHStepN n t₁ v₁ → v₁.isVal = true → ParWH t₁ t₂ →
      ∃ n' v₂, n' ≤ n ∧ WHStepN n' t₂ v₂ ∧ v₂.isVal = true ∧ ParWH v₁ v₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro t₁ t₂ v₁ hwh hv₁ hp
      cases hp with
      | bvar i =>
          cases hwh with
          | zero => cases hv₁
          | succ hs _ => cases hs
      | fvar x =>
          cases hwh with
          | zero => cases hv₁
          | succ hs _ => cases hs
      | natLit k =>
          cases hwh with
          | zero => exact ⟨0, .natLit k, Nat.le_refl 0, .zero _, rfl, .natLit k⟩
          | succ hs _ => cases hs
      | @lam b₁ b₂ hb =>
          cases hwh with
          | zero => exact ⟨0, .lam b₂, Nat.le_refl 0, .zero _, rfl, .lam hb⟩
          | succ hs _ => cases hs
      | @add a₁ a₂ b₁ b₂ ha hb =>
          obtain ⟨n₁, n₂, m₁, m₂, rfl, hn₁, hn₂, rfl⟩ := whStepN_add_inv hwh hv₁
          obtain ⟨n₁', va, hle₁, hwa, hva, hpa⟩ := ih n₁ (by omega) hn₁ rfl ha
          have hva_eq : va = .natLit m₁ := parWH_natLit_left hpa
          subst hva_eq
          obtain ⟨n₂', vb, hle₂, hwb, hvb, hpb⟩ := ih n₂ (by omega) hn₂ rfl hb
          have hvb_eq : vb = .natLit m₂ := parWH_natLit_left hpb
          subst hvb_eq
          refine ⟨n₁' + (n₂' + 1), .natLit (m₁ + m₂), by omega, ?_, rfl, .natLit _⟩
          exact whStepN_trans (whStepN_addL b₂ hwa)
            (whStepN_trans (whStepN_addR m₁ hwb) (.succ (.add m₁ m₂) (.zero _)))
      | @app f₁ f₂ a₁ a₂ hf ha =>
          obtain ⟨n₁, n₂, b₁, rfl, hn₁, hn₂⟩ := whStepN_app_inv hwh hv₁
          obtain ⟨n₁', vf, hle₁, hwf, hvf, hpf⟩ := ih n₁ (by omega) hn₁ rfl hf
          obtain ⟨b₂, rfl, hpb⟩ := parWH_lam_left hpf
          obtain ⟨n₂', v₂, hle₂, hw₂, hv₂, hp₂⟩ :=
            ih n₂ (by omega) hn₂ hv₁ (parWH_substBVar ha hpb)
          refine ⟨n₁' + 1 + n₂', v₂, by omega, ?_, hv₂, hp₂⟩
          have heq : n₁' + 1 + n₂' = n₁' + (n₂' + 1) := by omega
          rw [heq]
          exact whStepN_trans (whStepN_appL a₂ hwf) (.succ (.beta b₂ a₂) hw₂)
      | @wh t₁ tmid t₂ hs hp' =>
          cases hwh with
          | zero => exact False.elim (whStep_not_of_isVal hv₁ hs)
          | @succ n₀ _ tmid' _ hs' hwh' =>
              have heq := whStep_det hs hs'
              subst heq
              obtain ⟨n', v₂, hle, hw₂, hv₂, hp₂⟩ := ih n₀ (Nat.lt_succ_self n₀) hwh' hv₁ hp'
              exact ⟨n', v₂, Nat.le_succ_of_le hle, hw₂, hv₂, hp₂⟩

/-- **Multi-Step Forward Simulation (`ParWHStar`) with Step-Count Non-Increase (`n' ≤ n`):**
if `WHStepN n t₁ v₁` (to a value) and `ParWHStar t₁ t₂`, then `∃ n' ≤ n, v₂` with
`WHStepN n' t₂ v₂`, `v₂.isVal = true`, and `ParWHStar v₁ v₂`. -/
theorem parWHStar_whStepN_forward {n : Nat} {t₁ t₂ v₁ : CBNExpr}
    (hwh : WHStepN n t₁ v₁) (hv₁ : v₁.isVal = true) (hp : ParWHStar t₁ t₂) :
    ∃ n' v₂, n' ≤ n ∧ WHStepN n' t₂ v₂ ∧ v₂.isVal = true ∧ ParWHStar v₁ v₂ := by
  induction hp with
  | refl => exact ⟨n, v₁, Nat.le_refl n, hwh, hv₁, .refl⟩
  | @tail b c _ hbc ih =>
      obtain ⟨nb, vb, hleb, hwb, hvb, hpvb⟩ := ih
      obtain ⟨nc, vc, hlec, hwc, hvc, hpvc⟩ := parWH_whStepN_forward nb hwb hvb hbc
      exact ⟨nc, vc, Nat.le_trans hlec hleb, hwc, hvc, hpvb.tail hpvc⟩

/-! ## Acyclic Heap Unwinding (`unwind`) and Algebraic Readback Laws -/

/-- Looks up the zero-based de Bruijn index of `x` in binder environment `env`. -/
def envIdx? : List Var → Var → Option Nat
  | [], _ => none
  | y :: rest, x =>
      if y = x then some 0
      else (envIdx? rest x).map Nat.succ

/-- `envIdx? env x = some i` implies `i < env.length`. -/
theorem envIdx?_lt {env : List Var} {x : Var} {i : Nat} (h : envIdx? env x = some i) :
    i < env.length := by
  induction env generalizing i with
  | nil => cases h
  | cons y rest ih =>
      simp only [envIdx?] at h
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, Option.some.injEq] at h
        subst h; exact Nat.zero_lt_succ _
      · simp only [hyx, ↓reduceIte] at h
        cases h' : envIdx? rest x with
        | none => simp [h'] at h
        | some j =>
            simp only [h', Option.map_some, Option.some.injEq] at h
            subst h; exact Nat.succ_lt_succ (ih h')

/-- `envIdx? env x = none` iff `x ∉ env`. -/
theorem envIdx?_eq_none_iff (env : List Var) (x : Var) :
    envIdx? env x = none ↔ x ∉ env := by
  induction env with
  | nil => simp [envIdx?]
  | cons y rest ih =>
      simp only [envIdx?, List.mem_cons, not_or]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, ih, Ne.symm hyx]

/-- Appending `[y]` to `env` preserves indices of variables already in `env`, maps `y`
(if `y ∉ env`) to `env.length`, and returns `none` for all other variables. -/
theorem envIdx?_append_singleton (env : List Var) (y x : Var) :
    envIdx? (env ++ [y]) x =
      match envIdx? env x with
      | some i => some i
      | none => if x = y then some env.length else none := by
  induction env with
  | nil =>
      by_cases hxy : x = y
      · subst hxy; simp [envIdx?]
      · simp [envIdx?, hxy, Ne.symm hxy]
  | cons z rest ih =>
      simp only [List.cons_append, envIdx?]
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]
        rw [ih]
        cases envIdx? rest x with
        | some i => simp
        | none =>
            by_cases hxy : x = y <;> simp [hxy]

/-- Appending `[y]` when `y ∈ env` does not change `envIdx?` anywhere. -/
theorem envIdx?_append_of_mem {env : List Var} {y : Var} (hy : y ∈ env) (x : Var) :
    envIdx? (env ++ [y]) x = envIdx? env x := by
  rw [envIdx?_append_singleton]
  cases h : envIdx? env x with
  | some i => rfl
  | none =>
      have hnot : x ∉ env := (envIdx?_eq_none_iff env x).mp h
      have hne : x ≠ y := fun hxy => hnot (hxy ▸ hy)
      simp [hne]

/-- `LExpr.size` is always at least `1`. -/
theorem LExpr.size_pos (e : LExpr) : 1 ≤ e.size := by
  cases e <;> simp [LExpr.size] <;> omega

set_option linter.unusedVariables false in
/-- Substitutive heap unwinding (`unwind Γ env e`) translating an acyclic Launchbury
configuration `(Γ, e)` under enclosing binder stack `env` into a `CBNExpr`. -/
def unwind (Γ : Heap) (env : List Var) : LExpr → CBNExpr
  | .var x =>
      match envIdx? env x with
      | some i => .bvar i
      | none =>
          match h : heapLookup Γ x with
          | some rhs => unwind (heapRemove Γ x) [] rhs
          | none => .fvar x
  | .lam y body => .lam (unwind Γ (y :: env) body)
  | .app e x => .app (unwind Γ env e) (unwind Γ env (.var x))
  | .letE y e₁ e₂ => substBVar 0 (unwind Γ env e₁) (unwind Γ (y :: env) e₂)
  | .natLit n => .natLit n
  | .add e₁ e₂ => .add (unwind Γ env e₁) (unwind Γ env e₂)
termination_by e => (Γ.length, e.size)
decreasing_by
  · exact Prod.Lex.left _ _ (heapRemove_length_lt h)
  · exact Prod.Lex.right _ (by simp [LExpr.size])
  · exact Prod.Lex.right _ (by simp [LExpr.size])
  · exact Prod.Lex.right _ (by have := LExpr.size_pos e; simp [LExpr.size]; omega)
  · exact Prod.Lex.right _ (by simp [LExpr.size]; omega)
  · exact Prod.Lex.right _ (by simp [LExpr.size]; omega)
  · exact Prod.Lex.right _ (by simp [LExpr.size]; omega)
  · exact Prod.Lex.right _ (by simp [LExpr.size]; omega)

/-- Unwinding equation for an environment-bound variable. -/
@[simp] theorem unwind_var_env {Γ : Heap} {env : List Var} {x : Var} {i : Nat}
    (h : envIdx? env x = some i) : unwind Γ env (.var x) = .bvar i := by
  rw [unwind]; simp [h]

/-- Unwinding equation for a heap-bound variable outside `env`. -/
@[simp] theorem unwind_var_some {Γ : Heap} {env : List Var} {x : Var} {rhs : LExpr}
    (h1 : envIdx? env x = none) (h2 : heapLookup Γ x = some rhs) :
    unwind Γ env (.var x) = unwind (heapRemove Γ x) [] rhs := by
  rw [unwind]; simp only [h1]
  split
  · next rhs' h' => rw [h2] at h'; injection h' with heq; subst heq; rfl
  · next h' => rw [h2] at h'; cases h'

/-- Unwinding equation for an unbound free variable. -/
@[simp] theorem unwind_var_none {Γ : Heap} {env : List Var} {x : Var}
    (h1 : envIdx? env x = none) (h2 : heapLookup Γ x = none) :
    unwind Γ env (.var x) = .fvar x := by
  rw [unwind]; simp only [h1]
  split
  · next _ h' => rw [h2] at h'; cases h'
  · rfl

/-- Unwinding equation for `lam`. -/
@[simp] theorem unwind_lam (Γ : Heap) (env : List Var) (y : Var) (b : LExpr) :
    unwind Γ env (.lam y b) = .lam (unwind Γ (y :: env) b) := by
  conv => lhs; rw [unwind]

/-- Unwinding equation for `app`. -/
@[simp] theorem unwind_app (Γ : Heap) (env : List Var) (e : LExpr) (x : Var) :
    unwind Γ env (.app e x) = .app (unwind Γ env e) (unwind Γ env (.var x)) := by
  conv => lhs; rw [unwind]

/-- Unwinding equation for `letE`. -/
@[simp] theorem unwind_letE (Γ : Heap) (env : List Var) (y : Var) (e₁ e₂ : LExpr) :
    unwind Γ env (.letE y e₁ e₂) = substBVar 0 (unwind Γ env e₁) (unwind Γ (y :: env) e₂) := by
  conv => lhs; rw [unwind]

/-- Unwinding equation for `natLit`. -/
@[simp] theorem unwind_natLit (Γ : Heap) (env : List Var) (n : Nat) :
    unwind Γ env (.natLit n) = .natLit n := by
  conv => lhs; rw [unwind]

/-- Unwinding equation for `add`. -/
@[simp] theorem unwind_add (Γ : Heap) (env : List Var) (e₁ e₂ : LExpr) :
    unwind Γ env (.add e₁ e₂) = .add (unwind Γ env e₁) (unwind Γ env e₂) := by
  conv => lhs; rw [unwind]

/-- `unwind Γ env e` is always closed at binder depth `env.length`. -/
theorem unwind_closedAt (Γ : Heap) (env : List Var) (e : LExpr) :
    (unwind Γ env e).closedAt env.length := by
  fun_induction unwind Γ env e with
  | case1 Γ env x i hi => exact envIdx?_lt hi
  | case2 Γ env x hnone rhs hlook ih => exact ih.mono (Nat.zero_le env.length)
  | case3 => trivial
  | case4 Γ env y body ih => exact ih
  | case5 Γ env e x ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | case6 Γ env y e₁ e₂ ih₁ ih₂ => exact substBVar_preserves_closedAt ih₂ ih₁ (Nat.zero_le _)
  | case7 => trivial
  | case8 Γ env e₁ e₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- `unwind` is invariant under replacing `env` by any `env'` with identical `envIdx?`. -/
theorem unwind_env_congr (Γ : Heap) {env₁ env₂ : List Var} (e : LExpr)
    (heq : ∀ x, envIdx? env₁ x = envIdx? env₂ x) :
    unwind Γ env₁ e = unwind Γ env₂ e := by
  induction e generalizing env₁ env₂ with
  | var x =>
      rw [unwind, unwind, heq x]
  | lam y body ih =>
      simp only [unwind_lam]
      congr 1
      apply ih
      intro x
      by_cases hyx : y = x <;> simp [envIdx?, hyx, heq x]
  | app e x ih =>
      simp only [unwind_app]
      exact congrArg₂ CBNExpr.app (ih heq) (by rw [unwind, unwind, heq x])
  | letE y e₁ e₂ ih₁ ih₂ =>
      simp only [unwind_letE]
      congr 1
      · exact ih₁ heq
      · apply ih₂
        intro x
        by_cases hyx : y = x <;> simp [envIdx?, hyx, heq x]
  | natLit _ => simp
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [unwind_add, ih₁ heq, ih₂ heq]

/-- Free-variable containment of `unwind`: for acyclic expressions and heaps, every `fvar`
in `unwind Γ env e` is reachable through `Γ` from a free variable of `e` not bound in `env`. -/
theorem mem_fvars_unwind_imp (Γ : Heap) (env : List Var) (e : LExpr)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic) {v : Var}
    (hv : v ∈ (unwind Γ env e).fvars) :
    ∃ u ∈ e.freeVars, u ∉ env ∧ HeapReach Γ u v := by
  fun_induction unwind Γ env e with
  | case1 => simp [CBNExpr.fvars] at hv
  | case2 Γ env x hnone rhs hlook ih =>
      have ha_rhs := haΓ x rhs (mem_of_heapLookup_eq_some hlook)
      obtain ⟨u, hu, _, hr⟩ := ih (haΓ.remove x) ha_rhs hv
      have hxnot : x ∉ env := (envIdx?_eq_none_iff env x).mp hnone
      exact ⟨x, List.mem_singleton_self _, hxnot,
             Relation.ReflTransGen.head ⟨rhs, hlook, hu⟩ (heapReach_remove_imp hr)⟩
  | case3 Γ env x hnone hlook =>
      simp only [CBNExpr.fvars, List.mem_singleton] at hv
      subst hv
      exact ⟨v, List.mem_singleton_self _, (envIdx?_eq_none_iff env v).mp hnone, .refl⟩
  | case4 Γ env y body ih =>
      obtain ⟨u, hu, hunot, hr⟩ := ih haΓ hae hv
      simp only [List.mem_cons, not_or] at hunot
      have hmem : u ∈ (LExpr.lam y body).freeVars := by
        simp [LExpr.freeVars, hu, hunot.1]
      exact ⟨u, hmem, hunot.2, hr⟩
  | case5 Γ env e x ih₁ ih₂ =>
      simp only [CBNExpr.fvars, List.mem_append] at hv
      rcases hv with h1 | h2
      · obtain ⟨u, hu, hunot, hr⟩ := ih₁ haΓ hae h1
        exact ⟨u, List.mem_cons_of_mem _ hu, hunot, hr⟩
      · obtain ⟨u, hu, hunot, hr⟩ := ih₂ haΓ trivial h2
        simp only [LExpr.freeVars, List.mem_singleton] at hu
        subst hu
        exact ⟨u, List.mem_cons_self, hunot, hr⟩
  | case6 Γ env y e₁ e₂ ih₁ ih₂ =>
      rcases mem_fvars_substBVar_subset hv with h1 | h2
      · obtain ⟨u, hu, hunot, hr⟩ := ih₁ haΓ hae.2.1 h1
        have huy : u ≠ y := fun heq => hae.1 (heq ▸ hu)
        exact ⟨u, by simp [LExpr.freeVars, hu, huy], hunot, hr⟩
      · obtain ⟨u, hu, hunot, hr⟩ := ih₂ haΓ hae.2.2 h2
        simp only [List.mem_cons, not_or] at hunot
        exact ⟨u, by simp [LExpr.freeVars, hu, hunot.1], hunot.2, hr⟩
  | case7 => simp [CBNExpr.fvars] at hv
  | case8 Γ env e₁ e₂ ih₁ ih₂ =>
      simp only [CBNExpr.fvars, List.mem_append] at hv
      rcases hv with h1 | h2
      · obtain ⟨u, hu, hunot, hr⟩ := ih₁ haΓ hae.1 h1
        exact ⟨u, List.mem_append_left _ hu, hunot, hr⟩
      · obtain ⟨u, hu, hunot, hr⟩ := ih₂ haΓ hae.2 h2
        exact ⟨u, List.mem_append_right _ hu, hunot, hr⟩

/-- Removing a variable `target` unreachable from `e` (outside `env`) does not change `unwind`. -/
theorem unwind_remove_of_notReach (Γ : Heap) (env : List Var) (e : LExpr) (target : Var)
    (hnr : ∀ u ∈ e.freeVars, u ∉ env → ¬ HeapReach Γ u target)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic) :
    unwind (heapRemove Γ target) env e = unwind Γ env e := by
  fun_induction unwind Γ env e with
  | case1 Γ env x i hi =>
      simp only [unwind_var_env hi]
  | case2 Γ env x hnone rhs hlook ih =>
      have hxnot : x ∉ env := (envIdx?_eq_none_iff env x).mp hnone
      have hnr_x : ¬ HeapReach Γ x target := hnr x (List.mem_singleton_self _) hxnot
      have hxt : x ≠ target := fun heq => hnr_x (heq ▸ .refl)
      have hlook' : heapLookup (heapRemove Γ target) x = some rhs := by
        rw [heapLookup_remove_ne Γ hxt, hlook]
      have hrem_comm : heapRemove (heapRemove Γ target) x = heapRemove (heapRemove Γ x) target := by
        simp only [heapRemove, List.filter_filter]
        congr 1; funext p; exact Bool.and_comm _ _
      rw [unwind_var_some hnone hlook', hrem_comm]
      have hnr_rhs : ∀ u ∈ rhs.freeVars, u ∉ ([] : List Var) →
          ¬ HeapReach (heapRemove Γ x) u target := by
        intro u hu _ hr
        exact hnr_x (Relation.ReflTransGen.head ⟨rhs, hlook, hu⟩ (heapReach_remove_imp hr))
      exact ih hnr_rhs (haΓ.remove x) (haΓ x rhs (mem_of_heapLookup_eq_some hlook))
  | case3 Γ env x hnone hlook =>
      have hxnot : x ∉ env := (envIdx?_eq_none_iff env x).mp hnone
      have hnr_x : ¬ HeapReach Γ x target := hnr x (List.mem_singleton_self _) hxnot
      have hxt : x ≠ target := fun heq => hnr_x (heq ▸ .refl)
      have hlook' : heapLookup (heapRemove Γ target) x = none := by
        rw [heapLookup_remove_ne Γ hxt, hlook]
      exact unwind_var_none hnone hlook'
  | case4 Γ env y body ih =>
      rw [unwind_lam]
      congr 1
      apply ih _ haΓ hae
      intro u hu hunot
      simp only [List.mem_cons, not_or] at hunot
      exact hnr u (by simp [LExpr.freeVars, hu, hunot.1]) hunot.2
  | case5 Γ env e x ih₁ ih₂ =>
      rw [unwind_app]
      congr 1
      · apply ih₁ _ haΓ hae
        intro u hu hunot
        exact hnr u (List.mem_cons_of_mem _ hu) hunot
      · apply ih₂ _ haΓ trivial
        intro u hu hunot
        simp only [LExpr.freeVars, List.mem_singleton] at hu
        subst hu
        exact hnr u List.mem_cons_self hunot
  | case6 Γ env y e₁ e₂ ih₁ ih₂ =>
      rw [unwind_letE]
      congr 1
      · apply ih₁ _ haΓ hae.2.1
        intro u hu hunot
        have huy : u ≠ y := fun heq => hae.1 (heq ▸ hu)
        exact hnr u (by simp [LExpr.freeVars, hu, huy]) hunot
      · apply ih₂ _ haΓ hae.2.2
        intro u hu hunot
        simp only [List.mem_cons, not_or] at hunot
        exact hnr u (by simp [LExpr.freeVars, hu, hunot.1]) hunot.2
  | case7 => simp
  | case8 Γ env e₁ e₂ ih₁ ih₂ =>
      rw [unwind_add]
      congr 1
      · apply ih₁ _ haΓ hae.1
        intro u hu hunot; exact hnr u (List.mem_append_left _ hu) hunot
      · apply ih₂ _ haΓ hae.2
        intro u hu hunot; exact hnr u (List.mem_append_right _ hu) hunot

/-- Adding a binding `(x, rhs)` to a heap `H` where `x` is unbound and `¬ ExprReaches H rhs x`
acts on `unwind` identically to `substFVar x (unwind H [] rhs)`. -/
theorem unwind_update_eq_substFVar (H : Heap) (env : List Var) (e : LExpr)
    (x : Var) (rhs : LExpr)
    (hnone : heapLookup H x = none)
    (hnr : ¬ ExprReaches H rhs x)
    (haH : HeapAcyclicExprs H) (ha_rhs : rhs.acyclic) (hae : e.acyclic) :
    unwind (heapUpdate H x rhs) env e =
      substFVar x (unwind H [] rhs) (unwind H env e) := by
  fun_induction unwind H env e with
  | case1 H env z i hi =>
      rw [unwind_var_env hi]; rfl
  | case2 H env z hzn e_z hlook ih =>
      have hzx : z ≠ x := fun heq => by subst heq; rw [hnone] at hlook; cases hlook
      have hlook' : heapLookup (heapUpdate H x rhs) z = some e_z := by
        rw [heapLookup_update_ne H rhs hzx, hlook]
      have hrem_upd : heapRemove (heapUpdate H x rhs) z = heapUpdate (heapRemove H z) x rhs := by
        simp only [heapUpdate, heapRemove, List.filter_cons]
        have hbx : (x != z) = true := bne_iff_ne.mpr (Ne.symm hzx)
        simp only [hbx, ↓reduceIte, List.filter_filter]
        congr 2; funext p; exact Bool.and_comm _ _
      rw [unwind_var_some hzn hlook', hrem_upd]
      have hnone' : heapLookup (heapRemove H z) x = none := by
        rw [heapLookup_remove_ne H (Ne.symm hzx), hnone]
      have hnr' : ¬ ExprReaches (heapRemove H z) rhs x := by
        rintro ⟨u, hu, hr⟩; exact hnr ⟨u, hu, heapReach_remove_imp hr⟩
      have ha_ez := haH z e_z (mem_of_heapLookup_eq_some hlook)
      rw [ih hnone' hnr' (haH.remove z) ha_ez]
      by_cases hreach : HeapReach H z x
      · have hnr_z : ∀ u ∈ rhs.freeVars, u ∉ ([] : List Var) → ¬ HeapReach H u z := by
          intro u hu _ hruz
          exact hnr ⟨u, hu, hruz.trans hreach⟩
        rw [unwind_remove_of_notReach H [] rhs z hnr_z haH ha_rhs]
      · have hnot_x : x ∉ (unwind (heapRemove H z) [] e_z).fvars := by
          intro hxmem
          obtain ⟨u, hu, _, hr⟩ := mem_fvars_unwind_imp (heapRemove H z) [] e_z
            (haH.remove z) ha_ez hxmem
          exact hreach (Relation.ReflTransGen.head ⟨e_z, hlook, hu⟩ (heapReach_remove_imp hr))
        rw [substFVar_of_not_mem hnot_x, substFVar_of_not_mem hnot_x]
  | case3 H env z hzn hlook =>
      by_cases hzx : z = x
      · subst hzx
        have hrem : heapRemove (heapUpdate H z rhs) z = H := by
          simp only [heapUpdate, heapRemove, List.filter_cons, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, List.filter_filter]
          have : (fun p : Var × LExpr => (p.1 != z) && (p.1 != z)) = (fun p => p.1 != z) := by
            funext p; exact Bool.and_self _
          rw [this]
          exact heapRemove_of_lookup_none hnone
        rw [unwind_var_some hzn (heapLookup_update_self H z rhs), hrem]
        simp [substFVar]
      · have hlook' : heapLookup (heapUpdate H x rhs) z = none := by
          rw [heapLookup_update_ne H rhs hzx, hlook]
        rw [unwind_var_none hzn hlook']
        simp [substFVar, hzx]
  | case4 H env y body ih =>
      rw [unwind_lam, substFVar]
      exact congrArg CBNExpr.lam (ih hnone hnr haH hae)
  | case5 H env e z ih₁ ih₂ =>
      rw [unwind_app, substFVar]
      exact congrArg₂ CBNExpr.app (ih₁ hnone hnr haH hae) (ih₂ hnone hnr haH trivial)
  | case6 H env y e₁ e₂ ih₁ ih₂ =>
      rw [unwind_letE]
      rw [ih₁ hnone hnr haH hae.2.1, ih₂ hnone hnr haH hae.2.2,
          substFVar_substBVar (unwind_closedAt H [] rhs)]
  | case7 => simp [substFVar]
  | case8 H env e₁ e₂ ih₁ ih₂ =>
      rw [unwind_add, substFVar]
      exact congrArg₂ CBNExpr.add (ih₁ hnone hnr haH hae.1) (ih₂ hnone hnr haH hae.2)

/-- Appending an unused variable `y ∉ e.freeVars` to `env` does not change `unwind`
on an acyclic expression `e`. -/
theorem unwind_env_append_unused (Γ : Heap) (env : List Var) (e : LExpr) (y : Var)
    (hae : e.acyclic) (hy : y ∉ e.freeVars) :
    unwind Γ (env ++ [y]) e = unwind Γ env e := by
  induction e generalizing env with
  | var z =>
      simp only [LExpr.freeVars, List.mem_singleton] at hy
      have hne : z ≠ y := fun h => hy h.symm
      rw [unwind, unwind, envIdx?_append_singleton]
      cases envIdx? env z <;> simp [hne]
  | lam z b ih =>
      by_cases hzy : z = y
      · subst hzy
        simp only [unwind_lam]
        exact congrArg CBNExpr.lam (unwind_env_congr Γ b (envIdx?_append_of_mem List.mem_cons_self))
      · simp only [LExpr.freeVars, List.mem_filter, bne_iff_ne, ne_eq, not_and] at hy
        have hyb : y ∉ b.freeVars := fun hm => hy hm (Ne.symm hzy)
        simp only [unwind_lam]
        exact congrArg CBNExpr.lam (ih (z :: env) hae hyb)
  | app e z ih =>
      simp only [LExpr.freeVars, List.mem_cons, not_or] at hy
      have hne : z ≠ y := fun h => hy.1 h.symm
      simp only [unwind_app]
      congr 1
      · exact ih env hae hy.2
      · rw [unwind, unwind, envIdx?_append_singleton]
        cases envIdx? env z <;> simp [hne]
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases hzy : z = y
      · subst hzy
        simp only [unwind_letE]
        congr 1
        · exact ih₁ env hae.2.1 hae.1
        · exact unwind_env_congr Γ e₂ (envIdx?_append_of_mem List.mem_cons_self)
      · simp only [LExpr.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq,
          not_and] at hy
        have hy1 : y ∉ e₁.freeVars := fun hm => hy (Or.inl hm) (Ne.symm hzy)
        have hy2 : y ∉ e₂.freeVars := fun hm => hy (Or.inr hm) (Ne.symm hzy)
        simp only [unwind_letE]
        exact congrArg₂ (substBVar 0) (ih₁ env hae.2.1 hy1) (ih₂ (z :: env) hae.2.2 hy2)
  | natLit _ => simp
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [LExpr.freeVars, List.mem_append, not_or] at hy
      simp only [unwind_add]
      exact congrArg₂ CBNExpr.add (ih₁ env hae.1 hy.1) (ih₂ env hae.2 hy.2)

private theorem unwind_substVar_var (Γ : Heap) (env : List Var) (z y x : Var)
    (hx_env : x ∉ env) (hy_env : y ∉ env) :
    unwind Γ env (.var (if z = y then x else z)) =
      substBVar env.length (unwind Γ [] (.var x)) (unwind Γ (env ++ [y]) (.var z)) := by
  by_cases hzy : z = y
  · subst hzy
    have hyn : envIdx? env z = none := (envIdx?_eq_none_iff env z).mpr hy_env
    have hxn : envIdx? env x = none := (envIdx?_eq_none_iff env x).mpr hx_env
    have happ : envIdx? (env ++ [z]) z = some env.length := by
      rw [envIdx?_append_singleton, hyn]; simp
    simp only [↓reduceIte, unwind_var_env happ, substBVar, Nat.lt_irrefl]
    cases hl : heapLookup Γ x with
    | some rhs => rw [unwind_var_some hxn hl, unwind_var_some (by rfl) hl]
    | none => rw [unwind_var_none hxn hl, unwind_var_none (by rfl) hl]
  · simp only [hzy, ↓reduceIte]
    cases hz : envIdx? env z with
    | some i =>
        have hilt : i < env.length := envIdx?_lt hz
        have happ : envIdx? (env ++ [y]) z = some i := by
          rw [envIdx?_append_singleton, hz]
        rw [unwind_var_env hz, unwind_var_env happ]
        simp [substBVar, hilt]
    | none =>
        have happ : envIdx? (env ++ [y]) z = none := by
          rw [envIdx?_append_singleton, hz]; simp [hzy]
        cases hl : heapLookup Γ z with
        | some rhs =>
            rw [unwind_var_some hz hl, unwind_var_some happ hl]
            exact (substBVar_closedAt
              ((unwind_closedAt (heapRemove Γ z) [] rhs).mono (Nat.zero_le _))).symm
        | none =>
            rw [unwind_var_none hz hl, unwind_var_none happ hl]; rfl

/-- Capture-free substitution law for `unwind`: substituting variable `x` for `y` in an acyclic
expression `e` corresponds to de Bruijn substitution `substBVar env.length (unwind Γ [] (.var x))`
into `unwind Γ (env ++ [y]) e`. -/
theorem unwind_substVar_eq_substBVar (Γ : Heap) (env : List Var) (e : LExpr) (y x : Var)
    (hae : e.acyclic)
    (hnc : e.allVarsLt x ∨ ∃ lo, e.bindersGe lo ∧ x < lo)
    (hx_env : x ∉ env) (hy_env : y ∉ env) :
    unwind Γ env (substVar e y x) =
      substBVar env.length (unwind Γ [] (.var x)) (unwind Γ (env ++ [y]) e) := by
  have hs0 : (unwind Γ [] (.var x)).closedAt 0 := unwind_closedAt Γ [] (.var x)
  induction e generalizing env with
  | var z =>
      have h := unwind_substVar_var Γ env z y x hx_env hy_env
      by_cases hzy : z = y
      · subst hzy; simpa [substVar] using h
      · simpa [substVar, hzy] using h
  | lam z b ih =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, unwind_lam, substBVar]
        congr 1
        have hcongr : unwind Γ (z :: (env ++ [z])) b = unwind Γ (z :: env) b := by
          have : z :: (env ++ [z]) = (z :: env) ++ [z] := rfl
          rw [this]
          exact unwind_env_congr Γ b (envIdx?_append_of_mem List.mem_cons_self)
        rw [hcongr]
        exact (substBVar_closedAt (unwind_closedAt Γ (z :: env) b)).symm
      · have hzx : z ≠ x := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Nat.ne_of_lt hlt.1
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hxlo hge.1)
        have hnc_b : b.allVarsLt x ∨ ∃ lo, b.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2
          · exact Or.inr ⟨lo, hge.2, hxlo⟩
        have hx' : x ∉ z :: env := by simp [List.mem_cons, Ne.symm hzx, hx_env]
        have hy' : y ∉ z :: env := by simp [List.mem_cons, Ne.symm hzy, hy_env]
        simp only [substVar, hzy, ↓reduceIte, unwind_lam, substBVar, shift_of_closedAt_zero hs0]
        congr 1
        exact ih (z :: env) hae hnc_b hx' hy'
  | app e z ih =>
      have hnc_e : e.allVarsLt x ∨ ∃ lo, e.bindersGe lo ∧ x < lo := by
        rcases hnc with hlt | ⟨lo, hge, hxlo⟩
        · exact Or.inl hlt.1
        · exact Or.inr ⟨lo, hge, hxlo⟩
      simp only [substVar, unwind_app, substBVar]
      exact congrArg₂ CBNExpr.app (ih env hae hnc_e hx_env hy_env)
        (unwind_substVar_var Γ env z y x hx_env hy_env)
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, unwind_letE]
        have hcongr₂ : unwind Γ (z :: (env ++ [z])) e₂ = unwind Γ (z :: env) e₂ := by
          have : z :: (env ++ [z]) = (z :: env) ++ [z] := rfl
          rw [this]
          exact unwind_env_congr Γ e₂ (envIdx?_append_of_mem List.mem_cons_self)
        have hcl₂ : (unwind Γ (z :: env) e₂).closedAt (env.length + 1) :=
          unwind_closedAt Γ (z :: env) e₂
        rw [hcongr₂, substBVar_substBVar _ _ _ (Nat.zero_le env.length),
            shift_of_closedAt_zero hs0,
            substBVar_closedAt hcl₂,
            unwind_env_append_unused Γ env e₁ z hae.2.1 hae.1,
            substBVar_closedAt (unwind_closedAt Γ env e₁)]
      · have hzx : z ≠ x := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Nat.ne_of_lt hlt.1
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hxlo hge.1)
        have hnc₁ : e₁.allVarsLt x ∨ ∃ lo, e₁.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2.1
          · exact Or.inr ⟨lo, hge.2.1, hxlo⟩
        have hnc₂ : e₂.allVarsLt x ∨ ∃ lo, e₂.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2.2
          · exact Or.inr ⟨lo, hge.2.2, hxlo⟩
        have hx' : x ∉ z :: env := by simp [List.mem_cons, Ne.symm hzx, hx_env]
        have hy' : y ∉ z :: env := by simp [List.mem_cons, Ne.symm hzy, hy_env]
        simp only [substVar, hzy, ↓reduceIte, unwind_letE]
        rw [ih₁ env hae.2.1 hnc₁ hx_env hy_env, ih₂ (z :: env) hae.2.2 hnc₂ hx' hy',
            substBVar_substBVar _ _ _ (Nat.zero_le env.length),
            shift_of_closedAt_zero hs0, List.length_cons, List.cons_append]
  | natLit _ => simp [substVar, substBVar]
  | add e₁ e₂ ih₁ ih₂ =>
      have hnc₁ : e₁.allVarsLt x ∨ ∃ lo, e₁.bindersGe lo ∧ x < lo := by
        rcases hnc with hlt | ⟨lo, hge, hxlo⟩
        · exact Or.inl hlt.1
        · exact Or.inr ⟨lo, hge.1, hxlo⟩
      have hnc₂ : e₂.allVarsLt x ∨ ∃ lo, e₂.bindersGe lo ∧ x < lo := by
        rcases hnc with hlt | ⟨lo, hge, hxlo⟩
        · exact Or.inl hlt.2
        · exact Or.inr ⟨lo, hge.2, hxlo⟩
      simp only [substVar, unwind_add, substBVar]
      exact congrArg₂ CBNExpr.add (ih₁ env hae.1 hnc₁ hx_env hy_env)
        (ih₂ env hae.2 hnc₂ hx_env hy_env)

/-- `unwind` only inspects `envIdx?` at variables occurring free in `e`; thus two environments
agreeing on all `v < p` produce identical unwindings on any `e` with `e.allVarsLt p`. -/
theorem unwind_env_congr_lt (Γ : Heap) {env₁ env₂ : List Var} (e : LExpr) (p : Nat)
    (he_lt : e.allVarsLt p) (heq : ∀ v, v < p → envIdx? env₁ v = envIdx? env₂ v) :
    unwind Γ env₁ e = unwind Γ env₂ e := by
  induction e generalizing env₁ env₂ with
  | var x =>
      rw [unwind, unwind, heq x he_lt]
  | lam y body ih =>
      simp only [unwind_lam]
      congr 1
      apply ih he_lt.2
      intro v hvp
      by_cases hyv : y = v <;> simp [envIdx?, hyv, heq v hvp]
  | app e x ih =>
      simp only [unwind_app]
      exact congrArg₂ CBNExpr.app (ih he_lt.1 heq) (by rw [unwind, unwind, heq x he_lt.2])
  | letE y e₁ e₂ ih₁ ih₂ =>
      simp only [unwind_letE]
      congr 1
      · exact ih₁ he_lt.2.1 heq
      · apply ih₂ he_lt.2.2
        intro v hvp
        by_cases hyv : y = v <;> simp [envIdx?, hyv, heq v hvp]
  | natLit _ => simp
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [unwind_add, ih₁ he_lt.1 heq, ih₂ he_lt.2 heq]

/-- Alpha-renaming a binder at position `env₁.length` inside `env₁ ++ y :: env₂` to a fresh
variable `p` (strictly greater than all variables in `e` and `env₁`) leaves `unwind`
syntactically identical on acyclic expressions. -/
theorem unwind_rename_binder (Γ : Heap) (env₁ env₂ : List Var) (e : LExpr) (y p : Var)
    (hae : e.acyclic) (he_lt : e.allVarsLt p) (henv₁ : ∀ v ∈ env₁, v < p)
    (hy_not : y ∉ env₁) :
    unwind Γ (env₁ ++ p :: env₂) (substVar e y p) = unwind Γ (env₁ ++ y :: env₂) e := by
  have hidx_self : ∀ (a : List Var), (∀ v ∈ a, v < p) →
      envIdx? (a ++ p :: env₂) p = some a.length := by
    intro a ha
    induction a with
    | nil => simp [envIdx?]
    | cons z rest ih =>
        have hzp : z ≠ p := Nat.ne_of_lt (ha z List.mem_cons_self)
        simp [envIdx?, hzp, ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))]
  have hidx_y : ∀ (a : List Var), y ∉ a →
      envIdx? (a ++ y :: env₂) y = some a.length := by
    intro a ha
    induction a with
    | nil => simp [envIdx?]
    | cons z rest ih =>
        have hzy : z ≠ y := fun h => ha (h ▸ List.mem_cons_self)
        simp [envIdx?, hzy, ih (fun hm => ha (List.mem_cons_of_mem _ hm))]
  have hidx_ne : ∀ (a : List Var) (v : Var), v < p → v ≠ y →
      envIdx? (a ++ p :: env₂) v = envIdx? (a ++ y :: env₂) v := by
    intro a v hvp hvy
    induction a with
    | nil =>
        have h1 : p ≠ v := Nat.ne_of_gt hvp
        have h2 : y ≠ v := Ne.symm hvy
        simp [envIdx?, h1, h2]
    | cons z rest ih =>
        by_cases hzv : z = v
        · simp [envIdx?, hzv]
        · simp [envIdx?, hzv, ih]
  induction e generalizing env₁ with
  | var z =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte]
        rw [unwind_var_env (hidx_self env₁ henv₁), unwind_var_env (hidx_y env₁ hy_not)]
      · simp only [substVar, hzy, ↓reduceIte]
        rw [unwind, unwind, hidx_ne env₁ z he_lt hzy]
  | lam z b ih =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, unwind_lam]
        congr 1
        apply unwind_env_congr_lt Γ b p he_lt.2
        intro v hvp
        by_cases hzv : z = v
        · simp [envIdx?, hzv]
        · simp [envIdx?, hzv, hidx_ne env₁ v hvp (Ne.symm hzv)]
      · simp only [substVar, hzy, ↓reduceIte, unwind_lam]
        congr 1
        have henv' : ∀ v ∈ z :: env₁, v < p := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact he_lt.1
          · exact henv₁ v hv'
        have hy' : y ∉ z :: env₁ := by simp [List.mem_cons, Ne.symm hzy, hy_not]
        exact ih (z :: env₁) hae he_lt.2 henv' hy'
  | app e z ih =>
      simp only [substVar, unwind_app]
      congr 1
      · exact ih env₁ hae he_lt.1 henv₁ hy_not
      · by_cases hzy : z = y
        · subst hzy
          simp only [↓reduceIte]
          rw [unwind_var_env (hidx_self env₁ henv₁), unwind_var_env (hidx_y env₁ hy_not)]
        · simp only [hzy, ↓reduceIte]
          rw [unwind, unwind, hidx_ne env₁ z he_lt.2 hzy]
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, unwind_letE]
        congr 1
        · have he₁_sub : substVar e₁ z p = e₁ := substVar_of_not_mem_freeVars hae.1
          conv => lhs; rw [← he₁_sub]
          exact ih₁ env₁ hae.2.1 he_lt.2.1 henv₁ hy_not
        · apply unwind_env_congr_lt Γ e₂ p he_lt.2.2
          intro v hvp
          by_cases hzv : z = v
          · simp [envIdx?, hzv]
          · simp [envIdx?, hzv, hidx_ne env₁ v hvp (Ne.symm hzv)]
      · simp only [substVar, hzy, ↓reduceIte, unwind_letE]
        have henv' : ∀ v ∈ z :: env₁, v < p := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact he_lt.1
          · exact henv₁ v hv'
        have hy' : y ∉ z :: env₁ := by simp [List.mem_cons, Ne.symm hzy, hy_not]
        exact congrArg₂ (substBVar 0)
          (ih₁ env₁ hae.2.1 he_lt.2.1 henv₁ hy_not)
          (ih₂ (z :: env₁) hae.2.2 he_lt.2.2 henv' hy')
  | natLit _ => simp [substVar]
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [substVar, unwind_add]
      exact congrArg₂ CBNExpr.add
        (ih₁ env₁ hae.1 he_lt.1 henv₁ hy_not)
        (ih₂ env₁ hae.2 he_lt.2 henv₁ hy_not)

/-- `freshenBinders` leaves `unwind` syntactically identical on acyclic expressions with
`e.allVarsLt next`. -/
theorem unwind_freshenBinders (Γ : Heap) (env : List Var) (e : LExpr) (next : Nat)
    (hae : e.acyclic) (he_lt : e.allVarsLt next) :
    unwind Γ env (freshenBinders e next).1 = unwind Γ env e := by
  fun_induction freshenBinders e next generalizing env with
  | case1 => rfl
  | case2 => rfl
  | case3 e z next ih =>
      simp only [unwind_app]
      exact congrArg (CBNExpr.app · (unwind Γ env (.var z))) (ih env hae he_lt.1)
  | case4 e₁ e₂ next ih₁ ih₂ =>
      simp only [unwind_add]
      exact congrArg₂ CBNExpr.add
        (ih₁ env hae.1 he_lt.1)
        (ih₂ env hae.2 (he_lt.2.mono (freshenBinders_le e₁ next)))
  | case5 z b next ih =>
      have hsub_lt : (substVar b z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he_lt.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have hsub_ac : (substVar b z next).acyclic := substVar_acyclic hae (Or.inl he_lt.2)
      simp only [unwind_lam]
      congr 1
      rw [ih (next :: env) hsub_ac hsub_lt]
      exact unwind_rename_binder Γ [] env b z next hae he_lt.2 (by simp) (by simp)
  | case6 z e₁ e₂ next ih₁ ih₂ =>
      have hsub₁_lt : (substVar e₁ z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he_lt.2.1.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have hle₁ := freshenBinders_le (substVar e₁ z next) (next + 1)
      have hsub₂_lt : (substVar e₂ z next).allVarsLt
          (freshenBinders (substVar e₁ z next) (next + 1)).2 :=
        substVar_allVarsLt
          (he_lt.2.2.mono (Nat.le_trans (Nat.le_succ next) hle₁))
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self next) hle₁)
      have hsub₁_ac : (substVar e₁ z next).acyclic := substVar_acyclic hae.2.1 (Or.inl he_lt.2.1)
      have hsub₂_ac : (substVar e₂ z next).acyclic := substVar_acyclic hae.2.2 (Or.inl he_lt.2.2)
      simp only [unwind_letE]
      rw [ih₁ env hsub₁_ac hsub₁_lt, ih₂ (next :: env) hsub₂_ac hsub₂_lt,
          substVar_of_not_mem_freeVars hae.1]
      congr 1
      exact unwind_rename_binder Γ [] env e₂ z next hae.2.2 he_lt.2.2 (by simp) (by simp)

/-! ## Heap Refinement (`HeapParWH`) and Soundness of Call-by-Need w.r.t. Call-by-Name -/

/-- Pointwise parallel weak-head refinement between two heaps up to variable bound `bound`:
every variable `w < bound` unwinds in `Γ` to a term that `ParWHStar`-refines its unwinding in `Δ`. -/
def HeapParWH (Γ Δ : Heap) (bound : Nat) : Prop :=
  ∀ w, w < bound → ParWHStar (unwind Γ [] (.var w)) (unwind Δ [] (.var w))

/-- Reflexivity of `HeapParWH`. -/
theorem HeapParWH.refl (Γ : Heap) (bound : Nat) : HeapParWH Γ Γ bound :=
  fun _ _ => .refl

/-- Transitivity of `HeapParWH` with monotonically growing bounds. -/
theorem HeapParWH.trans {Γ Δ Θ : Heap} {b₁ b₂ : Nat}
    (h₁ : HeapParWH Γ Δ b₁) (h₂ : HeapParWH Δ Θ b₂) (hle : b₁ ≤ b₂) :
    HeapParWH Γ Θ b₁ :=
  fun w hw => (h₁ w hw).trans (h₂ w (Nat.lt_of_lt_of_le hw hle))

/-- Congruence of `unwind` under `HeapParWH`: if `HeapParWH Γ Δ bound` and `e.allVarsLt bound`,
then `unwind Γ env e` `ParWHStar`-refines `unwind Δ env e`. -/
theorem unwind_parWHStar_of_heapParWH {Γ Δ : Heap} {bound : Nat}
    (hH : HeapParWH Γ Δ bound) (env : List Var) (e : LExpr) (he : e.allVarsLt bound) :
    ParWHStar (unwind Γ env e) (unwind Δ env e) := by
  have hvar : ∀ (env' : List Var) (x : Var), x < bound →
      ParWHStar (unwind Γ env' (.var x)) (unwind Δ env' (.var x)) := by
    intro env' x hx
    cases hidx : envIdx? env' x with
    | some i => rw [unwind_var_env hidx, unwind_var_env hidx]
    | none =>
        have h := hH x hx
        cases hl₁ : heapLookup Γ x with
        | some r₁ =>
            rw [unwind_var_some hidx hl₁]
            rw [unwind_var_some (by rfl) hl₁] at h
            cases hl₂ : heapLookup Δ x with
            | some r₂ =>
                rw [unwind_var_some hidx hl₂]
                rw [unwind_var_some (by rfl) hl₂] at h
                exact h
            | none =>
                rw [unwind_var_none hidx hl₂]
                rw [unwind_var_none (by rfl) hl₂] at h
                exact h
        | none =>
            rw [unwind_var_none hidx hl₁]
            rw [unwind_var_none (by rfl) hl₁] at h
            cases hl₂ : heapLookup Δ x with
            | some r₂ =>
                rw [unwind_var_some hidx hl₂]
                rw [unwind_var_some (by rfl) hl₂] at h
                exact h
            | none =>
                rw [unwind_var_none hidx hl₂]
  induction e generalizing env with
  | var x => exact hvar env x he
  | lam y body ih =>
      simp only [unwind_lam]
      exact parWHStar_lam (ih (y :: env) he.2)
  | app e x ih =>
      simp only [unwind_app]
      exact parWHStar_app (ih env he.1) (hvar env x he.2)
  | letE y e₁ e₂ ih₁ ih₂ =>
      simp only [unwind_letE]
      exact parWHStar_substBVar (ih₁ env he.2.1) (ih₂ (y :: env) he.2.2)
  | natLit _ => simp only [unwind_natLit]; exact Relation.ReflTransGen.refl
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [unwind_add]
      exact parWHStar_add (ih₁ env he.1) (ih₂ env he.2)

/-- Adding a fresh binding `(next, rhs)` to a heap with `HeapAllVarsLt next Γ` does not change
the unwinding of any variable `w < next`. -/
theorem unwind_cons_fresh_var {Γ : Heap} {next : Nat} {rhs : LExpr}
    (hΓ : HeapAllVarsLt next Γ) (haΓ : HeapAcyclicExprs Γ) (h_rhs_ac : rhs.acyclic)
    (w : Var) (hw : w < next) :
    unwind ((next, rhs) :: Γ) [] (.var w) = unwind Γ [] (.var w) := by
  have hnone : heapLookup Γ next = none := heapLookup_eq_none_of_ge hΓ (Nat.le_refl next)
  have hupd : heapUpdate Γ next rhs = (next, rhs) :: Γ := by
    simp [heapUpdate, heapRemove_of_lookup_none hnone]
  have hnr_w : ∀ u ∈ (LExpr.var w).freeVars, u ∉ ([] : List Var) → ¬ HeapReach Γ u next := by
    intro u hu _ hr
    simp only [LExpr.freeVars, List.mem_singleton] at hu
    subst hu
    have hnot : ∀ a, HeapReach Γ a next → a < next → False := by
      intro a hru hlt
      induction hru using Relation.ReflTransGen.head_induction_on with
      | refl => exact Nat.lt_irrefl next hlt
      | @head a b hdep _ ih =>
          rcases hdep with ⟨e', hl, hb⟩
          exact ih (e'.mem_freeVars_lt (hΓ a e' (mem_of_heapLookup_eq_some hl)).2 hb)
    exact hnot u hr hw
  have hrem_eq : heapRemove ((next, rhs) :: Γ) next = Γ := by
    rw [← hupd]
    simp only [heapUpdate, heapRemove, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, List.filter_filter]
    have : (fun p : Var × LExpr => (p.1 != next) && (p.1 != next)) = (fun p => p.1 != next) := by
      funext p; exact Bool.and_self _
    rw [this]
    exact heapRemove_of_lookup_none hnone
  have hnr_cons : ∀ u ∈ (LExpr.var w).freeVars, u ∉ ([] : List Var) →
      ¬ HeapReach ((next, rhs) :: Γ) u next := by
    intro u hu _ hr
    simp only [LExpr.freeVars, List.mem_singleton] at hu
    subst hu
    have hnot : ∀ a, HeapReach ((next, rhs) :: Γ) a next → a < next → False := by
      intro a hru hlt
      induction hru using Relation.ReflTransGen.head_induction_on with
      | refl => exact Nat.lt_irrefl next hlt
      | @head a b hdep _ ih =>
          rcases hdep with ⟨e', hl, hb⟩
          have hne : next ≠ a := Nat.ne_of_gt hlt
          rw [heapLookup_cons_ne Γ rhs hne] at hl
          exact ih (e'.mem_freeVars_lt (hΓ a e' (mem_of_heapLookup_eq_some hl)).2 hb)
    exact hnot u hr hw
  have ha_cons : HeapAcyclicExprs ((next, rhs) :: Γ) := by
    intro k e' hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; exact h_rhs_ac
    · exact haΓ k e' htail
  have h := unwind_remove_of_notReach ((next, rhs) :: Γ) [] (.var w) next hnr_cons ha_cons trivial
  rw [hrem_eq] at h
  exact h.symm

/-- Two heaps with identical `heapLookup` everywhere produce identical unwindings. -/
theorem unwind_heap_congr {Γ₁ Γ₂ : Heap} (env : List Var) (e : LExpr)
    (heq : ∀ k, heapLookup Γ₁ k = heapLookup Γ₂ k) :
    unwind Γ₁ env e = unwind Γ₂ env e := by
  fun_induction unwind Γ₁ env e generalizing Γ₂ with
  | case1 Γ₁ env x i hi =>
      rw [unwind_var_env hi]
  | case2 Γ₁ env x hnone rhs hlook ih =>
      have hlook₂ : heapLookup Γ₂ x = some rhs := by rw [← heq x, hlook]
      rw [unwind_var_some hnone hlook₂]
      apply ih
      intro k
      by_cases hkx : k = x
      · subst hkx; simp
      · rw [heapLookup_remove_ne Γ₁ hkx, heapLookup_remove_ne Γ₂ hkx, heq k]
  | case3 Γ₁ env x hnone hlook =>
      have hlook₂ : heapLookup Γ₂ x = none := by rw [← heq x, hlook]
      rw [unwind_var_none hnone hlook₂]
  | case4 Γ₁ env y body ih =>
      rw [unwind_lam]
      exact congrArg CBNExpr.lam (ih heq)
  | case5 Γ₁ env e x ih₁ ih₂ =>
      rw [unwind_app]
      exact congrArg₂ CBNExpr.app (ih₁ heq) (ih₂ heq)
  | case6 Γ₁ env y e₁ e₂ ih₁ ih₂ =>
      rw [unwind_letE]
      exact congrArg₂ (substBVar 0) (ih₁ heq) (ih₂ heq)
  | case7 => simp
  | case8 Γ₁ env e₁ e₂ ih₁ ih₂ =>
      rw [unwind_add]
      exact congrArg₂ CBNExpr.add (ih₁ heq) (ih₂ heq)

/-- **Soundness of Launchbury Call-by-Need w.r.t. Call-by-Name (`needEvalCost_sound_cbn`):**
Every call-by-need evaluation `(Γ, next, e) ⇓ (Δ, next', z)` on a fresh acyclic configuration
refines the heap (`HeapParWH Γ Δ next`) and corresponds to a valid call-by-name evaluation
`CBNEval (unwind Γ [] e) v` whose value `ParWHStar`-refines `unwind Δ [] z`. -/
theorem needEvalCost_sound_cbn {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c)
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic)
    (hac : AcyclicHeap Γ) :
    HeapParWH Γ Δ next ∧ ∃ v, CBNEval (unwind Γ [] e) v ∧ ParWHStar v (unwind Δ [] z) := by
  induction h with
  | lam Γ next y body =>
      simp only [unwind_lam]
      exact ⟨HeapParWH.refl Γ next,
             .lam (unwind Γ [y] body), ⟨1, .lam _⟩, .refl⟩
  | lit Γ next n =>
      simp only [unwind_natLit]
      exact ⟨HeapParWH.refl Γ next, .natLit n, ⟨1, .lit n⟩, .refl⟩
  | @add Γ Δ₁ Δ₂ next next₁ next₂ e₁ e₂ n₁ n₂ c₁ c₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hΔ₁, _⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨haΔ₁, _⟩ := needEvalCost_acyclicExprs h₁ hΓ he.1 haΓ hae.1
      have hacΔ₁ := needEvalCost_preserves_acyclicHeap h₁ hΓ he.1 haΓ hae.1 hac
      obtain ⟨hH₁, v₁, hv₁, hp₁⟩ := ih₁ hΓ he.1 haΓ hae.1 hac
      rw [unwind_natLit] at hp₁
      have hv₁_val : v₁.isVal = true := by rcases hv₁ with ⟨_, hc⟩; exact cbnEvalCost_isVal hc
      have hv₁_eq : v₁ = .natLit n₁ := parWHStar_val_natLit_right hv₁_val hp₁
      subst hv₁_eq
      have hle₁ := needEvalCost_next_le h₁
      obtain ⟨hH₂, v₂, hv₂, hp₂⟩ := ih₂ hΔ₁ (he.2.mono hle₁) haΔ₁ hae.2 hacΔ₁
      rw [unwind_natLit] at hp₂
      have hv₂_val : v₂.isVal = true := by rcases hv₂ with ⟨_, hc⟩; exact cbnEvalCost_isVal hc
      have hv₂_eq : v₂ = .natLit n₂ := parWHStar_val_natLit_right hv₂_val hp₂
      subst hv₂_eq
      have hpar_e₂ : ParWHStar (unwind Γ [] e₂) (unwind Δ₁ [] e₂) :=
        unwind_parWHStar_of_heapParWH hH₁ [] e₂ he.2
      obtain ⟨v₂', hv₂', hp₂'⟩ := parWHStar_cbnEval_backward hpar_e₂ hv₂
      have hv₂'_val : v₂'.isVal = true := by rcases hv₂' with ⟨_, hc⟩; exact cbnEvalCost_isVal hc
      have hv₂'_eq : v₂' = .natLit n₂ := parWHStar_val_natLit_right hv₂'_val hp₂'
      subst hv₂'_eq
      rcases hv₁ with ⟨k₁, hk₁⟩
      rcases hv₂' with ⟨k₂, hk₂⟩
      simp only [unwind_add, unwind_natLit]
      exact ⟨hH₁.trans hH₂ hle₁, .natLit (n₁ + n₂), ⟨1 + k₁ + k₂, .add hk₁ hk₂⟩, .refl⟩
  | @app Γ Δ Θ next next₁ next₂ next₃ e body body' z y x c₁ c₂ h₁ hf h₂ ih₁ ih₂ =>
      obtain ⟨hΔ, hlam⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨haΔ, ha_lam⟩ := needEvalCost_acyclicExprs h₁ hΓ he.1 haΓ hae
      have hacΔ := needEvalCost_preserves_acyclicHeap h₁ hΓ he.1 haΓ hae hac
      obtain ⟨hH₁, vf, hvf, hpf⟩ := ih₁ hΓ he.1 haΓ hae hac
      rw [unwind_lam] at hpf
      have hvf_val : vf.isVal = true := by rcases hvf with ⟨_, hc⟩; exact cbnEvalCost_isVal hc
      obtain ⟨b_cbn, rfl, hpb⟩ := parWHStar_val_lam_right hvf_val hpf
      have hfr_le := freshenBinders_le body next₁
      have hfr_lt := freshenBinders_allVarsLt body next₁ hlam.2
      have hfr_ge := freshenBinders_bindersGe body next₁
      have hfr_ac := freshenBinders_acyclic body next₁ hlam.2 ha_lam
      have hfr_unw := unwind_freshenBinders Δ [y] body next₁ ha_lam hlam.2
      rw [hf] at hfr_le hfr_lt hfr_ge hfr_ac hfr_unw
      have hle₁ := needEvalCost_next_le h₁
      have hx_lt1 : x < next₁ := Nat.lt_of_lt_of_le he.2 hle₁
      have hx_lt2 : x < next₂ := Nat.lt_of_lt_of_le hx_lt1 hfr_le
      have hsub_ac : (substVar body' y x).acyclic :=
        substVar_acyclic hfr_ac (Or.inr ⟨next₁, hfr_ge, hx_lt1⟩)
      obtain ⟨hH₂, v₂, hv₂, hp₂⟩ :=
        ih₂ (hΔ.mono hfr_le) (substVar_allVarsLt hfr_lt hx_lt2) haΔ hsub_ac hacΔ
      have hunw_sub : unwind Δ [] (substVar body' y x) =
          substBVar 0 (unwind Δ [] (.var x)) (unwind Δ [y] body) := by
        rw [unwind_substVar_eq_substBVar Δ [] body' y x hfr_ac
              (Or.inr ⟨next₁, hfr_ge, hx_lt1⟩) (by simp) (by simp),
            List.nil_append, List.length_nil, hfr_unw]
      have hpar_arg : ParWHStar (unwind Γ [] (.var x)) (unwind Δ [] (.var x)) := hH₁ x he.2
      have hpar_body : ParWHStar (substBVar 0 (unwind Γ [] (.var x)) b_cbn)
          (unwind Δ [] (substVar body' y x)) := by
        rw [hunw_sub]
        exact parWHStar_substBVar hpar_arg hpb
      obtain ⟨v₁, hv₁, hp₁⟩ := parWHStar_cbnEval_backward hpar_body hv₂
      rcases hvf with ⟨k₁, hk₁⟩
      rcases hv₁ with ⟨k₂, hk₂⟩
      refine ⟨hH₁.trans hH₂ (Nat.le_trans hle₁ hfr_le), v₁, ?_, hp₁.trans hp₂⟩
      rw [unwind_app]
      exact ⟨1 + k₁ + k₂, .app hk₁ hk₂⟩
  | @var Γ Δ next next' x e z c hlook h₁ ih =>
      have hmem := mem_of_heapLookup_eq_some hlook
      have ⟨hx_lt, he_lt⟩ := hΓ x e hmem
      have ha_e := haΓ x e hmem
      obtain ⟨hH, v, hv, hp⟩ := ih (hΓ.remove x) he_lt (haΓ.remove x) ha_e (hac.remove x)
      obtain ⟨haΔ, haz⟩ := needEvalCost_acyclicExprs h₁ (hΓ.remove x) he_lt (haΓ.remove x) ha_e
      have hnr_self := hac.not_exprReaches_self hlook
      obtain ⟨hx_none, hz_nr, _⟩ :=
        needEvalCost_preserves_notReach h₁ (hΓ.remove x) he_lt hx_lt
          (heapLookup_remove_self Γ x) hnr_self
      have hunw_z : unwind (heapUpdate Δ x z) [] z = unwind Δ [] z := by
        rw [unwind_update_eq_substFVar Δ [] z x z hx_none hz_nr haΔ haz haz]
        have hnotx : x ∉ (unwind Δ [] z).fvars := by
          intro hxm
          obtain ⟨u, hu, _, hr⟩ := mem_fvars_unwind_imp Δ [] z haΔ haz hxm
          exact hz_nr ⟨u, hu, hr⟩
        exact substFVar_of_not_mem hnotx
      have hpar_x : ParWHStar (unwind (heapRemove Γ x) [] e) (unwind Δ [] z) :=
        (parWHStar_of_cbnEval hv).trans hp
      refine ⟨?_, v, ?_, hunw_z ▸ hp⟩
      · intro w hw
        have hΓ_congr : ∀ k, heapLookup Γ k = heapLookup (heapUpdate (heapRemove Γ x) x e) k := by
          intro k
          by_cases hkx : k = x
          · subst hkx; simp [hlook]
          · rw [heapLookup_update_ne _ e hkx, heapLookup_remove_ne Γ hkx]
        have hunw_Γ_w : unwind Γ [] (.var w) =
            substFVar x (unwind (heapRemove Γ x) [] e) (unwind (heapRemove Γ x) [] (.var w)) := by
          rw [unwind_heap_congr [] (.var w) hΓ_congr]
          exact unwind_update_eq_substFVar (heapRemove Γ x) [] (.var w) x e
            (heapLookup_remove_self Γ x) hnr_self (haΓ.remove x) ha_e trivial
        have hunw_Δ_w : unwind (heapUpdate Δ x z) [] (.var w) =
            substFVar x (unwind Δ [] z) (unwind Δ [] (.var w)) :=
          unwind_update_eq_substFVar Δ [] (.var w) x z hx_none hz_nr haΔ haz trivial
        rw [hunw_Γ_w, hunw_Δ_w]
        exact parWHStar_substFVar (unwind_closedAt (heapRemove Γ x) [] e) hpar_x (hH w hw)
      · rw [unwind_var_some (by rfl) hlook]
        exact hv
  | @letE Γ Δ next next' y e₁ e₂ z c h₁ ih =>
      have hΓ₁ : HeapAllVarsLt (next + 1) ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨Nat.lt_succ_self _,
                 substVar_allVarsLt (he.2.1.mono (Nat.le_succ _)) (Nat.lt_succ_self _)⟩
        · exact hΓ.mono (Nat.le_succ next) k e' htail
      have he₂' : (substVar e₂ y next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he.2.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have ha₁' : (substVar e₁ y next).acyclic := substVar_acyclic hae.2.1 (Or.inl he.2.1)
      have ha₂' : (substVar e₂ y next).acyclic := substVar_acyclic hae.2.2 (Or.inl he.2.2)
      have haΓ₁ : HeapAcyclicExprs ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; exact ha₁'
        · exact haΓ k e' htail
      have hnone : heapLookup Γ next = none := heapLookup_eq_none_of_ge hΓ (Nat.le_refl next)
      have hnr : ¬ ExprReaches Γ (substVar e₁ y next) next := by
        rintro ⟨u, hu, hr⟩
        have hult : u < next := by
          rcases mem_freeVars_substVar_subset hu with ⟨rfl, hy1⟩ | ⟨hu1, _⟩
          · exact absurd hy1 hae.1
          · exact e₁.mem_freeVars_lt he.2.1 hu1
        have hnot : ∀ w, HeapReach Γ w next → w < next → False := by
          intro w hru hlt
          induction hru using Relation.ReflTransGen.head_induction_on with
          | refl => exact Nat.lt_irrefl next hlt
          | @head a b hdep _ ih' =>
              rcases hdep with ⟨e', hl, hb⟩
              exact ih' (e'.mem_freeVars_lt (hΓ a e' (mem_of_heapLookup_eq_some hl)).2 hb)
        exact hnot u hr hult
      have hupd_eq : heapUpdate Γ next (substVar e₁ y next) = (next, substVar e₁ y next) :: Γ := by
        simp [heapUpdate, heapRemove_of_lookup_none hnone]
      have hac₁ : AcyclicHeap ((next, substVar e₁ y next) :: Γ) := by
        rw [← hupd_eq]
        exact acyclicHeap_update_of_not_reaches hac hnone hnr
      obtain ⟨hH₁, v, hv, hp⟩ := ih hΓ₁ he₂' haΓ₁ ha₂' hac₁
      have hunw_let : unwind ((next, substVar e₁ y next) :: Γ) [] (substVar e₂ y next) =
          unwind Γ [] (.letE y e₁ e₂) := by
        rw [unwind_substVar_eq_substBVar _ [] e₂ y next hae.2.2 (Or.inl he.2.2) (by simp) (by simp),
            List.nil_append, List.length_nil]
        have hrem_p : heapRemove ((next, substVar e₁ y next) :: Γ) next = Γ := by
          rw [← hupd_eq]
          simp only [heapUpdate, heapRemove, List.filter_cons, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, List.filter_filter]
          have : (fun p : Var × LExpr => (p.1 != next) && (p.1 != next)) =
              (fun p => p.1 != next) := by funext p; exact Bool.and_self _
          rw [this]
          exact heapRemove_of_lookup_none hnone
        have hunw_p : unwind ((next, substVar e₁ y next) :: Γ) [] (.var next) =
            unwind Γ [] e₁ := by
          rw [unwind_var_some (by rfl) (heapLookup_cons_self _ _ _), hrem_p,
              substVar_of_not_mem_freeVars hae.1]
        have hunw_e₂ : unwind ((next, substVar e₁ y next) :: Γ) [y] e₂ = unwind Γ [y] e₂ := by
          rw [← hupd_eq, unwind_update_eq_substFVar Γ [y] e₂ next (substVar e₁ y next)
                hnone hnr haΓ ha₁' hae.2.2]
          have hnot_p : next ∉ (unwind Γ [y] e₂).fvars := by
            intro hmem
            obtain ⟨u, hu, _, hr⟩ := mem_fvars_unwind_imp Γ [y] e₂ haΓ hae.2.2 hmem
            have hult : u < next := e₂.mem_freeVars_lt he.2.2 hu
            have hnot : ∀ w, HeapReach Γ w next → w < next → False := by
              intro w hru hlt
              induction hru using Relation.ReflTransGen.head_induction_on with
              | refl => exact Nat.lt_irrefl next hlt
              | @head a b hdep _ ih' =>
                  rcases hdep with ⟨e', hl, hb⟩
                  exact ih' (e'.mem_freeVars_lt (hΓ a e' (mem_of_heapLookup_eq_some hl)).2 hb)
            exact hnot u hr hult
          exact substFVar_of_not_mem hnot_p
        rw [hunw_p, hunw_e₂, unwind_letE]
      refine ⟨fun w hw => ?_, v, hunw_let ▸ hv, hp⟩
      rw [← unwind_cons_fresh_var hΓ haΓ ha₁' w hw]
      exact hH₁ w (Nat.lt_succ_of_lt hw)

/-- Soundness corollary at observable `Nat` results: if call-by-need produces `natLit n`,
then call-by-name produces the exact same `natLit n`. -/
theorem needEval_sound_cbn_nat {Γ Δ : Heap} {next next' : Nat} {e : LExpr} {n : Nat}
    (h : NeedEval Γ next e Δ next' (.natLit n))
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic)
    (hac : AcyclicHeap Γ) :
    CBNEval (unwind Γ [] e) (.natLit n) := by
  rcases h with ⟨c, hc⟩
  obtain ⟨_, v, hv, hp⟩ := needEvalCost_sound_cbn hc hΓ he haΓ hae hac
  rw [unwind_natLit] at hp
  have hval : v.isVal = true := by rcases hv with ⟨_, hcv⟩; exact cbnEvalCost_isVal hcv
  have heq : v = .natLit n := parWHStar_val_natLit_right hval hp
  exact heq ▸ hv

/-! ## Head-Expansion Rank (`headRank`, `heapRank`) and Completeness of Call-by-Need -/

/-- Structural head-expansion step count of `e` under variable rank assignment `ρ`,
counting head `var` dereferences and `letE` allocations before reaching `lam`/`lit`/`app`/`add`. -/
def headRank (ρ : Var → Nat) : LExpr → Nat
  | .var x => ρ x
  | .letE y e₁ e₂ => 1 + headRank (fun v => if v = y then 1 + headRank ρ e₁ else ρ v) e₂
  | _ => 0

set_option linter.unusedVariables false in
/-- Heap rank assignment `heapRank Γ x` counting head dereferences starting from `x` in `Γ`. -/
def heapRank (Γ : Heap) (x : Var) : Nat :=
  match h : heapLookup Γ x with
  | none => 0
  | some rhs => 1 + headRank (heapRank (heapRemove Γ x)) rhs
termination_by Γ.length
decreasing_by exact heapRemove_length_lt h

/-- Unfolding lemma for `heapRank` on an unbound variable. -/
@[simp] theorem heapRank_none {Γ : Heap} {x : Var} (h : heapLookup Γ x = none) :
    heapRank Γ x = 0 := by
  rw [heapRank]; split
  · rfl
  · next _ h' => rw [h] at h'; cases h'

/-- Unfolding lemma for `heapRank` on a bound variable. -/
@[simp] theorem heapRank_some {Γ : Heap} {x : Var} {rhs : LExpr} (h : heapLookup Γ x = some rhs) :
    heapRank Γ x = 1 + headRank (heapRank (heapRemove Γ x)) rhs := by
  rw [heapRank]; split
  · next h' => rw [h] at h'; cases h'
  · next rhs' h' => rw [h] at h'; injection h' with heq; subst heq; rfl

/-- `headRank` only depends on `ρ` at variables strictly below `bound` when `e.allVarsLt bound`. -/
theorem headRank_congr_lt {ρ₁ ρ₂ : Var → Nat} {e : LExpr} {bound : Nat}
    (he : e.allVarsLt bound) (h : ∀ v, v < bound → ρ₁ v = ρ₂ v) :
    headRank ρ₁ e = headRank ρ₂ e := by
  induction e generalizing ρ₁ ρ₂ with
  | var x => exact h x he
  | letE y e₁ e₂ ih₁ ih₂ =>
      simp only [headRank]
      congr 1
      apply ih₂ he.2.2
      intro v hv
      by_cases hvy : v = y
      · simp [hvy, ih₁ he.2.1 h]
      · simp [hvy, h v hv]
  | _ => rfl

/-- `headRank` only depends on `ρ` at the free variables of `e` (when `e` is acyclic). -/
theorem headRank_congr_freeVars {ρ₁ ρ₂ : Var → Nat} {e : LExpr}
    (hae : e.acyclic) (h : ∀ v, v ∈ e.freeVars → ρ₁ v = ρ₂ v) :
    headRank ρ₁ e = headRank ρ₂ e := by
  induction e generalizing ρ₁ ρ₂ with
  | var x => exact h x (List.mem_singleton_self _)
  | letE y e₁ e₂ ih₁ ih₂ =>
      simp only [headRank]
      congr 1
      apply ih₂ hae.2.2
      intro v hv
      by_cases hvy : v = y
      · subst hvy
        simp only [↓reduceIte]
        congr 1
        apply ih₁ hae.2.1
        intro u hu
        have huy : u ≠ v := fun heq => hae.1 (heq ▸ hu)
        exact h u (by simp [LExpr.freeVars, hu, huy])
      · simp [hvy, h v (by simp [LExpr.freeVars, hv, hvy])]
  | _ => rfl

/-- `headRank` commutes with substituting a fresh variable `p` (`e.allVarsLt p`) for `y`
on acyclic expressions. -/
theorem headRank_substVar {ρ : Var → Nat} {e : LExpr} {y p : Var}
    (hae : e.acyclic) (he : e.allVarsLt p) :
    headRank ρ (substVar e y p) =
      headRank (fun v => if v = y then ρ p else ρ v) e := by
  induction e generalizing ρ with
  | var z =>
      by_cases hzy : z = y <;> simp [substVar, hzy, headRank]
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, headRank]
        congr 1
        apply headRank_congr_lt he.2.2
        intro v _
        by_cases hvz : v = z
        · subst hvz
          simp only [↓reduceIte]
          congr 1
          apply headRank_congr_freeVars hae.2.1
          intro u hu
          have huz : u ≠ v := fun heq => hae.1 (heq ▸ hu)
          simp [huz]
        · simp [hvz]
      · have hzp : z ≠ p := Nat.ne_of_lt he.1
        simp only [substVar, hzy, ↓reduceIte, headRank]
        congr 1
        rw [ih₂ hae.2.2 he.2.2]
        apply headRank_congr_lt he.2.2
        intro v _
        by_cases hvy : v = y
        · subst hvy
          have hvz : v ≠ z := Ne.symm hzy
          simp [hvz, Ne.symm hzp]
        · by_cases hvz : v = z
          · subst hvz
            simp [hvy, ih₁ hae.2.1 he.2.1]
          · simp [hvy, hvz]
  | lam z b => by_cases hzy : z = y <;> simp [substVar, hzy, headRank]
  | app _ _ => rfl
  | natLit _ => rfl
  | add _ _ => rfl

/-- Extending a heap `Γ` (`HeapAllVarsLt next Γ`) with a fresh binding `(next, rhs)` does not
change `heapRank` on any variable `v < next`. -/
theorem heapRank_cons_fresh {Γ : Heap} {next : Nat} {rhs : LExpr}
    (hΓ : HeapAllVarsLt next Γ) (v : Var) (hv : v < next) :
    heapRank ((next, rhs) :: Γ) v = heapRank Γ v := by
  induction hlen : Γ.length using Nat.strongRecOn generalizing Γ v with
  | ind n ih =>
      have hne : next ≠ v := Nat.ne_of_gt hv
      cases hlook : heapLookup Γ v with
      | none =>
          rw [heapRank_none (by rw [heapLookup_cons_ne Γ rhs hne, hlook]), heapRank_none hlook]
      | some e_v =>
          have hlook' : heapLookup ((next, rhs) :: Γ) v = some e_v := by
            rw [heapLookup_cons_ne Γ rhs hne, hlook]
          rw [heapRank_some hlook', heapRank_some hlook]
          have hrem : heapRemove ((next, rhs) :: Γ) v = (next, rhs) :: heapRemove Γ v := by
            simp [heapRemove, bne_iff_ne.mpr hne]
          have hlt : (heapRemove Γ v).length < n := hlen ▸ heapRemove_length_lt hlook
          have hev_lt := (hΓ v e_v (mem_of_heapLookup_eq_some hlook)).2
          rw [hrem]
          congr 1
          apply headRank_congr_lt hev_lt
          intro u hu
          exact ih _ hlt (hΓ.remove v) u hu rfl

/-- Exact head-rank decrease for `var`: dereferencing `x ↦ rhs` decreases `headRank` by `1`. -/
theorem headRank_var_lt {Γ : Heap} {x : Var} {rhs : LExpr} (hl : heapLookup Γ x = some rhs) :
    headRank (heapRank (heapRemove Γ x)) rhs < headRank (heapRank Γ) (.var x) := by
  rw [headRank, heapRank_some hl]
  omega

/-- **Completeness of Launchbury Call-by-Need w.r.t. Call-by-Name (`cbnEval_complete_need`):**
If a well-formed acyclic configuration `(Γ, next, e)` unwinds to a term that evaluates in
call-by-name to value `v`, then call-by-need terminates on `(Γ, next, e)` yielding `(Δ, next', z)`
with `ParWHStar v (unwind Δ [] z)`. -/
theorem cbnEval_complete_need :
    ∀ (n r : Nat) (Γ : Heap) (next : Nat) (e : LExpr) (v : CBNExpr),
      headRank (heapRank Γ) e = r →
      HeapAllVarsLt next Γ → e.allVarsLt next →
      HeapAcyclicExprs Γ → e.acyclic → AcyclicHeap Γ →
      WHStepN n (unwind Γ [] e) v → v.isVal = true →
      ∃ Δ next' z c, NeedEvalCost Γ next e Δ next' z c ∧ ParWHStar v (unwind Δ [] z) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih_r =>
          intro Γ next e v hr hΓ he haΓ hae hac hwh hv
          cases e with
          | lam y body =>
              rw [unwind_lam] at hwh
              cases hwh with
              | zero =>
                  exact ⟨Γ, next, .lam y body, 1, .lam Γ next y body, by rw [unwind_lam]⟩
              | succ hs _ => cases hs
          | natLit k =>
              rw [unwind_natLit] at hwh
              cases hwh with
              | zero =>
                  exact ⟨Γ, next, .natLit k, 1, .lit Γ next k, by rw [unwind_natLit]⟩
              | succ hs _ => cases hs
          | var x =>
              cases hlook : heapLookup Γ x with
              | none =>
                  rw [unwind_var_none (by rfl) hlook] at hwh
                  cases hwh with
                  | zero => cases hv
                  | succ hs _ => cases hs
              | some rhs =>
                  have hmem := mem_of_heapLookup_eq_some hlook
                  have ⟨hx_lt, hrhs_lt⟩ := hΓ x rhs hmem
                  have ha_rhs := haΓ x rhs hmem
                  rw [unwind_var_some (by rfl) hlook] at hwh
                  have hr_lt : headRank (heapRank (heapRemove Γ x)) rhs < r :=
                    hr ▸ headRank_var_lt hlook
                  obtain ⟨Δ, next', z, c, hneed, hp⟩ :=
                    ih_r _ hr_lt (heapRemove Γ x) next rhs v rfl
                      (hΓ.remove x) hrhs_lt (haΓ.remove x) ha_rhs (hac.remove x) hwh hv
                  have hstep : NeedEvalCost Γ next (.var x) (heapUpdate Δ x z) next' z (1 + c) :=
                    .var hlook hneed
                  obtain ⟨_, v', hv', hp'⟩ := needEvalCost_sound_cbn hstep hΓ he haΓ hae hac
                  have hv_cbn : CBNEval (unwind Γ [] (.var x)) v := by
                    rw [unwind_var_some (by rfl) hlook]
                    exact whStepN_to_cbnEval hwh hv
                  have heqv : v' = v := cbnEval_det hv' hv_cbn
                  exact ⟨heapUpdate Δ x z, next', z, 1 + c, hstep, heqv ▸ hp'⟩
          | letE y e₁ e₂ =>
              have hΓ₁ : HeapAllVarsLt (next + 1) ((next, substVar e₁ y next) :: Γ) := by
                intro k e' hmem
                rcases List.mem_cons.mp hmem with hhead | htail
                · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
                  exact ⟨Nat.lt_succ_self _,
                         substVar_allVarsLt (he.2.1.mono (Nat.le_succ _)) (Nat.lt_succ_self _)⟩
                · exact hΓ.mono (Nat.le_succ next) k e' htail
              have he₂' : (substVar e₂ y next).allVarsLt (next + 1) :=
                substVar_allVarsLt (he.2.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
              have ha₁' : (substVar e₁ y next).acyclic := substVar_acyclic hae.2.1 (Or.inl he.2.1)
              have ha₂' : (substVar e₂ y next).acyclic := substVar_acyclic hae.2.2 (Or.inl he.2.2)
              have haΓ₁ : HeapAcyclicExprs ((next, substVar e₁ y next) :: Γ) := by
                intro k e' hmem
                rcases List.mem_cons.mp hmem with hhead | htail
                · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; exact ha₁'
                · exact haΓ k e' htail
              have hnone : heapLookup Γ next = none :=
                heapLookup_eq_none_of_ge hΓ (Nat.le_refl next)
              have hnr : ¬ ExprReaches Γ (substVar e₁ y next) next := by
                rintro ⟨u, hu, hru⟩
                have hult : u < next := by
                  rcases mem_freeVars_substVar_subset hu with ⟨rfl, hy1⟩ | ⟨hu1, _⟩
                  · exact absurd hy1 hae.1
                  · exact e₁.mem_freeVars_lt he.2.1 hu1
                have hnot : ∀ w, HeapReach Γ w next → w < next → False := by
                  intro w hrw hlt
                  induction hrw using Relation.ReflTransGen.head_induction_on with
                  | refl => exact Nat.lt_irrefl next hlt
                  | @head a b hdep _ ih' =>
                      rcases hdep with ⟨e', hl, hb⟩
                      exact ih' (e'.mem_freeVars_lt (hΓ a e' (mem_of_heapLookup_eq_some hl)).2 hb)
                exact hnot u hru hult
              have hupd_eq : heapUpdate Γ next (substVar e₁ y next) =
                  (next, substVar e₁ y next) :: Γ := by
                simp [heapUpdate, heapRemove_of_lookup_none hnone]
              have hac₁ : AcyclicHeap ((next, substVar e₁ y next) :: Γ) := by
                rw [← hupd_eq]
                exact acyclicHeap_update_of_not_reaches hac hnone hnr
              have hrem_p : heapRemove ((next, substVar e₁ y next) :: Γ) next = Γ := by
                rw [← hupd_eq]
                simp only [heapUpdate, heapRemove, List.filter_cons, bne_self_eq_false,
                  Bool.false_eq_true, ↓reduceIte, List.filter_filter]
                have : (fun p : Var × LExpr => (p.1 != next) && (p.1 != next)) =
                    (fun p => p.1 != next) := by funext p; exact Bool.and_self _
                rw [this]
                exact heapRemove_of_lookup_none hnone
              have hunw_let : unwind ((next, substVar e₁ y next) :: Γ) [] (substVar e₂ y next) =
                  unwind Γ [] (.letE y e₁ e₂) := by
                rw [unwind_substVar_eq_substBVar _ [] e₂ y next hae.2.2
                      (Or.inl he.2.2) (by simp) (by simp),
                    List.nil_append, List.length_nil]
                have hunw_p : unwind ((next, substVar e₁ y next) :: Γ) [] (.var next) =
                    unwind Γ [] e₁ := by
                  rw [unwind_var_some (by rfl) (heapLookup_cons_self _ _ _), hrem_p,
                      substVar_of_not_mem_freeVars hae.1]
                have hunw_e₂ : unwind ((next, substVar e₁ y next) :: Γ) [y] e₂ =
                    unwind Γ [y] e₂ := by
                  rw [← hupd_eq, unwind_update_eq_substFVar Γ [y] e₂ next (substVar e₁ y next)
                        hnone hnr haΓ ha₁' hae.2.2]
                  have hnot_p : next ∉ (unwind Γ [y] e₂).fvars := by
                    intro hmem
                    obtain ⟨u, hu, _, hru⟩ := mem_fvars_unwind_imp Γ [y] e₂ haΓ hae.2.2 hmem
                    have hult : u < next := e₂.mem_freeVars_lt he.2.2 hu
                    have hnot : ∀ w, HeapReach Γ w next → w < next → False := by
                      intro w hrw hlt
                      induction hrw using Relation.ReflTransGen.head_induction_on with
                      | refl => exact Nat.lt_irrefl next hlt
                      | @head a b hdep _ ih' =>
                          rcases hdep with ⟨e', hl, hb⟩
                          exact ih' (e'.mem_freeVars_lt (hΓ a e' (mem_of_heapLookup_eq_some hl)).2 hb)
                    exact hnot u hru hult
                  exact substFVar_of_not_mem hnot_p
                rw [hunw_p, hunw_e₂, unwind_letE]
              have hr_let : headRank (heapRank ((next, substVar e₁ y next) :: Γ))
                  (substVar e₂ y next) < r := by
                rw [← hr, headRank_substVar hae.2.2 he.2.2]
                have hrank_next : heapRank ((next, substVar e₁ y next) :: Γ) next =
                    1 + headRank (heapRank Γ) e₁ := by
                  rw [heapRank_some (heapLookup_cons_self _ _ _), hrem_p,
                      substVar_of_not_mem_freeVars hae.1]
                have hcongr : headRank (fun v => if v = y then
                      heapRank ((next, substVar e₁ y next) :: Γ) next
                      else heapRank ((next, substVar e₁ y next) :: Γ) v) e₂ =
                    headRank (fun v => if v = y then 1 + headRank (heapRank Γ) e₁
                      else heapRank Γ v) e₂ := by
                  apply headRank_congr_lt he.2.2
                  intro u hu
                  by_cases huy : u = y
                  · simp only [huy, ↓reduceIte, hrank_next]
                  · simp only [huy, ↓reduceIte, heapRank_cons_fresh hΓ u hu]
                rw [hcongr, headRank]
                omega
              obtain ⟨Δ, next', z, c, hneed, hp⟩ :=
                ih_r _ hr_let ((next, substVar e₁ y next) :: Γ) (next + 1) (substVar e₂ y next) v
                  rfl hΓ₁ he₂' haΓ₁ ha₂' hac₁ (hunw_let.symm ▸ hwh) hv
              exact ⟨Δ, next', z, 1 + c, .letE hneed, hp⟩
          | add e₁ e₂ =>
              rw [unwind_add] at hwh
              obtain ⟨n₁, n₂, k₁, k₂, rfl, hn₁, hn₂, rfl⟩ := whStepN_add_inv hwh hv
              obtain ⟨Δ₁, next₁, z₁, c₁, hneed₁, hp₁⟩ :=
                ih_n n₁ (by omega) _ Γ next e₁ (.natLit k₁) rfl hΓ he.1 haΓ hae.1 hac hn₁ rfl
              have hz₁_eq : z₁ = .natLit k₁ := by
                have hval := needEvalCost_isVal hneed₁
                cases z₁ <;> simp [LExpr.isVal] at hval
                · have := parWHStar_natLit_left hp₁; rw [unwind_lam] at this; cases this
                · have := parWHStar_natLit_left hp₁
                  rw [unwind_natLit] at this
                  injection this with hn
                  exact congrArg LExpr.natLit hn
              subst hz₁_eq
              obtain ⟨hΔ₁, _⟩ := needEvalCost_allVarsLt hneed₁ hΓ he.1
              obtain ⟨haΔ₁, _⟩ := needEvalCost_acyclicExprs hneed₁ hΓ he.1 haΓ hae.1
              have hacΔ₁ := needEvalCost_preserves_acyclicHeap hneed₁ hΓ he.1 haΓ hae.1 hac
              obtain ⟨hH₁, _, _, _⟩ := needEvalCost_sound_cbn hneed₁ hΓ he.1 haΓ hae.1 hac
              have hpar_e₂ : ParWHStar (unwind Γ [] e₂) (unwind Δ₁ [] e₂) :=
                unwind_parWHStar_of_heapParWH hH₁ [] e₂ he.2
              obtain ⟨n₂', v₂, hle₂, hn₂', hv₂, hpv₂⟩ :=
                parWHStar_whStepN_forward hn₂ rfl hpar_e₂
              have hv₂_eq : v₂ = .natLit k₂ := parWHStar_natLit_left hpv₂
              subst hv₂_eq
              have hle_next := needEvalCost_next_le hneed₁
              obtain ⟨Δ₂, next₂, z₂, c₂, hneed₂, hp₂⟩ :=
                ih_n n₂' (by omega) _ Δ₁ next₁ e₂ (.natLit k₂) rfl
                  hΔ₁ (he.2.mono hle_next) haΔ₁ hae.2 hacΔ₁ hn₂' rfl
              have hz₂_eq : z₂ = .natLit k₂ := by
                have hval := needEvalCost_isVal hneed₂
                cases z₂ <;> simp [LExpr.isVal] at hval
                · have := parWHStar_natLit_left hp₂; rw [unwind_lam] at this; cases this
                · have := parWHStar_natLit_left hp₂
                  rw [unwind_natLit] at this
                  injection this with hn
                  exact congrArg LExpr.natLit hn
              subst hz₂_eq
              exact ⟨Δ₂, next₂, .natLit (k₁ + k₂), 1 + c₁ + c₂, .add hneed₁ hneed₂,
                     by rw [unwind_natLit]⟩
          | app e₁ x =>
              rw [unwind_app] at hwh
              obtain ⟨n₁, n₂, b_cbn, rfl, hn₁, hn₂⟩ := whStepN_app_inv hwh hv
              obtain ⟨Δ, next₁, z₁, c₁, hneed₁, hp₁⟩ :=
                ih_n n₁ (by omega) _ Γ next e₁ (.lam b_cbn) rfl hΓ he.1 haΓ hae hac hn₁ rfl
              obtain ⟨hΔ, hz₁_lt⟩ := needEvalCost_allVarsLt hneed₁ hΓ he.1
              obtain ⟨haΔ, hz₁_ac⟩ := needEvalCost_acyclicExprs hneed₁ hΓ he.1 haΓ hae
              have hacΔ := needEvalCost_preserves_acyclicHeap hneed₁ hΓ he.1 haΓ hae hac
              obtain ⟨hH₁, _, _, _⟩ := needEvalCost_sound_cbn hneed₁ hΓ he.1 haΓ hae hac
              have hval₁ := needEvalCost_isVal hneed₁
              cases z₁ with
              | natLit _ =>
                  obtain ⟨_, heq, _⟩ := parWHStar_lam_left hp₁
                  rw [unwind_natLit] at heq; cases heq
              | lam y body =>
                  obtain ⟨b₂, hb₂_eq, hpb⟩ := parWHStar_lam_left hp₁
                  rw [unwind_lam] at hb₂_eq
                  injection hb₂_eq with hb₂_eq'
                  subst hb₂_eq'
                  cases hf : freshenBinders body next₁ with
                  | mk body' next₂ =>
                      have hfr_le := freshenBinders_le body next₁
                      have hfr_lt := freshenBinders_allVarsLt body next₁ hz₁_lt.2
                      have hfr_ge := freshenBinders_bindersGe body next₁
                      have hfr_ac := freshenBinders_acyclic body next₁ hz₁_lt.2 hz₁_ac
                      have hfr_unw := unwind_freshenBinders Δ [y] body next₁ hz₁_ac hz₁_lt.2
                      rw [hf] at hfr_le hfr_lt hfr_ge hfr_ac hfr_unw
                      have hle₁ := needEvalCost_next_le hneed₁
                      have hx_lt1 : x < next₁ := Nat.lt_of_lt_of_le he.2 hle₁
                      have hx_lt2 : x < next₂ := Nat.lt_of_lt_of_le hx_lt1 hfr_le
                      have hsub_ac : (substVar body' y x).acyclic :=
                        substVar_acyclic hfr_ac (Or.inr ⟨next₁, hfr_ge, hx_lt1⟩)
                      have hunw_sub : unwind Δ [] (substVar body' y x) =
                          substBVar 0 (unwind Δ [] (.var x)) (unwind Δ [y] body) := by
                        rw [unwind_substVar_eq_substBVar Δ [] body' y x hfr_ac
                              (Or.inr ⟨next₁, hfr_ge, hx_lt1⟩) (by simp) (by simp),
                            List.nil_append, List.length_nil, hfr_unw]
                      have hpar_body : ParWHStar (substBVar 0 (unwind Γ [] (.var x)) b_cbn)
                          (unwind Δ [] (substVar body' y x)) := by
                        rw [hunw_sub]
                        exact parWHStar_substBVar (hH₁ x he.2) hpb
                      obtain ⟨n₂', v₂, hle₂, hn₂', hv₂, hpv₂⟩ :=
                        parWHStar_whStepN_forward hn₂ hv hpar_body
                      obtain ⟨Θ, next₃, z, c₂, hneed₂, hp₂⟩ :=
                        ih_n n₂' (by omega) _ Δ next₂ (substVar body' y x) v₂ rfl
                          (hΔ.mono hfr_le) (substVar_allVarsLt hfr_lt hx_lt2)
                          haΔ hsub_ac hacΔ hn₂' hv₂
                      exact ⟨Θ, next₃, z, 1 + c₁ + c₂, .app hneed₁ hf hneed₂, hpv₂.trans hp₂⟩
              | _ => simp [LExpr.isVal] at hval₁

/-- Completeness corollary at observable `Nat` results: if call-by-name produces `natLit n`,
then call-by-need terminates with the exact same `natLit n`. -/
theorem cbnEval_complete_need_nat {Γ : Heap} {next : Nat} {e : LExpr} {n : Nat}
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic) (hac : AcyclicHeap Γ)
    (hcbn : CBNEval (unwind Γ [] e) (.natLit n)) :
    ∃ Δ next' c, NeedEvalCost Γ next e Δ next' (.natLit n) c := by
  obtain ⟨steps, hwh, _⟩ := cbnEval_to_whStepN hcbn
  obtain ⟨Δ, next', z, c, hneed, hp⟩ :=
    cbnEval_complete_need steps (headRank (heapRank Γ) e) Γ next e (.natLit n) rfl
      hΓ he haΓ hae hac hwh rfl
  have hz_eq : z = .natLit n := by
    have hval := needEvalCost_isVal hneed
    cases z <;> simp [LExpr.isVal] at hval
    · have := parWHStar_natLit_left hp; rw [unwind_lam] at this; cases this
    · have := parWHStar_natLit_left hp
      rw [unwind_natLit] at this
      injection this with hn
      exact congrArg LExpr.natLit hn
  subst hz_eq
  exact ⟨Δ, next', c, hneed⟩

end PNP.Launchbury93CBNConnectionCore





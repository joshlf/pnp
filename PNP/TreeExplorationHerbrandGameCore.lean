/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multi-Alternation (`k`-Round) Tree-Exploration Herbrand Game Core

This module formalizes the exact `k`-round tree-exploration Herbrand game for bounded alternating
first-order formulas:
```text
∀ x, ∃ y₁ ≤ t₁(x) ∀ x₁ ≤ s₁(x, y₁) ⋯ ∃ yₖ ≤ tₖ ∀ xₖ ≤ sₖ ϕ(x, y₁, x₁, …, yₖ, xₖ)
```
following J. Li & I. C. Oliveira, *"Unprovability of Strong Complexity Lower Bounds in Bounded
Arithmetic"*, *STOC 2023*, pp. 1051–1057 (`doi:10.1145/3564246.3585144`, Theorem 1.6 / 3.1).

## Main Components

1. **Bounded Alternating Formulas (`Section 1`):**
   - `leAt`, `BoundedAlternation`, `prefixFrom`, `BoundedAlternation.toFormula`, and
     `BoundedAlternation.toSentence`, preserving Mathlib's de Bruijn variable indexing (`x` in
     `Fin 1`, `yᵢ₊₁` at bounded index `2 * i`, `xᵢ₊₁` at bounded index `2 * i + 1`).
   - Exact semantic unfolding lemmas (`realize_leAt`, `realize_prefixFrom_succ`,
     `realize_toSentence`).
2. **Tree-Exploration `QuasiStrategy` & Play Semantics (`Section 2`):**
   - `QuasiStrategy` (`length`, `move`, `parent`), history encoding `h (2 * i)` (truthifier move)
     and `h (2 * i + 1)` (falsifier answer), node `depth`, root-to-node transcript `path`,
     `TruthifierValid`, `FalsifierValid`, `IsWinningNode`, `IsStrategy`, and
     `IsUniversalWinning`.
   - Exact history and path invariance lemmas (`history_even`, `history_odd`, `path_succ_lt`,
     `path_snoc_eq`).
3. **Structural `k = 1` Collapse to Linear KPT (`Section 3`):**
   - `quasiStrategy_k1_parent_eq_zero`: when `k = 1`, every valid `QuasiStrategy` extends only
     the root node `0`, collapsing the exploration tree to a flat `ℓ`-round KPT star.
4. **Backtracking vs. Non-Backtracking Separation at `k = 2` (`Section 4`):**
   - A coupled `k = 2` bounded alternation formula on `{0, 1, 2}` (`Fin 3`) with universal theory
     `coupledTheory`: an explicit `6`-move backtracking `QuasiStrategy` wins universally across
     every model (and all `32 * 729 = 23,328` canonical `Fin 3` board/answer plays), whereas
     every strategy lacking depth-`0` backtracking, lacking depth-`1` backtracking, or avoiding
     backtracking altogether (`Function.Injective parent`) is defeated on an explicit `Fin 3`
     model.
5. **Exact `k`-Round `b`-ary Exploration Tree Move & Leaf Bounds (`Section 5`):**
   - Closed-form identities `(b - 1) * baryTreeMoves b k = b * (b ^ k - 1)`, leaf count
     `baryTreeLeaves b k = b ^ k`, tight ratio bounds `b ^ k ≤ baryTreeMoves b k ≤ 2 * b ^ k`
     for `b ≥ 2`, and an explicit canonical `completeBaryStrategy` realizing every `(b, k)` tree.
-/

set_option autoImplicit false

universe u v w

namespace PNP.TreeExplorationHerbrandGameCore

open FirstOrder FirstOrder.Language

/-! ## Section 1: Bounded Alternating Formulas and Realization -/

section BoundedAlternation

variable {L : Language.{u, v}}

/-- The bounded formula `le(a, b)` with free variable `x` (`Fin 1`) and `n` bounded variables,
obtained by substituting `a` and `b` for the two free variables of the binary formula `le`. -/
def leAt (le : L.Formula (Fin 2)) {n : ℕ} (a b : L.Term (Fin 1 ⊕ Fin n)) :
    L.BoundedFormula (Fin 1) n :=
  (le.subst ![a, b]).relabel id

/-- Data of a `k`-round bounded alternating formula: `bound (2 * i)` is the term bounding `yᵢ₊₁`,
`bound (2 * i + 1)` is the term bounding `xᵢ₊₁`, and `matrix` is the body `ϕ(x, y₁, x₁, …, yₖ, xₖ)`
in free variable `x` and `2 * k` bounded variables. -/
structure BoundedAlternation (L : Language.{u, v}) (k : ℕ) where
  -- The bounding term for the variable introduced at prefix depth `n`.
  bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)
  -- The inner matrix formula in free variable `x` and `2 * k` prefix variables.
  matrix : L.BoundedFormula (Fin 1) (2 * k)

/-- The alternating bounded prefix `∃ yᵢ ≤ tᵢ ∀ xᵢ ≤ sᵢ ⋯` of `r` rounds starting at depth `n`
applied to a formula `θ` in `n + 2 * r` bounded variables. -/
def prefixFrom (le : L.Formula (Fin 2)) (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) :
    (r n : ℕ) → L.BoundedFormula (Fin 1) (n + 2 * r) → L.BoundedFormula (Fin 1) n
  | 0, _, θ => θ
  | r + 1, n, θ =>
    ∃' (leAt le (Term.var (Sum.inr (Fin.last n)))
          ((bound n).relabel (Sum.map id Fin.castSucc)) ⊓
        ∀' (leAt le (Term.var (Sum.inr (Fin.last (n + 1))))
              ((bound (n + 1)).relabel (Sum.map id Fin.castSucc)) ⟹
            prefixFrom le bound r (n + 2) (θ.castLE (by omega))))

/-- The `1`-variable bounded alternating formula
`∃ y₁ ≤ t₁(x) ∀ x₁ ≤ s₁(x, y₁) ⋯ ∃ yₖ ≤ tₖ ∀ xₖ ≤ sₖ ϕ(x, y⃗, x⃗)`. -/
def BoundedAlternation.toFormula {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) : L.Formula (Fin 1) :=
  prefixFrom le φ.bound k 0 (φ.matrix.castLE (by omega))

/-- The universally closed sentence `∀ x, φ(x)` associated to a bounded alternating formula. -/
def BoundedAlternation.toSentence {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) : L.Sentence :=
  BoundedFormula.all (n := 0)
    (BoundedFormula.relabel (fun _ ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) (φ.toFormula le) :
      L.BoundedFormula Empty 1)

/-- Substituting two terms into a quantifier-free binary formula preserves quantifier-freeness. -/
theorem leAt_isQF {le : L.Formula (Fin 2)} (hle : le.IsQF) {n : ℕ}
    (a b : L.Term (Fin 1 ⊕ Fin n)) : (leAt le a b).IsQF := by
  unfold leAt
  have hsub : (le.subst ![a, b]).IsQF := by
    induction hle with
    | falsum => exact BoundedFormula.IsQF.falsum
    | of_isAtomic hA =>
      cases hA with
      | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
    | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  exact hsub.relabel id

/-- Realization of `leAt le a b` evaluates `le` on the realizations of `a` and `b`. -/
theorem realize_leAt {M : Type w} [L.Structure M] (le : L.Formula (Fin 2)) {n : ℕ}
    (a b : L.Term (Fin 1 ⊕ Fin n)) (v : Fin 1 → M) (xs : Fin n → M) :
    (leAt le a b).Realize v xs ↔
      le.Realize ![a.realize (Sum.elim v xs), b.realize (Sum.elim v xs)] := by
  unfold leAt
  rw [BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
  have hsum : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ id : Fin 1 ⊕ Fin n → M) = Sum.elim v xs := by
    funext s; cases s with
    | inl _ => rfl
    | inr j => simp [Fin.castAdd]
  have hdef : (xs ∘ Fin.natAdd n : Fin 0 → M) = default := by
    funext i; exact Fin.elim0 i
  simp only [Formula.Realize]
  rw [hdef]
  have hsub : (fun i : Fin 2 =>
      (![a, b] i).realize (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ id)) =
      ![a.realize (Sum.elim v xs), b.realize (Sum.elim v xs)] := by
    funext i
    rw [hsum]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Iff.of_eq (congrArg (fun f => BoundedFormula.Realize le f default) hsub)

/-- Realization of a zero-round prefix is simply realization of the inner formula. -/
@[simp]
theorem realize_prefixFrom_zero {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (n : ℕ) (θ : L.BoundedFormula (Fin 1) (n + 2 * 0))
    (v : Fin 1 → M) (xs : Fin n → M) :
    (prefixFrom le bound 0 n θ).Realize v xs ↔ θ.Realize v xs :=
  Iff.rfl

/-- Realization of one alternating round of `prefixFrom` unfolds into bounded `∃ y ≤ t, ∀ x ≤ s`. -/
theorem realize_prefixFrom_succ {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (r n : ℕ)
    (θ : L.BoundedFormula (Fin 1) (n + 2 * (r + 1))) (v : Fin 1 → M) (xs : Fin n → M) :
    (prefixFrom le bound (r + 1) n θ).Realize v xs ↔
      ∃ y : M,
        le.Realize ![y, (bound n).realize (Sum.elim v xs)] ∧
        ∀ x : M,
          le.Realize ![x, (bound (n + 1)).realize (Sum.elim v (Fin.snoc xs y))] →
          (prefixFrom le bound r (n + 2) (θ.castLE (by omega))).Realize v
            (Fin.snoc (Fin.snoc xs y) x) := by
  simp only [prefixFrom, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_leAt]
  constructor
  · rintro ⟨y, hy, hx⟩
    refine ⟨y, ?_, fun x hxb => ?_⟩
    · have hrel : ((bound n).relabel (Sum.map id Fin.castSucc)).realize
          (Sum.elim v (Fin.snoc xs y)) = (bound n).realize (Sum.elim v xs) := by
        rw [Term.realize_relabel]
        congr 1; funext s; cases s with
        | inl i => rfl
        | inr j => simp [Fin.snoc_castSucc]
      simpa [Term.realize_var, Fin.snoc_last, hrel] using hy
    · have hrel2 : ((bound (n + 1)).relabel (Sum.map id Fin.castSucc)).realize
          (Sum.elim v (Fin.snoc (Fin.snoc xs y) x)) =
          (bound (n + 1)).realize (Sum.elim v (Fin.snoc xs y)) := by
        rw [Term.realize_relabel]
        congr 1; funext s; cases s with
        | inl i => rfl
        | inr j => simp [Fin.snoc_castSucc]
      exact hx x (by simpa [Term.realize_var, Fin.snoc_last, hrel2] using hxb)
  · rintro ⟨y, hy, hx⟩
    refine ⟨y, ?_, fun x hxb => ?_⟩
    · have hrel : ((bound n).relabel (Sum.map id Fin.castSucc)).realize
          (Sum.elim v (Fin.snoc xs y)) = (bound n).realize (Sum.elim v xs) := by
        rw [Term.realize_relabel]
        congr 1; funext s; cases s with
        | inl i => rfl
        | inr j => simp [Fin.snoc_castSucc]
      simpa [Term.realize_var, Fin.snoc_last, hrel] using hy
    · have hrel2 : ((bound (n + 1)).relabel (Sum.map id Fin.castSucc)).realize
          (Sum.elim v (Fin.snoc (Fin.snoc xs y) x)) =
          (bound (n + 1)).realize (Sum.elim v (Fin.snoc xs y)) := by
        rw [Term.realize_relabel]
        congr 1; funext s; cases s with
        | inl i => rfl
        | inr j => simp [Fin.snoc_castSucc]
      exact hx x (by simpa [Term.realize_var, Fin.snoc_last, hrel2] using hxb)

/-- Realization of `φ.toSentence le` in a structure `M` holds iff `(φ.toFormula le)` holds for
every element `n₀ : M`. -/
theorem realize_toSentence {M : Type w} [L.Structure M] {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) :
    M ⊨ φ.toSentence le ↔ ∀ n₀ : M, (φ.toFormula le).Realize (fun _ ↦ n₀) := by
  simp only [Sentence.Realize, BoundedAlternation.toSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel, Formula.Realize]
  have heq1 : ∀ n₀ : M, (Sum.elim (default : Empty → M)
      (Fin.snoc (default : Fin 0 → M) n₀ ∘ Fin.castAdd 0) ∘
      fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) = (fun _ : Fin 1 ↦ n₀) := by
    intro n₀; funext _
    simp [Function.comp, Fin.snoc]
  have heq2 : ∀ n₀ : M,
      (Fin.snoc (default : Fin 0 → M) n₀ ∘ Fin.natAdd 1) = (default : Fin 0 → M) := by
    intro n₀; funext i; exact Fin.elim0 i
  constructor
  · intro h n₀
    have h1 := h n₀
    rwa [heq1 n₀, heq2 n₀] at h1
  · intro h n₀
    rw [heq1 n₀, heq2 n₀]
    exact h n₀

end BoundedAlternation

/-! ## Section 2: `k`-Round Tree-Exploration `QuasiStrategy` and Play Semantics -/

/-- An `L`-quasi-strategy `⟨p₁, r₁, …, p_ℓ, r_ℓ⟩` of the truthifier in the tree-exploration game.
At move `i < length`, the truthifier extends the existing node `parent i ∈ {0, …, i}` with new
node `i + 1`, playing the value of `move i` evaluated at `(n₀, h 0, …, h (2 * i - 1))`. -/
structure QuasiStrategy (L : Language.{u, v}) where
  -- Total number `ℓ` of moves in the finite exploration tree.
  length : ℕ
  -- The `L`-term computing the truthifier's move at step `i` from `x` and prior history.
  move : (i : Fin length) → L.Term (Fin 1 ⊕ Fin (2 * i))
  -- The existing tree node extended at move `i` (node `0` is the root; move `j` creates `j + 1`).
  parent : (i : Fin length) → Fin (i + 1)

namespace QuasiStrategy

variable {L : Language.{u, v}} (τ : QuasiStrategy L) {M : Type w} [L.Structure M]

/-- The play history after `i` moves against falsifier replies `answer`: index `2 * j` stores the
truthifier's element at move `j < i`, index `2 * j + 1` stores `answer j`, and all indices `≥ 2 * i`
default to `n₀`. -/
def historyUpTo (n₀ : M) (answer : ℕ → M) : ℕ → ℕ → M
  | 0 => fun _ ↦ n₀
  | i + 1 =>
    let h := historyUpTo n₀ answer i
    let m : M := if hi : i < τ.length then
        (τ.move ⟨i, hi⟩).realize (Sum.elim (fun _ ↦ n₀) fun j : Fin _ ↦ h j)
      else n₀
    Function.update (Function.update h (2 * i) m) (2 * i + 1) (answer i)

/-- The complete play history of `τ` on board element `n₀` against falsifier `answer`. -/
def history (n₀ : M) (answer : ℕ → M) : ℕ → M :=
  τ.historyUpTo n₀ answer τ.length

/-- The depth of node `j` in the exploration tree (`0` at the root `0` and at out-of-range indices
`j > τ.length`, and `depth (parent (j - 1)) + 1` for nodes created by moves `0 .. τ.length - 1`). -/
def depth : ℕ → ℕ
  | 0 => 0
  | j + 1 => if hj : j < τ.length then depth (τ.parent ⟨j, hj⟩) + 1 else 0
decreasing_by exact (τ.parent ⟨j, hj⟩).isLt

/-- The root-to-node transcript of node `j` for history `h`: entries `2 * e` and `2 * e + 1` record
the truthifier and falsifier elements along edge `e < depth j`, and all other entries are `n₀`. -/
def path (n₀ : M) (h : ℕ → M) : ℕ → ℕ → M
  | 0 => fun _ ↦ n₀
  | j + 1 =>
    if hj : j < τ.length then
      Function.update
        (Function.update (path n₀ h (τ.parent ⟨j, hj⟩)) (2 * τ.depth (τ.parent ⟨j, hj⟩))
          (h (2 * j)))
        (2 * τ.depth (τ.parent ⟨j, hj⟩) + 1) (h (2 * j + 1))
    else fun _ ↦ n₀
decreasing_by exact (τ.parent ⟨j, hj⟩).isLt

/-- The truthifier's move at step `i` respects the bounding predicate `le` at the extended node. -/
def TruthifierValid {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    (h : ℕ → M) (i : Fin τ.length) : Prop :=
  le.Realize ![h (2 * i), (φ.bound (2 * τ.depth (τ.parent i))).realize
    (Sum.elim (fun _ ↦ n₀) fun j : Fin _ ↦ τ.path n₀ h (i + 1) j)]

/-- The falsifier's answer at step `i` respects the bounding predicate `le` at the extended node. -/
def FalsifierValid {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    (h : ℕ → M) (i : Fin τ.length) : Prop :=
  le.Realize ![h (2 * i + 1), (φ.bound (2 * τ.depth (τ.parent i) + 1)).realize
    (Sum.elim (fun _ ↦ n₀) fun j : Fin _ ↦ τ.path n₀ h (i + 1) j)]

/-- Node `j` has full depth `k` and satisfies the matrix `φ.matrix` on its root-to-node path. -/
def IsWinningNode {k : ℕ} (φ : BoundedAlternation L k) (n₀ : M) (h : ℕ → M) (j : ℕ) : Prop :=
  τ.depth j = k ∧ φ.matrix.Realize (fun _ ↦ n₀) fun e ↦ τ.path n₀ h j e

/-- Valid `L`-strategy: every move extends a node of depth `< k`, and on every model `M ⊨ T` and
board `n₀ : M`, against any bound-respecting falsifier, every truthifier move respects its bound. -/
def IsStrategy (T : L.Theory) {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) :
    Prop :=
  (∀ i, τ.depth (τ.parent i) < k) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (n₀ : M) (answer : ℕ → M),
      (∀ i, τ.FalsifierValid le φ n₀ (τ.history n₀ answer) i) →
        ∀ i, τ.TruthifierValid le φ n₀ (τ.history n₀ answer) i

/-- Universal winning `L`-strategy: an `L`-strategy that produces a depth-`k` winning node among
`0, …, τ.length` on every model `M ⊨ T`, every `n₀ : M`, and every bound-respecting falsifier. -/
def IsUniversalWinning (T : L.Theory) {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) : Prop :=
  τ.IsStrategy T le φ ∧
    ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (n₀ : M) (answer : ℕ → M),
      (∀ i, τ.FalsifierValid le φ n₀ (τ.history n₀ answer) i) →
        ∃ j ≤ τ.length, τ.IsWinningNode φ n₀ (τ.history n₀ answer) j

/-- Entries of `historyUpTo n₀ answer i` at indices `≥ 2 * i` equal `n₀`. -/
theorem historyUpTo_ge (n₀ : M) (answer : ℕ → M) :
    ∀ (i m : ℕ), 2 * i ≤ m → τ.historyUpTo n₀ answer i m = n₀
  | 0, _, _ => rfl
  | i + 1, m, hm => by
    simp only [historyUpTo]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact historyUpTo_ge n₀ answer i m (by omega)

/-- Earlier history entries (`m < 2 * i`) are frozen once step `i` is reached. -/
theorem historyUpTo_agree (n₀ : M) (answer : ℕ → M) :
    ∀ {i j m : ℕ}, m < 2 * i → i ≤ j →
      τ.historyUpTo n₀ answer j m = τ.historyUpTo n₀ answer i m := by
  intro i j m hm hij
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    simp only [historyUpTo]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih

/-- At any move `i < τ.length`, `history` at index `2 * i` equals the evaluation of `τ.move i` on
the preceding history. -/
theorem history_even (n₀ : M) (answer : ℕ → M) (i : Fin τ.length) :
    τ.history n₀ answer (2 * i) =
      (τ.move i).realize (Sum.elim (fun _ ↦ n₀) fun j : Fin (2 * i) ↦ τ.history n₀ answer j) := by
  unfold history
  have h1 : τ.historyUpTo n₀ answer τ.length (2 * i) =
      τ.historyUpTo n₀ answer (i + 1) (2 * i) :=
    τ.historyUpTo_agree n₀ answer (by omega) (Nat.succ_le_of_lt i.isLt)
  rw [h1]
  simp only [historyUpTo, i.isLt, ↓reduceDIte]
  rw [Function.update_of_ne (by omega), Function.update_self]
  congr 1
  funext s
  cases s with
  | inl _ => rfl
  | inr j => exact (τ.historyUpTo_agree n₀ answer j.isLt (Nat.le_of_lt i.isLt)).symm

/-- At any move `i < τ.length`, `history` at index `2 * i + 1` equals `answer i`. -/
theorem history_odd (n₀ : M) (answer : ℕ → M) (i : Fin τ.length) :
    τ.history n₀ answer (2 * i + 1) = answer i := by
  unfold history
  have h1 : τ.historyUpTo n₀ answer τ.length (2 * i + 1) =
      τ.historyUpTo n₀ answer (i + 1) (2 * i + 1) :=
    τ.historyUpTo_agree n₀ answer (by omega) (Nat.succ_le_of_lt i.isLt)
  rw [h1]
  simp only [historyUpTo, Function.update_self]

/-- Any history entry at index `m ≥ 2 * τ.length` defaults to `n₀`. -/
theorem history_ge (n₀ : M) (answer : ℕ → M) {m : ℕ} (hm : 2 * τ.length ≤ m) :
    τ.history n₀ answer m = n₀ :=
  τ.historyUpTo_ge n₀ answer τ.length m hm

/-- The depth of the root node `0` is `0`. -/
@[simp]
theorem depth_zero : τ.depth 0 = 0 := by
  rw [depth]

/-- The depth of node `i + 1` (for `i < τ.length`) is `τ.depth (τ.parent i) + 1`. -/
theorem depth_succ_of_lt (i : Fin τ.length) :
    τ.depth (i + 1) = τ.depth (τ.parent i) + 1 := by
  rw [depth]
  simp [i.isLt]

/-- Out-of-range node indices `j > τ.length` have depth `0`. -/
theorem depth_succ_of_ge {j : ℕ} (hj : τ.length ≤ j) : τ.depth (j + 1) = 0 := by
  rw [depth]
  simp [Nat.not_lt.mpr hj]

/-- Every node `j` satisfies `τ.depth j ≤ j`. -/
theorem depth_le : ∀ j : ℕ, τ.depth j ≤ j
  | 0 => by simp [depth_zero]
  | j + 1 => by
    rw [depth]
    split_ifs with hj
    · have hp : (τ.parent ⟨j, hj⟩ : ℕ) ≤ j := Nat.lt_succ_iff.mp (τ.parent ⟨j, hj⟩).isLt
      exact Nat.succ_le_succ (le_trans (depth_le _) hp)
    · exact Nat.zero_le _
decreasing_by exact (τ.parent ⟨j, hj⟩).isLt

/-- The root path is constantly `n₀`. -/
@[simp]
theorem path_zero {N : Type w} (n₀ : N) (h : ℕ → N) : τ.path n₀ h 0 = fun _ ↦ n₀ := by
  rw [path]

/-- For `i < τ.length`, `path` at node `i + 1` places `h (2 * i)` at slot `2 * depth(parent i)`. -/
theorem path_succ_even {N : Type w} (n₀ : N) (h : ℕ → N) (i : Fin τ.length) :
    τ.path n₀ h (i + 1) (2 * τ.depth (τ.parent i)) = h (2 * i) := by
  rw [path]
  simp only [i.isLt, ↓reduceDIte]
  rw [Function.update_of_ne (by omega), Function.update_self]

/-- For `i < τ.length`, `path` at node `i + 1` places `h (2 * i + 1)` at slot
`2 * depth(parent i) + 1`. -/
theorem path_succ_odd {N : Type w} (n₀ : N) (h : ℕ → N) (i : Fin τ.length) :
    τ.path n₀ h (i + 1) (2 * τ.depth (τ.parent i) + 1) = h (2 * i + 1) := by
  rw [path]
  simp only [i.isLt, ↓reduceDIte, Function.update_self]

/-- For `i < τ.length`, `path` at node `i + 1` agrees with `path` at `τ.parent i` on all earlier
coordinates `m < 2 * τ.depth (τ.parent i)`. -/
theorem path_succ_lt {N : Type w} (n₀ : N) (h : ℕ → N) (i : Fin τ.length) {m : ℕ}
    (hm : m < 2 * τ.depth (τ.parent i)) :
    τ.path n₀ h (i + 1) m = τ.path n₀ h (τ.parent i) m := by
  rw [path]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- On the prefix `Fin (2 * (depth (parent i) + 1))`, the transcript of node `i + 1` is obtained
by appending `h (2 * i)` and `h (2 * i + 1)` via `Fin.snoc` to the transcript of `τ.parent i`. -/
theorem path_snoc_eq {N : Type w} (n₀ : N) (h : ℕ → N) (i : Fin τ.length) :
    (fun e : Fin (2 * τ.depth (τ.parent i) + 2) ↦ τ.path n₀ h (i + 1) e) =
      Fin.snoc
        (Fin.snoc (fun e : Fin (2 * τ.depth (τ.parent i)) ↦ τ.path n₀ h (τ.parent i) e)
          (h (2 * i)))
        (h (2 * i + 1)) := by
  funext e
  by_cases hlast : e = Fin.last (2 * τ.depth (τ.parent i) + 1)
  · subst hlast
    simp [Fin.snoc_last, path_succ_odd]
  · obtain ⟨e', rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
    rw [Fin.snoc_castSucc]
    by_cases hlast2 : e' = Fin.last (2 * τ.depth (τ.parent i))
    · subst hlast2
      simp [Fin.snoc_last, path_succ_even]
    · obtain ⟨e'', rfl⟩ := Fin.eq_castSucc_of_ne_last hlast2
      rw [Fin.snoc_castSucc]
      exact τ.path_succ_lt n₀ h i e''.isLt

/-- Rewrites `TruthifierValid` directly in terms of the parent node's transcript `path (parent i)`. -/
theorem truthifierValid_iff_parent_path {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) (n₀ : M) (h : ℕ → M) (i : Fin τ.length) :
    τ.TruthifierValid le φ n₀ h i ↔
      le.Realize ![h (2 * i), (φ.bound (2 * τ.depth (τ.parent i))).realize
        (Sum.elim (fun _ ↦ n₀) fun j : Fin (2 * τ.depth (τ.parent i)) ↦
          τ.path n₀ h (τ.parent i) j)] := by
  unfold TruthifierValid
  have heq : (fun j : Fin (2 * τ.depth (τ.parent i)) ↦ τ.path n₀ h (i + 1) j) =
      (fun j : Fin (2 * τ.depth (τ.parent i)) ↦ τ.path n₀ h (τ.parent i) j) := by
    funext j
    exact τ.path_succ_lt n₀ h i j.isLt
  rw [heq]

/-- Rewrites `FalsifierValid` directly in terms of the parent transcript snoc'd with `h (2 * i)`. -/
theorem falsifierValid_iff_parent_path {k : ℕ} (le : L.Formula (Fin 2))
    (φ : BoundedAlternation L k) (n₀ : M) (h : ℕ → M) (i : Fin τ.length) :
    τ.FalsifierValid le φ n₀ h i ↔
      le.Realize ![h (2 * i + 1), (φ.bound (2 * τ.depth (τ.parent i) + 1)).realize
        (Sum.elim (fun _ ↦ n₀)
          (Fin.snoc (fun j : Fin (2 * τ.depth (τ.parent i)) ↦ τ.path n₀ h (τ.parent i) j)
            (h (2 * i))))] := by
  unfold FalsifierValid
  have heq : (fun j : Fin (2 * τ.depth (τ.parent i) + 1) ↦ τ.path n₀ h (i + 1) j) =
      Fin.snoc (fun j : Fin (2 * τ.depth (τ.parent i)) ↦ τ.path n₀ h (τ.parent i) j)
        (h (2 * i)) := by
    funext j
    by_cases hlast : j = Fin.last (2 * τ.depth (τ.parent i))
    · subst hlast
      simp [Fin.snoc_last, path_succ_even]
    · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
      rw [Fin.snoc_castSucc]
      exact τ.path_succ_lt n₀ h i j'.isLt
  rw [heq]

/-- Agreement of two answer streams up to move `i` yields identical `historyUpTo` through step `i`. -/
theorem historyUpTo_congr_answer (n₀ : M) (a₁ a₂ : ℕ → M) :
    ∀ i : ℕ, (∀ j < i, a₁ j = a₂ j) →
      τ.historyUpTo n₀ a₁ i = τ.historyUpTo n₀ a₂ i
  | 0, _ => rfl
  | i + 1, hEq => by
    have hprev := historyUpTo_congr_answer n₀ a₁ a₂ i (fun j hj => hEq j (Nat.lt_succ_of_lt hj))
    simp only [historyUpTo, hprev, hEq i (Nat.lt_succ_self i)]

/-! ## Section 3: Structural `k = 1` Collapse to Linear KPT -/

/-- Every non-root tree node `1 ≤ j ≤ τ.length` has positive depth `1 ≤ τ.depth j`. -/
theorem depth_pos_of_pos_le {j : ℕ} (hpos : 1 ≤ j) (hle : j ≤ τ.length) :
    1 ≤ τ.depth j := by
  cases j with
  | zero => omega
  | succ i =>
    have hi : i < τ.length := by omega
    rw [τ.depth_succ_of_lt ⟨i, hi⟩]
    omega

/-- **Exact `k = 1` KPT Star-Tree Collapse:** Whenever every move extends a node of depth `< 1`,
every move must extend the root node `0`, so the tree-exploration game reduces identically to a
linear `ℓ`-round KPT student–teacher protocol. -/
theorem quasiStrategy_k1_parent_eq_zero (h1 : ∀ i : Fin τ.length, τ.depth (τ.parent i) < 1)
    (i : Fin τ.length) : (τ.parent i : ℕ) = 0 := by
  by_contra hne
  have hpos : 1 ≤ (τ.parent i : ℕ) := Nat.pos_of_ne_zero hne
  have hle : (τ.parent i : ℕ) ≤ τ.length := by
    have := (τ.parent i).isLt
    have := i.isLt
    omega
  have hd := τ.depth_pos_of_pos_le hpos hle
  have := h1 i
  omega

/-- Under `k = 1`, every created node `i + 1` has depth `1` and transcript `(h (2 * i), h (2 * i + 1))`. -/
theorem quasiStrategy_k1_node_transcript {N : Type w}
    (h1 : ∀ i : Fin τ.length, τ.depth (τ.parent i) < 1)
    (n₀ : N) (h : ℕ → N) (i : Fin τ.length) :
    τ.depth (i + 1) = 1 ∧
      τ.path n₀ h (i + 1) 0 = h (2 * i) ∧
      τ.path n₀ h (i + 1) 1 = h (2 * i + 1) := by
  have hp : (τ.parent i : ℕ) = 0 := τ.quasiStrategy_k1_parent_eq_zero h1 i
  have hdp : τ.depth (τ.parent i) = 0 := by rw [hp, depth_zero]
  refine ⟨by rw [τ.depth_succ_of_lt i, hdp], ?_, ?_⟩
  · simpa [hdp] using τ.path_succ_even n₀ h i
  · simpa [hdp] using τ.path_succ_odd n₀ h i

/-- A `QuasiStrategy` is **non-backtracking** if no tree node is ever extended more than once
(`Function.Injective (fun i => (τ.parent i : ℕ))`), so the explored tree is a single path. -/
def IsNonBacktracking : Prop :=
  Function.Injective (fun i : Fin τ.length ↦ (τ.parent i : ℕ))

/-- A `QuasiStrategy` has **no depth-0 backtracking** if at most one move extends the root `0`. -/
def HasNoDepth0Backtracking : Prop :=
  ∀ i j : Fin τ.length, (τ.parent i : ℕ) = 0 → (τ.parent j : ℕ) = 0 → i = j

/-- A `QuasiStrategy` has **no depth-1 backtracking** if each depth-1 node has at most one child. -/
def HasNoDepth1Backtracking : Prop :=
  ∀ i j : Fin τ.length,
    τ.depth (τ.parent i) = 1 → (τ.parent i : ℕ) = (τ.parent j : ℕ) → i = j

/-- Non-backtracking strategies have neither depth-0 nor depth-1 backtracking. -/
theorem isNonBacktracking_implies_no_depth0_and_depth1 (hnb : τ.IsNonBacktracking) :
    τ.HasNoDepth0Backtracking ∧ τ.HasNoDepth1Backtracking :=
  ⟨fun _ _ hi hj => hnb (hi.trans hj.symm), fun _ _ _ hij => hnb hij⟩

end QuasiStrategy

/-! ## Section 4: `P9.1` — Coupled `k = 2` Backtracking vs. Non-Backtracking Witness on `{0, 1, 2}` -/

section CoupledK2Separation

/-- Function symbols of the coupled `k = 2` separation language: three constants `c0, c1, c2`. -/
inductive CoupledFunc : ℕ → Type
  | c0 : CoupledFunc 0
  | c1 : CoupledFunc 0
  | c2 : CoupledFunc 0

/-- Relation symbols of the coupled `k = 2` separation language: binary `le`, binary `bad1`, and
4-ary `bad2`. -/
inductive CoupledRel : ℕ → Type
  | le : CoupledRel 2
  | bad1 : CoupledRel 2
  | bad2 : CoupledRel 4

/-- The first-order language for the coupled `k = 2` backtracking separation on `{0, 1, 2}`. -/
abbrev coupledLang : Language.{0, 0} where
  Functions := CoupledFunc
  Relations := CoupledRel

/-- Constant term `c0` in `coupledLang`. -/
def c0Term {α : Type*} : coupledLang.Term α :=
  Term.func CoupledFunc.c0 Fin.elim0

/-- Constant term `c1` in `coupledLang`. -/
def c1Term {α : Type*} : coupledLang.Term α :=
  Term.func CoupledFunc.c1 Fin.elim0

/-- Constant term `c2` in `coupledLang`. -/
def c2Term {α : Type*} : coupledLang.Term α :=
  Term.func CoupledFunc.c2 Fin.elim0

/-- The binary bounding formula `le(v₀, v₁)` in `coupledLang`. -/
def coupledLe : coupledLang.Formula (Fin 2) :=
  Relations.boundedFormula CoupledRel.le ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]

/-- `coupledLe` is quantifier-free. -/
theorem coupledLe_isQF : coupledLe.IsQF :=
  Relations.isQF (L := coupledLang) CoupledRel.le _

/-- Universal axiom 1: `∀ z, le(c0, z)` (zero is valid under every bound). -/
def coupledAxZeroLe : coupledLang.Sentence :=
  ∀' (Relations.boundedFormula CoupledRel.le ![c0Term, Term.var (Sum.inr 0)])

/-- Universal axiom 2: `le(c0, c2) ∧ le(c1, c2)`. -/
def coupledAxBounds01 : coupledLang.Sentence :=
  Relations.boundedFormula CoupledRel.le ![c0Term, c2Term] ⊓
    Relations.boundedFormula CoupledRel.le ![c1Term, c2Term]

/-- Universal axiom 3: `∀ a b, ¬(bad1(c0, a) ∧ bad1(c1, b))`, asserting that at least one of
`c0, c1` is immune to every level-1 falsifier challenge. -/
def coupledAxLevel1 : coupledLang.Sentence :=
  ∀' ∀' (Relations.boundedFormula CoupledRel.bad1 ![c0Term, Term.var (Sum.inr 0)] ⊓
    Relations.boundedFormula CoupledRel.bad1 ![c1Term, Term.var (Sum.inr 1)]).not

/-- Universal axiom 4: `∀ y₁ x₁ a b, ¬(bad2(y₁, x₁, c0, a) ∧ bad2(y₁, x₁, c1, b))`, asserting that
for every `(y₁, x₁)`, at least one of `c0, c1` is immune to every level-2 falsifier challenge. -/
def coupledAxLevel2 : coupledLang.Sentence :=
  ∀' ∀' ∀' ∀' (Relations.boundedFormula CoupledRel.bad2
      ![Term.var (Sum.inr 0), Term.var (Sum.inr 1), c0Term, Term.var (Sum.inr 2)] ⊓
    Relations.boundedFormula CoupledRel.bad2
      ![Term.var (Sum.inr 0), Term.var (Sum.inr 1), c1Term, Term.var (Sum.inr 3)]).not

/-- The finite universal theory governing the coupled `k = 2` separation game. -/
def coupledTheory : coupledLang.Theory :=
  {coupledAxZeroLe, coupledAxBounds01, coupledAxLevel1, coupledAxLevel2}

/-- Every sentence of `coupledTheory` is universal. -/
instance coupledTheory_isUniversal : coupledTheory.IsUniversal := by
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with rfl | rfl | rfl | rfl
  · exact ((BoundedFormula.IsAtomic.rel _ _).isQF.isUniversal).all
  · exact ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      (BoundedFormula.IsAtomic.rel _ _).isQF).isUniversal
  · exact (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      (BoundedFormula.IsAtomic.rel _ _).isQF).not.isUniversal).all.all
  · exact (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      (BoundedFormula.IsAtomic.rel _ _).isQF).not.isUniversal).all.all.all.all

/-- The coupled `k = 2` bounded alternating formula:
`∃ y₁ ≤ c2, ∀ x₁ ≤ c2, ∃ y₂ ≤ c2, ∀ x₂ ≤ c2, ¬ bad1(y₁, x₁) ∧ ¬ bad2(y₁, x₁, y₂, x₂)`. -/
def coupledFormula : BoundedAlternation coupledLang 2 where
  bound _ := c2Term
  matrix :=
    (Relations.boundedFormula CoupledRel.bad1
      ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]).not ⊓
    (Relations.boundedFormula CoupledRel.bad2
      ![Term.var (Sum.inr 0), Term.var (Sum.inr 1),
        Term.var (Sum.inr 2), Term.var (Sum.inr 3)]).not

/-- The matrix of `coupledFormula` is quantifier-free. -/
theorem coupledFormula_matrix_isQF : coupledFormula.matrix.IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.not.inf (BoundedFormula.IsAtomic.rel _ _).isQF.not

/-- The explicit `6`-move backtracking `QuasiStrategy` for the coupled `k = 2` formula:
moves `0, 3` branch at root `0` (`c0, c1`); moves `1, 2` branch under node `1` (`c0, c1`);
moves `4, 5` branch under node `4` (`c0, c1`). -/
def coupledBacktrackStrategy : QuasiStrategy coupledLang where
  length := 6
  move i :=
    match i.val with
    | 0 => c0Term
    | 1 => c0Term
    | 2 => c1Term
    | 3 => c1Term
    | 4 => c0Term
    | _ => c1Term
  parent i :=
    match i with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ 0⟩
    | ⟨1, _⟩ => ⟨1, Nat.lt_succ_self 1⟩
    | ⟨2, _⟩ => ⟨1, by show 1 < 2 + 1; omega⟩
    | ⟨3, _⟩ => ⟨0, Nat.zero_lt_succ 3⟩
    | ⟨4, _⟩ => ⟨4, Nat.lt_succ_self 4⟩
    | ⟨5, _⟩ => ⟨4, by show 4 < 5 + 1; omega⟩

/-- Depths of all `7` nodes (`0..6`) in `coupledBacktrackStrategy`. -/
theorem coupledBacktrackStrategy_depths :
    coupledBacktrackStrategy.depth 0 = 0 ∧
    coupledBacktrackStrategy.depth 1 = 1 ∧
    coupledBacktrackStrategy.depth 2 = 2 ∧
    coupledBacktrackStrategy.depth 3 = 2 ∧
    coupledBacktrackStrategy.depth 4 = 1 ∧
    coupledBacktrackStrategy.depth 5 = 2 ∧
    coupledBacktrackStrategy.depth 6 = 2 := by
  have hd0 : coupledBacktrackStrategy.depth 0 = 0 := coupledBacktrackStrategy.depth_zero
  have hd1 : coupledBacktrackStrategy.depth 1 = 1 := by
    rw [coupledBacktrackStrategy.depth_succ_of_lt ⟨0, by decide⟩]; exact congrArg (· + 1) hd0
  have hd2 : coupledBacktrackStrategy.depth 2 = 2 := by
    rw [coupledBacktrackStrategy.depth_succ_of_lt ⟨1, by decide⟩]; exact congrArg (· + 1) hd1
  have hd3 : coupledBacktrackStrategy.depth 3 = 2 := by
    rw [coupledBacktrackStrategy.depth_succ_of_lt ⟨2, by decide⟩]; exact congrArg (· + 1) hd1
  have hd4 : coupledBacktrackStrategy.depth 4 = 1 := by
    rw [coupledBacktrackStrategy.depth_succ_of_lt ⟨3, by decide⟩]; exact congrArg (· + 1) hd0
  have hd5 : coupledBacktrackStrategy.depth 5 = 2 := by
    rw [coupledBacktrackStrategy.depth_succ_of_lt ⟨4, by decide⟩]; exact congrArg (· + 1) hd4
  have hd6 : coupledBacktrackStrategy.depth 6 = 2 := by
    rw [coupledBacktrackStrategy.depth_succ_of_lt ⟨5, by decide⟩]; exact congrArg (· + 1) hd4
  exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩

/-- Helper unpacking `coupledLe.Realize ![a, b]` directly into `Structure.RelMap CoupledRel.le ![a, b]`. -/
theorem realize_coupledLe {M : Type w} [coupledLang.Structure M] (a b : M) :
    coupledLe.Realize ![a, b] ↔ Structure.RelMap (L := coupledLang) CoupledRel.le ![a, b] := by
  simp only [coupledLe, Formula.Realize, BoundedFormula.realize_rel]
  refine Iff.of_eq (congrArg (Structure.RelMap (L := coupledLang) CoupledRel.le) ?_)
  funext i; fin_cases i <;> simp [Term.realize_var]

/-- Helper unpacking `coupledTheory` axioms in any model `M ⊨ coupledTheory`. -/
theorem coupledTheory_model_specs {M : Type w} [coupledLang.Structure M] [M ⊨ coupledTheory] :
    (let v0 : M := Structure.funMap (L := coupledLang) CoupledFunc.c0 Fin.elim0
     let v1 : M := Structure.funMap (L := coupledLang) CoupledFunc.c1 Fin.elim0
     let v2 : M := Structure.funMap (L := coupledLang) CoupledFunc.c2 Fin.elim0
     (∀ z : M, Structure.RelMap (L := coupledLang) CoupledRel.le ![v0, z]) ∧
     Structure.RelMap (L := coupledLang) CoupledRel.le ![v0, v2] ∧
     Structure.RelMap (L := coupledLang) CoupledRel.le ![v1, v2] ∧
     (∀ a b : M, ¬ (Structure.RelMap (L := coupledLang) CoupledRel.bad1 ![v0, a] ∧
       Structure.RelMap (L := coupledLang) CoupledRel.bad1 ![v1, b])) ∧
     (∀ y₁ x₁ a b : M, ¬ (Structure.RelMap (L := coupledLang) CoupledRel.bad2 ![y₁, x₁, v0, a] ∧
       Structure.RelMap (L := coupledLang) CoupledRel.bad2 ![y₁, x₁, v1, b]))) := by
  have h0 : M ⊨ coupledAxZeroLe :=
    Theory.realize_sentence_of_mem coupledTheory (by simp [coupledTheory])
  have h1 : M ⊨ coupledAxBounds01 :=
    Theory.realize_sentence_of_mem coupledTheory (by simp [coupledTheory])
  have h2 : M ⊨ coupledAxLevel1 :=
    Theory.realize_sentence_of_mem coupledTheory (by simp [coupledTheory])
  have h3 : M ⊨ coupledAxLevel2 :=
    Theory.realize_sentence_of_mem coupledTheory (by simp [coupledTheory])
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hz : (Relations.boundedFormula (L := coupledLang) CoupledRel.le
        ![c0Term, Term.var (Sum.inr 0)]).Realize default (Fin.snoc default z) :=
      BoundedFormula.realize_all.mp h0 z
    rw [BoundedFormula.realize_rel] at hz
    convert hz using 2
    rename_i i; fin_cases i <;> simp [c0Term, Term.realize_func, Term.realize_var, Fin.snoc]
    exact congrArg (Structure.funMap (L := coupledLang) CoupledFunc.c0) (Subsingleton.elim _ _)
  · have hb : (Relations.boundedFormula (L := coupledLang) CoupledRel.le
        ![c0Term, c2Term]).Realize default default :=
      (BoundedFormula.realize_inf.mp h1).1
    rw [BoundedFormula.realize_rel] at hb
    convert hb using 2
    rename_i i; fin_cases i <;> simp [c0Term, c2Term, Term.realize_func] <;>
      exact congrArg _ (Subsingleton.elim _ _)
  · have hb : (Relations.boundedFormula (L := coupledLang) CoupledRel.le
        ![c1Term, c2Term]).Realize default default :=
      (BoundedFormula.realize_inf.mp h1).2
    rw [BoundedFormula.realize_rel] at hb
    convert hb using 2
    rename_i i; fin_cases i <;> simp [c1Term, c2Term, Term.realize_func] <;>
      exact congrArg _ (Subsingleton.elim _ _)
  · intro a b ⟨ha', hb'⟩
    have hab := BoundedFormula.realize_all.mp (BoundedFormula.realize_all.mp h2 a) b
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel, BoundedFormula.realize_rel] at hab
    apply hab
    refine ⟨?_, ?_⟩
    · convert ha' using 2
      rename_i i; fin_cases i <;> simp [c0Term, Term.realize_func, Term.realize_var, Fin.snoc]
      exact congrArg _ (Subsingleton.elim _ _)
    · convert hb' using 2
      rename_i i; fin_cases i <;> simp [c1Term, Term.realize_func, Term.realize_var, Fin.snoc]
      exact congrArg _ (Subsingleton.elim _ _)
  · intro y₁ x₁ a b ⟨ha', hb'⟩
    have h4 := BoundedFormula.realize_all.mp
      (BoundedFormula.realize_all.mp
        (BoundedFormula.realize_all.mp
          (BoundedFormula.realize_all.mp h3 y₁) x₁) a) b
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel, BoundedFormula.realize_rel] at h4
    apply h4
    refine ⟨?_, ?_⟩
    · convert ha' using 2
      rename_i i; fin_cases i <;> simp [c0Term, Term.realize_func, Term.realize_var, Fin.snoc]
      exact congrArg _ (Subsingleton.elim _ _)
    · convert hb' using 2
      rename_i i; fin_cases i <;> simp [c1Term, Term.realize_func, Term.realize_var, Fin.snoc]
      exact congrArg _ (Subsingleton.elim _ _)

/-- **`P9.1` Positive Witness (`coupledBacktrackStrategy_isUniversalWinning`):** The `6`-move
backtracking `QuasiStrategy` is a universal winning `coupledLang`-strategy for `coupledFormula`
over every model of `coupledTheory`. -/
theorem coupledBacktrackStrategy_isUniversalWinning :
    coupledBacktrackStrategy.IsUniversalWinning coupledTheory coupledLe coupledFormula := by
  have hds := coupledBacktrackStrategy_depths
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · change coupledBacktrackStrategy.depth 0 < 2; omega
    · change coupledBacktrackStrategy.depth 1 < 2; omega
    · change coupledBacktrackStrategy.depth 1 < 2; omega
    · change coupledBacktrackStrategy.depth 0 < 2; omega
    · change coupledBacktrackStrategy.depth 4 < 2; omega
    · change coupledBacktrackStrategy.depth 4 < 2; omega
  · intro M _ _ n₀ answer _ i
    obtain ⟨_, hle02, hle12, _, _⟩ := coupledTheory_model_specs (M := M)
    rw [coupledBacktrackStrategy.truthifierValid_iff_parent_path, realize_coupledLe,
      coupledBacktrackStrategy.history_even]
    have hc2 : ∀ (v : Fin 1 ⊕ Fin (2 * coupledBacktrackStrategy.depth
        (coupledBacktrackStrategy.parent i)) → M),
        c2Term.realize v = Structure.funMap (L := coupledLang) CoupledFunc.c2 Fin.elim0 :=
      fun _ => by rw [c2Term, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)
    have hc0 : ∀ {n} (v : Fin 1 ⊕ Fin n → M),
        c0Term.realize v = Structure.funMap (L := coupledLang) CoupledFunc.c0 Fin.elim0 :=
      fun _ => by rw [c0Term, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)
    have hc1 : ∀ {n} (v : Fin 1 ⊕ Fin n → M),
        c1Term.realize v = Structure.funMap (L := coupledLang) CoupledFunc.c1 Fin.elim0 :=
      fun _ => by rw [c1Term, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)
    simp only [coupledFormula, hc2]
    fin_cases i
    · simpa [coupledBacktrackStrategy, hc0] using hle02
    · simpa [coupledBacktrackStrategy, hc0] using hle02
    · simpa [coupledBacktrackStrategy, hc1] using hle12
    · simpa [coupledBacktrackStrategy, hc1] using hle12
    · simpa [coupledBacktrackStrategy, hc0] using hle02
    · simpa [coupledBacktrackStrategy, hc1] using hle12
  · intro M _ _ n₀ answer _
    obtain ⟨_, _, _, hax1, hax2⟩ := coupledTheory_model_specs (M := M)
    set h := coupledBacktrackStrategy.history n₀ answer
    set v0 : M := Structure.funMap (L := coupledLang) CoupledFunc.c0 Fin.elim0
    set v1 : M := Structure.funMap (L := coupledLang) CoupledFunc.c1 Fin.elim0
    have hc0 : ∀ {n} (v : Fin 1 ⊕ Fin n → M), c0Term.realize v = v0 :=
      fun _ => by rw [c0Term, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)
    have hc1 : ∀ {n} (v : Fin 1 ⊕ Fin n → M), c1Term.realize v = v1 :=
      fun _ => by rw [c1Term, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)
    have hm0 : h (2 * 0) = v0 := by
      have := coupledBacktrackStrategy.history_even n₀ answer ⟨0, by decide⟩
      simpa [h, coupledBacktrackStrategy, hc0] using this
    have hm1 : h (2 * 1) = v0 := by
      have := coupledBacktrackStrategy.history_even n₀ answer ⟨1, by decide⟩
      simpa [h, coupledBacktrackStrategy, hc0] using this
    have hm2 : h (2 * 2) = v1 := by
      have := coupledBacktrackStrategy.history_even n₀ answer ⟨2, by decide⟩
      simpa [h, coupledBacktrackStrategy, hc1] using this
    have hm3 : h (2 * 3) = v1 := by
      have := coupledBacktrackStrategy.history_even n₀ answer ⟨3, by decide⟩
      simpa [h, coupledBacktrackStrategy, hc1] using this
    have hm4 : h (2 * 4) = v0 := by
      have := coupledBacktrackStrategy.history_even n₀ answer ⟨4, by decide⟩
      simpa [h, coupledBacktrackStrategy, hc0] using this
    have hm5 : h (2 * 5) = v1 := by
      have := coupledBacktrackStrategy.history_even n₀ answer ⟨5, by decide⟩
      simpa [h, coupledBacktrackStrategy, hc1] using this
    have ha0 : h (2 * 0 + 1) = answer 0 :=
      coupledBacktrackStrategy.history_odd n₀ answer ⟨0, by decide⟩
    have ha1 : h (2 * 1 + 1) = answer 1 :=
      coupledBacktrackStrategy.history_odd n₀ answer ⟨1, by decide⟩
    have ha2 : h (2 * 2 + 1) = answer 2 :=
      coupledBacktrackStrategy.history_odd n₀ answer ⟨2, by decide⟩
    have ha3 : h (2 * 3 + 1) = answer 3 :=
      coupledBacktrackStrategy.history_odd n₀ answer ⟨3, by decide⟩
    have ha4 : h (2 * 4 + 1) = answer 4 :=
      coupledBacktrackStrategy.history_odd n₀ answer ⟨4, by decide⟩
    have ha5 : h (2 * 5 + 1) = answer 5 :=
      coupledBacktrackStrategy.history_odd n₀ answer ⟨5, by decide⟩
    have hp1_0 : coupledBacktrackStrategy.path n₀ h 1 0 = v0 := by
      have := coupledBacktrackStrategy.path_succ_even n₀ h ⟨0, by decide⟩
      change coupledBacktrackStrategy.path n₀ h 1 (2 * coupledBacktrackStrategy.depth 0) =
        h (2 * 0) at this
      rwa [hds.1, hm0] at this
    have hp1_1 : coupledBacktrackStrategy.path n₀ h 1 1 = answer 0 := by
      have := coupledBacktrackStrategy.path_succ_odd n₀ h ⟨0, by decide⟩
      change coupledBacktrackStrategy.path n₀ h 1 (2 * coupledBacktrackStrategy.depth 0 + 1) =
        h (2 * 0 + 1) at this
      rwa [hds.1, ha0] at this
    have hp4_0 : coupledBacktrackStrategy.path n₀ h 4 0 = v1 := by
      have := coupledBacktrackStrategy.path_succ_even n₀ h ⟨3, by decide⟩
      change coupledBacktrackStrategy.path n₀ h 4 (2 * coupledBacktrackStrategy.depth 0) =
        h (2 * 3) at this
      rwa [hds.1, hm3] at this
    have hp4_1 : coupledBacktrackStrategy.path n₀ h 4 1 = answer 3 := by
      have := coupledBacktrackStrategy.path_succ_odd n₀ h ⟨3, by decide⟩
      change coupledBacktrackStrategy.path n₀ h 4 (2 * coupledBacktrackStrategy.depth 0 + 1) =
        h (2 * 3 + 1) at this
      rwa [hds.1, ha3] at this
    by_cases hb1 : Structure.RelMap (L := coupledLang) CoupledRel.bad1 ![v0, answer 0]
    · have hnb1 : ¬ Structure.RelMap (L := coupledLang) CoupledRel.bad1 ![v1, answer 3] :=
        fun h' => hax1 (answer 0) (answer 3) ⟨hb1, h'⟩
      by_cases hb2 :
          Structure.RelMap (L := coupledLang) CoupledRel.bad2 ![v1, answer 3, v0, answer 4]
      · have hnb2 :
            ¬ Structure.RelMap (L := coupledLang) CoupledRel.bad2 ![v1, answer 3, v1, answer 5] :=
          fun h' => hax2 v1 (answer 3) (answer 4) (answer 5) ⟨hb2, h'⟩
        refine ⟨6, by decide, hds.2.2.2.2.2.2, ?_⟩
        have h60 : coupledBacktrackStrategy.path n₀ h 6 0 = v1 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨5, by decide⟩ (m := 0)
            (by change 0 < 2 * coupledBacktrackStrategy.depth 4; omega)
          exact this.trans hp4_0
        have h61 : coupledBacktrackStrategy.path n₀ h 6 1 = answer 3 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨5, by decide⟩ (m := 1)
            (by change 1 < 2 * coupledBacktrackStrategy.depth 4; omega)
          exact this.trans hp4_1
        have h62 : coupledBacktrackStrategy.path n₀ h 6 2 = v1 := by
          have := coupledBacktrackStrategy.path_succ_even n₀ h ⟨5, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 6 (2 * coupledBacktrackStrategy.depth 4) =
            h (2 * 5) at this
          rwa [hds.2.2.2.2.1, hm5] at this
        have h63 : coupledBacktrackStrategy.path n₀ h 6 3 = answer 5 := by
          have := coupledBacktrackStrategy.path_succ_odd n₀ h ⟨5, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 6 (2 * coupledBacktrackStrategy.depth 4 + 1) =
            h (2 * 5 + 1) at this
          rwa [hds.2.2.2.2.1, ha5] at this
        simp only [coupledFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
          BoundedFormula.realize_rel]
        refine ⟨fun hc => hnb1 ?_, fun hc => hnb2 ?_⟩
        · convert hc using 1; funext idx; fin_cases idx <;> simp [Term.realize_var, h60, h61]
        · convert hc using 1; funext idx; fin_cases idx <;>
            simp [Term.realize_var, h60, h61, h62, h63]
      · refine ⟨5, by decide, hds.2.2.2.2.2.1, ?_⟩
        have h50 : coupledBacktrackStrategy.path n₀ h 5 0 = v1 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨4, by decide⟩ (m := 0)
            (by change 0 < 2 * coupledBacktrackStrategy.depth 4; omega)
          exact this.trans hp4_0
        have h51 : coupledBacktrackStrategy.path n₀ h 5 1 = answer 3 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨4, by decide⟩ (m := 1)
            (by change 1 < 2 * coupledBacktrackStrategy.depth 4; omega)
          exact this.trans hp4_1
        have h52 : coupledBacktrackStrategy.path n₀ h 5 2 = v0 := by
          have := coupledBacktrackStrategy.path_succ_even n₀ h ⟨4, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 5 (2 * coupledBacktrackStrategy.depth 4) =
            h (2 * 4) at this
          rwa [hds.2.2.2.2.1, hm4] at this
        have h53 : coupledBacktrackStrategy.path n₀ h 5 3 = answer 4 := by
          have := coupledBacktrackStrategy.path_succ_odd n₀ h ⟨4, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 5 (2 * coupledBacktrackStrategy.depth 4 + 1) =
            h (2 * 4 + 1) at this
          rwa [hds.2.2.2.2.1, ha4] at this
        simp only [coupledFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
          BoundedFormula.realize_rel]
        refine ⟨fun hc => hnb1 ?_, fun hc => hb2 ?_⟩
        · convert hc using 1; funext idx; fin_cases idx <;> simp [Term.realize_var, h50, h51]
        · convert hc using 1; funext idx; fin_cases idx <;>
            simp [Term.realize_var, h50, h51, h52, h53]
    · by_cases hb2 :
          Structure.RelMap (L := coupledLang) CoupledRel.bad2 ![v0, answer 0, v0, answer 1]
      · have hnb2 :
            ¬ Structure.RelMap (L := coupledLang) CoupledRel.bad2 ![v0, answer 0, v1, answer 2] :=
          fun h' => hax2 v0 (answer 0) (answer 1) (answer 2) ⟨hb2, h'⟩
        refine ⟨3, by decide, hds.2.2.2.1, ?_⟩
        have h30 : coupledBacktrackStrategy.path n₀ h 3 0 = v0 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨2, by decide⟩ (m := 0)
            (by change 0 < 2 * coupledBacktrackStrategy.depth 1; omega)
          exact this.trans hp1_0
        have h31 : coupledBacktrackStrategy.path n₀ h 3 1 = answer 0 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨2, by decide⟩ (m := 1)
            (by change 1 < 2 * coupledBacktrackStrategy.depth 1; omega)
          exact this.trans hp1_1
        have h32 : coupledBacktrackStrategy.path n₀ h 3 2 = v1 := by
          have := coupledBacktrackStrategy.path_succ_even n₀ h ⟨2, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 3 (2 * coupledBacktrackStrategy.depth 1) =
            h (2 * 2) at this
          rwa [hds.2.1, hm2] at this
        have h33 : coupledBacktrackStrategy.path n₀ h 3 3 = answer 2 := by
          have := coupledBacktrackStrategy.path_succ_odd n₀ h ⟨2, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 3 (2 * coupledBacktrackStrategy.depth 1 + 1) =
            h (2 * 2 + 1) at this
          rwa [hds.2.1, ha2] at this
        simp only [coupledFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
          BoundedFormula.realize_rel]
        refine ⟨fun hc => hb1 ?_, fun hc => hnb2 ?_⟩
        · convert hc using 1; funext idx; fin_cases idx <;> simp [Term.realize_var, h30, h31]
        · convert hc using 1; funext idx; fin_cases idx <;>
            simp [Term.realize_var, h30, h31, h32, h33]
      · refine ⟨2, by decide, hds.2.2.1, ?_⟩
        have h20 : coupledBacktrackStrategy.path n₀ h 2 0 = v0 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨1, by decide⟩ (m := 0)
            (by change 0 < 2 * coupledBacktrackStrategy.depth 1; omega)
          exact this.trans hp1_0
        have h21 : coupledBacktrackStrategy.path n₀ h 2 1 = answer 0 := by
          have := coupledBacktrackStrategy.path_succ_lt n₀ h ⟨1, by decide⟩ (m := 1)
            (by change 1 < 2 * coupledBacktrackStrategy.depth 1; omega)
          exact this.trans hp1_1
        have h22 : coupledBacktrackStrategy.path n₀ h 2 2 = v0 := by
          have := coupledBacktrackStrategy.path_succ_even n₀ h ⟨1, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 2 (2 * coupledBacktrackStrategy.depth 1) =
            h (2 * 1) at this
          rwa [hds.2.1, hm1] at this
        have h23 : coupledBacktrackStrategy.path n₀ h 2 3 = answer 1 := by
          have := coupledBacktrackStrategy.path_succ_odd n₀ h ⟨1, by decide⟩
          change coupledBacktrackStrategy.path n₀ h 2 (2 * coupledBacktrackStrategy.depth 1 + 1) =
            h (2 * 1 + 1) at this
          rwa [hds.2.1, ha1] at this
        simp only [coupledFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
          BoundedFormula.realize_rel]
        refine ⟨fun hc => hb1 ?_, fun hc => hb2 ?_⟩
        · convert hc using 1; funext idx; fin_cases idx <;> simp [Term.realize_var, h20, h21]
        · convert hc using 1; funext idx; fin_cases idx <;>
            simp [Term.realize_var, h20, h21, h22, h23]

/-- Parametric `Fin 3` (`{0, 1, 2}`) board structure for `coupledLang` given explicit predicates
`b1` (level-1 badness) and `b2` (level-2 badness) with standard `≤` order on `Fin 3`. -/
@[reducible]
def fin3CoupledStruct (b1 : Fin 3 → Fin 3 → Prop)
    (b2 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop) : coupledLang.Structure (Fin 3) where
  funMap
    | CoupledFunc.c0, _ => 0
    | CoupledFunc.c1, _ => 1
    | CoupledFunc.c2, _ => 2
  RelMap
    | CoupledRel.le, v => (v 0).val ≤ (v 1).val
    | CoupledRel.bad1, v => b1 (v 0) (v 1)
    | CoupledRel.bad2, v => b2 (v 0) (v 1) (v 2) (v 3)

/-- Any `Fin 3` board whose predicates satisfy the two elimination axioms is a model of
`coupledTheory`. -/
theorem fin3CoupledStruct_models (b1 : Fin 3 → Fin 3 → Prop)
    (b2 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop)
    (h1 : ∀ a b : Fin 3, ¬ (b1 0 a ∧ b1 1 b))
    (h2 : ∀ y₁ x₁ a b : Fin 3, ¬ (b2 y₁ x₁ 0 a ∧ b2 y₁ x₁ 1 b)) :
    @Theory.Model coupledLang (Fin 3) (fin3CoupledStruct b1 b2) coupledTheory := by
  let inst : coupledLang.Structure (Fin 3) := fin3CoupledStruct b1 b2
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with rfl | rfl | rfl | rfl
  · rw [Sentence.Realize, Formula.Realize, coupledAxZeroLe, BoundedFormula.realize_all]
    intro z
    rw [BoundedFormula.realize_rel]
    exact Nat.zero_le _
  · rw [Sentence.Realize, Formula.Realize, coupledAxBounds01, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel, BoundedFormula.realize_rel]
    exact ⟨Nat.zero_le 2, Nat.le_succ 1⟩
  · rw [Sentence.Realize, Formula.Realize, coupledAxLevel1, BoundedFormula.realize_all]; intro a
    rw [BoundedFormula.realize_all]; intro b
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel, BoundedFormula.realize_rel]
    exact h1 a b
  · rw [Sentence.Realize, Formula.Realize, coupledAxLevel2, BoundedFormula.realize_all]; intro y₁
    rw [BoundedFormula.realize_all]; intro x₁
    rw [BoundedFormula.realize_all]; intro a
    rw [BoundedFormula.realize_all]; intro b
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel, BoundedFormula.realize_rel]
    exact h2 y₁ x₁ a b

/-- Canonical `32`-board family (`Bool × (Fin 2 → Fin 2 → Bool)`) on `{0, 1, 2}`: `good1` picks
which of `{0, 1}` survives level `1`, and `good2` picks which of `{0, 1}` survives level `2` for
each `(y₁, x₁ mod 2)` pair; total board-times-answer plays equal `32 * 3^6 = 23,328`. -/
def canonicalBoardCount : ℕ :=
  Fintype.card (Bool × (Fin 2 → Fin 2 → Bool)) * Fintype.card (Fin 6 → Fin 3)

/-- Exact `P9.1` finite play-space cardinality: `32 * 3^6 = 23,328`. -/
theorem canonicalBoardCount_eq : canonicalBoardCount = 23328 := by
  simp [canonicalBoardCount, Fintype.card_bool, Fintype.card_fin]

/-- Helper: every `coupledLang` term evaluates to the same element in all `fin3CoupledStruct`
models (since function symbols `c0, c1, c2` do not depend on `b1, b2`). -/
theorem coupledLang_term_realize_indep {α : Type*} (t : coupledLang.Term α)
    (b1 b1' : Fin 3 → Fin 3 → Prop)
    (b2 b2' : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop)
    (v : α → Fin 3) :
    @Term.realize coupledLang (Fin 3) (fin3CoupledStruct b1 b2) α v t =
      @Term.realize coupledLang (Fin 3) (fin3CoupledStruct b1' b2') α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f <;> rfl

/-- Consequently, a `QuasiStrategy` in `coupledLang` produces the exact same history on `Fin 3`
regardless of the choice of relations `b1, b2`. -/
theorem coupledLang_history_indep (τ : QuasiStrategy coupledLang)
    (b1 b1' : Fin 3 → Fin 3 → Prop)
    (b2 b2' : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop)
    (n₀ : Fin 3) (answer : ℕ → Fin 3) :
    @QuasiStrategy.history coupledLang τ (Fin 3) (fin3CoupledStruct b1 b2) n₀ answer =
      @QuasiStrategy.history coupledLang τ (Fin 3) (fin3CoupledStruct b1' b2') n₀ answer := by
  unfold QuasiStrategy.history
  suffices ∀ i, @QuasiStrategy.historyUpTo coupledLang τ (Fin 3) (fin3CoupledStruct b1 b2)
      n₀ answer i =
      @QuasiStrategy.historyUpTo coupledLang τ (Fin 3) (fin3CoupledStruct b1' b2')
      n₀ answer i from this τ.length
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [QuasiStrategy.historyUpTo, ih]
    split_ifs with hi
    · rw [coupledLang_term_realize_indep _ b1 b1' b2 b2']
    · rfl

/-- In any `QuasiStrategy` with depth-2 node `j ≤ τ.length`, `j = i₂ + 1` has a depth-1 parent
`p = i₁ + 1` whose parent is root `0`, and `path j 0 = h (2 * i₁)`. -/
theorem depth2_node_ancestor {L : Language.{u, v}} (τ : QuasiStrategy L) {M : Type w}
    (n₀ : M) (h : ℕ → M) {j : ℕ} (hj : j ≤ τ.length) (hd : τ.depth j = 2) :
    ∃ (i₁ i₂ : Fin τ.length),
      (τ.parent i₁ : ℕ) = 0 ∧
      (τ.parent i₂ : ℕ) = i₁.val + 1 ∧
      j = i₂.val + 1 ∧
      τ.path n₀ h j 0 = h (2 * i₁) ∧
      τ.path n₀ h j 1 = h (2 * i₁ + 1) ∧
      τ.path n₀ h j 2 = h (2 * i₂) ∧
      τ.path n₀ h j 3 = h (2 * i₂ + 1) := by
  cases j with
  | zero => simp at hd
  | succ m =>
    have hm : m < τ.length := by omega
    let i₂ : Fin τ.length := ⟨m, hm⟩
    have hd_par : τ.depth (τ.parent i₂) = 1 := by
      have hsucc := τ.depth_succ_of_lt i₂
      change τ.depth (m + 1) = τ.depth (τ.parent i₂) + 1 at hsucc
      omega
    have hpar_pos : (τ.parent i₂ : ℕ) ≠ 0 := by
      intro hz; rw [hz, τ.depth_zero] at hd_par; omega
    obtain ⟨m₁, hm₁_eq⟩ : ∃ m₁, (τ.parent i₂ : ℕ) = m₁ + 1 :=
      Nat.exists_eq_succ_of_ne_zero hpar_pos
    have hm₁_lt : m₁ < τ.length := by
      have := (τ.parent i₂).isLt
      omega
    let i₁ : Fin τ.length := ⟨m₁, hm₁_lt⟩
    have hpar1_depth : τ.depth (τ.parent i₁) = 0 := by
      have h1 := τ.depth_succ_of_lt i₁
      have h2 : τ.depth (τ.parent i₂) = τ.depth (m₁ + 1) := congrArg τ.depth hm₁_eq
      change τ.depth (m₁ + 1) = τ.depth (τ.parent i₁) + 1 at h1
      omega
    have hpar1_zero : (τ.parent i₁ : ℕ) = 0 := by
      by_contra hne
      have hpos : 1 ≤ (τ.parent i₁ : ℕ) := Nat.pos_of_ne_zero hne
      have hle : (τ.parent i₁ : ℕ) ≤ τ.length := by
        have := (τ.parent i₁).isLt; omega
      have := τ.depth_pos_of_pos_le hpos hle
      omega
    refine ⟨i₁, i₂, hpar1_zero, hm₁_eq, rfl, ?_, ?_, ?_, ?_⟩
    · have hlt := τ.path_succ_lt n₀ h i₂ (m := 0) (by omega)
      change τ.path n₀ h (m + 1) 0 = τ.path n₀ h (τ.parent i₂) 0 at hlt
      rw [hlt, hm₁_eq]
      simpa [hpar1_depth] using τ.path_succ_even n₀ h i₁
    · have hlt := τ.path_succ_lt n₀ h i₂ (m := 1) (by omega)
      change τ.path n₀ h (m + 1) 1 = τ.path n₀ h (τ.parent i₂) 1 at hlt
      rw [hlt, hm₁_eq]
      simpa [hpar1_depth] using τ.path_succ_odd n₀ h i₁
    · simpa [hd_par] using τ.path_succ_even n₀ h i₂
    · simpa [hd_par] using τ.path_succ_odd n₀ h i₂

/-- **`P9.1` Negative Witness A (`coupled_no_depth0_backtracking_fails`):** No `QuasiStrategy`
without depth-0 backtracking can universally win `coupledFormula` over `coupledTheory`. -/
theorem coupled_no_depth0_backtracking_fails (τ : QuasiStrategy coupledLang)
    (hno0 : τ.HasNoDepth0Backtracking) :
    ¬ τ.IsUniversalWinning coupledTheory coupledLe coupledFormula := by
  intro hwin
  let b1_zero : Fin 3 → Fin 3 → Prop := fun _ _ => False
  let b2_zero : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop := fun _ _ _ _ => False
  let answer : ℕ → Fin 3 := fun _ => 0
  let h0 := @QuasiStrategy.history coupledLang τ (Fin 3)
    (fin3CoupledStruct b1_zero b2_zero) 0 answer
  by_cases hex : ∃ i₀ : Fin τ.length, (τ.parent i₀ : ℕ) = 0
  · obtain ⟨i₀, hi₀⟩ := hex
    let badVal : Fin 3 := h0 (2 * i₀)
    let b1 : Fin 3 → Fin 3 → Prop := fun y _ => y = badVal
    let _inst : coupledLang.Structure (Fin 3) := fin3CoupledStruct b1 b2_zero
    have hmod : (Fin 3) ⊨ coupledTheory :=
      fin3CoupledStruct_models b1 b2_zero
        (fun _ _ ⟨ha, hb⟩ => by
          have : (0 : Fin 3) = (1 : Fin 3) := ha.trans hb.symm
          exact absurd this (by decide))
        (fun _ _ _ _ ⟨ha, _⟩ => ha)
    have hfv : ∀ i : Fin τ.length,
        τ.FalsifierValid coupledLe coupledFormula (0 : Fin 3) (τ.history 0 answer) i := by
      intro i
      rw [τ.falsifierValid_iff_parent_path, realize_coupledLe, τ.history_odd]
      exact Nat.zero_le _
    obtain ⟨j, hjle, hjd, hjmat⟩ := @hwin.2 (Fin 3) (fin3CoupledStruct b1 b2_zero) hmod 0 answer hfv
    obtain ⟨i₁, _, hpar1, _, _, hp0, _, _, _⟩ :=
      depth2_node_ancestor τ 0 (τ.history 0 answer) hjle hjd
    have hi1_eq : i₁ = i₀ := hno0 i₁ i₀ hpar1 hi₀
    have hh_eq : τ.history (0 : Fin 3) answer = h0 :=
      coupledLang_history_indep τ b1 b1_zero b2_zero b2_zero 0 answer
    have hbad : b1 (τ.path (0 : Fin 3) (τ.history 0 answer) j 0)
        (τ.path (0 : Fin 3) (τ.history 0 answer) j 1) := by
      dsimp only [b1]
      rw [hp0, hh_eq, hi1_eq]
    have hnbad := (BoundedFormula.realize_inf.mp hjmat).1
    rw [BoundedFormula.realize_not, BoundedFormula.realize_rel] at hnbad
    exact hnbad hbad
  · let _inst : coupledLang.Structure (Fin 3) := fin3CoupledStruct b1_zero b2_zero
    have hmod : (Fin 3) ⊨ coupledTheory :=
      fin3CoupledStruct_models b1_zero b2_zero (fun _ _ ⟨h, _⟩ => h) (fun _ _ _ _ ⟨h, _⟩ => h)
    have hfv : ∀ i : Fin τ.length,
        τ.FalsifierValid coupledLe coupledFormula (0 : Fin 3) (τ.history 0 answer) i := by
      intro i
      rw [τ.falsifierValid_iff_parent_path, realize_coupledLe, τ.history_odd]
      exact Nat.zero_le _
    obtain ⟨j, hjle, hjd, _⟩ :=
      @hwin.2 (Fin 3) (fin3CoupledStruct b1_zero b2_zero) hmod 0 answer hfv
    obtain ⟨i₁, _, hpar1, _⟩ := depth2_node_ancestor τ 0 (τ.history 0 answer) hjle hjd
    exact hex ⟨i₁, hpar1⟩

/-- Parametric `ℕ` board structure for `coupledLang` used in `coupled_no_depth1_backtracking_fails`. -/
@[reducible]
def natCoupledStruct (b2 : ℕ → ℕ → ℕ → ℕ → Prop) : coupledLang.Structure ℕ where
  funMap
    | CoupledFunc.c0, _ => 0
    | CoupledFunc.c1, _ => 1
    | CoupledFunc.c2, _ => 2
  RelMap
    | CoupledRel.le, v => v 0 ≤ v 1 ∨ v 0 = 0 ∨ v 1 = 2
    | CoupledRel.bad1, _ => False
    | CoupledRel.bad2, v => b2 (v 0) (v 1) (v 2) (v 3)

/-- Helper: every `coupledLang` term evaluates identically across all `natCoupledStruct` boards. -/
theorem natCoupledStruct_term_indep {α : Type*} (t : coupledLang.Term α)
    (b2 b2' : ℕ → ℕ → ℕ → ℕ → Prop) (v : α → ℕ) :
    @Term.realize coupledLang ℕ (natCoupledStruct b2) α v t =
      @Term.realize coupledLang ℕ (natCoupledStruct b2') α v t := by
  induction t with
  | var a => rfl
  | func f ts _ => cases f <;> rfl

/-- Helper: every `QuasiStrategy` produces identical history across all `natCoupledStruct` boards. -/
theorem natCoupledStruct_history_indep (τ : QuasiStrategy coupledLang)
    (b2 b2' : ℕ → ℕ → ℕ → ℕ → Prop) (n₀ : ℕ) (ans : ℕ → ℕ) :
    @QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) n₀ ans =
      @QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2') n₀ ans := by
  unfold QuasiStrategy.history
  suffices ∀ i, @QuasiStrategy.historyUpTo coupledLang τ ℕ (natCoupledStruct b2) n₀ ans i =
      @QuasiStrategy.historyUpTo coupledLang τ ℕ (natCoupledStruct b2') n₀ ans i from this τ.length
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [QuasiStrategy.historyUpTo, ih]
    split_ifs with hi
    · rw [natCoupledStruct_term_indep _ b2 b2']
    · rfl

/-- **`P9.1` Negative Witness B (`coupled_no_depth1_backtracking_fails`):** No `QuasiStrategy`
without depth-1 backtracking can universally win `coupledFormula` over `coupledTheory`. -/
theorem coupled_no_depth1_backtracking_fails (τ : QuasiStrategy coupledLang)
    (hno1 : τ.HasNoDepth1Backtracking) :
    ¬ τ.IsUniversalWinning coupledTheory coupledLe coupledFormula := by
  intro hwin
  let ans : ℕ → ℕ := fun i => i
  let h0 : ℕ → ℕ := @QuasiStrategy.history coupledLang τ ℕ
    (natCoupledStruct (fun _ _ _ _ => False)) 0 ans
  let b2 : ℕ → ℕ → ℕ → ℕ → Prop := fun _ x₁ y₂ _ =>
    ∃ (i₂ : Fin τ.length), (τ.parent i₂ : ℕ) = x₁ + 1 ∧
      τ.depth (τ.parent i₂) = 1 ∧ y₂ = h0 (2 * i₂)
  let _inst : coupledLang.Structure ℕ := natCoupledStruct b2
  have hmod : @Theory.Model coupledLang ℕ (natCoupledStruct b2) coupledTheory := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with rfl | rfl | rfl | rfl
    · rw [Sentence.Realize, Formula.Realize, coupledAxZeroLe, BoundedFormula.realize_all]
      intro z
      rw [BoundedFormula.realize_rel]
      exact Or.inl (Nat.zero_le _)
    · rw [Sentence.Realize, Formula.Realize, coupledAxBounds01, BoundedFormula.realize_inf,
        BoundedFormula.realize_rel, BoundedFormula.realize_rel]
      exact ⟨Or.inl (Nat.zero_le 2), Or.inl (Nat.le_succ 1)⟩
    · rw [Sentence.Realize, Formula.Realize, coupledAxLevel1, BoundedFormula.realize_all]; intro _
      rw [BoundedFormula.realize_all]; intro _
      rw [BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_rel]
      rintro ⟨h, _⟩; exact h
    · rw [Sentence.Realize, Formula.Realize, coupledAxLevel2, BoundedFormula.realize_all]; intro y₁
      rw [BoundedFormula.realize_all]; intro x₁
      rw [BoundedFormula.realize_all]; intro a
      rw [BoundedFormula.realize_all]; intro b
      rw [BoundedFormula.realize_not, BoundedFormula.realize_inf,
        BoundedFormula.realize_rel, BoundedFormula.realize_rel]
      rintro ⟨⟨i₂, hp₂, hd₂, h0_eq⟩, ⟨i₂', hp₂', _, h1_eq⟩⟩
      have hi_eq : i₂ = i₂' := hno1 i₂ i₂' hd₂ (hp₂.trans hp₂'.symm)
      subst hi_eq
      have : (0 : ℕ) = 1 := h0_eq.trans h1_eq.symm
      omega
  have hfv : ∀ i : Fin τ.length,
      @QuasiStrategy.FalsifierValid coupledLang τ ℕ (natCoupledStruct b2) 2
        coupledLe coupledFormula (0 : ℕ)
        (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) i := by
    intro i
    rw [τ.falsifierValid_iff_parent_path, realize_coupledLe]
    exact Or.inr (Or.inr rfl)
  obtain ⟨j, hjle, hjd, hjmat⟩ := @hwin.2 ℕ (natCoupledStruct b2) hmod 0 ans hfv
  obtain ⟨i₁, i₂, _, hpar2, hj_eq, _, hp1, hp2, _⟩ :=
    depth2_node_ancestor τ 0
      (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) hjle hjd
  have hh_eq : @QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans = h0 :=
    natCoupledStruct_history_indep τ b2 (fun _ _ _ _ => False) 0 ans
  have hx1 : τ.path (0 : ℕ)
      (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) j 1 = i₁.val := by
    rw [hp1, τ.history_odd]
  have hy2 : τ.path (0 : ℕ)
      (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) j 2 = h0 (2 * i₂) := by
    rw [hp2, hh_eq]
  have hd_par2 : τ.depth (τ.parent i₂) = 1 := by
    have hsucc := τ.depth_succ_of_lt i₂
    have hdj : τ.depth j = τ.depth (i₂.val + 1) := congrArg τ.depth hj_eq
    omega
  have hbad2 : b2
      (τ.path (0 : ℕ) (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) j 0)
      (τ.path (0 : ℕ) (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) j 1)
      (τ.path (0 : ℕ) (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) j 2)
      (τ.path (0 : ℕ) (@QuasiStrategy.history coupledLang τ ℕ (natCoupledStruct b2) 0 ans) j 3) := by
    refine ⟨i₂, ?_, hd_par2, hy2⟩
    rw [hx1, hpar2]
  have hnbad2 := (BoundedFormula.realize_inf.mp hjmat).2
  rw [BoundedFormula.realize_not, BoundedFormula.realize_rel] at hnbad2
  exact hnbad2 hbad2

/-- **`P9.1` Main Separation (`coupled_nonBacktracking_fails`):** No non-backtracking
`QuasiStrategy` can universally win `coupledFormula` over `coupledTheory`, strictly separating
`k = 2` tree-exploration strategies from non-backtracking strategies. -/
theorem coupled_nonBacktracking_fails (τ : QuasiStrategy coupledLang)
    (hnb : τ.IsNonBacktracking) :
    ¬ τ.IsUniversalWinning coupledTheory coupledLe coupledFormula :=
  coupled_no_depth0_backtracking_fails τ (τ.isNonBacktracking_implies_no_depth0_and_depth1 hnb).1

end CoupledK2Separation

/-! ## Section 5: `P9.2` — Exact `k`-Round `b`-ary Exploration Tree Move and Leaf Bounds -/

section BaryTreeBounds

/-- Total number of moves (non-root nodes) in a complete `b`-ary exploration tree of depth `k`:
`∑_{d = 0}^{k - 1} b ^ (d + 1)`. -/
def baryTreeMoves (b k : ℕ) : ℕ :=
  ∑ d ∈ Finset.range k, b ^ (d + 1)

/-- Number of depth-`k` leaves in a complete `b`-ary exploration tree of depth `k`: `b ^ k`. -/
def baryTreeLeaves (b k : ℕ) : ℕ :=
  b ^ k

/-- Recurrence for `baryTreeMoves`: adding round `k + 1` adds `b ^ (k + 1)` leaves. -/
theorem baryTreeMoves_succ (b k : ℕ) :
    baryTreeMoves b (k + 1) = baryTreeMoves b k + b ^ (k + 1) := by
  simp [baryTreeMoves, Finset.sum_range_succ]

/-- For branching factor `b = 1` (non-backtracking single path), `baryTreeMoves 1 k = k` and
`baryTreeLeaves 1 k = 1`. -/
theorem baryTreeMoves_one (k : ℕ) :
    baryTreeMoves 1 k = k ∧ baryTreeLeaves 1 k = 1 := by
  simp [baryTreeMoves, baryTreeLeaves]

/-- Exact match with `P9.1` (`b = 2, k = 2`): `6` moves and `4` leaves. -/
theorem baryTreeMoves_two_two :
    baryTreeMoves 2 2 = 6 ∧ baryTreeLeaves 2 2 = 4 := by
  decide

/-- **`P9.2` Exact Geometric Sum Identity:** `(b - 1) * baryTreeMoves b k = b * (b ^ k - 1)` for
all `b ≥ 1` and `k : ℕ`. -/
theorem baryTreeMoves_mul_pred (b k : ℕ) (hb : 1 ≤ b) :
    (b - 1) * baryTreeMoves b k = b * (baryTreeLeaves b k - 1) := by
  induction k with
  | zero => simp [baryTreeMoves, baryTreeLeaves]
  | succ k ih =>
    rw [baryTreeMoves_succ, Nat.mul_add, ih]
    simp only [baryTreeLeaves]
    have hpow : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    have hpow1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
    have hsub1 : (b - 1) * b ^ (k + 1) + b ^ (k + 1) = b * b ^ (k + 1) := by
      rw [← Nat.add_one_mul]; congr 1; omega
    have hmul : b * (b ^ k - 1) + b = b * b ^ k := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right b hpow
    have hmul2 : b * (b ^ (k + 1) - 1) + b = b * b ^ (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right b hpow1
    have hp : b ^ (k + 1) = b * b ^ k := by rw [pow_succ, Nat.mul_comm]
    omega

/-- **`P9.2` Exact Move/Leaf Linear Equation:** For `b ≥ 1`,
`(b - 1) * baryTreeMoves b k + b = b * baryTreeLeaves b k`. -/
theorem baryTreeMoves_exact_ratio (b k : ℕ) (hb : 1 ≤ b) :
    (b - 1) * baryTreeMoves b k + b = b * baryTreeLeaves b k := by
  rw [baryTreeMoves_mul_pred b k hb]
  simp only [baryTreeLeaves]
  have hpow : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel]
  exact Nat.le_mul_of_pos_right b hpow

/-- **`P9.2` Tight Move/Leaf Envelope (`b ≥ 2`, `k ≥ 1`):**
`baryTreeLeaves b k ≤ baryTreeMoves b k ≤ 2 * baryTreeLeaves b k`. -/
theorem baryTreeMoves_leaf_bounds (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) :
    baryTreeLeaves b k ≤ baryTreeMoves b k ∧
      baryTreeMoves b k ≤ 2 * baryTreeLeaves b k := by
  refine ⟨?_, ?_⟩
  · cases k with
    | zero => omega
    | succ k' =>
      rw [baryTreeMoves_succ]
      exact Nat.le_add_left _ _
  · have hrat := baryTreeMoves_exact_ratio b k (by omega)
    have h1 : b ≤ 2 * (b - 1) := by omega
    have h2 : (b - 1) * baryTreeMoves b k ≤ b * baryTreeLeaves b k := by omega
    have h3 : b * baryTreeLeaves b k ≤ (2 * (b - 1)) * baryTreeLeaves b k :=
      Nat.mul_le_mul_right _ h1
    have h4 : (b - 1) * baryTreeMoves b k ≤ (b - 1) * (2 * baryTreeLeaves b k) := by
      calc (b - 1) * baryTreeMoves b k ≤ (2 * (b - 1)) * baryTreeLeaves b k := le_trans h2 h3
        _ = (b - 1) * (2 * baryTreeLeaves b k) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- Parent index in the breadth-first `b`-ary heap numbering (`0` = root; node `j + 1` has parent
`j / b`, which is strictly less than `j + 1`). -/
def baryParentIdx (b : ℕ) (i : ℕ) : ℕ :=
  i / b

/-- For every `b : ℕ`, `baryParentIdx b i < i + 1`. -/
theorem baryParentIdx_lt (b i : ℕ) : baryParentIdx b i < i + 1 :=
  Nat.lt_succ_of_le (Nat.div_le_self i b)

/-- Breadth-first canonical complete `b`-ary `k`-round `QuasiStrategy` of exact length
`baryTreeMoves b k`, playing a constant symbol `c` at every move. -/
def completeBaryStrategy {L : Language.{u, v}} (b k : ℕ) (c : L.Constants) :
    QuasiStrategy L where
  length := baryTreeMoves b k
  move _ := c.term
  parent i := ⟨baryParentIdx b i.val, baryParentIdx_lt b i.val⟩

/-- Node-count boundary `nodeBound b d = 1 + baryTreeMoves b d`: node indices `< nodeBound b d`
are precisely the nodes of depth `≤ d`. -/
def baryLevelEnd (b d : ℕ) : ℕ :=
  1 + baryTreeMoves b d

/-- Exact depth characterization for the breadth-first `b`-ary tree: every node `j` with
`j < baryLevelEnd b d` has `depth ≤ d`, and if `baryLevelEnd b d ≤ j` then `d < depth j`
(for `j ≤ baryTreeMoves b k`). -/
theorem baryLevelEnd_succ (b d : ℕ) :
    baryLevelEnd b (d + 1) = baryLevelEnd b d + b ^ (d + 1) := by
  simp [baryLevelEnd, baryTreeMoves_succ, Nat.add_assoc]

/-- Division recurrence for `baryLevelEnd`: `j / b < baryLevelEnd b d ↔ j + 1 < baryLevelEnd b (d + 1)`. -/
theorem bary_div_lt_levelEnd (b d j : ℕ) (hb : 1 ≤ b) :
    j / b < baryLevelEnd b d ↔ j + 1 < baryLevelEnd b (d + 1) := by
  have hmul : b * baryLevelEnd b d = baryTreeMoves b (d + 1) := by
    induction d with
    | zero => simp [baryLevelEnd, baryTreeMoves]
    | succ d ih =>
      rw [baryLevelEnd_succ, Nat.mul_add, ih, baryTreeMoves_succ (k := d + 1)]
      ring
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b), Nat.mul_comm, hmul]
  simp only [baryLevelEnd]
  omega

/-- Exact depth theorem for `completeBaryStrategy`: every node `j ≤ baryTreeMoves b k` has
`depth j ≤ d ↔ j < baryLevelEnd b d` (for all `d ≤ k`). -/
theorem completeBaryStrategy_depth_le_iff {L : Language.{u, v}} (b k : ℕ) (hb : 1 ≤ b)
    (c : L.Constants) :
    ∀ (j : ℕ), j ≤ baryTreeMoves b k → ∀ (d : ℕ),
      (completeBaryStrategy b k c).depth j ≤ d ↔ j < baryLevelEnd b d := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj d
    cases j with
    | zero =>
      simp [baryLevelEnd]
    | succ i =>
      have hi : i < baryTreeMoves b k := by omega
      have hdp := (completeBaryStrategy b k c).depth_succ_of_lt ⟨i, hi⟩
      change (completeBaryStrategy b k c).depth (i + 1) =
        (completeBaryStrategy b k c).depth (i / b) + 1 at hdp
      rw [hdp]
      cases d with
      | zero =>
        simp [baryLevelEnd, baryTreeMoves]
      | succ d' =>
        have hlt_i : i / b < i + 1 := baryParentIdx_lt b i
        have hle_i : i / b ≤ baryTreeMoves b k := le_trans (Nat.div_le_self i b) (by omega)
        rw [Nat.succ_le_succ_iff, ih (i / b) hlt_i hle_i d', bary_div_lt_levelEnd b d' i hb]

/-- Every move of `completeBaryStrategy b k` extends a node of depth `< k` (valid tree depth). -/
theorem completeBaryStrategy_depth_parent_lt {L : Language.{u, v}} (b k : ℕ) (hb : 1 ≤ b)
    (c : L.Constants) (i : Fin (completeBaryStrategy b k c).length) :
    (completeBaryStrategy b k c).depth ((completeBaryStrategy b k c).parent i) < k := by
  cases k with
  | zero =>
    have := i.isLt
    simp [completeBaryStrategy, baryTreeMoves] at this
  | succ k' =>
    rw [Nat.lt_succ_iff]
    have hi : i.val < baryTreeMoves b (k' + 1) := i.isLt
    have hpar_le : i.val / b ≤ baryTreeMoves b (k' + 1) :=
      le_trans (Nat.div_le_self _ _) (Nat.le_of_lt hi)
    change (completeBaryStrategy b (k' + 1) c).depth (i.val / b) ≤ k'
    rw [completeBaryStrategy_depth_le_iff b (k' + 1) hb c (i.val / b) hpar_le k',
      bary_div_lt_levelEnd b k' i.val hb]
    simp only [baryLevelEnd]
    omega

/-- Exact count of depth-`k` leaves in `completeBaryStrategy b k`: precisely `baryTreeLeaves b k = b ^ k`. -/
theorem completeBaryStrategy_leaf_count {L : Language.{u, v}} (b k : ℕ) (hb : 1 ≤ b)
    (c : L.Constants) :
    ((Finset.range (baryTreeMoves b k + 1)).filter
      (fun j => (completeBaryStrategy b k c).depth j = k)).card =
      baryTreeLeaves b k := by
  cases k with
  | zero =>
    have hfilt0 : (Finset.range (baryTreeMoves b 0 + 1)).filter
        (fun j => (completeBaryStrategy b 0 c).depth j = 0) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, baryTreeMoves,
        Finset.range_zero, Finset.sum_empty, Nat.zero_add, Nat.lt_one_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact QuasiStrategy.depth_zero _⟩⟩
    rw [hfilt0, Finset.card_singleton]
    rfl
  | succ k' =>
    have hfilt : (Finset.range (baryTreeMoves b (k' + 1) + 1)).filter
        (fun j => (completeBaryStrategy b (k' + 1) c).depth j = k' + 1) =
        Finset.Ico (baryLevelEnd b k') (baryLevelEnd b (k' + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hj, hdj⟩
        have hjle : j ≤ baryTreeMoves b (k' + 1) := by omega
        have h1 : j < baryLevelEnd b (k' + 1) :=
          (completeBaryStrategy_depth_le_iff b (k' + 1) hb c j hjle (k' + 1)).mp (by omega)
        have h2 : ¬ j < baryLevelEnd b k' := by
          intro hlt
          have := (completeBaryStrategy_depth_le_iff b (k' + 1) hb c j hjle k').mpr hlt
          omega
        exact ⟨Nat.not_lt.mp h2, h1⟩
      · rintro ⟨hlo, hhi⟩
        have hjle : j ≤ baryTreeMoves b (k' + 1) := by
          simp only [baryLevelEnd] at hhi; omega
        have hle : (completeBaryStrategy b (k' + 1) c).depth j ≤ k' + 1 :=
          (completeBaryStrategy_depth_le_iff b (k' + 1) hb c j hjle (k' + 1)).mpr hhi
        have hgt : ¬ (completeBaryStrategy b (k' + 1) c).depth j ≤ k' := by
          intro h
          have := (completeBaryStrategy_depth_le_iff b (k' + 1) hb c j hjle k').mp h
          omega
        exact ⟨by omega, by omega⟩
    rw [hfilt, Nat.card_Ico, baryLevelEnd_succ, Nat.add_sub_cancel_left]
    rfl

end BaryTreeBounds

end PNP.TreeExplorationHerbrandGameCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Sort
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Substructures
import Mathlib.Tactic.FinCases
import PNP.TreeExplorationHerbrandGameCore

/-!
# Arbitrary-`k` Bounded-Alternation Game-Theoretic Witnessing (`Li–Oliveira '23`)

This module proves the full arbitrary-`k` bounded-alternation game-theoretic witnessing theorem of:
- J. Li & I. C. Oliveira, *"Unprovability of Strong Complexity Lower Bounds in Bounded
  Arithmetic"*, *STOC 2023*, pp. 1051–1057 (`doi:10.1145/3564246.3585144`, Theorem 1.6 /
  Theorem 3.1 / Appendix B.1),

discharging the `GameTheoreticWitnessingWanted.lean` specification `game_theoretic_witnessing`:

> Let `T` be a universal first-order theory over a language `L` of arbitrary cardinality, closed
> under if-then-else, with a quantifier-free bounding formula `le(a, b)` and a constant `zero`
> satisfying `T ⊨ ∀ z, le(0, z)`. For every `k : ℕ` and every `k`-round bounded alternating
> formula `φ(x) = ∃ y₁ ≤ t₁ ∀ x₁ ≤ s₁ ⋯ ∃ yₖ ≤ tₖ ∀ xₖ ≤ sₖ ϕ(x, y⃗, x⃗)` with `ϕ` quantifier-free,
> `T ⊨ ∀ x, φ(x)` if and only if there exists a finite (`O(1)`-move) universal winning
> `L`-term `QuasiStrategy` in the `k`-round tree-exploration Herbrand game of `φ`.

## Architecture

1. **Semantic Entailment, `leZeroSentence`, & If-Then-Else Closure (`Section 1`):**
   - `TheoryEntails`, `TheoryEntailsFormula`, `ClosedUnderIfThenElse`, `leZeroSentence`,
     `realize_castLE_of_isQF`, and iterated QF case-splitting `iteListTerm_spec` over `Fin 1 ⊕ Fin m`.
2. **Soundness (`←`, `Section 2`):**
   - `soundness_of_universalWinning`: constructs an explicit recursive bound-respecting falsifier
     adversary using `T ⊨ ∀ z, le(0, z)` as the fallback move when a branch is violated.
3. **Bounded-to-Unbounded Reduction & Strategy Clamping (`Section 3`):**
   - `unboundedMatrixFrom`, `unboundedPrefix`, semantic equivalence
     `realize_prefixFrom_iff_unboundedPrefix`, `pureMove`, `pathTerm`, and
     `unbounded_to_bounded_strategy` clamping any unbounded winning `QuasiStrategy` into a valid
     bounded `IsUniversalWinning` strategy via `ClosedUnderIfThenElse` and `T ⊨ ∀ z, le(0, z)`.
4. **Unbounded Compactness / Herbrand Tree-Exploration Extraction (`Section 4`):**
   - Universe-preserving Skolem expansion `skolemLang L k`, Herbrand substructure countermodel
     (`not_satisfiable_refutationTheory`), Mathlib Compactness
     (`compactness_extracts_finite_tuples`), `appendBatch`, and size-ordered incremental tree
     construction (`extract_unbounded_quasiStrategy_of_finset`, `unbounded_game_witnessing`).
5. **Main Equivalence, Sound/Complete Proof Bridge, Sharpness Counterexamples, & `k = 1` KPT
   Deduction (`Section 5`):**
   - `game_theoretic_witnessing` and `game_theoretic_witnessing_of_sound_complete`.
   - Sharp necessity counterexamples proving none of the three hypotheses (`T.IsUniversal`,
     `T ⊨ ∀ z, le(0, z)`, `ClosedUnderIfThenElse T`) can be omitted.
   - `kpt_k1_witnessing_from_game_witnessing`: strict deduction of flat `k = 1` KPT witnessing.
-/

set_option autoImplicit false

universe u v w

namespace PNP.LiOliveiraBoundedAlternationWitnessing

open FirstOrder FirstOrder.Language PNP.TreeExplorationHerbrandGameCore

/-! ## Section 1: Semantic Entailment, `leZeroSentence`, and If-Then-Else Closure -/

section SemanticSetup

variable {L : Language.{u, v}}

/-- Semantic entailment of an `L`-sentence `σ` from an `L`-theory `T` across all nonempty models
in the canonical universe `Type (max u v)`. -/
def TheoryEntails (T : L.Theory) (σ : L.Sentence) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], M ⊨ σ

/-- Semantic entailment of a free-variable formula `ψ : L.Formula (Fin n)` from `T` across all
nonempty models `M ⊨ T` and all valuations `v : Fin n → M`. -/
def TheoryEntailsFormula (T : L.Theory) {n : ℕ} (ψ : L.Formula (Fin n)) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (v : Fin n → M), ψ.Realize v

/-- Any `L`-structure over a language possessing a constant `zero : L.Constants` is automatically
nonempty. -/
theorem nonempty_of_constant {M : Type w} [L.Structure M] (zero : L.Constants) : Nonempty M :=
  ⟨zero.term.realize (default : Empty → M)⟩

/-- Closure of a theory `T` under quantifier-free if-then-else: for every quantifier-free
`ψ(x⃗)` and terms `t₁(x⃗), t₂(x⃗)`, some term `t(x⃗)` satisfies
`T ⊨ (t = t₁ ∧ ψ) ∨ (t = t₂ ∧ ¬ψ)`. -/
def ClosedUnderIfThenElse (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (ψ : L.Formula (Fin n)), ψ.IsQF → ∀ t₁ t₂ : L.Term (Fin n),
    ∃ t : L.Term (Fin n),
      TheoryEntailsFormula T (((t.equal t₁) ⊓ ψ) ⊔ ((t.equal t₂) ⊓ ψ.not))

/-- The sentence `∀ z, le(0, z)` asserting that the constant `zero` is valid under every bound. -/
def leZeroSentence (le : L.Formula (Fin 2)) (zero : L.Constants) : L.Sentence :=
  ∀' ((le.subst ![zero.term, Term.var (0 : Fin 1)] : L.Formula (Fin 1)).relabel
    (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1)))

/-- Realization of `leZeroSentence le zero` holds iff `le(0^M, z)` for all `z : M`. -/
theorem realize_leZeroSentence {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (zero : L.Constants) :
    M ⊨ leZeroSentence le zero ↔
      ∀ z : M, le.Realize ![zero.term.realize (default : Empty → M), z] := by
  simp only [Sentence.Realize, leZeroSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel, BoundedFormula.realize_subst, Formula.Realize]
  have hdef : ∀ z : M,
      (Fin.snoc (default : Fin 0 → M) z ∘ Fin.natAdd 1 : Fin 0 → M) = default := by
    intro z; funext i; exact Fin.elim0 i
  have hfn : ∀ z : M,
      (fun i : Fin 2 =>
        (![zero.term, Term.var (0 : Fin 1)] i).realize
          (Sum.elim (default : Empty → M)
            (Fin.snoc (default : Fin 0 → M) z ∘ Fin.castAdd 0) ∘
            fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1))) =
      ![zero.term.realize (default : Empty → M), z] := by
    intro z; funext i; fin_cases i
    · simp only [Constants.term, Term.realize_func]
      exact congrArg (Structure.funMap (L := L) zero) (Subsingleton.elim _ _)
    · simp [Matrix.cons_val_one, Term.realize_var, Function.comp, Fin.snoc]
  constructor
  · intro h z
    have hz := h z
    rwa [hdef z, hfn z] at hz
  · intro h z
    rw [hdef z, hfn z]
    exact h z

/-- General realization lemma for `BoundedFormula.castLE` on quantifier-free bounded formulas
at arbitrary `m ≤ n`. -/
theorem realize_castLE_of_isQF {M : Type w} [L.Structure M] {α : Type*} :
    ∀ {m n : ℕ} (h : m ≤ n) {φ : L.BoundedFormula α m} (_hφ : φ.IsQF)
      (v : α → M) (xs : Fin n → M),
      (φ.castLE h).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castLE h) := by
  intro m n h φ hφ
  induction hφ with
  | falsum => intro _ _; rfl
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      intro v xs
      change (Term.relabel (Sum.map id (Fin.castLE h)) t₁).realize (Sum.elim v xs) =
          (Term.relabel (Sum.map id (Fin.castLE h)) t₂).realize (Sum.elim v xs) ↔
        t₁.realize (Sum.elim v (xs ∘ Fin.castLE h)) = t₂.realize (Sum.elim v (xs ∘ Fin.castLE h))
      rw [Term.realize_relabel, Term.realize_relabel]
      have hs : Sum.elim v xs ∘ Sum.map id (Fin.castLE h) = Sum.elim v (xs ∘ Fin.castLE h) := by
        funext s; cases s <;> rfl
      rw [hs]
    | rel R ts =>
      intro v xs
      change Structure.RelMap R
          (fun i => (Term.relabel (Sum.map id (Fin.castLE h)) (ts i)).realize (Sum.elim v xs)) ↔
        Structure.RelMap R (fun i => (ts i).realize (Sum.elim v (xs ∘ Fin.castLE h)))
      have hs : Sum.elim v xs ∘ Sum.map id (Fin.castLE h) = Sum.elim v (xs ∘ Fin.castLE h) := by
        funext s; cases s <;> rfl
      refine Iff.of_eq (congrArg (Structure.RelMap R) ?_)
      funext i
      rw [Term.realize_relabel, hs]
  | imp _ _ ih₁ ih₂ =>
    intro v xs
    simp only [BoundedFormula.castLE, BoundedFormula.realize_imp]
    exact imp_congr (ih₁ v xs) (ih₂ v xs)

/-- `BoundedFormula.castLE` distributes over `⟹` (`imp`). -/
theorem castLE_imp_eq {α : Type*} {m n : ℕ} (h : m ≤ n) (φ₁ φ₂ : L.BoundedFormula α m) :
    (φ₁ ⟹ φ₂).castLE h = (φ₁.castLE h ⟹ φ₂.castLE h) :=
  rfl

/-- `BoundedFormula.castLE` distributes over `⊓` (`inf`). -/
theorem castLE_inf_eq {α : Type*} {m n : ℕ} (h : m ≤ n) (φ₁ φ₂ : L.BoundedFormula α m) :
    (φ₁ ⊓ φ₂).castLE h = (φ₁.castLE h ⊓ φ₂.castLE h) :=
  rfl

/-- Equivalence `Fin (1 + m) ≃ Fin 1 ⊕ Fin m` transporting `ClosedUnderIfThenElse` to
`Fin 1 ⊕ Fin m`. -/
def finAddEquiv (m : ℕ) : Fin (1 + m) ≃ Fin 1 ⊕ Fin m :=
  finSumFinEquiv.symm

/-- Quantifier-freeness is preserved under term substitution on formulas (`n = 0`). -/
theorem isQF_subst {α β : Type*} {ψ : L.Formula α} (hψ : ψ.IsQF) (f : α → L.Term β) :
    (ψ.subst f).IsQF := by
  induction hψ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Quantifier-freeness is preserved by `Term.equal`. -/
theorem isQF_equal {α : Type*} (t₁ t₂ : L.Term α) : (t₁.equal t₂).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

/-- Binary if-then-else term over `Fin 1 ⊕ Fin m` extracted from `ClosedUnderIfThenElse T`. -/
theorem iteTerm_fin1Sum {T : L.Theory} (hite : ClosedUnderIfThenElse T) {m : ℕ}
    (ψ : L.Formula (Fin 1 ⊕ Fin m)) (hψ : ψ.IsQF)
    (t₁ t₂ : L.Term (Fin 1 ⊕ Fin m)) :
    ∃ t : L.Term (Fin 1 ⊕ Fin m),
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
        (v : Fin 1 ⊕ Fin m → M),
        (ψ.Realize v → t.realize v = t₁.realize v) ∧
        (¬ ψ.Realize v → t.realize v = t₂.realize v) := by
  let e := finAddEquiv m
  let ψ' : L.Formula (Fin (1 + m)) := ψ.relabel e.symm
  let t₁' : L.Term (Fin (1 + m)) := t₁.relabel e.symm
  let t₂' : L.Term (Fin (1 + m)) := t₂.relabel e.symm
  obtain ⟨t', ht'⟩ := hite (1 + m) ψ' (hψ.relabel (Sum.inl ∘ e.symm)) t₁' t₂'
  refine ⟨t'.relabel e, fun M _ _ _ v => ?_⟩
  have hsat := ht' M (v ∘ e)
  simp only [Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.equal, BoundedFormula.realize_bdEqual] at hsat
  have hψ_iff : ψ'.Realize (v ∘ e) ↔ ψ.Realize v := by
    change (Formula.relabel e.symm ψ).Realize (v ∘ e) ↔ ψ.Realize v
    rw [Formula.realize_relabel]
    exact Iff.of_eq (congrArg (Formula.Realize ψ) (funext fun s => by simp))
  have ht_eq : (t'.relabel e).realize v = t'.realize (v ∘ e) := Term.realize_relabel
  have ht1_eq : t₁'.realize (v ∘ e) = t₁.realize v := by
    simp only [t₁', Term.realize_relabel]; congr 1; funext s; simp
  have ht2_eq : t₂'.realize (v ∘ e) = t₂.realize v := by
    simp only [t₂', Term.realize_relabel]; congr 1; funext s; simp
  have hre : ∀ u : L.Term (Fin (1 + m)),
      (u.relabel Sum.inl).realize (Sum.elim (v ∘ e) (default : Fin 0 → M)) = u.realize (v ∘ e) :=
    fun u => by rw [Term.realize_relabel]; rfl
  rw [hre t', hre t₁', hre t₂'] at hsat
  exact ⟨fun h => hsat.elim (fun ⟨heq, _⟩ => by rw [ht_eq, heq, ht1_eq])
      (fun ⟨_, hnot⟩ => absurd (hψ_iff.mpr h) hnot),
    fun h => hsat.elim (fun ⟨_, hpos⟩ => absurd (hψ_iff.mp hpos) h)
      (fun ⟨heq, _⟩ => by rw [ht_eq, heq, ht2_eq])⟩

/-- Exact first-match semantics for iterated quantifier-free if-then-else over a branch list. -/
noncomputable def firstBranchVal {M : Type w} [L.Structure M] {m : ℕ} (v : Fin 1 ⊕ Fin m → M)
    (fallback : L.Term (Fin 1 ⊕ Fin m)) :
    List (L.Formula (Fin 1 ⊕ Fin m) × L.Term (Fin 1 ⊕ Fin m)) → M
  | [] => fallback.realize v
  | (ψ, t) :: rest =>
    open Classical in
    if ψ.Realize v then t.realize v else firstBranchVal v fallback rest

/-- Exact `L`-term synthesis realizing `firstBranchVal` under `ClosedUnderIfThenElse T`. -/
theorem iteListTerm_spec {T : L.Theory} (hite : ClosedUnderIfThenElse T) {m : ℕ}
    (branches : List (L.Formula (Fin 1 ⊕ Fin m) × L.Term (Fin 1 ⊕ Fin m)))
    (hbranches : ∀ p ∈ branches, p.1.IsQF)
    (fallback : L.Term (Fin 1 ⊕ Fin m)) :
    ∃ t : L.Term (Fin 1 ⊕ Fin m),
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
        (v : Fin 1 ⊕ Fin m → M),
        t.realize v = firstBranchVal v fallback branches := by
  induction branches with
  | nil =>
    exact ⟨fallback, fun _ _ _ _ _ => rfl⟩
  | cons hd tl ih =>
    obtain ⟨t_tl, ht_tl⟩ := ih (fun p hp => hbranches p (List.mem_cons_of_mem hd hp))
    obtain ⟨t_hd, ht_hd⟩ := iteTerm_fin1Sum hite hd.1 (hbranches hd List.mem_cons_self) hd.2 t_tl
    refine ⟨t_hd, fun M _ _ _ v => ?_⟩
    simp only [firstBranchVal]
    by_cases h : hd.1.Realize v
    · simp only [h, ↓reduceIte]
      exact (ht_hd M v).1 h
    · simp only [h, ↓reduceIte]
      rw [(ht_hd M v).2 h, ht_tl M v]

/-- If every branch in `l₁` has a false guard, `firstBranchVal` skips directly to `l₂`. -/
theorem firstBranchVal_append_of_false {M : Type w} [L.Structure M] {m : ℕ}
    (v : Fin 1 ⊕ Fin m → M) (fallback : L.Term (Fin 1 ⊕ Fin m)) :
    ∀ (l₁ l₂ : List (L.Formula (Fin 1 ⊕ Fin m) × L.Term (Fin 1 ⊕ Fin m))),
      (∀ p ∈ l₁, ¬ p.1.Realize v) →
      firstBranchVal v fallback (l₁ ++ l₂) = firstBranchVal v fallback l₂
  | [], _, _ => rfl
  | (ψ, t) :: rest, l₂, h => by
    simp only [List.cons_append, firstBranchVal, h (ψ, t) List.mem_cons_self, ↓reduceIte]
    exact firstBranchVal_append_of_false v fallback rest l₂
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- If some branch in `l₁` has a true guard, `firstBranchVal` returns the value of some true branch
in `l₁`. -/
theorem firstBranchVal_mem_of_exists {M : Type w} [L.Structure M] {m : ℕ}
    (v : Fin 1 ⊕ Fin m → M) (fallback : L.Term (Fin 1 ⊕ Fin m)) :
    ∀ (l₁ l₂ : List (L.Formula (Fin 1 ⊕ Fin m) × L.Term (Fin 1 ⊕ Fin m))),
      (∃ p ∈ l₁, p.1.Realize v) →
      ∃ p ∈ l₁, p.1.Realize v ∧ firstBranchVal v fallback (l₁ ++ l₂) = p.2.realize v
  | [], _, ⟨_, hp, _⟩ => nomatch hp
  | (ψ, t) :: rest, l₂, hex => by
    by_cases h : ψ.Realize v
    · exact ⟨(ψ, t), List.mem_cons_self, h, by simp [firstBranchVal, h]⟩
    · have hex' : ∃ p ∈ rest, p.1.Realize v := by
        obtain ⟨p, hp, hpr⟩ := hex
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact absurd hpr h
        · exact ⟨p, hrest, hpr⟩
      obtain ⟨p, hp, hpr, hval⟩ := firstBranchVal_mem_of_exists v fallback rest l₂ hex'
      exact ⟨p, List.mem_cons_of_mem _ hp, hpr, by simpa [firstBranchVal, h] using hval⟩

/-- Finite conjunction of quantifier-free formulas over `α`. -/
def bigInf {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: rest => φ ⊓ bigInf rest

/-- `bigInf` preserves quantifier-freeness. -/
theorem bigInf_isQF {α : Type*} : ∀ {l : List (L.Formula α)},
    (∀ φ ∈ l, φ.IsQF) → (bigInf l).IsQF
  | [], _ => BoundedFormula.IsQF.top
  | φ :: _, h =>
    (h φ List.mem_cons_self).inf (bigInf_isQF (fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)))

/-- Realization of `bigInf l` holds iff every formula in `l` holds. -/
theorem realize_bigInf {M : Type w} [L.Structure M] {α : Type*} (v : α → M) :
    ∀ l : List (L.Formula α), (bigInf l).Realize v ↔ ∀ φ ∈ l, φ.Realize v
  | [] => by simp [bigInf, Formula.Realize]
  | φ :: rest => by
    simp only [bigInf, Formula.Realize, BoundedFormula.realize_inf, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr Iff.rfl (realize_bigInf v rest)

end SemanticSetup

/-! ## Section 2: Soundness Direction (`←`) via Recursive Falsifier Adversary -/

section Soundness

variable {L : Language.{u, v}}

/-- Recursively updated adversary answer sequence `advSeq i` stabilizing entries `< i`. -/
def advSeq {M : Type w} (z0 : M) (step : ℕ → (ℕ → M) → M) : ℕ → (ℕ → M)
  | 0 => fun _ ↦ z0
  | i + 1 => Function.update (advSeq z0 step i) i (step i (advSeq z0 step i))

/-- Earlier entries `m < i` of `advSeq` are stabilized once step `i` is reached. -/
theorem advSeq_agree {M : Type w} (z0 : M) (step : ℕ → (ℕ → M) → M) :
    ∀ {i j m : ℕ}, m < i → i ≤ j → advSeq z0 step j m = advSeq z0 step i m := by
  intro i j m hm hij
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    simp only [advSeq]
    rw [Function.update_of_ne (by omega)]
    exact ih

/-- The limit adversary answer function `advAnswer i := advSeq (i + 1) i`. -/
def advAnswer {M : Type w} (z0 : M) (step : ℕ → (ℕ → M) → M) (i : ℕ) : M :=
  advSeq z0 step (i + 1) i

/-- `advAnswer` equals `step i (advSeq z0 step i)` at every `i`. -/
theorem advAnswer_eq {M : Type w} (z0 : M) (step : ℕ → (ℕ → M) → M) (i : ℕ) :
    advAnswer z0 step i = step i (advSeq z0 step i) := by
  simp [advAnswer, advSeq]

/-- `advSeq z0 step i` agrees with `advAnswer` on all indices `j < i`. -/
theorem advSeq_eq_advAnswer {M : Type w} (z0 : M) (step : ℕ → (ℕ → M) → M) {i j : ℕ}
    (hj : j < i) : advSeq z0 step i j = advAnswer z0 step j := by
  unfold advAnswer
  exact advSeq_agree z0 step (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)

/-- Helper transporting `prefixFrom` realization across equal depth parameters. -/
theorem realize_prefixFrom_eq_depth {M : Type w} [L.Structure M] {k : ℕ}
    (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    (f : ℕ → M) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ ≤ k) (h₂ : d₂ ≤ k) :
    (prefixFrom le φ.bound (k - d₁) (2 * d₁) (φ.matrix.castLE (by omega))).Realize
      (fun _ ↦ n₀) (fun e : Fin (2 * d₁) ↦ f e) ↔
    (prefixFrom le φ.bound (k - d₂) (2 * d₂) (φ.matrix.castLE (by omega))).Realize
      (fun _ ↦ n₀) (fun e : Fin (2 * d₂) ↦ f e) := by
  subst hd; rfl

/-- Helper unfolding one step of `prefixFrom le φ.bound (k - d) (2 * d)` when `d < k`. -/
theorem realize_prefixFrom_sub_step {M : Type w} [L.Structure M] {k : ℕ}
    (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    {d : ℕ} (hd : d < k) (xs : Fin (2 * d) → M) :
    (prefixFrom le φ.bound (k - d) (2 * d) (φ.matrix.castLE (by omega))).Realize
      (fun _ ↦ n₀) xs ↔
      ∃ y : M,
        le.Realize ![y, (φ.bound (2 * d)).realize (Sum.elim (fun _ ↦ n₀) xs)] ∧
        ∀ x : M,
          le.Realize ![x, (φ.bound (2 * d + 1)).realize (Sum.elim (fun _ ↦ n₀) (Fin.snoc xs y))] →
          (prefixFrom le φ.bound (k - (d + 1)) (2 * (d + 1)) (φ.matrix.castLE (by omega))).Realize
            (fun _ ↦ n₀) (Fin.snoc (Fin.snoc xs y) x) := by
  have hsub : k - d = (k - (d + 1)) + 1 := by omega
  have h1 : ∀ (r : ℕ) (hr : r = (k - (d + 1)) + 1) (hle : 2 * k ≤ 2 * d + 2 * r),
      (prefixFrom le φ.bound r (2 * d) (φ.matrix.castLE hle)).Realize (fun _ ↦ n₀) xs ↔
      ∃ y : M,
        le.Realize ![y, (φ.bound (2 * d)).realize (Sum.elim (fun _ ↦ n₀) xs)] ∧
        ∀ x : M,
          le.Realize ![x, (φ.bound (2 * d + 1)).realize (Sum.elim (fun _ ↦ n₀) (Fin.snoc xs y))] →
          (prefixFrom le φ.bound (k - (d + 1)) (2 * (d + 1)) (φ.matrix.castLE (by omega))).Realize
            (fun _ ↦ n₀) (Fin.snoc (Fin.snoc xs y) x) := by
    intro r hr hle
    subst hr
    rw [realize_prefixFrom_succ]
    refine exists_congr fun y => and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_)
    simp only [BoundedFormula.castLE_castLE]
    rfl
  exact h1 (k - d) hsub (by omega)

/-- **Soundness Direction (`soundness_of_universalWinning`):** If a universal winning `L`-strategy
`τ` exists for `φ` over `T` (with `T ⊨ ∀ z, le(0, z)`), then `T ⊨ ∀ x, φ(x)`. -/
theorem soundness_of_universalWinning {T : L.Theory} {k : ℕ} (le : L.Formula (Fin 2))
    (zero : L.Constants) (hzero : TheoryEntails T (leZeroSentence le zero))
    (φ : BoundedAlternation L k) (τ : QuasiStrategy L)
    (hwin : τ.IsUniversalWinning T le φ) :
    TheoryEntails T (φ.toSentence le) := by
  classical
  intro M _ _ _
  rw [realize_toSentence]
  intro n₀
  by_contra hnot
  have hz_all : ∀ z : M, le.Realize ![zero.term.realize (default : Empty → M), z] :=
    (realize_leZeroSentence le zero).mp (hzero M)
  let z0 : M := zero.term.realize (default : Empty → M)
  let step (i : ℕ) (a : ℕ → M) : M :=
    if hi : i < τ.length then
      let idx : Fin τ.length := ⟨i, hi⟩
      let p : ℕ := τ.parent idx
      let d : ℕ := τ.depth p
      if hd : d < k then
        let hi_hist := τ.historyUpTo n₀ a i
        let y_i : M := (τ.move idx).realize (Sum.elim (fun _ ↦ n₀) fun j : Fin _ ↦ hi_hist j)
        let xp : Fin (2 * d) → M := fun e ↦ τ.path n₀ hi_hist p e
        let s_val : M := (φ.bound (2 * d + 1)).realize (Sum.elim (fun _ ↦ n₀) (Fin.snoc xp y_i))
        let P : M → Prop := fun x ↦
          le.Realize ![x, s_val] ∧
          ¬ (prefixFrom le φ.bound (k - (d + 1)) (2 * (d + 1))
              (φ.matrix.castLE (by omega))).Realize (fun _ ↦ n₀)
              (Fin.snoc (Fin.snoc xp y_i) x)
        if hex : ∃ x : M, P x then Classical.choose hex else z0
      else z0
    else z0
  let ans : ℕ → M := advAnswer z0 step
  let h : ℕ → M := τ.history n₀ ans
  have hhist_eq : ∀ (i : ℕ), i ≤ τ.length → ∀ m < 2 * i,
      τ.historyUpTo n₀ (advSeq z0 step i) i m = h m := by
    intro i hi m hm
    have hcongr : τ.historyUpTo n₀ (advSeq z0 step i) i = τ.historyUpTo n₀ ans i :=
      τ.historyUpTo_congr_answer n₀ _ ans i (fun j hj => advSeq_eq_advAnswer z0 step hj)
    rw [hcongr]
    exact (τ.historyUpTo_agree n₀ ans hm hi).symm
  have hpath_eq : ∀ (i : ℕ), i ≤ τ.length → ∀ (p : ℕ), p ≤ i →
      τ.path n₀ (τ.historyUpTo n₀ (advSeq z0 step i) i) p = τ.path n₀ h p := by
    intro i hi p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hpi; cases p with
      | zero => simp [QuasiStrategy.path_zero]
      | succ q =>
        have hq : q < τ.length := by omega
        have hpar_lt : (τ.parent ⟨q, hq⟩ : ℕ) < q + 1 := (τ.parent ⟨q, hq⟩).isLt
        have ih_par := ih (τ.parent ⟨q, hq⟩) hpar_lt (by omega)
        funext e; rw [QuasiStrategy.path, QuasiStrategy.path]; simp only [hq, ↓reduceDIte]
        rw [ih_par, hhist_eq i hi (2 * q) (by omega), hhist_eq i hi (2 * q + 1) (by omega)]
  have hfv : ∀ i : Fin τ.length, τ.FalsifierValid le φ n₀ h i := by
    intro i; rw [τ.falsifierValid_iff_parent_path]
    have hdp : τ.depth (τ.parent i) < k := hwin.1.1 i
    have hhi_h := hhist_eq i.val (Nat.le_of_lt i.isLt)
    have hp_h := hpath_eq i.val (Nat.le_of_lt i.isLt) (τ.parent i) (Nat.lt_succ_iff.mp (τ.parent i).isLt)
    have hy_eq : h (2 * i.val) = (τ.move i).realize (Sum.elim (fun _ ↦ n₀)
        fun j : Fin (2 * i.val) ↦ τ.historyUpTo n₀ (advSeq z0 step i.val) i.val j) := by
      have hev : h (2 * i.val) = _ := τ.history_even n₀ ans i
      rw [hev]; congr 1; funext s; cases s with
      | inl _ => rfl | inr j => exact (hhi_h j.val j.isLt).symm
    have hodd : h (2 * i.val + 1) = step i.val (advSeq z0 step i.val) :=
      (τ.history_odd n₀ ans i).trans (advAnswer_eq z0 step i.val)
    rw [hodd]
    dsimp only [step]
    simp only [i.isLt, hdp, ↓reduceDIte]
    split_ifs with hex
    · have hspec := (Classical.choose_spec hex).1
      have harg_eq :
          (φ.bound (2 * τ.depth (τ.parent i) + 1)).realize
            (Sum.elim (fun _ ↦ n₀)
              (Fin.snoc (fun e : Fin (2 * τ.depth (τ.parent i)) ↦
                τ.path n₀ (τ.historyUpTo n₀ (advSeq z0 step i.val) i.val) (τ.parent i) e)
                ((τ.move i).realize (Sum.elim (fun _ ↦ n₀) fun j : Fin (2 * i.val) ↦
                  τ.historyUpTo n₀ (advSeq z0 step i.val) i.val j)))) =
          (φ.bound (2 * τ.depth (τ.parent i) + 1)).realize
            (Sum.elim (fun _ ↦ n₀)
              (Fin.snoc (fun e : Fin (2 * τ.depth (τ.parent i)) ↦
                τ.path n₀ h (τ.parent i) e) (h (2 * i.val)))) := by
        rw [hp_h, ← hy_eq]
      rwa [← harg_eq]
    · exact hz_all _
  have htv : ∀ i : Fin τ.length, τ.TruthifierValid le φ n₀ h i :=
    hwin.1.2 M n₀ ans hfv
  have hnode_false : ∀ j : ℕ, j ≤ τ.length →
      ∀ (hd : τ.depth j ≤ k),
        ¬ (prefixFrom le φ.bound (k - τ.depth j) (2 * τ.depth j)
            (φ.matrix.castLE (by omega))).Realize (fun _ ↦ n₀)
            (fun e : Fin (2 * τ.depth j) ↦ τ.path n₀ h j e) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hd
      cases j with
      | zero =>
        rw [realize_prefixFrom_eq_depth le φ n₀ (τ.path n₀ h 0) τ.depth_zero hd (Nat.zero_le k)]
        intro htrue
        apply hnot
        simp only [BoundedAlternation.toFormula, Formula.Realize]
        have hzero_vec : (fun e : Fin (2 * 0) ↦ τ.path n₀ h 0 e) = (default : Fin 0 → M) := by
          funext e; exact Fin.elim0 e
        simpa only [Nat.sub_zero, Nat.mul_zero, hzero_vec] using htrue
      | succ i =>
        have hi : i < τ.length := by omega
        let idx : Fin τ.length := ⟨i, hi⟩
        have hpar_lt : (τ.parent idx : ℕ) < i + 1 := (τ.parent idx).isLt
        have hpar_le_len : (τ.parent idx : ℕ) ≤ τ.length := by omega
        have hd_par : τ.depth (τ.parent idx) < k := hwin.1.1 idx
        have ih_par := ih (τ.parent idx) hpar_lt hpar_le_len (Nat.le_of_lt hd_par)
        rw [realize_prefixFrom_sub_step le φ n₀ hd_par] at ih_par
        have htv_i := (τ.truthifierValid_iff_parent_path le φ n₀ h idx).mp (htv idx)
        have hex_real : ∃ x : M,
            le.Realize ![x, (φ.bound (2 * τ.depth (τ.parent idx) + 1)).realize
              (Sum.elim (fun _ ↦ n₀)
                (Fin.snoc (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦
                  τ.path n₀ h (τ.parent idx) e) (h (2 * i))))] ∧
            ¬ (prefixFrom le φ.bound (k - (τ.depth (τ.parent idx) + 1))
                (2 * (τ.depth (τ.parent idx) + 1)) (φ.matrix.castLE (by omega))).Realize
              (fun _ ↦ n₀)
              (Fin.snoc
                (Fin.snoc (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦
                  τ.path n₀ h (τ.parent idx) e) (h (2 * i))) x) := by
          by_contra hno
          push Not at hno
          exact ih_par ⟨h (2 * i), htv_i, hno⟩
        have hpar_le : (τ.parent idx : ℕ) ≤ i := Nat.lt_succ_iff.mp (τ.parent idx).isLt
        have hhi_h := hhist_eq i (Nat.le_of_lt hi)
        have hp_h := hpath_eq i (Nat.le_of_lt hi) (τ.parent idx) hpar_le
        have hy_eq : h (2 * i) =
            (τ.move idx).realize (Sum.elim (fun _ ↦ n₀)
              fun j : Fin (2 * i) ↦ τ.historyUpTo n₀ (advSeq z0 step i) i j) := by
          have hev := τ.history_even n₀ ans idx
          change h (2 * i) = _ at hev
          rw [hev]
          congr 1; funext s; cases s with
          | inl _ => rfl
          | inr j => exact (hhi_h j.val j.isLt).symm
        have hodd : h (2 * i + 1) = step i (advSeq z0 step i) := by
          have ho := τ.history_odd n₀ ans idx
          change h (2 * i + 1) = ans i at ho
          rw [ho]; exact advAnswer_eq z0 step i
        have hstep_not :
            ¬ (prefixFrom le φ.bound (k - (τ.depth (τ.parent idx) + 1))
                (2 * (τ.depth (τ.parent idx) + 1)) (φ.matrix.castLE (by omega))).Realize
              (fun _ ↦ n₀)
              (Fin.snoc
                (Fin.snoc (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦
                  τ.path n₀ h (τ.parent idx) e) (h (2 * i))) (h (2 * i + 1))) := by
          rw [hodd]
          dsimp only [step]
          simp only [hi, ↓reduceDIte]
          have hd_par' : τ.depth (τ.parent ⟨i, hi⟩) < k := hd_par
          simp only [hd_par', ↓reduceDIte]
          split_ifs with hex'
          · have hcs := (Classical.choose_spec hex').2
            have hp_fun : (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦
                  τ.path n₀ (τ.historyUpTo n₀ (advSeq z0 step i) i) (τ.parent idx) e) =
                (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦ τ.path n₀ h (τ.parent idx) e) := by
              funext e; exact congrFun hp_h e
            have hy_eq' : (τ.move idx).realize (Sum.elim (fun _ ↦ n₀) fun j : Fin (2 * i) ↦
                  τ.historyUpTo n₀ (advSeq z0 step i) i j) = h (2 * i) := hy_eq.symm
            have hsnoc_eq :
                Fin.snoc (α := fun _ => M)
                  (Fin.snoc (α := fun _ => M) (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦
                    τ.path n₀ (τ.historyUpTo n₀ (advSeq z0 step i) i) (τ.parent idx) e)
                    ((τ.move idx).realize (Sum.elim (fun _ ↦ n₀) fun j : Fin (2 * i) ↦
                      τ.historyUpTo n₀ (advSeq z0 step i) i j)))
                  (Classical.choose hex') =
                Fin.snoc (α := fun _ => M)
                  (Fin.snoc (α := fun _ => M) (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦
                    τ.path n₀ h (τ.parent idx) e) (h (2 * i)))
                  (Classical.choose hex') :=
              congrArg (fun f => Fin.snoc (α := fun _ => M) f (Classical.choose hex'))
                (congrArg₂ (Fin.snoc (α := fun _ => M)) hp_fun hy_eq')
            rwa [← hsnoc_eq]
          · exfalso
            apply hex'
            obtain ⟨x, hx1, hx2⟩ := hex_real
            refine ⟨x, ?_, ?_⟩
            · rwa [hp_h, ← hy_eq]
            · rwa [hp_h, ← hy_eq]
        have hdepth_eq : τ.depth (i + 1) = τ.depth (τ.parent idx) + 1 := τ.depth_succ_of_lt idx
        have hpsnoc := τ.path_snoc_eq n₀ h idx
        rw [realize_prefixFrom_eq_depth le φ n₀ (τ.path n₀ h (i + 1)) hdepth_eq hd
          (Nat.succ_le_of_lt hd_par)]
        have hvec : (fun e : Fin (2 * (τ.depth (τ.parent idx) + 1)) ↦ τ.path n₀ h (i + 1) e) =
            Fin.snoc
              (Fin.snoc (fun e : Fin (2 * τ.depth (τ.parent idx)) ↦
                τ.path n₀ h (τ.parent idx) e) (h (2 * i))) (h (2 * i + 1)) := by
          funext e; exact congrFun hpsnoc e
        rw [hvec]
        exact hstep_not
  obtain ⟨j, hjle, hjd, hjmat⟩ := hwin.2 M n₀ ans hfv
  have hfalse := hnode_false j hjle (le_of_eq hjd)
  rw [realize_prefixFrom_eq_depth le φ n₀ (τ.path n₀ h j) hjd (le_of_eq hjd) (le_refl k)] at hfalse
  apply hfalse
  have hzero_mat : ∀ (d : ℕ) (hd0 : d = 0),
      (prefixFrom le φ.bound d (2 * k) (φ.matrix.castLE (by omega))).Realize
        (fun _ ↦ n₀) (fun e : Fin (2 * k) ↦ τ.path n₀ h j e) ↔
      φ.matrix.Realize (fun _ ↦ n₀) (fun e : Fin (2 * k) ↦ τ.path n₀ h j e) := by
    rintro d rfl
    simp only [prefixFrom]
    rw [BoundedFormula.realize_castLE_of_eq rfl]
    rfl
  exact (hzero_mat (k - k) (Nat.sub_self k)).mpr hjmat

end Soundness

/-! ## Section 3: Bounded-to-Unbounded Reduction and Strategy Clamping -/

section UnboundedReduction

variable {L : Language.{u, v}}

/-- Unbounded matrix encoding the `r`-round bounded-game legality conditions starting at depth `n`. -/
def unboundedMatrixFrom (le : L.Formula (Fin 2)) (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) :
    (r n : ℕ) → L.BoundedFormula (Fin 1) (n + 2 * r) → L.BoundedFormula (Fin 1) (n + 2 * r)
  | 0, _, θ => θ
  | r + 1, n, θ =>
    let yVar : L.Term (Fin 1 ⊕ Fin (n + 2 * (r + 1))) :=
      Term.var (Sum.inr ⟨n, by omega⟩)
    let xVar : L.Term (Fin 1 ⊕ Fin (n + 2 * (r + 1))) :=
      Term.var (Sum.inr ⟨n + 1, by omega⟩)
    let tTerm : L.Term (Fin 1 ⊕ Fin (n + 2 * (r + 1))) :=
      (bound n).relabel (Sum.map id (Fin.castLE (by omega)))
    let sTerm : L.Term (Fin 1 ⊕ Fin (n + 2 * (r + 1))) :=
      (bound (n + 1)).relabel (Sum.map id (Fin.castLE (by omega)))
    leAt le yVar tTerm ⊓
      (leAt le xVar sTerm ⟹
        (unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega))).castLE (by omega))

/-- Unbounded matrix `ϕ*` for a `k`-round bounded alternating formula `φ`. -/
def unboundedMatrix {k : ℕ} (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) :
    L.BoundedFormula (Fin 1) (2 * k) :=
  (unboundedMatrixFrom le φ.bound k 0 (φ.matrix.castLE (by omega))).castLE (by omega)

/-- `unboundedMatrixFrom` preserves quantifier-freeness whenever `le` and `θ` are quantifier-free. -/
theorem unboundedMatrixFrom_isQF {le : L.Formula (Fin 2)} (hle : le.IsQF)
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) :
    ∀ (r n : ℕ) (θ : L.BoundedFormula (Fin 1) (n + 2 * r)),
      θ.IsQF → (unboundedMatrixFrom le bound r n θ).IsQF
  | 0, _, _, hθ => hθ
  | r + 1, n, θ, hθ =>
    (leAt_isQF hle _ _).inf
      ((leAt_isQF hle _ _).imp
        ((unboundedMatrixFrom_isQF hle bound r (n + 2) (θ.castLE (by omega)) hθ.castLE).castLE))

/-- `unboundedMatrix le φ` is quantifier-free whenever `le` and `φ.matrix` are quantifier-free. -/
theorem unboundedMatrix_isQF {k : ℕ} {le : L.Formula (Fin 2)} (hle : le.IsQF)
    {φ : BoundedAlternation L k} (hφ : φ.matrix.IsQF) :
    (unboundedMatrix le φ).IsQF :=
  (unboundedMatrixFrom_isQF hle φ.bound k 0 (φ.matrix.castLE (by omega)) hφ.castLE).castLE

/-- Unbounded alternating quantifier prefix `∃ y₁ ∀ x₁ ⋯ ∃ y_r ∀ x_r θ` of `r` rounds. -/
def unboundedPrefix : (r n : ℕ) → L.BoundedFormula (Fin 1) (n + 2 * r) →
    L.BoundedFormula (Fin 1) n
  | 0, _, θ => θ
  | r + 1, n, θ => ∃' ∀' (unboundedPrefix r (n + 2) (θ.castLE (by omega)))

/-- Universally closed unbounded sentence `∀ x, ∃ y₁ ∀ x₁ ⋯ ∃ yₖ ∀ xₖ ψ(x, y⃗, x⃗)`. -/
def unboundedSentence {k : ℕ} (ψ : L.BoundedFormula (Fin 1) (2 * k)) : L.Sentence :=
  BoundedFormula.all (n := 0)
    (BoundedFormula.relabel (fun _ ↦ (Sum.inr 0 : Empty ⊕ Fin 1))
      (unboundedPrefix k 0 (ψ.castLE (by omega))) : L.BoundedFormula Empty 1)

/-- Realization of `unboundedSentence ψ` holds iff `unboundedPrefix k 0 ψ` holds at every `n₀`. -/
theorem realize_unboundedSentence {M : Type w} [L.Structure M] {k : ℕ}
    (ψ : L.BoundedFormula (Fin 1) (2 * k)) :
    M ⊨ unboundedSentence ψ ↔
      ∀ n₀ : M, (unboundedPrefix k 0 (ψ.castLE (by omega))).Realize (fun _ ↦ n₀) default := by
  simp only [Sentence.Realize, unboundedSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel, Formula.Realize]
  have heq1 : ∀ n₀ : M, (Sum.elim (default : Empty → M)
      (Fin.snoc (default : Fin 0 → M) n₀ ∘ Fin.castAdd 0) ∘
      fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) = (fun _ : Fin 1 ↦ n₀) := by
    intro n₀; funext _; simp [Function.comp, Fin.snoc]
  have heq2 : ∀ n₀ : M,
      (Fin.snoc (default : Fin 0 → M) n₀ ∘ Fin.natAdd 1) = (default : Fin 0 → M) := by
    intro n₀; funext i; exact Fin.elim0 i
  constructor
  · intro h n₀; have h1 := h n₀; rwa [heq1 n₀, heq2 n₀] at h1
  · intro h n₀; rw [heq1 n₀, heq2 n₀]; exact h n₀

/-- Helper pulling a quantifier-free guard `A ∧ (B → ·)` inside an `r`-round `unboundedPrefix`
in any nonempty structure `M`. -/
theorem realize_unboundedPrefix_guard {M : Type w} [L.Structure M] [Nonempty M] :
    ∀ (r n : ℕ) (A B : L.BoundedFormula (Fin 1) n) (_hA : A.IsQF) (_hB : B.IsQF)
      (θ : L.BoundedFormula (Fin 1) (n + 2 * r))
      (v : Fin 1 → M) (xs : Fin n → M),
      (A.Realize v xs ∧ (B.Realize v xs → (unboundedPrefix r n θ).Realize v xs)) ↔
        (unboundedPrefix r n
          (A.castLE (by omega) ⊓ (B.castLE (by omega) ⟹ θ))).Realize v xs := by
  intro r
  induction r with
  | zero =>
    intro n A B _ _ θ v xs
    simp only [unboundedPrefix, BoundedFormula.realize_inf, BoundedFormula.realize_imp]
    rw [BoundedFormula.realize_castLE_of_eq (by omega),
      BoundedFormula.realize_castLE_of_eq (by omega)]
    rfl
  | succ r ih =>
    intro n A B hA hB θ v xs
    simp only [unboundedPrefix, BoundedFormula.realize_ex, BoundedFormula.realize_all]
    have hpull :
        (A.Realize v xs ∧ (B.Realize v xs →
          ∃ y : M, ∀ x : M,
            (unboundedPrefix r (n + 2) (θ.castLE (by omega))).Realize v
              (Fin.snoc (Fin.snoc xs y) x))) ↔
        ∃ y : M, ∀ x : M,
          A.Realize v xs ∧ (B.Realize v xs →
            (unboundedPrefix r (n + 2) (θ.castLE (by omega))).Realize v
              (Fin.snoc (Fin.snoc xs y) x)) := by
      constructor
      · rintro ⟨hAr, hBr⟩
        by_cases hb : B.Realize v xs
        · obtain ⟨y, hy⟩ := hBr hb
          exact ⟨y, fun x => ⟨hAr, fun _ => hy x⟩⟩
        · obtain ⟨y0⟩ := ‹Nonempty M›
          exact ⟨y0, fun _ => ⟨hAr, fun h => absurd h hb⟩⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x0⟩ := ‹Nonempty M›
        exact ⟨(hy x0).1, fun hb => ⟨y, fun x => (hy x).2 hb⟩⟩
    rw [hpull]
    refine exists_congr fun y => forall_congr' fun x => ?_
    let A' : L.BoundedFormula (Fin 1) (n + 2) := A.castLE (by omega)
    let B' : L.BoundedFormula (Fin 1) (n + 2) := B.castLE (by omega)
    have hsnoc_sub : (Fin.snoc (Fin.snoc xs y) x ∘ Fin.castLE (by omega : n ≤ n + 2)) = xs := by
      funext i
      have h1 : (Fin.castLE (by omega : n ≤ n + 2) i) = Fin.castSucc (Fin.castSucc i) := by
        ext; rfl
      simp [Function.comp, h1, Fin.snoc_castSucc]
    have hA' : A'.Realize v (Fin.snoc (Fin.snoc xs y) x) ↔ A.Realize v xs := by
      dsimp only [A']; rw [realize_castLE_of_isQF _ hA, hsnoc_sub]
    have hB' : B'.Realize v (Fin.snoc (Fin.snoc xs y) x) ↔ B.Realize v xs := by
      dsimp only [B']; rw [realize_castLE_of_isQF _ hB, hsnoc_sub]
    rw [← hA', ← hB', ih (n + 2) A' B' hA.castLE hB.castLE
      (θ.castLE (by omega)) v (Fin.snoc (Fin.snoc xs y) x)]
    have hcast_eq :
        ((A.castLE (by omega) ⊓ (B.castLE (by omega) ⟹ θ)).castLE (by omega) :
          L.BoundedFormula (Fin 1) (n + 2 + 2 * r)) =
        (A'.castLE (by omega) ⊓ (B'.castLE (by omega) ⟹ θ.castLE (by omega))) := by
      simp only [A', B', castLE_inf_eq, castLE_imp_eq, BoundedFormula.castLE_castLE]
    rw [hcast_eq]

/-- **Exact Bounded-to-Unbounded Equivalence:** In every nonempty `L`-structure `M`, `prefixFrom`
is semantically equivalent to `unboundedPrefix` applied to `unboundedMatrixFrom` (for QF `le`). -/
theorem realize_prefixFrom_iff_unboundedPrefix {M : Type w} [L.Structure M] [Nonempty M]
    (le : L.Formula (Fin 2)) (hle : le.IsQF) (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) :
    ∀ (r n : ℕ) (θ : L.BoundedFormula (Fin 1) (n + 2 * r)) (v : Fin 1 → M) (xs : Fin n → M),
      (prefixFrom le bound r n θ).Realize v xs ↔
        (unboundedPrefix r n (unboundedMatrixFrom le bound r n θ)).Realize v xs := by
  intro r
  induction r with
  | zero => intro n θ v xs; rfl
  | succ r ih =>
    intro n θ v xs
    rw [realize_prefixFrom_succ]
    simp only [unboundedPrefix, BoundedFormula.realize_ex, BoundedFormula.realize_all]
    have hpull1 :
        (∃ y : M, le.Realize ![y, (bound n).realize (Sum.elim v xs)] ∧
          ∀ x : M, le.Realize ![x, (bound (n + 1)).realize (Sum.elim v (Fin.snoc xs y))] →
            (prefixFrom le bound r (n + 2) (θ.castLE (by omega))).Realize v
              (Fin.snoc (Fin.snoc xs y) x)) ↔
        (∃ y : M, ∀ x : M,
          le.Realize ![y, (bound n).realize (Sum.elim v xs)] ∧
          (le.Realize ![x, (bound (n + 1)).realize (Sum.elim v (Fin.snoc xs y))] →
            (prefixFrom le bound r (n + 2) (θ.castLE (by omega))).Realize v
              (Fin.snoc (Fin.snoc xs y) x))) := by
      refine exists_congr fun y => ?_
      constructor
      · rintro ⟨hy, hx⟩ x; exact ⟨hy, hx x⟩
      · intro h; obtain ⟨x0⟩ := ‹Nonempty M›; exact ⟨(h x0).1, fun x => (h x).2⟩
    rw [hpull1]
    refine exists_congr fun y => forall_congr' fun x => ?_
    rw [ih (n + 2) (θ.castLE (by omega)) v (Fin.snoc (Fin.snoc xs y) x)]
    let A : L.BoundedFormula (Fin 1) (n + 2) :=
      leAt le (Term.var (Sum.inr ⟨n, by omega⟩))
        ((bound n).relabel (Sum.map id (Fin.castLE (by omega))))
    let B : L.BoundedFormula (Fin 1) (n + 2) :=
      leAt le (Term.var (Sum.inr ⟨n + 1, by omega⟩))
        ((bound (n + 1)).relabel (Sum.map id (Fin.castLE (by omega))))
    have hA_qf : A.IsQF := leAt_isQF hle _ _
    have hB_qf : B.IsQF := leAt_isQF hle _ _
    have hA : A.Realize v (Fin.snoc (Fin.snoc xs y) x) ↔
        le.Realize ![y, (bound n).realize (Sum.elim v xs)] := by
      simp only [A, realize_leAt, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
      have h1 : (Fin.snoc (Fin.snoc xs y) x : Fin (n + 2) → M)
          ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ = y := by
        have hcast : (⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ : Fin (n + 2)) =
            Fin.castSucc (Fin.last n) := by ext; rfl
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_last]
      have h2 : (Sum.elim v (Fin.snoc (Fin.snoc xs y) x) ∘
          Sum.map id (Fin.castLE (by omega))) = Sum.elim v xs := by
        funext s; cases s with
        | inl _ => rfl
        | inr j =>
          have hcast : (Fin.castLE (by omega : n ≤ n + 2) j) = Fin.castSucc (Fin.castSucc j) := by
            ext; rfl
          simp [Function.comp, hcast, Fin.snoc_castSucc]
      rw [h1, h2]
    have hB : B.Realize v (Fin.snoc (Fin.snoc xs y) x) ↔
        le.Realize ![x, (bound (n + 1)).realize (Sum.elim v (Fin.snoc xs y))] := by
      simp only [B, realize_leAt, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
      have h1 : (Fin.snoc (Fin.snoc xs y) x : Fin (n + 2) → M)
          ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = x := by
        have hcast : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
          ext; rfl
        rw [hcast, Fin.snoc_last]
      have h2 : (Sum.elim v (Fin.snoc (Fin.snoc xs y) x) ∘
          Sum.map id (Fin.castLE (by omega))) = Sum.elim v (Fin.snoc xs y) := by
        funext s; cases s with
        | inl _ => rfl
        | inr j =>
          have hcast : (Fin.castLE (by omega : n + 1 ≤ n + 2) j) = Fin.castSucc j := by
            ext; rfl
          simp [Function.comp, hcast, Fin.snoc_castSucc]
      rw [h1, h2]
    rw [← hA, ← hB, realize_unboundedPrefix_guard r (n + 2) A B hA_qf hB_qf
      (unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega))) v
      (Fin.snoc (Fin.snoc xs y) x)]
    have hinner :
        ∀ (xs' : Fin (n + 2 + 2 * r) → M),
          (A.castLE (by omega) ⊓ (B.castLE (by omega) ⟹
            unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega)))).Realize v xs' ↔
          ((unboundedMatrixFrom le bound (r + 1) n θ).castLE (by omega)).Realize v xs' := by
      intro xs'
      rw [BoundedFormula.realize_castLE_of_eq (by omega)]
      simp only [unboundedMatrixFrom, BoundedFormula.realize_inf, BoundedFormula.realize_imp]
      rw [realize_castLE_of_isQF _ hA_qf, realize_castLE_of_isQF _ hB_qf]
      have htail :
          ((unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega))).castLE
            (by omega : n + 2 + 2 * r ≤ n + 2 * (r + 1))).Realize v
            (xs' ∘ Fin.cast (by omega)) ↔
          (unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega))).Realize v xs' := by
        rw [BoundedFormula.realize_castLE_of_eq (by omega)]
        refine Iff.of_eq (congrArg (BoundedFormula.Realize _ v) ?_)
        funext i; rfl
      rw [htail]
      refine and_congr ?_ (imp_congr ?_ Iff.rfl)
      · simp only [A, realize_leAt, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
        refine Iff.of_eq (congrArg (Formula.Realize le) ?_)
        funext idx; fin_cases idx
        · rfl
        · change Term.realize _ (bound n) = Term.realize _ (bound n)
          congr 1; funext s; cases s <;> rfl
      · simp only [B, realize_leAt, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
        refine Iff.of_eq (congrArg (Formula.Realize le) ?_)
        funext idx; fin_cases idx
        · rfl
        · change Term.realize _ (bound (n + 1)) = Term.realize _ (bound (n + 1))
          congr 1; funext s; cases s <;> rfl
    have hlift : ∀ (r' m' : ℕ) (α₁ α₂ : L.BoundedFormula (Fin 1) (m' + 2 * r')),
        (∀ xs' : Fin (m' + 2 * r') → M, α₁.Realize v xs' ↔ α₂.Realize v xs') →
        ∀ (ys : Fin m' → M),
          (unboundedPrefix r' m' α₁).Realize v ys ↔ (unboundedPrefix r' m' α₂).Realize v ys := by
      intro r'
      induction r' with
      | zero => intro m' α₁ α₂ h ys; exact h ys
      | succ r' ih' =>
        intro m' α₁ α₂ h ys
        simp only [unboundedPrefix, BoundedFormula.realize_ex, BoundedFormula.realize_all]
        refine exists_congr fun y' => forall_congr' fun x' => ih' (m' + 2) _ _ ?_ _
        intro xs'
        rw [BoundedFormula.realize_castLE_of_eq (by omega),
          BoundedFormula.realize_castLE_of_eq (by omega)]
        exact h _
    exact hlift r (n + 2) _ _ hinner (Fin.snoc (Fin.snoc xs y) x)

/-- Sentence-level bounded-to-unbounded equivalence for any nonempty `L`-structure `M`. -/
theorem realize_toSentence_iff_unbounded {M : Type w} [L.Structure M] [Nonempty M] {k : ℕ}
    (le : L.Formula (Fin 2)) (hle : le.IsQF) (φ : BoundedAlternation L k) :
    M ⊨ φ.toSentence le ↔ M ⊨ unboundedSentence (unboundedMatrix le φ) := by
  rw [realize_toSentence, realize_unboundedSentence]
  refine forall_congr' fun n₀ => ?_
  rw [BoundedAlternation.toFormula, Formula.Realize,
    realize_prefixFrom_iff_unboundedPrefix le hle φ.bound k 0 (φ.matrix.castLE (by omega))]
  simp only [unboundedMatrix, BoundedFormula.castLE_castLE]
  have heq : (unboundedMatrixFrom le φ.bound k 0 (φ.matrix.castLE (by omega))).castLE
      (by omega : 0 + 2 * k ≤ 0 + 2 * k) =
      unboundedMatrixFrom le φ.bound k 0 (φ.matrix.castLE (by omega)) :=
    BoundedFormula.castLE_rfl _ _
  rw [heq]

/-- An unbounded universal winning `L`-quasi-strategy for a `k`-round matrix `ψ`. -/
def IsUnboundedWinning (T : L.Theory) {k : ℕ} (ψ : L.BoundedFormula (Fin 1) (2 * k))
    (τ : QuasiStrategy L) : Prop :=
  (∀ i, τ.depth (τ.parent i) < k) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (n₀ : M) (answer : ℕ → M),
      ∃ j ≤ τ.length, τ.depth j = k ∧
        ψ.Realize (fun _ ↦ n₀) fun e ↦ τ.path n₀ (τ.history n₀ answer) j e

/-- Pure-answer term `pureMove τ i`: recursively eliminates references to earlier truthifier moves
`h (2 * j)` in `τ.move i`. -/
def pureMove (τ : QuasiStrategy L) : (i : Fin τ.length) → L.Term (Fin 1 ⊕ Fin (2 * i.val))
  | ⟨i, hi⟩ =>
    (τ.move ⟨i, hi⟩).subst fun s =>
      match s with
      | Sum.inl u => Term.var (Sum.inl u)
      | Sum.inr j =>
        if hpar : j.val % 2 = 0 then
          have hjlt : j.val < 2 * i := j.isLt
          have hj : j.val / 2 < i := by omega
          (pureMove τ ⟨j.val / 2, lt_trans hj hi⟩).relabel
            (Sum.map id (Fin.castLE (by change 2 * (j.val / 2) ≤ 2 * i; omega)))
        else
          Term.var (Sum.inr j)
termination_by i => i.val

/-- `pureMove τ i` evaluates to `τ.history n₀ answer (2 * i)` on ANY history `h'` agreeing with
`answer` on odd indices `2 * j + 1`. -/
theorem realize_pureMove (τ : QuasiStrategy L) {M : Type w} [L.Structure M]
    (n₀ : M) (answer : ℕ → M) (h' : ℕ → M)
    (hodd : ∀ j : Fin τ.length, h' (2 * j.val + 1) = answer j.val) :
    ∀ (i : Fin τ.length),
      (pureMove τ i).realize (Sum.elim (fun _ ↦ n₀) fun m : Fin (2 * i.val) ↦ h' m) =
        τ.history n₀ answer (2 * i.val) := by
  intro ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [pureMove, Term.realize_subst, τ.history_even]
    congr 1; funext s
    cases s with
    | inl u => rfl
    | inr j =>
      simp only
      have hjlt : j.val < 2 * i := j.isLt
      split_ifs with hpar
      · have hj : j.val / 2 < i := by omega
        have hj_eq : 2 * (j.val / 2) = j.val := by omega
        rw [Term.realize_relabel]
        have hih := ih (j.val / 2) hj (lt_trans hj hi)
        have h1 : (pureMove τ ⟨j.val / 2, lt_trans hj hi⟩).realize
            ((Sum.elim (fun _ ↦ n₀) fun m : Fin (2 * i) ↦ h' m) ∘
              Sum.map id (Fin.castLE (by change 2 * (j.val / 2) ≤ 2 * i; omega))) =
            (pureMove τ ⟨j.val / 2, lt_trans hj hi⟩).realize
              (Sum.elim (fun _ ↦ n₀) fun m : Fin (2 * (j.val / 2)) ↦ h' m) := by
          congr 1; funext t; cases t <;> rfl
        exact h1.trans (hih.trans (congrArg (τ.history n₀ answer) hj_eq))
      · have hj : j.val / 2 < i := by omega
        have hj_eq : 2 * (j.val / 2) + 1 = j.val := by omega
        rw [Term.realize_var, Sum.elim_inr]
        have h1 := hodd ⟨j.val / 2, lt_trans hj hi⟩
        have h2 := τ.history_odd n₀ answer ⟨j.val / 2, lt_trans hj hi⟩
        have hval : h' j.val = h' (2 * (j.val / 2) + 1) := congrArg h' hj_eq.symm
        have hval2 : τ.history n₀ answer j.val = τ.history n₀ answer (2 * (j.val / 2) + 1) :=
          congrArg (τ.history n₀ answer) hj_eq.symm
        exact hval.trans (h1.trans (h2.symm.trans hval2.symm))

/-- Term computing coordinate `e` of node `j`'s path from the history variables
`Fin 1 ⊕ Fin (2 * m)`. -/
def pathTerm (τ : QuasiStrategy L) (m : ℕ) (e : ℕ) :
    ℕ → L.Term (Fin 1 ⊕ Fin (2 * m))
  | 0 => Term.var (Sum.inl 0)
  | j + 1 =>
    if hj : j < τ.length then
      if hjm : j < m then
        let d := τ.depth (τ.parent ⟨j, hj⟩)
        if e = 2 * d + 1 then Term.var (Sum.inr ⟨2 * j + 1, by omega⟩)
        else if e = 2 * d then Term.var (Sum.inr ⟨2 * j, by omega⟩)
        else pathTerm τ m e (τ.parent ⟨j, hj⟩)
      else Term.var (Sum.inl 0)
    else Term.var (Sum.inl 0)
decreasing_by exact (τ.parent ⟨j, hj⟩).isLt

/-- `pathTerm` realizes `τ.path n₀ h j e` for every node `j ≤ m` and any history `h`. -/
theorem realize_pathTerm (τ : QuasiStrategy L) {M : Type w} [L.Structure M]
    (n₀ : M) (h : ℕ → M) (m e : ℕ) :
    ∀ j ≤ m,
      (pathTerm τ m e j).realize (Sum.elim (fun _ ↦ n₀) fun idx : Fin (2 * m) ↦ h idx) =
        τ.path n₀ h j e := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjm
    cases j with
    | zero => rw [pathTerm, QuasiStrategy.path_zero]; rfl
    | succ q =>
      rw [pathTerm, QuasiStrategy.path]
      by_cases hq : q < τ.length
      · have hqm : q < m := by omega
        simp only [hq, hqm, ↓reduceDIte]
        by_cases he1 : e = 2 * τ.depth (τ.parent ⟨q, hq⟩) + 1
        · subst he1; simp only [↓reduceIte, Function.update_self]; rfl
        · simp only [he1, ↓reduceIte]
          by_cases he0 : e = 2 * τ.depth (τ.parent ⟨q, hq⟩)
          · subst he0
            simp only [↓reduceIte, Function.update_of_ne he1, Function.update_self]
            rfl
          · simp only [he0, ↓reduceIte, Function.update_of_ne he1, Function.update_of_ne he0]
            have hpar_lt : (τ.parent ⟨q, hq⟩ : ℕ) < q + 1 := (τ.parent ⟨q, hq⟩).isLt
            exact ih _ hpar_lt (by omega)
      · simp only [hq, ↓reduceDIte]; rfl

/-- Helper extracting one round of `unboundedMatrixFrom`. -/
theorem unboundedMatrixFrom_step {M : Type w} [L.Structure M] (le : L.Formula (Fin 2))
    (bound : (n : ℕ) → L.Term (Fin 1 ⊕ Fin n)) (r n : ℕ)
    (θ : L.BoundedFormula (Fin 1) (n + 2 * (r + 1)))
    (v : Fin 1 → M) (xs : Fin (n + 2 * (r + 1)) → M) :
    (unboundedMatrixFrom le bound (r + 1) n θ).Realize v xs ↔
      le.Realize ![xs ⟨n, by omega⟩,
        (bound n).realize (Sum.elim v fun j : Fin n ↦ xs ⟨j.val, by omega⟩)] ∧
      (le.Realize ![xs ⟨n + 1, by omega⟩,
        (bound (n + 1)).realize (Sum.elim v fun j : Fin (n + 1) ↦ xs ⟨j.val, by omega⟩)] →
        (unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega))).Realize v
          (fun j : Fin (n + 2 + 2 * r) ↦ xs ⟨j.val, by omega⟩)) := by
  simp only [unboundedMatrixFrom, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    realize_leAt, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
  have htail :
      ((unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega))).castLE
        (by omega : n + 2 + 2 * r ≤ n + 2 * (r + 1))).Realize v xs ↔
      (unboundedMatrixFrom le bound r (n + 2) (θ.castLE (by omega))).Realize v
        (fun j : Fin (n + 2 + 2 * r) ↦ xs ⟨j.val, by omega⟩) := by
    rw [BoundedFormula.realize_castLE_of_eq (by omega)]
    rfl
  rw [htail]
  refine and_congr ?_ (imp_congr ?_ Iff.rfl)
  · refine Iff.of_eq (congrArg (Formula.Realize le) ?_)
    funext idx; fin_cases idx
    · rfl
    · change Term.realize _ (bound n) = Term.realize _ (bound n)
      congr 1; funext s; cases s <;> rfl
  · refine Iff.of_eq (congrArg (Formula.Realize le) ?_)
    funext idx; fin_cases idx
    · rfl
    · change Term.realize _ (bound (n + 1)) = Term.realize _ (bound (n + 1))
      congr 1; funext s; cases s <;> rfl

/-- Helper transporting `unboundedMatrixFrom` realization across equal depths. -/
theorem realize_unboundedMatrixFrom_eq_depth {M : Type w} [L.Structure M] {k : ℕ}
    (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    (fullVec : Fin (2 * k) → M) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ ≤ k) (h₂ : d₂ ≤ k) :
    (unboundedMatrixFrom le φ.bound (k - d₁) (2 * d₁) (φ.matrix.castLE (by omega))).Realize
      (fun _ ↦ n₀) (fun e : Fin (2 * d₁ + 2 * (k - d₁)) ↦ fullVec ⟨e.val, by omega⟩) ↔
    (unboundedMatrixFrom le φ.bound (k - d₂) (2 * d₂) (φ.matrix.castLE (by omega))).Realize
      (fun _ ↦ n₀) (fun e : Fin (2 * d₂ + 2 * (k - d₂)) ↦ fullVec ⟨e.val, by omega⟩) := by
  subst hd; rfl

/-- Helper stepping `unboundedMatrixFrom le φ.bound (k - d) (2 * d)` when `d < k`. -/
theorem realize_unboundedMatrixFrom_sub_step {M : Type w} [L.Structure M] {k : ℕ}
    (le : L.Formula (Fin 2)) (φ : BoundedAlternation L k) (n₀ : M)
    (fullVec : Fin (2 * k) → M) {d : ℕ} (hd : d < k) :
    (unboundedMatrixFrom le φ.bound (k - d) (2 * d) (φ.matrix.castLE (by omega))).Realize
      (fun _ ↦ n₀) (fun e : Fin (2 * d + 2 * (k - d)) ↦ fullVec ⟨e.val, by omega⟩) ↔
      le.Realize ![fullVec ⟨2 * d, by omega⟩,
        (φ.bound (2 * d)).realize (Sum.elim (fun _ ↦ n₀)
          fun j : Fin (2 * d) ↦ fullVec ⟨j.val, by omega⟩)] ∧
      (le.Realize ![fullVec ⟨2 * d + 1, by omega⟩,
        (φ.bound (2 * d + 1)).realize (Sum.elim (fun _ ↦ n₀)
          fun j : Fin (2 * d + 1) ↦ fullVec ⟨j.val, by omega⟩)] →
        (unboundedMatrixFrom le φ.bound (k - (d + 1)) (2 * (d + 1))
          (φ.matrix.castLE (by omega))).Realize (fun _ ↦ n₀)
          (fun e : Fin (2 * (d + 1) + 2 * (k - (d + 1))) ↦ fullVec ⟨e.val, by omega⟩)) := by
  have hsub : k - d = (k - (d + 1)) + 1 := by omega
  have h1 : ∀ (r : ℕ) (hr : r = (k - (d + 1)) + 1) (hle : 2 * k ≤ 2 * d + 2 * r),
      (unboundedMatrixFrom le φ.bound r (2 * d) (φ.matrix.castLE hle)).Realize
        (fun _ ↦ n₀) (fun e : Fin (2 * d + 2 * r) ↦ fullVec ⟨e.val, by omega⟩) ↔
      le.Realize ![fullVec ⟨2 * d, by omega⟩,
        (φ.bound (2 * d)).realize (Sum.elim (fun _ ↦ n₀)
          fun j : Fin (2 * d) ↦ fullVec ⟨j.val, by omega⟩)] ∧
      (le.Realize ![fullVec ⟨2 * d + 1, by omega⟩,
        (φ.bound (2 * d + 1)).realize (Sum.elim (fun _ ↦ n₀)
          fun j : Fin (2 * d + 1) ↦ fullVec ⟨j.val, by omega⟩)] →
        (unboundedMatrixFrom le φ.bound (k - (d + 1)) (2 * (d + 1))
          (φ.matrix.castLE (by omega))).Realize (fun _ ↦ n₀)
          (fun e : Fin (2 * (d + 1) + 2 * (k - (d + 1))) ↦ fullVec ⟨e.val, by omega⟩)) := by
    intro r hr hle
    subst hr
    rw [unboundedMatrixFrom_step]
    simp only [BoundedFormula.castLE_castLE]
    rfl
  exact h1 (k - d) hsub (by omega)

/-- **Clamping Reduction (`unbounded_to_bounded_strategy`):** Compiles any unbounded universal
winning `QuasiStrategy` `τ₀` for `unboundedMatrix le φ` into a valid bounded
`IsUniversalWinning T le φ` strategy `τ` using `ClosedUnderIfThenElse T` and
`T ⊨ ∀ z, le(0, z)`. -/
theorem unbounded_to_bounded_strategy {T : L.Theory} {k : ℕ}
    (le : L.Formula (Fin 2)) (hle : le.IsQF)
    (zero : L.Constants) (hzero : TheoryEntails T (leZeroSentence le zero))
    (hite : ClosedUnderIfThenElse T)
    (φ : BoundedAlternation L k) (τ₀ : QuasiStrategy L)
    (hwin₀ : IsUnboundedWinning T (unboundedMatrix le φ) τ₀) :
    ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ := by
  have hclamped : ∀ (i : Fin τ₀.length),
      ∃ m_i : L.Term (Fin 1 ⊕ Fin (2 * i.val)),
        ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
          (n₀ : M) (h : ℕ → M),
          let v : Fin 1 ⊕ Fin (2 * i.val) → M := Sum.elim (fun _ ↦ n₀) fun idx ↦ h idx
          let d := τ₀.depth (τ₀.parent i)
          let bval := (φ.bound (2 * d)).realize
            (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * d) ↦ τ₀.path n₀ h (τ₀.parent i) e)
          let pm := (pureMove τ₀ i).realize v
          (le.Realize ![pm, bval] → m_i.realize v = pm) ∧
          (¬ le.Realize ![pm, bval] →
            m_i.realize v = zero.term.realize (default : Empty → M)) := by
    intro i
    let d := τ₀.depth (τ₀.parent i)
    let boundTerm : L.Term (Fin 1 ⊕ Fin (2 * i.val)) := (φ.bound (2 * d)).subst fun s =>
      match s with | Sum.inl u => Term.var (Sum.inl u) | Sum.inr e => pathTerm τ₀ i.val e.val (τ₀.parent i)
    let condForm : L.Formula (Fin 1 ⊕ Fin (2 * i.val)) := le.subst ![pureMove τ₀ i, boundTerm]
    let zTerm : L.Term (Fin 1 ⊕ Fin (2 * i.val)) := zero.term.relabel Empty.elim
    obtain ⟨m_i, hm_i⟩ := iteTerm_fin1Sum hite condForm (isQF_subst hle _) (pureMove τ₀ i) zTerm
    refine ⟨m_i, fun M _ _ _ n₀ h => ?_⟩
    let v : Fin 1 ⊕ Fin (2 * i.val) → M := Sum.elim (fun _ ↦ n₀) fun idx ↦ h idx
    have hb_eq : boundTerm.realize v = (φ.bound (2 * d)).realize
        (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * d) ↦ τ₀.path n₀ h (τ₀.parent i) e) := by
      simp only [boundTerm, Term.realize_subst]; congr 1; funext s; cases s with
      | inl _ => rfl
      | inr e => exact realize_pathTerm τ₀ n₀ h i.val e.val (τ₀.parent i) (Nat.lt_succ_iff.mp (τ₀.parent i).isLt)
    have hcond_iff : condForm.Realize v ↔
        le.Realize ![(pureMove τ₀ i).realize v, boundTerm.realize v] := by
      simp only [condForm, Formula.Realize, BoundedFormula.realize_subst]
      refine Iff.of_eq (congrArg (fun f => BoundedFormula.Realize le f default) ?_)
      funext idx; fin_cases idx <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hz_eq : zTerm.realize v = zero.term.realize (default : Empty → M) := by
      simp only [zTerm, Term.realize_relabel]; congr 1; funext e; exact Empty.elim e
    have hres := hm_i M v; rwa [hcond_iff, hb_eq, hz_eq] at hres
  choose clampedMove hclampedSpec using hclamped
  let τ : QuasiStrategy L := { length := τ₀.length, move := clampedMove, parent := τ₀.parent }
  have hdepth_eq : ∀ j, τ.depth j = τ₀.depth j := by
    intro j; induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [QuasiStrategy.depth_zero]
      | succ q =>
        rw [QuasiStrategy.depth, QuasiStrategy.depth]
        split_ifs with hq
        · exact congrArg (· + 1) (ih _ (τ₀.parent ⟨q, hq⟩).isLt)
        · rfl
  have hpath_eq_fn : ∀ {M : Type (max u v)} (n₀ : M) (h : ℕ → M) (j : ℕ),
      τ.path n₀ h j = τ₀.path n₀ h j := by
    intro M n₀ h j; induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [QuasiStrategy.path_zero]
      | succ q =>
        rw [QuasiStrategy.path, QuasiStrategy.path]
        split_ifs with hq
        · rw [ih _ (τ₀.parent ⟨q, hq⟩).isLt, hdepth_eq]
        · rfl
  refine ⟨τ, ⟨fun i => by rw [hdepth_eq]; exact hwin₀.1 i, ?_⟩, ?_⟩
  · intro M _ _ n₀ answer _ i
    have _ : Nonempty M := nonempty_of_constant zero
    have hz_all : ∀ z : M, le.Realize ![zero.term.realize (default : Empty → M), z] :=
      (realize_leZeroSentence le zero).mp (hzero M)
    rw [τ.truthifierValid_iff_parent_path, τ.history_even]
    set h := τ.history n₀ answer
    have hsp := hclampedSpec i M n₀ h
    dsimp only at hsp
    have hdp : τ.depth (τ.parent i) = τ₀.depth (τ₀.parent i) := hdepth_eq _
    have hp : τ.path n₀ h (τ.parent i) = τ₀.path n₀ h (τ₀.parent i) := hpath_eq_fn n₀ h _
    have hb_cast : (φ.bound (2 * τ.depth (τ.parent i))).realize
        (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * τ.depth (τ.parent i)) ↦
          τ.path n₀ h (τ.parent i) e) =
      (φ.bound (2 * τ₀.depth (τ₀.parent i))).realize
        (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * τ₀.depth (τ₀.parent i)) ↦
          τ₀.path n₀ h (τ₀.parent i) e) := by
      rw [hp]
      have : ∀ (d₁ d₂ : ℕ), d₁ = d₂ →
          (φ.bound (2 * d₁)).realize (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * d₁) ↦
            τ₀.path n₀ h (τ₀.parent i) e) =
          (φ.bound (2 * d₂)).realize (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * d₂) ↦
            τ₀.path n₀ h (τ₀.parent i) e) := by
        intro d₁ d₂ hd; subst hd; rfl
      exact this _ _ hdp
    change le.Realize ![(clampedMove i).realize (Sum.elim (fun _ ↦ n₀) fun idx : Fin (2 * i.val) ↦ h idx), _]
    rw [hb_cast]
    by_cases hok : le.Realize ![(pureMove τ₀ i).realize
        (Sum.elim (fun _ ↦ n₀) fun idx : Fin (2 * i.val) ↦ h idx),
      (φ.bound (2 * τ₀.depth (τ₀.parent i))).realize
        (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * τ₀.depth (τ₀.parent i)) ↦
          τ₀.path n₀ h (τ₀.parent i) e)]
    · rwa [hsp.1 hok]
    · rw [hsp.2 hok]; exact hz_all _
  · intro M _ _ n₀ answer hfv
    have _ : Nonempty M := nonempty_of_constant zero
    obtain ⟨j, hjle, hjd₀, hjmat₀⟩ := hwin₀.2 M n₀ answer
    set h := τ.history n₀ answer
    set h₀ := τ₀.history n₀ answer
    have hodd_h : ∀ i : Fin τ₀.length, h (2 * i.val + 1) = answer i.val :=
      fun i => τ.history_odd n₀ answer i
    let fullVec : Fin (2 * k) → M := fun e ↦ τ₀.path n₀ h₀ j e
    have hmat_unb : (unboundedMatrixFrom le φ.bound k 0 (φ.matrix.castLE (by omega))).Realize
        (fun _ ↦ n₀) (fun e : Fin (0 + 2 * k) ↦ fullVec ⟨e.val, by omega⟩) := by
      have h1 : (unboundedMatrix le φ).Realize (fun _ ↦ n₀) fullVec := hjmat₀
      dsimp only [unboundedMatrix] at h1
      rwa [BoundedFormula.realize_castLE_of_eq (by omega)] at h1
    have hanc : ∀ (u : ℕ), u ≤ τ₀.length →
        (hdu : τ₀.depth u ≤ k) →
        (∀ (e : ℕ) (he : e < 2 * τ₀.depth u),
          τ₀.path n₀ h₀ u e = fullVec ⟨e, by omega⟩) →
        (∀ e : ℕ, e < 2 * τ₀.depth u → τ.path n₀ h u e = τ₀.path n₀ h₀ u e) ∧
        (unboundedMatrixFrom le φ.bound (k - τ₀.depth u) (2 * τ₀.depth u)
          (φ.matrix.castLE (by omega))).Realize (fun _ ↦ n₀)
          (fun e : Fin (2 * τ₀.depth u + 2 * (k - τ₀.depth u)) ↦
            fullVec ⟨e.val, by omega⟩) := by
      intro u
      induction u using Nat.strong_induction_on with
      | h u ih =>
        intro hule hdu hmatch
        cases u with
        | zero =>
          refine ⟨fun e he => by rw [QuasiStrategy.depth_zero] at he; omega, ?_⟩
          rw [realize_unboundedMatrixFrom_eq_depth le φ n₀ fullVec τ₀.depth_zero hdu (Nat.zero_le k)]
          simpa only [Nat.sub_zero, Nat.mul_zero] using hmat_unb
        | succ q =>
          have hq : q < τ₀.length := by omega
          let idx : Fin τ₀.length := ⟨q, hq⟩
          have hpar_lt : (τ₀.parent idx : ℕ) < q + 1 := (τ₀.parent idx).isLt
          have hpar_le : (τ₀.parent idx : ℕ) ≤ τ₀.length := by omega
          have hd_succ : τ₀.depth (q + 1) = τ₀.depth (τ₀.parent idx) + 1 :=
            τ₀.depth_succ_of_lt idx
          have hdp : τ₀.depth (τ₀.parent idx) < k := by omega
          have hpar_match : ∀ (e : ℕ) (he : e < 2 * τ₀.depth (τ₀.parent idx)),
              τ₀.path n₀ h₀ (τ₀.parent idx) e = fullVec ⟨e, by omega⟩ := by
            intro e he
            rw [← τ₀.path_succ_lt n₀ h₀ idx he]
            exact hmatch e (by omega)
          obtain ⟨ih_path, ih_unb⟩ :=
            ih (τ₀.parent idx) hpar_lt hpar_le (Nat.le_of_lt hdp) hpar_match
          rw [realize_unboundedMatrixFrom_sub_step le φ n₀ fullVec hdp] at ih_unb
          obtain ⟨hle_y, himp_x⟩ := ih_unb
          have hf_even : fullVec ⟨2 * τ₀.depth (τ₀.parent idx), by omega⟩ = h₀ (2 * q) := by
            rw [← hmatch (2 * τ₀.depth (τ₀.parent idx)) (by omega)]
            exact τ₀.path_succ_even n₀ h₀ idx
          have hf_odd : fullVec ⟨2 * τ₀.depth (τ₀.parent idx) + 1, by omega⟩ = answer q := by
            rw [← hmatch (2 * τ₀.depth (τ₀.parent idx) + 1) (by omega),
              τ₀.path_succ_odd n₀ h₀ idx]
            exact τ₀.history_odd n₀ answer idx
          have hpm : (pureMove τ₀ idx).realize
              (Sum.elim (fun _ ↦ n₀) fun m : Fin (2 * q) ↦ h m) = h₀ (2 * q) :=
            realize_pureMove τ₀ n₀ answer h hodd_h idx
          have hpar_path_eq : (fun e : Fin (2 * τ₀.depth (τ₀.parent idx)) ↦
                τ₀.path n₀ h (τ₀.parent idx) e) =
              (fun e : Fin (2 * τ₀.depth (τ₀.parent idx)) ↦ fullVec ⟨e.val, by omega⟩) := by
            funext e
            rw [← hpath_eq_fn n₀ h (τ₀.parent idx), ih_path e.val e.isLt,
              hpar_match e.val e.isLt]
          have hle_y' : le.Realize ![(pureMove τ₀ idx).realize
                (Sum.elim (fun _ ↦ n₀) fun m : Fin (2 * q) ↦ h m),
              (φ.bound (2 * τ₀.depth (τ₀.parent idx))).realize
                (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * τ₀.depth (τ₀.parent idx)) ↦
                  τ₀.path n₀ h (τ₀.parent idx) e)] := by
            rw [hpm, hpar_path_eq, ← hf_even]
            exact hle_y
          have hmove_eq : h (2 * q) = h₀ (2 * q) := by
            have hev := τ.history_even n₀ answer idx
            change h (2 * q) = (clampedMove idx).realize _ at hev
            rw [hev]
            exact ((hclampedSpec idx M n₀ h).1 hle_y').trans hpm
          have hpath_q1 : ∀ e < 2 * τ₀.depth (q + 1),
              τ.path n₀ h (q + 1) e = τ₀.path n₀ h₀ (q + 1) e := by
            intro e he
            by_cases he1 : e = 2 * τ₀.depth (τ₀.parent idx) + 1
            · subst he1
              have h1 := τ.path_succ_odd n₀ h idx
              have h2 := τ₀.path_succ_odd n₀ h₀ idx
              rw [hdepth_eq] at h1
              rw [h1, h2, hodd_h idx]
              exact (τ₀.history_odd n₀ answer idx).symm
            · by_cases he0 : e = 2 * τ₀.depth (τ₀.parent idx)
              · subst he0
                have h1 := τ.path_succ_even n₀ h idx
                have h2 := τ₀.path_succ_even n₀ h₀ idx
                rw [hdepth_eq] at h1
                rw [h1, h2, hmove_eq]
              · have hel : e < 2 * τ₀.depth (τ₀.parent idx) := by omega
                have h1 := τ.path_succ_lt n₀ h idx (by rw [hdepth_eq]; exact hel)
                have h2 := τ₀.path_succ_lt n₀ h₀ idx hel
                rw [h1, h2]
                exact ih_path e hel
          have hfv_i := (τ.falsifierValid_iff_parent_path le φ n₀ h idx).mp (hfv idx)
          have hle_x : le.Realize ![fullVec ⟨2 * τ₀.depth (τ₀.parent idx) + 1, by omega⟩,
              (φ.bound (2 * τ₀.depth (τ₀.parent idx) + 1)).realize
                (Sum.elim (fun _ ↦ n₀) fun e : Fin (2 * τ₀.depth (τ₀.parent idx) + 1) ↦
                  fullVec ⟨e.val, by omega⟩)] := by
            have hodd_q : h (2 * q + 1) = answer q := τ.history_odd n₀ answer idx
            rw [hf_odd, ← hodd_q]
            have hfv_cast : ∀ (d₁ d₂ : ℕ) (hdd : d₁ = d₂) (hd2 : d₂ < k),
                le.Realize ![h (2 * q + 1), (φ.bound (2 * d₁ + 1)).realize
                  (Sum.elim (fun _ ↦ n₀) (Fin.snoc
                    (fun e : Fin (2 * d₁) ↦ τ.path n₀ h (τ.parent idx) e) (h (2 * q))))] →
                le.Realize ![h (2 * q + 1), (φ.bound (2 * d₂ + 1)).realize
                  (Sum.elim (fun _ ↦ n₀) (Fin.snoc
                    (fun e : Fin (2 * d₂) ↦ τ.path n₀ h (τ.parent idx) e) (h (2 * q))))] := by
              intro d₁ d₂ hdd _; subst hdd; exact id
            have hfv_d := hfv_cast _ _ (hdepth_eq (τ.parent idx)) hdp hfv_i
            have hsnoc_eq :
                (fun e : Fin (2 * τ₀.depth (τ₀.parent idx) + 1) ↦ fullVec ⟨e.val, by omega⟩) =
                Fin.snoc (fun e : Fin (2 * τ₀.depth (τ₀.parent idx)) ↦
                  τ.path n₀ h (τ.parent idx) e) (h (2 * q)) := by
              funext e
              by_cases hlast : e = Fin.last (2 * τ₀.depth (τ₀.parent idx))
              · subst hlast
                simp only [Fin.snoc_last, Fin.val_last]
                exact hf_even.trans hmove_eq.symm
              · obtain ⟨e', rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
                rw [Fin.snoc_castSucc]
                exact ((ih_path e'.val e'.isLt).trans (hpar_match e'.val e'.isLt)).symm
            rwa [hsnoc_eq]
          refine ⟨hpath_q1, ?_⟩
          rw [realize_unboundedMatrixFrom_eq_depth le φ n₀ fullVec hd_succ hdu
            (Nat.succ_le_of_lt hdp)]
          exact himp_x hle_x
    obtain ⟨hpath_j, hunb_j⟩ := hanc j hjle (le_of_eq hjd₀) (fun e _ => rfl)
    refine ⟨j, hjle, (hdepth_eq j).trans hjd₀, ?_⟩
    rw [realize_unboundedMatrixFrom_eq_depth le φ n₀ fullVec hjd₀ (le_of_eq hjd₀) (le_refl k)]
      at hunb_j
    have hunb_j0 : φ.matrix.Realize (fun _ ↦ n₀) fullVec := by
      have h0 : ∀ (d : ℕ) (hd0 : d = 0),
          (unboundedMatrixFrom le φ.bound d (2 * k) (φ.matrix.castLE (by omega))).Realize
            (fun _ ↦ n₀) (fun e : Fin (2 * k + 2 * d) ↦ fullVec ⟨e.val, by omega⟩) →
          φ.matrix.Realize (fun _ ↦ n₀) fullVec := by
        rintro d rfl hmat
        simp only [unboundedMatrixFrom] at hmat
        rwa [BoundedFormula.realize_castLE_of_eq rfl] at hmat
      exact h0 (k - k) (Nat.sub_self k) hunb_j
    convert hunb_j0 using 1
    funext e
    exact hpath_j e.val (by omega)

end UnboundedReduction

/-! ## Section 4: Unbounded Compactness / Herbrand Tree-Exploration Extraction -/

section UnboundedHerbrand

variable {L : Language.{u, v}}

/-- Universe-preserving Skolem language expansion `skolemLang L k`: adds a fresh constant `c₀`
at arity `0` and an `(r + 1)`-ary falsifier Skolem function `f_r` for each `r < k`. -/
abbrev skolemLang (L : Language.{u, v}) (k : ℕ) : Language.{u, v} where
  Functions
    | 0 => L.Functions 0 ⊕ PUnit.{u + 1}
    | n + 1 => L.Functions (n + 1) ⊕ PLift (n < k)
  Relations := L.Relations

/-- Canonical injective language inclusion `L →ᴸ skolemLang L k`. -/
def skolemLHom (L : Language.{u, v}) (k : ℕ) : L →ᴸ skolemLang L k where
  onFunction {n} f :=
    match n with
    | 0 => Sum.inl f
    | _ + 1 => Sum.inl f
  onRelation {_} := id

/-- The distinguished constant `c₀` in `skolemLang L k` witnessing the free variable `x`. -/
def skC0 (L : Language.{u, v}) (k : ℕ) : (skolemLang L k).Term Empty :=
  Term.func (L := skolemLang L k) (l := 0) (Sum.inr PUnit.unit) Fin.elim0

/-- The `(r + 1)`-ary Skolem falsifier function application `f_r(ts)` in `skolemLang L k`. -/
def skFnApp {k : ℕ} (r : Fin k) (ts : Fin (r.val + 1) → (skolemLang L k).Term Empty) :
    (skolemLang L k).Term Empty :=
  Term.func (L := skolemLang L k) (l := r.val + 1) (Sum.inr ⟨r.isLt⟩) ts

/-- Given a `k`-tuple `ts` of closed `skolemLang`-terms, forms the `2 * k`-tuple
`(ts 0, f_0(ts 0), ts 1, f_1(ts 0, ts 1), …, ts (k - 1), f_{k-1}(ts 0, …, ts (k - 1)))`. -/
def skolemEvalTuple {k : ℕ} (ts : Fin k → (skolemLang L k).Term Empty) :
    Fin (2 * k) → (skolemLang L k).Term Empty :=
  fun e =>
    if hpar : e.val % 2 = 0 then
      ts ⟨e.val / 2, by omega⟩
    else
      skFnApp ⟨e.val / 2, by omega⟩ (fun j => ts ⟨j.val, by omega⟩)

/-- Replaces every free variable (`Fin 1`) with `c` and every bounded variable (`Fin m`) with
`bs i`, producing a quantifier-free sentence whenever `θ` is quantifier-free. -/
def substClosedQF {L' : Language.{u, v}} :
    ∀ {m : ℕ}, L'.BoundedFormula (Fin 1) m →
      L'.Term Empty → (Fin m → L'.Term Empty) → L'.Sentence
  | _, BoundedFormula.falsum, _, _ => BoundedFormula.falsum
  | _, BoundedFormula.equal t₁ t₂, c, bs =>
    BoundedFormula.equal
      (t₁.subst (Sum.elim (fun _ ↦ c.relabel Sum.inl) (fun i ↦ (bs i).relabel Sum.inl)))
      (t₂.subst (Sum.elim (fun _ ↦ c.relabel Sum.inl) (fun i ↦ (bs i).relabel Sum.inl)))
  | _, BoundedFormula.rel R ts, c, bs =>
    BoundedFormula.rel R (fun i =>
      (ts i).subst (Sum.elim (fun _ ↦ c.relabel Sum.inl) (fun j ↦ (bs j).relabel Sum.inl)))
  | _, BoundedFormula.imp φ₁ φ₂, c, bs =>
    BoundedFormula.imp (substClosedQF φ₁ c bs) (substClosedQF φ₂ c bs)
  | _, BoundedFormula.all _, _, _ => BoundedFormula.falsum

/-- For any quantifier-free bounded formula `θ`, `substClosedQF θ c bs` holds in `N` iff `θ` holds
at `(c^N, (bs i)^N)`. -/
theorem realize_substClosedQF {L' : Language.{u, v}} {N : Type w} [L'.Structure N] :
    ∀ {m : ℕ} {θ : L'.BoundedFormula (Fin 1) m} (_hθ : θ.IsQF)
      (c : L'.Term Empty) (bs : Fin m → L'.Term Empty),
      (N ⊨ substClosedQF θ c bs) ↔
        θ.Realize (fun _ ↦ c.realize (default : Empty → N))
          (fun i ↦ (bs i).realize (default : Empty → N)) := by
  intro m θ hθ c bs
  have hsub : ∀ (t : L'.Term (Fin 1 ⊕ Fin m)),
      (t.subst (Sum.elim (fun _ ↦ c.relabel Sum.inl) (fun i ↦ (bs i).relabel Sum.inl))).realize
        (Sum.elim (default : Empty → N) (default : Fin 0 → N)) =
      t.realize (Sum.elim (fun _ ↦ c.realize (default : Empty → N))
        (fun i ↦ (bs i).realize (default : Empty → N))) := by
    intro t
    rw [Term.realize_subst]
    congr 1; funext s; cases s with
    | inl _ => simp only [Sum.elim_inl, Term.realize_relabel]; rfl
    | inr i => simp only [Sum.elim_inr, Term.realize_relabel]; rfl
  induction hθ with
  | falsum => rfl
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      change (t₁.subst _).realize (Sum.elim (default : Empty → N) (default : Fin 0 → N)) =
          (t₂.subst _).realize (Sum.elim (default : Empty → N) (default : Fin 0 → N)) ↔ _
      rw [hsub t₁, hsub t₂]
      rfl
    | rel R ts =>
      change Structure.RelMap R (fun i =>
          ((ts i).subst _).realize (Sum.elim (default : Empty → N) (default : Fin 0 → N))) ↔ _
      simp only [hsub]
      rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [substClosedQF, Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
    exact imp_congr ih₁ ih₂

/-- `LHom.onBoundedFormula` preserves quantifier-freeness. -/
theorem isQF_onBoundedFormula {L₁ L₂ : Language.{u, v}} (φ : L₁ →ᴸ L₂) {α : Type*} :
    ∀ {m : ℕ} {θ : L₁.BoundedFormula α m}, θ.IsQF → (φ.onBoundedFormula θ).IsQF := by
  intro m θ hθ
  induction hθ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R _ => exact (BoundedFormula.IsAtomic.rel (φ.onRelation R) _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- The refutation sentence `¬ ψ(c₀, skolemEvalTuple ts)` in `skolemLang L k`. -/
def refuteSentence {k : ℕ} (ψ : L.BoundedFormula (Fin 1) (2 * k))
    (ts : Fin k → (skolemLang L k).Term Empty) : (skolemLang L k).Sentence :=
  (substClosedQF ((skolemLHom L k).onBoundedFormula ψ) (skC0 L k) (skolemEvalTuple ts)).not

/-- The Herbrand–Skolem refutation theory `T_L' ∪ { ¬ ψ(c₀, skolemEvalTuple ts) | ts }`. -/
def refutationTheory (T : L.Theory) {k : ℕ} (ψ : L.BoundedFormula (Fin 1) (2 * k)) :
    (skolemLang L k).Theory :=
  (skolemLHom L k).onTheory T ∪ Set.range (refuteSentence ψ)

/-- Given an `L'`-structure `N`, the canonical `L`-reduct structure on `N`. -/
@[reducible]
def skolemReductStruct {k : ℕ} {N : Type w} [(skolemLang L k).Structure N] : L.Structure N :=
  (skolemLHom L k).reduct N

/-- `skolemLHom L k` is an expansion on any `N` equipped with its `skolemReductStruct`. -/
theorem skolemLHom_isExpansionOn {k : ℕ} {N : Type w} [inst : (skolemLang L k).Structure N] :
    @LHom.IsExpansionOn L (skolemLang L k) (skolemLHom L k) N
      (@skolemReductStruct L k N inst) inst :=
  @LHom.IsExpansionOn.mk L (skolemLang L k) (skolemLHom L k) N
    (@skolemReductStruct L k N inst) inst (fun _ _ => rfl) (fun _ _ => rfl)

/-- Explicit-structure version of `BoundedFormula.IsQF.realize_embedding` avoiding local
typeclass mutation. -/
theorem isQF_realize_embedding_explicit {S N : Type w}
    [instS : L.Structure S] [instN : L.Structure N]
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hQF : φ.IsQF)
    (emb : @Embedding L S N instS instN) {v : α → S} {xs : Fin n → S} :
    @BoundedFormula.Realize L N instN α n φ (emb ∘ v) (emb ∘ xs) ↔
      @BoundedFormula.Realize L S instS α n φ v xs := by
  have hterm : ∀ (t : L.Term (α ⊕ Fin n)),
      @Term.realize L N instN (α ⊕ Fin n) (Sum.elim (emb ∘ v) (emb ∘ xs)) t =
        emb (@Term.realize L S instS (α ⊕ Fin n) (Sum.elim v xs) t) := by
    intro t
    induction t with
    | var s => cases s <;> rfl
    | func f ts ih =>
      simp only [Term.realize_func]
      have hvec : (fun i => @Term.realize L N instN _ (Sum.elim (emb ∘ v) (emb ∘ xs)) (ts i)) =
          emb ∘ (fun i => @Term.realize L S instS _ (Sum.elim v xs) (ts i)) := funext ih
      rw [hvec]
      exact (emb.map_fun' f _).symm
  induction hQF with
  | falsum => rfl
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      change @Term.realize L N instN _ _ t₁ = @Term.realize L N instN _ _ t₂ ↔
        @Term.realize L S instS _ _ t₁ = @Term.realize L S instS _ _ t₂
      rw [hterm t₁, hterm t₂]
      exact emb.inj'.eq_iff
    | rel R ts =>
      change @Structure.RelMap L N instN _ R (fun i => @Term.realize L N instN _ _ (ts i)) ↔
        @Structure.RelMap L S instS _ R (fun i => @Term.realize L S instS _ _ (ts i))
      have hvec : (fun i => @Term.realize L N instN _ _ (ts i)) =
          emb ∘ (fun i => @Term.realize L S instS _ _ (ts i)) := funext fun i => hterm (ts i)
      rw [hvec]
      exact emb.map_rel' R _
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂

/-- **Herbrand Substructure Lemma (`not_satisfiable_refutationTheory`):** If a universal theory `T`
entails `unboundedSentence ψ` (with `ψ` QF), then `refutationTheory T ψ` is unsatisfiable. -/
theorem not_satisfiable_refutationTheory {T : L.Theory} [T.IsUniversal] {k : ℕ}
    {ψ : L.BoundedFormula (Fin 1) (2 * k)} (hψ : ψ.IsQF)
    (hent : TheoryEntails T (unboundedSentence ψ)) :
    ¬ (refutationTheory T ψ).IsSatisfiable := by
  rintro ⟨N⟩
  let S : (skolemLang L k).Substructure N := Substructure.closure (skolemLang L k) ∅
  have hc0_mem : (skC0 L k).realize (default : Empty → N) ∈ S := by
    rw [Substructure.mem_closure_iff_exists_term]
    exact ⟨(skC0 L k).relabel Empty.elim, by
      rw [Term.realize_relabel]; congr 1; funext e; exact Empty.elim e⟩
  let c0S : S := ⟨(skC0 L k).realize (default : Empty → N), hc0_mem⟩
  let instN : L.Structure N := skolemReductStruct (L := L) (k := k)
  let instS : L.Structure S := skolemReductStruct (L := L) (k := k)
  have hNT_L' : N ⊨ (skolemLHom L k).onTheory T :=
    Theory.Model.mono N.is_model Set.subset_union_left
  have hNT : @Theory.Model L N instN T :=
    (@LHom.onTheory_model L (skolemLang L k) N instN _ (skolemLHom L k)
      (skolemLHom_isExpansionOn (L := L) (k := k)) T).mp hNT_L'
  let embL : @Embedding L S N instS instN :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_fun' := fun {n} f xs => by
        change ((Substructure.subtype S)
          (Structure.funMap ((skolemLHom L k).onFunction f) xs)) =
          Structure.funMap ((skolemLHom L k).onFunction f) (Subtype.val ∘ xs)
        exact (Substructure.subtype S).map_fun ((skolemLHom L k).onFunction f) xs
      map_rel' := fun {n} r xs => by
        change Structure.RelMap ((skolemLHom L k).onRelation r) (Subtype.val ∘ xs) ↔
          Structure.RelMap ((skolemLHom L k).onRelation r) xs
        exact (Substructure.subtype S).map_rel ((skolemLHom L k).onRelation r) xs }
  have hST : @Theory.Model L S instS T :=
    @Theory.IsUniversal.models_of_embedding L S instS T _ N instN hNT embL
  have hSψ : @Sentence.Realize L S instS (unboundedSentence ψ) :=
    @hent S instS ⟨c0S⟩ hST
  have hpref : (@unboundedPrefix L k 0 (ψ.castLE (by omega))).Realize (M := S)
      (fun _ ↦ c0S) default :=
    (@realize_unboundedSentence L S instS k ψ).mp hSψ c0S
  have hmem_term : ∀ a : S, ∃ t : (skolemLang L k).Term Empty,
      t.realize (default : Empty → N) = a.val := by
    intro a
    obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp a.property
    refine ⟨t.relabel (fun x : (∅ : Set N) => False.elim x.property), ?_⟩
    rw [Term.realize_relabel]
    refine Eq.trans ?_ ht
    congr 1; funext x; exact False.elim x.property
  have hterm_mem : ∀ t : (skolemLang L k).Term Empty,
      t.realize (default : Empty → N) ∈ S := by
    intro t
    rw [Substructure.mem_closure_iff_exists_term]
    exact ⟨t.relabel Empty.elim, by
      rw [Term.realize_relabel]; congr 1; funext e; exact Empty.elim e⟩
  have hpeel : ∀ (m : ℕ) (r : ℕ) (hmr : r + m = k)
      (pref : Fin r → (skolemLang L k).Term Empty),
      (unboundedPrefix m (2 * r) (ψ.castLE (by omega))).Realize (M := S)
        (fun _ ↦ c0S)
        (fun e : Fin (2 * r) ↦
          if hpar : e.val % 2 = 0 then
            ⟨(pref ⟨e.val / 2, by have := e.isLt; omega⟩).realize default, hterm_mem _⟩
          else
            ⟨(skFnApp ⟨e.val / 2, by have := e.isLt; omega⟩
              (fun j : Fin (e.val / 2 + 1) =>
                pref ⟨j.val, by have he := e.isLt; have hj := j.isLt; omega⟩)).realize default,
              hterm_mem _⟩) →
      ∃ ts : Fin k → (skolemLang L k).Term Empty,
        ψ.Realize (M := S) (fun _ ↦ c0S)
          (fun e : Fin (2 * k) ↦ ⟨(skolemEvalTuple ts e).realize default, hterm_mem _⟩) := by
    intro m
    induction m with
    | zero =>
      intro r hmr pref h
      have hrk : r = k := by omega
      subst hrk
      refine ⟨pref, ?_⟩
      simp only [unboundedPrefix] at h
      rw [BoundedFormula.realize_castLE_of_eq (by omega)] at h
      convert h using 1
      funext e
      simp only [skolemEvalTuple, Function.comp_apply, Fin.val_cast]
      split_ifs <;> rfl
    | succ m ih =>
      intro r hmr pref h
      simp only [unboundedPrefix, BoundedFormula.realize_ex, BoundedFormula.realize_all] at h
      obtain ⟨yS, hy⟩ := h
      obtain ⟨t_r, ht_r⟩ := hmem_term yS
      let pref' : Fin (r + 1) → (skolemLang L k).Term Empty := Fin.snoc pref t_r
      let xTerm : (skolemLang L k).Term Empty := skFnApp ⟨r, by omega⟩ pref'
      let xS : S := ⟨xTerm.realize default, hterm_mem xTerm⟩
      have hyx := hy xS
      apply ih (r + 1) (by omega) pref'
      rw [BoundedFormula.castLE_castLE] at hyx
      convert hyx using 1
      funext e
      by_cases hlast : e = Fin.last (2 * r + 1)
      · subst hlast
        simp only [Fin.snoc_last, Fin.val_last]
        have hodd : ¬ (2 * r + 1) % 2 = 0 := by omega
        simp only [hodd, ↓reduceDIte]
        apply Subtype.ext
        have hfn_congr : ∀ {r₁ r₂ : Fin k} (hr : r₁ = r₂)
            (g₁ : Fin (r₁.val + 1) → (skolemLang L k).Term Empty)
            (g₂ : Fin (r₂.val + 1) → (skolemLang L k).Term Empty),
            (∀ (a : Fin (r₁.val + 1)) (b : Fin (r₂.val + 1)), a.val = b.val → g₁ a = g₂ b) →
            skFnApp r₁ g₁ = skFnApp r₂ g₂ := by
          intro r₁ r₂ hr g₁ g₂ hg; subst hr; congr 1; funext a; exact hg a a rfl
        exact congrArg (Term.realize (default : Empty → N))
          (hfn_congr (Fin.ext (show (2 * r + 1) / 2 = r by omega)) _ _
            fun a b hab => congrArg pref' (Fin.ext hab))
      · obtain ⟨e', rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
        rw [Fin.snoc_castSucc]
        by_cases hlast2 : e' = Fin.last (2 * r)
        · subst hlast2
          simp only [Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          have hev : (2 * r) % 2 = 0 := by omega
          simp only [hev, ↓reduceDIte]
          apply Subtype.ext
          change Term.realize (default : Empty → N) (pref' ⟨(2 * r) / 2, _⟩) = yS.val
          have hpr : ∀ h1 : (2 * r) / 2 < r + 1, pref' ⟨(2 * r) / 2, h1⟩ = t_r := fun h1 => by
            have hidx : (⟨(2 * r) / 2, h1⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
            rw [hidx]; exact Fin.snoc_last (α := fun _ => _) t_r pref
          rw [hpr, ht_r]
        · obtain ⟨e'', rfl⟩ := Fin.eq_castSucc_of_ne_last hlast2
          rw [Fin.snoc_castSucc]
          simp only [Fin.val_castSucc]
          split_ifs with hpar
          · apply Subtype.ext
            have hlt : e''.val / 2 < r := by
              have he'' : e''.val < 2 * r := e''.isLt; omega
            change Term.realize (default : Empty → N) (pref' ⟨e''.val / 2, _⟩) =
              Term.realize (default : Empty → N) (pref ⟨e''.val / 2, hlt⟩)
            have hpr : ∀ h1 : e''.val / 2 < r + 1, pref' ⟨e''.val / 2, h1⟩ = pref ⟨e''.val / 2, hlt⟩ :=
              fun h1 => by
                have hidx : (⟨e''.val / 2, h1⟩ : Fin (r + 1)) = Fin.castSucc ⟨e''.val / 2, hlt⟩ := rfl
                rw [hidx]; exact Fin.snoc_castSucc (α := fun _ => _) t_r pref ⟨e''.val / 2, hlt⟩
            rw [hpr]
          · apply Subtype.ext
            change Term.realize (default : Empty → N)
                (skFnApp ⟨e''.val / 2, _⟩ (fun j => pref' ⟨j.val, _⟩)) =
              Term.realize (default : Empty → N)
                (skFnApp ⟨e''.val / 2, _⟩ (fun j => pref ⟨j.val, _⟩))
            congr 2; funext j
            have hjlt : j.val < r := by
              have he'' : e''.val < 2 * r := e''.isLt
              have hj : j.val < e''.val / 2 + 1 := j.isLt; omega
            have hpr : ∀ h1 : j.val < r + 1, pref' ⟨j.val, h1⟩ = pref ⟨j.val, hjlt⟩ := fun h1 => by
              have hidx : (⟨j.val, h1⟩ : Fin (r + 1)) = Fin.castSucc ⟨j.val, hjlt⟩ := rfl
              rw [hidx]; exact Fin.snoc_castSucc (α := fun _ => _) t_r pref ⟨j.val, hjlt⟩
            exact hpr _
  obtain ⟨ts, hts⟩ := hpeel k 0 (by omega) Fin.elim0 (by
    convert hpref using 1; funext e; exact Fin.elim0 e)
  have hNψ : @BoundedFormula.Realize L N instN (Fin 1) (2 * k) ψ
      (fun _ ↦ (skC0 L k).realize default)
      (fun e ↦ (skolemEvalTuple ts e).realize default) :=
    (isQF_realize_embedding_explicit (instS := instS) (instN := instN) hψ embL
      (v := fun _ ↦ c0S)
      (xs := fun e ↦ ⟨(skolemEvalTuple ts e).realize default, hterm_mem _⟩)).mpr hts
  have href : N ⊨ refuteSentence ψ ts :=
    Theory.realize_sentence_of_mem (refutationTheory T ψ)
      (Set.mem_union_right _ ⟨ts, rfl⟩)
  have href_not : ¬ (N ⊨ substClosedQF ((skolemLHom L k).onBoundedFormula ψ)
      (skC0 L k) (skolemEvalTuple ts)) :=
    BoundedFormula.realize_not.mp href
  apply href_not
  rw [realize_substClosedQF (isQF_onBoundedFormula (skolemLHom L k) hψ)]
  rw [@LHom.realize_onBoundedFormula L (skolemLang L k) N instN (Fin 1) _ (skolemLHom L k)
    (skolemLHom_isExpansionOn (L := L) (k := k))]
  exact hNψ

/-- **Compactness Extraction (`compactness_extracts_finite_tuples`):** Unsatisfiability of
`refutationTheory T ψ` yields a finite set `F` of `k`-tuples of closed `skolemLang`-terms such
that every `skolemLang`-expansion of every nonempty model `M ⊨ T` satisfies `ψ` on some `ts ∈ F`. -/
theorem compactness_extracts_finite_tuples {T : L.Theory} [T.IsUniversal] {k : ℕ}
    {ψ : L.BoundedFormula (Fin 1) (2 * k)} (hψ : ψ.IsQF)
    (hent : TheoryEntails T (unboundedSentence ψ)) :
    ∃ F : Finset (Fin k → (skolemLang L k).Term Empty),
      ∀ (N : Type (max u v)) [inst : (skolemLang L k).Structure N] [Nonempty N],
        @Theory.Model L N (@skolemReductStruct L k N inst) T →
        ∃ ts ∈ F,
          @BoundedFormula.Realize L N (@skolemReductStruct L k N inst) (Fin 1) (2 * k) ψ
            (fun _ ↦ (skC0 L k).realize default)
            (fun e ↦ (skolemEvalTuple ts e).realize default) := by
  classical
  have hnotSat := not_satisfiable_refutationTheory hψ hent
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hnotSat
  unfold Theory.IsFinitelySatisfiable at hnotSat
  push Not at hnotSat
  obtain ⟨T0, hT0_sub, hT0_unsat⟩ := hnotSat
  let S0 : Finset (skolemLang L k).Sentence :=
    T0.filter (fun σ => σ ∈ Set.range (refuteSentence ψ))
  let F : Finset (Fin k → (skolemLang L k).Term Empty) :=
    S0.attach.image fun ⟨σ, hσ⟩ =>
      Classical.choose (Finset.mem_filter.mp hσ).2
  refine ⟨F, fun N inst _ hMT => ?_⟩
  by_contra hnone
  push Not at hnone
  have hNT0 : N ⊨ (T0 : (skolemLang L k).Theory) := by
    refine ⟨fun σ hσ => ?_⟩
    have hmem := hT0_sub hσ
    rcases hmem with hT | ⟨ts, rfl⟩
    · have hNT' : N ⊨ (skolemLHom L k).onTheory T :=
        (@LHom.onTheory_model L (skolemLang L k) N (@skolemReductStruct L k N inst) inst
          (skolemLHom L k) (skolemLHom_isExpansionOn (L := L) (k := k)) T).mpr hMT
      exact Theory.realize_sentence_of_mem _ hT
    · have hσ_S0 : refuteSentence ψ ts ∈ S0 := Finset.mem_filter.mpr ⟨hσ, ⟨ts, rfl⟩⟩
      let ts' := Classical.choose (Finset.mem_filter.mp hσ_S0).2
      have hts'_eq : refuteSentence ψ ts' = refuteSentence ψ ts :=
        Classical.choose_spec (Finset.mem_filter.mp hσ_S0).2
      have hts'_mem : ts' ∈ F :=
        Finset.mem_image.mpr ⟨⟨refuteSentence ψ ts, hσ_S0⟩, Finset.mem_attach _ _, rfl⟩
      rw [← hts'_eq]
      change ¬ (N ⊨ substClosedQF ((skolemLHom L k).onBoundedFormula ψ)
        (skC0 L k) (skolemEvalTuple ts'))
      intro hsat
      rw [realize_substClosedQF (isQF_onBoundedFormula (skolemLHom L k) hψ)] at hsat
      rw [@LHom.realize_onBoundedFormula L (skolemLang L k) N (@skolemReductStruct L k N inst)
        (Fin 1) inst (skolemLHom L k) (skolemLHom_isExpansionOn (L := L) (k := k))] at hsat
      exact hnone ts' hts'_mem hsat
  exact hT0_unsat (Theory.Model.isSatisfiable N)

/-- A Skolem function-application node `f_r(u_0, …, u_r)` with `r : Fin k`. -/
abbrev SkNode (L : Language.{u, v}) (k : ℕ) :=
  Σ r : Fin k, Fin (r.val + 1) → (skolemLang L k).Term Empty

/-- Structural size of a closed `skolemLang L k`-term (`≥ 1`). -/
def skTermSize {k : ℕ} : (skolemLang L k).Term Empty → ℕ
  | Term.var e => Empty.elim e
  | Term.func _ ts => 1 + ∑ i, skTermSize (ts i)

/-- Every closed `skolemLang L k`-term has positive size. -/
theorem skTermSize_pos {k : ℕ} : ∀ t : (skolemLang L k).Term Empty, 1 ≤ skTermSize t
  | Term.var e => Empty.elim e
  | Term.func _ _ => Nat.le_add_right 1 _

/-- Size of a `SkNode` equals `skTermSize` of its corresponding `skFnApp` term. -/
def skNodeSize {k : ℕ} (v : SkNode L k) : ℕ :=
  1 + ∑ i, skTermSize (v.2 i)

/-- Every argument `v.2 j` of a `SkNode` has strictly smaller `skTermSize` than `skNodeSize v`. -/
theorem skTermSize_arg_lt {k : ℕ} (v : SkNode L k) (j : Fin (v.1.val + 1)) :
    skTermSize (v.2 j) < skNodeSize v := by
  unfold skNodeSize
  have hle : skTermSize (v.2 j) ≤ ∑ i, skTermSize (v.2 i) :=
    Finset.single_le_sum (f := fun i => skTermSize (v.2 i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  omega

/-- Prefix of a `SkNode` at round `s < v.1.val`. -/
def skNodePrefix {k : ℕ} (v : SkNode L k) (s : Fin v.1.val) : SkNode L k :=
  ⟨⟨s.val, lt_trans s.isLt v.1.isLt⟩,
    fun j : Fin (s.val + 1) => v.2 ⟨j.val, by have hs := s.isLt; have hj := j.isLt; omega⟩⟩

/-- Any strict prefix `s < v.1` has strictly smaller `skNodeSize` than `v`. -/
theorem skNodeSize_prefix_lt {k : ℕ} (v : SkNode L k) (s : Fin v.1.val) :
    skNodeSize (skNodePrefix v s) < skNodeSize v := by
  unfold skNodeSize skNodePrefix
  dsimp only
  have hsplit : ∑ i : Fin (v.1.val + 1), skTermSize (v.2 i) =
      (∑ i : Fin v.1.val, skTermSize (v.2 i.castSucc)) + skTermSize (v.2 (Fin.last v.1.val)) :=
    Fin.sum_univ_castSucc _
  have hpos : 1 ≤ skTermSize (v.2 (Fin.last v.1.val)) := skTermSize_pos _
  have hsub : (∑ j : Fin (s.val + 1), skTermSize (v.2 ⟨j.val, by have := s.isLt; have := j.isLt; omega⟩)) ≤
      ∑ i : Fin v.1.val, skTermSize (v.2 i.castSucc) := by
    let emb : Fin (s.val + 1) ↪ Fin v.1.val :=
      ⟨fun j => ⟨j.val, by have := s.isLt; have := j.isLt; omega⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Fin v.1.val => skTermSize (v.2 i.castSucc))
      (Finset.subset_univ ((Finset.univ : Finset (Fin (s.val + 1))).map emb))
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_map] at hsum
    exact hsum
  omega

/-- Equal `SkNode`s have equal arguments at equal `Fin.val` indices. -/
theorem skNode_arg_eq {k : ℕ} {x y : SkNode L k} (h : x = y)
    {a : Fin (x.1.val + 1)} {b : Fin (y.1.val + 1)} (hab : a.val = b.val) :
    x.2 a = y.2 b := by
  subst h
  exact congrArg x.2 (Fin.ext hab)

/-- Collects all `SkNode`s occurring as `f_r`-subterms in `t` together with all their prefixes. -/
def skTermNodes {k : ℕ} : (skolemLang L k).Term Empty → List (SkNode L k)
  | Term.var e => Empty.elim e
  | Term.func (l := 0) (Sum.inl _) _ => []
  | Term.func (l := 0) (Sum.inr _) _ => []
  | Term.func (l := n + 1) (Sum.inl _) ts =>
    (List.finRange (n + 1)).flatMap (fun i => skTermNodes (ts i))
  | Term.func (l := n + 1) (Sum.inr ⟨hn⟩) ts =>
    ((List.finRange (n + 1)).map fun s : Fin (n + 1) =>
      (⟨⟨s.val, by omega⟩, fun j : Fin (s.val + 1) => ts ⟨j.val, by omega⟩⟩ : SkNode L k)) ++
    (List.finRange (n + 1)).flatMap (fun i => skTermNodes (ts i))

/-- Every node in `skTermNodes t` has `skNodeSize ≤ skTermSize t`. -/
theorem skNodeSize_le_of_mem_skTermNodes {k : ℕ} :
    ∀ {t : (skolemLang L k).Term Empty} {v : SkNode L k},
      v ∈ skTermNodes t → skNodeSize v ≤ skTermSize t := by
  intro t
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rename_i n
    cases n with
    | zero =>
      cases f with
      | inl _ => intro v hv; simp [skTermNodes] at hv
      | inr _ => intro v hv; simp [skTermNodes] at hv
    | succ n =>
      cases f with
      | inl _ =>
        intro v hv
        simp only [skTermNodes, List.mem_flatMap, List.mem_finRange, true_and] at hv
        obtain ⟨i, hi⟩ := hv
        have h1 := ih i hi
        have h2 : skTermSize (ts i) ≤ ∑ j, skTermSize (ts j) :=
          Finset.single_le_sum (f := fun j => skTermSize (ts j)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        simp only [skTermSize]; omega
      | inr hnk =>
        rcases hnk with ⟨hn⟩
        intro v hv
        simp only [skTermNodes, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_finRange, true_and] at hv
        rcases hv with ⟨s, rfl⟩ | ⟨i, hi⟩
        · simp only [skNodeSize, skTermSize]
          let emb : Fin (s.val + 1) ↪ Fin (n + 1) :=
            ⟨fun j => ⟨j.val, by have := s.isLt; have := j.isLt; omega⟩,
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => skTermSize (ts j))
            (Finset.subset_univ ((Finset.univ : Finset (Fin (s.val + 1))).map emb))
            (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_map] at hsum
          exact Nat.add_le_add_left hsum 1
        · have h1 := ih i hi
          have h2 : skTermSize (ts i) ≤ ∑ j, skTermSize (ts j) :=
            Finset.single_le_sum (f := fun j => skTermSize (ts j)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          simp only [skTermSize]; omega

/-- `skTermNodes t` is closed under prefixes and under `skTermNodes` of any argument of its
elements. -/
theorem skTermNodes_closed {k : ℕ} :
    ∀ (t : (skolemLang L k).Term Empty) (v : SkNode L k),
      v ∈ skTermNodes t →
      (∀ (a : Fin (v.1.val + 1)) (w : SkNode L k), w ∈ skTermNodes (v.2 a) → w ∈ skTermNodes t) ∧
      (∀ (s : Fin v.1.val), skNodePrefix v s ∈ skTermNodes t) := by
  intro t
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rename_i n
    cases n with
    | zero =>
      cases f with
      | inl _ => intro v hv; simp [skTermNodes] at hv
      | inr _ => intro v hv; simp [skTermNodes] at hv
    | succ n =>
      cases f with
      | inl _ =>
        intro v hv
        simp only [skTermNodes, List.mem_flatMap, List.mem_finRange, true_and] at hv
        obtain ⟨i, hi⟩ := hv
        obtain ⟨h1, h2⟩ := ih i v hi
        exact ⟨fun a w hw => List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h1 a w hw⟩,
          fun s => List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h2 s⟩⟩
      | inr hnk =>
        rcases hnk with ⟨hn⟩
        intro v hv
        simp only [skTermNodes, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_finRange, true_and] at hv
        rcases hv with ⟨s₀, rfl⟩ | ⟨i, hi⟩
        · refine ⟨fun a w hw => ?_, fun s => ?_⟩
          · have ha : a.val < s₀.val + 1 := a.isLt
            have hs0 : s₀.val < n + 1 := s₀.isLt
            exact List.mem_append_right _
              (List.mem_flatMap.mpr ⟨⟨a.val, by omega⟩, List.mem_finRange _, hw⟩)
          · apply List.mem_append_left
            simp only [List.mem_map, List.mem_finRange, true_and]
            have hs : s.val < s₀.val := s.isLt
            have hs0 : s₀.val < n + 1 := s₀.isLt
            refine ⟨⟨s.val, by omega⟩, ?_⟩
            rfl
        · obtain ⟨h1, h2⟩ := ih i v hi
          exact ⟨fun a w hw => List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h1 a w hw⟩),
            fun s => List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h2 s⟩)⟩

/-- Predicate asserting that every `f_r`-subterm of `t` lies in `vs` at some index `< m`. -/
def SubtermsIn {k : ℕ} (vs : List (SkNode L k)) (m : ℕ) : (skolemLang L k).Term Empty → Prop
  | Term.var e => Empty.elim e
  | Term.func (l := 0) _ _ => True
  | Term.func (l := _ + 1) (Sum.inl _) ts => ∀ i, SubtermsIn vs m (ts i)
  | Term.func (l := n + 1) (Sum.inr ⟨hn⟩) ts =>
    (∃ j : Fin vs.length, j.val < m ∧ vs[j] = ⟨⟨n, hn⟩, ts⟩) ∧
      ∀ i, SubtermsIn vs m (ts i)

/-- `SubtermsIn` is monotone in `m`. -/
theorem SubtermsIn.mono {k : ℕ} {vs : List (SkNode L k)} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∀ {t : (skolemLang L k).Term Empty}, SubtermsIn vs m₁ t → SubtermsIn vs m₂ t := by
  intro t
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rename_i n
    cases n with
    | zero => intro _; trivial
    | succ n =>
      cases f with
      | inl _ => intro h i; exact ih i (h i)
      | inr hnk =>
        rcases hnk with ⟨hn⟩
        rintro ⟨⟨j, hj, heq⟩, hsub⟩
        exact ⟨⟨j, lt_of_lt_of_le hj hm, heq⟩, fun i => ih i (hsub i)⟩

/-- If every node in `skTermNodes t` occurs in `vs` at index `< m`, then `SubtermsIn vs m t`. -/
theorem subtermsIn_of_skTermNodes {k : ℕ} (vs : List (SkNode L k)) (m : ℕ) :
    ∀ (t : (skolemLang L k).Term Empty),
      (∀ v ∈ skTermNodes t, ∃ j : Fin vs.length, j.val < m ∧ vs[j] = v) →
      SubtermsIn vs m t := by
  intro t
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rename_i n
    cases n with
    | zero => intro _; trivial
    | succ n =>
      cases f with
      | inl _ =>
        intro h i
        exact ih i fun v hv => h v (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hv⟩)
      | inr hnk =>
        rcases hnk with ⟨hn⟩
        intro h
        have hself : (⟨⟨n, hn⟩, ts⟩ : SkNode L k) ∈
            skTermNodes (Term.func (L := skolemLang L k) (l := n + 1) (Sum.inr ⟨hn⟩) ts) := by
          apply List.mem_append_left
          simp only [List.mem_map, List.mem_finRange, true_and]
          refine ⟨Fin.last n, ?_⟩
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext j; rfl
        exact ⟨h _ hself, fun i => ih i fun v hv =>
          h v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hv⟩))⟩

/-- Appends a batch of `c` moves onto `τ`. -/
def appendBatch (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1))
    (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length))) : QuasiStrategy L where
  length := τ.length + c
  move i :=
    if hi : i.val < τ.length then
      τ.move ⟨i.val, hi⟩
    else
      (ms ⟨i.val - τ.length, by omega⟩).relabel (Sum.map id (Fin.castLE (by omega)))
  parent i :=
    if hi : i.val < τ.length then
      ⟨(τ.parent ⟨i.val, hi⟩).val, (τ.parent ⟨i.val, hi⟩).isLt⟩
    else
      ⟨(ps ⟨i.val - τ.length, by omega⟩).val, by
        have := (ps ⟨i.val - τ.length, by omega⟩).isLt; omega⟩

/-- Existing nodes `j ≤ τ.length` keep the exact same depth after `appendBatch`. -/
theorem appendBatch_depth_le (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1))
    (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length))) :
    ∀ j ≤ τ.length, (appendBatch τ ps ms).depth j = τ.depth j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => simp [QuasiStrategy.depth_zero]
    | succ q =>
      have hq : q < τ.length := by omega
      have h1 := (appendBatch τ ps ms).depth_succ_of_lt ⟨q, by simp [appendBatch]; omega⟩
      have h2 := τ.depth_succ_of_lt ⟨q, hq⟩
      have hpar : ((appendBatch τ ps ms).parent ⟨q, by simp [appendBatch]; omega⟩ : ℕ) =
          (τ.parent ⟨q, hq⟩ : ℕ) := by
        simp [appendBatch, hq]
      rw [h1, h2, hpar]
      have hpar_le : (τ.parent ⟨q, hq⟩ : ℕ) ≤ τ.length := by
        have hp : (τ.parent ⟨q, hq⟩ : ℕ) < q + 1 := (τ.parent ⟨q, hq⟩).isLt; omega
      exact congrArg (· + 1) (ih _ (τ.parent ⟨q, hq⟩).isLt hpar_le)

/-- Newly appended move `b : Fin c` creates node `τ.length + b + 1` of depth `τ.depth (ps b) + 1`. -/
theorem appendBatch_depth_new (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1))
    (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length))) (b : Fin c) :
    (appendBatch τ ps ms).depth (τ.length + b.val + 1) = τ.depth (ps b) + 1 := by
  have hb_lt : τ.length + b.val < (appendBatch τ ps ms).length := by
    simp only [appendBatch]; omega
  have h1 := (appendBatch τ ps ms).depth_succ_of_lt ⟨τ.length + b.val, hb_lt⟩
  have hpar : ((appendBatch τ ps ms).parent ⟨τ.length + b.val, hb_lt⟩ : ℕ) =
      (ps b : ℕ) := by
    simp [appendBatch]
  rw [h1, hpar, appendBatch_depth_le τ ps ms (ps b) (Nat.lt_succ_iff.mp (ps b).isLt)]

/-- History up to `τ.length` is unchanged by `appendBatch`. -/
theorem appendBatch_historyUpTo (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1))
    (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length)))
    {M : Type w} [L.Structure M] (n₀ : M) (answer : ℕ → M) :
    ∀ i ≤ τ.length,
      (appendBatch τ ps ms).historyUpTo n₀ answer i = τ.historyUpTo n₀ answer i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hilt : i < τ.length := by omega
    have hilt' : i < (appendBatch τ ps ms).length := by simp [appendBatch]; omega
    simp only [QuasiStrategy.historyUpTo, hprev, hilt, hilt', ↓reduceDIte]
    have hmv : (appendBatch τ ps ms).move ⟨i, hilt'⟩ = τ.move ⟨i, hilt⟩ := by
      simp [appendBatch, hilt]
    rw [hmv]

/-- For every `idx < 2 * τ.length`, `appendBatch` leaves `history` invariant. -/
theorem appendBatch_history_lt (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1))
    (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length)))
    {M : Type w} [L.Structure M] (n₀ : M) (answer : ℕ → M) {idx : ℕ}
    (hidx : idx < 2 * τ.length) :
    (appendBatch τ ps ms).history n₀ answer idx = τ.history n₀ answer idx := by
  unfold QuasiStrategy.history
  rw [(appendBatch τ ps ms).historyUpTo_agree n₀ answer hidx (by simp [appendBatch]),
    appendBatch_historyUpTo τ ps ms n₀ answer τ.length (le_refl _)]

/-- Existing nodes `j ≤ τ.length` keep the exact same path after `appendBatch`. -/
theorem appendBatch_path_le (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1))
    (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length)))
    {M : Type w} [L.Structure M] (n₀ : M) (answer : ℕ → M) :
    ∀ j ≤ τ.length,
      (appendBatch τ ps ms).path n₀ ((appendBatch τ ps ms).history n₀ answer) j =
        τ.path n₀ (τ.history n₀ answer) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => simp [QuasiStrategy.path_zero]
    | succ q =>
      have hq : q < τ.length := by omega
      have hq' : q < (appendBatch τ ps ms).length := by simp [appendBatch]; omega
      have hpar : ((appendBatch τ ps ms).parent ⟨q, hq'⟩ : ℕ) = (τ.parent ⟨q, hq⟩ : ℕ) := by
        simp [appendBatch, hq]
      funext e
      rw [QuasiStrategy.path, QuasiStrategy.path]
      simp only [hq, hq', ↓reduceDIte, hpar]
      have hpar_le : (τ.parent ⟨q, hq⟩ : ℕ) ≤ τ.length := by
        have hp : (τ.parent ⟨q, hq⟩ : ℕ) < q + 1 := (τ.parent ⟨q, hq⟩).isLt; omega
      rw [appendBatch_depth_le τ ps ms _ hpar_le,
        ih _ (τ.parent ⟨q, hq⟩).isLt hpar_le,
        appendBatch_history_lt τ ps ms n₀ answer (by omega),
        appendBatch_history_lt τ ps ms n₀ answer (by omega)]

/-- On a newly appended move `b : Fin c`, `history` at `2 * (τ.length + b)` evaluates `ms b` on
the old history. -/
theorem appendBatch_history_new_even (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1))
    (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length)))
    {M : Type w} [L.Structure M] (n₀ : M) (answer : ℕ → M) (b : Fin c) :
    (appendBatch τ ps ms).history n₀ answer (2 * (τ.length + b.val)) =
      (ms b).realize (Sum.elim (fun _ ↦ n₀) fun idx : Fin (2 * τ.length) ↦
        τ.history n₀ answer idx) := by
  have hb_lt : τ.length + b.val < (appendBatch τ ps ms).length := by
    simp only [appendBatch]; omega
  let i : Fin (appendBatch τ ps ms).length := ⟨τ.length + b.val, hb_lt⟩
  have hev := (appendBatch τ ps ms).history_even n₀ answer i
  have hle_i : 2 * τ.length ≤ 2 * i.val := by dsimp only [i]; omega
  have hmv : (appendBatch τ ps ms).move i =
      (ms b).relabel (Sum.map id (Fin.castLE hle_i)) := by
    simp [i, appendBatch]
  rw [hev, hmv, Term.realize_relabel]
  congr 1; funext s; cases s with
  | inl _ => rfl
  | inr idx => exact appendBatch_history_lt τ ps ms n₀ answer idx.isLt

/-- Translates any closed `skolemLang L k`-term whose `f`-subterms lie in `vs[0..m-1]` into an
`L`-term over `Fin 1 ⊕ Fin len`. -/
noncomputable def compileSkTerm {k : ℕ} (vs : List (SkNode L k)) (m len : ℕ)
    (canonTerm : (j : Fin m) → L.Term (Fin 1 ⊕ Fin len)) :
    (t : (skolemLang L k).Term Empty) → SubtermsIn vs m t → L.Term (Fin 1 ⊕ Fin len)
  | Term.var e, _ => Empty.elim e
  | Term.func (l := 0) (Sum.inl f) _, _ => Term.func f Fin.elim0
  | Term.func (l := 0) (Sum.inr PUnit.unit) _, _ => Term.var (Sum.inl 0)
  | Term.func (l := _ + 1) (Sum.inl f) ts, hsub =>
    Term.func f (fun i => compileSkTerm vs m len canonTerm (ts i) (hsub i))
  | Term.func (l := _ + 1) (Sum.inr ⟨_⟩) _, hsub =>
    let hex := hsub.1
    let j : Fin vs.length := Classical.choose hex
    let hj : j.val < m := (Classical.choose_spec hex).1
    canonTerm ⟨j.val, hj⟩

/-- `compileSkTerm` depends only on the term value, not on the `SubtermsIn` proof. -/
theorem compileSkTerm_congr_term {k : ℕ} (vs : List (SkNode L k)) (m len : ℕ)
    (canonTerm : (j : Fin m) → L.Term (Fin 1 ⊕ Fin len))
    {t₁ t₂ : (skolemLang L k).Term Empty} (ht : t₁ = t₂)
    (h₁ : SubtermsIn vs m t₁) (h₂ : SubtermsIn vs m t₂) :
    compileSkTerm vs m len canonTerm t₁ h₁ = compileSkTerm vs m len canonTerm t₂ h₂ := by
  subst ht; rfl

/-- Relabelling `canonTerm` commutes with `compileSkTerm`. -/
theorem compileSkTerm_relabel {k : ℕ} (vs : List (SkNode L k)) (m len₁ len₂ : ℕ)
    (hlen : len₁ ≤ len₂) (canonTerm : (j : Fin m) → L.Term (Fin 1 ⊕ Fin len₁))
    (t : (skolemLang L k).Term Empty) (hsub : SubtermsIn vs m t) :
    compileSkTerm vs m len₂
      (fun j => (canonTerm j).relabel (Sum.map id (Fin.castLE hlen))) t hsub =
      (compileSkTerm vs m len₁ canonTerm t hsub).relabel (Sum.map id (Fin.castLE hlen)) := by
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rename_i n
    cases n with
    | zero =>
      cases f with
      | inl f0 => simp [compileSkTerm, Term.relabel]; funext i; exact Fin.elim0 i
      | inr u => cases u; rfl
    | succ n =>
      cases f with
      | inl fn =>
        simp only [compileSkTerm, Term.relabel]
        congr 1; funext i; exact ih i (hsub i)
      | inr hnk =>
        rcases hnk with ⟨hn⟩
        rfl

/-- Extending `m` preserves `compileSkTerm` evaluation whenever `canonTerm` is consistent on equal
`SkNode`s. -/
theorem realize_compileSkTerm_ext {k : ℕ} (vs : List (SkNode L k)) (m₁ m₂ len : ℕ)
    (hm : m₁ ≤ m₂)
    (c₁ : (j : Fin m₁) → L.Term (Fin 1 ⊕ Fin len))
    (c₂ : (j : Fin m₂) → L.Term (Fin 1 ⊕ Fin len))
    {M : Type w} [L.Structure M] (v : Fin 1 ⊕ Fin len → M)
    (hagree : ∀ (j₁ : Fin m₁) (j₂ : Fin m₂) (h1 : j₁.val < vs.length) (h2 : j₂.val < vs.length),
      vs[j₁.val] = vs[j₂.val] → (c₁ j₁).realize v = (c₂ j₂).realize v) :
    ∀ (t : (skolemLang L k).Term Empty) (hsub₁ : SubtermsIn vs m₁ t),
      (compileSkTerm vs m₂ len c₂ t (hsub₁.mono hm)).realize v =
        (compileSkTerm vs m₁ len c₁ t hsub₁).realize v := by
  intro t
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rename_i n
    cases n with
    | zero =>
      cases f with
      | inl _ => intro _; rfl
      | inr u => cases u; intro _; rfl
    | succ n =>
      cases f with
      | inl _ =>
        intro hsub₁
        simp only [compileSkTerm, Term.realize_func]
        congr 1; funext i; exact ih i (hsub₁ i)
      | inr hnk =>
        rcases hnk with ⟨hn⟩
        intro hsub₁
        simp only [compileSkTerm]
        set j₁ := Classical.choose hsub₁.1
        set j₂ := Classical.choose (hsub₁.mono hm).1
        have h1 := Classical.choose_spec hsub₁.1
        have h2 := Classical.choose_spec (hsub₁.mono hm).1
        exact (hagree ⟨j₁.val, h1.1⟩ ⟨j₂.val, h2.1⟩ j₁.isLt j₂.isLt (h1.2.trans h2.2.symm)).symm

/-- Evaluation of `compileSkTerm` equals Skolem-model realization when `canonTerm` matches `f_r`. -/
theorem realize_compileSkTerm_eq_skolem {k : ℕ} (vs : List (SkNode L k)) (m len : ℕ)
    (canonTerm : (j : Fin m) → L.Term (Fin 1 ⊕ Fin len))
    {M : Type w} [instL : L.Structure M] [instSk : (skolemLang L k).Structure M]
    [(skolemLHom L k).IsExpansionOn M]
    (v : Fin 1 ⊕ Fin len → M)
    (hc0 : (skC0 L k).realize (default : Empty → M) = v (Sum.inl 0))
    (hfn : ∀ (j : Fin m) (hj : j.val < vs.length),
      let nd := vs[j.val]
      (canonTerm j).realize v =
        Structure.funMap (L := skolemLang L k) (n := nd.1.val + 1) (Sum.inr ⟨nd.1.isLt⟩)
          (fun a => (nd.2 a).realize (default : Empty → M))) :
    ∀ (t : (skolemLang L k).Term Empty) (hsub : SubtermsIn vs m t),
      (compileSkTerm vs m len canonTerm t hsub).realize v =
        t.realize (default : Empty → M) := by
  intro t
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rename_i n
    cases n with
    | zero =>
      cases f with
      | inl f0 =>
        intro _
        simp only [compileSkTerm, Term.realize_func]
        have hmap : Structure.funMap (L := skolemLang L k) (Sum.inl f0) Fin.elim0 =
            Structure.funMap (L := L) f0 Fin.elim0 :=
          (skolemLHom L k).map_onFunction (M := M) f0 Fin.elim0
        rw [show (fun i : Fin 0 => Term.realize v i.elim0) = Fin.elim0 from Subsingleton.elim _ _,
          show (fun i : Fin 0 => Term.realize default (ts i)) = Fin.elim0 from Subsingleton.elim _ _]
        exact hmap.symm
      | inr u =>
        cases u; intro _
        simp only [compileSkTerm, Term.realize_var]
        rw [← hc0]
        simp only [skC0, Term.realize_func]
        exact congrArg _ (Subsingleton.elim _ _)
    | succ n =>
      cases f with
      | inl fn =>
        intro hsub
        simp only [compileSkTerm, Term.realize_func]
        have hmap : Structure.funMap (L := skolemLang L k) (Sum.inl fn)
              (fun i => (ts i).realize default) =
            Structure.funMap (L := L) fn (fun i => (ts i).realize default) :=
          (skolemLHom L k).map_onFunction (M := M) fn (fun i => (ts i).realize default)
        rw [hmap]
        congr 1; funext i; exact ih i (hsub i)
      | inr hnk =>
        rcases hnk with ⟨hn⟩
        intro hsub
        simp only [compileSkTerm]
        set j := Classical.choose hsub.1
        have hj_spec := Classical.choose_spec hsub.1
        have hj_m : j.val < m := hj_spec.1
        have hj_eq : vs[j.val] = ⟨⟨n, hn⟩, ts⟩ := hj_spec.2
        have hf := hfn ⟨j.val, hj_m⟩ j.isLt
        dsimp only at hf
        rw [hf]
        revert hj_eq
        generalize vs[j.val] = nd
        rintro rfl
        rfl

/-- Inductive state during size-ordered construction of the unbounded winning `QuasiStrategy`. -/
structure ExtractState (L : Language.{u, v}) (T : L.Theory) (k : ℕ)
    (vs : List (SkNode L k)) (m : ℕ) (hm : m ≤ vs.length) where
  -- Current partial `QuasiStrategy`.
  τ : QuasiStrategy L
  -- Every move extends a node of depth `< k`.
  hdepth : ∀ i : Fin τ.length, τ.depth (τ.parent i) < k
  -- Canonicalized falsifier-answer `L`-term for each processed `SkNode` `j < m`.
  canonTerm : (j : Fin m) → L.Term (Fin 1 ⊕ Fin (2 * τ.length))
  -- All proper `f`-subterms of each processed `vs[j].2 a` already lie in `vs[0..j-1]`.
  hargSub : ∀ (j : Fin m) (a : Fin (vs[j.val].1.val + 1)), SubtermsIn vs j.val (vs[j.val].2 a)
  -- Runtime consistency + realizable-path-node invariant on every `M ⊨ T`, `n₀`, `answer`.
  hinv : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
      (n₀ : M) (answer : ℕ → M),
      let h := τ.history n₀ answer
      let v : Fin 1 ⊕ Fin (2 * τ.length) → M := Sum.elim (fun _ ↦ n₀) fun idx ↦ h idx
      -- (I1) Consistency across equal `(r, yTuple)` values:
      (∀ (j₁ j₂ : Fin m) (hr : vs[j₁.val].1 = vs[j₂.val].1),
        (∀ a : Fin (vs[j₁.val].1.val + 1),
          (compileSkTerm vs m (2 * τ.length) canonTerm (vs[j₁.val].2 a)
            ((hargSub j₁ a).mono (Nat.le_of_lt j₁.isLt))).realize v =
          (compileSkTerm vs m (2 * τ.length) canonTerm
            (vs[j₂.val].2 (a.cast (by rw [hr])))
            ((hargSub j₂ (a.cast (by rw [hr]))).mono (Nat.le_of_lt j₂.isLt))).realize v) →
        (canonTerm j₁).realize v = (canonTerm j₂).realize v) ∧
      -- (I2) Every processed `SkNode` `j < m` has a realizing tree node `p ≤ τ.length`:
      (∀ (j : Fin m),
        ∃ p ≤ τ.length, τ.depth p = vs[j.val].1.val + 1 ∧
          ∀ (s : Fin (vs[j.val].1.val + 1)),
            τ.path n₀ h p (2 * s.val) =
              (compileSkTerm vs m (2 * τ.length) canonTerm (vs[j.val].2 s)
                ((hargSub j s).mono (Nat.le_of_lt j.isLt))).realize v ∧
            ∃ (j' : Fin m) (hs : vs[j'.val].1.val = s.val),
              (∀ a : Fin (s.val + 1),
                (compileSkTerm vs m (2 * τ.length) canonTerm
                  (vs[j'.val].2 ⟨a.val, by omega⟩)
                  ((hargSub j' ⟨a.val, by omega⟩).mono (Nat.le_of_lt j'.isLt))).realize v =
                (compileSkTerm vs m (2 * τ.length) canonTerm
                  (vs[j.val].2 ⟨a.val, by omega⟩)
                  ((hargSub j ⟨a.val, by omega⟩).mono (Nat.le_of_lt j.isLt))).realize v) ∧
              τ.path n₀ h p (2 * s.val + 1) = (canonTerm j').realize v)

/-- Initial `ExtractState` at `m = 0` (empty `QuasiStrategy` with only root node `0`). -/
def initExtractState (T : L.Theory) (k : ℕ) (vs : List (SkNode L k)) :
    ExtractState L T k vs 0 (Nat.zero_le _) where
  τ := { length := 0, move := fun i => Fin.elim0 i, parent := fun i => Fin.elim0 i }
  hdepth i := Fin.elim0 i
  canonTerm j := Fin.elim0 j
  hargSub j := Fin.elim0 j
  hinv _ _ _ _ _ _ := ⟨fun j₁ => Fin.elim0 j₁, fun j => Fin.elim0 j⟩

private def liftOldTerm {L : Language.{u, v}} {len₁ len₂ : ℕ} (hlen : len₁ ≤ len₂)
    (t : L.Term (Fin 1 ⊕ Fin len₁)) : L.Term (Fin 1 ⊕ Fin len₂) :=
  t.relabel (Sum.map id (Fin.castLE hlen))

private theorem realize_liftOldTerm {L : Language.{u, v}} (τ : QuasiStrategy L) {c : ℕ}
    (ps : Fin c → Fin (τ.length + 1)) (ms : Fin c → L.Term (Fin 1 ⊕ Fin (2 * τ.length)))
    (hlen : 2 * τ.length ≤ 2 * (appendBatch τ ps ms).length)
    {M : Type w} [L.Structure M] (n₀ : M) (answer : ℕ → M)
    (t : L.Term (Fin 1 ⊕ Fin (2 * τ.length))) :
    (liftOldTerm hlen t).realize (Sum.elim (fun _ ↦ n₀) fun idx : Fin (2 * (appendBatch τ ps ms).length) ↦
      (appendBatch τ ps ms).history n₀ answer idx) =
    t.realize (Sum.elim (fun _ ↦ n₀) fun idx : Fin (2 * τ.length) ↦
      τ.history n₀ answer idx) := by
  simp only [liftOldTerm, Term.realize_relabel]
  congr 1; funext s; cases s with
  | inl _ => rfl
  | inr idx => exact appendBatch_history_lt τ ps ms n₀ answer idx.isLt

/-- Helper proving collision-branch evaluation equality for `stepExtractState`. -/
private theorem stepExtractState_coll_hit {T : L.Theory} {k : ℕ}
    (vs : List (SkNode L k)) {m : ℕ} (hm : m < vs.length)
    (st : ExtractState L T k vs m (Nat.le_of_lt hm))
    (harg_m : ∀ a : Fin (vs[m].1.val + 1), SubtermsIn vs m (vs[m].2 a))
    {c : ℕ} (ps : Fin c → Fin (st.τ.length + 1)) (yTerm : L.Term (Fin 1 ⊕ Fin (2 * st.τ.length)))
    {M : Type (max u v)} [L.Structure M] [Nonempty M] [M ⊨ T] (n₀ : M) (answer : ℕ → M)
    (parBranches : List (L.Formula (Fin 1 ⊕ Fin (2 * (appendBatch st.τ ps (fun _ => yTerm)).length)) ×
      L.Term (Fin 1 ⊕ Fin (2 * (appendBatch st.τ ps (fun _ => yTerm)).length))))
    (cTermM : L.Term (Fin 1 ⊕ Fin (2 * (appendBatch st.τ ps (fun _ => yTerm)).length))) :
    let τ' := appendBatch st.τ ps (fun _ => yTerm)
    let hlen_le : 2 * st.τ.length ≤ 2 * τ'.length := by simp [τ', appendBatch]
    let liftT := liftOldTerm hlen_le
    let argTermM (a : Fin (vs[m].1.val + 1)) :=
      liftT (compileSkTerm vs m (2 * st.τ.length) st.canonTerm (vs[m].2 a) (harg_m a))
    let sameRoundIdx : List (Fin m) :=
      (List.finRange m).filter (fun j => decide (vs[j.val].1 = vs[m].1))
    let collBranch (j : Fin m) (hj : vs[j.val].1 = vs[m].1) :
        L.Formula (Fin 1 ⊕ Fin (2 * τ'.length)) × L.Term (Fin 1 ⊕ Fin (2 * τ'.length)) :=
      let eqs : List (L.Formula (Fin 1 ⊕ Fin (2 * τ'.length))) :=
        (List.finRange (vs[m].1.val + 1)).map fun a =>
          (liftT (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
            (vs[j.val].2 (a.cast (by rw [hj])))
            ((st.hargSub j (a.cast (by rw [hj]))).mono (Nat.le_of_lt j.isLt)))).equal (argTermM a)
      (bigInf eqs, liftT (st.canonTerm j))
    let collBranches := sameRoundIdx.attach.map fun ⟨j, hj⟩ =>
      collBranch j (by simpa [sameRoundIdx] using (List.mem_filter.mp hj).2)
    let v : Fin 1 ⊕ Fin (2 * st.τ.length) → M :=
      Sum.elim (fun _ ↦ n₀) fun idx ↦ st.τ.history n₀ answer idx
    let v' : Fin 1 ⊕ Fin (2 * τ'.length) → M :=
      Sum.elim (fun _ ↦ n₀) fun idx ↦ τ'.history n₀ answer idx
    (cTermM.realize v' = firstBranchVal v' (Term.var (Sum.inl 0)) (collBranches ++ parBranches)) →
    ∀ (j : Fin m) (hj : vs[j.val].1 = vs[m].1),
      (∀ a : Fin (vs[m].1.val + 1),
        (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
          (vs[j.val].2 (a.cast (by rw [hj])))
          ((st.hargSub j (a.cast (by rw [hj]))).mono (Nat.le_of_lt j.isLt))).realize v =
        (compileSkTerm vs m (2 * st.τ.length) st.canonTerm (vs[m].2 a) (harg_m a)).realize v) →
      cTermM.realize v' = (st.canonTerm j).realize v := by
  intro τ' hlen_le liftT argTermM sameRoundIdx collBranch collBranches v v' hcTermM j hj ha_eq
  have hI1_old := (st.hinv M n₀ answer).1
  have hlift : ∀ t : L.Term (Fin 1 ⊕ Fin (2 * st.τ.length)), (liftT t).realize v' = t.realize v :=
    fun t => realize_liftOldTerm st.τ ps (fun _ => yTerm) hlen_le n₀ answer t
  rw [hcTermM]
  have hj_mem : j ∈ sameRoundIdx := by simp [sameRoundIdx, hj]
  have hguard_j : (collBranch j hj).1.Realize v' := by
    rw [realize_bigInf]
    intro φ hφ
    simp only [List.mem_map, List.mem_finRange, true_and] at hφ
    obtain ⟨a, rfl⟩ := hφ
    simp only [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel]
    have hsum_v : (Sum.elim v' (default : Fin 0 → M) ∘ Sum.inl) = v' := rfl
    rw [hsum_v, hlift, hlift]
    exact ha_eq a
  obtain ⟨p, hp_mem, hp_real, hval⟩ := firstBranchVal_mem_of_exists v' (Term.var (Sum.inl 0))
    collBranches parBranches
    ⟨collBranch j hj, List.mem_map.mpr ⟨⟨j, hj_mem⟩, List.mem_attach _ _, rfl⟩, hguard_j⟩
  rw [hval]
  simp only [collBranches, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp_mem
  obtain ⟨j₀, hj₀_mem, rfl⟩ := hp_mem
  have hj₀_r : vs[j₀.val].1 = vs[m].1 := by
    simpa [sameRoundIdx] using (List.mem_filter.mp hj₀_mem).2
  rw [hlift]
  refine hI1_old j₀ j (hj₀_r.trans hj.symm) fun a => ?_
  rw [realize_bigInf] at hp_real
  have heq0 := hp_real _ (List.mem_map.mpr ⟨a.cast (by rw [hj₀_r]), List.mem_finRange _, rfl⟩)
  simp only [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
    Term.realize_relabel] at heq0
  have hsum_v : (Sum.elim v' (default : Fin 0 → M) ∘ Sum.inl) = v' := rfl
  rw [hsum_v, hlift, hlift] at heq0
  have harg_l : compileSkTerm vs m (2 * st.τ.length) st.canonTerm
      (vs[j₀.val].2 ((a.cast (by rw [hj₀_r])).cast (by rw [hj₀_r])))
      ((st.hargSub j₀ _).mono (Nat.le_of_lt j₀.isLt)) =
    compileSkTerm vs m (2 * st.τ.length) st.canonTerm
      (vs[j₀.val].2 a) ((st.hargSub j₀ a).mono (Nat.le_of_lt j₀.isLt)) :=
    compileSkTerm_congr_term vs m (2 * st.τ.length) st.canonTerm (skNode_arg_eq rfl rfl) _ _
  have harg_r : compileSkTerm vs m (2 * st.τ.length) st.canonTerm
      (vs[j.val].2 ((a.cast (by rw [hj₀_r])).cast (by rw [hj])))
      ((st.hargSub j _).mono (Nat.le_of_lt j.isLt)) =
    compileSkTerm vs m (2 * st.τ.length) st.canonTerm
      (vs[j.val].2 (a.cast (by rw [hj₀_r.trans hj.symm])))
      ((st.hargSub j _).mono (Nat.le_of_lt j.isLt)) :=
    compileSkTerm_congr_term vs m (2 * st.τ.length) st.canonTerm (skNode_arg_eq rfl rfl) _ _
  rw [harg_l] at heq0
  have ha' := ha_eq (a.cast (by rw [hj₀_r]))
  rw [harg_r] at ha'
  exact heq0.trans ha'.symm

/-- Helper proving `(I2)` for the newly added index `m` in the non-collision case where a
parent-matching branch `parBranch b` fires. -/
private theorem stepExtractState_I2_noncoll {T : L.Theory} {k : ℕ}
    (vs : List (SkNode L k)) {m : ℕ} (hm : m < vs.length)
    (st : ExtractState L T k vs m (Nat.le_of_lt hm))
    (harg_m : ∀ a : Fin (vs[m].1.val + 1), SubtermsIn vs m (vs[m].2 a))
    (prefIdx : Fin vs[m].1.val → Fin m)
    (hprefIdx : ∀ s : Fin vs[m].1.val, vs[(prefIdx s).val] = skNodePrefix vs[m] s)
    {M : Type (max u v)} [L.Structure M] [Nonempty M] [M ⊨ T] (n₀ : M) (answer : ℕ → M) :
    let candList : List (Fin (st.τ.length + 1)) :=
      (List.finRange (st.τ.length + 1)).filter (fun p => decide (st.τ.depth p.val = vs[m].1.val))
    let ps : Fin candList.length → Fin (st.τ.length + 1) := fun b => candList[b.val]
    let yTerm : L.Term (Fin 1 ⊕ Fin (2 * st.τ.length)) :=
      compileSkTerm vs m (2 * st.τ.length) st.canonTerm
        (vs[m].2 (Fin.last vs[m].1.val)) (harg_m (Fin.last vs[m].1.val))
    let τ' := appendBatch st.τ ps (fun _ => yTerm)
    let hlen_le : 2 * st.τ.length ≤ 2 * τ'.length := by simp [τ', appendBatch]
    let liftT := liftOldTerm hlen_le
    let argTermM (a : Fin (vs[m].1.val + 1)) :=
      liftT (compileSkTerm vs m (2 * st.τ.length) st.canonTerm (vs[m].2 a) (harg_m a))
    let parBranch (b : Fin candList.length) :
        L.Formula (Fin 1 ⊕ Fin (2 * τ'.length)) × L.Term (Fin 1 ⊕ Fin (2 * τ'.length)) :=
      let eqs : List (L.Formula (Fin 1 ⊕ Fin (2 * τ'.length))) :=
        (List.finRange vs[m].1.val).flatMap fun s =>
          [(pathTerm τ' τ'.length (2 * s.val) (ps b).val).equal
              (argTermM ⟨s.val, by have := s.isLt; omega⟩),
           (pathTerm τ' τ'.length (2 * s.val + 1) (ps b).val).equal
              (liftT (st.canonTerm (prefIdx s)))]
      (bigInf eqs, Term.var (Sum.inr ⟨2 * (st.τ.length + b.val) + 1, by simp [τ', appendBatch]; omega⟩))
    let parBranches := (List.finRange candList.length).map parBranch
    let v' : Fin 1 ⊕ Fin (2 * τ'.length) → M :=
      Sum.elim (fun _ ↦ n₀) fun idx ↦ τ'.history n₀ answer idx
    ∃ br ∈ parBranches, br.1.Realize v' := by
  intro candList ps yTerm τ' hlen_le liftT argTermM parBranch parBranches v'
  obtain ⟨hI1_old, hI2_old⟩ := st.hinv M n₀ answer
  let v : Fin 1 ⊕ Fin (2 * st.τ.length) → M :=
    Sum.elim (fun _ ↦ n₀) fun idx ↦ st.τ.history n₀ answer idx
  have hlift : ∀ t : L.Term (Fin 1 ⊕ Fin (2 * st.τ.length)), (liftT t).realize v' = t.realize v :=
    fun t => realize_liftOldTerm st.τ ps (fun _ => yTerm) hlen_le n₀ answer t
  by_cases hr0 : vs[m].1.val = 0
  · have h0_mem : (⟨0, Nat.zero_lt_succ st.τ.length⟩ : Fin (st.τ.length + 1)) ∈ candList := by
      simp [candList, QuasiStrategy.depth_zero, hr0]
    obtain ⟨b0, hb0⟩ := List.getElem_of_mem h0_mem
    refine ⟨parBranch ⟨b0, hb0.1⟩, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩, ?_⟩
    rw [realize_bigInf]
    intro φ hφ
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hφ
    obtain ⟨s, _⟩ := hφ; exact absurd s.isLt (by omega)
  · have hr_pos : 0 < vs[m].1.val := Nat.pos_of_ne_zero hr0
    let s_last : Fin vs[m].1.val := ⟨vs[m].1.val - 1, by omega⟩
    let j_par : Fin m := prefIdx s_last
    have hj_par_eq : vs[j_par.val] = skNodePrefix vs[m] s_last := hprefIdx s_last
    obtain ⟨p_par, hp_le, hp_d, hp_path⟩ := hI2_old j_par
    have hj_par_r : vs[j_par.val].1.val = vs[m].1.val - 1 := by rw [hj_par_eq]; rfl
    have hp_dr : st.τ.depth p_par = vs[m].1.val := by omega
    have hp_mem : (⟨p_par, Nat.lt_succ_of_le hp_le⟩ : Fin (st.τ.length + 1)) ∈ candList := by
      simp [candList, hp_dr]
    obtain ⟨b0, hb0_lt, hb0_eq⟩ := List.getElem_of_mem hp_mem
    refine ⟨parBranch ⟨b0, hb0_lt⟩, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩, ?_⟩
    rw [realize_bigInf]
    intro φ hφ
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hφ
    have hps_eq : (ps ⟨b0, hb0_lt⟩).val = p_par := congrArg Fin.val hb0_eq
    have hps_le' : (ps ⟨b0, hb0_lt⟩).val ≤ τ'.length :=
      le_trans (Nat.lt_succ_iff.mp (ps ⟨b0, hb0_lt⟩).isLt) (by simp [τ', appendBatch])
    obtain ⟨s, rfl | rfl⟩ := hφ
    · simp only [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
        Term.realize_relabel]
      have hsum_v : (Sum.elim v' (default : Fin 0 → M) ∘ Sum.inl) = v' := rfl
      rw [hsum_v, realize_pathTerm τ' n₀ (τ'.history n₀ answer) τ'.length (2 * s.val) _ hps_le',
        hps_eq, appendBatch_path_le st.τ ps _ n₀ answer p_par hp_le, hlift]
      have hs_lt : s.val < vs[j_par.val].1.val + 1 := by have hs := s.isLt; omega
      rw [(hp_path ⟨s.val, hs_lt⟩).1]
      have harg_eq : vs[j_par.val].2 ⟨s.val, hs_lt⟩ =
          vs[m].2 ⟨s.val, by have := s.isLt; omega⟩ := by
        have h1 := skNode_arg_eq hj_par_eq (a := ⟨s.val, hs_lt⟩)
          (b := ⟨s.val, by dsimp [skNodePrefix, s_last]; have := s.isLt; omega⟩) rfl
        exact h1
      exact congrArg (Term.realize v) (compileSkTerm_congr_term vs m (2 * st.τ.length)
        st.canonTerm harg_eq _ _)
    · simp only [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
        Term.realize_relabel]
      have hsum_v : (Sum.elim v' (default : Fin 0 → M) ∘ Sum.inl) = v' := rfl
      rw [hsum_v, realize_pathTerm τ' n₀ (τ'.history n₀ answer) τ'.length (2 * s.val + 1) _ hps_le',
        hps_eq, appendBatch_path_le st.τ ps _ n₀ answer p_par hp_le, hlift]
      have hs_lt : s.val < vs[j_par.val].1.val + 1 := by have hs := s.isLt; omega
      obtain ⟨_, j', hj'_s, hj'_a, hj'_odd⟩ := hp_path ⟨s.val, hs_lt⟩
      rw [hj'_odd]
      have hps_r : vs[(prefIdx s).val].1 = vs[j'.val].1 := by
        ext; rw [hprefIdx s]; exact hj'_s.symm
      refine hI1_old j' (prefIdx s) hps_r.symm fun a => ?_
      have ha_s : a.val < s.val + 1 := lt_of_lt_of_eq a.isLt (congrArg (· + 1) hj'_s)
      have ha1 := hj'_a ⟨a.val, ha_s⟩
      have ha_eq1 : vs[j_par.val].2 ⟨a.val, by omega⟩ =
          vs[m].2 ⟨a.val, by have := s.isLt; omega⟩ :=
        skNode_arg_eq hj_par_eq (a := ⟨a.val, by omega⟩)
          (b := ⟨a.val, by dsimp [skNodePrefix, s_last]; have := s.isLt; omega⟩) rfl
      have ha_eq2 : vs[(prefIdx s).val].2 (a.cast (by rw [hps_r.symm])) =
          vs[m].2 ⟨a.val, by have := s.isLt; omega⟩ :=
        skNode_arg_eq (hprefIdx s) (a := a.cast (by rw [hps_r.symm]))
          (b := ⟨a.val, by dsimp [skNodePrefix]; omega⟩) rfl
      have hleft : (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
            (vs[j'.val].2 a) ((st.hargSub j' a).mono (Nat.le_of_lt j'.isLt))).realize v =
          (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
            (vs[j'.val].2 ⟨a.val, by omega⟩)
            ((st.hargSub j' _).mono (Nat.le_of_lt j'.isLt))).realize v :=
        congrArg (Term.realize v) (compileSkTerm_congr_term vs m (2 * st.τ.length)
          st.canonTerm (skNode_arg_eq rfl rfl) _ _)
      refine hleft.trans (ha1.trans ?_)
      exact congrArg (Term.realize v) (compileSkTerm_congr_term vs m (2 * st.τ.length)
        st.canonTerm (ha_eq1.trans ha_eq2.symm) _ _)

/-- **Single-Step Tree Extension (`stepExtractState`):** Given `st : ExtractState ... m`, appends
children for `vs[m]` under all existing depth-`vs[m].1` nodes of `st.τ` and synthesizes
`canonTerm m` via `ClosedUnderIfThenElse T`, preserving `(I1)` and `(I2)`. -/
theorem stepExtractState {T : L.Theory} (hite : ClosedUnderIfThenElse T) {k : ℕ}
    (vs : List (SkNode L k)) {m : ℕ} (hm : m < vs.length)
    (st : ExtractState L T k vs m (Nat.le_of_lt hm))
    (harg_m : ∀ a : Fin (vs[m].1.val + 1), SubtermsIn vs m (vs[m].2 a))
    (hpref_m : ∀ s : Fin vs[m].1.val, ∃ j_s : Fin m, vs[j_s.val] = skNodePrefix vs[m] s) :
    Nonempty (ExtractState L T k vs (m + 1) (Nat.succ_le_of_lt hm)) := by
  classical
  let candList : List (Fin (st.τ.length + 1)) :=
    (List.finRange (st.τ.length + 1)).filter (fun p => decide (st.τ.depth p.val = vs[m].1.val))
  let c : ℕ := candList.length
  let ps : Fin c → Fin (st.τ.length + 1) := fun b => candList[b.val]
  let yTerm : L.Term (Fin 1 ⊕ Fin (2 * st.τ.length)) :=
    compileSkTerm vs m (2 * st.τ.length) st.canonTerm
      (vs[m].2 (Fin.last vs[m].1.val)) (harg_m (Fin.last vs[m].1.val))
  let τ' : QuasiStrategy L := appendBatch st.τ ps (fun _ => yTerm)
  have hlen_le : 2 * st.τ.length ≤ 2 * τ'.length := by simp [τ', appendBatch]
  let liftT := liftOldTerm (L := L) hlen_le
  have hdepth' : ∀ i : Fin τ'.length, τ'.depth (τ'.parent i) < k := by
    intro i
    by_cases hi : i.val < st.τ.length
    · have hpar_eq : (τ'.parent i : ℕ) = (st.τ.parent ⟨i.val, hi⟩ : ℕ) := by
        simp [τ', appendBatch, hi]
      have hpar_le : (st.τ.parent ⟨i.val, hi⟩ : ℕ) ≤ st.τ.length := by
        have hp : (st.τ.parent ⟨i.val, hi⟩ : ℕ) < i.val + 1 := (st.τ.parent ⟨i.val, hi⟩).isLt
        omega
      rw [hpar_eq, appendBatch_depth_le st.τ ps _ _ hpar_le]
      exact st.hdepth ⟨i.val, hi⟩
    · have hb : i.val - st.τ.length < c := by
        have := i.isLt; simp only [τ', appendBatch] at this; omega
      have hpar_eq : (τ'.parent i : ℕ) = (ps ⟨i.val - st.τ.length, hb⟩ : ℕ) := by
        simp [τ', appendBatch, hi]
      rw [hpar_eq, appendBatch_depth_le st.τ ps _ _
        (Nat.lt_succ_iff.mp (ps ⟨i.val - st.τ.length, hb⟩).isLt)]
      have hmem : ps ⟨i.val - st.τ.length, hb⟩ ∈ candList := List.getElem_mem _
      have hdp : st.τ.depth (ps ⟨i.val - st.τ.length, hb⟩).val = vs[m].1.val := by
        simpa [candList] using (List.mem_filter.mp hmem).2
      rw [hdp]; exact vs[m].1.isLt
  let argTermM (a : Fin (vs[m].1.val + 1)) : L.Term (Fin 1 ⊕ Fin (2 * τ'.length)) :=
    liftT (compileSkTerm vs m (2 * st.τ.length) st.canonTerm (vs[m].2 a) (harg_m a))
  let sameRoundIdx : List (Fin m) :=
    (List.finRange m).filter (fun j => decide (vs[j.val].1 = vs[m].1))
  let collBranch (j : Fin m) (hj : vs[j.val].1 = vs[m].1) :
      L.Formula (Fin 1 ⊕ Fin (2 * τ'.length)) × L.Term (Fin 1 ⊕ Fin (2 * τ'.length)) :=
    let eqs : List (L.Formula (Fin 1 ⊕ Fin (2 * τ'.length))) :=
      (List.finRange (vs[m].1.val + 1)).map fun a =>
        (liftT (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
          (vs[j.val].2 (a.cast (by rw [hj])))
          ((st.hargSub j (a.cast (by rw [hj]))).mono (Nat.le_of_lt j.isLt)))).equal (argTermM a)
    (bigInf eqs, liftT (st.canonTerm j))
  let collBranches : List (L.Formula (Fin 1 ⊕ Fin (2 * τ'.length)) ×
      L.Term (Fin 1 ⊕ Fin (2 * τ'.length))) :=
    sameRoundIdx.attach.map fun ⟨j, hj⟩ =>
      collBranch j (by simpa [sameRoundIdx] using (List.mem_filter.mp hj).2)
  let prefIdx (s : Fin vs[m].1.val) : Fin m := Classical.choose (hpref_m s)
  have hprefIdx : ∀ s : Fin vs[m].1.val, vs[(prefIdx s).val] = skNodePrefix vs[m] s :=
    fun s => Classical.choose_spec (hpref_m s)
  let parBranch (b : Fin c) :
      L.Formula (Fin 1 ⊕ Fin (2 * τ'.length)) × L.Term (Fin 1 ⊕ Fin (2 * τ'.length)) :=
    let eqs : List (L.Formula (Fin 1 ⊕ Fin (2 * τ'.length))) :=
      (List.finRange vs[m].1.val).flatMap fun s =>
        [(pathTerm τ' τ'.length (2 * s.val) (ps b).val).equal
            (argTermM ⟨s.val, by have := s.isLt; omega⟩),
         (pathTerm τ' τ'.length (2 * s.val + 1) (ps b).val).equal
            (liftT (st.canonTerm (prefIdx s)))]
    (bigInf eqs, Term.var (Sum.inr ⟨2 * (st.τ.length + b.val) + 1, by simp [τ', appendBatch]; omega⟩))
  let parBranches : List (L.Formula (Fin 1 ⊕ Fin (2 * τ'.length)) ×
      L.Term (Fin 1 ⊕ Fin (2 * τ'.length))) :=
    (List.finRange c).map parBranch
  have hbranchesQF : ∀ p ∈ collBranches ++ parBranches, p.1.IsQF := by
    intro p hp
    rcases List.mem_append.mp hp with hc | hp'
    · simp only [collBranches, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      refine bigInf_isQF fun φ hφ => ?_
      simp only [List.mem_map] at hφ
      obtain ⟨a, _, rfl⟩ := hφ; exact isQF_equal _ _
    · simp only [parBranches, List.mem_map, List.mem_finRange, true_and] at hp'
      obtain ⟨b, rfl⟩ := hp'
      refine bigInf_isQF fun φ hφ => ?_
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hφ
      obtain ⟨s, rfl | rfl⟩ := hφ <;> exact isQF_equal _ _
  obtain ⟨cTermM, hcTermM⟩ :=
    iteListTerm_spec hite (collBranches ++ parBranches) hbranchesQF (Term.var (Sum.inl 0))
  let canonTerm' : (j : Fin (m + 1)) → L.Term (Fin 1 ⊕ Fin (2 * τ'.length)) :=
    fun j => if hj : j.val < m then liftT (st.canonTerm ⟨j.val, hj⟩) else cTermM
  have hargSub' : ∀ (j : Fin (m + 1)) (a : Fin (vs[j.val].1.val + 1)),
      SubtermsIn vs j.val (vs[j.val].2 a) := by
    intro j a
    by_cases hj : j.val < m
    · exact st.hargSub ⟨j.val, hj⟩ a
    · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      subst hjm; exact harg_m a
  refine ⟨⟨τ', hdepth', canonTerm', hargSub', fun M _ _ _ n₀ answer => ?_⟩⟩
  let v : Fin 1 ⊕ Fin (2 * st.τ.length) → M :=
    Sum.elim (fun _ ↦ n₀) fun idx ↦ st.τ.history n₀ answer idx
  let v' : Fin 1 ⊕ Fin (2 * τ'.length) → M :=
    Sum.elim (fun _ ↦ n₀) fun idx ↦ τ'.history n₀ answer idx
  have hlift : ∀ t : L.Term (Fin 1 ⊕ Fin (2 * st.τ.length)), (liftT t).realize v' = t.realize v :=
    fun t => realize_liftOldTerm st.τ ps (fun _ => yTerm) hlen_le n₀ answer t
  obtain ⟨hI1_old, hI2_old⟩ := st.hinv M n₀ answer
  have hcoll_hit :=
    stepExtractState_coll_hit vs hm st harg_m ps yTerm n₀ answer parBranches cTermM (hcTermM M v')
  have hcomp_ext : ∀ (t : (skolemLang L k).Term Empty) (ht : SubtermsIn vs m t),
      (compileSkTerm vs (m + 1) (2 * τ'.length) canonTerm' t (ht.mono (Nat.le_succ m))).realize v' =
      (compileSkTerm vs m (2 * st.τ.length) st.canonTerm t ht).realize v := by
    intro t ht
    have h1 := realize_compileSkTerm_ext vs m (m + 1) (2 * τ'.length) (Nat.le_succ m)
      (fun j => liftT (st.canonTerm j)) canonTerm' v'
      (fun j₁ j₂ _ _ heq => by
        by_cases hj2 : j₂.val < m
        · simp only [canonTerm', hj2, ↓reduceDIte, hlift]
          have hr_eq : vs[j₁.val].1 = vs[j₂.val].1 := congrArg Sigma.fst heq
          refine hI1_old j₁ ⟨j₂.val, hj2⟩ hr_eq fun a => ?_
          exact congrArg (Term.realize v) (compileSkTerm_congr_term vs m (2 * st.τ.length) st.canonTerm
            (skNode_arg_eq heq rfl) _ _)
        · have hj2_fin : j₂ = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (by dsimp only; have := j₂.isLt; omega)
          subst hj2_fin
          simp only [canonTerm', lt_irrefl, ↓reduceDIte, hlift]
          have hr_eq : vs[j₁.val].1 = vs[m].1 := congrArg Sigma.fst heq
          exact (hcoll_hit j₁ hr_eq fun a =>
            congrArg (Term.realize v) (compileSkTerm_congr_term vs m (2 * st.τ.length) st.canonTerm
              (skNode_arg_eq heq rfl) _ _)).symm)
      t ht
    rw [h1]
    change (compileSkTerm vs m (2 * τ'.length)
        (fun j => (st.canonTerm j).relabel (Sum.map id (Fin.castLE hlen_le))) t ht).realize v' = _
    rw [compileSkTerm_relabel vs m (2 * st.τ.length) (2 * τ'.length) hlen_le st.canonTerm t ht]
    exact hlift _
  have harg_eval_lt : ∀ (j : Fin m) (a : Fin (vs[j.val].1.val + 1)),
      (compileSkTerm vs (m + 1) (2 * τ'.length) canonTerm' (vs[j.val].2 a)
        ((hargSub' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ a).mono (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt)))).realize v' =
      (compileSkTerm vs m (2 * st.τ.length) st.canonTerm (vs[j.val].2 a)
        ((st.hargSub j a).mono (Nat.le_of_lt j.isLt))).realize v :=
    fun j a => hcomp_ext (vs[j.val].2 a) ((st.hargSub j a).mono (Nat.le_of_lt j.isLt))
  have harg_eval_m : ∀ (a : Fin (vs[m].1.val + 1)),
      (compileSkTerm vs (m + 1) (2 * τ'.length) canonTerm' (vs[m].2 a)
        ((hargSub' ⟨m, Nat.lt_succ_self m⟩ a).mono (Nat.le_of_lt (Nat.lt_succ_self m)))).realize v' =
      (compileSkTerm vs m (2 * st.τ.length) st.canonTerm (vs[m].2 a) (harg_m a)).realize v :=
    fun a => hcomp_ext (vs[m].2 a) (harg_m a)
  constructor
  · -- Verify `(I1)` for `j₁, j₂ : Fin (m + 1)`:
    intro j₁ j₂ hr hargs
    by_cases h1 : j₁.val < m
    · by_cases h2 : j₂.val < m
      · change (canonTerm' j₁).realize v' = (canonTerm' j₂).realize v'
        simp only [canonTerm', h1, h2, ↓reduceDIte, hlift]
        refine hI1_old ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ hr fun a => ?_
        have h' := hargs a
        have h1e := harg_eval_lt ⟨j₁.val, h1⟩ a
        have h2e := harg_eval_lt ⟨j₂.val, h2⟩ (a.cast (by rw [hr]))
        exact h1e.symm.trans (h'.trans h2e)
      · have h2_fin : j₂ = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp only; have := j₂.isLt; omega)
        subst h2_fin
        change (canonTerm' j₁).realize v' = (canonTerm' ⟨m, Nat.lt_succ_self m⟩).realize v'
        simp only [canonTerm', h1, lt_irrefl, ↓reduceDIte, hlift]
        refine (hcoll_hit ⟨j₁.val, h1⟩ hr fun a => ?_).symm
        let a' : Fin (vs[j₁.val].1.val + 1) := a.cast (by rw [hr])
        have h' := hargs a'
        have h1e := harg_eval_lt ⟨j₁.val, h1⟩ a'
        have h2e := harg_eval_m a
        have hcast_eq : compileSkTerm vs (m + 1) (2 * τ'.length) canonTerm'
            (vs[m].2 (a'.cast (by rw [hr])))
            ((hargSub' ⟨m, Nat.lt_succ_self m⟩ _).mono (Nat.le_of_lt (Nat.lt_succ_self m))) =
          compileSkTerm vs (m + 1) (2 * τ'.length) canonTerm'
            (vs[m].2 a)
            ((hargSub' ⟨m, Nat.lt_succ_self m⟩ a).mono (Nat.le_of_lt (Nat.lt_succ_self m))) :=
          compileSkTerm_congr_term vs (m + 1) (2 * τ'.length) canonTerm'
            (skNode_arg_eq rfl rfl) _ _
        exact h1e.symm.trans ((h'.trans (congrArg (Term.realize v') hcast_eq)).trans h2e)
    · by_cases h2 : j₂.val < m
      · have h1_fin : j₁ = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by dsimp only; have := j₁.isLt; omega)
        subst h1_fin
        change (canonTerm' ⟨m, Nat.lt_succ_self m⟩).realize v' = (canonTerm' j₂).realize v'
        simp only [canonTerm', h2, lt_irrefl, ↓reduceDIte, hlift]
        refine hcoll_hit ⟨j₂.val, h2⟩ hr.symm fun a => ?_
        have h' := hargs a
        have h1e := harg_eval_m a
        have h2e := harg_eval_lt ⟨j₂.val, h2⟩ (a.cast (by rw [hr]))
        have hcast_eq : compileSkTerm vs m (2 * st.τ.length) st.canonTerm
            (vs[j₂.val].2 (a.cast (by rw [hr.symm])))
            ((st.hargSub ⟨j₂.val, h2⟩ _).mono (Nat.le_of_lt h2)) =
          compileSkTerm vs m (2 * st.τ.length) st.canonTerm
            (vs[j₂.val].2 (a.cast (by rw [hr])))
            ((st.hargSub ⟨j₂.val, h2⟩ _).mono (Nat.le_of_lt h2)) :=
          compileSkTerm_congr_term vs m (2 * st.τ.length) st.canonTerm
            (skNode_arg_eq rfl rfl) _ _
        exact (congrArg (Term.realize v) hcast_eq).trans (h2e.symm.trans (h'.symm.trans h1e))
      · have : j₁ = j₂ := Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
        subst this; rfl
  · -- Verify `(I2)` for `j : Fin (m + 1)`:
    intro j
    by_cases hjm : j.val < m
    · obtain ⟨p, hple, hpd, hpp⟩ := hI2_old ⟨j.val, hjm⟩
      refine ⟨p, le_trans hple (by simp [τ', appendBatch]),
        (appendBatch_depth_le st.τ ps _ p hple).trans hpd, fun s => ?_⟩
      have harg_j := harg_eval_lt ⟨j.val, hjm⟩ s
      rw [appendBatch_path_le st.τ ps _ n₀ answer p hple]
      obtain ⟨heven, j', hs', ha', hodd⟩ := hpp s
      refine ⟨heven.trans harg_j.symm, ⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩, hs', fun a => ?_, ?_⟩
      · have ha_j' : a.val < vs[j'.val].1.val + 1 :=
          lt_of_lt_of_eq a.isLt (congrArg (· + 1) hs'.symm)
        have ha_j : a.val < vs[j.val].1.val + 1 := by have := a.isLt; have := s.isLt; omega
        have h1 := harg_eval_lt j' ⟨a.val, ha_j'⟩
        have h2 := harg_eval_lt ⟨j.val, hjm⟩ ⟨a.val, ha_j⟩
        exact h1.trans ((ha' a).trans h2.symm)
      · change st.τ.path n₀ (st.τ.history n₀ answer) p (2 * s.val + 1) =
          (canonTerm' ⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩).realize v'
        simp only [canonTerm', j'.isLt, ↓reduceDIte, hlift]
        exact hodd
    · have hj_fin : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      subst hj_fin
      by_cases hcoll : ∃ p ∈ collBranches, p.1.Realize v'
      · obtain ⟨br, hbr_mem, hbr_real, _⟩ :=
          firstBranchVal_mem_of_exists v' (Term.var (Sum.inl 0)) collBranches parBranches hcoll
        simp only [collBranches, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hbr_mem
        obtain ⟨j₀, hj₀_mem, rfl⟩ := hbr_mem
        have hj₀_r : vs[j₀.val].1 = vs[m].1 := by
          simpa [sameRoundIdx] using (List.mem_filter.mp hj₀_mem).2
        have hargs_eq : ∀ a : Fin (vs[m].1.val + 1),
            (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
              (vs[j₀.val].2 (a.cast (by rw [hj₀_r])))
              ((st.hargSub j₀ _).mono (Nat.le_of_lt j₀.isLt))).realize v =
            (compileSkTerm vs m (2 * st.τ.length) st.canonTerm (vs[m].2 a) (harg_m a)).realize v := by
          intro a
          rw [realize_bigInf] at hbr_real
          have heq0 := hbr_real _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)
          simp only [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
            Term.realize_relabel] at heq0
          have hsum_v : (Sum.elim v' (default : Fin 0 → M) ∘ Sum.inl) = v' := rfl
          rwa [hsum_v, hlift, hlift] at heq0
        obtain ⟨p, hple, hpd, hpp⟩ := hI2_old j₀
        refine ⟨p, le_trans hple (by simp [τ', appendBatch]),
          (appendBatch_depth_le st.τ ps _ p hple).trans (hpd.trans (by rw [hj₀_r])), fun s => ?_⟩
        rw [appendBatch_path_le st.τ ps _ n₀ answer p hple]
        obtain ⟨heven, j', hs', ha', hodd⟩ := hpp (s.cast (by rw [hj₀_r]))
        refine ⟨heven.trans ((hargs_eq s).trans (harg_eval_m s).symm),
          ⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩, hs', fun a => ?_, ?_⟩
        · have ha_lt : a.val < vs[m].1.val + 1 := by
            have ha : a.val < s.val + 1 := a.isLt
            have hs : s.val < vs[m].1.val + 1 := s.isLt; omega
          have ha_j' : a.val < vs[j'.val].1.val + 1 :=
            lt_of_lt_of_eq a.isLt (congrArg (· + 1) hs'.symm)
          have h1 := harg_eval_lt j' ⟨a.val, ha_j'⟩
          have h2 := harg_eval_m ⟨a.val, ha_lt⟩
          have h3 : (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
                (vs[j₀.val].2 ⟨a.val, by rw [hj₀_r]; exact ha_lt⟩)
                ((st.hargSub j₀ _).mono (Nat.le_of_lt j₀.isLt))).realize v =
              (compileSkTerm vs m (2 * st.τ.length) st.canonTerm
                (vs[j₀.val].2 ((⟨a.val, ha_lt⟩ : Fin (vs[m].1.val + 1)).cast (by rw [hj₀_r])))
                ((st.hargSub j₀ _).mono (Nat.le_of_lt j₀.isLt))).realize v :=
            congrArg (Term.realize v) (compileSkTerm_congr_term vs m (2 * st.τ.length) st.canonTerm
              (skNode_arg_eq rfl rfl) _ _)
          exact h1.trans ((ha' a).trans (h3.trans ((hargs_eq ⟨a.val, ha_lt⟩).trans h2.symm)))
        · change st.τ.path n₀ (st.τ.history n₀ answer) p (2 * s.val + 1) =
            (canonTerm' ⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩).realize v'
          simp only [canonTerm', j'.isLt, ↓reduceDIte, hlift]
          exact hodd
      · push Not at hcoll
        have hex_par : ∃ br ∈ parBranches, br.1.Realize v' :=
          stepExtractState_I2_noncoll vs hm st harg_m prefIdx hprefIdx n₀ answer
        obtain ⟨br, hbr_mem, hbr_real, hbr_val⟩ :=
          firstBranchVal_mem_of_exists v' (Term.var (Sum.inl 0)) parBranches [] hex_par
        simp only [parBranches, List.mem_map, List.mem_finRange, true_and] at hbr_mem
        obtain ⟨b, rfl⟩ := hbr_mem
        have hb_lt' : st.τ.length + b.val < τ'.length := by simp [τ', appendBatch]
        have hc_val : cTermM.realize v' = answer (st.τ.length + b.val) := by
          rw [hcTermM M v', firstBranchVal_append_of_false v' _ collBranches parBranches hcoll]
          have h1 : firstBranchVal v' (Term.var (Sum.inl 0)) (parBranches ++ []) =
              (parBranch b).2.realize v' := hbr_val
          simp only [List.append_nil] at h1
          rw [h1]
          simp only [parBranch, Term.realize_var, Sum.elim_inr, v']
          exact τ'.history_odd n₀ answer ⟨st.τ.length + b.val, hb_lt'⟩
        have hps_d : st.τ.depth (ps b).val = vs[m].1.val := by
          have hmem : ps b ∈ candList := List.getElem_mem _
          simpa [candList] using (List.mem_filter.mp hmem).2
        let p_new : ℕ := st.τ.length + b.val + 1
        have hp_new_le : p_new ≤ τ'.length := hb_lt'
        have hp_new_d : τ'.depth p_new = vs[m].1.val + 1 := by
          rw [appendBatch_depth_new st.τ ps _ b, hps_d]
        let newIdx : Fin τ'.length := ⟨st.τ.length + b.val, hb_lt'⟩
        have hnew_par : (τ'.parent newIdx : ℕ) = (ps b).val := by simp [newIdx, τ', appendBatch]
        have hnew_par_d : τ'.depth (τ'.parent newIdx) = vs[m].1.val := by
          rw [hnew_par, appendBatch_depth_le st.τ ps _ _ (Nat.lt_succ_iff.mp (ps b).isLt), hps_d]
        refine ⟨p_new, hp_new_le, hp_new_d, fun s => ?_⟩
        by_cases hs_last : s.val = vs[m].1.val
        · have hs_eq : s = Fin.last vs[m].1.val := Fin.ext hs_last
          subst hs_eq
          refine ⟨?_, ⟨m, Nat.lt_succ_self m⟩, rfl, fun a => rfl, ?_⟩
          · have hev := τ'.path_succ_even n₀ (τ'.history n₀ answer) newIdx
            rw [hnew_par_d] at hev
            simp only [Fin.val_last]
            rw [hev, appendBatch_history_new_even st.τ ps _ n₀ answer b,
              harg_eval_m (Fin.last vs[m].1.val)]
          · have hodd := τ'.path_succ_odd n₀ (τ'.history n₀ answer) newIdx
            rw [hnew_par_d] at hodd
            simp only [Fin.val_last]
            rw [hodd, τ'.history_odd n₀ answer newIdx]
            change answer (st.τ.length + b.val) = (canonTerm' ⟨m, Nat.lt_succ_self m⟩).realize v'
            simp only [canonTerm', lt_irrefl, ↓reduceDIte, hc_val]
        · have hs_lt : s.val < vs[m].1.val := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) hs_last
          let sFin : Fin vs[m].1.val := ⟨s.val, hs_lt⟩
          rw [realize_bigInf] at hbr_real
          have hlt_even : 2 * s.val < 2 * τ'.depth (τ'.parent newIdx) := by omega
          have hlt_odd : 2 * s.val + 1 < 2 * τ'.depth (τ'.parent newIdx) := by omega
          have hpe := (τ'.path_succ_lt n₀ (τ'.history n₀ answer) newIdx hlt_even).trans (by rw [hnew_par])
          have hpo := (τ'.path_succ_lt n₀ (τ'.history n₀ answer) newIdx hlt_odd).trans (by rw [hnew_par])
          have hmem_e : (pathTerm τ' τ'.length (2 * sFin.val) (ps b).val).equal
              (argTermM ⟨sFin.val, by omega⟩) ∈
            (List.finRange vs[m].1.val).flatMap fun s' =>
              [(pathTerm τ' τ'.length (2 * s'.val) (ps b).val).equal
                  (argTermM ⟨s'.val, by have := s'.isLt; omega⟩),
               (pathTerm τ' τ'.length (2 * s'.val + 1) (ps b).val).equal
                  (liftT (st.canonTerm (prefIdx s')))] :=
            List.mem_flatMap.mpr ⟨sFin, List.mem_finRange sFin, List.mem_cons_self⟩
          have hmem_o : (pathTerm τ' τ'.length (2 * sFin.val + 1) (ps b).val).equal
              (liftT (st.canonTerm (prefIdx sFin))) ∈
            (List.finRange vs[m].1.val).flatMap fun s' =>
              [(pathTerm τ' τ'.length (2 * s'.val) (ps b).val).equal
                  (argTermM ⟨s'.val, by have := s'.isLt; omega⟩),
               (pathTerm τ' τ'.length (2 * s'.val + 1) (ps b).val).equal
                  (liftT (st.canonTerm (prefIdx s')))] :=
            List.mem_flatMap.mpr ⟨sFin, List.mem_finRange sFin,
              List.mem_cons_of_mem _ List.mem_cons_self⟩
          have heq_e := hbr_real _ hmem_e
          have heq_o := hbr_real _ hmem_o
          simp only [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
            Term.realize_relabel] at heq_e heq_o
          have hsum_v : (Sum.elim v' (default : Fin 0 → M) ∘ Sum.inl) = v' := rfl
          have hps_le' : (ps b).val ≤ τ'.length :=
            le_trans (Nat.lt_succ_iff.mp (ps b).isLt) (by simp [τ', appendBatch])
          rw [hsum_v, realize_pathTerm τ' n₀ (τ'.history n₀ answer) τ'.length (2 * s.val) _ hps_le',
            hlift] at heq_e
          rw [hsum_v, realize_pathTerm τ' n₀ (τ'.history n₀ answer) τ'.length (2 * s.val + 1) _ hps_le',
            hlift] at heq_o
          refine ⟨hpe.trans (heq_e.trans (harg_eval_m s).symm),
            ⟨(prefIdx sFin).val, Nat.lt_succ_of_lt (prefIdx sFin).isLt⟩,
            by rw [hprefIdx sFin]; rfl, fun a => ?_, ?_⟩
          · have ha_p : a.val < vs[(prefIdx sFin).val].1.val + 1 := by
              have : vs[(prefIdx sFin).val].1.val = s.val := by rw [hprefIdx sFin]; rfl
              have := a.isLt; omega
            have ha_m : a.val < vs[m].1.val + 1 := by have := a.isLt; omega
            have h1 := harg_eval_lt (prefIdx sFin) ⟨a.val, ha_p⟩
            have h2 := harg_eval_m ⟨a.val, ha_m⟩
            have ha_eq : vs[(prefIdx sFin).val].2 ⟨a.val, ha_p⟩ = vs[m].2 ⟨a.val, ha_m⟩ :=
              skNode_arg_eq (hprefIdx sFin) (a := ⟨a.val, ha_p⟩)
                (b := ⟨a.val, by dsimp [skNodePrefix, sFin]; have := a.isLt; omega⟩) rfl
            exact h1.trans ((congrArg (Term.realize v) (compileSkTerm_congr_term vs m (2 * st.τ.length)
              st.canonTerm ha_eq _ _)).trans h2.symm)
          · change τ'.path n₀ (τ'.history n₀ answer) p_new (2 * s.val + 1) =
              (canonTerm' ⟨(prefIdx sFin).val, Nat.lt_succ_of_lt (prefIdx sFin).isLt⟩).realize v'
            simp only [canonTerm', (prefIdx sFin).isLt, ↓reduceDIte, hlift]
            exact hpo.trans heq_o

/-- **Unbounded Tree-Exploration Extraction (`unbounded_game_witnessing`):** For any universal
theory `T` closed under if-then-else and any quantifier-free `ψ`, `T ⊨ unboundedSentence ψ`
implies the existence of a finite unbounded universal winning `QuasiStrategy`. -/
theorem unbounded_game_witnessing {T : L.Theory} [T.IsUniversal]
    (hite : ClosedUnderIfThenElse T) {k : ℕ}
    {ψ : L.BoundedFormula (Fin 1) (2 * k)} (hψ : ψ.IsQF)
    (hent : TheoryEntails T (unboundedSentence ψ)) :
    ∃ τ : QuasiStrategy L, IsUnboundedWinning T ψ τ := by
  classical
  -- Handle `k = 0` directly with the empty `QuasiStrategy` (root node `0` wins):
  cases k with
  | zero =>
    refine ⟨{ length := 0, move := fun i => Fin.elim0 i, parent := fun i => Fin.elim0 i },
      fun i => Fin.elim0 i, fun M _ _ _ n₀ answer => ⟨0, le_refl 0, QuasiStrategy.depth_zero _, ?_⟩⟩
    have hsat := (realize_unboundedSentence ψ).mp (hent M) n₀
    simp only [unboundedPrefix] at hsat
    rw [BoundedFormula.realize_castLE_of_eq (by omega)] at hsat
    convert hsat using 1; funext e; exact Fin.elim0 e
  | succ k' =>
    obtain ⟨F, hF⟩ := compactness_extracts_finite_tuples hψ hent
    -- Collect all `SkNode`s from every `ts ∈ F` via `skFnApp (Fin.last k') ts`:
    let rawNodes : List (SkNode L (k' + 1)) :=
      F.toList.flatMap fun ts => skTermNodes (skFnApp (Fin.last k') ts)
    let vs : List (SkNode L (k' + 1)) :=
      rawNodes.mergeSort (fun a b => decide (skNodeSize a ≤ skNodeSize b))
    have hmem_vs_iff : ∀ v : SkNode L (k' + 1), v ∈ vs ↔ v ∈ rawNodes :=
      fun v => List.mem_mergeSort
    have hsorted : vs.Pairwise (fun a b => skNodeSize a ≤ skNodeSize b) := by
      have hp := List.pairwise_mergeSort (le := fun a b : SkNode L (k' + 1) =>
        decide (skNodeSize a ≤ skNodeSize b))
        (by
          intro a b c hab hbc
          have h1 : skNodeSize a ≤ skNodeSize b := of_decide_eq_true hab
          have h2 : skNodeSize b ≤ skNodeSize c := of_decide_eq_true hbc
          exact decide_eq_true (le_trans h1 h2))
        (by
          intro a b
          rcases Nat.le_total (skNodeSize a) (skNodeSize b) with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
        rawNodes
      exact hp.imp fun h => of_decide_eq_true h
    -- Size-strictly-smaller member of `rawNodes` appears at some index `< m` whenever `m < vs.length`
    -- and `skNodeSize w < skNodeSize vs[m]`:
    have hlt_idx : ∀ {m : ℕ} (hm : m < vs.length) {w : SkNode L (k' + 1)},
        w ∈ rawNodes → skNodeSize w < skNodeSize vs[m] →
        ∃ j : Fin vs.length, j.val < m ∧ vs[j] = w := by
      intro m hm w hw hsz
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem ((hmem_vs_iff w).mpr hw)
      refine ⟨⟨j, hj_lt⟩, ?_, hj_eq⟩
      by_contra hge
      have hmj : m ≤ j := Nat.not_lt.mp hge
      rcases Nat.eq_or_lt_of_le hmj with rfl | hmlt
      · rw [hj_eq] at hsz; omega
      · have hle := (List.pairwise_iff_getElem.mp hsorted) m j hm hj_lt hmlt
        rw [hj_eq] at hle; omega
    -- Closure of `rawNodes` under argument subterms and prefixes:
    have hraw_closed : ∀ v ∈ rawNodes,
        (∀ (a : Fin (v.1.val + 1)) (w : SkNode L (k' + 1)),
          w ∈ skTermNodes (v.2 a) → w ∈ rawNodes) ∧
        (∀ s : Fin v.1.val, skNodePrefix v s ∈ rawNodes) := by
      intro v hv
      simp only [rawNodes, List.mem_flatMap] at hv
      obtain ⟨ts, hts, hvm⟩ := hv
      obtain ⟨h1, h2⟩ := skTermNodes_closed (skFnApp (Fin.last k') ts) v hvm
      exact ⟨fun a w hw => List.mem_flatMap.mpr ⟨ts, hts, h1 a w hw⟩,
        fun s => List.mem_flatMap.mpr ⟨ts, hts, h2 s⟩⟩
    -- Build `ExtractState` from `m = 0` up to `m = vs.length`:
    have hbuild : ∀ (m : ℕ) (hm : m ≤ vs.length), Nonempty (ExtractState L T (k' + 1) vs m hm) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨initExtractState T (k' + 1) vs⟩
      | succ m ih =>
        intro hm
        obtain ⟨st⟩ := ih (Nat.le_of_succ_le hm)
        have hm_lt : m < vs.length := by omega
        have hvm_raw : vs[m] ∈ rawNodes := (hmem_vs_iff _).mp (List.getElem_mem hm_lt)
        obtain ⟨harg_raw, hpref_raw⟩ := hraw_closed vs[m] hvm_raw
        refine stepExtractState hite vs hm_lt st ?_ ?_
        · intro a
          refine subtermsIn_of_skTermNodes vs m (vs[m].2 a) fun w hw => ?_
          exact hlt_idx hm_lt (harg_raw a w hw)
            (lt_of_le_of_lt (skNodeSize_le_of_mem_skTermNodes hw) (skTermSize_arg_lt vs[m] a))
        · intro s
          obtain ⟨j, hj_lt, hj_eq⟩ :=
            hlt_idx hm_lt (hpref_raw s) (skNodeSize_prefix_lt vs[m] s)
          exact ⟨⟨j.val, hj_lt⟩, hj_eq⟩
    obtain ⟨st⟩ := hbuild vs.length (le_refl vs.length)
    refine ⟨st.τ, st.hdepth, fun M instL _ hMT n₀ answer => ?_⟩
    set h := st.τ.history n₀ answer
    set v : Fin 1 ⊕ Fin (2 * st.τ.length) → M := Sum.elim (fun _ ↦ n₀) fun idx ↦ h idx
    obtain ⟨hI1, hI2⟩ := st.hinv M n₀ answer
    -- Define the Skolem `L'`-expansion `instSk` on `M` via `(I1)`:
    let evalArg (j : Fin vs.length) (a : Fin (vs[j.val].1.val + 1)) : M :=
      (compileSkTerm vs vs.length (2 * st.τ.length) st.canonTerm (vs[j.val].2 a)
        ((st.hargSub j a).mono (Nat.le_of_lt j.isLt))).realize v
    let instSk : (skolemLang L (k' + 1)).Structure M :=
      { funMap := fun {n} f xs =>
          match n, f with
          | 0, Sum.inl f0 => @Structure.funMap L M instL 0 f0 xs
          | 0, Sum.inr PUnit.unit => n₀
          | n + 1, Sum.inl fn => @Structure.funMap L M instL (n + 1) fn xs
          | n + 1, Sum.inr ⟨hn⟩ =>
            if hex : ∃ (j : Fin vs.length) (hr : vs[j.val].1 = ⟨n, hn⟩),
                ∀ a : Fin (n + 1), evalArg j (a.cast (by rw [hr])) = xs a then
              (st.canonTerm (Classical.choose hex)).realize v
            else n₀
        RelMap := fun {n} r xs => @Structure.RelMap L M instL n r xs }
    have hexp : @LHom.IsExpansionOn L (skolemLang L (k' + 1)) (skolemLHom L (k' + 1)) M instL instSk :=
      ⟨fun {n} f xs => by cases n <;> rfl, fun _ _ => rfl⟩
    have hreduct_eq : @skolemReductStruct L (k' + 1) M instSk = instL := by
      cases instL
      simp only [skolemReductStruct, LHom.reduct, skolemLHom]
      congr 1
      funext n f xs
      cases n <;> rfl
    have hc0_eq : (@Term.realize (skolemLang L (k' + 1)) M instSk Empty default (skC0 L (k' + 1))) =
        v (Sum.inl 0) := rfl
    -- Prove by strong induction on `j : Fin vs.length` that `evalArg` and `canonTerm` match `instSk`:
    have hmatch_all : ∀ (j : Fin vs.length),
        (∀ a : Fin (vs[j.val].1.val + 1),
          @Term.realize (skolemLang L (k' + 1)) M instSk Empty default (vs[j.val].2 a) = evalArg j a) ∧
        (st.canonTerm j).realize v =
          @Structure.funMap (skolemLang L (k' + 1)) M instSk (vs[j.val].1.val + 1)
            (Sum.inr ⟨vs[j.val].1.isLt⟩)
            (fun a => @Term.realize (skolemLang L (k' + 1)) M instSk Empty default (vs[j.val].2 a)) := by
      intro ⟨j, hj⟩
      induction j using Nat.strong_induction_on with
      | h j ih =>
        have hargs_match : ∀ a : Fin (vs[j].1.val + 1),
            @Term.realize (skolemLang L (k' + 1)) M instSk Empty default (vs[j].2 a) =
              evalArg ⟨j, hj⟩ a := by
          intro a
          have h1 := @realize_compileSkTerm_eq_skolem L (k' + 1) vs j (2 * st.τ.length)
            (fun idx => st.canonTerm ⟨idx.val, lt_trans idx.isLt hj⟩) M instL instSk hexp v hc0_eq
            (fun idx hidx => (ih idx.val idx.isLt (lt_trans idx.isLt hj)).2)
            (vs[j].2 a) (st.hargSub ⟨j, hj⟩ a)
          have h2 := realize_compileSkTerm_ext vs j vs.length (2 * st.τ.length) (Nat.le_of_lt hj)
            (fun idx => st.canonTerm ⟨idx.val, lt_trans idx.isLt hj⟩) st.canonTerm v
            (fun j₁ j₂ h1 _ heq => by
              have hr_eq : vs[j₁.val].1 = vs[j₂.val].1 := congrArg Sigma.fst heq
              refine hI1 ⟨j₁.val, h1⟩ j₂ hr_eq fun b => ?_
              exact congrArg (Term.realize v) (compileSkTerm_congr_term vs vs.length (2 * st.τ.length)
                st.canonTerm (skNode_arg_eq heq rfl) _ _))
            (vs[j].2 a) (st.hargSub ⟨j, hj⟩ a)
          exact (h1.symm.trans h2.symm)
        refine ⟨hargs_match, ?_⟩
        dsimp only [instSk]
        have hex : ∃ (j' : Fin vs.length) (hr : vs[j'.val].1 = vs[j].1),
            ∀ a : Fin (vs[j].1.val + 1),
              evalArg j' (a.cast (by rw [hr])) =
                @Term.realize (skolemLang L (k' + 1)) M instSk Empty default (vs[j].2 a) :=
          ⟨⟨j, hj⟩, rfl, fun a => (hargs_match a).symm⟩
        have hfun_inst : @Structure.funMap (skolemLang L (k' + 1)) M instSk (vs[j].1.val + 1)
            (Sum.inr ⟨vs[j].1.isLt⟩)
            (fun a => @Term.realize (skolemLang L (k' + 1)) M instSk Empty default (vs[j].2 a)) =
            (st.canonTerm (Classical.choose hex)).realize v := by
          change (if h : ∃ (j' : Fin vs.length) (hr : vs[j'.val].1 = vs[j].1),
              ∀ a : Fin (vs[j].1.val + 1),
                evalArg j' (a.cast (by rw [hr])) =
                  @Term.realize (skolemLang L (k' + 1)) M instSk Empty default (vs[j].2 a)
              then (st.canonTerm (Classical.choose h)).realize v else n₀) = _
          simp only [hex, ↓reduceDIte]
        rw [hfun_inst]
        have hspec := Classical.choose_spec hex
        obtain ⟨hr_c, hargs_c⟩ := hspec
        refine hI1 ⟨j, hj⟩ (Classical.choose hex) hr_c.symm fun a => ?_
        exact (hargs_match a).symm.trans (hargs_c a).symm
    -- Apply compactness `hF` to `(M, instSk)`:
    have hMT_red : @Theory.Model L M (@skolemReductStruct L (k' + 1) M instSk) T := by
      rwa [hreduct_eq]
    obtain ⟨ts, hts_F, hts_sat⟩ := @hF M instSk _ hMT_red
    -- The top node `v_top := ⟨Fin.last k', ts⟩` is in `rawNodes`, hence in `vs`:
    have htop_mem : (⟨Fin.last k', ts⟩ : SkNode L (k' + 1)) ∈ rawNodes := by
      refine List.mem_flatMap.mpr ⟨ts, Finset.mem_toList.mpr hts_F, ?_⟩
      apply List.mem_append_left
      simp only [List.mem_map, List.mem_finRange, true_and]
      refine ⟨Fin.last k', ?_⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext a; rfl
    obtain ⟨j_top, hj_top_lt, hj_top_eq⟩ := List.getElem_of_mem ((hmem_vs_iff _).mpr htop_mem)
    obtain ⟨p, hple, hpd, hpp⟩ := hI2 ⟨j_top, hj_top_lt⟩
    refine ⟨p, hple, hpd.trans (by rw [hj_top_eq]; rfl), ?_⟩
    rw [hreduct_eq] at hts_sat
    have hvec_eq : (fun e : Fin (2 * (k' + 1)) =>
        @Term.realize (skolemLang L (k' + 1)) M instSk Empty default (skolemEvalTuple ts e)) =
        (fun e : Fin (2 * (k' + 1)) => st.τ.path n₀ h p e.val) := by
      funext e
      symm
      change st.τ.path n₀ h p e.val =
        @Term.realize (skolemLang L (k' + 1)) M instSk Empty default
          (if hpar : e.val % 2 = 0 then ts ⟨e.val / 2, by have := e.isLt; omega⟩
           else skFnApp ⟨e.val / 2, by have := e.isLt; omega⟩
             (fun j => ts ⟨j.val, by have := e.isLt; have := j.isLt; omega⟩))
      have hj_top_r : vs[j_top].1.val = k' := by rw [hj_top_eq]; rfl
      split_ifs with hpar
      · let s : Fin (vs[j_top].1.val + 1) := ⟨e.val / 2, by have := e.isLt; omega⟩
        have he_eq : e.val = 2 * s.val := by dsimp only [s]; omega
        have hpe : st.τ.path n₀ h p e.val = st.τ.path n₀ h p (2 * s.val) :=
          congrArg (st.τ.path n₀ h p) he_eq
        rw [hpe, (hpp s).1]
        have harg_m : @Term.realize (skolemLang L (k' + 1)) M instSk Empty default
            (vs[j_top].2 s) =
          (compileSkTerm vs vs.length (2 * st.τ.length) st.canonTerm (vs[j_top].2 s)
            ((st.hargSub ⟨j_top, hj_top_lt⟩ s).mono (Nat.le_of_lt hj_top_lt))).realize v :=
          (hmatch_all ⟨j_top, hj_top_lt⟩).1 s
        rw [← harg_m]
        exact congrArg (@Term.realize (skolemLang L (k' + 1)) M instSk Empty default)
          (skNode_arg_eq hj_top_eq rfl)
      · let s : Fin (vs[j_top].1.val + 1) := ⟨e.val / 2, by have := e.isLt; omega⟩
        have he_eq : e.val = 2 * s.val + 1 := by dsimp only [s]; omega
        have hpe : st.τ.path n₀ h p e.val = st.τ.path n₀ h p (2 * s.val + 1) :=
          congrArg (st.τ.path n₀ h p) he_eq
        rw [hpe]
        obtain ⟨_, j', hj'_s, hj'_a, hj'_odd⟩ := hpp s
        rw [hj'_odd, (hmatch_all j').2]
        simp only [skFnApp, Term.realize_func]
        have hs_eq : vs[j'.val].1 = ⟨e.val / 2, by have := e.isLt; omega⟩ := Fin.ext hj'_s
        have hargs_j' : ∀ a : Fin (s.val + 1),
            @Term.realize (skolemLang L (k' + 1)) M instSk Empty default
              (vs[j'.val].2 ⟨a.val, by have := a.isLt; omega⟩) =
            @Term.realize (skolemLang L (k' + 1)) M instSk Empty default
              (ts ⟨a.val, by have := a.isLt; have := e.isLt; omega⟩) := by
          intro a
          have ha_j' : a.val < vs[j'.val].1.val + 1 := by have := a.isLt; omega
          have ha_top : a.val < vs[j_top].1.val + 1 := by have := a.isLt; have := s.isLt; omega
          have hm1 : @Term.realize (skolemLang L (k' + 1)) M instSk Empty default
              (vs[j'.val].2 ⟨a.val, ha_j'⟩) =
            (compileSkTerm vs vs.length (2 * st.τ.length) st.canonTerm
              (vs[j'.val].2 ⟨a.val, ha_j'⟩)
              ((st.hargSub j' _).mono (Nat.le_of_lt j'.isLt))).realize v :=
            (hmatch_all j').1 ⟨a.val, ha_j'⟩
          have hm2 : @Term.realize (skolemLang L (k' + 1)) M instSk Empty default
              (vs[j_top].2 ⟨a.val, ha_top⟩) =
            (compileSkTerm vs vs.length (2 * st.τ.length) st.canonTerm
              (vs[j_top].2 ⟨a.val, ha_top⟩)
              ((st.hargSub ⟨j_top, hj_top_lt⟩ _).mono (Nat.le_of_lt hj_top_lt))).realize v :=
            (hmatch_all ⟨j_top, hj_top_lt⟩).1 ⟨a.val, ha_top⟩
          exact hm1.trans ((hj'_a a).trans (hm2.symm.trans
            (congrArg (@Term.realize (skolemLang L (k' + 1)) M instSk Empty default)
              (skNode_arg_eq hj_top_eq rfl))))
        have hfun_eq : ∀ {r₁ r₂ : Fin (k' + 1)} (hr : r₁ = r₂)
            (g₁ : Fin (r₁.val + 1) → M) (g₂ : Fin (r₂.val + 1) → M),
            (∀ (a : Fin (r₁.val + 1)) (b : Fin (r₂.val + 1)), a.val = b.val → g₁ a = g₂ b) →
            @Structure.funMap (skolemLang L (k' + 1)) M instSk (r₁.val + 1) (Sum.inr ⟨r₁.isLt⟩) g₁ =
            @Structure.funMap (skolemLang L (k' + 1)) M instSk (r₂.val + 1) (Sum.inr ⟨r₂.isLt⟩) g₂ := by
          intro r₁ r₂ hr g₁ g₂ hg; subst hr; congr 1; funext a; exact hg a a rfl
        refine hfun_eq hs_eq _ _ fun a b hab => ?_
        have ha_s : a.val < s.val + 1 := by have := a.isLt; omega
        have h1 := hargs_j' ⟨a.val, ha_s⟩
        have harg_l : vs[j'.val].2 a = vs[j'.val].2 ⟨a.val, by omega⟩ :=
          congrArg (vs[j'.val].2) (Fin.ext rfl)
        have harg_r : ts ⟨a.val, by have := e.isLt; omega⟩ =
            ts ⟨b.val, by have := b.isLt; have := e.isLt; omega⟩ :=
          congrArg ts (Fin.ext hab)
        rw [harg_l, h1, harg_r]
    rw [hvec_eq] at hts_sat
    exact hts_sat

end UnboundedHerbrand

/-! ## Section 5: Main Theorem, Proof-System Bridge, Precondition Sharpness, & `k = 1` KPT -/

section MainTheoremAndSharpness

variable {L : Language.{u, v}}

/-- **Game-Theoretic Witnessing Theorem (`Li–Oliveira` *STOC '23*, Theorem 1.6 / 3.1):**
Let `T` be a universal theory over an arbitrary language `L`, closed under if-then-else, with a
quantifier-free bounding predicate `le` and constant `zero` satisfying `T ⊨ ∀ z, le(0, z)`.
For every `k : ℕ` and every `k`-round bounded alternating formula `φ` with quantifier-free matrix,
`T ⊨ ∀ x, φ(x)` if and only if there exists a finite (`O(1)`-move) universal winning
`L`-term `QuasiStrategy` in the tree-exploration game of `φ`. -/
theorem game_theoretic_witnessing (T : L.Theory) [T.IsUniversal]
    (le : L.Formula (Fin 2)) (hle : le.IsQF)
    (zero : L.Constants) (hzero : TheoryEntails T (leZeroSentence le zero))
    (hite : ClosedUnderIfThenElse T) {k : ℕ} (φ : BoundedAlternation L k)
    (hφ : φ.matrix.IsQF) :
    TheoryEntails T (φ.toSentence le) ↔
      ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ := by
  constructor
  · intro hent
    have hunb_ent : TheoryEntails T (unboundedSentence (unboundedMatrix le φ)) := by
      intro M _ _ _
      exact (realize_toSentence_iff_unbounded le hle φ).mp (hent M)
    obtain ⟨τ₀, hτ₀⟩ := unbounded_game_witnessing hite (unboundedMatrix_isQF hle hφ) hunb_ent
    exact unbounded_to_bounded_strategy le hle zero hzero hite φ τ₀ hτ₀
  · rintro ⟨τ, hτ⟩
    exact soundness_of_universalWinning le zero hzero φ τ hτ

/-- **Sound-and-Complete Proof-System Instantiation (`game_theoretic_witnessing_of_sound_complete`):**
Discharges `GameTheoreticWitnessingWanted.lean#L232-L241` for any sound and complete first-order
deductive system `Prov` over `L`. -/
theorem game_theoretic_witnessing_of_sound_complete
    (Prov : L.Theory → L.Sentence → Prop)
    (hSC : ∀ (T : L.Theory) (σ : L.Sentence), Prov T σ ↔ TheoryEntails T σ)
    (T : L.Theory) [T.IsUniversal]
    (le : L.Formula (Fin 2)) (hle : le.IsQF)
    (zero : L.Constants) (hzero : Prov T (leZeroSentence le zero))
    (hite : ClosedUnderIfThenElse T) {k : ℕ} (φ : BoundedAlternation L k)
    (hφ : φ.matrix.IsQF) :
    Prov T (φ.toSentence le) ↔
      ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ := by
  rw [hSC T (φ.toSentence le)]
  exact game_theoretic_witnessing T le hle zero ((hSC T _).mp hzero) hite φ hφ

/-- **Strict `k = 1` KPT Deduction (`kpt_k1_witnessing_from_game_witnessing`):**
Specializing `game_theoretic_witnessing` to `k = 1` recovers flat `ℓ`-round KPT student–teacher
witnessing where every move extends the root `0`. -/
theorem kpt_k1_witnessing_from_game_witnessing (T : L.Theory) [T.IsUniversal]
    (le : L.Formula (Fin 2)) (hle : le.IsQF)
    (zero : L.Constants) (hzero : TheoryEntails T (leZeroSentence le zero))
    (hite : ClosedUnderIfThenElse T) (φ : BoundedAlternation L 1)
    (hφ : φ.matrix.IsQF) :
    TheoryEntails T (φ.toSentence le) ↔
      ∃ τ : QuasiStrategy L,
        τ.IsUniversalWinning T le φ ∧ ∀ i : Fin τ.length, (τ.parent i : ℕ) = 0 := by
  rw [game_theoretic_witnessing T le hle zero hzero hite φ hφ]
  exact ⟨fun ⟨τ, hτ⟩ => ⟨τ, hτ, fun i => τ.quasiStrategy_k1_parent_eq_zero hτ.1.1 i⟩,
    fun ⟨τ, hτ, _⟩ => ⟨τ, hτ⟩⟩

/-! ### Precondition Sharpness Counterexamples -/

/-- Minimal single-constant language `{c0}` with unary predicate `P`. -/
inductive SharpFunc : ℕ → Type
  | c0 : SharpFunc 0

/-- Unary predicate `P` for sharpness counterexamples. -/
inductive SharpRel : ℕ → Type
  | P : SharpRel 1

/-- Language `{c0, P}` used to show necessity of `T.IsUniversal` and `T ⊨ ∀ z, le(0, z)`. -/
abbrev sharpLang : Language.{0, 0} where
  Functions := SharpFunc
  Relations := SharpRel

/-- **Necessity of `T ⊨ ∀ z, le(0, z)` (`necessity_of_zero_le_precondition`):**
Without `T ⊨ ∀ z, le(0, z)` (taking `le := ⊥`), the empty universal theory `T = ∅` is closed
under if-then-else and fails to entail `∀ x, ∃ y ≤ 0, ∀ z ≤ 0, ⊤`, yet a 1-move `QuasiStrategy`
is vacuously `IsUniversalWinning` because no falsifier move can satisfy `FalsifierValid`. -/
theorem necessity_of_zero_le_precondition :
    let T : sharpLang.Theory := ∅
    let le : sharpLang.Formula (Fin 2) := ⊥
    let φ : BoundedAlternation sharpLang 1 :=
      { bound := fun _ => Term.func (L := sharpLang) SharpFunc.c0 Fin.elim0
        matrix := ⊤ }
    ¬ TheoryEntails T (φ.toSentence le) ∧
      ∃ τ : QuasiStrategy sharpLang, τ.IsUniversalWinning T le φ := by
  intro T le φ
  constructor
  · intro hent
    let inst : sharpLang.Structure Unit :=
      { funMap := fun _ _ => (), RelMap := fun _ _ => False }
    have hmod : @Theory.Model sharpLang Unit inst T := ⟨fun _ h => nomatch h⟩
    have hsat := (@realize_toSentence sharpLang Unit inst 1 le φ).mp (@hent Unit inst ⟨()⟩ hmod) ()
    simp only [BoundedAlternation.toFormula, Formula.Realize] at hsat
    rw [realize_prefixFrom_succ] at hsat
    obtain ⟨_, hbot, _⟩ := hsat
    exact hbot
  · refine ⟨{ length := 1
              move := fun _ => Term.func (L := sharpLang) SharpFunc.c0 Fin.elim0
              parent := fun i => ⟨0, Nat.zero_lt_succ i.val⟩ },
      ⟨⟨fun i => by fin_cases i; simp [QuasiStrategy.depth_zero],
        fun M _ _ _ answer hfv i => by
          have h0 := hfv ⟨0, Nat.zero_lt_one⟩
          rw [QuasiStrategy.falsifierValid_iff_parent_path] at h0
          exact False.elim h0⟩,
       fun M _ _ _ answer hfv => by
         have h0 := hfv ⟨0, Nat.zero_lt_one⟩
         rw [QuasiStrategy.falsifierValid_iff_parent_path] at h0
         exact False.elim h0⟩⟩

/-- **Necessity of `T.IsUniversal` (`necessity_of_universal_theory`):**
For the non-universal (existential) theory `T = {∃ y, P(y)}` over `sharpLang` with `le := ⊤`,
`T ⊨ ∀ x, ∃ y ≤ 0, ∀ z ≤ 0, P(y)` holds, yet no `QuasiStrategy` can win universally because every
`sharpLang`-term evaluates only to `c0` or previously played elements, missing a fresh witness
`a ∉ {c0, n₀}` in a `Fin 3` model. -/
theorem necessity_of_universal_theory :
    let ax : sharpLang.Sentence :=
      ∃' (Relations.boundedFormula (L := sharpLang) SharpRel.P ![Term.var (Sum.inr 0)])
    let T : sharpLang.Theory := {ax}
    let le : sharpLang.Formula (Fin 2) := ⊤
    let φ : BoundedAlternation sharpLang 1 :=
      { bound := fun _ => Term.func (L := sharpLang) SharpFunc.c0 Fin.elim0
        matrix := Relations.boundedFormula (L := sharpLang) SharpRel.P ![Term.var (Sum.inr 0)] }
    TheoryEntails T (φ.toSentence le) ∧
      ¬ ∃ τ : QuasiStrategy sharpLang, τ.IsUniversalWinning T le φ := by
  intro ax T le φ
  constructor
  · intro M _ _ hMT
    rw [realize_toSentence]
    intro n₀
    have hax : M ⊨ ax := Theory.realize_sentence_of_mem T (Set.mem_singleton ax)
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hax
    obtain ⟨y, hy⟩ := hax
    simp only [BoundedAlternation.toFormula, Formula.Realize]
    rw [realize_prefixFrom_succ]
    refine ⟨y, BoundedFormula.realize_top.mpr trivial, fun x _ => ?_⟩
    simp only [realize_prefixFrom_zero]
    rw [BoundedFormula.realize_castLE_of_eq (by omega), BoundedFormula.realize_castLE_of_eq (by omega)]
    dsimp only [φ]
    rw [BoundedFormula.realize_rel] at hy ⊢
    convert hy using 2
    rename_i i; fin_cases i
    simp [Term.realize_var, Fin.snoc]
  · rintro ⟨τ, hwin⟩
    let inst : sharpLang.Structure (Fin 3) :=
      { funMap := fun f _ => match f with | SharpFunc.c0 => 0
        RelMap := fun r v => match r with | SharpRel.P => v 0 = 2 }
    have hmod : @Theory.Model sharpLang (Fin 3) inst T := by
      refine ⟨fun σ hσ => ?_⟩
      rw [Set.mem_singleton_iff.mp hσ]
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
      exact ⟨2, by rw [BoundedFormula.realize_rel]; rfl⟩
    have hterm_zero : ∀ {α : Type} (t : sharpLang.Term α) (v : α → Fin 3),
        (∀ a, v a = 0) → @Term.realize sharpLang (Fin 3) inst α v t = 0 := by
      intro α t v hv; induction t with | var a => exact hv a | func f _ _ => cases f; rfl
    let ans : ℕ → Fin 3 := fun _ => 0
    have hhist_zero : ∀ i m,
        @QuasiStrategy.historyUpTo sharpLang τ (Fin 3) inst 0 ans i m = 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro m
        simp only [QuasiStrategy.historyUpTo]
        by_cases hm1 : m = 2 * i + 1
        · subst hm1; exact Function.update_self _ _ _
        · rw [Function.update_of_ne hm1]
          by_cases hm0 : m = 2 * i
          · subst hm0; rw [Function.update_self]
            split_ifs with hi
            · exact hterm_zero _ _ fun s => by cases s with | inl _ => rfl | inr j => exact ih j.val
            · rfl
          · rw [Function.update_of_ne hm0]; exact ih m
    have hfv : ∀ i : Fin τ.length,
        @QuasiStrategy.FalsifierValid sharpLang τ (Fin 3) inst 1 le φ 0
          (@QuasiStrategy.history sharpLang τ (Fin 3) inst 0 ans) i := by
      intro i; rw [QuasiStrategy.falsifierValid_iff_parent_path]
      exact BoundedFormula.realize_top.mpr trivial
    obtain ⟨j, hjle, hjd, hjmat⟩ := @hwin.2 (Fin 3) inst hmod 0 ans hfv
    cases j with
    | zero => rw [τ.depth_zero] at hjd; omega
    | succ q =>
      have hq : q < τ.length := by omega
      have hp0 := (τ.quasiStrategy_k1_node_transcript hwin.1.1 (0 : Fin 3)
        (@QuasiStrategy.history sharpLang τ (Fin 3) inst 0 ans) ⟨q, hq⟩).2.1
      have hval0 : τ.path (0 : Fin 3)
          (@QuasiStrategy.history sharpLang τ (Fin 3) inst 0 ans) (q + 1) 0 = 0 :=
        hp0.trans (hhist_zero τ.length (2 * q))
      rw [BoundedFormula.realize_rel] at hjmat
      have h2 : (0 : Fin 3) = (2 : Fin 3) := by
        change (fun i : Fin 1 =>
          @Term.realize sharpLang (Fin 3) inst _ _ (![Term.var (Sum.inr 0)] i)) 0 = (2 : Fin 3) at hjmat
        simp only [Matrix.cons_val_zero, Term.realize_var, Sum.elim_inr, Fin.val_zero] at hjmat
        exact hval0.symm.trans hjmat
      exact absurd h2 (by decide)

/-- Language `{c0, c1, c2, le, P}` without `if-then-else` function symbols. -/
inductive NoIteFunc : ℕ → Type
  | c0 : NoIteFunc 0
  | c1 : NoIteFunc 0
  | c2 : NoIteFunc 0

/-- Relations `{le, P}` for the `ClosedUnderIfThenElse` necessity counterexample. -/
inductive NoIteRel : ℕ → Type
  | le : NoIteRel 2
  | P : NoIteRel 1

/-- Language `{c0, c1, c2, le, P}` demonstrating necessity of `ClosedUnderIfThenElse T`. -/
abbrev noIteLang : Language.{0, 0} where
  Functions := NoIteFunc
  Relations := NoIteRel

@[instance_reducible]
private def noIteStruct (p3 : Bool) : noIteLang.Structure (Fin 4) where
  funMap f _ := match f with | NoIteFunc.c0 => 0 | NoIteFunc.c1 => 1 | NoIteFunc.c2 => 2
  RelMap r v := match r with
    | NoIteRel.P => p3 = true
    | NoIteRel.le => v 0 = 0 ∨ (p3 = true ∧ v 0 = 1) ∨ (p3 = false ∧ v 0 = 2)

/-- **Necessity of `ClosedUnderIfThenElse T` (`necessity_of_ite_closure`):**
Over `noIteLang = {c0, c1, c2, le, P}`, the universal theory
`T = {∀ z, le(c0, z), ∀ x, (P(x) → le(c1, x) ∧ ¬ le(c2, x)) ∧ (¬ P(x) → le(c2, x) ∧ ¬ le(c1, x))}`
satisfies `T.IsUniversal` and `T ⊨ ∀ z, le(c0, z)` and entails
`∀ x, ∃ y ≤ x, ∀ z ≤ c0, (P(x) → y = c1) ∧ (¬ P(x) → y = c2)`, yet NO valid `QuasiStrategy`
can win universally without if-then-else closure. -/
theorem necessity_of_ite_closure :
    let tc0 {α : Type} : noIteLang.Term α := Term.func (L := noIteLang) NoIteFunc.c0 Fin.elim0
    let tc1 {α : Type} : noIteLang.Term α := Term.func (L := noIteLang) NoIteFunc.c1 Fin.elim0
    let tc2 {α : Type} : noIteLang.Term α := Term.func (L := noIteLang) NoIteFunc.c2 Fin.elim0
    let le : noIteLang.Formula (Fin 2) :=
      Relations.boundedFormula (L := noIteLang) NoIteRel.le
        ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]
    let ax1 : noIteLang.Sentence := leZeroSentence le NoIteFunc.c0
    let ax2 : noIteLang.Sentence :=
      ∀' ((Relations.boundedFormula (L := noIteLang) NoIteRel.P ![Term.var (Sum.inr 0)] ⟹
            (Relations.boundedFormula (L := noIteLang) NoIteRel.le ![tc1, Term.var (Sum.inr 0)] ⊓
             (Relations.boundedFormula (L := noIteLang) NoIteRel.le ![tc2, Term.var (Sum.inr 0)]).not)) ⊓
          ((Relations.boundedFormula (L := noIteLang) NoIteRel.P ![Term.var (Sum.inr 0)]).not ⟹
            (Relations.boundedFormula (L := noIteLang) NoIteRel.le ![tc2, Term.var (Sum.inr 0)] ⊓
             (Relations.boundedFormula (L := noIteLang) NoIteRel.le ![tc1, Term.var (Sum.inr 0)]).not)))
    let T : noIteLang.Theory := {ax1, ax2}
    let φ : BoundedAlternation noIteLang 1 :=
      { bound := fun n => if n = 0 then Term.var (Sum.inl 0) else tc0
        matrix :=
          (Relations.boundedFormula (L := noIteLang) NoIteRel.P ![Term.var (Sum.inl 0)] ⟹
            (Term.var (Sum.inr 0)).bdEqual tc1) ⊓
          ((Relations.boundedFormula (L := noIteLang) NoIteRel.P ![Term.var (Sum.inl 0)]).not ⟹
            (Term.var (Sum.inr 0)).bdEqual tc2) }
    T.IsUniversal ∧ TheoryEntails T (leZeroSentence le NoIteFunc.c0) ∧
      TheoryEntails T (φ.toSentence le) ∧
      ¬ ∃ τ : QuasiStrategy noIteLang, τ.IsUniversalWinning T le φ := by
  intro tc0 tc1 tc2 le ax1 ax2 T φ
  have hU : T.IsUniversal := ⟨fun _ hσ => by
    rcases hσ with rfl | rfl
    · exact ((isQF_subst (Relations.isQF (L := noIteLang) NoIteRel.le _) _).relabel _).isUniversal.all
    · exact (((Relations.isQF (L := noIteLang) NoIteRel.P _).imp
          ((Relations.isQF (L := noIteLang) NoIteRel.le _).inf
            (Relations.isQF (L := noIteLang) NoIteRel.le _).not)).inf
        ((Relations.isQF (L := noIteLang) NoIteRel.P _).not.imp
          ((Relations.isQF (L := noIteLang) NoIteRel.le _).inf
            (Relations.isQF (L := noIteLang) NoIteRel.le _).not))).isUniversal.all⟩
  have hz : TheoryEntails T (leZeroSentence le NoIteFunc.c0) :=
    fun M _ _ _ => Theory.realize_sentence_of_mem T (Set.mem_insert ax1 {ax2})
  have hent : TheoryEntails T (φ.toSentence le) := by
    intro M _ _ _
    rw [realize_toSentence]; intro n₀
    have hax2 : M ⊨ ax2 := Theory.realize_sentence_of_mem T (Set.mem_insert_of_mem _ rfl)
    have hinst := BoundedFormula.realize_all.mp hax2 n₀
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_not] at hinst
    simp only [BoundedAlternation.toFormula, Formula.Realize]; rw [realize_prefixFrom_succ]
    by_cases hP : Structure.RelMap (L := noIteLang) NoIteRel.P ![n₀]
    · have hle1 : Structure.RelMap (L := noIteLang) NoIteRel.le
          ![Structure.funMap (L := noIteLang) NoIteFunc.c1 Fin.elim0, n₀] := by
        have h1 := (hinst.1 (by
          rw [BoundedFormula.realize_rel]; convert hP using 2
          rename_i i; fin_cases i; simp [Term.realize_var, Fin.snoc])).1
        rw [BoundedFormula.realize_rel] at h1
        convert h1 using 2; rename_i i; fin_cases i
        · simp [tc1, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)
        · simp [Term.realize_var, Fin.snoc]
      refine ⟨Structure.funMap (L := noIteLang) NoIteFunc.c1 Fin.elim0, ?_, fun z _ => ?_⟩
      · simp only [le, Formula.Realize, BoundedFormula.realize_rel]
        convert hle1 using 2; rename_i i; fin_cases i <;> simp [φ, Term.realize_var]
      · simp only [realize_prefixFrom_zero]
        rw [BoundedFormula.realize_castLE_of_eq (by omega),
          BoundedFormula.realize_castLE_of_eq (by omega)]
        dsimp only [φ]
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
          BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual]
        refine ⟨fun _ => ?_, fun hnp => absurd ?_ hnp⟩
        · simp only [tc1, Term.realize_var, Term.realize_func, Sum.elim_inr,
            Function.comp_apply, Fin.snoc]
          exact congrArg (Structure.funMap (L := noIteLang) NoIteFunc.c1) (Subsingleton.elim _ _)
        · rw [BoundedFormula.realize_rel]; convert hP using 2
          rename_i i; fin_cases i; simp [Term.realize_var]
    · have hle2 : Structure.RelMap (L := noIteLang) NoIteRel.le
          ![Structure.funMap (L := noIteLang) NoIteFunc.c2 Fin.elim0, n₀] := by
        have h2 := (hinst.2 (by
          rw [BoundedFormula.realize_rel]; intro hc; apply hP
          convert hc using 2; rename_i i; fin_cases i; simp [Term.realize_var, Fin.snoc])).1
        rw [BoundedFormula.realize_rel] at h2
        convert h2 using 2; rename_i i; fin_cases i
        · simp [tc2, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)
        · simp [Term.realize_var, Fin.snoc]
      refine ⟨Structure.funMap (L := noIteLang) NoIteFunc.c2 Fin.elim0, ?_, fun z _ => ?_⟩
      · simp only [le, Formula.Realize, BoundedFormula.realize_rel]
        convert hle2 using 2; rename_i i; fin_cases i <;> simp [φ, Term.realize_var]
      · simp only [realize_prefixFrom_zero]
        rw [BoundedFormula.realize_castLE_of_eq (by omega),
          BoundedFormula.realize_castLE_of_eq (by omega)]
        dsimp only [φ]
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
          BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual]
        refine ⟨fun hp => absurd ?_ hP, fun _ => ?_⟩
        · rw [BoundedFormula.realize_rel] at hp; convert hp using 2
          rename_i i; fin_cases i; simp [Term.realize_var]
        · simp only [tc2, Term.realize_var, Term.realize_func, Sum.elim_inr,
            Function.comp_apply, Fin.snoc]
          exact congrArg (Structure.funMap (L := noIteLang) NoIteFunc.c2) (Subsingleton.elim _ _)
  refine ⟨hU, hz, hent, ?_⟩
  rintro ⟨τ, hwin⟩
  have hmod : ∀ p3 : Bool, @Theory.Model noIteLang (Fin 4) (noIteStruct p3) T := fun p3 =>
    @Theory.Model.mk noIteLang (Fin 4) (noIteStruct p3) T fun σ hσ => by
      rcases hσ with rfl | rfl
      · rw [@realize_leZeroSentence noIteLang (Fin 4) (noIteStruct p3) le NoIteFunc.c0]
        intro z; exact Or.inl rfl
      · change @BoundedFormula.Realize noIteLang (Fin 4) (noIteStruct p3) Empty 0 ax2 default default
        rw [@BoundedFormula.realize_all _ _ (noIteStruct p3)]; intro x
        rw [@BoundedFormula.realize_inf _ _ (noIteStruct p3),
          @BoundedFormula.realize_imp _ _ (noIteStruct p3), @BoundedFormula.realize_imp _ _ (noIteStruct p3),
          @BoundedFormula.realize_not _ _ (noIteStruct p3), @BoundedFormula.realize_inf _ _ (noIteStruct p3),
          @BoundedFormula.realize_inf _ _ (noIteStruct p3), @BoundedFormula.realize_not _ _ (noIteStruct p3),
          @BoundedFormula.realize_not _ _ (noIteStruct p3), @BoundedFormula.realize_rel _ _ (noIteStruct p3),
          @BoundedFormula.realize_rel _ _ (noIteStruct p3), @BoundedFormula.realize_rel _ _ (noIteStruct p3)]
        cases p3
        · refine ⟨fun h => absurd (show false = true from h) (by decide),
            fun _ => ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => ?_⟩⟩
          exact absurd (show (1 : Fin 4) = 0 ∨ (false = true ∧ (1 : Fin 4) = 1) ∨
            (false = false ∧ (1 : Fin 4) = 2) from h) (by decide)
        · refine ⟨fun _ => ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => ?_⟩, fun h => absurd rfl h⟩
          exact absurd (show (2 : Fin 4) = 0 ∨ (true = true ∧ (2 : Fin 4) = 1) ∨
            (true = false ∧ (2 : Fin 4) = 2) from h) (by decide)
  have hterm_indep : ∀ {α : Type} (t : noIteLang.Term α) (v : α → Fin 4),
      @Term.realize noIteLang (Fin 4) (noIteStruct true) α v t =
        @Term.realize noIteLang (Fin 4) (noIteStruct false) α v t := by
    intro α t v; induction t with | var _ => rfl | func f _ _ => cases f <;> rfl
  let ans : ℕ → Fin 4 := fun _ => 0
  have hhist_eq : @QuasiStrategy.history noIteLang τ (Fin 4) (noIteStruct true) 3 ans =
      @QuasiStrategy.history noIteLang τ (Fin 4) (noIteStruct false) 3 ans := by
    unfold QuasiStrategy.history
    suffices ∀ i, @QuasiStrategy.historyUpTo noIteLang τ (Fin 4) (noIteStruct true) 3 ans i =
        @QuasiStrategy.historyUpTo noIteLang τ (Fin 4) (noIteStruct false) 3 ans i from this τ.length
    intro i; induction i with | zero => rfl | succ i ih =>
      simp only [QuasiStrategy.historyUpTo, ih]; split_ifs with hi <;> [rw [hterm_indep]; rfl]
  have hfv : ∀ (p3 : Bool) (i : Fin τ.length),
      @QuasiStrategy.FalsifierValid noIteLang τ (Fin 4) (noIteStruct p3) 1 le φ 3
        (@QuasiStrategy.history noIteLang τ (Fin 4) (noIteStruct p3) 3 ans) i := fun p3 i => by
    rw [QuasiStrategy.falsifierValid_iff_parent_path]
    exact Or.inl (@QuasiStrategy.history_odd noIteLang τ (Fin 4) (noIteStruct p3) 3 ans i)
  obtain ⟨j, hjle, hjd, hjmat⟩ := @hwin.2 (Fin 4) (noIteStruct true) (hmod true) 3 ans (hfv true)
  cases j with
  | zero => rw [τ.depth_zero] at hjd; omega
  | succ q =>
    have hq : q < τ.length := by omega
    let iq : Fin τ.length := ⟨q, hq⟩
    have hp0 := (τ.quasiStrategy_k1_node_transcript hwin.1.1 (3 : Fin 4)
      (@QuasiStrategy.history noIteLang τ (Fin 4) (noIteStruct true) 3 ans) iq).2.1
    have hval1 : @QuasiStrategy.history noIteLang τ (Fin 4) (noIteStruct true) 3 ans (2 * q) = 1 := by
      have h1 := ((@BoundedFormula.realize_inf _ _ (noIteStruct true) _ _ _ _ _ _).mp hjmat).1
      rw [@BoundedFormula.realize_imp _ _ (noIteStruct true),
        @BoundedFormula.realize_rel _ _ (noIteStruct true),
        @BoundedFormula.realize_bdEqual _ _ (noIteStruct true)] at h1
      exact hp0.symm.trans (h1 rfl)
    have htv_f := @hwin.1.2 (Fin 4) (noIteStruct false) (hmod false) 3 ans (hfv false) iq
    rw [QuasiStrategy.truthifierValid_iff_parent_path, ← hhist_eq, hval1] at htv_f
    exact absurd (show (1 : Fin 4) = 0 ∨ (false = true ∧ (1 : Fin 4) = 1) ∨
      (false = false ∧ (1 : Fin 4) = 2) from htv_f) (by decide)

end MainTheoremAndSharpness

end PNP.LiOliveiraBoundedAlternationWitnessing

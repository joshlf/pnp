/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.FixedPoints

/-!
# Ginsburg–Rice (1962) Language Equation Systems and Kleene Continuity Core

This module builds the algebraic foundation for the fixed-point characterization of context-free
languages due to Seymour Ginsburg and H. Gordon Rice, *Two Families of Languages Related to ALGOL*,
*Journal of the ACM* 9(3):350–371 (1962), `doi:10.1145/321127.321132`.

## Main Definitions & Theorems

1. **Concrete Language Semiring (`Lang Σ`, `langAdd`, `langMul`, `langPow`, `langStar`):**
   - Models languages as `Set (List Σ)` with `∅`, `{[]}`, union, concatenation, finite powers, and
     Kleene star `langStar A = ⋃ n, langPow A n`.
   - Proves complete-lattice distributivity of concatenation over arbitrary indexed unions
     (`langMul_iSup_left`, `langMul_iSup_right`), monotonicity, associativity, and Kleene-star
     unfolding (`langStar_eq_one_add_mul`).
2. **Polynomial Language Expressions & Finite Equation Systems (`LangPoly Σ n`, `LangSys Σ n`):**
   - Syntax for finite formal-language polynomials over variables `Fin n` and terminals `Σ`, with
     exact evaluation `evalPoly` and system operator `evalSys S : (Fin n → Lang Σ) → (Fin n → Lang Σ)`.
   - Proves monotonicity (`evalPoly_mono`, `evalSys_mono`) and `ω`-continuity over arbitrary
     monotone `ℕ`-chains (`evalPoly_iSup_chain`, `gr62_evalSys_scott_continuous`).
3. **Kleene Iterative Least Fixed Point (`iterSys`, `lfpSys`, `gr62_lfp_eq_iSup_iter`):**
   - Defines `lfpSys S := ⋃ k : ℕ, iterSys S k` and proves it is simultaneously a fixed point
     (`evalSys_lfpSys`), the least prefixed point (`lfpSys_le_of_prefix`), and equal to Mathlib's
     Knaster–Tarski `OrderHom.lfp (evalSysHom S)` (`lfpSys_eq_orderHom_lfp`).
4. **Arden's Lemma (`gr62_arden_lemma`, `gr62_arden_not_unique_when_nil_mem`):**
   - Proves that `langMul (langStar A) B` is always the least solution of `X = A · X ∪ B`, and is
     the *unique* solution whenever `[] ∉ A`.
   - Exhibits the sharp counterexample `A = {[]}`, `B = ∅`, where every language `X` solves
     `X = {[]} · X ∪ ∅`, showing the `[] ∉ A` hypothesis is essential.
5. **Simultaneous Substitution & Guardedness Helpers:**
   - Supplies variable substitution (`substPoly`, `evalPoly_substPoly`) and length-guarded
     uniqueness helpers used in downstream CFG and right-linear elimination modules.

## Honest Scope & Attribution

Mathlib already provides `OrderHom.lfp` in `Mathlib.Order.FixedPoints` and `Language.self_eq_mul_add_iff`
in `Mathlib.Computability.Language`. Here we build a self-contained polynomial-system syntax and
Kleene `ω`-continuity core tailored to finite systems of BNF equations, and bridge explicitly to
`OrderHom.lfp`.
-/

set_option autoImplicit false

namespace PNP.GR62LanguageEquationSystemCore

/-! ## Section 1: Concrete Language Semiring `(Set (List α), ∅, {[]}, ∪, ·)` -/

/-- A formal language over an alphabet `α` is a set of finite words `List α`. -/
abbrev Lang (α : Type*) : Type _ := Set (List α)

/-- The empty language `∅`. -/
def langZero {α : Type*} : Lang α := ∅

/-- The unit language `{[]}` containing only the empty word. -/
def langOne {α : Type*} : Lang α := {[]}

/-- The singleton language `{[a]}` containing a single-letter word. -/
def langChar {α : Type*} (a : α) : Lang α := {[a]}

/-- Language union `A ∪ B`. -/
def langAdd {α : Type*} (A B : Lang α) : Lang α := A ∪ B

/-- Language concatenation `A · B = { u ++ v | u ∈ A, v ∈ B }`. -/
def langMul {α : Type*} (A B : Lang α) : Lang α :=
  { w | ∃ u ∈ A, ∃ v ∈ B, w = u ++ v }

/-- Finite `k`-fold concatenation power `A^k`. -/
def langPow {α : Type*} (A : Lang α) : ℕ → Lang α
  | 0 => langOne
  | k + 1 => langMul A (langPow A k)

/-- Kleene star `A* = ⋃ k : ℕ, A^k`. -/
def langStar {α : Type*} (A : Lang α) : Lang α :=
  ⋃ k : ℕ, langPow A k

/-- Membership characterization for `langZero`. -/
@[simp] theorem mem_langZero {α : Type*} {w : List α} :
    w ∈ (langZero : Lang α) ↔ False := Iff.rfl

/-- Membership characterization for `langOne`. -/
@[simp] theorem mem_langOne {α : Type*} {w : List α} :
    w ∈ (langOne : Lang α) ↔ w = [] := Iff.rfl

/-- Membership characterization for `langChar`. -/
@[simp] theorem mem_langChar {α : Type*} {a : α} {w : List α} :
    w ∈ langChar a ↔ w = [a] := Iff.rfl

/-- Membership characterization for `langAdd`. -/
@[simp] theorem mem_langAdd {α : Type*} {A B : Lang α} {w : List α} :
    w ∈ langAdd A B ↔ w ∈ A ∨ w ∈ B := Iff.rfl

/-- Membership characterization for `langMul`. -/
@[simp] theorem mem_langMul {α : Type*} {A B : Lang α} {w : List α} :
    w ∈ langMul A B ↔ ∃ u ∈ A, ∃ v ∈ B, w = u ++ v := Iff.rfl

/-- Membership characterization for `langStar`. -/
@[simp] theorem mem_langStar {α : Type*} {A : Lang α} {w : List α} :
    w ∈ langStar A ↔ ∃ k : ℕ, w ∈ langPow A k := Set.mem_iUnion

/-- Left zero law: `∅ · A = ∅`. -/
@[simp] theorem langMul_zero_left {α : Type*} (A : Lang α) :
    langMul langZero A = langZero := by
  ext w
  simp [langMul, langZero]

/-- Right zero law: `A · ∅ = ∅`. -/
@[simp] theorem langMul_zero_right {α : Type*} (A : Lang α) :
    langMul A langZero = langZero := by
  ext w
  simp [langMul, langZero]

/-- Left identity law: `{[]} · A = A`. -/
@[simp] theorem langMul_one_left {α : Type*} (A : Lang α) :
    langMul langOne A = A := by
  ext w
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_langOne.mp hu, List.nil_append]
    exact hv
  · intro hw
    exact ⟨[], rfl, w, hw, rfl⟩

/-- Right identity law: `A · {[]} = A`. -/
@[simp] theorem langMul_one_right {α : Type*} (A : Lang α) :
    langMul A langOne = A := by
  ext w
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_langOne.mp hv, List.append_nil]
    exact hu
  · intro hw
    exact ⟨w, hw, [], rfl, (List.append_nil w).symm⟩

/-- Associativity of language concatenation. -/
theorem langMul_assoc {α : Type*} (A B C : Lang α) :
    langMul (langMul A B) C = langMul A (langMul B C) := by
  ext w
  constructor
  · rintro ⟨uv, ⟨u, hu, v, hv, rfl⟩, z, hz, rfl⟩
    exact ⟨u, hu, v ++ z, ⟨v, hv, z, hz, rfl⟩, List.append_assoc u v z⟩
  · rintro ⟨u, hu, vz, ⟨v, hv, z, hz, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, z, hz, (List.append_assoc u v z).symm⟩

/-- Monotonicity of language union in both arguments. -/
theorem langAdd_mono {α : Type*} {A₁ A₂ B₁ B₂ : Lang α}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : langAdd A₁ B₁ ⊆ langAdd A₂ B₂ :=
  Set.union_subset_union hA hB

/-- Monotonicity of language concatenation in both arguments. -/
theorem langMul_mono {α : Type*} {A₁ A₂ B₁ B₂ : Lang α}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : langMul A₁ B₁ ⊆ langMul A₂ B₂ := by
  rintro w ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, hA hu, v, hB hv, rfl⟩

/-- Left distributivity of concatenation over finite union. -/
theorem langMul_add_left {α : Type*} (A B C : Lang α) :
    langMul (langAdd A B) C = langAdd (langMul A C) (langMul B C) := by
  ext w
  constructor
  · rintro ⟨u, hu | hu, v, hv, rfl⟩
    · exact Or.inl ⟨u, hu, v, hv, rfl⟩
    · exact Or.inr ⟨u, hu, v, hv, rfl⟩
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
    · exact ⟨u, Or.inl hu, v, hv, rfl⟩
    · exact ⟨u, Or.inr hu, v, hv, rfl⟩

/-- Right distributivity of concatenation over finite union. -/
theorem langMul_add_right {α : Type*} (A B C : Lang α) :
    langMul A (langAdd B C) = langAdd (langMul A B) (langMul A C) := by
  ext w
  constructor
  · rintro ⟨u, hu, v, hv | hv, rfl⟩
    · exact Or.inl ⟨u, hu, v, hv, rfl⟩
    · exact Or.inr ⟨u, hu, v, hv, rfl⟩
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
    · exact ⟨u, hu, v, Or.inl hv, rfl⟩
    · exact ⟨u, hu, v, Or.inr hv, rfl⟩

/-- Complete-lattice left continuity: concatenation distributes over arbitrary indexed unions
on the left (for any index `Sort*`, including `Prop`). -/
theorem langMul_iSup_left {α : Type*} {ι : Sort*} (F : ι → Lang α) (B : Lang α) :
    langMul (⨆ i, F i) B = ⨆ i, langMul (F i) B := by
  ext w
  simp only [mem_langMul, Set.iSup_eq_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨u, ⟨i, hu⟩, v, hv, rfl⟩
    exact ⟨i, u, hu, v, hv, rfl⟩
  · rintro ⟨i, u, hu, v, hv, rfl⟩
    exact ⟨u, ⟨i, hu⟩, v, hv, rfl⟩

/-- Complete-lattice right continuity: concatenation distributes over arbitrary indexed unions
on the right (for any index `Sort*`, including `Prop`). -/
theorem langMul_iSup_right {α : Type*} {ι : Sort*} (A : Lang α) (G : ι → Lang α) :
    langMul A (⨆ i, G i) = ⨆ i, langMul A (G i) := by
  ext w
  simp only [mem_langMul, Set.iSup_eq_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨u, hu, v, ⟨i, hv⟩, rfl⟩
    exact ⟨i, u, hu, v, hv, rfl⟩
  · rintro ⟨i, u, hu, v, hv, rfl⟩
    exact ⟨u, hu, v, ⟨i, hv⟩, rfl⟩

/-- Complete-lattice `sSup` left continuity for concatenation. -/
theorem langMul_sSup_left {α : Type*} (S : Set (Lang α)) (B : Lang α) :
    langMul (sSup S) B = ⨆ A ∈ S, langMul A B := by
  rw [sSup_eq_iSup, langMul_iSup_left]
  refine iSup_congr fun A => ?_
  rw [langMul_iSup_left]

/-- Complete-lattice `sSup` right continuity for concatenation. -/
theorem langMul_sSup_right {α : Type*} (A : Lang α) (S : Set (Lang α)) :
    langMul A (sSup S) = ⨆ B ∈ S, langMul A B := by
  rw [sSup_eq_iSup, langMul_iSup_right]
  refine iSup_congr fun B => ?_
  rw [langMul_iSup_right]

/-- Directed `ℕ`-chain continuity of binary concatenation: if `F` and `G` are monotone `ℕ`-chains
of languages, then `(⨆ k, F k) · (⨆ k, G k) = ⨆ k, F k · G k`. -/
theorem langMul_iSup_chain {α : Type*} {F G : ℕ → Lang α}
    (hF : Monotone F) (hG : Monotone G) :
    langMul (⨆ k, F k) (⨆ k, G k) = ⨆ k, langMul (F k) (G k) := by
  ext w
  simp only [mem_langMul, Set.iSup_eq_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨u, ⟨k₁, hu⟩, v, ⟨k₂, hv⟩, rfl⟩
    refine ⟨max k₁ k₂, u, hF (le_max_left k₁ k₂) hu, v, hG (le_max_right k₁ k₂) hv, rfl⟩
  · rintro ⟨k, u, hu, v, hv, rfl⟩
    exact ⟨u, ⟨k, hu⟩, v, ⟨k, hv⟩, rfl⟩

/-- `langPow` is monotone in its base language. -/
theorem langPow_mono {α : Type*} {A B : Lang α} (hAB : A ⊆ B) :
    ∀ k : ℕ, langPow A k ⊆ langPow B k
  | 0 => Set.Subset.rfl
  | k + 1 => langMul_mono hAB (langPow_mono hAB k)

/-- `langStar` is monotone. -/
theorem langStar_mono {α : Type*} {A B : Lang α} (hAB : A ⊆ B) :
    langStar A ⊆ langStar B := by
  rintro w hw
  obtain ⟨k, hk⟩ := mem_langStar.mp hw
  exact mem_langStar.mpr ⟨k, langPow_mono hAB k hk⟩

/-- The empty word always belongs to `langStar A`. -/
theorem nil_mem_langStar {α : Type*} (A : Lang α) : [] ∈ langStar A :=
  mem_langStar.mpr ⟨0, rfl⟩

/-- `A ⊆ A*`. -/
theorem subset_langStar {α : Type*} (A : Lang α) : A ⊆ langStar A := by
  intro w hw
  exact mem_langStar.mpr ⟨1, ⟨w, hw, [], rfl, (List.append_nil w).symm⟩⟩

/-- Additive exponent law `A^m · A^n = A^(m + n)`. -/
theorem langMul_langPow {α : Type*} (A : Lang α) :
    ∀ m n : ℕ, langMul (langPow A m) (langPow A n) = langPow A (m + n)
  | 0, n => by simp [langPow]
  | m + 1, n => by
    rw [langPow, langMul_assoc, langMul_langPow A m n]
    simp [Nat.succ_add, langPow]

/-- `langStar` is closed under concatenation: `A* · A* = A*`. -/
theorem langMul_langStar_self {α : Type*} (A : Lang α) :
    langMul (langStar A) (langStar A) = langStar A := by
  ext w
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨m, hm⟩ := mem_langStar.mp hu
    obtain ⟨n, hn⟩ := mem_langStar.mp hv
    refine mem_langStar.mpr ⟨m + n, ?_⟩
    rw [← langMul_langPow]
    exact ⟨u, hm, v, hn, rfl⟩
  · intro hw
    exact ⟨[], nil_mem_langStar A, w, hw, rfl⟩

/-- Kleene star fixed-point unfolding: `A* = {[]} ∪ A · A*`. -/
theorem langStar_eq_one_add_mul {α : Type*} (A : Lang α) :
    langStar A = langAdd langOne (langMul A (langStar A)) := by
  ext w
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := mem_langStar.mp hw
    cases k with
    | zero => exact Or.inl hk
    | succ k =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hk
      exact Or.inr ⟨u, hu, v, mem_langStar.mpr ⟨k, hv⟩, rfl⟩
  · rintro (hw | ⟨u, hu, v, hv, rfl⟩)
    · exact mem_langStar.mpr ⟨0, hw⟩
    · obtain ⟨k, hk⟩ := mem_langStar.mp hv
      exact mem_langStar.mpr ⟨k + 1, ⟨u, hu, v, hk, rfl⟩⟩

/-- Every word in `langPow A k` has length at least `k` whenever `[] ∉ A`. -/
theorem length_ge_of_mem_langPow {α : Type*} {A : Lang α} (hA : [] ∉ A) :
    ∀ {k : ℕ} {w : List α}, w ∈ langPow A k → k ≤ w.length
  | 0, _, _ => Nat.zero_le _
  | k + 1, w, hw => by
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    have hu_pos : 1 ≤ u.length := by
      cases u with
      | nil => exact False.elim (hA hu)
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hv_ge : k ≤ v.length := length_ge_of_mem_langPow hA hv
    rw [List.length_append]
    omega

/-! ## Section 2: Polynomial Language Expressions and Finite Systems -/

/-- Formal polynomial expressions over terminal alphabet `α` and `n` language variables `Fin n`. -/
inductive LangPoly (α : Type*) (n : ℕ) : Type _ where
  -- Constant empty language `∅`.
  | zero : LangPoly α n
  -- Constant unit language `{[]}`.
  | one : LangPoly α n
  -- Single terminal symbol `{[a]}`.
  | term (a : α) : LangPoly α n
  -- Language variable `X_i`.
  | var (i : Fin n) : LangPoly α n
  -- Union `p ∪ q`.
  | add (p q : LangPoly α n) : LangPoly α n
  -- Concatenation `p · q`.
  | mul (p q : LangPoly α n) : LangPoly α n
deriving DecidableEq

/-- Semantics of a polynomial expression `p` at variable assignment `X : Fin n → Lang α`. -/
def evalPoly {α : Type*} {n : ℕ} : LangPoly α n → (Fin n → Lang α) → Lang α
  | .zero, _ => langZero
  | .one, _ => langOne
  | .term a, _ => langChar a
  | .var i, X => X i
  | .add p q, X => langAdd (evalPoly p X) (evalPoly q X)
  | .mul p q, X => langMul (evalPoly p X) (evalPoly q X)

/-- A finite polynomial language-equation system `X_i = S i (X_0, ..., X_{n-1})`. -/
abbrev LangSys (α : Type*) (n : ℕ) : Type _ := Fin n → LangPoly α n

/-- Semantic one-step operator associated with a finite polynomial equation system `S`. -/
def evalSys {α : Type*} {n : ℕ} (S : LangSys α n) (X : Fin n → Lang α) : Fin n → Lang α :=
  fun i => evalPoly (S i) X

/-- Evaluation of a polynomial is monotone in the variable assignment `X`. -/
theorem evalPoly_mono {α : Type*} {n : ℕ} (p : LangPoly α n) :
    Monotone (evalPoly p) := by
  intro X Y hXY
  induction p with
  | zero => exact Set.Subset.rfl
  | one => exact Set.Subset.rfl
  | term _ => exact Set.Subset.rfl
  | var i => exact hXY i
  | add p q ihp ihq => exact langAdd_mono ihp ihq
  | mul p q ihp ihq => exact langMul_mono ihp ihq

/-- The semantic operator `evalSys S` of any polynomial system is monotone. -/
theorem evalSys_mono {α : Type*} {n : ℕ} (S : LangSys α n) :
    Monotone (evalSys S) :=
  fun _ _ hXY i => evalPoly_mono (S i) hXY

/-- Every polynomial expression is `ω`-continuous (preserves suprema of monotone `ℕ`-chains). -/
theorem evalPoly_iSup_chain {α : Type*} {n : ℕ} (p : LangPoly α n)
    {C : ℕ → Fin n → Lang α} (hC : Monotone C) :
    evalPoly p (⨆ k, C k) = ⨆ k, evalPoly p (C k) := by
  induction p with
  | zero =>
    ext w
    simp [evalPoly, langZero]
  | one =>
    ext w
    simp [evalPoly, langOne]
  | term a =>
    ext w
    simp [evalPoly, langChar]
  | var i =>
    ext w
    simp [evalPoly]
  | add p q ihp ihq =>
    change langAdd (evalPoly p (⨆ k, C k)) (evalPoly q (⨆ k, C k)) =
      ⨆ k, langAdd (evalPoly p (C k)) (evalPoly q (C k))
    rw [ihp, ihq]
    ext w
    simp only [mem_langAdd, Set.iSup_eq_iUnion, Set.mem_iUnion]
    constructor
    · rintro (⟨k, h⟩ | ⟨k, h⟩)
      · exact ⟨k, Or.inl h⟩
      · exact ⟨k, Or.inr h⟩
    · rintro ⟨k, h | h⟩
      · exact Or.inl ⟨k, h⟩
      · exact Or.inr ⟨k, h⟩
  | mul p q ihp ihq =>
    change langMul (evalPoly p (⨆ k, C k)) (evalPoly q (⨆ k, C k)) =
      ⨆ k, langMul (evalPoly p (C k)) (evalPoly q (C k))
    rw [ihp, ihq]
    exact langMul_iSup_chain
      (fun _ _ h => evalPoly_mono p (hC h))
      (fun _ _ h => evalPoly_mono q (hC h))

/-- **Ginsburg–Rice `ω`-Continuity (Scott Continuity on Chains):** for every finite polynomial
system `S` and every monotone `ℕ`-chain `C : ℕ → Fin n → Lang α`,
`evalSys S (⨆ k, C k) = ⨆ k, evalSys S (C k)`. -/
theorem gr62_evalSys_scott_continuous {α : Type*} {n : ℕ} (S : LangSys α n)
    {C : ℕ → Fin n → Lang α} (hC : Monotone C) :
    evalSys S (⨆ k, C k) = ⨆ k, evalSys S (C k) := by
  funext i
  rw [evalSys, evalPoly_iSup_chain (S i) hC]
  ext w
  simp [evalSys]

/-! ## Section 3: Kleene Iterates and Least Fixed Point (`lfpSys`) -/

/-- The `k`-th Kleene iterate `(evalSys S)^[k] ⊥` starting from the all-empty tuple `⊥`. -/
def iterSys {α : Type*} {n : ℕ} (S : LangSys α n) : ℕ → (Fin n → Lang α)
  | 0 => ⊥
  | k + 1 => evalSys S (iterSys S k)

/-- `iterSys S k` equals `(evalSys S)^[k] ⊥`. -/
theorem iterSys_eq_iterate {α : Type*} {n : ℕ} (S : LangSys α n) :
    ∀ k : ℕ, iterSys S k = (evalSys S)^[k] ⊥
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← iterSys_eq_iterate S k]
    rfl

/-- Adjacent Kleene iterates are ordered: `iterSys S k ≤ iterSys S (k + 1)`. -/
theorem iterSys_step_le {α : Type*} {n : ℕ} (S : LangSys α n) :
    ∀ k : ℕ, iterSys S k ≤ iterSys S (k + 1)
  | 0 => bot_le
  | k + 1 => evalSys_mono S (iterSys_step_le S k)

/-- The sequence of Kleene iterates `k ↦ iterSys S k` is a monotone `ℕ`-chain. -/
theorem iterSys_mono {α : Type*} {n : ℕ} (S : LangSys α n) :
    Monotone (iterSys S) :=
  monotone_nat_of_le_succ (iterSys_step_le S)

/-- The Kleene least fixed point of a finite polynomial system `S`:
`lfpSys S i = ⋃ k : ℕ, iterSys S k i`. -/
def lfpSys {α : Type*} {n : ℕ} (S : LangSys α n) : Fin n → Lang α :=
  ⨆ k : ℕ, iterSys S k

/-- Membership in `lfpSys S i` is membership in some finite Kleene iterate `iterSys S k i`. -/
theorem mem_lfpSys {α : Type*} {n : ℕ} (S : LangSys α n) (i : Fin n) (w : List α) :
    w ∈ lfpSys S i ↔ ∃ k : ℕ, w ∈ iterSys S k i := by
  simp [lfpSys]

/-- `lfpSys S` is a fixed point of `evalSys S`: `evalSys S (lfpSys S) = lfpSys S`. -/
theorem evalSys_lfpSys {α : Type*} {n : ℕ} (S : LangSys α n) :
    evalSys S (lfpSys S) = lfpSys S := by
  rw [lfpSys, gr62_evalSys_scott_continuous S (iterSys_mono S)]
  apply le_antisymm
  · refine iSup_le fun k => ?_
    exact le_iSup (iterSys S) (k + 1)
  · refine iSup_le fun k => ?_
    cases k with
    | zero => exact bot_le
    | succ k => exact le_iSup (fun m => evalSys S (iterSys S m)) k

/-- Every prefixed point `evalSys S X ≤ X` dominates all Kleene iterates `iterSys S k`. -/
theorem iterSys_le_of_prefix {α : Type*} {n : ℕ} (S : LangSys α n)
    {X : Fin n → Lang α} (hX : evalSys S X ≤ X) :
    ∀ k : ℕ, iterSys S k ≤ X
  | 0 => bot_le
  | k + 1 => (evalSys_mono S (iterSys_le_of_prefix S hX k)).trans hX

/-- `lfpSys S` is the least prefixed point of `evalSys S`. -/
theorem lfpSys_le_of_prefix {α : Type*} {n : ℕ} (S : LangSys α n)
    {X : Fin n → Lang α} (hX : evalSys S X ≤ X) :
    lfpSys S ≤ X :=
  iSup_le (iterSys_le_of_prefix S hX)

/-- `evalSys S` packaged as a Mathlib `OrderHom` on `Fin n → Lang α`. -/
def evalSysHom {α : Type*} {n : ℕ} (S : LangSys α n) :
    (Fin n → Lang α) →o (Fin n → Lang α) :=
  ⟨evalSys S, evalSys_mono S⟩

/-- **Kleene–Knaster–Tarski Identity (`gr62_lfp_eq_iSup_iter`):**
The Kleene supremum `lfpSys S = ⨆ k, (evalSys S)^[k] ⊥` satisfies the fixed-point equation,
minimality over all prefixed points, and exact equality with Mathlib's `OrderHom.lfp`. -/
theorem gr62_lfp_eq_iSup_iter {α : Type*} {n : ℕ} (S : LangSys α n) :
    lfpSys S = (⨆ k : ℕ, (evalSys S)^[k] ⊥) ∧
    evalSys S (lfpSys S) = lfpSys S ∧
    (∀ X, evalSys S X ≤ X → lfpSys S ≤ X) ∧
    lfpSys S = OrderHom.lfp (evalSysHom S) := by
  refine ⟨?_, evalSys_lfpSys S, fun X hX => lfpSys_le_of_prefix S hX, ?_⟩
  · funext i
    ext w
    simp [lfpSys, iterSys_eq_iterate]
  · apply le_antisymm
    · exact lfpSys_le_of_prefix S (OrderHom.map_lfp (evalSysHom S)).le
    · exact OrderHom.lfp_le (evalSysHom S) (evalSys_lfpSys S).le

/-! ## Section 4: Polynomial Helpers, Substitution, and Variable Lifting -/

/-- Encode a concrete word `w : List α` as a constant polynomial `LangPoly α n`. -/
def wordPoly {α : Type*} {n : ℕ} : List α → LangPoly α n
  | [] => .one
  | a :: w => .mul (.term a) (wordPoly w)

/-- `wordPoly w` evaluates to the singleton language `{w}` independently of `X`. -/
@[simp] theorem evalPoly_wordPoly {α : Type*} {n : ℕ} (w : List α) (X : Fin n → Lang α) :
    evalPoly (wordPoly w) X = {w} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change langMul (langChar a) (evalPoly (wordPoly w) X) = {a :: w}
    rw [ih]
    ext z
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [mem_langChar.mp hu, Set.mem_singleton_iff.mp hv]
      rfl
    · intro hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨[a], rfl, w, rfl, rfl⟩

/-- Finite sum of a list of polynomials `p₁ + p₂ + ⋯ + p_k`. -/
def sumPolyList {α : Type*} {n : ℕ} : List (LangPoly α n) → LangPoly α n
  | [] => .zero
  | p :: ps => .add p (sumPolyList ps)

/-- Membership in `evalPoly (sumPolyList ps) X` is membership in some summand `p ∈ ps`. -/
theorem mem_evalPoly_sumPolyList {α : Type*} {n : ℕ}
    (ps : List (LangPoly α n)) (X : Fin n → Lang α) (w : List α) :
    w ∈ evalPoly (sumPolyList ps) X ↔ ∃ p ∈ ps, w ∈ evalPoly p X := by
  induction ps with
  | nil => simp [sumPolyList, evalPoly]
  | cons p ps ih =>
    simp only [sumPolyList, evalPoly, mem_langAdd, ih, List.mem_cons, exists_eq_or_imp]

/-- Finite product of a list of polynomials `p₁ · p₂ · ⋯ · p_k`. -/
def prodPolyList {α : Type*} {n : ℕ} : List (LangPoly α n) → LangPoly α n
  | [] => .one
  | p :: ps => .mul p (prodPolyList ps)

/-- Simultaneous variable substitution into a polynomial expression. -/
def substPoly {α : Type*} {n m : ℕ} (σ : Fin n → LangPoly α m) :
    LangPoly α n → LangPoly α m
  | .zero => .zero
  | .one => .one
  | .term a => .term a
  | .var i => σ i
  | .add p q => .add (substPoly σ p) (substPoly σ q)
  | .mul p q => .mul (substPoly σ p) (substPoly σ q)

/-- Substitution commutes with polynomial evaluation. -/
theorem evalPoly_substPoly {α : Type*} {n m : ℕ} (σ : Fin n → LangPoly α m)
    (p : LangPoly α n) (X : Fin m → Lang α) :
    evalPoly (substPoly σ p) X = evalPoly p (fun i => evalPoly (σ i) X) := by
  induction p with
  | zero => rfl
  | one => rfl
  | term _ => rfl
  | var _ => rfl
  | add p q ihp ihq => simp only [substPoly, evalPoly, ihp, ihq]
  | mul p q ihp ihq => simp only [substPoly, evalPoly, ihp, ihq]

/-- Rename variables of a polynomial along a map `f : Fin n → Fin m`. -/
def mapVarsPoly {α : Type*} {n m : ℕ} (f : Fin n → Fin m) :
    LangPoly α n → LangPoly α m :=
  substPoly (fun i => .var (f i))

/-- Variable renaming pulls back evaluation along `f`. -/
theorem evalPoly_mapVarsPoly {α : Type*} {n m : ℕ} (f : Fin n → Fin m)
    (p : LangPoly α n) (X : Fin m → Lang α) :
    evalPoly (mapVarsPoly f p) X = evalPoly p (fun i => X (f i)) :=
  evalPoly_substPoly (fun i => .var (f i)) p X

/-! ## Section 5: Arden's Lemma and Sharpness Counterexample -/

/-- `A* · B` solves the linear language equation `X = A · X ∪ B`. -/
theorem arden_is_solution {α : Type*} (A B : Lang α) :
    langAdd (langMul A (langMul (langStar A) B)) B = langMul (langStar A) B := by
  calc
    langAdd (langMul A (langMul (langStar A) B)) B
        = langAdd B (langMul (langMul A (langStar A)) B) := by
          rw [langMul_assoc]
          exact Set.union_comm _ _
    _ = langAdd (langMul langOne B) (langMul (langMul A (langStar A)) B) := by
          rw [langMul_one_left]
    _ = langMul (langAdd langOne (langMul A (langStar A))) B := by
          rw [langMul_add_left]
    _ = langMul (langStar A) B := by
          rw [← langStar_eq_one_add_mul]

/-- Every prefixed point `A · X ∪ B ⊆ X` contains `A^k · B` for all `k`. -/
theorem langMul_langPow_subset_of_prefix {α : Type*} {A B X : Lang α}
    (hX : langAdd (langMul A X) B ⊆ X) :
    ∀ k : ℕ, langMul (langPow A k) B ⊆ X
  | 0 => by
    rw [langPow, langMul_one_left]
    exact Set.subset_union_right.trans hX
  | k + 1 => by
    rw [langPow, langMul_assoc]
    exact (langMul_mono Set.Subset.rfl (langMul_langPow_subset_of_prefix hX k)).trans
      (Set.subset_union_left.trans hX)

/-- `A* · B` is the least prefixed point of `X ↦ A · X ∪ B`. -/
theorem arden_least {α : Type*} {A B X : Lang α}
    (hX : langAdd (langMul A X) B ⊆ X) :
    langMul (langStar A) B ⊆ X := by
  rintro w ⟨u, hu, v, hv, rfl⟩
  obtain ⟨k, hk⟩ := mem_langStar.mp hu
  exact langMul_langPow_subset_of_prefix hX k ⟨u, hk, v, hv, rfl⟩

/-- When `[] ∉ A`, any solution `X = A · X ∪ B` is contained in `A* · B` (by strong induction on
word length). -/
theorem arden_le_of_nil_not_mem {α : Type*} {A B X : Lang α}
    (hA : [] ∉ A) (hX : X = langAdd (langMul A X) B) :
    X ⊆ langMul (langStar A) B := by
  suffices h : ∀ n : ℕ, ∀ w : List α, w.length = n → w ∈ X → w ∈ langMul (langStar A) B from
    fun w hw => h w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hw
    have hw' : w ∈ langAdd (langMul A X) B := hX ▸ hw
    rcases hw' with ⟨u, hu, v, hv, rfl⟩ | hwB
    · have hu_pos : 0 < u.length := by
        cases u with
        | nil => exact False.elim (hA hu)
        | cons _ _ => exact Nat.succ_pos _
      have hv_lt : v.length < n := by
        rw [← hlen, List.length_append]
        omega
      obtain ⟨s, hs, t, ht, rfl⟩ := ih v.length hv_lt v rfl hv
      have hus : u ++ s ∈ langStar A := by
        rw [langStar_eq_one_add_mul]
        exact Or.inr ⟨u, hu, s, hs, rfl⟩
      exact ⟨u ++ s, hus, t, ht, (List.append_assoc u s t).symm⟩
    · exact ⟨[], nil_mem_langStar A, w, hwB, rfl⟩

/-- **Arden's Lemma (`gr62_arden_lemma`):**
1. `A* · B` is always the least solution of `X = A · X ∪ B`.
2. If `[] ∉ A`, then `A* · B` is the *unique* solution of `X = A · X ∪ B`. -/
theorem gr62_arden_lemma {α : Type*} (A B : Lang α) :
    (langAdd (langMul A (langMul (langStar A) B)) B = langMul (langStar A) B ∧
      ∀ X, langAdd (langMul A X) B ⊆ X → langMul (langStar A) B ⊆ X) ∧
    ([] ∉ A → ∀ X, X = langAdd (langMul A X) B → X = langMul (langStar A) B) := by
  refine ⟨⟨arden_is_solution A B, fun _ hX => arden_least hX⟩, fun hA X hX => ?_⟩
  exact Set.Subset.antisymm (arden_le_of_nil_not_mem hA hX) (arden_least hX.symm.subset)

/-- **Sharpness Counterexample for Arden's Lemma:** when `A = {[]}` (so `[] ∈ A`) and `B = ∅`,
*every* language `X` satisfies `X = A · X ∪ B`, yielding infinitely many distinct solutions over
any nonempty alphabet (e.g., `α = Bool`). -/
theorem gr62_arden_not_unique_when_nil_mem {α : Type*} (X : Lang α) :
    X = langAdd (langMul langOne X) langZero := by
  rw [langMul_one_left]
  ext w
  simp [langAdd, langZero]

/-- Concrete witness over `Bool` that `X = {[]} · X ∪ ∅` has infinitely many distinct solutions
`{List.replicate k true}` for all `k : ℕ`. -/
theorem gr62_arden_infinitely_many_solutions :
    (∀ k : ℕ, ({List.replicate k true} : Lang Bool) =
      langAdd (langMul langOne ({List.replicate k true} : Lang Bool)) langZero) ∧
    Function.Injective (fun k : ℕ => ({List.replicate k true} : Lang Bool)) := by
  refine ⟨fun k => gr62_arden_not_unique_when_nil_mem _, ?_⟩
  intro k₁ k₂ h
  dsimp only at h
  have hmem : List.replicate k₁ true ∈ ({List.replicate k₂ true} : Lang Bool) := by
    rw [← h]
    rfl
  have heq : List.replicate k₁ true = List.replicate k₂ true := Set.mem_singleton_iff.mp hmem
  have hlen := congrArg List.length heq
  simpa using hlen

/-! ## Section 6: Guarded Polynomials and Unique Fixed Points -/

/-- A polynomial `p` is *strictly guarded* (produces at least one terminal before any variable
occurrence in every concatenation branch) when `IsGuardedPoly p` holds. -/
def IsGuardedPoly {α : Type*} {n : ℕ} : LangPoly α n → Prop
  | .zero => True
  | .one => True
  | .term _ => True
  | .var _ => False
  | .add p q => IsGuardedPoly p ∧ IsGuardedPoly q
  | .mul p q =>
      -- Either `p` is guarded and cannot derive `[]`, OR both `p` and `q` are guarded and
      -- `p` is nonempty-guarded. More simply, we track `NoNilPoly p` explicitly below.
      IsGuardedPoly p ∧ (IsGuardedPoly q ∨ p = .zero)

/-- Syntactic predicate ensuring `evalPoly p X` never contains the empty word `[]`, for any `X`. -/
def NoEmptyPoly {α : Type*} {n : ℕ} : LangPoly α n → Prop
  | .zero => True
  | .one => False
  | .term _ => True
  | .var _ => False
  | .add p q => NoEmptyPoly p ∧ NoEmptyPoly q
  | .mul p q => NoEmptyPoly p ∨ NoEmptyPoly q

/-- If `NoEmptyPoly p`, then `[] ∉ evalPoly p X` for every variable assignment `X`. -/
theorem nil_not_mem_evalPoly_of_noEmpty {α : Type*} {n : ℕ} {p : LangPoly α n}
    (hp : NoEmptyPoly p) (X : Fin n → Lang α) :
    [] ∉ evalPoly p X := by
  induction p with
  | zero => simp [evalPoly]
  | one => exact False.elim hp
  | term a => simp [evalPoly]
  | var i => exact False.elim hp
  | add p q ihp ihq =>
    rintro (h | h)
    · exact ihp hp.1 h
    · exact ihq hp.2 h
  | mul p q ihp ihq =>
    rintro ⟨u, hu, v, hv, hnil⟩
    have ⟨hu0, hv0⟩ := List.append_eq_nil_iff.mp hnil.symm
    subst hu0; subst hv0
    rcases hp with hp | hq
    · exact ihp hp hu
    · exact ihq hq hv

/-- Length-guarded polynomial syntax: every variable `var i` appears strictly after a `NoEmptyPoly`
prefix (Greibach / strict-prefix guardedness). -/
def StrictlyGuardedPoly {α : Type*} {n : ℕ} : LangPoly α n → Prop
  | .zero => True
  | .one => True
  | .term _ => True
  | .var _ => False
  | .add p q => StrictlyGuardedPoly p ∧ StrictlyGuardedPoly q
  | .mul p q =>
      (NoEmptyPoly p ∧ StrictlyGuardedPoly p) ∨
      (StrictlyGuardedPoly p ∧ StrictlyGuardedPoly q)

/-- Auxiliary lemma: if `X` and `Y` agree on all words of length `< m`, then every `NoEmptyPoly`
polynomial `p` evaluates identically on all words of length `≤ m`, and every `StrictlyGuardedPoly`
polynomial `p` evaluates identically on all words of length `≤ m`. -/
theorem evalPoly_eq_on_length_of_strictlyGuarded {α : Type*} {n : ℕ}
    {X Y : Fin n → Lang α} {m : ℕ}
    (hXY : ∀ i w, w.length < m → (w ∈ X i ↔ w ∈ Y i)) :
    ∀ {p : LangPoly α n}, StrictlyGuardedPoly p →
      ∀ w, w.length ≤ m → (w ∈ evalPoly p X ↔ w ∈ evalPoly p Y) := by
  intro p hp
  induction p with
  | zero => intro _ _; exact Iff.rfl
  | one => intro _ _; exact Iff.rfl
  | term _ => intro _ _; exact Iff.rfl
  | var _ => exact False.elim hp
  | add p q ihp ihq =>
    intro w hw
    exact or_congr (ihp hp.1 w hw) (ihq hp.2 w hw)
  | mul p q ihp ihq =>
    intro w hw
    rcases hp with ⟨hno, hgp⟩ | ⟨hgp, hgq⟩
    · constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        have hu_pos : 1 ≤ u.length := by
          cases u with
          | nil => exact False.elim (nil_not_mem_evalPoly_of_noEmpty hno X hu)
          | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hu_le : u.length ≤ m := by rw [List.length_append] at hw; omega
        have hv_lt : v.length < m := by rw [List.length_append] at hw; omega
        have huY : u ∈ evalPoly p Y := (ihp hgp u hu_le).mp hu
        have hvY : v ∈ evalPoly q Y := by
          have hq : ∀ r : LangPoly α n, ∀ z, z.length < m → (z ∈ evalPoly r X ↔ z ∈ evalPoly r Y) := by
            intro r
            induction r with
            | zero => intro _ _; exact Iff.rfl
            | one => intro _ _; exact Iff.rfl
            | term _ => intro _ _; exact Iff.rfl
            | var i => intro z hz; exact hXY i z hz
            | add r₁ r₂ ih₁ ih₂ => intro z hz; exact or_congr (ih₁ z hz) (ih₂ z hz)
            | mul r₁ r₂ ih₁ ih₂ =>
              intro z hz
              constructor
              · rintro ⟨a, ha, b, hb, rfl⟩
                rw [List.length_append] at hz
                exact ⟨a, (ih₁ a (by omega)).mp ha, b, (ih₂ b (by omega)).mp hb, rfl⟩
              · rintro ⟨a, ha, b, hb, rfl⟩
                rw [List.length_append] at hz
                exact ⟨a, (ih₁ a (by omega)).mpr ha, b, (ih₂ b (by omega)).mpr hb, rfl⟩
          exact (hq q v hv_lt).mp hv
        exact ⟨u, huY, v, hvY, rfl⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        have hu_pos : 1 ≤ u.length := by
          cases u with
          | nil => exact False.elim (nil_not_mem_evalPoly_of_noEmpty hno Y hu)
          | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hu_le : u.length ≤ m := by rw [List.length_append] at hw; omega
        have hv_lt : v.length < m := by rw [List.length_append] at hw; omega
        have huX : u ∈ evalPoly p X := (ihp hgp u hu_le).mpr hu
        have hvX : v ∈ evalPoly q X := by
          have hq : ∀ r : LangPoly α n, ∀ z, z.length < m → (z ∈ evalPoly r X ↔ z ∈ evalPoly r Y) := by
            intro r
            induction r with
            | zero => intro _ _; exact Iff.rfl
            | one => intro _ _; exact Iff.rfl
            | term _ => intro _ _; exact Iff.rfl
            | var i => intro z hz; exact hXY i z hz
            | add r₁ r₂ ih₁ ih₂ => intro z hz; exact or_congr (ih₁ z hz) (ih₂ z hz)
            | mul r₁ r₂ ih₁ ih₂ =>
              intro z hz
              constructor
              · rintro ⟨a, ha, b, hb, rfl⟩
                rw [List.length_append] at hz
                exact ⟨a, (ih₁ a (by omega)).mp ha, b, (ih₂ b (by omega)).mp hb, rfl⟩
              · rintro ⟨a, ha, b, hb, rfl⟩
                rw [List.length_append] at hz
                exact ⟨a, (ih₁ a (by omega)).mpr ha, b, (ih₂ b (by omega)).mpr hb, rfl⟩
          exact (hq q v hv_lt).mpr hv
        exact ⟨u, huX, v, hvX, rfl⟩
    · constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        rw [List.length_append] at hw
        exact ⟨u, (ihp hgp u (by omega)).mp hu, v, (ihq hgq v (by omega)).mp hv, rfl⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        rw [List.length_append] at hw
        exact ⟨u, (ihp hgp u (by omega)).mpr hu, v, (ihq hgq v (by omega)).mpr hv, rfl⟩

/-- A finite polynomial system `S` is strictly guarded (Greibach-guarded) if every component
polynomial `S i` satisfies `StrictlyGuardedPoly (S i)`. -/
def StrictlyGuardedSys {α : Type*} {n : ℕ} (S : LangSys α n) : Prop :=
  ∀ i : Fin n, StrictlyGuardedPoly (S i)

/-- **Unique Fixed Point for Strictly Guarded Systems:** if `S` is strictly guarded (for example,
in Greibach normal form or `ε`-free right-linear form), then `lfpSys S` is the *unique* fixed
point of `evalSys S`. -/
theorem unique_fixpoint_of_strictlyGuarded {α : Type*} {n : ℕ} {S : LangSys α n}
    (hS : StrictlyGuardedSys S) {X : Fin n → Lang α} (hX : evalSys S X = X) :
    X = lfpSys S := by
  have hmem : ∀ m : ℕ, ∀ i w, w.length ≤ m → (w ∈ X i ↔ w ∈ lfpSys S i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i w hw
      have hlt : ∀ j z, z.length < m → (z ∈ X j ↔ z ∈ lfpSys S j) := fun j z hz =>
        ih z.length hz j z (Nat.le_refl _)
      have heq := evalPoly_eq_on_length_of_strictlyGuarded hlt (hS i) w hw
      have hXi : evalPoly (S i) X = X i := congrFun hX i
      have hLi : evalPoly (S i) (lfpSys S) = lfpSys S i := congrFun (evalSys_lfpSys S) i
      rw [hXi, hLi] at heq
      exact heq
  funext i
  ext w
  exact hmem w.length i w (Nat.le_refl _)

end PNP.GR62LanguageEquationSystemCore

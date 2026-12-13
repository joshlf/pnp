/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DPR24KNNAndCircuitBridges
import PNP.NearMaxCircuitAndLinearBounds
import PNP.CK14SharpSATCountTheorem
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sakai–Seto–Tamaki–Teruyama (`TR15-136` / `MFCS '16 §§3–4`): Weighted `SYM ◦ AND_k` Circuit Core

Formalizes the syntax, canonical literal/term normalization, restriction algebra, counting bounds
(`Facts 3.2 & 3.3`), and structural embeddings for depth-2 circuits with a weighted symmetric gate
at the top and bounded-fan-in `AND` gates at the bottom (`g ∘ AND_k(n, m, w)`), from:

* Takayuki Sakai, Kazuhisa Seto, Suguru Tamaki, & Junichi Teruyama,
  *"A Satisfiability Algorithm for Depth-2 Circuits with a Symmetric Gate at the Top and AND Gates at
  the Bottom"* (*ECCC TR15-136*, 2015, `https://eccc.weizmann.ac.il/report/2015/136/`);
* Expanded version: *"Bounded Depth Circuits with Weighted Symmetric Gates: Satisfiability, Lower
  Bounds and Compression"* (*MFCS 2016*, `doi:10.4230/LIPIcs.MFCS.2016.82`; *JCSS* 2019,
  `doi:10.1016/j.jcss.2019.04.004`).

## Contents

1. **Canonical Terms & Literal Normalization (`CanonTerm`, `normalizeTerm`):**
   - Represents raw conjunction terms `RawTerm n` and canonical sorted variable-disjoint terms
     `CanonTerm n`, merging duplicate literals and rejecting contradictory pairs (`x_i ∧ ¬x_i`).
   - Proves exact evaluation preservation under `normalizeTerm` and `restrictTermVar` /
     `restrictTermList`.
2. **Canonical `g ∘ AND_k(n, m, w)` Circuits & `Fact 3.3`:**
   - Defines `RawSymAndCircuit n` and canonical `CanonSymAndCircuit n` (strictly ordered nonempty
     terms, merged weights, zero-weight pruning, constant weight `w₀`), with `InSymAndClass`.
   - Proves `Fact 3.3` (`fact3_3_restriction_in_class`): every restriction `C|_ρ` over `n'`
     remaining variables has weight bound `(m + 1) · w` and normalized term count at most `min m m'`.
3. **Subcircuit Enumeration & `Fact 3.2` (`fact3_2_class_card_le`):**
   - Establishes the exact bijection `CanonTerm n ≃ (Fin n → Option Bool)`, proves
     `#{t : CanonTerm n | t.width ≤ k} = ∑ i ≤ k, 2^i * C(n, i) ≤ (k + 1) * (2n)^k` (under
     `1 ≤ n ∨ k = 0`, including `0^0 = 1` at `k = 0`), constructs a strictly sorted canonical
     circuit enumerator `enumerateCircuits`, and proves `Fact 3.2` along with the refutation of
     omitting the `2^{ℓ-1}` sign factor (`[SSTT-P2-1]`).
4. **Live `DPR24` & `B2Circuit` Bridges:**
   - Semantic maps `CanonTerm ↔ DPR24.AndClause`, `DPR24.SymAndCircuit → CanonSymAndCircuit`,
     and a constructive `B2Circuit` compiler (`symAndToB2Circuit`) preserving `WellFormed`,
     `varCount`, evaluation, and `#SAT` count (`CK14SharpSATCountTheorem.exactB2SatCard`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SakaiSymAndCircuitCore

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds
open PNP.CK14SharpSATCountTheorem (assignToWord exactB2SatCard lookup_assignToWord assignToWord_length)

/-! ## Section 1: Raw Terms, Canonical Sorted Terms, & Restriction -/

section Terms

/-- Boolean literal `(v, pol)` on `Fin n` (`true` for `x_v`, `false` for `¬x_v`). -/
abbrev RawLit (n : Nat) := Fin n × Bool

/-- Raw conjunction term as an arbitrary list of Boolean literals over `Fin n`. -/
abbrev RawTerm (n : Nat) := List (RawLit n)

/-- Evaluate a `RawTerm n` on Boolean assignment `x : Fin n → Bool`. -/
def evalRawTerm {n : Nat} (t : RawTerm n) (x : Fin n → Bool) : Bool :=
  t.all fun p => x p.1 == p.2

/-- Evaluates `evalRawTerm` on `[]` to `true`. -/
@[simp] theorem evalRawTerm_nil {n : Nat} (x : Fin n → Bool) :
    evalRawTerm ([] : RawTerm n) x = true := rfl

/-- Evaluates `evalRawTerm` on `p :: ts`. -/
@[simp] theorem evalRawTerm_cons {n : Nat} (p : RawLit n) (ts : RawTerm n) (x : Fin n → Bool) :
    evalRawTerm (p :: ts) x = ((x p.1 == p.2) && evalRawTerm ts x) := rfl

/-- Boolean check that a literal list has strictly increasing variable indices. -/
def isSortedTerm {n : Nat} : List (RawLit n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.1 < b.1) && isSortedTerm (b :: rest)

private theorem isSortedTerm_tail {n : Nat} {a : RawLit n} {rest : List (RawLit n)}
    (h : isSortedTerm (a :: rest) = true) : isSortedTerm rest = true := by
  cases rest with
  | nil => rfl
  | cons b tl =>
      simp only [isSortedTerm, Bool.and_eq_true] at h
      exact h.2

private theorem isSortedTerm_iff_pairwise {n : Nat} (xs : List (RawLit n)) :
    isSortedTerm xs = true ↔ xs.Pairwise (fun a b => a.1 < b.1) := by
  induction xs with
  | nil => simp [isSortedTerm]
  | cons a rest ih =>
      cases rest with
      | nil => simp [isSortedTerm]
      | cons b tl =>
          simp only [isSortedTerm, Bool.and_eq_true, decide_eq_true_eq]
          rw [ih]
          constructor
          · rintro ⟨hab, hp⟩
            refine List.Pairwise.cons (fun c hc => ?_) hp
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact hab
            · exact lt_trans hab ((List.pairwise_cons.mp hp).1 c hmem)
          · intro hp
            have hpc := List.pairwise_cons.mp hp
            exact ⟨hpc.1 b List.mem_cons_self, hpc.2⟩

/-- Canonical satisfiable conjunction term: strictly sorted list of variable-distinct literals. -/
structure CanonTerm (n : Nat) where
  -- Sorted literal list `(var, polarity)`.
  lits : List (RawLit n)
  -- Proof that variable indices strictly increase along `lits`.
  sorted : isSortedTerm lits = true
  deriving DecidableEq, Repr

/-- Extensionality for `CanonTerm n`. -/
@[ext] theorem CanonTerm.ext {n : Nat} {t₁ t₂ : CanonTerm n} (h : t₁.lits = t₂.lits) :
    t₁ = t₂ := by
  cases t₁; cases t₂; simp only [CanonTerm.mk.injEq]; exact h

/-- Empty canonical term (constant `1`). -/
def CanonTerm.empty (n : Nat) : CanonTerm n := ⟨[], rfl⟩

/-- Number of literals (fan-in / width `|t|`) in a canonical term. -/
def CanonTerm.width {n : Nat} (t : CanonTerm n) : Nat := t.lits.length

/-- Evaluate a `CanonTerm n` on `x : Fin n → Bool`. -/
def CanonTerm.eval {n : Nat} (t : CanonTerm n) (x : Fin n → Bool) : Bool :=
  evalRawTerm t.lits x

/-- List of variable indices appearing in `t : CanonTerm n`. -/
def CanonTerm.vars {n : Nat} (t : CanonTerm n) : List (Fin n) :=
  t.lits.map Prod.fst

/-- Boolean membership test for variable `v` in `t : CanonTerm n`. -/
def CanonTerm.memVar {n : Nat} (t : CanonTerm n) (v : Fin n) : Bool :=
  t.lits.any fun p => p.1 == v

/-- Finset of variables appearing in `t : CanonTerm n`. -/
def CanonTerm.varSet {n : Nat} (t : CanonTerm n) : Finset (Fin n) :=
  t.vars.toFinset

/-- Evaluates `CanonTerm.empty` to `true` on every assignment. -/
@[simp] theorem CanonTerm.eval_empty {n : Nat} (x : Fin n → Bool) :
    (CanonTerm.empty n).eval x = true := rfl

/-- `t.memVar v = true` iff some `(v, b)` lies in `t.lits`. -/
theorem CanonTerm.memVar_iff {n : Nat} (t : CanonTerm n) (v : Fin n) :
    t.memVar v = true ↔ ∃ b : Bool, (v, b) ∈ t.lits := by
  simp only [CanonTerm.memVar, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨u, b⟩, hm, rfl⟩; exact ⟨b, hm⟩
  · rintro ⟨b, hm⟩; exact ⟨(v, b), hm, rfl⟩

/-- `v ∈ t.varSet` iff `t.memVar v = true`. -/
theorem CanonTerm.mem_varSet_iff {n : Nat} (t : CanonTerm n) (v : Fin n) :
    v ∈ t.varSet ↔ t.memVar v = true := by
  simp only [CanonTerm.varSet, CanonTerm.vars, List.mem_toFinset, List.mem_map,
    CanonTerm.memVar_iff]
  constructor
  · rintro ⟨⟨u, b⟩, hm, rfl⟩; exact ⟨b, hm⟩
  · rintro ⟨b, hm⟩; exact ⟨(v, b), hm, rfl⟩

/-- If `v ∈ t.vars` then `v` appears in `t.lits` with some polarity. -/
theorem CanonTerm.mem_vars_iff {n : Nat} (t : CanonTerm n) (v : Fin n) :
    v ∈ t.vars ↔ t.memVar v = true := by
  rw [← CanonTerm.mem_varSet_iff]; simp [CanonTerm.varSet]

/-- Variable list `t.vars` is strictly increasing and duplicate-free. -/
theorem CanonTerm.vars_nodup {n : Nat} (t : CanonTerm n) : t.vars.Nodup := by
  have hp := (isSortedTerm_iff_pairwise t.lits).mp t.sorted
  have hpw : t.vars.Pairwise (· < ·) := by
    dsimp only [CanonTerm.vars]
    exact List.pairwise_map.mpr (hp.imp fun h => h)
  exact hpw.imp fun h => ne_of_lt h

/-- `t.varSet.card` equals `t.width`. -/
theorem CanonTerm.card_varSet {n : Nat} (t : CanonTerm n) :
    t.varSet.card = t.width := by
  rw [CanonTerm.varSet, List.toFinset_card_of_nodup t.vars_nodup]
  exact List.length_map _

/-- Compare two literal lists lexicographically `(var asc, pol false < true)`. -/
def rawTermCmp {n : Nat} : List (RawLit n) → List (RawLit n) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (v₁, b₁) :: xs, (v₂, b₂) :: ys =>
      if v₁ < v₂ then .lt
      else if v₂ < v₁ then .gt
      else if !b₁ && b₂ then .lt
      else if b₁ && !b₂ then .gt
      else rawTermCmp xs ys

/-- Computable strict total ordering on `CanonTerm n`. -/
def canonTermCmp {n : Nat} (t₁ t₂ : CanonTerm n) : Ordering :=
  rawTermCmp t₁.lits t₂.lits

instance {n : Nat} : Ord (CanonTerm n) where
  compare := canonTermCmp

private theorem rawTermCmp_refl {n : Nat} (xs : List (RawLit n)) :
    rawTermCmp xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
      rcases p with ⟨v, b⟩
      simp only [rawTermCmp]
      have hlt : ¬(v < v) := lt_irrefl v
      cases b <;> simp [hlt, ih]

private theorem rawTermCmp_eq_iff {n : Nat} (xs ys : List (RawLit n)) :
    rawTermCmp xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [rawTermCmp]
  | cons p xs ih =>
      cases ys with
      | nil => simp [rawTermCmp]
      | cons q ys =>
          rcases p with ⟨v₁, b₁⟩
          rcases q with ⟨v₂, b₂⟩
          simp only [rawTermCmp]
          by_cases h12 : v₁ < v₂
          · have hne : v₁ ≠ v₂ := ne_of_lt h12
            simp [h12, hne]
          · by_cases h21 : v₂ < v₁
            · have hne : v₁ ≠ v₂ := ne_of_gt h21
              simp [h12, h21, hne]
            · have hv : v₁ = v₂ := le_antisymm (le_of_not_gt h21) (le_of_not_gt h12)
              subst hv
              cases b₁ <;> cases b₂ <;> simp [h12, ih ys]

private theorem rawTermCmp_antisymm {n : Nat} (xs ys : List (RawLit n)) :
    rawTermCmp xs ys = (rawTermCmp ys xs).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons p xs ih =>
      cases ys with
      | nil => rfl
      | cons q ys =>
          rcases p with ⟨v₁, b₁⟩
          rcases q with ⟨v₂, b₂⟩
          simp only [rawTermCmp]
          by_cases h12 : v₁ < v₂
          · have h21 : ¬(v₂ < v₁) := not_lt_of_gt h12
            simp [h12, h21, Ordering.swap]
          · by_cases h21 : v₂ < v₁
            · simp [h12, h21, Ordering.swap]
            · cases b₁ <;> cases b₂ <;> simp [h12, h21, ih ys, Ordering.swap]

private theorem rawTermCmp_trans {n : Nat} {xs ys zs : List (RawLit n)}
    (h₁ : rawTermCmp xs ys = .lt) (h₂ : rawTermCmp ys zs = .lt) :
    rawTermCmp xs zs = .lt := by
  induction xs generalizing ys zs with
  | nil =>
      cases ys with
      | nil => simp [rawTermCmp] at h₁
      | cons _ _ =>
          cases zs with
          | nil => simp [rawTermCmp] at h₂
          | cons _ _ => rfl
  | cons p xs ih =>
      cases ys with
      | nil => simp [rawTermCmp] at h₁
      | cons q ys =>
          cases zs with
          | nil => simp [rawTermCmp] at h₂
          | cons r zs =>
              rcases p with ⟨v₁, b₁⟩
              rcases q with ⟨v₂, b₂⟩
              rcases r with ⟨v₃, b₃⟩
              simp only [rawTermCmp] at h₁ h₂ ⊢
              by_cases h12 : v₁ < v₂
              · by_cases h23 : v₂ < v₃
                · simp [show v₁ < v₃ from lt_trans h12 h23]
                · by_cases h32 : v₃ < v₂
                  · simp [h23, h32] at h₂
                  · have hv23 : v₂ = v₃ := le_antisymm (le_of_not_gt h32) (le_of_not_gt h23)
                    subst hv23; simp [h12]
              · by_cases h21 : v₂ < v₁
                · simp [h12, h21] at h₁
                · have hv12 : v₁ = v₂ := le_antisymm (le_of_not_gt h21) (le_of_not_gt h12)
                  subst hv12
                  by_cases h23 : v₁ < v₃
                  · simp [h23]
                  · by_cases h32 : v₃ < v₁
                    · simp [h23, h32] at h₂
                    · have hv13 : v₁ = v₃ := le_antisymm (le_of_not_gt h32) (le_of_not_gt h23)
                      subst hv13
                      simp only [lt_irrefl, ↓reduceIte] at h₁ h₂ ⊢
                      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at h₁ h₂ ⊢
                      · exact ih h₁ h₂
                      · exact ih h₁ h₂

/-- `canonTermCmp` is a lawful `TransOrd` comparator on `CanonTerm n`. -/
theorem canonTermCmp_eq_iff {n : Nat} (t₁ t₂ : CanonTerm n) :
    canonTermCmp t₁ t₂ = .eq ↔ t₁ = t₂ := by
  dsimp only [canonTermCmp]
  rw [rawTermCmp_eq_iff]
  exact ⟨fun h => CanonTerm.ext h, fun h => congrArg CanonTerm.lits h⟩

/-- `canonTermCmp` swap symmetry. -/
theorem canonTermCmp_swap {n : Nat} (t₁ t₂ : CanonTerm n) :
    canonTermCmp t₁ t₂ = (canonTermCmp t₂ t₁).swap :=
  rawTermCmp_antisymm t₁.lits t₂.lits

/-- `canonTermCmp` transitivity for `.lt`. -/
theorem canonTermCmp_lt_trans {n : Nat} {t₁ t₂ t₃ : CanonTerm n}
    (h₁ : canonTermCmp t₁ t₂ = .lt) (h₂ : canonTermCmp t₂ t₃ = .lt) :
    canonTermCmp t₁ t₃ = .lt :=
  rawTermCmp_trans h₁ h₂

private def toCanon? {n : Nat} (ys : List (RawLit n)) : Option (CanonTerm n) :=
  if h : isSortedTerm ys = true then some ⟨ys, h⟩ else none

private theorem toCanon?_of_sorted {n : Nat} {ys : List (RawLit n)} (h : isSortedTerm ys = true) :
    toCanon? ys = some ⟨ys, h⟩ := by
  simp [toCanon?, h]

private def insertLitList {n : Nat} (v : Fin n) (b : Bool) :
    List (RawLit n) → Option (List (RawLit n))
  | [] => some [(v, b)]
  | (u, c) :: rest =>
      if v < u then some ((v, b) :: (u, c) :: rest)
      else if v == u then if b == c then some ((u, c) :: rest) else none
      else
        match insertLitList v b rest with
        | none => none
        | some rest' => some ((u, c) :: rest')

private theorem insertLitList_mem {n : Nat} (v : Fin n) (b : Bool)
    (xs : List (RawLit n)) {ys : List (RawLit n)} (hy : insertLitList v b xs = some ys) :
    ∀ q ∈ ys, q = (v, b) ∨ q ∈ xs := by
  induction xs generalizing ys with
  | nil =>
      simp only [insertLitList, Option.some.injEq] at hy
      subst hy
      intro q hq; simp only [List.mem_singleton] at hq; exact Or.inl hq
  | cons p rest ih =>
      rcases p with ⟨u, c⟩
      simp only [insertLitList] at hy
      by_cases h1 : v < u
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hy; subst hy
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl rfl
        · exact Or.inr hq'
      · by_cases h2 : v = u
        · subst h2
          simp only [h1, ↓reduceIte, beq_self_eq_true] at hy
          by_cases h3 : b = c
          · subst h3; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
            subst hy; intro q hq; exact Or.inr hq
          · have hbf : (b == c) = false := beq_false_of_ne h3
            simp [hbf] at hy
        · have hvf : (v == u) = false := beq_false_of_ne h2
          simp only [h1, ↓reduceIte, hvf, Bool.false_eq_true] at hy
          cases hrest : insertLitList v b rest with
          | none => rw [hrest] at hy; cases hy
          | some rest' =>
              rw [hrest] at hy
              simp only [Option.some.injEq] at hy
              subst hy
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact Or.inr List.mem_cons_self
              · rcases ih hrest q hq' with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem insertLitList_sorted {n : Nat} (v : Fin n) (b : Bool)
    (xs : List (RawLit n)) (hs : isSortedTerm xs = true) {ys : List (RawLit n)}
    (hy : insertLitList v b xs = some ys) :
    isSortedTerm ys = true ∧ ys.length ≤ xs.length + 1 ∧
      ∀ x : Fin n → Bool, evalRawTerm ys x = ((x v == b) && evalRawTerm xs x) := by
  induction xs generalizing ys with
  | nil =>
      simp only [insertLitList, Option.some.injEq] at hy
      subst hy
      refine ⟨rfl, by simp, fun x => by simp⟩
  | cons p rest ih =>
      rcases p with ⟨u, c⟩
      simp only [insertLitList] at hy
      by_cases hvu : v < u
      · simp only [hvu, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        refine ⟨?_, by simp, fun x => rfl⟩
        simp only [isSortedTerm, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hvu, hs⟩
      · by_cases hveq : v = u
        · subst hveq
          simp only [hvu, ↓reduceIte, beq_self_eq_true] at hy
          by_cases hbc : b = c
          · subst hbc
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
            subst hy
            refine ⟨hs, by simp, fun x => ?_⟩
            simp only [evalRawTerm_cons]
            cases x v <;> cases b <;> rfl
          · have hbf : (b == c) = false := beq_false_of_ne hbc
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy
            cases hy
        · have hvf : (v == u) = false := beq_false_of_ne hveq
          simp only [hvu, ↓reduceIte, hvf, Bool.false_eq_true] at hy
          cases hrest' : insertLitList v b rest with
          | none => rw [hrest'] at hy; cases hy
          | some rest' =>
              rw [hrest'] at hy
              simp only [Option.some.injEq] at hy
              subst hy
              obtain ⟨hs', hlen', hev'⟩ := ih (isSortedTerm_tail hs) hrest'
              have huv : u < v := lt_of_le_of_ne (Nat.le_of_not_lt hvu) (Ne.symm hveq)
              have hmem := insertLitList_mem v b rest hrest'
              have hhead : isSortedTerm ((u, c) :: rest') = true := by
                have hp_rest : rest'.Pairwise (fun a b => a.1 < b.1) :=
                  (isSortedTerm_iff_pairwise rest').mp hs'
                have hp_orig : ((u, c) :: rest).Pairwise (fun a b => a.1 < b.1) :=
                  (isSortedTerm_iff_pairwise ((u, c) :: rest)).mp hs
                rw [isSortedTerm_iff_pairwise, List.pairwise_cons]
                refine ⟨fun q hq => ?_, hp_rest⟩
                rcases hmem q hq with rfl | hm
                · exact huv
                · exact (List.pairwise_cons.mp hp_orig).1 q hm
              refine ⟨hhead, by simp only [List.length_cons] at hlen' ⊢; omega, fun x => ?_⟩
              simp only [evalRawTerm_cons, hev' x]
              cases x v == b <;> cases x u == c <;> simp

private theorem insertLitList_none {n : Nat} (v : Fin n) (b : Bool) (xs : List (RawLit n))
    (hs : isSortedTerm xs = true) (hn : insertLitList v b xs = none) (x : Fin n → Bool) :
    ((x v == b) && evalRawTerm xs x) = false := by
  induction xs with
  | nil => simp [insertLitList] at hn
  | cons p rest ih =>
      rcases p with ⟨u, c⟩
      simp only [insertLitList] at hn
      by_cases hvu : v < u
      · simp [hvu] at hn
      · by_cases hveq : v = u
        · subst hveq
          simp only [hvu, ↓reduceIte, beq_self_eq_true] at hn
          by_cases hbc : b = c
          · subst hbc; simp at hn
          · simp only [evalRawTerm_cons]
            cases hxv : x v <;> cases b <;> cases c <;> simp_all
        · have hvf : (v == u) = false := beq_false_of_ne hveq
          simp only [hvu, ↓reduceIte, hvf, Bool.false_eq_true] at hn
          cases hrest : insertLitList v b rest with
          | none =>
              have hr := ih (isSortedTerm_tail hs) hrest
              simp only [evalRawTerm_cons]
              cases hxv : x v == b <;> cases hxu : x u == c <;> simp_all
          | some _ => rw [hrest] at hn; cases hn

private def insertLitCanon {n : Nat} (v : Fin n) (b : Bool) (ct : CanonTerm n) :
    Option (CanonTerm n) :=
  match insertLitList v b ct.lits with
  | none => none
  | some ys => toCanon? ys

private theorem insertLitCanon_spec {n : Nat} (v : Fin n) (b : Bool) (ct : CanonTerm n)
    (x : Fin n → Bool) :
    match insertLitCanon v b ct with
    | none => ((x v == b) && ct.eval x) = false
    | some ct' => ct'.eval x = ((x v == b) && ct.eval x) ∧ ct'.width ≤ ct.width + 1 := by
  dsimp only [insertLitCanon]
  cases h : insertLitList v b ct.lits with
  | none => exact insertLitList_none v b ct.lits ct.sorted h x
  | some ys =>
      dsimp only
      have hs := insertLitList_sorted v b ct.lits ct.sorted h
      rw [toCanon?_of_sorted hs.1]
      exact ⟨hs.2.2 x, hs.2.1⟩

/-- Normalize a `RawTerm n` into `Option (CanonTerm n)` (`none` means contradictory/unsatisfiable),
merging duplicate literals and sorting strictly by variable index (`[SSTT-E4]`). -/
def normalizeTerm {n : Nat} : RawTerm n → Option (CanonTerm n)
  | [] => some (CanonTerm.empty n)
  | (v, b) :: rest =>
      match normalizeTerm rest with
      | none => none
      | some ct => insertLitCanon v b ct

/-- Exact specification of `normalizeTerm`: semantic equivalence and width non-expansion. -/
theorem normalizeTerm_spec {n : Nat} (t : RawTerm n) (x : Fin n → Bool) :
    match normalizeTerm t with
    | none => evalRawTerm t x = false
    | some ct => ct.eval x = evalRawTerm t x ∧ ct.width ≤ t.length := by
  induction t with
  | nil => simp [normalizeTerm, CanonTerm.empty, CanonTerm.eval, CanonTerm.width]
  | cons p rest ih =>
      rcases p with ⟨v, b⟩
      dsimp only [normalizeTerm]
      cases hrest : normalizeTerm rest with
      | none =>
          dsimp only
          rw [hrest] at ih
          simp [evalRawTerm_cons, ih]
      | some ct =>
          dsimp only
          rw [hrest] at ih
          have hi := insertLitCanon_spec v b ct x
          cases hins : insertLitCanon v b ct with
          | none =>
              dsimp only
              rw [hins] at hi
              simp only [evalRawTerm_cons, ← ih.1]
              exact hi
          | some ct' =>
              dsimp only
              rw [hins] at hi
              refine ⟨?_, ?_⟩
              · rw [hi.1, evalRawTerm_cons, ih.1]
              · have h1 := hi.2; have h2 := ih.2
                simp only [List.length_cons]
                omega

private def eraseVarSorted {n : Nat} (v : Fin n) (val : Bool) :
    List (RawLit n) → Option (List (RawLit n))
  | [] => some []
  | (u, b) :: rest =>
      if u == v then
        if b == val then some rest else none
      else
        match eraseVarSorted v val rest with
        | none => none
        | some rest' => some ((u, b) :: rest')

private theorem evalRawTerm_update_of_lt {n : Nat} (u : Fin n) (val : Bool)
    (xs : List (RawLit n)) (hlt : ∀ q ∈ xs, u < q.1) (x : Fin n → Bool) :
    evalRawTerm xs (Function.update x u val) = evalRawTerm xs x := by
  induction xs with
  | nil => rfl
  | cons q tl ih =>
      rcases q with ⟨u0, b0⟩
      have hne : u0 ≠ u := ne_of_gt (hlt (u0, b0) List.mem_cons_self)
      simp only [evalRawTerm_cons, Function.update_of_ne hne,
        ih (fun r hr => hlt r (List.mem_cons_of_mem _ hr))]

private theorem eraseVarSorted_spec {n : Nat} (v : Fin n) (val : Bool) (xs : List (RawLit n))
    (hs : isSortedTerm xs = true) :
    match eraseVarSorted v val xs with
    | none => ∀ x : Fin n → Bool, evalRawTerm xs (Function.update x v val) = false
    | some ys =>
        isSortedTerm ys = true ∧
        (∀ q ∈ ys, q ∈ xs ∧ q.1 ≠ v) ∧
        (ys.length = if xs.any (fun p => p.1 == v) then xs.length - 1 else xs.length) ∧
        (∀ x : Fin n → Bool, evalRawTerm ys x = evalRawTerm xs (Function.update x v val)) := by
  induction xs with
  | nil => simp [eraseVarSorted, isSortedTerm]
  | cons p rest ih =>
      rcases p with ⟨u, b⟩
      have hpw := (isSortedTerm_iff_pairwise ((u, b) :: rest)).mp hs
      have htail := isSortedTerm_tail hs
      have ih_t := ih htail
      dsimp only [eraseVarSorted]
      by_cases huv : u = v
      · subst huv
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hbv : b = val
        · subst hbv
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨htail, fun q hq => ⟨List.mem_cons_of_mem _ hq, ?_⟩, ?_, fun x => ?_⟩
          · exact ne_of_gt ((List.pairwise_cons.mp hpw).1 q hq)
          · simp
          · simp only [evalRawTerm_cons, Function.update_self, beq_self_eq_true, Bool.true_and]
            exact (evalRawTerm_update_of_lt u b rest (List.pairwise_cons.mp hpw).1 x).symm
        · have hbf : (b == val) = false := beq_false_of_ne hbv
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          intro x
          simp only [evalRawTerm_cons, Function.update_self]
          cases b <;> cases val <;> simp_all
      · have huf : (u == v) = false := beq_false_of_ne huv
        simp only [huf, Bool.false_eq_true, ↓reduceIte]
        cases hes : eraseVarSorted v val rest with
        | none =>
            rw [hes] at ih_t
            intro x
            simp only [evalRawTerm_cons, ih_t x, Bool.and_false]
        | some ys' =>
            rw [hes] at ih_t
            obtain ⟨hys', hmem', hlen', hev'⟩ := ih_t
            have hhead : isSortedTerm ((u, b) :: ys') = true := by
              rw [isSortedTerm_iff_pairwise, List.pairwise_cons]
              refine ⟨fun q hq => ?_, (isSortedTerm_iff_pairwise ys').mp hys'⟩
              exact (List.pairwise_cons.mp hpw).1 q (hmem' q hq).1
            refine ⟨hhead, fun q hq => ?_, ?_, fun x => ?_⟩
            · rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨List.mem_cons_self, huv⟩
              · exact ⟨List.mem_cons_of_mem _ (hmem' q hq').1, (hmem' q hq').2⟩
            · simp only [List.length_cons, List.any_cons, huf, Bool.false_or]
              split_ifs at hlen' ⊢ with hany
              · have hpos : 0 < rest.length := by
                  cases rest with
                  | nil => simp at hany
                  | cons _ _ => simp
                omega
              · omega
            · simp only [evalRawTerm_cons, Function.update_of_ne huv, hev' x]

/-- Restrict a `CanonTerm n` by setting variable `v` to `val` (`none` means constant `false`). -/
def restrictTermVar {n : Nat} (v : Fin n) (val : Bool) (t : CanonTerm n) : Option (CanonTerm n) :=
  match eraseVarSorted v val t.lits with
  | none => none
  | some ys => toCanon? ys

/-- Exact specification of `restrictTermVar`: semantic agreement, variable removal, and width drop. -/
theorem restrictTermVar_spec {n : Nat} (v : Fin n) (val : Bool) (t : CanonTerm n) :
    match restrictTermVar v val t with
    | none => ∀ x : Fin n → Bool, t.eval (Function.update x v val) = false
    | some t' =>
        (∀ x : Fin n → Bool, t'.eval x = t.eval (Function.update x v val)) ∧
        t'.memVar v = false ∧
        (∀ u, t'.memVar u = true → t.memVar u = true ∧ u ≠ v) ∧
        t'.width = (if t.memVar v then t.width - 1 else t.width) := by
  dsimp only [restrictTermVar]
  have hsp := eraseVarSorted_spec v val t.lits t.sorted
  cases h : eraseVarSorted v val t.lits with
  | none =>
      dsimp only
      rw [h] at hsp
      exact hsp
  | some ys =>
      dsimp only
      rw [h] at hsp
      obtain ⟨hs, hmem, hlen, hev⟩ := hsp
      rw [toCanon?_of_sorted hs]
      refine ⟨hev, ?_, fun u hu => ?_, hlen⟩
      · cases hm : CanonTerm.memVar ⟨ys, hs⟩ v with
        | false => rfl
        | true =>
            obtain ⟨b, hb⟩ := (CanonTerm.memVar_iff _ v).mp hm
            exact absurd rfl (hmem (v, b) hb).2
      · obtain ⟨b, hb⟩ := (CanonTerm.memVar_iff _ u).mp hu
        have hm := hmem (u, b) hb
        exact ⟨(CanonTerm.memVar_iff t u).mpr ⟨b, hm.1⟩, hm.2⟩

/-- Apply a list of single-variable restrictions `(v, val)` left-to-right to a `CanonTerm n`. -/
def restrictTermList {n : Nat} : List (Fin n × Bool) → CanonTerm n → Option (CanonTerm n)
  | [], t => some t
  | (v, val) :: rest, t =>
      match restrictTermVar v val t with
      | none => none
      | some t1 => restrictTermList rest t1

private def applyAssignList {n : Nat} (assigns : List (Fin n × Bool)) (x : Fin n → Bool) :
    Fin n → Bool :=
  assigns.foldr (fun p f => Function.update f p.1 p.2) x

/-- Exact specification of `restrictTermList` under `applyAssignList`. -/
theorem restrictTermList_spec {n : Nat} (assigns : List (Fin n × Bool)) (t : CanonTerm n) :
    match restrictTermList assigns t with
    | none => ∀ x : Fin n → Bool, t.eval (applyAssignList assigns x) = false
    | some t' =>
        (∀ x : Fin n → Bool, t'.eval x = t.eval (applyAssignList assigns x)) ∧
        (∀ u, t'.memVar u = true → t.memVar u = true ∧ ∀ p ∈ assigns, u ≠ p.1) ∧
        t'.width ≤ t.width := by
  induction assigns generalizing t with
  | nil =>
      dsimp only [restrictTermList, applyAssignList, List.foldr_nil]
      exact ⟨fun _ => rfl, fun _ h => ⟨h, fun _ hm => by cases hm⟩, le_rfl⟩
  | cons p rest ih =>
      rcases p with ⟨v, val⟩
      simp only [restrictTermList, applyAssignList, List.foldr_cons]
      have h1 := restrictTermVar_spec v val t
      cases hr : restrictTermVar v val t with
      | none =>
          dsimp only
          rw [hr] at h1
          intro x
          exact h1 (List.foldr (fun p f => Function.update f p.1 p.2) x rest)
      | some t1 =>
          dsimp only
          rw [hr] at h1
          obtain ⟨hev1, hv1, hsub1, hw1⟩ := h1
          have ih1 := ih t1
          cases hr2 : restrictTermList rest t1 with
          | none =>
              dsimp only
              rw [hr2] at ih1
              intro x
              have heq := hev1 (List.foldr (fun p f => Function.update f p.1 p.2) x rest)
              rw [← heq]
              exact ih1 x
          | some t' =>
              dsimp only
              rw [hr2] at ih1
              obtain ⟨hev2, hsub2, hw2⟩ := ih1
              refine ⟨fun x => ?_, fun u hu => ?_, ?_⟩
              · rw [hev2 x]
                exact hev1 (List.foldr (fun p f => Function.update f p.1 p.2) x rest)
              · obtain ⟨hm1, hno⟩ := hsub2 u hu
                obtain ⟨hm0, hne⟩ := hsub1 u hm1
                refine ⟨hm0, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hqr
                · exact hne
                · exact hno q hqr
              · split_ifs at hw1
                · omega
                · omega

end Terms

/-! ## Section 2: Canonical `g ∘ AND_k(n, m, w)` Circuits, Zero-Weight Pruning, & `Fact 3.3` -/

section Circuits

/-- Raw depth-2 weighted symmetric circuit `g(w₀ + ∑ w_i · t_i)` over raw terms. -/
structure RawSymAndCircuit (n : Nat) where
  -- Top symmetric predicate `g : ℤ → Bool`.
  g : Int → Bool
  -- Constant offset weight `w₀`.
  w0 : Int
  -- Weighted bottom `AND` terms `(t_i, w_i)`.
  terms : List (RawTerm n × Int)

/-- Evaluate a `RawSymAndCircuit n` on `x : Fin n → Bool`. -/
def RawSymAndCircuit.eval {n : Nat} (C : RawSymAndCircuit n) (x : Fin n → Bool) : Bool :=
  C.g (C.w0 + (C.terms.map fun p => if evalRawTerm p.1 x then p.2 else 0).sum)

/-- Check that a weighted canonical-term list is strictly ordered, nonempty-width, and nonzero-weight. -/
def isCanonTermList {n : Nat} : List (CanonTerm n × Int) → Bool
  | [] => true
  | [(t, w)] => decide (0 < t.width) && decide (w ≠ 0)
  | (t₁, w₁) :: (t₂, w₂) :: rest =>
      decide (0 < t₁.width) && decide (w₁ ≠ 0) &&
        (canonTermCmp t₁ t₂ == .lt) && isCanonTermList ((t₂, w₂) :: rest)

private theorem isCanonTermList_tail {n : Nat} {a : CanonTerm n × Int}
    {rest : List (CanonTerm n × Int)} (h : isCanonTermList (a :: rest) = true) :
    isCanonTermList rest = true := by
  cases rest with
  | nil => rfl
  | cons b tl =>
      simp only [isCanonTermList, Bool.and_eq_true] at h
      exact h.2

private theorem isCanonTermList_iff_pairwise {n : Nat} (xs : List (CanonTerm n × Int)) :
    isCanonTermList xs = true ↔
      (∀ p ∈ xs, 0 < p.1.width ∧ p.2 ≠ 0) ∧
        xs.Pairwise (fun a b => canonTermCmp a.1 b.1 = .lt) := by
  induction xs with
  | nil => simp [isCanonTermList]
  | cons a rest ih =>
      rcases a with ⟨t₁, w₁⟩
      cases rest with
      | nil =>
          simp [isCanonTermList, and_comm]
      | cons b tl =>
          rcases b with ⟨t₂, w₂⟩
          simp only [isCanonTermList, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          rw [ih]
          constructor
          · rintro ⟨⟨⟨hw, hnz⟩, hlt⟩, hmem, hp⟩
            refine ⟨fun p hp0 => ?_, List.Pairwise.cons (fun c hc => ?_) hp⟩
            · rcases List.mem_cons.mp hp0 with rfl | hrest
              · exact ⟨hw, hnz⟩
              · exact hmem p hrest
            · rcases List.mem_cons.mp hc with rfl | hrest
              · exact hlt
              · exact canonTermCmp_lt_trans hlt ((List.pairwise_cons.mp hp).1 c hrest)
          · rintro ⟨hmem, hp⟩
            have hpc := List.pairwise_cons.mp hp
            have ha := hmem (t₁, w₁) List.mem_cons_self
            refine ⟨⟨⟨ha.1, ha.2⟩, hpc.1 (t₂, w₂) List.mem_cons_self⟩,
              fun p hp0 => hmem p (List.mem_cons_of_mem _ hp0), hpc.2⟩

/-- Canonical `g ∘ AND_k(n, m, w)` circuit with unique sorted nonempty terms and nonzero weights. -/
structure CanonSymAndCircuit (n : Nat) where
  -- Top symmetric predicate `g : ℤ → Bool`.
  g : Int → Bool
  -- Constant term weight `w₀`.
  w0 : Int
  -- Strictly sorted list of `(term, weight)` with `term.width ≥ 1` and `weight ≠ 0`.
  terms : List (CanonTerm n × Int)
  -- Canonical uniqueness and zero-weight pruning invariant.
  canon : isCanonTermList terms = true

/-- Extensionality for `CanonSymAndCircuit n` with shared top gate `g`. -/
theorem CanonSymAndCircuit.ext_terms {n : Nat} {C₁ C₂ : CanonSymAndCircuit n}
    (hg : C₁.g = C₂.g) (hw0 : C₁.w0 = C₂.w0) (ht : C₁.terms = C₂.terms) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only [CanonSymAndCircuit.mk.injEq]; exact ⟨hg, hw0, ht⟩

/-- Weighted sum `w₀ + ∑ w_i · t_i(x)` of a `CanonSymAndCircuit n`. -/
def evalWeightedSum {n : Nat} (xs : List (CanonTerm n × Int)) (x : Fin n → Bool) : Int :=
  (xs.map fun p => if p.1.eval x then p.2 else 0).sum

/-- Evaluates `evalWeightedSum` on `[]`. -/
@[simp] theorem evalWeightedSum_nil {n : Nat} (x : Fin n → Bool) :
    evalWeightedSum ([] : List (CanonTerm n × Int)) x = 0 := rfl

/-- Evaluates `evalWeightedSum` on `p :: rest`. -/
@[simp] theorem evalWeightedSum_cons {n : Nat} (p : CanonTerm n × Int)
    (rest : List (CanonTerm n × Int)) (x : Fin n → Bool) :
    evalWeightedSum (p :: rest) x = (if p.1.eval x then p.2 else 0) + evalWeightedSum rest x := rfl

/-- Evaluate a `CanonSymAndCircuit n` on `x : Fin n → Bool`. -/
def CanonSymAndCircuit.eval {n : Nat} (C : CanonSymAndCircuit n) (x : Fin n → Bool) : Bool :=
  C.g (C.w0 + evalWeightedSum C.terms x)

/-- Number of non-constant bottom `AND` gates in `C`. -/
def CanonSymAndCircuit.size {n : Nat} (C : CanonSymAndCircuit n) : Nat := C.terms.length

/-- Maximum literal width among non-constant terms in `xs`. -/
def maxWidthList {n : Nat} (xs : List (CanonTerm n × Int)) : Nat :=
  xs.foldl (fun acc p => max acc p.1.width) 0

/-- Maximum literal width (fan-in) among terms of `C` (`0` when `C.terms = []`). -/
def CanonSymAndCircuit.maxWidth {n : Nat} (C : CanonSymAndCircuit n) : Nat :=
  maxWidthList C.terms

/-- Maximum weight magnitude along `xs`. -/
def maxWeightList {n : Nat} (xs : List (CanonTerm n × Int)) : Nat :=
  xs.foldl (fun acc p => max acc p.2.natAbs) 0

/-- Maximum weight magnitude `max₀≤ᵢ≤ₛ |wᵢ|` of `C`. -/
def CanonSymAndCircuit.maxWeight {n : Nat} (C : CanonSymAndCircuit n) : Nat :=
  max C.w0.natAbs (maxWeightList C.terms)

/-- Sum of weight magnitudes `∑ |wᵢ|` along `xs`. -/
def totalAbsList {n : Nat} (xs : List (CanonTerm n × Int)) : Nat :=
  (xs.map fun p => p.2.natAbs).sum

/-- Total weight magnitude `|w₀| + ∑_{i=1}^s |wᵢ|` of `C`. -/
def CanonSymAndCircuit.totalAbsWeight {n : Nat} (C : CanonSymAndCircuit n) : Nat :=
  C.w0.natAbs + totalAbsList C.terms

/-- Membership predicate for `C ∈ g ∘ AND_k(n, m, w)`. -/
def InSymAndClass {n : Nat} (g : Int → Bool) (k m w : Nat) (C : CanonSymAndCircuit n) : Prop :=
  C.g = g ∧ C.size ≤ m ∧ C.maxWidth ≤ k ∧ C.maxWeight ≤ w

private theorem maxWidthList_fold_ge {n : Nat} (xs : List (CanonTerm n × Int)) (a : Nat) :
    xs.foldl (fun acc p => max acc p.1.width) a = max a (maxWidthList xs) := by
  induction xs generalizing a with
  | nil => simp [maxWidthList]
  | cons p tl ih =>
      dsimp only [maxWidthList]
      rw [List.foldl_cons, List.foldl_cons, ih (max a p.1.width), ih (max 0 p.1.width),
        Nat.zero_max, max_assoc]

private theorem width_le_maxWidthList {n : Nat} {xs : List (CanonTerm n × Int)}
    {p : CanonTerm n × Int} (hp : p ∈ xs) : p.1.width ≤ maxWidthList xs := by
  induction xs with
  | nil => cases hp
  | cons q tl ih =>
      dsimp only [maxWidthList]
      rw [List.foldl_cons, maxWidthList_fold_ge, Nat.zero_max]
      rcases List.mem_cons.mp hp with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)

/-- Every term `(t, w)` in `C.terms` has `t.width ≤ C.maxWidth`. -/
theorem CanonSymAndCircuit.width_le_maxWidth {n : Nat} (C : CanonSymAndCircuit n)
    {p : CanonTerm n × Int} (hp : p ∈ C.terms) : p.1.width ≤ C.maxWidth :=
  width_le_maxWidthList hp

private theorem maxWidthList_le_iff {n : Nat} {xs : List (CanonTerm n × Int)} {k : Nat} :
    maxWidthList xs ≤ k ↔ ∀ p ∈ xs, p.1.width ≤ k := by
  constructor
  · intro h p hp; exact (width_le_maxWidthList hp).trans h
  · intro h
    induction xs with
    | nil => simp [maxWidthList]
    | cons q tl ih =>
        dsimp only [maxWidthList]
        rw [List.foldl_cons, maxWidthList_fold_ge, Nat.zero_max]
        exact max_le (h q List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem maxWeightList_fold_ge {n : Nat} (xs : List (CanonTerm n × Int)) (a : Nat) :
    xs.foldl (fun acc p => max acc p.2.natAbs) a = max a (maxWeightList xs) := by
  induction xs generalizing a with
  | nil => simp [maxWeightList]
  | cons p tl ih =>
      dsimp only [maxWeightList]
      rw [List.foldl_cons, List.foldl_cons, ih (max a p.2.natAbs), ih (max 0 p.2.natAbs),
        Nat.zero_max, max_assoc]

private theorem natAbs_le_maxWeightList {n : Nat} {xs : List (CanonTerm n × Int)}
    {p : CanonTerm n × Int} (hp : p ∈ xs) : p.2.natAbs ≤ maxWeightList xs := by
  induction xs with
  | nil => cases hp
  | cons q tl ih =>
      dsimp only [maxWeightList]
      rw [List.foldl_cons, maxWeightList_fold_ge, Nat.zero_max]
      rcases List.mem_cons.mp hp with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)

/-- Upper bound `C.totalAbsWeight ≤ (C.size + 1) * C.maxWeight` (`Fact 3.3` weight sum). -/
theorem CanonSymAndCircuit.totalAbsWeight_le {n : Nat} (C : CanonSymAndCircuit n) :
    C.totalAbsWeight ≤ (C.size + 1) * C.maxWeight := by
  have hsum : totalAbsList C.terms ≤ C.terms.length * C.maxWeight := by
    have hgen : ∀ xs : List (CanonTerm n × Int),
        totalAbsList xs ≤ xs.length * maxWeightList xs := by
      intro xs
      induction xs with
      | nil => simp [totalAbsList]
      | cons q tl ih =>
          simp only [totalAbsList, List.map_cons, List.sum_cons, List.length_cons]
          dsimp only [maxWeightList]
          rw [List.foldl_cons, maxWeightList_fold_ge, Nat.zero_max]
          have hq : q.2.natAbs ≤ max q.2.natAbs (maxWeightList tl) := le_max_left _ _
          have htl : totalAbsList tl ≤ tl.length * max q.2.natAbs (maxWeightList tl) :=
            ih.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
          dsimp only [totalAbsList] at htl
          rw [Nat.succ_mul]
          omega
    exact (hgen C.terms).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  have hw0 : C.w0.natAbs ≤ C.maxWeight := le_max_left _ _
  dsimp only [CanonSymAndCircuit.totalAbsWeight, CanonSymAndCircuit.size]
  rw [Nat.succ_mul]
  omega

/-- Every term weight and `w₀` in `C` is bounded by `C.totalAbsWeight`. -/
theorem CanonSymAndCircuit.maxWeight_le_totalAbs {n : Nat} (C : CanonSymAndCircuit n) :
    C.maxWeight ≤ C.totalAbsWeight := by
  have hmem : maxWeightList C.terms ≤ totalAbsList C.terms := by
    have hgen : ∀ xs : List (CanonTerm n × Int), maxWeightList xs ≤ totalAbsList xs := by
      intro xs
      induction xs with
      | nil => simp [maxWeightList, totalAbsList]
      | cons q tl ih =>
          dsimp only [maxWeightList]
          rw [List.foldl_cons, maxWeightList_fold_ge, Nat.zero_max]
          simp only [totalAbsList, List.map_cons, List.sum_cons] at ih ⊢
          omega
    exact hgen C.terms
  dsimp only [CanonSymAndCircuit.maxWeight, CanonSymAndCircuit.totalAbsWeight]
  omega

/-- Insert `(t, w)` (`0 < t.width`, `w ≠ 0`) into a sorted `isCanonTermList`, merging equal
terms and pruning zero weights (`[SSTT-E4]`). -/
def insertTermList {n : Nat} (t : CanonTerm n) (w : Int) :
    List (CanonTerm n × Int) → List (CanonTerm n × Int)
  | [] => [(t, w)]
  | (t', w') :: rest =>
      match canonTermCmp t t' with
      | .lt => (t, w) :: (t', w') :: rest
      | .gt => (t', w') :: insertTermList t w rest
      | .eq => if w + w' == 0 then rest else (t', w + w') :: rest

private theorem insertTermList_mem {n : Nat} (t : CanonTerm n) (w : Int)
    (xs : List (CanonTerm n × Int)) :
    ∀ p ∈ insertTermList t w xs, p.1 = t ∨ p ∈ xs := by
  induction xs with
  | nil =>
      intro p hp
      simp only [insertTermList, List.mem_singleton] at hp
      subst hp; exact Or.inl rfl
  | cons q rest ih =>
      rcases q with ⟨t', w'⟩
      dsimp only [insertTermList]
      cases hcmp : canonTermCmp t t' with
      | lt =>
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr hm
      | gt =>
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hm
          · exact Or.inr List.mem_cons_self
          · rcases ih p hm with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h2)
      | eq =>
          by_cases h0 : w + w' = 0
          · simp only [beq_iff_eq, h0, ↓reduceIte]
            intro p hp; exact Or.inr (List.mem_cons_of_mem _ hp)
          · have hf : (w + w' == 0) = false := beq_false_of_ne h0
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hm
            · exact Or.inl ((canonTermCmp_eq_iff t t').mp hcmp).symm
            · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem insertTermList_spec {n : Nat} (t : CanonTerm n) (w : Int)
    (hw_pos : 0 < t.width) (hw_nz : w ≠ 0) (xs : List (CanonTerm n × Int))
    (hcan : isCanonTermList xs = true) :
    isCanonTermList (insertTermList t w xs) = true ∧
    (∀ x : Fin n → Bool,
      evalWeightedSum (insertTermList t w xs) x =
        evalWeightedSum xs x + (if t.eval x then w else 0)) ∧
    totalAbsList (insertTermList t w xs) ≤ totalAbsList xs + w.natAbs ∧
    (insertTermList t w xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil =>
      refine ⟨?_, fun x => ?_, ?_, by simp [insertTermList]⟩
      · simp [insertTermList, isCanonTermList, hw_pos, hw_nz]
      · simp [insertTermList]
      · simp [insertTermList, totalAbsList]
  | cons q rest ih =>
      rcases q with ⟨t', w'⟩
      have hcan_rest := isCanonTermList_tail hcan
      obtain ⟨hmem_orig, hp_orig⟩ := (isCanonTermList_iff_pairwise ((t', w') :: rest)).mp hcan
      have hqt' := hmem_orig (t', w') List.mem_cons_self
      obtain ⟨hcan', hev', hsum', hlen'⟩ := ih hcan_rest
      dsimp only [insertTermList]
      cases hcmp : canonTermCmp t t' with
      | lt =>
          refine ⟨?_, fun x => ?_, ?_, by simp⟩
          · rw [isCanonTermList_iff_pairwise]
            refine ⟨fun p hp => ?_, List.Pairwise.cons (fun c hc => ?_) hp_orig⟩
            · rcases List.mem_cons.mp hp with rfl | hm
              · exact ⟨hw_pos, hw_nz⟩
              · exact hmem_orig p hm
            · rcases List.mem_cons.mp hc with rfl | hm
              · exact hcmp
              · exact canonTermCmp_lt_trans hcmp ((List.pairwise_cons.mp hp_orig).1 c hm)
          · simp only [evalWeightedSum_cons]; omega
          · simp only [totalAbsList, List.map_cons, List.sum_cons]; omega
      | gt =>
          have hgt : canonTermCmp t' t = .lt := by
            have hs := canonTermCmp_swap t t'
            rw [hcmp] at hs
            cases h2 : canonTermCmp t' t <;> simp [h2, Ordering.swap] at hs
            rfl
          have hcan_res : isCanonTermList ((t', w') :: insertTermList t w rest) = true := by
            rw [isCanonTermList_iff_pairwise]
            obtain ⟨hmem_r, hp_r⟩ := (isCanonTermList_iff_pairwise (insertTermList t w rest)).mp hcan'
            refine ⟨fun p hp => ?_, List.Pairwise.cons (fun c hc => ?_) hp_r⟩
            · rcases List.mem_cons.mp hp with rfl | hm
              · exact hqt'
              · exact hmem_r p hm
            · rcases insertTermList_mem t w rest c hc with hct | hcm
              · rw [hct]; exact hgt
              · exact (List.pairwise_cons.mp hp_orig).1 c hcm
          refine ⟨hcan_res, fun x => ?_, ?_, by simp only [List.length_cons] at hlen' ⊢; omega⟩
          · simp only [evalWeightedSum_cons, hev' x]; omega
          · simp only [totalAbsList, List.map_cons, List.sum_cons] at hsum' ⊢; omega
      | eq =>
          have hteq : t = t' := (canonTermCmp_eq_iff t t').mp hcmp
          subst hteq
          by_cases h0 : w + w' = 0
          · simp only [beq_iff_eq, h0, ↓reduceIte]
            refine ⟨hcan_rest, fun x => ?_, ?_, by simp only [List.length_cons]; omega⟩
            · simp only [evalWeightedSum_cons]
              cases t.eval x <;> (simp; try omega)
            · simp only [totalAbsList, List.map_cons, List.sum_cons]; omega
          · have hf : (w + w' == 0) = false := beq_false_of_ne h0
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have hcan_res : isCanonTermList ((t, w + w') :: rest) = true := by
              rw [isCanonTermList_iff_pairwise]
              refine ⟨fun p hp => ?_,
                List.Pairwise.cons (List.pairwise_cons.mp hp_orig).1
                  (List.pairwise_cons.mp hp_orig).2⟩
              rcases List.mem_cons.mp hp with rfl | hm
              · exact ⟨hw_pos, h0⟩
              · exact hmem_orig p (List.mem_cons_of_mem _ hm)
            refine ⟨hcan_res, fun x => ?_, ?_, by simp⟩
            · simp only [evalWeightedSum_cons]
              cases t.eval x <;> (simp; try omega)
            · simp only [totalAbsList, List.map_cons, List.sum_cons]
              have hnat : (w + w').natAbs ≤ w'.natAbs + w.natAbs := by
                have h := Int.natAbs_add_le w w'; omega
              omega

/-- Insert `(t, w)` into accumulator `(w0, terms)`, folding constant terms into `w0` and pruning
zero weights (`[SSTT-E4]`). -/
def insertTermAccum {n : Nat} (t : CanonTerm n) (w : Int) (acc : Int × List (CanonTerm n × Int)) :
    Int × List (CanonTerm n × Int) :=
  if w == 0 then acc
  else if t.width == 0 then (acc.1 + w, acc.2)
  else (acc.1, insertTermList t w acc.2)

private theorem insertTermAccum_mem {n : Nat} (t : CanonTerm n) (w : Int)
    (acc : Int × List (CanonTerm n × Int)) :
    ∀ p ∈ (insertTermAccum t w acc).2, p.1 = t ∨ p ∈ acc.2 := by
  dsimp only [insertTermAccum]
  split_ifs
  · intro p hp; exact Or.inr hp
  · intro p hp; exact Or.inr hp
  · exact insertTermList_mem t w acc.2

private theorem insertTermAccum_spec {n : Nat} (t : CanonTerm n) (w : Int)
    (acc : Int × List (CanonTerm n × Int)) (hcan : isCanonTermList acc.2 = true) :
    isCanonTermList (insertTermAccum t w acc).2 = true ∧
    (∀ x : Fin n → Bool,
      (insertTermAccum t w acc).1 + evalWeightedSum (insertTermAccum t w acc).2 x =
        acc.1 + evalWeightedSum acc.2 x + (if t.eval x then w else 0)) ∧
    (insertTermAccum t w acc).1.natAbs + totalAbsList (insertTermAccum t w acc).2 ≤
      acc.1.natAbs + totalAbsList acc.2 + w.natAbs ∧
    (insertTermAccum t w acc).2.length ≤ acc.2.length + 1 := by
  dsimp only [insertTermAccum]
  by_cases hw0 : w = 0
  · subst hw0; simp [hcan]
  · have hwf : (w == 0) = false := beq_false_of_ne hw0
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    by_cases hwid0 : t.width = 0
    · have hnil : t = CanonTerm.empty n := by
        apply CanonTerm.ext
        exact List.eq_nil_of_length_eq_zero hwid0
      have hwid_if : (t.width == 0) = true := beq_iff_eq.mpr hwid0
      simp only [hwid_if, ↓reduceIte]
      refine ⟨hcan, fun x => ?_, ?_, Nat.le_succ _⟩
      · simp [hnil, CanonTerm.eval_empty]; ring
      · have hnat := Int.natAbs_add_le acc.1 w; omega
    · have hwf2 : (t.width == 0) = false := beq_false_of_ne hwid0
      simp only [hwf2, Bool.false_eq_true, ↓reduceIte]
      have hsp := insertTermList_spec t w (Nat.pos_of_ne_zero hwid0) hw0 acc.2 hcan
      refine ⟨hsp.1, fun x => ?_, ?_, hsp.2.2.2⟩
      · rw [hsp.2.1 x]; ring
      · have := hsp.2.2.1; omega

private def foldCanonTerms {n : Nat} :
    List (CanonTerm n × Int) → Int × List (CanonTerm n × Int) → Int × List (CanonTerm n × Int)
  | [], acc => acc
  | p :: rest, acc => foldCanonTerms rest (insertTermAccum p.1 p.2 acc)

private theorem foldCanonTerms_spec {n : Nat} (xs : List (CanonTerm n × Int))
    (acc : Int × List (CanonTerm n × Int)) (hcan : isCanonTermList acc.2 = true) :
    isCanonTermList (foldCanonTerms xs acc).2 = true ∧
    (∀ x : Fin n → Bool,
      (foldCanonTerms xs acc).1 + evalWeightedSum (foldCanonTerms xs acc).2 x =
        acc.1 + evalWeightedSum acc.2 x + evalWeightedSum xs x) ∧
    (foldCanonTerms xs acc).1.natAbs + totalAbsList (foldCanonTerms xs acc).2 ≤
      acc.1.natAbs + totalAbsList acc.2 + totalAbsList xs ∧
    (foldCanonTerms xs acc).2.length ≤ acc.2.length + xs.length ∧
    (∀ p ∈ (foldCanonTerms xs acc).2, p ∈ acc.2 ∨ ∃ q ∈ xs, p.1 = q.1) := by
  induction xs generalizing acc with
  | nil =>
      refine ⟨hcan, fun x => by simp [foldCanonTerms], by simp [foldCanonTerms],
        by simp [foldCanonTerms], fun p hp => Or.inl hp⟩
  | cons q rest ih =>
      rcases q with ⟨t, w⟩
      have h1 := insertTermAccum_spec t w acc hcan
      have h2 := ih (insertTermAccum t w acc) h1.1
      dsimp only [foldCanonTerms]
      refine ⟨h2.1, fun x => ?_, ?_, ?_, fun p hp => ?_⟩
      · rw [h2.2.1 x, h1.2.1 x, evalWeightedSum_cons]; ring
      · have ha := h1.2.2.1
        have hb := h2.2.2.1
        simp only [totalAbsList, List.map_cons, List.sum_cons] at ha hb ⊢
        omega
      · have ha := h1.2.2.2
        have hb := h2.2.2.2.1
        simp only [List.length_cons]
        omega
      · rcases h2.2.2.2.2 p hp with hm | ⟨r, hr, hpr⟩
        · rcases insertTermAccum_mem t w acc p hm with hpt | hpa
          · exact Or.inr ⟨(t, w), List.mem_cons_self, hpt⟩
          · exact Or.inl hpa
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

private def normalizeRawTerms {n : Nat} :
    List (RawTerm n × Int) → Int × List (CanonTerm n × Int) → Int × List (CanonTerm n × Int)
  | [], acc => acc
  | (rt, w) :: rest, acc =>
      match normalizeTerm rt with
      | none => normalizeRawTerms rest acc
      | some ct => normalizeRawTerms rest (insertTermAccum ct w acc)

private theorem normalizeRawTerms_spec {n : Nat} (xs : List (RawTerm n × Int))
    (acc : Int × List (CanonTerm n × Int)) (hcan : isCanonTermList acc.2 = true) :
    isCanonTermList (normalizeRawTerms xs acc).2 = true ∧
    (∀ x : Fin n → Bool,
      (normalizeRawTerms xs acc).1 + evalWeightedSum (normalizeRawTerms xs acc).2 x =
        acc.1 + evalWeightedSum acc.2 x +
          (xs.map fun p => if evalRawTerm p.1 x then p.2 else 0).sum) ∧
    (normalizeRawTerms xs acc).1.natAbs + totalAbsList (normalizeRawTerms xs acc).2 ≤
      acc.1.natAbs + totalAbsList acc.2 + (xs.map fun p => p.2.natAbs).sum ∧
    (normalizeRawTerms xs acc).2.length ≤ acc.2.length + xs.length ∧
    (∀ p ∈ (normalizeRawTerms xs acc).2,
      p ∈ acc.2 ∨ ∃ q ∈ xs, ∃ ct, normalizeTerm q.1 = some ct ∧ p.1 = ct) := by
  induction xs generalizing acc with
  | nil =>
      refine ⟨hcan, fun x => by simp [normalizeRawTerms], by simp [normalizeRawTerms],
        by simp [normalizeRawTerms], fun p hp => Or.inl hp⟩
  | cons q rest ih =>
      rcases q with ⟨rt, w⟩
      dsimp only [normalizeRawTerms]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      cases hnt : normalizeTerm rt with
      | none =>
          dsimp only
          have h2 := ih acc hcan
          refine ⟨h2.1, fun x => ?_, ?_, ?_, fun p hp => ?_⟩
          · have hspec := normalizeTerm_spec rt x
            rw [hnt] at hspec
            rw [h2.2.1 x, hspec]; simp
          · have := h2.2.2.1; omega
          · have := h2.2.2.2.1; omega
          · rcases h2.2.2.2.2 p hp with ha | ⟨r, hr, ct, hct, hpe⟩
            · exact Or.inl ha
            · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, ct, hct, hpe⟩
      | some ct =>
          dsimp only
          have h1 := insertTermAccum_spec ct w acc hcan
          have h2 := ih (insertTermAccum ct w acc) h1.1
          refine ⟨h2.1, fun x => ?_, ?_, ?_, fun p hp => ?_⟩
          · have hspec := normalizeTerm_spec rt x
            rw [hnt] at hspec
            rw [h2.2.1 x, h1.2.1 x, hspec.1]; ring
          · have := h1.2.2.1; have := h2.2.2.1; omega
          · have := h1.2.2.2; have := h2.2.2.2.1; omega
          · rcases h2.2.2.2.2 p hp with hm | ⟨r, hr, ct0, hct0, hpe⟩
            · rcases insertTermAccum_mem ct w acc p hm with hpt | hpa
              · exact Or.inr ⟨(rt, w), List.mem_cons_self, ct, hnt, hpt⟩
              · exact Or.inl hpa
            · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, ct0, hct0, hpe⟩

/-- Normalize a `RawSymAndCircuit n` into a canonical `CanonSymAndCircuit n` (`[SSTT-E4]`). -/
def normalizeCircuit {n : Nat} (C : RawSymAndCircuit n) : CanonSymAndCircuit n :=
  let res := normalizeRawTerms C.terms (C.w0, [])
  ⟨C.g, res.1, res.2, (normalizeRawTerms_spec C.terms (C.w0, []) rfl).1⟩

/-- Exact semantics, size, width, and total-weight bounds of `normalizeCircuit`. -/
theorem normalizeCircuit_spec {n : Nat} (C : RawSymAndCircuit n) :
    (normalizeCircuit C).g = C.g ∧
    (∀ x : Fin n → Bool, (normalizeCircuit C).eval x = C.eval x) ∧
    (normalizeCircuit C).size ≤ C.terms.length ∧
    (normalizeCircuit C).totalAbsWeight ≤ C.w0.natAbs + (C.terms.map fun p => p.2.natAbs).sum ∧
    (∀ p ∈ (normalizeCircuit C).terms,
      ∃ q ∈ C.terms, ∃ ct, normalizeTerm q.1 = some ct ∧ p.1 = ct ∧ p.1.width ≤ q.1.length) := by
  have hsp := normalizeRawTerms_spec C.terms (C.w0, []) rfl
  refine ⟨rfl, fun x => ?_, ?_, ?_, fun p hp => ?_⟩
  · dsimp only [normalizeCircuit, CanonSymAndCircuit.eval, RawSymAndCircuit.eval]
    congr 1
    simpa [evalWeightedSum_nil] using hsp.2.1 x
  · simpa [CanonSymAndCircuit.size, normalizeCircuit] using hsp.2.2.2.1
  · simpa [CanonSymAndCircuit.totalAbsWeight, normalizeCircuit, totalAbsList] using hsp.2.2.1
  · rcases hsp.2.2.2.2 p hp with hm | ⟨q, hq, ct, hct, hpe⟩
    · cases hm
    · exact ⟨q, hq, ct, hct, hpe, by
        have hns := normalizeTerm_spec q.1 (fun _ => false)
        rw [hct] at hns
        rw [hpe]; exact hns.2⟩

private def restrictTermsAux {n : Nat} (assigns : List (Fin n × Bool)) :
    List (CanonTerm n × Int) → List (CanonTerm n × Int)
  | [] => []
  | (t, w) :: rest =>
      match restrictTermList assigns t with
      | none => restrictTermsAux assigns rest
      | some t' => (t', w) :: restrictTermsAux assigns rest

private theorem restrictTermsAux_spec {n : Nat} (assigns : List (Fin n × Bool))
    (xs : List (CanonTerm n × Int)) :
    (∀ x : Fin n → Bool,
      evalWeightedSum (restrictTermsAux assigns xs) x =
        evalWeightedSum xs (applyAssignList assigns x)) ∧
    totalAbsList (restrictTermsAux assigns xs) ≤ totalAbsList xs ∧
    (restrictTermsAux assigns xs).length ≤ xs.length ∧
    (∀ p ∈ restrictTermsAux assigns xs,
      ∃ q ∈ xs, restrictTermList assigns q.1 = some p.1 ∧ p.1.width ≤ q.1.width ∧
        ∀ u, p.1.memVar u = true → q.1.memVar u = true ∧ ∀ a ∈ assigns, u ≠ a.1) := by
  induction xs with
  | nil => simp [restrictTermsAux, totalAbsList]
  | cons q rest ih =>
      rcases q with ⟨t, w⟩
      dsimp only [restrictTermsAux]
      have hsp := restrictTermList_spec assigns t
      cases hr : restrictTermList assigns t with
      | none =>
          rw [hr] at hsp
          refine ⟨fun x => ?_, ?_, ?_, fun p hp => ?_⟩
          · simp only [evalWeightedSum_cons, hsp x, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact ih.1 x
          · simp only [totalAbsList, List.map_cons, List.sum_cons]
            have hih := ih.2.1; dsimp only [totalAbsList] at hih; omega
          · simp only [List.length_cons]; have := ih.2.2.1; omega
          · rcases ih.2.2.2 p hp with ⟨q0, hq0, h1, h2, h3⟩
            exact ⟨q0, List.mem_cons_of_mem _ hq0, h1, h2, h3⟩
      | some t' =>
          rw [hr] at hsp
          obtain ⟨hev, hvars, hwid⟩ := hsp
          refine ⟨fun x => ?_, ?_, ?_, fun p hp => ?_⟩
          · simp only [evalWeightedSum_cons, hev x, ih.1 x]
          · simp only [totalAbsList, List.map_cons, List.sum_cons]
            have hih := ih.2.1; dsimp only [totalAbsList] at hih; omega
          · simp only [List.length_cons]; have := ih.2.2.1; omega
          · rcases List.mem_cons.mp hp with rfl | hm
            · exact ⟨(t, w), List.mem_cons_self, hr, hwid, hvars⟩
            · rcases ih.2.2.2 p hm with ⟨q0, hq0, h1, h2, h3⟩
              exact ⟨q0, List.mem_cons_of_mem _ hq0, h1, h2, h3⟩

/-- Restrict a canonical circuit `C` by a list of assignments `(v, val)`, merging identical
subterms and pruning zero weights (`Fact 3.3`). -/
def restrictCircuitList {n : Nat} (C : CanonSymAndCircuit n)
    (assigns : List (Fin n × Bool)) : CanonSymAndCircuit n :=
  let raw' := restrictTermsAux assigns C.terms
  let res := foldCanonTerms raw' (C.w0, [])
  ⟨C.g, res.1, res.2, (foldCanonTerms_spec raw' (C.w0, []) rfl).1⟩

/-- Restrict a canonical circuit `C` by fixing variable `v` to `val`. -/
def restrictCircuitVar {n : Nat} (C : CanonSymAndCircuit n) (v : Fin n) (val : Bool) :
    CanonSymAndCircuit n :=
  restrictCircuitList C [(v, val)]

/-- Exact specification of `restrictCircuitList` (`Fact 3.3` semantics, width, variables, and
weight preservation). -/
theorem restrictCircuitList_spec {n : Nat} (C : CanonSymAndCircuit n)
    (assigns : List (Fin n × Bool)) :
    (restrictCircuitList C assigns).g = C.g ∧
    (∀ x : Fin n → Bool,
      (restrictCircuitList C assigns).eval x = C.eval (applyAssignList assigns x)) ∧
    (restrictCircuitList C assigns).size ≤ C.size ∧
    (restrictCircuitList C assigns).maxWidth ≤ C.maxWidth ∧
    (restrictCircuitList C assigns).totalAbsWeight ≤ C.totalAbsWeight ∧
    (∀ p ∈ (restrictCircuitList C assigns).terms, ∀ u,
      p.1.memVar u = true →
        (∃ q ∈ C.terms, q.1.memVar u = true) ∧ ∀ a ∈ assigns, u ≠ a.1) := by
  have haux := restrictTermsAux_spec assigns C.terms
  have hfold := foldCanonTerms_spec (restrictTermsAux assigns C.terms) (C.w0, []) rfl
  refine ⟨rfl, fun x => ?_, ?_, ?_, ?_, fun p hp u hu => ?_⟩
  · dsimp only [restrictCircuitList, CanonSymAndCircuit.eval]
    congr 1
    rw [hfold.2.1 x, evalWeightedSum_nil, add_zero, haux.1 x]
  · dsimp only [CanonSymAndCircuit.size, restrictCircuitList]
    exact hfold.2.2.2.1.trans (by simpa using haux.2.2.1)
  · rw [CanonSymAndCircuit.maxWidth, maxWidthList_le_iff]
    intro p hp
    rcases hfold.2.2.2.2 p hp with hm | ⟨r, hr, hpr⟩
    · cases hm
    · rcases haux.2.2.2 r hr with ⟨q, hq, _, hwq, _⟩
      rw [hpr]
      exact hwq.trans (C.width_le_maxWidth hq)
  · dsimp only [CanonSymAndCircuit.totalAbsWeight, restrictCircuitList]
    have hb1 := hfold.2.2.1
    have hb2 := haux.2.1
    simp only [totalAbsList, List.map_nil, List.sum_nil, add_zero] at hb1
    dsimp only [totalAbsList] at hb2 ⊢
    omega
  · rcases hfold.2.2.2.2 p hp with hm | ⟨r, hr, hpr⟩
    · cases hm
    · rcases haux.2.2.2 r hr with ⟨q, hq, _, _, hvars⟩
      rw [hpr] at hu
      obtain ⟨huq, hno⟩ := hvars u hu
      exact ⟨⟨q, hq, huq⟩, hno⟩

/-- Exact specification of single-variable restriction `restrictCircuitVar`. -/
theorem restrictCircuitVar_spec {n : Nat} (C : CanonSymAndCircuit n) (v : Fin n) (val : Bool) :
    (restrictCircuitVar C v val).g = C.g ∧
    (∀ x : Fin n → Bool,
      (restrictCircuitVar C v val).eval x = C.eval (Function.update x v val)) ∧
    (restrictCircuitVar C v val).size ≤ C.size ∧
    (restrictCircuitVar C v val).maxWidth ≤ C.maxWidth ∧
    (restrictCircuitVar C v val).totalAbsWeight ≤ C.totalAbsWeight ∧
    (∀ p ∈ (restrictCircuitVar C v val).terms, ∀ u,
      p.1.memVar u = true → (∃ q ∈ C.terms, q.1.memVar u = true) ∧ u ≠ v) := by
  have h := restrictCircuitList_spec C [(v, val)]
  refine ⟨h.1, fun x => h.2.1 x, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun p hp u hu => ?_⟩
  obtain ⟨hex, hno⟩ := h.2.2.2.2.2 p hp u hu
  exact ⟨hex, hno (v, val) List.mem_cons_self⟩

/-- Every surviving term in `restrictCircuitList C assigns` arises via `restrictTermList` from a
term in `C.terms`. -/
theorem restrictCircuitList_mem_terms {n : Nat} (C : CanonSymAndCircuit n)
    (assigns : List (Fin n × Bool)) {p : CanonTerm n × Int}
    (hp : p ∈ (restrictCircuitList C assigns).terms) :
    ∃ q ∈ C.terms, restrictTermList assigns q.1 = some p.1 := by
  have haux := restrictTermsAux_spec assigns C.terms
  have hfold := foldCanonTerms_spec (restrictTermsAux assigns C.terms) (C.w0, []) rfl
  rcases hfold.2.2.2.2 p hp with hm | ⟨r, hr, hpr⟩
  · cases hm
  · rcases haux.2.2.2 r hr with ⟨q, hq, hrl, _, _⟩
    exact ⟨q, hq, hpr ▸ hrl⟩

/-- Every surviving term in `restrictCircuitVar C v val` arises via `restrictTermVar` from a
term in `C.terms`. -/
theorem restrictCircuitVar_mem_terms {n : Nat} (C : CanonSymAndCircuit n)
    (v : Fin n) (val : Bool) {p : CanonTerm n × Int}
    (hp : p ∈ (restrictCircuitVar C v val).terms) :
    ∃ q ∈ C.terms, restrictTermVar v val q.1 = some p.1 := by
  obtain ⟨q, hq, hrl⟩ := restrictCircuitList_mem_terms C [(v, val)] hp
  dsimp only [restrictTermList] at hrl
  cases hr : restrictTermVar v val q.1 with
  | none => rw [hr] at hrl; cases hrl
  | some t' => rw [hr] at hrl; cases hrl; exact ⟨q, hq, hr⟩

/-- **`Fact 3.3` (`fact3_3_restriction_in_class`, `[TR15-136 §3]`):**
If `C ∈ g ∘ AND_k(n, m, w)`, then for every partial assignment `assigns`, `restrictCircuitList C
assigns` stays in `g ∘ AND_k(n, m, (m + 1) · w)` (and its max weight is at most `(m + 1) · w`). -/
theorem fact3_3_restriction_in_class {n k m w : Nat} {g : Int → Bool} {C : CanonSymAndCircuit n}
    (hC : InSymAndClass g k m w C) (assigns : List (Fin n × Bool)) :
    InSymAndClass g k m ((m + 1) * w) (restrictCircuitList C assigns) := by
  have hsp := restrictCircuitList_spec C assigns
  refine ⟨hsp.1.trans hC.1, hsp.2.2.1.trans hC.2.1, hsp.2.2.2.1.trans hC.2.2.1, ?_⟩
  calc (restrictCircuitList C assigns).maxWeight
      ≤ (restrictCircuitList C assigns).totalAbsWeight :=
          (restrictCircuitList C assigns).maxWeight_le_totalAbs
    _ ≤ C.totalAbsWeight := hsp.2.2.2.2.1
    _ ≤ (C.size + 1) * C.maxWeight := C.totalAbsWeight_le
    _ ≤ (m + 1) * w := Nat.mul_le_mul (Nat.succ_le_succ hC.2.1) hC.2.2.2

/-- Sparse lexicographical comparator on canonical weighted term lists (`0` for absent terms),
matching the dense vector order over sorted terms. -/
def sparseWeightCmp {n : Nat} : List (CanonTerm n × Int) → List (CanonTerm n × Int) → Ordering
  | [], [] => .eq
  | (_, w) :: _, [] => compare w 0
  | [], (_, w) :: _ => compare 0 w
  | (t₁, w₁) :: xs, (t₂, w₂) :: ys =>
      match canonTermCmp t₁ t₂ with
      | .lt => compare w₁ 0
      | .gt => compare 0 w₂
      | .eq =>
          if w₁ == w₂ then sparseWeightCmp xs ys
          else compare w₁ w₂

/-- Computable strict total ordering on canonical circuits sharing `g` (`w0` then `sparseWeightCmp`). -/
def circuitCmp {n : Nat} (C₁ C₂ : CanonSymAndCircuit n) : Ordering :=
  match compare C₁.w0 C₂.w0 with
  | .lt => .lt
  | .gt => .gt
  | .eq => sparseWeightCmp C₁.terms C₂.terms

private theorem sparseWeightCmp_refl {n : Nat} (xs : List (CanonTerm n × Int)) :
    sparseWeightCmp xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
      rcases p with ⟨t, w⟩
      simp only [sparseWeightCmp]
      have hcc : canonTermCmp t t = .eq := (canonTermCmp_eq_iff t t).mpr rfl
      simp [hcc, ih]

private theorem sparseWeightCmp_eq_iff {n : Nat} {xs ys : List (CanonTerm n × Int)}
    (hx : ∀ p ∈ xs, p.2 ≠ 0) (hy : ∀ p ∈ ys, p.2 ≠ 0) :
    sparseWeightCmp xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [sparseWeightCmp]
      | cons q ys' =>
          rcases q with ⟨t, w⟩
          have hw0 : w ≠ 0 := hy (t, w) List.mem_cons_self
          simp only [sparseWeightCmp, List.nil_eq, reduceCtorEq, iff_false]
          intro h
          have : (0 : Int) = w := compare_eq_iff_eq.mp h
          exact hw0 this.symm
  | cons p xs ih =>
      rcases p with ⟨t₁, w₁⟩
      have hw₁ : w₁ ≠ 0 := hx (t₁, w₁) List.mem_cons_self
      cases ys with
      | nil =>
          simp only [sparseWeightCmp, reduceCtorEq, iff_false]
          intro h
          have : w₁ = 0 := compare_eq_iff_eq.mp h
          exact hw₁ this
      | cons q ys =>
          rcases q with ⟨t₂, w₂⟩
          have hw₂ : w₂ ≠ 0 := hy (t₂, w₂) List.mem_cons_self
          simp only [sparseWeightCmp]
          cases hcmp : canonTermCmp t₁ t₂ with
          | lt =>
              simp only [List.cons.injEq, Prod.mk.injEq, not_and]
              constructor
              · intro h
                have : w₁ = 0 := compare_eq_iff_eq.mp h
                exact absurd this hw₁
              · rintro ⟨⟨rfl, _⟩, _⟩
                have := (canonTermCmp_eq_iff t₁ t₁).mpr rfl
                rw [this] at hcmp; cases hcmp
          | gt =>
              simp only [List.cons.injEq, Prod.mk.injEq, not_and]
              constructor
              · intro h
                have : (0 : Int) = w₂ := compare_eq_iff_eq.mp h
                exact absurd this.symm hw₂
              · rintro ⟨⟨rfl, _⟩, _⟩
                have := (canonTermCmp_eq_iff t₁ t₁).mpr rfl
                rw [this] at hcmp; cases hcmp
          | eq =>
              have hteq : t₁ = t₂ := (canonTermCmp_eq_iff t₁ t₂).mp hcmp
              subst hteq
              by_cases hw : w₁ = w₂
              · subst hw
                simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
                exact ih (fun r hr => hx r (List.mem_cons_of_mem _ hr))
                  (fun r hr => hy r (List.mem_cons_of_mem _ hr))
              · have hwf : (w₁ == w₂) = false := beq_false_of_ne hw
                simp only [hwf, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, Prod.mk.injEq,
                  not_and]
                constructor
                · intro h
                  have : w₁ = w₂ := compare_eq_iff_eq.mp h
                  exact absurd this hw
                · rintro ⟨⟨_, hwe⟩, _⟩; exact absurd hwe hw

/-- `circuitCmp C₁ C₂ = .eq ↔ C₁ = C₂` when `C₁.g = C₂.g`. -/
theorem circuitCmp_eq_iff {n : Nat} {C₁ C₂ : CanonSymAndCircuit n} (hg : C₁.g = C₂.g) :
    circuitCmp C₁ C₂ = .eq ↔ C₁ = C₂ := by
  dsimp only [circuitCmp]
  cases hcmp : compare C₁.w0 C₂.w0 with
  | lt =>
      have hlt : C₁.w0 < C₂.w0 := compare_lt_iff_lt.mp hcmp
      constructor
      · intro h; cases h
      · intro h; subst h; exact absurd hlt (lt_irrefl _)
  | gt =>
      have hgt : C₂.w0 < C₁.w0 := compare_gt_iff_gt.mp hcmp
      constructor
      · intro h; cases h
      · intro h; subst h; exact absurd hgt (lt_irrefl _)
  | eq =>
      have hw0 : C₁.w0 = C₂.w0 := compare_eq_iff_eq.mp hcmp
      have h1 := ((isCanonTermList_iff_pairwise C₁.terms).mp C₁.canon).1
      have h2 := ((isCanonTermList_iff_pairwise C₂.terms).mp C₂.canon).1
      rw [sparseWeightCmp_eq_iff (fun p hp => (h1 p hp).2) (fun p hp => (h2 p hp).2)]
      exact ⟨fun h => CanonSymAndCircuit.ext_terms hg hw0 h, fun h => congrArg CanonSymAndCircuit.terms h⟩

end Circuits

/-! ## Section 3: Exact Term Bijection, Sorted Enumeration, & `Fact 3.2` -/

section Fact32

/-- Convert `CanonTerm n` to `Fin n → Option Bool`. -/
def CanonTerm.toFun {n : Nat} (t : CanonTerm n) (i : Fin n) : Option Bool :=
  (t.lits.find? fun p => p.1 == i).map Prod.snd

private def ofFunList {n : Nat} (vs : List (Fin n)) (f : Fin n → Option Bool) : List (RawLit n) :=
  match vs with
  | [] => []
  | v :: rest =>
      match f v with
      | none => ofFunList rest f
      | some b => (v, b) :: ofFunList rest f

private theorem ofFunList_mem {n : Nat} {vs : List (Fin n)} {f : Fin n → Option Bool}
    (hnd : vs.Nodup) (q : RawLit n) :
    q ∈ ofFunList vs f ↔ q.1 ∈ vs ∧ f q.1 = some q.2 := by
  induction vs with
  | nil => simp [ofFunList]
  | cons v rest ih =>
      have hndc := List.nodup_cons.mp hnd
      have ih' := ih hndc.2
      dsimp only [ofFunList]
      cases hfv : f v with
      | none =>
          rw [ih']
          constructor
          · rintro ⟨hm, hfq⟩; exact ⟨List.mem_cons_of_mem _ hm, hfq⟩
          · rintro ⟨hm, hfq⟩
            rcases List.mem_cons.mp hm with heq | hrest
            · rw [heq, hfv] at hfq; cases hfq
            · exact ⟨hrest, hfq⟩
      | some b =>
          simp only [List.mem_cons, ih']
          constructor
          · rintro (rfl | ⟨hm, hfq⟩)
            · exact ⟨Or.inl rfl, hfv⟩
            · exact ⟨Or.inr hm, hfq⟩
          · rintro ⟨rfl | hrest, hfq⟩
            · rw [hfv, Option.some.injEq] at hfq; left; ext <;> simp [hfq]
            · right; exact ⟨hrest, hfq⟩

private theorem ofFunList_sorted {n : Nat} {vs : List (Fin n)} (hpw : vs.Pairwise (· < ·))
    (f : Fin n → Option Bool) : isSortedTerm (ofFunList vs f) = true := by
  rw [isSortedTerm_iff_pairwise]
  induction vs with
  | nil => simp [ofFunList]
  | cons v rest ih =>
      have hpc := List.pairwise_cons.mp hpw
      have ihr := ih hpc.2
      have hnd := hpw.imp ne_of_lt
      dsimp only [ofFunList]
      cases hfv : f v with
      | none => exact ihr
      | some b =>
          refine List.Pairwise.cons (fun q hq => ?_) ihr
          have hm := (ofFunList_mem (List.nodup_cons.mp hnd).2 q).mp hq
          exact hpc.1 q.1 hm.1

private theorem ofFunList_length {n : Nat} {vs : List (Fin n)} (hnd : vs.Nodup)
    (f : Fin n → Option Bool) :
    (ofFunList vs f).length = (vs.filter fun v => (f v).isSome).length := by
  induction vs with
  | nil => simp [ofFunList]
  | cons v rest ih =>
      have hndc := List.nodup_cons.mp hnd
      dsimp only [ofFunList]
      cases hfv : f v with
      | none => simp [List.filter_cons, hfv, ih hndc.2]
      | some b => simp [List.filter_cons, hfv, ih hndc.2]

private theorem pairwise_finRange (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [List.getElem_finRange] using hij

/-- Construct a `CanonTerm n` from `f : Fin n → Option Bool`. -/
def CanonTerm.ofFun {n : Nat} (f : Fin n → Option Bool) : CanonTerm n :=
  ⟨ofFunList (List.finRange n) f, ofFunList_sorted (pairwise_finRange n) f⟩

private theorem find?_of_sorted_mem {n : Nat} {xs : List (RawLit n)}
    (hs : xs.Pairwise (fun a b => a.1 < b.1)) {v : Fin n} {b : Bool} (hm : (v, b) ∈ xs) :
    xs.find? (fun p => p.1 == v) = some (v, b) := by
  induction xs with
  | nil => cases hm
  | cons p rest ih =>
      rcases p with ⟨u, c⟩
      have hpc := List.pairwise_cons.mp hs
      rcases List.mem_cons.mp hm with h1 | hrest
      · cases h1; simp [List.find?]
      · have hlt : u < v := hpc.1 (v, b) hrest
        have hne : (u == v) = false := beq_false_of_ne (ne_of_lt hlt)
        simp [List.find?, hne, ih hpc.2 hrest]

private theorem find?_of_sorted_not_mem {n : Nat} {xs : List (RawLit n)} {v : Fin n}
    (hm : ∀ b : Bool, (v, b) ∉ xs) :
    xs.find? (fun p => p.1 == v) = none := by
  rw [List.find?_eq_none]
  intro p hp
  rcases p with ⟨u, b⟩
  simp only [beq_iff_eq]
  rintro rfl
  exact hm b hp

/-- Left inverse `toFun (ofFun f) = f`. -/
theorem CanonTerm.toFun_ofFun {n : Nat} (f : Fin n → Option Bool) :
    (CanonTerm.ofFun f).toFun = f := by
  funext i
  dsimp only [CanonTerm.toFun, CanonTerm.ofFun]
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hpw := ((isSortedTerm_iff_pairwise _).mp (ofFunList_sorted (pairwise_finRange n) f))
  cases hfi : f i with
  | none =>
      rw [find?_of_sorted_not_mem fun b hb => by
        have hm := (ofFunList_mem hnd (i, b)).mp hb
        rw [hfi] at hm; cases hm.2]
      rfl
  | some b =>
      have hm : (i, b) ∈ ofFunList (List.finRange n) f :=
        (ofFunList_mem hnd (i, b)).mpr ⟨List.mem_finRange i, hfi⟩
      rw [find?_of_sorted_mem hpw hm]
      rfl

private theorem sorted_list_eq_ofFunList {n : Nat} {vs : List (Fin n)} (hpw : vs.Pairwise (· < ·))
    {xs : List (RawLit n)} (hs : xs.Pairwise (fun a b => a.1 < b.1))
    (hmem : ∀ p ∈ xs, p.1 ∈ vs) (f : Fin n → Option Bool)
    (hf : ∀ v b, v ∈ vs → (f v = some b ↔ (v, b) ∈ xs)) :
    ofFunList vs f = xs := by
  induction vs generalizing xs with
  | nil =>
      cases xs with
      | nil => rfl
      | cons q _ => exact absurd (hmem q List.mem_cons_self) (by simp)
  | cons v rest ih =>
      have hpc := List.pairwise_cons.mp hpw
      cases hfv : f v with
      | none =>
          dsimp only [ofFunList]; rw [hfv]
          have hvnot : ∀ b, (v, b) ∉ xs := fun b hb => by
            have := (hf v b List.mem_cons_self).mpr hb
            rw [hfv] at this; cases this
          refine ih hpc.2 hs (fun p hp => ?_) (fun u b hu => ?_)
          · rcases List.mem_cons.mp (hmem p hp) with heq | hrest
            · have hp' : (v, p.2) ∈ xs := by
                have heqp : (v, p.2) = p := Prod.ext heq.symm rfl
                exact heqp ▸ hp
              exact absurd hp' (hvnot p.2)
            · exact hrest
          · exact hf u b (List.mem_cons_of_mem _ hu)
      | some b =>
          dsimp only [ofFunList]; rw [hfv]; dsimp only
          have hvb : (v, b) ∈ xs := (hf v b List.mem_cons_self).mp hfv
          cases xs with
          | nil => cases hvb
          | cons q xs' =>
              rcases q with ⟨u, c⟩
              have hxs_c := List.pairwise_cons.mp hs
              rcases List.mem_cons.mp hvb with h1 | htail
              · cases h1
                congr 1
                refine ih hpc.2 hxs_c.2 (fun p hp => ?_) (fun w d hw => ?_)
                · rcases List.mem_cons.mp (hmem p (List.mem_cons_of_mem _ hp)) with heq | hrest
                  · have hlt := hxs_c.1 p hp
                    rw [heq] at hlt; exact absurd hlt (lt_irrefl v)
                  · exact hrest
                · constructor
                  · intro hfw
                    rcases List.mem_cons.mp ((hf w d (List.mem_cons_of_mem _ hw)).mp hfw) with
                      h1 | h2
                    · cases h1
                      exact absurd hw ((List.nodup_cons.mp (hpw.imp ne_of_lt)).1)
                    · exact h2
                  · intro hm
                    exact (hf w d (List.mem_cons_of_mem _ hw)).mpr (List.mem_cons_of_mem _ hm)
              · have hvu : u < v := hxs_c.1 (v, b) htail
                rcases List.mem_cons.mp (hmem (u, c) List.mem_cons_self) with heq | hrest
                · cases heq; exact absurd hvu (lt_irrefl _)
                · exact absurd (hpc.1 u hrest) (not_lt_of_gt hvu)

private theorem find?_fst_eq {n : Nat} {xs : List (RawLit n)} {v : Fin n} {p : RawLit n}
    (h : xs.find? (fun q => q.1 == v) = some p) : p.1 = v := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons q tl ih =>
      dsimp only [List.find?] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp_all
      · exact ih h

/-- Right inverse `ofFun (toFun t) = t`. -/
theorem CanonTerm.ofFun_toFun {n : Nat} (t : CanonTerm n) :
    CanonTerm.ofFun t.toFun = t := by
  apply CanonTerm.ext
  have hs := (isSortedTerm_iff_pairwise t.lits).mp t.sorted
  refine sorted_list_eq_ofFunList (pairwise_finRange n) hs (fun _ _ => List.mem_finRange _) t.toFun
    (fun v b _ => ?_)
  dsimp only [CanonTerm.toFun]
  constructor
  · intro h
    cases hf : t.lits.find? (fun p => p.1 == v) with
    | none => rw [hf] at h; cases h
    | some p =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have hmem := List.mem_of_find?_eq_some hf
        have hpred : p.1 = v := find?_fst_eq hf
        rw [← hpred, ← h]
        exact hmem
  · intro hm
    rw [find?_of_sorted_mem hs hm]
    rfl

/-- Explicit equivalence `CanonTerm n ≃ (Fin n → Option Bool)`. -/
def CanonTerm.equivOption (n : Nat) : CanonTerm n ≃ (Fin n → Option Bool) where
  toFun := CanonTerm.toFun
  invFun := CanonTerm.ofFun
  left_inv := CanonTerm.ofFun_toFun
  right_inv := CanonTerm.toFun_ofFun

instance {n : Nat} : Fintype (CanonTerm n) :=
  Fintype.ofEquiv (Fin n → Option Bool) (CanonTerm.equivOption n).symm

private theorem width_ofFun {n : Nat} (f : Fin n → Option Bool) :
    (CanonTerm.ofFun f).width = (Finset.univ.filter fun i : Fin n => (f i).isSome).card := by
  dsimp only [CanonTerm.width, CanonTerm.ofFun]
  rw [ofFunList_length (List.nodup_finRange n) f]
  have hnd : ((List.finRange n).filter fun v => (f v).isSome).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [List.mem_filter, List.mem_finRange]

private def optionFunToSigma (n : Nat) :
    (Fin n → Option Bool) ≃ Σ S : Finset (Fin n), (S → Bool) where
  toFun f := ⟨Finset.univ.filter fun i => (f i).isSome,
    fun ⟨i, hi⟩ => (f i).get (Finset.mem_filter.mp hi).2⟩
  invFun p i := if h : i ∈ p.1 then some (p.2 ⟨i, h⟩) else none
  left_inv f := by
    funext i
    cases hfi : f i with
    | none => simp [hfi]
    | some b => simp [hfi]
  right_inv p := by
    rcases p with ⟨S, g⟩
    have hsigma : ∀ (S' : Finset (Fin n)) (h : S' = S) (g' : S' → Bool),
        (∀ i (hi : i ∈ S'), g' ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) →
        (⟨S', g'⟩ : Σ T : Finset (Fin n), T → Bool) = ⟨S, g⟩ := by
      rintro S' rfl g' hg
      congr 1; funext ⟨i, hi⟩; exact hg i hi
    refine hsigma _ (by ext i; by_cases hi : i ∈ S <;> simp [hi]) _ (fun i hi => ?_)
    have hiS : i ∈ S := by
      by_cases h : i ∈ S
      · exact h
      · simp [h] at hi
    simp [hiS]

/-- Exact combinatorial identity (`Fact 3.2` term count):
`#{t : CanonTerm n | t.width ≤ k} = ∑_{i=0}^k 2^i · C(n, i)`. -/
theorem card_canonTerms_le (n k : Nat) :
    (Finset.univ.filter fun t : CanonTerm n => t.width ≤ k).card =
      ∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i := by
  have hbij1 :
      (Finset.univ.filter fun t : CanonTerm n => t.width ≤ k).card =
        (Finset.univ.filter fun f : Fin n → Option Bool =>
          (Finset.univ.filter fun i : Fin n => (f i).isSome).card ≤ k).card := by
    refine Finset.card_bij (fun t _ => t.toFun) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq := width_ofFun t.toFun
      rw [CanonTerm.ofFun_toFun t] at heq
      rw [← heq]
      exact ht.2
    · intro t₁ _ t₂ _ h
      exact (CanonTerm.equivOption n).injective h
    · intro f hf
      rw [Finset.mem_filter] at hf
      refine ⟨CanonTerm.ofFun f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        CanonTerm.toFun_ofFun f⟩
      rw [width_ofFun]; exact hf.2
  rw [hbij1]
  let Ssets : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k
  have hbij2 :
      (Finset.univ.filter fun f : Fin n → Option Bool =>
        (Finset.univ.filter fun i : Fin n => (f i).isSome).card ≤ k).card =
        (Ssets.sigma fun S => (Finset.univ : Finset (S → Bool))).card := by
    refine Finset.card_bij (fun f _ => optionFunToSigma n f) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩,
        Finset.mem_univ _⟩
    · intro f₁ _ f₂ _ h
      exact (optionFunToSigma n).injective h
    · intro p hp
      rw [Finset.mem_sigma] at hp
      have hS := (Finset.mem_filter.mp hp.1).2
      refine ⟨(optionFunToSigma n).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (optionFunToSigma n).apply_symm_apply p⟩
      have hfst : (Finset.univ.filter fun i : Fin n =>
          ((optionFunToSigma n).symm p i).isSome) = p.1 := by
        ext i; dsimp only [optionFunToSigma]; by_cases hi : i ∈ p.1 <;> simp [hi]
      rw [hfst]; exact hS
  rw [hbij2, Finset.card_sigma]
  have hcard_fn : ∀ S : Finset (Fin n),
      (Finset.univ : Finset (S → Bool)).card = 2 ^ S.card := by
    intro S
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  simp_rw [hcard_fn]
  have hpart : Ssets = (Finset.range (k + 1)).biUnion
      (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Ssets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨_, hi, hcard⟩ => hcard ▸ hi⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)), 2 ^ S.card =
        ∑ _S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)), 2 ^ i := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- `Fact 3.2` polynomial upper bound: `∑_{i=0}^k 2^i C(n, i) ≤ (k + 1) · (2n)^k`
whenever `1 ≤ n ∨ k = 0` (including `0^0 = 1` at `k = 0`). -/
theorem sum_two_pow_choose_le {n k : Nat} (h : 1 ≤ n ∨ k = 0) :
    ∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i ≤ (k + 1) * (2 * n) ^ k := by
  have hterm : ∀ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i ≤ (2 * n) ^ k := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : Nat.choose n i ≤ n ^ i := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose n i
      have hpow : Nat.descFactorial n i ≤ n ^ i := Nat.descFactorial_le_pow n i
      have hfac : 1 ≤ i.factorial := Nat.factorial_pos i
      calc Nat.choose n i ≤ i.factorial * Nat.choose n i := Nat.le_mul_of_pos_left _ hfac
        _ = Nat.descFactorial n i := hdesc.symm
        _ ≤ n ^ i := hpow
    have hmul : 2 ^ i * Nat.choose n i ≤ (2 * n) ^ i := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left (2 ^ i) hch
    rcases h with hn1 | rfl
    · have h2n : 1 ≤ 2 * n := by omega
      exact hmul.trans (Nat.pow_le_pow_right h2n hik)
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [hmul]
  calc ∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i
      ≤ ∑ _i ∈ Finset.range (k + 1), (2 * n) ^ k := Finset.sum_le_sum hterm
    _ = (k + 1) * (2 * n) ^ k := by simp [Finset.sum_const, smul_eq_mul]

/-- Refutation showing `1 ≤ n ∨ k = 0` cannot be omitted in `sum_two_pow_choose_le`: at `n = 0,
k = 1`, `∑_{i=0}^1 2^i C(0, i) = 1 > 0 = (1 + 1) * (2 * 0)^1`. -/
theorem sum_two_pow_choose_n0_k1_refutation :
    ∑ i ∈ Finset.range 2, 2 ^ i * Nat.choose 0 i = 1 ∧ (1 + 1) * (2 * 0) ^ 1 = 0 := by
  decide

private def buildTermsRaw {n : Nat} : List (Fin n) → Nat → List (List (RawLit n))
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | v :: rest, r + 1 =>
      [] :: ((buildTermsRaw rest r).map ((v, false) :: ·) ++
        (buildTermsRaw rest r).map ((v, true) :: ·) ++ (buildTermsRaw rest (r + 1)).tail)

private theorem buildTermsRaw_head {n : Nat} (vs : List (Fin n)) (k : Nat) :
    ∃ tl, buildTermsRaw vs k = [] :: tl := by
  cases vs with
  | nil => exact ⟨[], rfl⟩
  | cons v rest =>
      cases k with
      | zero => exact ⟨[], rfl⟩
      | succ r => exact ⟨_, rfl⟩

private theorem buildTermsRaw_props {n : Nat} (vs : List (Fin n)) (k : Nat)
    (hpw : vs.Pairwise (· < ·)) :
    (∀ xs ∈ buildTermsRaw vs k,
      isSortedTerm xs = true ∧ xs.length ≤ k ∧ ∀ p ∈ xs, p.1 ∈ vs) ∧
    (∀ xs, isSortedTerm xs = true → xs.length ≤ k → (∀ p ∈ xs, p.1 ∈ vs) →
      xs ∈ buildTermsRaw vs k) ∧
    (buildTermsRaw vs k).Pairwise (fun a b => rawTermCmp a b = .lt) := by
  induction vs generalizing k with
  | nil =>
      refine ⟨fun xs hx => ?_, fun xs _ _ hmem => ?_, by simp [buildTermsRaw]⟩
      · simp only [buildTermsRaw, List.mem_singleton] at hx; subst hx; simp [isSortedTerm]
      · cases xs with
        | nil => simp [buildTermsRaw]
        | cons p _ => exact absurd (hmem p List.mem_cons_self) (by simp)
  | cons v rest ih =>
      have hpc := List.pairwise_cons.mp hpw
      cases k with
      | zero =>
          refine ⟨fun xs hx => ?_, fun xs _ hlen _ => ?_, by simp [buildTermsRaw]⟩
          · simp only [buildTermsRaw, List.mem_singleton] at hx; subst hx; simp [isSortedTerm]
          · rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)]; simp [buildTermsRaw]
      | succ r =>
          obtain ⟨hpr_r, hcmp_r, hp_r⟩ := ih r hpc.2
          obtain ⟨hpr_s, hcmp_s, hp_s⟩ := ih (r + 1) hpc.2
          obtain ⟨tl_s, htl_s⟩ := buildTermsRaw_head rest (r + 1)
          have htail_mem : ∀ xs, xs ∈ (buildTermsRaw rest (r + 1)).tail ↔
              xs ≠ [] ∧ xs ∈ buildTermsRaw rest (r + 1) := by
            intro xs
            rw [htl_s, List.tail_cons, List.mem_cons]
            constructor
            · intro hx
              have hlt := (List.pairwise_cons.mp (htl_s ▸ hp_s)).1 xs hx
              exact ⟨fun h => by subst h; simp [rawTermCmp] at hlt, Or.inr hx⟩
            · rintro ⟨hne, rfl | hx⟩
              · exact absurd rfl hne
              · exact hx
          have htail_pw : (buildTermsRaw rest (r + 1)).tail.Pairwise (fun a b => rawTermCmp a b = .lt) := by
            rw [htl_s] at hp_s ⊢
            exact (List.pairwise_cons.mp hp_s).2
          have hhead_lt : ∀ xs, isSortedTerm xs = true → (∀ p ∈ xs, p.1 ∈ rest) →
              rawTermCmp ((v, false) :: []) xs = .lt → True := fun _ _ _ _ => trivial
          have hpair_vf : ((buildTermsRaw rest r).map ((v, false) :: ·)).Pairwise
              (fun a b => rawTermCmp a b = .lt) := by
            rw [List.pairwise_map]
            refine hp_r.imp fun {a b} hab => ?_
            simp [rawTermCmp, lt_irrefl, hab]
          have hpair_vt : ((buildTermsRaw rest r).map ((v, true) :: ·)).Pairwise
              (fun a b => rawTermCmp a b = .lt) := by
            rw [List.pairwise_map]
            refine hp_r.imp fun {a b} hab => ?_
            simp [rawTermCmp, lt_irrefl, hab]
          have hmem_fn : ∀ xs ∈ buildTermsRaw (v :: rest) (r + 1),
              isSortedTerm xs = true ∧ xs.length ≤ r + 1 ∧ ∀ p ∈ xs, p.1 ∈ v :: rest := by
            intro xs hx
            simp only [buildTermsRaw, List.mem_cons, List.mem_append, List.mem_map] at hx
            rcases hx with rfl | ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | htl)
            · refine ⟨rfl, Nat.zero_le _, fun _ hm => by cases hm⟩
            · obtain ⟨hsa, hla, hma⟩ := hpr_r a ha
              refine ⟨?_, by simp [hla], fun p hp => ?_⟩
              · rw [isSortedTerm_iff_pairwise]
                exact List.Pairwise.cons (fun q hq => hpc.1 q.1 (hma q hq))
                  ((isSortedTerm_iff_pairwise a).mp hsa)
              · rcases List.mem_cons.mp hp with rfl | hqa
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hma p hqa)
            · obtain ⟨hsa, hla, hma⟩ := hpr_r a ha
              refine ⟨?_, by simp [hla], fun p hp => ?_⟩
              · rw [isSortedTerm_iff_pairwise]
                exact List.Pairwise.cons (fun q hq => hpc.1 q.1 (hma q hq))
                  ((isSortedTerm_iff_pairwise a).mp hsa)
              · rcases List.mem_cons.mp hp with rfl | hqa
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hma p hqa)
            · obtain ⟨_, hms⟩ := (htail_mem xs).mp htl
              obtain ⟨hss, hls, hmas⟩ := hpr_s xs hms
              exact ⟨hss, hls, fun p hp => List.mem_cons_of_mem _ (hmas p hp)⟩
          have hcomp_fn : ∀ xs, isSortedTerm xs = true → xs.length ≤ r + 1 →
              (∀ p ∈ xs, p.1 ∈ v :: rest) → xs ∈ buildTermsRaw (v :: rest) (r + 1) := by
            intro xs hxs hlen hmem
            simp only [buildTermsRaw, List.mem_cons, List.mem_append, List.mem_map]
            cases xs with
            | nil => left; rfl
            | cons q tl =>
                rcases q with ⟨u, b⟩
                have hxs_pw := (isSortedTerm_iff_pairwise ((u, b) :: tl)).mp hxs
                have hxs_c := List.pairwise_cons.mp hxs_pw
                have htl_s' : isSortedTerm tl = true :=
                  (isSortedTerm_iff_pairwise tl).mpr hxs_c.2
                rcases List.mem_cons.mp (hmem (u, b) List.mem_cons_self) with heq | hrest
                · cases heq
                  have htl_mem : ∀ p ∈ tl, p.1 ∈ rest := fun p hp => by
                    rcases List.mem_cons.mp (hmem p (List.mem_cons_of_mem _ hp)) with h1 | h2
                    · have hlt := hxs_c.1 p hp
                      rw [h1] at hlt; exact absurd hlt (lt_irrefl u)
                    · exact h2
                  have htl_len : tl.length ≤ r := by simp only [List.length_cons] at hlen; omega
                  have htl_in := hcmp_r tl htl_s' htl_len htl_mem
                  cases b
                  · right; left; left; exact ⟨tl, htl_in, rfl⟩
                  · right; left; right; exact ⟨tl, htl_in, rfl⟩
                · have hxs_mem : ∀ p ∈ (u, b) :: tl, p.1 ∈ rest := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hrest
                    · rcases List.mem_cons.mp (hmem p (List.mem_cons_of_mem _ hp')) with h1 | h2
                      · have hlt := hxs_c.1 p hp'
                        rw [h1] at hlt
                        exact absurd (hpc.1 u hrest) (not_lt_of_gt hlt)
                      · exact h2
                  right; right
                  exact (htail_mem _).mpr ⟨List.cons_ne_nil _ _, hcmp_s _ hxs hlen hxs_mem⟩
          have hpw_fn : (buildTermsRaw (v :: rest) (r + 1)).Pairwise
              (fun a b => rawTermCmp a b = .lt) := by
            dsimp only [buildTermsRaw]
            refine List.Pairwise.cons (fun b hb => ?_) ?_
            · cases b with
              | nil =>
                  simp only [List.mem_append, List.mem_map] at hb
                  rcases hb with (⟨a, _, h⟩ | ⟨a, _, h⟩) | htl
                  · cases h
                  · cases h
                  · exact absurd rfl ((htail_mem []).mp htl).1
              | cons _ _ => rfl
            · rw [List.pairwise_append]
              refine ⟨?_, htail_pw, fun a ha b hb => ?_⟩
              · rw [List.pairwise_append]
                refine ⟨hpair_vf, hpair_vt, fun a ha b hb => ?_⟩
                rw [List.mem_map] at ha hb
                rcases ha with ⟨a', _, rfl⟩
                rcases hb with ⟨b', _, rfl⟩
                simp [rawTermCmp, lt_irrefl]
              · obtain ⟨_, hbs⟩ := (htail_mem b).mp hb
                obtain ⟨_, _, hb_mem⟩ := hpr_s b hbs
                cases b with
                | nil => exact absurd rfl ((htail_mem []).mp hb).1
                | cons q tl =>
                    rcases q with ⟨u, bu⟩
                    have hvu : v < u := hpc.1 u (hb_mem (u, bu) List.mem_cons_self)
                    rw [List.mem_append, List.mem_map, List.mem_map] at ha
                    rcases ha with ⟨a', _, rfl⟩ | ⟨a', _, rfl⟩
                    · simp [rawTermCmp, hvu]
                    · simp [rawTermCmp, hvu]
          exact ⟨hmem_fn, hcomp_fn, hpw_fn⟩

/-- Sorted duplicate-free list of all `CanonTerm n` of width at most `k`. -/
def allCanonTermsLE (n k : Nat) : List (CanonTerm n) :=
  (buildTermsRaw (List.finRange n) k).filterMap toCanon?

private theorem filterMap_toCanon_mem {n : Nat} (L : List (List (RawLit n)))
    (hL : ∀ xs ∈ L, isSortedTerm xs = true) (t : CanonTerm n) :
    t ∈ L.filterMap toCanon? ↔ t.lits ∈ L := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      have ha : isSortedTerm a = true := hL a List.mem_cons_self
      rw [List.filterMap_cons, toCanon?_of_sorted ha]
      simp only [List.mem_cons, ih fun xs hx => hL xs (List.mem_cons_of_mem _ hx)]
      constructor
      · rintro (rfl | hm)
        · exact Or.inl rfl
        · exact Or.inr hm
      · rintro (hm | hm)
        · left; exact CanonTerm.ext hm
        · right; exact hm

private theorem filterMap_toCanon_pairwise {n : Nat} (L : List (List (RawLit n)))
    (hL : ∀ xs ∈ L, isSortedTerm xs = true)
    (hpw : L.Pairwise (fun a b => rawTermCmp a b = .lt)) :
    (L.filterMap toCanon?).Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      have ha : isSortedTerm a = true := hL a List.mem_cons_self
      have hpc := List.pairwise_cons.mp hpw
      have hrest : ∀ xs ∈ rest, isSortedTerm xs = true :=
        fun xs hx => hL xs (List.mem_cons_of_mem _ hx)
      rw [List.filterMap_cons, toCanon?_of_sorted ha, List.pairwise_cons]
      refine ⟨fun t₂ ht₂ => ?_, ih hrest hpc.2⟩
      exact hpc.1 t₂.lits ((filterMap_toCanon_mem rest hrest t₂).mp ht₂)

/-- Membership, strict ordering, and exact length of `allCanonTermsLE n k`. -/
theorem allCanonTermsLE_spec (n k : Nat) :
    (∀ t : CanonTerm n, t ∈ allCanonTermsLE n k ↔ t.width ≤ k) ∧
    (allCanonTermsLE n k).Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) ∧
    (allCanonTermsLE n k).Nodup ∧
    (allCanonTermsLE n k).length = ∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i := by
  have hbp := buildTermsRaw_props (List.finRange n) k (pairwise_finRange n)
  have hsort : ∀ xs ∈ buildTermsRaw (List.finRange n) k, isSortedTerm xs = true :=
    fun xs hx => (hbp.1 xs hx).1
  have hmem : ∀ t : CanonTerm n, t ∈ allCanonTermsLE n k ↔ t.width ≤ k := by
    intro t
    dsimp only [allCanonTermsLE]
    rw [filterMap_toCanon_mem _ hsort t]
    exact ⟨fun hm => (hbp.1 t.lits hm).2.1,
      fun hwk => hbp.2.1 t.lits t.sorted hwk (fun _ _ => List.mem_finRange _)⟩
  have hpw : (allCanonTermsLE n k).Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) :=
    filterMap_toCanon_pairwise _ hsort hbp.2.2
  have hnd : (allCanonTermsLE n k).Nodup := by
    refine hpw.imp fun {a b} hlt heq => ?_
    subst heq
    have := (canonTermCmp_eq_iff a a).mpr rfl
    rw [this] at hlt; cases hlt
  have hlen : (allCanonTermsLE n k).length = ∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i := by
    rw [← List.toFinset_card_of_nodup hnd, ← card_canonTerms_le n k]
    congr 1
    ext t
    simp [List.mem_toFinset, hmem t]
  exact ⟨hmem, hpw, hnd, hlen⟩

/-- Sorted list of all nonempty `CanonTerm n` of width `1 ≤ t.width ≤ k`. -/
def nonemptyCanonTermsLE (n k : Nat) : List (CanonTerm n) :=
  (allCanonTermsLE n k).filter fun t => decide (0 < t.width)

/-- Membership, strict ordering, and exact length of `nonemptyCanonTermsLE n k`. -/
theorem nonemptyCanonTermsLE_spec (n k : Nat) :
    (∀ t : CanonTerm n, t ∈ nonemptyCanonTermsLE n k ↔ 0 < t.width ∧ t.width ≤ k) ∧
    (nonemptyCanonTermsLE n k).Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) ∧
    (nonemptyCanonTermsLE n k).length + 1 =
      ∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i := by
  obtain ⟨hmem, hpw, hnd, hlen⟩ := allCanonTermsLE_spec n k
  have hm : ∀ t : CanonTerm n, t ∈ nonemptyCanonTermsLE n k ↔ 0 < t.width ∧ t.width ≤ k := by
    intro t
    simp [nonemptyCanonTermsLE, List.mem_filter, hmem t, and_comm]
  have hp : (nonemptyCanonTermsLE n k).Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) :=
    hpw.filter _
  have hsplit : (allCanonTermsLE n k).length =
      (nonemptyCanonTermsLE n k).length +
        ((allCanonTermsLE n k).filter fun t => !decide (0 < t.width)).length :=
    List.length_eq_length_filter_add (l := allCanonTermsLE n k) fun t => decide (0 < t.width)
  have hzero : ((allCanonTermsLE n k).filter fun t => !decide (0 < t.width)).length = 1 := by
    have hnd0 : ((allCanonTermsLE n k).filter fun t => !decide (0 < t.width)).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd0, Finset.card_eq_one]
    refine ⟨CanonTerm.empty n, ?_⟩
    ext t
    simp only [List.mem_toFinset, List.mem_filter, hmem t, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt, Nat.le_zero, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h0⟩
      exact CanonTerm.ext (List.eq_nil_of_length_eq_zero h0)
    · rintro rfl
      exact ⟨Nat.zero_le _, rfl⟩
  exact ⟨hm, hp, by rw [← hlen, hsplit, hzero]⟩

/-- Sorted list of all integers `z` with `z.natAbs ≤ w` (`[-w, ..., w]`). -/
def intRange (w : Nat) : List Int :=
  (List.range (2 * w + 1)).map fun j : Nat => (j : Int) - (w : Int)

private theorem int_natAbs_le_iff (z : Int) (w : Nat) :
    z.natAbs ≤ w ↔ -(w : Int) ≤ z ∧ z ≤ (w : Int) := by
  cases z <;> omega

/-- Properties of `intRange w`: exact length `2w + 1`, membership `z.natAbs ≤ w`, strictly sorted. -/
theorem intRange_spec (w : Nat) :
    (intRange w).length = 2 * w + 1 ∧
    (∀ z : Int, z ∈ intRange w ↔ z.natAbs ≤ w) ∧
    (intRange w).Pairwise (· < ·) := by
  refine ⟨by simp [intRange], fun z => ?_, ?_⟩
  · simp only [intRange, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [int_natAbs_le_iff]
      have hjI : (j : Int) < 2 * (w : Int) + 1 := by exact_mod_cast hj
      constructor <;> omega
    · intro hz
      rw [int_natAbs_le_iff] at hz
      have hzw : (0 : Int) ≤ z + (w : Int) := by omega
      have htonat : ((z + (w : Int)).toNat : Int) = z + (w : Int) := Int.toNat_of_nonneg hzw
      refine ⟨(z + (w : Int)).toNat, ?_, ?_⟩
      · have hlt : ((z + (w : Int)).toNat : Int) < 2 * (w : Int) + 1 := by omega
        exact_mod_cast hlt
      · omega
  · dsimp only [intRange]
    rw [List.pairwise_map (f := fun j : Nat => (j : Int) - (w : Int))]
    exact List.pairwise_lt_range.imp fun {a b} hab => by
      have habI : (a : Int) < (b : Int) := by exact_mod_cast hab
      omega

/-- Sorted enumerator of canonical weighted term maps `(t, w_t)` over `ts` with `|w_t| ≤ w`. -/
def enumerateTermMaps {n : Nat} : List (CanonTerm n) → Nat → List (List (CanonTerm n × Int))
  | [], _ => [[]]
  | t :: rest, w =>
      (intRange w).flatMap fun wt =>
        if wt == 0 then enumerateTermMaps rest w
        else (enumerateTermMaps rest w).map ((t, wt) :: ·)

private theorem sparseWeightCmp_prepend_lt {n : Nat} (t : CanonTerm n) (w : Int)
    {a b : List (CanonTerm n × Int)} (hab : sparseWeightCmp a b = .lt) :
    sparseWeightCmp ((t, w) :: a) ((t, w) :: b) = .lt := by
  simp only [sparseWeightCmp, (canonTermCmp_eq_iff t t).mpr rfl, beq_self_eq_true, ↓reduceIte,
    hab]

private theorem sparseWeightCmp_cross {n : Nat} (t : CanonTerm n) {wt₁ wt₂ : Int}
    (hlt : wt₁ < wt₂) {a b : List (CanonTerm n × Int)}
    (ha : ∀ p ∈ a, canonTermCmp t p.1 = .lt) (hb : ∀ p ∈ b, canonTermCmp t p.1 = .lt) :
    sparseWeightCmp (if wt₁ == 0 then a else (t, wt₁) :: a)
      (if wt₂ == 0 then b else (t, wt₂) :: b) = .lt := by
  by_cases h1 : wt₁ = 0
  · subst h1
    have h2ne : wt₂ ≠ 0 := ne_of_gt hlt
    have h2f : (wt₂ == 0) = false := beq_false_of_ne h2ne
    simp only [beq_self_eq_true, ↓reduceIte, h2f, Bool.false_eq_true]
    cases a with
    | nil =>
        simp only [sparseWeightCmp]
        exact compare_lt_iff_lt.mpr hlt
    | cons p a' =>
        rcases p with ⟨ta, wa⟩
        have hta : canonTermCmp t ta = .lt := ha (ta, wa) List.mem_cons_self
        have hgt : canonTermCmp ta t = .gt := by
          have hs := canonTermCmp_swap ta t
          rw [hta] at hs
          cases h : canonTermCmp ta t <;> simp [h, Ordering.swap] at hs
          rfl
        simp only [sparseWeightCmp, hgt]
        exact compare_lt_iff_lt.mpr hlt
  · have h1f : (wt₁ == 0) = false := beq_false_of_ne h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : wt₂ = 0
    · subst h2
      simp only [beq_self_eq_true, ↓reduceIte]
      cases b with
      | nil =>
          simp only [sparseWeightCmp]
          exact compare_lt_iff_lt.mpr hlt
      | cons q b' =>
          rcases q with ⟨tb, wb⟩
          have htb : canonTermCmp t tb = .lt := hb (tb, wb) List.mem_cons_self
          simp only [sparseWeightCmp, htb]
          exact compare_lt_iff_lt.mpr hlt
    · have h2f : (wt₂ == 0) = false := beq_false_of_ne h2
      have hne12 : (wt₁ == wt₂) = false := beq_false_of_ne (ne_of_lt hlt)
      simp only [h2f, Bool.false_eq_true, ↓reduceIte, sparseWeightCmp,
        (canonTermCmp_eq_iff t t).mpr rfl, hne12]
      exact compare_lt_iff_lt.mpr hlt

private theorem enumerateTermMaps_spec {n : Nat} (ts : List (CanonTerm n)) (w : Nat)
    (hpw : ts.Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt))
    (hpos : ∀ t ∈ ts, 0 < t.width) :
    (enumerateTermMaps ts w).length = (2 * w + 1) ^ ts.length ∧
    (∀ xs ∈ enumerateTermMaps ts w,
      isCanonTermList xs = true ∧ ∀ p ∈ xs, p.1 ∈ ts ∧ p.2.natAbs ≤ w) ∧
    (∀ xs, isCanonTermList xs = true → (∀ p ∈ xs, p.1 ∈ ts ∧ p.2.natAbs ≤ w) →
      xs ∈ enumerateTermMaps ts w) ∧
    (enumerateTermMaps ts w).Pairwise (fun a b => sparseWeightCmp a b = .lt) := by
  induction ts with
  | nil =>
      refine ⟨by simp [enumerateTermMaps], fun xs hx => ?_, fun xs _ hmem => ?_,
        by simp [enumerateTermMaps]⟩
      · simp only [enumerateTermMaps, List.mem_singleton] at hx; subst hx; simp [isCanonTermList]
      · cases xs with
        | nil => simp [enumerateTermMaps]
        | cons p _ => exact absurd (hmem p List.mem_cons_self).1 (by simp)
  | cons t rest ih =>
      have hpc := List.pairwise_cons.mp hpw
      have ht_pos : 0 < t.width := hpos t List.mem_cons_self
      obtain ⟨hlen_r, hmem_r, hcomp_r, hpw_r⟩ :=
        ih hpc.2 (fun u hu => hpos u (List.mem_cons_of_mem _ hu))
      obtain ⟨hir_len, hir_mem, hir_pw⟩ := intRange_spec w
      have hlen_fn : (enumerateTermMaps (t :: rest) w).length = (2 * w + 1) ^ (t :: rest).length := by
        dsimp only [enumerateTermMaps]
        rw [List.length_flatMap]
        have hconst : ((intRange w).map fun wt =>
            (if wt == 0 then enumerateTermMaps rest w
            else (enumerateTermMaps rest w).map ((t, wt) :: ·)).length) =
            List.replicate (intRange w).length (enumerateTermMaps rest w).length := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_map, List.getElem_replicate]
          split_ifs <;> simp
        rw [hconst, List.sum_replicate, smul_eq_mul, hir_len, hlen_r, List.length_cons, pow_succ']
      have hmem_fn : ∀ xs ∈ enumerateTermMaps (t :: rest) w,
          isCanonTermList xs = true ∧ ∀ p ∈ xs, p.1 ∈ t :: rest ∧ p.2.natAbs ≤ w := by
        intro xs hx
        simp only [enumerateTermMaps, List.mem_flatMap] at hx
        rcases hx with ⟨wt, hwt, hxs⟩
        have hwt_abs : wt.natAbs ≤ w := (hir_mem wt).mp hwt
        by_cases h0 : wt = 0
        · subst h0
          simp only [beq_self_eq_true, ↓reduceIte] at hxs
          obtain ⟨hc, hm⟩ := hmem_r xs hxs
          exact ⟨hc, fun p hp => ⟨List.mem_cons_of_mem _ (hm p hp).1, (hm p hp).2⟩⟩
        · have h0f : (wt == 0) = false := beq_false_of_ne h0
          simp only [h0f, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hxs
          rcases hxs with ⟨ys, hys, rfl⟩
          obtain ⟨hc, hm⟩ := hmem_r ys hys
          obtain ⟨hcm, hcpw⟩ := (isCanonTermList_iff_pairwise ys).mp hc
          have hcan : isCanonTermList ((t, wt) :: ys) = true := by
            rw [isCanonTermList_iff_pairwise]
            refine ⟨fun p hp => ?_, List.Pairwise.cons (fun q hq => hpc.1 q.1 (hm q hq).1) hcpw⟩
            rcases List.mem_cons.mp hp with rfl | hy
            · exact ⟨ht_pos, h0⟩
            · exact hcm p hy
          refine ⟨hcan, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hy
          · exact ⟨List.mem_cons_self, hwt_abs⟩
          · exact ⟨List.mem_cons_of_mem _ (hm p hy).1, (hm p hy).2⟩
      have hcomp_fn : ∀ xs, isCanonTermList xs = true →
          (∀ p ∈ xs, p.1 ∈ t :: rest ∧ p.2.natAbs ≤ w) →
          xs ∈ enumerateTermMaps (t :: rest) w := by
        intro xs hcan hm
        simp only [enumerateTermMaps, List.mem_flatMap]
        obtain ⟨hcm, hcpw⟩ := (isCanonTermList_iff_pairwise xs).mp hcan
        cases xs with
        | nil =>
            refine ⟨0, (hir_mem 0).mpr (Nat.zero_le w), ?_⟩
            simp [hcomp_r [] (by simp [isCanonTermList]) (fun _ h => by cases h)]
        | cons q ys =>
            rcases q with ⟨u, wt⟩
            have hqm := hm (u, wt) List.mem_cons_self
            rcases List.mem_cons.mp hqm.1 with rfl | hrest
            · have hnz : wt ≠ 0 := (hcm (u, wt) List.mem_cons_self).2
              have hf : (wt == 0) = false := beq_false_of_ne hnz
              refine ⟨wt, (hir_mem wt).mpr hqm.2, ?_⟩
              simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_map]
              refine ⟨ys, hcomp_r ys (isCanonTermList_tail hcan) (fun p hp => ?_), rfl⟩
              have hpm := hm p (List.mem_cons_of_mem _ hp)
              rcases List.mem_cons.mp hpm.1 with h1 | h2
              · have hlt := (List.pairwise_cons.mp hcpw).1 p hp
                rw [h1, (canonTermCmp_eq_iff u u).mpr rfl] at hlt; cases hlt
              · exact ⟨h2, hpm.2⟩
            · refine ⟨0, (hir_mem 0).mpr (Nat.zero_le w), ?_⟩
              simp only [beq_self_eq_true, ↓reduceIte]
              refine hcomp_r ((u, wt) :: ys) hcan fun p hp => ?_
              rcases List.mem_cons.mp hp with rfl | hpy
              · exact ⟨hrest, hqm.2⟩
              · have hpm := hm p hp
                rcases List.mem_cons.mp hpm.1 with h1 | h2
                · have hlt := (List.pairwise_cons.mp hcpw).1 p hpy
                  rw [h1] at hlt
                  have htu : canonTermCmp t u = .lt := hpc.1 u hrest
                  have hct := canonTermCmp_lt_trans htu hlt
                  rw [(canonTermCmp_eq_iff t t).mpr rfl] at hct; cases hct
                · exact ⟨h2, hpm.2⟩
      have hpw_fn : (enumerateTermMaps (t :: rest) w).Pairwise (fun a b => sparseWeightCmp a b = .lt) := by
        dsimp only [enumerateTermMaps]
        rw [List.pairwise_flatMap]
        refine ⟨fun wt _ => ?_, ?_⟩
        · by_cases h0 : wt = 0
          · subst h0; simp [hpw_r]
          · have hf : (wt == 0) = false := beq_false_of_ne h0
            simp only [hf, Bool.false_eq_true, ↓reduceIte, List.pairwise_map]
            exact hpw_r.imp fun h => sparseWeightCmp_prepend_lt t wt h
        · refine hir_pw.imp fun {wt₁ wt₂} hlt a ha b hb => ?_
          have extract : ∀ wt ys,
              ys ∈ (if wt == 0 then enumerateTermMaps rest w
                else (enumerateTermMaps rest w).map ((t, wt) :: ·)) →
              ∃ y0 ∈ enumerateTermMaps rest w,
                ys = if wt == 0 then y0 else (t, wt) :: y0 := by
            intro wt ys hys
            by_cases h0 : wt = 0
            · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hys ⊢; exact ⟨ys, hys, rfl⟩
            · have hf : (wt == 0) = false := beq_false_of_ne h0
              simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hys ⊢
              rcases hys with ⟨y0, hy0, rfl⟩
              exact ⟨y0, hy0, rfl⟩
          obtain ⟨a0, ha0, rfl⟩ := extract wt₁ a ha
          obtain ⟨b0, hb0, rfl⟩ := extract wt₂ b hb
          have ha_lt : ∀ p ∈ a0, canonTermCmp t p.1 = .lt := fun p hp =>
            hpc.1 p.1 ((hmem_r a0 ha0).2 p hp).1
          have hb_lt : ∀ p ∈ b0, canonTermCmp t p.1 = .lt := fun p hp =>
            hpc.1 p.1 ((hmem_r b0 hb0).2 p hp).1
          exact sparseWeightCmp_cross t hlt ha_lt hb_lt
      exact ⟨hlen_fn, hmem_fn, hcomp_fn, hpw_fn⟩

private def toCirc? {n : Nat} (g : Int → Bool) (w0 : Int) (xs : List (CanonTerm n × Int)) :
    Option (CanonSymAndCircuit n) :=
  if h : isCanonTermList xs = true then some ⟨g, w0, xs, h⟩ else none

private theorem toCirc?_of_canon {n : Nat} (g : Int → Bool) (w0 : Int)
    {xs : List (CanonTerm n × Int)} (h : isCanonTermList xs = true) :
    toCirc? g w0 xs = some ⟨g, w0, xs, h⟩ := by
  simp [toCirc?, h]

private theorem filterMap_toCirc_mem {n : Nat} (g : Int → Bool) (w0 : Int)
    (L : List (List (CanonTerm n × Int))) (hL : ∀ xs ∈ L, isCanonTermList xs = true)
    (C : CanonSymAndCircuit n) :
    C ∈ L.filterMap (toCirc? g w0) ↔ C.g = g ∧ C.w0 = w0 ∧ C.terms ∈ L := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      have ha : isCanonTermList a = true := hL a List.mem_cons_self
      rw [List.filterMap_cons, toCirc?_of_canon g w0 ha]
      simp only [List.mem_cons, ih fun xs hx => hL xs (List.mem_cons_of_mem _ hx)]
      constructor
      · rintro (rfl | ⟨hg, hw0, hm⟩)
        · exact ⟨rfl, rfl, Or.inl rfl⟩
        · exact ⟨hg, hw0, Or.inr hm⟩
      · rintro ⟨hg, hw0, rfl | hm⟩
        · left; exact CanonSymAndCircuit.ext_terms hg hw0 rfl
        · right; exact ⟨hg, hw0, hm⟩

private theorem filterMap_toCirc_length {n : Nat} (g : Int → Bool) (w0 : Int)
    (L : List (List (CanonTerm n × Int))) (hL : ∀ xs ∈ L, isCanonTermList xs = true) :
    (L.filterMap (toCirc? g w0)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      have ha : isCanonTermList a = true := hL a List.mem_cons_self
      simp [List.filterMap_cons, toCirc?_of_canon g w0 ha,
        ih fun xs hx => hL xs (List.mem_cons_of_mem _ hx)]

private theorem filterMap_toCirc_pairwise {n : Nat} (g : Int → Bool) (w0 : Int)
    (L : List (List (CanonTerm n × Int))) (hL : ∀ xs ∈ L, isCanonTermList xs = true)
    (hpw : L.Pairwise (fun a b => sparseWeightCmp a b = .lt)) :
    (L.filterMap (toCirc? g w0)).Pairwise (fun C₁ C₂ => circuitCmp C₁ C₂ = .lt) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      have ha : isCanonTermList a = true := hL a List.mem_cons_self
      have hpc := List.pairwise_cons.mp hpw
      have hrest : ∀ xs ∈ rest, isCanonTermList xs = true :=
        fun xs hx => hL xs (List.mem_cons_of_mem _ hx)
      rw [List.filterMap_cons, toCirc?_of_canon g w0 ha, List.pairwise_cons]
      refine ⟨fun C₂ hC₂ => ?_, ih hrest hpc.2⟩
      obtain ⟨_, hw0, hmem⟩ := (filterMap_toCirc_mem g w0 rest hrest C₂).mp hC₂
      dsimp only [circuitCmp]
      rw [← hw0, compare_eq_iff_eq.mpr rfl]
      exact hpc.1 C₂.terms hmem

/-- Sorted enumerator of all canonical circuits `C` with `C.g = g`, `C.maxWidth ≤ k`, and
`C.maxWeight ≤ w`, in strictly increasing `circuitCmp` order (`Fact 3.2`). -/
def enumerateCircuits (g : Int → Bool) (n k w : Nat) : List (CanonSymAndCircuit n) :=
  let ts := nonemptyCanonTermsLE n k
  (intRange w).flatMap fun w0 =>
    (enumerateTermMaps ts w).filterMap (toCirc? g w0)

/-- Exact membership, strict `circuitCmp` ordering, and `Fact 3.2` cardinality of
`enumerateCircuits g n k w`. -/
theorem enumerateCircuits_spec (g : Int → Bool) (n k w : Nat) :
    (∀ C ∈ enumerateCircuits g n k w,
      C.g = g ∧ C.maxWidth ≤ k ∧ C.maxWeight ≤ w) ∧
    (∀ C : CanonSymAndCircuit n,
      C.g = g → C.maxWidth ≤ k → C.maxWeight ≤ w → C ∈ enumerateCircuits g n k w) ∧
    (enumerateCircuits g n k w).Pairwise (fun C₁ C₂ => circuitCmp C₁ C₂ = .lt) ∧
    (enumerateCircuits g n k w).length =
      (2 * w + 1) ^ (∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i) := by
  obtain ⟨ht_mem, ht_pw, ht_len⟩ := nonemptyCanonTermsLE_spec n k
  obtain ⟨hm_len, hm_mem, hm_comp, hm_pw⟩ :=
    enumerateTermMaps_spec (nonemptyCanonTermsLE n k) w ht_pw (fun t ht => (ht_mem t).mp ht |>.1)
  obtain ⟨hir_len, hir_mem, hir_pw⟩ := intRange_spec w
  have hcan_all : ∀ xs ∈ enumerateTermMaps (nonemptyCanonTermsLE n k) w,
      isCanonTermList xs = true := fun xs hx => (hm_mem xs hx).1
  have hmem_fn : ∀ C ∈ enumerateCircuits g n k w,
      C.g = g ∧ C.maxWidth ≤ k ∧ C.maxWeight ≤ w := by
    intro C hC
    simp only [enumerateCircuits, List.mem_flatMap] at hC
    rcases hC with ⟨w0, hw0, hCm⟩
    obtain ⟨hg, hw0_eq, hxs⟩ := (filterMap_toCirc_mem g w0 _ hcan_all C).mp hCm
    refine ⟨hg, ?_, ?_⟩
    · rw [CanonSymAndCircuit.maxWidth, maxWidthList_le_iff]
      intro p hp
      exact ((ht_mem p.1).mp ((hm_mem C.terms hxs).2 p hp).1).2
    · dsimp only [CanonSymAndCircuit.maxWeight]
      refine max_le (hw0_eq ▸ (hir_mem w0).mp hw0) ?_
      have hmw : ∀ p ∈ C.terms, p.2.natAbs ≤ w := fun p hp => ((hm_mem C.terms hxs).2 p hp).2
      have hle_list : ∀ xs : List (CanonTerm n × Int), (∀ p ∈ xs, p.2.natAbs ≤ w) →
          maxWeightList xs ≤ w := by
        intro xs hxs'
        induction xs with
        | nil => simp [maxWeightList]
        | cons q tl ih =>
            dsimp only [maxWeightList]
            rw [List.foldl_cons, maxWeightList_fold_ge, Nat.zero_max]
            exact max_le (hxs' q List.mem_cons_self) (ih fun p hp => hxs' p (List.mem_cons_of_mem _ hp))
      exact hle_list C.terms hmw
  have hcomp_fn : ∀ C : CanonSymAndCircuit n,
      C.g = g → C.maxWidth ≤ k → C.maxWeight ≤ w → C ∈ enumerateCircuits g n k w := by
    intro C hg hwk hww
    simp only [enumerateCircuits, List.mem_flatMap]
    refine ⟨C.w0, (hir_mem C.w0).mpr (le_trans (le_max_left _ _) hww), ?_⟩
    rw [filterMap_toCirc_mem g C.w0 _ hcan_all C]
    refine ⟨hg, rfl, hm_comp C.terms C.canon fun p hp => ?_⟩
    have hpos_p : 0 < p.1.width := (((isCanonTermList_iff_pairwise C.terms).mp C.canon).1 p hp).1
    have hwk_p : p.1.width ≤ k := (C.width_le_maxWidth hp).trans hwk
    have hww_p : p.2.natAbs ≤ w := (natAbs_le_maxWeightList hp).trans (le_trans (le_max_right _ _) hww)
    exact ⟨(ht_mem p.1).mpr ⟨hpos_p, hwk_p⟩, hww_p⟩
  have hpw_fn : (enumerateCircuits g n k w).Pairwise (fun C₁ C₂ => circuitCmp C₁ C₂ = .lt) := by
    dsimp only [enumerateCircuits]
    rw [List.pairwise_flatMap]
    refine ⟨fun w0 _ => filterMap_toCirc_pairwise g w0 _ hcan_all hm_pw, ?_⟩
    refine hir_pw.imp fun {w₁ w₂} hlt C₁ hC₁ C₂ hC₂ => ?_
    obtain ⟨_, hw1, _⟩ := (filterMap_toCirc_mem g w₁ _ hcan_all C₁).mp hC₁
    obtain ⟨_, hw2, _⟩ := (filterMap_toCirc_mem g w₂ _ hcan_all C₂).mp hC₂
    dsimp only [circuitCmp]
    rw [hw1, hw2, compare_lt_iff_lt.mpr hlt]
  have hlen_fn : (enumerateCircuits g n k w).length =
      (2 * w + 1) ^ (∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i) := by
    dsimp only [enumerateCircuits]
    rw [List.length_flatMap]
    have hconst : ((intRange w).map fun w0 =>
        ((enumerateTermMaps (nonemptyCanonTermsLE n k) w).filterMap (toCirc? g w0)).length) =
        List.replicate (intRange w).length ((2 * w + 1) ^ (nonemptyCanonTermsLE n k).length) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      rw [filterMap_toCirc_length g _ _ hcan_all, hm_len]
    rw [hconst, List.sum_replicate, smul_eq_mul, hir_len, ← pow_succ', ht_len]
  exact ⟨hmem_fn, hcomp_fn, hpw_fn, hlen_fn⟩

/-- **`Fact 3.2` (`fact3_2_class_card_le`, `[TR15-136 §3]`):**
For `1 ≤ n ∨ k = 0` (including `k = 0` with `0^0 = 1`), the cardinality of all canonical circuits
in `g ∘ AND_k(n, m, w)` is bounded by
`(2w + 1)^{∑_{i=0}^k 2^i C(n, i)} ≤ 2^{(k + 1) (2n)^k ⌈log₂(2w + 1)⌉}`. -/
theorem fact3_2_class_card_le (g : Int → Bool) {n k w : Nat} (hnk : 1 ≤ n ∨ k = 0) :
    (enumerateCircuits g n k w).length =
      (2 * w + 1) ^ (∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i) ∧
    (enumerateCircuits g n k w).length ≤
      2 ^ ((k + 1) * (2 * n) ^ k * Nat.clog 2 (2 * w + 1)) := by
  have hlen := (enumerateCircuits_spec g n k w).2.2.2
  refine ⟨hlen, ?_⟩
  rw [hlen]
  have hbase : 2 * w + 1 ≤ 2 ^ Nat.clog 2 (2 * w + 1) := Nat.le_pow_clog (by decide) (2 * w + 1)
  have hpow1 := Nat.pow_le_pow_left hbase (∑ i ∈ Finset.range (k + 1), 2 ^ i * Nat.choose n i)
  rw [← pow_mul] at hpow1
  have hexp := Nat.mul_le_mul_right (Nat.clog 2 (2 * w + 1)) (sum_two_pow_choose_le hnk)
  rw [mul_comm (Nat.clog 2 (2 * w + 1)) _] at hpow1
  exact hpow1.trans (Nat.pow_le_pow_right (by decide) hexp)

/-- **`[SSTT-P2-1]` `Fact 3.2` Sign-Factor Refutation (`sstt15_p2_1_fact3_2_sign_factor_refutation`):**
At `n' = 4, ℓ = 2` (`k' = ℓ - 1 = 1`), omitting the `2^{ℓ-1}` sign factor from `Fact 3.2`'s
`(2n')^{ℓ-1}` undercounts `m'`: `∑_{i=0}^1 2^i C(4, i) = 9 > 8 = 2 · 4^1`. -/
theorem sstt15_p2_1_fact3_2_sign_factor_refutation :
    ∑ i ∈ Finset.range 2, 2 ^ i * Nat.choose 4 i = 9 ∧ 2 * 4 ^ 1 < 9 := by
  decide

end Fact32

/-! ## Section 4: Live `DPR24` & `B2Circuit` Bridges -/

section Bridges

private theorem pairwise_fst_unique {n : Nat} {xs : List (RawLit n)}
    (hs : xs.Pairwise (fun a b => a.1 < b.1)) {v : Fin n} {b₁ b₂ : Bool}
    (h1 : (v, b₁) ∈ xs) (h2 : (v, b₂) ∈ xs) : b₁ = b₂ := by
  induction xs with
  | nil => cases h1
  | cons p tl ih =>
      have hpc := List.pairwise_cons.mp hs
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
      · cases h2eq; rfl
      · exact absurd (hpc.1 (v, b₂) h2') (lt_irrefl v)
      · cases h2eq; exact absurd (hpc.1 (v, b₁) h1') (lt_irrefl v)
      · exact ih hpc.2 h1' h2'

/-- Convert a canonical conjunction term `t : CanonTerm n` into `DPR24.AndClause n`. -/
def CanonTerm.toDPR24AndClause {n : Nat} (t : CanonTerm n) :
    PNP.DPR24KNNAndCircuitBridges.AndClause n where
  posVars := ((t.lits.filter fun p => p.2).map Prod.fst).toFinset
  negVars := ((t.lits.filter fun p => !p.2).map Prod.fst).toFinset
  disjoint := by
    rw [Finset.disjoint_left]
    intro v hp hn
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hp hn
    rcases hp with ⟨⟨u₁, b₁⟩, ⟨hu1, hb1⟩, rfl⟩
    rcases hn with ⟨⟨u₂, b₂⟩, ⟨hu2, hb2⟩, heq⟩
    have hu : u₁ = u₂ := heq.symm
    subst hu
    have hpb1 : b₁ = true := by simpa using hb1
    have hpb2 : b₂ = false := by simpa using hb2
    subst hpb1; subst hpb2
    have hpw := (isSortedTerm_iff_pairwise t.lits).mp t.sorted
    have := pairwise_fst_unique hpw hu1 hu2
    cases this

private theorem mem_toDPR24_posVars {n : Nat} (t : CanonTerm n) (v : Fin n) :
    v ∈ t.toDPR24AndClause.posVars ↔ (v, true) ∈ t.lits := by
  simp only [CanonTerm.toDPR24AndClause, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨u, b⟩, ⟨hm, hb⟩, rfl⟩
    have hb' : b = true := by simpa using hb
    subst hb'; exact hm
  · intro hm; exact ⟨(v, true), ⟨hm, rfl⟩, rfl⟩

private theorem mem_toDPR24_negVars {n : Nat} (t : CanonTerm n) (v : Fin n) :
    v ∈ t.toDPR24AndClause.negVars ↔ (v, false) ∈ t.lits := by
  simp only [CanonTerm.toDPR24AndClause, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨u, b⟩, ⟨hm, hb⟩, rfl⟩
    have hb' : b = false := by simpa using hb
    subst hb'; exact hm
  · intro hm; exact ⟨(v, false), ⟨hm, rfl⟩, rfl⟩

/-- `t.toDPR24AndClause.eval x = t.eval x` on every assignment `x : Fin n → Bool`. -/
theorem CanonTerm.toDPR24AndClause_eval {n : Nat} (t : CanonTerm n) (x : Fin n → Bool) :
    t.toDPR24AndClause.eval x = t.eval x := by
  rw [Bool.eq_iff_iff]
  simp only [PNP.DPR24KNNAndCircuitBridges.AndClause.eval, decide_eq_true_iff, CanonTerm.eval,
    evalRawTerm, List.all_eq_true, mem_toDPR24_posVars, mem_toDPR24_negVars, beq_iff_eq]
  constructor
  · rintro ⟨hp, hn⟩ ⟨v, b⟩ hm
    cases b
    · exact hn v hm
    · exact hp v hm
  · intro hall
    refine ⟨fun v hv => hall (v, true) hv, fun v hv => hall (v, false) hv⟩

/-- `t.toDPR24AndClause.width = t.width`. -/
theorem CanonTerm.toDPR24AndClause_width {n : Nat} (t : CanonTerm n) :
    t.toDPR24AndClause.width = t.width := by
  rw [PNP.DPR24KNNAndCircuitBridges.AndClause.width,
    ← Finset.card_union_of_disjoint t.toDPR24AndClause.disjoint, ← t.card_varSet]
  congr 1
  ext v
  simp only [Finset.mem_union, mem_toDPR24_posVars, mem_toDPR24_negVars,
    CanonTerm.mem_varSet_iff, CanonTerm.memVar_iff]
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inr h
    · exact Or.inl h

/-- Convert a `DPR24.AndClause n` into a canonical sorted `CanonTerm n`. -/
def CanonTerm.ofDPR24AndClause {n : Nat} (cl : PNP.DPR24KNNAndCircuitBridges.AndClause n) :
    CanonTerm n :=
  CanonTerm.ofFun fun v =>
    if v ∈ cl.posVars then some true
    else if v ∈ cl.negVars then some false
    else none

private theorem mem_ofDPR24_lits {n : Nat} (cl : PNP.DPR24KNNAndCircuitBridges.AndClause n)
    (p : RawLit n) :
    p ∈ (CanonTerm.ofDPR24AndClause cl).lits ↔
      (p.2 = true ∧ p.1 ∈ cl.posVars) ∨ (p.2 = false ∧ p.1 ∈ cl.negVars) := by
  have hm := ofFunList_mem (List.nodup_finRange n)
    (f := fun v : Fin n => if v ∈ cl.posVars then some true
      else if v ∈ cl.negVars then some false else none) p
  dsimp only [CanonTerm.ofDPR24AndClause, CanonTerm.ofFun]
  rw [hm]
  simp only [List.mem_finRange, true_and]
  split_ifs with hp hn
  · simp only [Option.some.injEq]
    refine ⟨fun h => Or.inl ⟨h.symm, hp⟩, fun h => ?_⟩
    rcases h with ⟨h, _⟩ | ⟨_, hne⟩
    · exact h.symm
    · exact absurd hp ((Finset.disjoint_right.mp cl.disjoint) hne)
  · simp only [Option.some.injEq]
    refine ⟨fun h => Or.inr ⟨h.symm, hn⟩, fun h => ?_⟩
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h hp
    · exact h.symm
  · simp only [reduceCtorEq, false_iff, not_or]
    exact ⟨fun h => hp h.2, fun h => hn h.2⟩

/-- `(CanonTerm.ofDPR24AndClause cl).eval x = cl.eval x` on every assignment `x : Fin n → Bool`. -/
theorem CanonTerm.ofDPR24AndClause_eval {n : Nat}
    (cl : PNP.DPR24KNNAndCircuitBridges.AndClause n) (x : Fin n → Bool) :
    (CanonTerm.ofDPR24AndClause cl).eval x = cl.eval x := by
  rw [Bool.eq_iff_iff]
  simp only [CanonTerm.eval, evalRawTerm, List.all_eq_true, mem_ofDPR24_lits, beq_iff_eq,
    PNP.DPR24KNNAndCircuitBridges.AndClause.eval, decide_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun v hv => h (v, true) (Or.inl ⟨rfl, hv⟩),
      fun v hv => h (v, false) (Or.inr ⟨rfl, hv⟩)⟩
  · rintro ⟨hp, hn⟩ ⟨v, b⟩ (⟨hb, hv⟩ | ⟨hb, hv⟩)
    · dsimp only at hb hv; subst hb; exact hp v hv
    · dsimp only at hb hv; subst hb; exact hn v hv

/-- `(CanonTerm.ofDPR24AndClause cl).width = cl.width`. -/
theorem CanonTerm.ofDPR24AndClause_width {n : Nat}
    (cl : PNP.DPR24KNNAndCircuitBridges.AndClause n) :
    (CanonTerm.ofDPR24AndClause cl).width = cl.width := by
  dsimp only [CanonTerm.ofDPR24AndClause]
  rw [width_ofFun, PNP.DPR24KNNAndCircuitBridges.AndClause.width,
    ← Finset.card_union_of_disjoint cl.disjoint]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hp : v ∈ cl.posVars
  · simp [hp]
  · by_cases hn : v ∈ cl.negVars <;> simp [hp, hn]

/-- Embed a `DPR24.SymAndCircuit n` (`SYM ◦ AND`) as a canonical `CanonSymAndCircuit n` with unit
clause weights. -/
def CanonSymAndCircuit.ofDPR24SymAndCircuit {n : Nat}
    (C : PNP.DPR24KNNAndCircuitBridges.SymAndCircuit n) : CanonSymAndCircuit n :=
  normalizeCircuit ⟨fun z => C.sym z.toNat, 0,
    C.clauses.map fun cl => ((CanonTerm.ofDPR24AndClause cl).lits, 1)⟩

/-- Exact evaluation, size, total weight, and width preservation of `ofDPR24SymAndCircuit`. -/
theorem CanonSymAndCircuit.ofDPR24SymAndCircuit_spec {n : Nat}
    (C : PNP.DPR24KNNAndCircuitBridges.SymAndCircuit n) :
    (∀ x : Fin n → Bool, (CanonSymAndCircuit.ofDPR24SymAndCircuit C).eval x = C.eval x) ∧
    (CanonSymAndCircuit.ofDPR24SymAndCircuit C).size ≤ C.size ∧
    (CanonSymAndCircuit.ofDPR24SymAndCircuit C).totalAbsWeight ≤ C.size ∧
    (∀ k : Nat, (∀ cl ∈ C.clauses, cl.width ≤ k) →
      (CanonSymAndCircuit.ofDPR24SymAndCircuit C).maxWidth ≤ k) := by
  let raw : RawSymAndCircuit n := ⟨fun z => C.sym z.toNat, 0,
    C.clauses.map fun cl => ((CanonTerm.ofDPR24AndClause cl).lits, 1)⟩
  have hnorm := normalizeCircuit_spec raw
  have hsum_eq : ∀ (cls : List (PNP.DPR24KNNAndCircuitBridges.AndClause n)) (x : Fin n → Bool),
      (cls.map fun cl =>
        if evalRawTerm (CanonTerm.ofDPR24AndClause cl).lits x then (1 : Int) else 0).sum =
        (cls.countP fun cl => cl.eval x : Int) := by
    intro cls x
    induction cls with
    | nil => simp
    | cons cl rest ih =>
        have hev : evalRawTerm (CanonTerm.ofDPR24AndClause cl).lits x = cl.eval x :=
          CanonTerm.ofDPR24AndClause_eval cl x
        simp only [List.map_cons, List.sum_cons, ih, hev, List.countP_cons]
        cases cl.eval x
        · simp
        · simp; omega
  refine ⟨fun x => ?_, ?_, ?_, fun k hk => ?_⟩
  · dsimp only [CanonSymAndCircuit.ofDPR24SymAndCircuit]
    rw [hnorm.2.1 x]
    dsimp only [RawSymAndCircuit.eval, raw, PNP.DPR24KNNAndCircuitBridges.SymAndCircuit.eval]
    rw [zero_add, List.map_map]
    change C.sym ((C.clauses.map fun cl =>
      if evalRawTerm (CanonTerm.ofDPR24AndClause cl).lits x then (1 : Int) else 0).sum).toNat = _
    rw [hsum_eq C.clauses x, Int.toNat_natCast]
  · exact hnorm.2.2.1.trans (by simp [raw, PNP.DPR24KNNAndCircuitBridges.SymAndCircuit.size])
  · refine hnorm.2.2.2.1.trans ?_
    have hmap_sum : ∀ cls : List (PNP.DPR24KNNAndCircuitBridges.AndClause n),
        ((cls.map fun cl => ((CanonTerm.ofDPR24AndClause cl).lits, (1 : Int))).map
          fun p => p.2.natAbs).sum = cls.length := by
      intro cls
      induction cls with
      | nil => rfl
      | cons _ tl ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, ih]
          simp [Nat.add_comm]
    dsimp only [raw]
    rw [hmap_sum C.clauses]
    simp [PNP.DPR24KNNAndCircuitBridges.SymAndCircuit.size]
  · rw [CanonSymAndCircuit.maxWidth, maxWidthList_le_iff]
    intro p hp
    obtain ⟨q, hq, _, _, _, hle⟩ := hnorm.2.2.2.2 p hp
    simp only [raw, List.mem_map] at hq
    rcases hq with ⟨cl, hcl, rfl⟩
    dsimp only at hle
    exact hle.trans (by
      have hcw : (CanonTerm.ofDPR24AndClause cl).lits.length = cl.width :=
        CanonTerm.ofDPR24AndClause_width cl
      rw [hcw]; exact hk cl hcl)

/-- Exact satisfying-assignment count `#{x : Fin n → Bool | C.eval x = true}` of a canonical
`g ∘ AND_k(n, m, w)` circuit `C`. -/
def exactSatCard {n : Nat} (C : CanonSymAndCircuit n) : Nat :=
  (Finset.univ.filter fun x : Fin n → Bool => C.eval x = true).card

private def GatesWF (n : Nat) (gs : List B2Gate) : Prop :=
  ∀ (i : Nat) (_ : i < gs.length), gs[i].lhs < n + i ∧ gs[i].rhs < n + i

private theorem evalB2Gates_ext_out {n : Nat} {gs ext : List B2Gate} {vals0 : Word}
    (hv : vals0.length = n) {o : B2Out} (ho : o.valid (n + gs.length) = true) :
    o.eval (evalB2Gates (gs ++ ext) vals0) = o.eval (evalB2Gates gs vals0) := by
  cases o with
  | const b => rfl
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      have hlen : (evalB2Gates gs vals0).length = n + gs.length := by
        rw [evalB2Gates_length, hv]
      dsimp only [B2Out.eval]
      rw [evalB2Gates_append, evalB2Gates_prefix ext _ (by omega)]

private def makeWireOp (f : Bool → Bool → Bool) (s₁ s₂ : Bool) : B2Op where
  f00 := f (xor false s₁) (xor false s₂)
  f01 := f (xor false s₁) (xor true s₂)
  f10 := f (xor true s₁) (xor false s₂)
  f11 := f (xor true s₁) (xor true s₂)

private theorem makeWireOp_eval (f : Bool → Bool → Bool) (s₁ s₂ x y : Bool) :
    (makeWireOp f s₁ s₂).eval x y = f (xor x s₁) (xor y s₂) := by
  cases x <;> cases y <;> rfl

private def emitBin (n : Nat) (gs : List B2Gate) (f : Bool → Bool → Bool) (a b : B2Out) :
    List B2Gate × B2Out :=
  match a, b with
  | .const ca, .const cb => (gs, .const (f ca cb))
  | .const ca, .wire j sb =>
      let f0 := f ca false
      let f1 := f ca true
      if f0 == f1 then (gs, .const f0)
      else (gs, .wire j (if f0 then !sb else sb))
  | .wire i sa, .const cb =>
      let f0 := f false cb
      let f1 := f true cb
      if f0 == f1 then (gs, .const f0)
      else (gs, .wire i (if f0 then !sa else sa))
  | .wire i sa, .wire j sb =>
      (gs ++ [⟨makeWireOp f sa sb, i, j⟩], .wire (n + gs.length) false)

private theorem emitBin_const_wire_eval {n : Nat} {gs : List B2Gate} (f : Bool → Bool → Bool)
    (ca : Bool) (j : Nat) (sb : Bool) (vals0 : Word) :
    (emitBin n gs f (.const ca) (.wire j sb)).2.eval
      (evalB2Gates (emitBin n gs f (.const ca) (.wire j sb)).1 vals0) =
    f ((B2Out.const ca).eval (evalB2Gates gs vals0))
      ((B2Out.wire j sb).eval (evalB2Gates gs vals0)) := by
  dsimp only [emitBin, B2Out.eval]
  cases hlk : OracleCircuit.lookup (evalB2Gates gs vals0) j <;> cases sb <;>
    cases h0 : f ca false <;> cases h1 : f ca true <;> simp [h0, h1, hlk, B2Out.eval]

private theorem emitBin_wire_const_eval {n : Nat} {gs : List B2Gate} (f : Bool → Bool → Bool)
    (i : Nat) (sa cb : Bool) (vals0 : Word) :
    (emitBin n gs f (.wire i sa) (.const cb)).2.eval
      (evalB2Gates (emitBin n gs f (.wire i sa) (.const cb)).1 vals0) =
    f ((B2Out.wire i sa).eval (evalB2Gates gs vals0))
      ((B2Out.const cb).eval (evalB2Gates gs vals0)) := by
  dsimp only [emitBin, B2Out.eval]
  cases hlk : OracleCircuit.lookup (evalB2Gates gs vals0) i <;> cases sa <;>
    cases h0 : f false cb <;> cases h1 : f true cb <;> simp [h0, h1, hlk, B2Out.eval]

private theorem valid_of_ext {n : Nat} {gs₁ gs₂ : List B2Gate} (hex : ∃ e, gs₂ = gs₁ ++ e)
    {o : B2Out} (ho : o.valid (n + gs₁.length) = true) :
    o.valid (n + gs₂.length) = true := by
  rcases hex with ⟨e, rfl⟩
  cases o with
  | const _ => exact ho
  | wire idx _ =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho ⊢
      rw [List.length_append]; omega

private theorem eval_of_ext {n : Nat} {gs₁ gs₂ : List B2Gate} {vals0 : Word}
    (hv : vals0.length = n) (hex : ∃ e, gs₂ = gs₁ ++ e) {o : B2Out}
    (ho : o.valid (n + gs₁.length) = true) :
    o.eval (evalB2Gates gs₂ vals0) = o.eval (evalB2Gates gs₁ vals0) := by
  rcases hex with ⟨e, rfl⟩
  exact evalB2Gates_ext_out hv ho

private theorem ext_trans {gs₁ gs₂ gs₃ : List B2Gate}
    (h12 : ∃ e, gs₂ = gs₁ ++ e) (h23 : ∃ e, gs₃ = gs₂ ++ e) :
    ∃ e, gs₃ = gs₁ ++ e := by
  rcases h12 with ⟨e1, rfl⟩
  rcases h23 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, List.append_assoc _ _ _⟩

private theorem B2Out.applyNeg_valid {bound : Nat} {o : B2Out} (neg : Bool)
    (ho : o.valid bound = true) : (o.applyNeg neg).valid bound = true := by
  cases o <;> exact ho

private theorem B2Out.applyNeg_true_eval (vals : Word) (o : B2Out) :
    (o.applyNeg true).eval vals = !(o.eval vals) := by
  cases o with
  | const b => cases b <;> rfl
  | wire idx sgn =>
      dsimp only [B2Out.applyNeg, B2Out.eval]
      cases OracleCircuit.lookup vals idx <;> cases sgn <;> rfl

private theorem fold_const_wire_valid {bound : Nat} {g0 g1 : Bool} {j : Nat} {sb : Bool}
    (hb : (B2Out.wire j sb).valid bound = true) :
    (if g0 == g1 then B2Out.const g0 else .wire j (if g0 then !sb else sb)).valid bound = true := by
  split_ifs <;> first | rfl | exact hb

private theorem emitBin_spec {n : Nat} {gs : List B2Gate} (f : Bool → Bool → Bool) {a b : B2Out}
    (hwf : GatesWF n gs) (ha : a.valid (n + gs.length) = true)
    (hb : b.valid (n + gs.length) = true) (vals0 : Word) (hv : vals0.length = n) :
    (∃ ext, (emitBin n gs f a b).1 = gs ++ ext) ∧
    GatesWF n (emitBin n gs f a b).1 ∧
    (emitBin n gs f a b).2.valid (n + (emitBin n gs f a b).1.length) = true ∧
    (emitBin n gs f a b).2.eval (evalB2Gates (emitBin n gs f a b).1 vals0) =
      f (a.eval (evalB2Gates gs vals0)) (b.eval (evalB2Gates gs vals0)) := by
  cases a with
  | const ca =>
      cases b with
      | const cb =>
          refine ⟨⟨[], by simp [emitBin]⟩, hwf, by simp [emitBin, B2Out.valid],
            by simp [emitBin, B2Out.eval]⟩
      | wire j sb =>
          refine ⟨⟨[], by dsimp only [emitBin]; split_ifs <;> simp⟩,
            by dsimp only [emitBin]; split_ifs <;> exact hwf,
            by dsimp only [emitBin]; split_ifs <;> first | rfl | exact hb,
            emitBin_const_wire_eval f ca j sb vals0⟩
  | wire i sa =>
      cases b with
      | const cb =>
          refine ⟨⟨[], by dsimp only [emitBin]; split_ifs <;> simp⟩,
            by dsimp only [emitBin]; split_ifs <;> exact hwf,
            by dsimp only [emitBin]; split_ifs <;> first | rfl | exact ha,
            emitBin_wire_const_eval f i sa cb vals0⟩
      | wire j sb =>
          dsimp only [emitBin]
          simp only [B2Out.valid, decide_eq_true_eq] at ha hb
          refine ⟨⟨[⟨makeWireOp f sa sb, i, j⟩], rfl⟩, ?_, ?_, ?_⟩
          · intro idx hidx
            rw [List.length_append, List.length_singleton] at hidx
            by_cases hlt : idx < gs.length
            · rw [List.getElem_append_left hlt]; exact hwf idx hlt
            · have heq : idx = gs.length := by omega
              subst heq
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨ha, hb⟩
          · simp [B2Out.valid, List.length_append]
          · dsimp only [B2Out.eval]
            have hlen : (evalB2Gates gs vals0).length = n + gs.length := by
              rw [evalB2Gates_length, hv]
            rw [evalB2Gates_append]
            dsimp only [evalB2Gates]
            rw [lookup_append_singleton_eq hlen, Bool.xor_false, makeWireOp_eval]

private def emitTermAux {n : Nat} (gs : List B2Gate) (acc : B2Out) :
    List (RawLit n) → List B2Gate × B2Out
  | [] => (gs, acc)
  | (v, pol) :: rest =>
      let res := emitBin n gs Bool.and acc (.wire v.val (!pol))
      emitTermAux res.1 res.2 rest

private theorem emitTermAux_spec {n : Nat} (gs : List B2Gate) (acc : B2Out)
    (lits : List (RawLit n)) (hwf : GatesWF n gs) (hacc : acc.valid (n + gs.length) = true)
    (x : Fin n → Bool) (vals0 : Word) (hv : vals0.length = n)
    (hvals0 : ∀ i : Fin n, OracleCircuit.lookup vals0 i.val = x i) :
    (∃ ext, (emitTermAux gs acc lits).1 = gs ++ ext) ∧
    GatesWF n (emitTermAux gs acc lits).1 ∧
    (emitTermAux gs acc lits).2.valid (n + (emitTermAux gs acc lits).1.length) = true ∧
    (emitTermAux gs acc lits).2.eval (evalB2Gates (emitTermAux gs acc lits).1 vals0) =
      (acc.eval (evalB2Gates gs vals0) && evalRawTerm lits x) := by
  induction lits generalizing gs acc with
  | nil =>
      exact ⟨⟨[], by simp [emitTermAux]⟩, hwf, hacc, by simp [emitTermAux, evalRawTerm]⟩
  | cons p rest ih =>
      rcases p with ⟨v, pol⟩
      dsimp only [emitTermAux]
      have hlit_v : (B2Out.wire v.val (!pol)).valid (n + gs.length) = true := by
        simp [B2Out.valid]; have := v.isLt; omega
      obtain ⟨hx1, hwf1, hv1, hev1⟩ := emitBin_spec Bool.and hwf hacc hlit_v vals0 hv
      obtain ⟨hx2, hwf2, hv2, hev2⟩ := ih _ _ hwf1 hv1
      refine ⟨ext_trans hx1 hx2, hwf2, hv2, ?_⟩
      rw [hev2, hev1]
      have hlit_ev : (B2Out.wire v.val (!pol)).eval (evalB2Gates gs vals0) = (x v == pol) := by
        dsimp only [B2Out.eval]
        have hvis : v.val < vals0.length := by rw [hv]; exact v.isLt
        rw [evalB2Gates_prefix gs vals0 hvis, hvals0 v]
        cases x v <;> cases pol <;> rfl
      dsimp only [evalRawTerm, List.all_cons]
      rw [hlit_ev, Bool.and_assoc]

private def emitTerm {n : Nat} (gs : List B2Gate) (t : CanonTerm n) : List B2Gate × B2Out :=
  emitTermAux gs (.const true) t.lits

private theorem emitTerm_spec {n : Nat} (gs : List B2Gate) (t : CanonTerm n)
    (hwf : GatesWF n gs) (x : Fin n → Bool) (vals0 : Word) (hv : vals0.length = n)
    (hvals0 : ∀ i : Fin n, OracleCircuit.lookup vals0 i.val = x i) :
    (∃ ext, (emitTerm gs t).1 = gs ++ ext) ∧
    GatesWF n (emitTerm gs t).1 ∧
    (emitTerm gs t).2.valid (n + (emitTerm gs t).1.length) = true ∧
    (emitTerm gs t).2.eval (evalB2Gates (emitTerm gs t).1 vals0) = t.eval x := by
  dsimp only [emitTerm]
  obtain ⟨h1, h2, h3, h4⟩ := emitTermAux_spec gs (.const true) t.lits hwf rfl x vals0 hv hvals0
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]
  rfl

private def bitsVal (vals : Word) : List B2Out → Nat
  | [] => 0
  | b :: bs => (if b.eval vals then 1 else 0) + 2 * bitsVal vals bs

private theorem bitsVal_lt {vals : Word} (bs : List B2Out) :
    bitsVal vals bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
      simp only [bitsVal, List.length_cons, pow_succ']
      cases hb : b.eval vals <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem bitsVal_of_ext {n : Nat} {gs₁ gs₂ : List B2Gate} {vals0 : Word}
    (hv : vals0.length = n) (hex : ∃ e, gs₂ = gs₁ ++ e) (bs : List B2Out)
    (hbs : ∀ b ∈ bs, b.valid (n + gs₁.length) = true) :
    bitsVal (evalB2Gates gs₂ vals0) bs = bitsVal (evalB2Gates gs₁ vals0) bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      dsimp only [bitsVal]
      rw [eval_of_ext hv hex (hbs b List.mem_cons_self),
        ih fun o ho => hbs o (List.mem_cons_of_mem _ ho)]

private def emitAddBits (n : Nat) (gs : List B2Gate) (carry : B2Out) :
    List B2Out → List B2Out → List B2Gate × List B2Out
  | [], _ => (gs, [])
  | _, [] => (gs, [])
  | a :: as, b :: bs =>
      let r1 := emitBin n gs xor a b
      let r2 := emitBin n r1.1 xor r1.2 carry
      let r3 := emitBin n r2.1 Bool.and a b
      let r4 := emitBin n r3.1 Bool.and r1.2 carry
      let r5 := emitBin n r4.1 Bool.or r3.2 r4.2
      let tail := emitAddBits n r5.1 r5.2 as bs
      (tail.1, r2.2 :: tail.2)

private theorem fullAdder_arith (a b c : Bool) :
    (if xor (xor a b) c then 1 else 0) +
      2 * (if (a && b) || (xor a b && c) then 1 else 0) =
    (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem emitAddBits_spec {n : Nat} (gs : List B2Gate) (carry : B2Out)
    (as bs : List B2Out) (hlen : as.length = bs.length)
    (hwf : GatesWF n gs) (hc : carry.valid (n + gs.length) = true)
    (has : ∀ a ∈ as, a.valid (n + gs.length) = true)
    (hbs : ∀ b ∈ bs, b.valid (n + gs.length) = true)
    (vals0 : Word) (hv : vals0.length = n) :
    (∃ ext, (emitAddBits n gs carry as bs).1 = gs ++ ext) ∧
    GatesWF n (emitAddBits n gs carry as bs).1 ∧
    (emitAddBits n gs carry as bs).2.length = as.length ∧
    (∀ o ∈ (emitAddBits n gs carry as bs).2,
      o.valid (n + (emitAddBits n gs carry as bs).1.length) = true) ∧
    bitsVal (evalB2Gates (emitAddBits n gs carry as bs).1 vals0)
      (emitAddBits n gs carry as bs).2 =
      (bitsVal (evalB2Gates gs vals0) as + bitsVal (evalB2Gates gs vals0) bs +
        (if carry.eval (evalB2Gates gs vals0) then 1 else 0)) % 2 ^ as.length := by
  induction as generalizing gs carry bs with
  | nil =>
      cases bs with
      | nil => exact ⟨⟨[], by simp [emitAddBits]⟩, hwf, rfl, (fun _ h => by cases h),
          by simp [emitAddBits, bitsVal, Nat.mod_one]⟩
      | cons _ _ => simp at hlen
  | cons a atail ih =>
      cases bs with
      | nil => simp at hlen
      | cons b btail =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have ha : a.valid (n + gs.length) = true := has a List.mem_cons_self
          have hb : b.valid (n + gs.length) = true := hbs b List.mem_cons_self
          have has_t : ∀ x ∈ atail, x.valid (n + gs.length) = true :=
            fun x hx => has x (List.mem_cons_of_mem _ hx)
          have hbs_t : ∀ x ∈ btail, x.valid (n + gs.length) = true :=
            fun x hx => hbs x (List.mem_cons_of_mem _ hx)
          dsimp only [emitAddBits]
          let r1 := emitBin n gs xor a b
          let r2 := emitBin n r1.1 xor r1.2 carry
          let r3 := emitBin n r2.1 Bool.and a b
          let r4 := emitBin n r3.1 Bool.and r1.2 carry
          let r5 := emitBin n r4.1 Bool.or r3.2 r4.2
          obtain ⟨hx1, hwf1, hv1, hev1⟩ := emitBin_spec xor hwf ha hb vals0 hv
          have hc1 := valid_of_ext hx1 hc
          obtain ⟨hx2, hwf2, hv2, hev2⟩ := emitBin_spec xor hwf1 hv1 hc1 vals0 hv
          have hx02 := ext_trans hx1 hx2
          obtain ⟨hx3, hwf3, hv3, hev3⟩ :=
            emitBin_spec Bool.and hwf2 (valid_of_ext hx02 ha) (valid_of_ext hx02 hb) vals0 hv
          have hx23 := ext_trans hx2 hx3
          obtain ⟨hx4, hwf4, hv4, hev4⟩ :=
            emitBin_spec Bool.and hwf3 (valid_of_ext hx23 hv1) (valid_of_ext hx23 hc1) vals0 hv
          obtain ⟨hx5, hwf5, hv5, hev5⟩ :=
            emitBin_spec Bool.or hwf4 (valid_of_ext hx4 hv3) hv4 vals0 hv
          have hx05 := ext_trans hx02 (ext_trans hx3 (ext_trans hx4 hx5))
          obtain ⟨hx6, hwf6, hlen6, hval6, hbv6⟩ :=
            ih _ _ btail hlen hwf5 hv5 (fun x hx => valid_of_ext hx05 (has_t x hx))
              (fun x hx => valid_of_ext hx05 (hbs_t x hx))
          have hx26 := ext_trans hx3 (ext_trans hx4 (ext_trans hx5 hx6))
          refine ⟨ext_trans hx05 hx6, hwf6, by simp [hlen6], fun o ho => ?_, ?_⟩
          · rcases List.mem_cons.mp ho with rfl | ho'
            · exact valid_of_ext hx26 hv2
            · exact hval6 o ho'
          · dsimp only [bitsVal]
            have hhead_ev : r2.2.eval (evalB2Gates (emitAddBits n r5.1 r5.2 atail btail).1 vals0) =
                xor (xor (a.eval (evalB2Gates gs vals0)) (b.eval (evalB2Gates gs vals0)))
                  (carry.eval (evalB2Gates gs vals0)) := by
              rw [eval_of_ext hv hx26 hv2, hev2, eval_of_ext hv hx1 hc, hev1]
            have hc_ev : r5.2.eval (evalB2Gates r5.1 vals0) =
                ((a.eval (evalB2Gates gs vals0) && b.eval (evalB2Gates gs vals0)) ||
                  (xor (a.eval (evalB2Gates gs vals0)) (b.eval (evalB2Gates gs vals0)) &&
                    carry.eval (evalB2Gates gs vals0))) := by
              rw [hev5, eval_of_ext hv hx4 hv3, hev4, eval_of_ext hv hx23 hv1,
                eval_of_ext hv hx23 hc1, hev3, eval_of_ext hv hx02 ha, eval_of_ext hv hx02 hb,
                hev1, eval_of_ext hv hx1 hc]
            rw [hhead_ev, hbv6, hc_ev,
              bitsVal_of_ext hv hx05 atail has_t, bitsVal_of_ext hv hx05 btail hbs_t]
            set va := a.eval (evalB2Gates gs vals0)
            set vb := b.eval (evalB2Gates gs vals0)
            set vc := carry.eval (evalB2Gates gs vals0)
            set A := bitsVal (evalB2Gates gs vals0) atail
            set B := bitsVal (evalB2Gates gs vals0) btail
            let s0 := if xor (xor va vb) vc then 1 else 0
            let c1 := if (va && vb) || (xor va vb && vc) then 1 else 0
            have hfa : s0 + 2 * c1 =
                (if va then 1 else 0) + (if vb then 1 else 0) + (if vc then 1 else 0) :=
              fullAdder_arith va vb vc
            have hs0_lt : s0 < 2 := by dsimp only [s0]; split_ifs <;> omega
            have hpow : 2 ^ (atail.length + 1) = 2 * 2 ^ atail.length := by rw [pow_succ']
            have hdiv : A + B + c1 = (A + B + c1) / 2 ^ atail.length * 2 ^ atail.length +
                (A + B + c1) % 2 ^ atail.length := by
              rw [mul_comm _ (2 ^ atail.length)]
              exact (Nat.div_add_mod _ _).symm
            have hmod_lt : (A + B + c1) % 2 ^ atail.length < 2 ^ atail.length :=
              Nat.mod_lt _ (by positivity)
            calc s0 + 2 * ((A + B + c1) % 2 ^ atail.length)
                = (s0 + 2 * ((A + B + c1) % 2 ^ atail.length)) % (2 * 2 ^ atail.length) :=
                    (Nat.mod_eq_of_lt (by omega)).symm
              _ = (s0 + 2 * (A + B + c1)) % (2 * 2 ^ atail.length) := by
                    have hmul_eq : s0 + 2 * (A + B + c1) =
                        (A + B + c1) / 2 ^ atail.length * (2 * 2 ^ atail.length) +
                          (s0 + 2 * ((A + B + c1) % 2 ^ atail.length)) := by
                      calc s0 + 2 * (A + B + c1)
                          = s0 + 2 * ((A + B + c1) / 2 ^ atail.length * 2 ^ atail.length +
                              (A + B + c1) % 2 ^ atail.length) := by rw [← hdiv]
                        _ = (A + B + c1) / 2 ^ atail.length * (2 * 2 ^ atail.length) +
                              (s0 + 2 * ((A + B + c1) % 2 ^ atail.length)) := by ring
                    rw [hmul_eq, mul_comm _ (2 * 2 ^ atail.length), Nat.mul_add_mod]
              _ = ((if va then 1 else 0) + 2 * A + ((if vb then 1 else 0) + 2 * B) +
                    (if vc then 1 else 0)) % 2 ^ (atail.length + 1) := by
                    rw [hpow]; congr 1; omega

private def natToBitOuts (litSig : B2Out) : Nat → Nat → List B2Out
  | 0, _ => []
  | k + 1, v => (if v % 2 = 1 then litSig else .const false) :: natToBitOuts litSig k (v / 2)

private theorem natToBitOuts_spec (litSig : B2Out) (k v : Nat) (bound : Nat)
    (hlit : litSig.valid bound = true) (vals : Word) :
    (natToBitOuts litSig k v).length = k ∧
    (∀ o ∈ natToBitOuts litSig k v, o.valid bound = true) ∧
    (v < 2 ^ k → bitsVal vals (natToBitOuts litSig k v) = if litSig.eval vals then v else 0) := by
  induction k generalizing v with
  | zero =>
      refine ⟨rfl, (fun _ h => by cases h), fun hv => ?_⟩
      simp only [pow_zero] at hv
      have hv0 : v = 0 := by omega
      subst hv0; simp [natToBitOuts, bitsVal]
  | succ k ih =>
      obtain ⟨hl, hval, hbv⟩ := ih (v / 2)
      refine ⟨by simp [natToBitOuts, hl], fun o ho => ?_, fun hv => ?_⟩
      · simp only [natToBitOuts, List.mem_cons] at ho
        rcases ho with rfl | ho'
        · split_ifs
          · exact hlit
          · rfl
        · exact hval o ho'
      · have hvk : v / 2 < 2 ^ k := by rw [pow_succ'] at hv; omega
        dsimp only [natToBitOuts, bitsVal]
        rw [hbv hvk]
        have hhead : (if v % 2 = 1 then litSig else .const false).eval vals =
            (decide (v % 2 = 1) && litSig.eval vals) := by
          split_ifs with hmod <;> simp [hmod, B2Out.eval]
        rw [hhead]
        cases hlev : litSig.eval vals <;> by_cases hmod : v % 2 = 1 <;>
          simp [hlev, hmod] <;> omega

private def emitSumTerms {n : Nat} (B : Nat) (gs : List B2Gate) (acc : List B2Out) :
    List (CanonTerm n × Int) → List B2Gate × List B2Out
  | [] => (gs, acc)
  | (t, wt) :: rest =>
      let rt := emitTerm gs t
      let litOut := if 0 ≤ wt then rt.2 else rt.2.applyNeg true
      let addend := natToBitOuts litOut B wt.natAbs
      let radd := emitAddBits n rt.1 (.const false) acc addend
      emitSumTerms B radd.1 radd.2 rest

private def shiftedNatSum {n : Nat} (xs : List (CanonTerm n × Int)) (x : Fin n → Bool) : Nat :=
  (xs.map fun p =>
    if (if 0 ≤ p.2 then p.1.eval x else !(p.1.eval x)) then p.2.natAbs else 0).sum

private def negAbsSum {n : Nat} (xs : List (CanonTerm n × Int)) : Nat :=
  (xs.map fun p => if p.2 < 0 then p.2.natAbs else 0).sum

private theorem shiftedNatSum_le_totalAbs {n : Nat} (xs : List (CanonTerm n × Int))
    (x : Fin n → Bool) :
    shiftedNatSum xs x ≤ totalAbsList xs := by
  induction xs with
  | nil => simp [shiftedNatSum, totalAbsList]
  | cons p tl ih =>
      simp only [shiftedNatSum, totalAbsList, List.map_cons, List.sum_cons] at ih ⊢
      split_ifs <;> omega

private theorem shiftedNatSum_spec {n : Nat} (xs : List (CanonTerm n × Int)) (x : Fin n → Bool) :
    evalWeightedSum xs x = -(negAbsSum xs : Int) + (shiftedNatSum xs x : Int) := by
  induction xs with
  | nil => simp [negAbsSum, shiftedNatSum]
  | cons p tl ih =>
      rcases p with ⟨t, wt⟩
      simp only [evalWeightedSum_cons, negAbsSum, shiftedNatSum, List.map_cons, List.sum_cons]
        at ih ⊢
      by_cases hneg : wt < 0
      · have hle : ¬(0 ≤ wt) := by omega
        have habs : (wt.natAbs : Int) = -wt := by omega
        rw [ih]
        cases htev : t.eval x <;> simp only [htev, hneg, hle, ↓reduceIte, Bool.false_eq_true,
          Bool.not_false, Bool.not_true] <;> omega
      · have hle : 0 ≤ wt := by omega
        have habs : (wt.natAbs : Int) = wt := by omega
        rw [ih]
        cases htev : t.eval x <;> simp only [htev, hneg, hle, ↓reduceIte, Bool.false_eq_true,
          Bool.not_false, Bool.not_true] <;> omega

private theorem emitSumTerms_spec {n : Nat} (B : Nat) (gs : List B2Gate) (acc : List B2Out)
    (terms : List (CanonTerm n × Int)) (x : Fin n → Bool)
    (hwf : GatesWF n gs) (hlen : acc.length = B)
    (hacc : ∀ o ∈ acc, o.valid (n + gs.length) = true)
    (vals0 : Word) (hv : vals0.length = n)
    (hvals0 : ∀ i : Fin n, OracleCircuit.lookup vals0 i.val = x i)
    (hbound : bitsVal (evalB2Gates gs vals0) acc + totalAbsList terms < 2 ^ B) :
    (∃ ext, (emitSumTerms B gs acc terms).1 = gs ++ ext) ∧
    GatesWF n (emitSumTerms B gs acc terms).1 ∧
    (emitSumTerms B gs acc terms).2.length = B ∧
    (∀ o ∈ (emitSumTerms B gs acc terms).2,
      o.valid (n + (emitSumTerms B gs acc terms).1.length) = true) ∧
    bitsVal (evalB2Gates (emitSumTerms B gs acc terms).1 vals0)
      (emitSumTerms B gs acc terms).2 =
      bitsVal (evalB2Gates gs vals0) acc + shiftedNatSum terms x := by
  induction terms generalizing gs acc with
  | nil =>
      exact ⟨⟨[], by simp [emitSumTerms]⟩, hwf, hlen, hacc,
        by simp [emitSumTerms, shiftedNatSum]⟩
  | cons q rest ih =>
      rcases q with ⟨t, wt⟩
      dsimp only [emitSumTerms]
      have htot_cons : totalAbsList ((t, wt) :: rest) = wt.natAbs + totalAbsList rest := by
        simp [totalAbsList]
      rw [htot_cons] at hbound
      obtain ⟨hx1, hwf1, hv1, hev1⟩ := emitTerm_spec gs t hwf x vals0 hv hvals0
      let litOut := if 0 ≤ wt then (emitTerm gs t).2 else (emitTerm gs t).2.applyNeg true
      have hlit_v : litOut.valid (n + (emitTerm gs t).1.length) = true := by
        dsimp only [litOut]; split_ifs <;> [exact hv1; exact B2Out.applyNeg_valid true hv1]
      have hlit_ev : litOut.eval (evalB2Gates (emitTerm gs t).1 vals0) =
          (if 0 ≤ wt then t.eval x else !(t.eval x)) := by
        dsimp only [litOut]; split_ifs
        · exact hev1
        · rw [B2Out.applyNeg_true_eval, hev1]
      have hacc1 : ∀ o ∈ acc, o.valid (n + (emitTerm gs t).1.length) = true :=
        fun o ho => valid_of_ext hx1 (hacc o ho)
      obtain ⟨hlen_add, hval_add, hbv_add⟩ :=
        natToBitOuts_spec litOut B wt.natAbs (n + (emitTerm gs t).1.length) hlit_v
          (evalB2Gates (emitTerm gs t).1 vals0)
      have hwt_lt : wt.natAbs < 2 ^ B := by omega
      obtain ⟨hx2, hwf2, hlen2, hval2, hbv2⟩ :=
        emitAddBits_spec (emitTerm gs t).1 (.const false) acc (natToBitOuts litOut B wt.natAbs)
          (hlen.trans hlen_add.symm) hwf1 rfl hacc1 hval_add vals0 hv
      have hbv_step : bitsVal (evalB2Gates (emitAddBits n (emitTerm gs t).1 (.const false) acc
          (natToBitOuts litOut B wt.natAbs)).1 vals0)
          (emitAddBits n (emitTerm gs t).1 (.const false) acc
            (natToBitOuts litOut B wt.natAbs)).2 =
          bitsVal (evalB2Gates gs vals0) acc +
            (if (if 0 ≤ wt then t.eval x else !(t.eval x)) then wt.natAbs else 0) := by
        rw [hbv2, hlen, bitsVal_of_ext hv hx1 acc hacc, hbv_add hwt_lt, hlit_ev]
        have hc0 : (B2Out.const false).eval (evalB2Gates (emitTerm gs t).1 vals0) = false := rfl
        rw [hc0]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.mod_eq_of_lt (by split_ifs <;> omega)
      have hbound_rest :
          bitsVal (evalB2Gates (emitAddBits n (emitTerm gs t).1 (.const false) acc
            (natToBitOuts litOut B wt.natAbs)).1 vals0)
            (emitAddBits n (emitTerm gs t).1 (.const false) acc
              (natToBitOuts litOut B wt.natAbs)).2 + totalAbsList rest < 2 ^ B := by
        rw [hbv_step]
        split_ifs <;> omega
      obtain ⟨hx3, hwf3, hlen3, hval3, hbv3⟩ :=
        ih _ _ hwf2 (hlen2.trans hlen) hval2 hbound_rest
      refine ⟨ext_trans hx1 (ext_trans hx2 hx3), hwf3, hlen3, hval3, ?_⟩
      rw [hbv3, hbv_step]
      simp only [shiftedNatSum, List.map_cons, List.sum_cons]
      omega

private def emitEqBits (n : Nat) (gs : List B2Gate) : List B2Out → Nat → List B2Gate × B2Out
  | [], s => (gs, .const (s == 0))
  | o :: rest, s =>
      let bit := if decide (s % 2 = 1) then o else o.applyNeg true
      let r1 := emitEqBits n gs rest (s / 2)
      emitBin n r1.1 Bool.and bit r1.2

private theorem eq_bit_decide (b : Bool) {m : Nat} (hm : m < 2) :
    (if decide (m = 1) = true then b else !b) = decide ((if b then 1 else 0) = m) := by
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm01 with rfl | rfl <;> cases b <;> rfl

private theorem bit_cons_eq_iff (b : Bool) (R s : Nat) :
    ((if b then 1 else 0) = s % 2 ∧ R = s / 2) ↔
      (decide ((if b then 1 else 0) + 2 * R = s) = true) := by
  rw [decide_eq_true_eq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    exact ⟨fun ⟨hm, hR⟩ => by omega, fun h => ⟨by omega, by omega⟩⟩
  · simp only [↓reduceIte]
    exact ⟨fun ⟨hm, hR⟩ => by omega, fun h => ⟨by omega, by omega⟩⟩

private theorem emitEqBits_spec {n : Nat} (gs : List B2Gate) (bs : List B2Out) (s : Nat)
    (hwf : GatesWF n gs) (hbs : ∀ o ∈ bs, o.valid (n + gs.length) = true)
    (vals0 : Word) (hv : vals0.length = n) :
    (∃ ext, (emitEqBits n gs bs s).1 = gs ++ ext) ∧
    GatesWF n (emitEqBits n gs bs s).1 ∧
    (emitEqBits n gs bs s).2.valid (n + (emitEqBits n gs bs s).1.length) = true ∧
    (emitEqBits n gs bs s).2.eval (evalB2Gates (emitEqBits n gs bs s).1 vals0) =
      decide (bitsVal (evalB2Gates gs vals0) bs = s) := by
  induction bs generalizing gs s with
  | nil =>
      refine ⟨⟨[], by simp [emitEqBits]⟩, hwf, by simp [emitEqBits, B2Out.valid], ?_⟩
      cases s <;> simp [emitEqBits, B2Out.eval, bitsVal]
  | cons o rest ih =>
      have ho : o.valid (n + gs.length) = true := hbs o List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.valid (n + gs.length) = true :=
        fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      dsimp only [emitEqBits]
      obtain ⟨hx1, hwf1, hv1, hev1⟩ := ih gs (s / 2) hwf hrest
      let bit := if decide (s % 2 = 1) then o else o.applyNeg true
      have hbit_v0 : bit.valid (n + gs.length) = true := by
        dsimp only [bit]; split_ifs <;> [exact ho; exact B2Out.applyNeg_valid true ho]
      have hbit_v : bit.valid (n + (emitEqBits n gs rest (s / 2)).1.length) = true :=
        valid_of_ext hx1 hbit_v0
      obtain ⟨hx2, hwf2, hv2, hev2⟩ := emitBin_spec Bool.and hwf1 hbit_v hv1 vals0 hv
      refine ⟨ext_trans hx1 hx2, hwf2, hv2, ?_⟩
      rw [hev2, hev1, eval_of_ext hv hx1 hbit_v0]
      have hbit_ev : bit.eval (evalB2Gates gs vals0) =
          decide ((if o.eval (evalB2Gates gs vals0) then 1 else 0) = s % 2) := by
        dsimp only [bit]
        rw [← eq_bit_decide (o.eval (evalB2Gates gs vals0)) (Nat.mod_lt s (by decide))]
        split_ifs
        · rfl
        · exact B2Out.applyNeg_true_eval _ _
      rw [hbit_ev, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bitsVal]
      exact bit_cons_eq_iff (o.eval (evalB2Gates gs vals0)) (bitsVal (evalB2Gates gs vals0) rest) s

private def emitDisjEqs (n : Nat) (gs : List B2Gate) (acc : List B2Out) (g : Int → Bool)
    (base : Int) (cur : B2Out) : List Nat → List B2Gate × B2Out
  | [] => (gs, cur)
  | s :: rest =>
      if g (base + (s : Int)) then
        let req := emitEqBits n gs acc s
        let ror := emitBin n req.1 Bool.or cur req.2
        emitDisjEqs n ror.1 acc g base ror.2 rest
      else
        emitDisjEqs n gs acc g base cur rest

private theorem emitDisjEqs_spec {n : Nat} (gs : List B2Gate) (acc : List B2Out) (g : Int → Bool)
    (base : Int) (cur : B2Out) (ss : List Nat)
    (hwf : GatesWF n gs) (hcur : cur.valid (n + gs.length) = true)
    (hacc : ∀ o ∈ acc, o.valid (n + gs.length) = true)
    (vals0 : Word) (hv : vals0.length = n) :
    (∃ ext, (emitDisjEqs n gs acc g base cur ss).1 = gs ++ ext) ∧
    GatesWF n (emitDisjEqs n gs acc g base cur ss).1 ∧
    (emitDisjEqs n gs acc g base cur ss).2.valid
      (n + (emitDisjEqs n gs acc g base cur ss).1.length) = true ∧
    (emitDisjEqs n gs acc g base cur ss).2.eval
      (evalB2Gates (emitDisjEqs n gs acc g base cur ss).1 vals0) =
      (cur.eval (evalB2Gates gs vals0) ||
        ss.any fun s => g (base + (s : Int)) && decide (bitsVal (evalB2Gates gs vals0) acc = s)) := by
  induction ss generalizing gs cur with
  | nil =>
      exact ⟨⟨[], by simp [emitDisjEqs]⟩, hwf, hcur, by simp [emitDisjEqs]⟩
  | cons s rest ih =>
      dsimp only [emitDisjEqs]
      by_cases hg : g (base + (s : Int)) = true
      · simp only [hg, ↓reduceIte]
        obtain ⟨hx1, hwf1, hv1, hev1⟩ := emitEqBits_spec gs acc s hwf hacc vals0 hv
        have hcur1 := valid_of_ext hx1 hcur
        obtain ⟨hx2, hwf2, hv2, hev2⟩ := emitBin_spec Bool.or hwf1 hcur1 hv1 vals0 hv
        have hx12 := ext_trans hx1 hx2
        have hacc2 : ∀ o ∈ acc, o.valid (n + (emitBin n (emitEqBits n gs acc s).1 Bool.or cur
            (emitEqBits n gs acc s).2).1.length) = true :=
          fun o ho => valid_of_ext hx12 (hacc o ho)
        obtain ⟨hx3, hwf3, hv3, hev3⟩ := ih _ _ hwf2 hv2 hacc2
        refine ⟨ext_trans hx12 hx3, hwf3, hv3, ?_⟩
        rw [hev3, hev2, eval_of_ext hv hx1 hcur, hev1, bitsVal_of_ext hv hx12 acc hacc]
        simp [hg, Bool.or_assoc]
      · have hgf : g (base + (s : Int)) = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih gs cur hwf hcur hacc
        refine ⟨h1, h2, h3, ?_⟩
        simp [h4, hgf]

/-- Compile a canonical `CanonSymAndCircuit n` into an equivalent well-formed `B2Circuit` over `n`
variables using a shifted unsigned binary ripple-carry summation network. -/
def symAndToB2Circuit {n : Nat} (C : CanonSymAndCircuit n) : B2Circuit :=
  let M := C.totalAbsWeight
  let B := Nat.clog 2 (M + 1)
  let initAcc := List.replicate B (B2Out.const false)
  let rSum := emitSumTerms B [] initAcc C.terms
  let base := C.w0 - (negAbsSum C.terms : Int)
  let rOut := emitDisjEqs n rSum.1 rSum.2 C.g base (.const false) (List.range (M + 1))
  ⟨n, rOut.1, rOut.2⟩

/-- `symAndToB2Circuit C` is well-formed, preserves `varCount = n`, and agrees pointwise with
`C.eval` on every `x : Fin n → Bool`. -/
theorem symAndToB2Circuit_spec {n : Nat} (C : CanonSymAndCircuit n) :
    (symAndToB2Circuit C).WellFormed ∧
    (symAndToB2Circuit C).varCount = n ∧
    ∀ x : Fin n → Bool, (symAndToB2Circuit C).eval (assignToWord x) = C.eval x := by
  let M := C.totalAbsWeight
  let B := Nat.clog 2 (M + 1)
  let initAcc := List.replicate B (B2Out.const false)
  have hwf0 : GatesWF n [] := fun _ hi => by cases hi
  have hacc0 : ∀ o ∈ initAcc, o.valid (n + ([] : List B2Gate).length) = true := by
    intro o ho
    rw [List.mem_replicate] at ho
    rw [ho.2]; rfl
  have hlen0 : initAcc.length = B := List.length_replicate
  have hinit_zero : ∀ vals : Word, bitsVal vals initAcc = 0 := by
    intro vals
    dsimp only [initAcc]
    induction B with
    | zero => simp [bitsVal]
    | succ k ih => simp [List.replicate_succ, bitsVal, B2Out.eval, ih]
  have hpowB : M + 1 ≤ 2 ^ B := Nat.le_pow_clog (by decide) (M + 1)
  have hbound : totalAbsList C.terms < 2 ^ B := by
    dsimp only [M, CanonSymAndCircuit.totalAbsWeight] at hpowB
    omega
  have hSpec : ∀ x : Fin n → Bool,
      GatesWF n (symAndToB2Circuit C).gates ∧
      (symAndToB2Circuit C).out.valid (n + (symAndToB2Circuit C).gates.length) = true ∧
      (symAndToB2Circuit C).eval (assignToWord x) = C.eval x := by
    intro x
    let vals0 := padInput n (assignToWord x)
    have hv : vals0.length = n := padInput_length n (assignToWord x)
    have hvals0 : ∀ i : Fin n, OracleCircuit.lookup vals0 i.val = x i := fun i => by
      dsimp only [vals0]
      rw [lookup_padInput _ i.isLt, lookup_assignToWord x i.isLt]
    obtain ⟨_, hwf1, _, hval1, hbv1⟩ := emitSumTerms_spec B [] initAcc C.terms x hwf0 hlen0
      hacc0 vals0 hv hvals0
      (by rw [hinit_zero (evalB2Gates [] vals0), zero_add]; exact hbound)
    obtain ⟨_, hwf2, hv2, hev2⟩ := emitDisjEqs_spec _ _ C.g (C.w0 - (negAbsSum C.terms : Int))
      (.const false) (List.range (M + 1)) hwf1 rfl hval1 vals0 hv
    refine ⟨hwf2, hv2, ?_⟩
    dsimp only [B2Circuit.eval, symAndToB2Circuit]
    rw [hev2]
    have hc0 : (B2Out.const false).eval (evalB2Gates (emitSumTerms B [] initAcc C.terms).1 vals0) =
        false := rfl
    rw [hc0, Bool.false_or, hbv1, hinit_zero, zero_add]
    have hs_le : shiftedNatSum C.terms x ≤ M :=
      (shiftedNatSum_le_totalAbs C.terms x).trans (by simp [M, CanonSymAndCircuit.totalAbsWeight])
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨s, _, hgs, rfl⟩
      dsimp only [CanonSymAndCircuit.eval]
      rw [shiftedNatSum_spec C.terms x]
      have harg : C.w0 - (negAbsSum C.terms : Int) + (shiftedNatSum C.terms x : Int) =
          C.w0 + (-(negAbsSum C.terms : Int) + (shiftedNatSum C.terms x : Int)) := by ring
      rw [← harg]
      exact hgs
    · intro hc
      refine ⟨shiftedNatSum C.terms x, Nat.lt_succ_of_le hs_le, ?_, rfl⟩
      dsimp only [CanonSymAndCircuit.eval] at hc
      rw [shiftedNatSum_spec C.terms x] at hc
      have harg : C.w0 - (negAbsSum C.terms : Int) + (shiftedNatSum C.terms x : Int) =
          C.w0 + (-(negAbsSum C.terms : Int) + (shiftedNatSum C.terms x : Int)) := by ring
      rwa [harg]
  let x0 : Fin n → Bool := fun _ => false
  obtain ⟨hwf_final, hv_final, _⟩ := hSpec x0
  refine ⟨B2Circuit.wellFormed_of_forall hv_final hwf_final, rfl, fun x => (hSpec x).2.2⟩

/-- Exact `#SAT` equivalence between `C : CanonSymAndCircuit n` and `symAndToB2Circuit C` via
`CK14SharpSATCountTheorem.exactB2SatCard`. -/
theorem symAndToB2Circuit_exactB2SatCard {n : Nat} (C : CanonSymAndCircuit n) :
    exactB2SatCard (symAndToB2Circuit C) = exactSatCard C := by
  obtain ⟨_, _, hev⟩ := symAndToB2Circuit_spec C
  change (Finset.univ.filter fun x : Fin n → Bool =>
      (symAndToB2Circuit C).eval (assignToWord x) = true).card =
    (Finset.univ.filter fun x : Fin n → Bool => C.eval x = true).card
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hev x]

end Bridges

end PNP.SakaiSymAndCircuitCore

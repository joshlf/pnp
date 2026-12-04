/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Presburger Formulas, Prenex NNF Compilation, and `ℕ ↔ ℤ` Translation

This module provides the syntax, semantics, canonical linear-term algebra, prenex negation
normal form (NNF) compiler, and `ℕ ↔ ℤ` Presburger translation used in our formalization of
Leonard Berman, *The complexity of logical theories* (Theoretical Computer Science
11(1):71–77, 1980, `doi:10.1016/0304-3975(80)90037-7`).

## Main Components

1. **Linear terms (`LinTerm`) and canonical sorted association lists:**
   Affine integer terms `c + ∑ a_i x_i` over `ℤ`, together with canonicalization
   (`normalizeCoeffs`, `LinTerm.normalize`) producing strictly sorted, nonzero variable-coefficient
   lists, variable isolation (`coeffOf`, `dropVar`, `eval_split_var`), linear substitution
   (`substVar`), and $\ell_1$-norm / coefficient bounds.
2. **Normalized linear atoms (`LinAtom`) and full first-order Presburger formulas (`PresForm`):**
   Strict linear inequalities `t < 0`, divisibility atoms `d ∣ t`, and negated divisibility atoms
   `¬(d ∣ t)`, closed under `⊤`, `⊥`, `∧`, `∨`, `¬`, `∃`, and `∀`, together with derived
   constructors (`le`, `lt`, `eq`, `ne`, `imp`, `iff`) and explicit bit-encoding size (`bitSize`).
3. **Quantifier-free NNF (`QFForm`) and prenex normal form (`PrenexForm`):**
   Explicit quantifier prefixes (`Quant.ex`, `Quant.all`), alternation-block count (`altBlocks`),
   alternation count (`altCount`), and a capture-avoiding compiler `toPrenexNNF` that eliminates
   zero-modulus divisibilities (`PosMod`), canonicalizes all terms, and preserves exact truth
   over `ℤ` (`evalPrenex_toPrenexNNF_iff`) with linear bounds on quantifier count, atom count,
   and bit-size parameters.
4. **Exact `ℕ ↔ ℤ` Presburger translation (`NatPresForm`, `natToIntPres`):**
   First-order arithmetic over `(ℕ, +, <, =)` translated with explicit `x ≥ 0` guards into
   `PresForm` over `ℤ`, proved semantically equivalent (`evalPres_natToIntPres_iff`).
-/

namespace PNP.Berman80LinearFormulaCore

/-! ## Section 1: Environments and Variable Updates -/

/-- Update an integer variable assignment `ρ` at variable `v` to value `z`. -/
def updateEnv (ρ : ℕ → ℤ) (v : ℕ) (z : ℤ) : ℕ → ℤ :=
  fun u => if u = v then z else ρ u

/-- Reading the updated variable returns the new value. -/
@[simp] theorem updateEnv_same (ρ : ℕ → ℤ) (v : ℕ) (z : ℤ) :
    updateEnv ρ v z v = z := by
  simp [updateEnv]

/-- Reading a different variable returns the original value. -/
@[simp] theorem updateEnv_other (ρ : ℕ → ℤ) {u v : ℕ} (h : u ≠ v) (z : ℤ) :
    updateEnv ρ v z u = ρ u := by
  simp [updateEnv, h]

/-- Updating a variable twice overwrites the first update. -/
theorem updateEnv_shadow (ρ : ℕ → ℤ) (v : ℕ) (z₁ z₂ : ℤ) :
    updateEnv (updateEnv ρ v z₁) v z₂ = updateEnv ρ v z₂ := by
  funext u
  by_cases h : u = v <;> simp [updateEnv, h]

/-- Updating two distinct variables commutes. -/
theorem updateEnv_comm (ρ : ℕ → ℤ) {u v : ℕ} (h : u ≠ v) (z₁ z₂ : ℤ) :
    updateEnv (updateEnv ρ u z₁) v z₂ = updateEnv (updateEnv ρ v z₂) u z₁ := by
  funext w
  by_cases hwu : w = u <;> by_cases hwv : w = v
  · exact absurd (hwu.symm.trans hwv) h
  · subst hwu; simp [updateEnv, h]
  · subst hwv; simp [updateEnv, h.symm]
  · simp [updateEnv, hwu, hwv]

/-- Update a natural-number variable assignment `ρ` at variable `v` to `n`. -/
def updateNatEnv (ρ : ℕ → ℕ) (v : ℕ) (n : ℕ) : ℕ → ℕ :=
  fun u => if u = v then n else ρ u

/-- Lifting a natural-number environment update to `ℤ` commutes with coercion. -/
theorem coe_updateNatEnv (ρ : ℕ → ℕ) (v n : ℕ) :
    (fun u => (updateNatEnv ρ v n u : ℤ)) = updateEnv (fun u => (ρ u : ℤ)) v (n : ℤ) := by
  funext u
  by_cases h : u = v <;> simp [updateNatEnv, updateEnv, h]

/-! ## Section 2: Linear Terms and Canonical Coefficient Lists -/

/-- Evaluate a coefficient association list `[(v_1, a_1), ...]` under assignment `ρ`. -/
def evalCoeffs : List (ℕ × ℤ) → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | (v, a) :: rest, ρ => a * ρ v + evalCoeffs rest ρ

/-- Evaluation of concatenated coefficient lists adds their values. -/
@[simp] theorem evalCoeffs_append (cs₁ cs₂ : List (ℕ × ℤ)) (ρ : ℕ → ℤ) :
    evalCoeffs (cs₁ ++ cs₂) ρ = evalCoeffs cs₁ ρ + evalCoeffs cs₂ ρ := by
  induction cs₁ with
  | nil => simp [evalCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp only [List.cons_append, evalCoeffs, ih]
    ring

/-- Sum of all coefficients attached to variable `v` in a coefficient list. -/
def coeffOfList (cs : List (ℕ × ℤ)) (v : ℕ) : ℤ :=
  match cs with
  | [] => 0
  | (u, a) :: rest => (if u = v then a else 0) + coeffOfList rest v

/-- Coefficient lookup distributes over list concatenation. -/
@[simp] theorem coeffOfList_append (cs₁ cs₂ : List (ℕ × ℤ)) (v : ℕ) :
    coeffOfList (cs₁ ++ cs₂) v = coeffOfList cs₁ v + coeffOfList cs₂ v := by
  induction cs₁ with
  | nil => simp [coeffOfList]
  | cons p rest ih =>
    rcases p with ⟨u, a⟩
    simp only [List.cons_append, coeffOfList, ih]
    ring

/-- Remove all entries for variable `v` from a coefficient list. -/
def dropVarList (v : ℕ) (cs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  cs.filter fun p => p.1 != v

/-- Splitting out variable `v` separates `coeffOfList cs v * ρ v` from `dropVarList v cs`. -/
theorem evalCoeffs_split_var (cs : List (ℕ × ℤ)) (v : ℕ) (ρ : ℕ → ℤ) :
    evalCoeffs cs ρ = coeffOfList cs v * ρ v + evalCoeffs (dropVarList v cs) ρ := by
  induction cs with
  | nil => simp [evalCoeffs, coeffOfList, dropVarList]
  | cons p rest ih =>
    rcases p with ⟨u, a⟩
    by_cases h : u = v
    · subst h
      simp only [evalCoeffs, coeffOfList, dropVarList, List.filter, bne_self_eq_false, ↓reduceIte,
        ih]
      ring
    · have hne : (u != v) = true := bne_iff_ne.mpr h
      simp only [evalCoeffs, coeffOfList, dropVarList, List.filter, h, hne, ↓reduceIte, ih]
      ring

/-- Evaluating a coefficient list depends only on variables actually listed in it. -/
theorem evalCoeffs_congr {cs : List (ℕ × ℤ)} {ρ₁ ρ₂ : ℕ → ℤ}
    (h : ∀ p ∈ cs, ρ₁ p.1 = ρ₂ p.1) :
    evalCoeffs cs ρ₁ = evalCoeffs cs ρ₂ := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, a⟩
    have hu : ρ₁ u = ρ₂ u := h (u, a) (List.mem_cons_self ..)
    have hrest : evalCoeffs rest ρ₁ = evalCoeffs rest ρ₂ :=
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp [evalCoeffs, hu, hrest]

/-- Evaluating `dropVarList v cs` is invariant under updates to `v`. -/
@[simp] theorem evalCoeffs_dropVarList_update (v : ℕ) (cs : List (ℕ × ℤ)) (ρ : ℕ → ℤ) (z : ℤ) :
    evalCoeffs (dropVarList v cs) (updateEnv ρ v z) = evalCoeffs (dropVarList v cs) ρ := by
  apply evalCoeffs_congr
  intro p hp
  have hne : p.1 ≠ v := by
    simp only [dropVarList, List.mem_filter, bne_iff_ne] at hp
    exact hp.2
  exact updateEnv_other ρ hne z

/-- Unfolding lemma for `dropVarList` on a cons cell. -/
theorem dropVarList_cons (v u : ℕ) (a : ℤ) (rest : List (ℕ × ℤ)) :
    dropVarList v ((u, a) :: rest) =
      if u = v then dropVarList v rest else (u, a) :: dropVarList v rest := by
  by_cases h : u = v
  · subst h; simp [dropVarList]
  · have hne : (u != v) = true := bne_iff_ne.mpr h
    simp [dropVarList, h, hne]

/-- `dropVarList v cs` has zero coefficient for `v`. -/
@[simp] theorem coeffOfList_dropVarList_same (v : ℕ) (cs : List (ℕ × ℤ)) :
    coeffOfList (dropVarList v cs) v = 0 := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, a⟩
    rw [dropVarList_cons]
    by_cases h : u = v
    · simp [h, ih]
    · simp [h, coeffOfList, ih]

/-- `dropVarList v cs` preserves coefficients of variables `u ≠ v`. -/
@[simp] theorem coeffOfList_dropVarList_other {u v : ℕ} (h : u ≠ v) (cs : List (ℕ × ℤ)) :
    coeffOfList (dropVarList v cs) u = coeffOfList cs u := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, a⟩
    rw [dropVarList_cons]
    by_cases hwv : w = v
    · subst hwv
      have hwu : w ≠ u := h.symm
      simp [coeffOfList, hwu, ih]
    · simp [hwv, coeffOfList, ih]

/-- Insert `(v, a)` into a sorted, nonzero coefficient list, merging matching variables and
dropping cancellations to zero. -/
def insertCoeff (v : ℕ) (a : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => if a = 0 then [] else [(v, a)]
  | (w, b) :: rest =>
    if v < w then
      if a = 0 then (w, b) :: rest else (v, a) :: (w, b) :: rest
    else if v = w then
      if a + b = 0 then rest else (w, a + b) :: rest
    else
      (w, b) :: insertCoeff v a rest

/-- Inserting `(v, a)` shifts evaluation by `a * ρ v`. -/
theorem evalCoeffs_insertCoeff (v : ℕ) (a : ℤ) (cs : List (ℕ × ℤ)) (ρ : ℕ → ℤ) :
    evalCoeffs (insertCoeff v a cs) ρ = a * ρ v + evalCoeffs cs ρ := by
  induction cs with
  | nil =>
    simp only [insertCoeff]
    split_ifs with h
    · subst h; simp [evalCoeffs]
    · simp [evalCoeffs]
  | cons p rest ih =>
    rcases p with ⟨w, b⟩
    simp only [insertCoeff]
    split_ifs with hlt ha heq hsum
    · subst ha; simp [evalCoeffs]
    · simp [evalCoeffs]
    · subst heq
      simp only [evalCoeffs]
      have : a * ρ v + (b * ρ v + evalCoeffs rest ρ) = (a + b) * ρ v + evalCoeffs rest ρ := by ring
      rw [this, hsum]; simp
    · subst heq
      simp only [evalCoeffs]
      ring
    · simp only [evalCoeffs, ih]
      ring

/-- Inserting `(v, a)` adds `a` to `coeffOfList · v` and leaves other variables unchanged. -/
theorem coeffOfList_insertCoeff (v : ℕ) (a : ℤ) (cs : List (ℕ × ℤ)) (u : ℕ) :
    coeffOfList (insertCoeff v a cs) u = (if u = v then a else 0) + coeffOfList cs u := by
  induction cs with
  | nil =>
    simp only [insertCoeff]
    by_cases ha : a = 0
    · subst ha; simp [coeffOfList]
    · simp only [ha, ↓reduceIte, coeffOfList]
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv; simp [huv, hvu]
  | cons p rest ih =>
    rcases p with ⟨w, b⟩
    simp only [insertCoeff]
    by_cases hlt : v < w
    · simp only [hlt, ↓reduceIte]
      by_cases ha : a = 0
      · subst ha; simp [coeffOfList]
      · simp only [ha, ↓reduceIte, coeffOfList]
        by_cases huv : u = v
        · subst huv; simp
        · have hvu : v ≠ u := Ne.symm huv; simp [huv, hvu]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : v = w
      · subst heq
        simp only [↓reduceIte]
        by_cases hsum : a + b = 0
        · simp only [hsum, ↓reduceIte, coeffOfList]
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte]
            have hadd : a + (b + coeffOfList rest u) = (a + b) + coeffOfList rest u := by ring
            rw [hadd, hsum, zero_add]
          · have hvu : v ≠ u := Ne.symm huv; simp [huv, hvu]
        · simp only [hsum, ↓reduceIte, coeffOfList]
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte]; ring
          · have hvu : v ≠ u := Ne.symm huv; simp [huv, hvu]
      · simp only [heq, ↓reduceIte, coeffOfList, ih]
        ring

/-- Canonicalize a coefficient list into strictly increasing variable order with nonzero entries. -/
def normalizeCoeffs (cs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  cs.foldr (fun p acc => insertCoeff p.1 p.2 acc) []

/-- Canonicalization preserves term evaluation. -/
@[simp] theorem evalCoeffs_normalizeCoeffs (cs : List (ℕ × ℤ)) (ρ : ℕ → ℤ) :
    evalCoeffs (normalizeCoeffs cs) ρ = evalCoeffs cs ρ := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp only [normalizeCoeffs, List.foldr_cons, evalCoeffs_insertCoeff, evalCoeffs]
    exact congrArg (a * ρ v + ·) ih

/-- Canonicalization preserves every variable's total coefficient. -/
@[simp] theorem coeffOfList_normalizeCoeffs (cs : List (ℕ × ℤ)) (u : ℕ) :
    coeffOfList (normalizeCoeffs cs) u = coeffOfList cs u := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    change coeffOfList (insertCoeff v a (normalizeCoeffs rest)) u =
      (if v = u then a else 0) + coeffOfList rest u
    rw [coeffOfList_insertCoeff, ih]
    by_cases huv : v = u
    · subst huv; simp
    · have hne : u ≠ v := Ne.symm huv; simp [huv, hne]

/-- Predicate asserting a coefficient list is strictly increasing in variable index with nonzero
coefficients. -/
def CanonicalCoeffs : List (ℕ × ℤ) → Prop
  | [] => True
  | (v, a) :: rest => a ≠ 0 ∧ (∀ p ∈ rest, v < p.1) ∧ CanonicalCoeffs rest

/-- Membership in `insertCoeff v a cs` comes from `v` or from `cs`. -/
theorem mem_insertCoeff_var {v : ℕ} {a : ℤ} {cs : List (ℕ × ℤ)} {p : ℕ × ℤ}
    (hp : p ∈ insertCoeff v a cs) : p.1 = v ∨ ∃ q ∈ cs, p.1 = q.1 := by
  induction cs with
  | nil =>
    simp only [insertCoeff] at hp
    split_ifs at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp; left; rw [hp]
  | cons q rest ih =>
    rcases q with ⟨w, b⟩
    simp only [insertCoeff] at hp
    split_ifs at hp with hlt ha heq hsum
    · right; exact ⟨p, hp, rfl⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · left; rfl
      · right; exact ⟨p, List.mem_cons.mpr hrest, rfl⟩
    · right; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · right; exact ⟨(w, b), List.mem_cons_self .., rfl⟩
      · right; exact ⟨p, List.mem_cons_of_mem _ hrest, rfl⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · right; exact ⟨(w, b), List.mem_cons_self .., rfl⟩
      · rcases ih hrest with hv | ⟨q', hq', heq'⟩
        · exact Or.inl hv
        · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', heq'⟩

/-- `insertCoeff` preserves `CanonicalCoeffs`. -/
theorem canonical_insertCoeff {v : ℕ} {a : ℤ} {cs : List (ℕ × ℤ)} (h : CanonicalCoeffs cs) :
    CanonicalCoeffs (insertCoeff v a cs) := by
  induction cs with
  | nil =>
    simp only [insertCoeff]
    split_ifs with ha
    · trivial
    · exact ⟨ha, fun _ hp => by simp at hp, trivial⟩
  | cons q rest ih =>
    rcases q with ⟨w, b⟩
    obtain ⟨hb, hgt, hrest⟩ := h
    simp only [insertCoeff]
    split_ifs with hlt ha heq hsum
    · exact ⟨hb, hgt, hrest⟩
    · refine ⟨ha, ?_, hb, hgt, hrest⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hpr
      · exact hlt
      · exact Nat.lt_trans hlt (hgt p hpr)
    · exact hrest
    · exact ⟨hsum, hgt, hrest⟩
    · refine ⟨hb, ?_, ih hrest⟩
      intro p hp
      have hvw : w < v := by omega
      rcases mem_insertCoeff_var hp with hpv | ⟨q', hq', heq'⟩
      · rw [hpv]; exact hvw
      · rw [heq']; exact hgt q' hq'

/-- `normalizeCoeffs` always produces a canonical coefficient list. -/
theorem canonical_normalizeCoeffs (cs : List (ℕ × ℤ)) :
    CanonicalCoeffs (normalizeCoeffs cs) := by
  induction cs with
  | nil => trivial
  | cons p rest ih => exact canonical_insertCoeff ih

/-- In a canonical list, if every entry has variable index `> u`, then `coeffOfList cs u = 0`. -/
theorem coeffOfList_eq_zero_of_lt {cs : List (ℕ × ℤ)} {u : ℕ} (h : ∀ p ∈ cs, u < p.1) :
    coeffOfList cs u = 0 := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, b⟩
    have hwu : w ≠ u := Nat.ne_of_gt (h (w, b) (List.mem_cons_self ..))
    have hrest : coeffOfList rest u = 0 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp [coeffOfList, hwu, hrest]

/-- In a canonical list, looking up any listed entry `(u, a)` yields exactly `a`. -/
theorem coeffOfList_of_mem_canonical {cs : List (ℕ × ℤ)} (hcan : CanonicalCoeffs cs)
    {u : ℕ} {a : ℤ} (hmem : (u, a) ∈ cs) : coeffOfList cs u = a := by
  induction cs with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨w, b⟩
    obtain ⟨_, hgt, hrest⟩ := hcan
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · cases heq
      simp only [coeffOfList, ↓reduceIte]
      rw [coeffOfList_eq_zero_of_lt hgt, add_zero]
    · have hwu : w ≠ u := Nat.ne_of_lt (hgt (u, a) hmem')
      simp only [coeffOfList, hwu, ↓reduceIte, zero_add]
      exact ih hrest hmem'

/-- In a canonical list, if every listed coefficient has magnitude `≤ C`, then `coeffOfList` does. -/
theorem coeffOfList_natAbs_le_of_canonical {cs : List (ℕ × ℤ)} (hcan : CanonicalCoeffs cs)
    {C : ℕ} (hC : ∀ p ∈ cs, p.2.natAbs ≤ C) (u : ℕ) : (coeffOfList cs u).natAbs ≤ C := by
  induction cs with
  | nil => simp [coeffOfList]
  | cons p rest ih =>
    rcases p with ⟨w, b⟩
    obtain ⟨_, hgt, hrest⟩ := hcan
    by_cases hwu : w = u
    · subst hwu
      simp only [coeffOfList, ↓reduceIte]
      rw [coeffOfList_eq_zero_of_lt hgt, add_zero]
      exact hC (w, b) (List.mem_cons_self ..)
    · simp only [coeffOfList, hwu, ↓reduceIte, zero_add]
      exact ih hrest (fun q hq => hC q (List.mem_cons_of_mem _ hq))

/-- Any variable present in `normalizeCoeffs cs` was already present in `cs`. -/
theorem mem_normalizeCoeffs_var {cs : List (ℕ × ℤ)} {p : ℕ × ℤ}
    (hp : p ∈ normalizeCoeffs cs) : ∃ q ∈ cs, p.1 = q.1 := by
  induction cs generalizing p with
  | nil => simp [normalizeCoeffs] at hp
  | cons q rest ih =>
    rcases q with ⟨v, a⟩
    simp only [normalizeCoeffs, List.foldr_cons] at hp
    rcases mem_insertCoeff_var hp with hpv | ⟨r, hr, heq⟩
    · exact ⟨(v, a), List.mem_cons_self .., hpv⟩
    · obtain ⟨q', hq', heq'⟩ := ih hr
      exact ⟨q', List.mem_cons_of_mem _ hq', heq.trans heq'⟩

/-- A canonical list whose variable indices all lie in `[lo, V)` has length at most `V - lo`. -/
theorem canonical_length_add_le {cs : List (ℕ × ℤ)} (hcan : CanonicalCoeffs cs)
    {V : ℕ} (hV : ∀ p ∈ cs, p.1 < V) :
    ∀ lo ≤ V, (∀ p ∈ cs, lo ≤ p.1) → cs.length + lo ≤ V := by
  induction cs with
  | nil => intro lo hlo _; simpa using hlo
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    obtain ⟨_, hgt, hrest⟩ := hcan
    intro lo _ hge
    have hvlt : v < V := hV (v, a) (List.mem_cons_self ..)
    have hlo_v : lo ≤ v := hge (v, a) (List.mem_cons_self ..)
    have hrest_len := ih hrest (fun q hq => hV q (List.mem_cons_of_mem _ hq)) (v + 1) hvlt
      (fun q hq => hgt q hq)
    simp only [List.length_cons]
    omega

/-- A canonical list with all variable indices `< V` has at most `V` entries. -/
theorem canonical_length_le {cs : List (ℕ × ℤ)} (hcan : CanonicalCoeffs cs)
    {V : ℕ} (hV : ∀ p ∈ cs, p.1 < V) : cs.length ≤ V := by
  have h := canonical_length_add_le hcan hV 0 (Nat.zero_le V) (fun _ _ => Nat.zero_le _)
  omega

/-- `dropVarList` preserves `CanonicalCoeffs`. -/
theorem canonical_dropVarList (v : ℕ) {cs : List (ℕ × ℤ)} (hcan : CanonicalCoeffs cs) :
    CanonicalCoeffs (dropVarList v cs) := by
  induction cs with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨w, a⟩
    obtain ⟨ha, hgt, hrest⟩ := hcan
    by_cases hwv : w = v
    · subst hwv; simpa [dropVarList] using ih hrest
    · have hne : (w != v) = true := bne_iff_ne.mpr hwv
      simp only [dropVarList, List.filter, hne]
      refine ⟨ha, ?_, ih hrest⟩
      intro q hq
      have hq' : q ∈ rest := (List.mem_filter.mp hq).1
      exact hgt q hq'

/-- Scaling a coefficient list by an integer `k`. -/
def scaleCoeffs (k : ℤ) (cs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  if k = 0 then [] else cs.map fun p => (p.1, k * p.2)

/-- `scaleCoeffs` scales evaluation by `k`. -/
@[simp] theorem evalCoeffs_scaleCoeffs (k : ℤ) (cs : List (ℕ × ℤ)) (ρ : ℕ → ℤ) :
    evalCoeffs (scaleCoeffs k cs) ρ = k * evalCoeffs cs ρ := by
  by_cases hk : k = 0
  · subst hk; simp [scaleCoeffs, evalCoeffs]
  · simp only [scaleCoeffs, hk, ↓reduceIte]
    induction cs with
    | nil => simp [evalCoeffs]
    | cons p rest ih =>
      rcases p with ⟨v, a⟩
      simp only [List.map_cons, evalCoeffs, ih]
      ring

/-- `scaleCoeffs` preserves `CanonicalCoeffs`. -/
theorem canonical_scaleCoeffs (k : ℤ) {cs : List (ℕ × ℤ)} (hcan : CanonicalCoeffs cs) :
    CanonicalCoeffs (scaleCoeffs k cs) := by
  by_cases hk : k = 0
  · subst hk; simp [scaleCoeffs, CanonicalCoeffs]
  · simp only [scaleCoeffs, hk, ↓reduceIte]
    induction cs with
    | nil => trivial
    | cons p rest ih =>
      rcases p with ⟨v, a⟩
      obtain ⟨ha, hgt, hrest⟩ := hcan
      refine ⟨mul_ne_zero hk ha, ?_, ih hrest⟩
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact hgt r hr

/-- `scaleCoeffs` scales `coeffOfList` by `k`. -/
@[simp] theorem coeffOfList_scaleCoeffs (k : ℤ) (cs : List (ℕ × ℤ)) (u : ℕ) :
    coeffOfList (scaleCoeffs k cs) u = k * coeffOfList cs u := by
  by_cases hk : k = 0
  · subst hk; simp [scaleCoeffs, coeffOfList]
  · simp only [scaleCoeffs, hk, ↓reduceIte]
    induction cs with
    | nil => simp [coeffOfList]
    | cons p rest ih =>
      rcases p with ⟨v, a⟩
      simp only [List.map_cons, coeffOfList, ih]
      split_ifs <;> ring

/-- Negating a coefficient list preserves `CanonicalCoeffs`. -/
def negCoeffs (cs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  cs.map fun p => (p.1, -p.2)

/-- `negCoeffs` negates evaluation. -/
@[simp] theorem evalCoeffs_negCoeffs (cs : List (ℕ × ℤ)) (ρ : ℕ → ℤ) :
    evalCoeffs (negCoeffs cs) ρ = -evalCoeffs cs ρ := by
  induction cs with
  | nil => simp [negCoeffs, evalCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp only [negCoeffs, List.map_cons, evalCoeffs] at ih ⊢
    rw [ih]; ring

/-- `negCoeffs` preserves `CanonicalCoeffs`. -/
theorem canonical_negCoeffs {cs : List (ℕ × ℤ)} (hcan : CanonicalCoeffs cs) :
    CanonicalCoeffs (negCoeffs cs) := by
  induction cs with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    obtain ⟨ha, hgt, hrest⟩ := hcan
    refine ⟨neg_ne_zero.mpr ha, ?_, ih hrest⟩
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact hgt r hr

/-- `negCoeffs` negates `coeffOfList`. -/
@[simp] theorem coeffOfList_negCoeffs (cs : List (ℕ × ℤ)) (u : ℕ) :
    coeffOfList (negCoeffs cs) u = -coeffOfList cs u := by
  induction cs with
  | nil => simp [negCoeffs, coeffOfList]
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp only [negCoeffs, List.map_cons, coeffOfList] at ih ⊢
    rw [ih]
    split_ifs <;> ring

/-- Evaluation magnitude bound on a coefficient list when every variable has `|ρ i| ≤ R` and
every listed coefficient has `|a| ≤ C`. -/
theorem evalCoeffs_natAbs_le (cs : List (ℕ × ℤ)) (ρ : ℕ → ℤ) {C R : ℕ}
    (hC : ∀ p ∈ cs, p.2.natAbs ≤ C) (hR : ∀ p ∈ cs, (ρ p.1).natAbs ≤ R) :
    (evalCoeffs cs ρ).natAbs ≤ cs.length * C * R := by
  induction cs with
  | nil => simp [evalCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp only [evalCoeffs, List.length_cons]
    have ha : a.natAbs ≤ C := hC (v, a) (List.mem_cons_self ..)
    have hv : (ρ v).natAbs ≤ R := hR (v, a) (List.mem_cons_self ..)
    have hrest := ih (fun q hq => hC q (List.mem_cons_of_mem _ hq))
      (fun q hq => hR q (List.mem_cons_of_mem _ hq))
    have hmul : (a * ρ v).natAbs ≤ C * R := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hv
    have hadd : (a * ρ v + evalCoeffs rest ρ).natAbs ≤
        (a * ρ v).natAbs + (evalCoeffs rest ρ).natAbs := Int.natAbs_add_le _ _
    calc (a * ρ v + evalCoeffs rest ρ).natAbs
        ≤ C * R + rest.length * C * R := Nat.le_trans hadd (Nat.add_le_add hmul hrest)
      _ = (rest.length + 1) * C * R := by ring

/-- An affine linear term `const + ∑ a_i x_i` over `ℤ`. -/
structure LinTerm where
  -- Constant offset `c ∈ ℤ`.
  const : ℤ
  -- Association list of `(variable, coefficient)` pairs.
  coeffs : List (ℕ × ℤ)
  deriving DecidableEq, Repr

namespace LinTerm

/-- Evaluate a linear term under variable assignment `ρ : ℕ → ℤ`. -/
def eval (t : LinTerm) (ρ : ℕ → ℤ) : ℤ :=
  t.const + evalCoeffs t.coeffs ρ

/-- Constant linear term `c`. -/
def ofConst (c : ℤ) : LinTerm := ⟨c, []⟩

/-- Single variable linear term `1 * x_v`. -/
def var (v : ℕ) : LinTerm := ⟨0, [(v, 1)]⟩

/-- Single scaled variable `a * x_v`. -/
def scaledVar (a : ℤ) (v : ℕ) : LinTerm := ⟨0, if a = 0 then [] else [(v, a)]⟩

/-- Canonicalize a linear term so its coefficient list is strictly sorted and nonzero. -/
def normalize (t : LinTerm) : LinTerm :=
  ⟨t.const, normalizeCoeffs t.coeffs⟩

/-- Coefficient of variable `v` in `t`. -/
def coeffOf (t : LinTerm) (v : ℕ) : ℤ :=
  coeffOfList t.coeffs v

/-- Remainder of `t` after dropping variable `v`. -/
def dropVar (t : LinTerm) (v : ℕ) : LinTerm :=
  ⟨t.const, dropVarList v t.coeffs⟩

/-- Add a constant offset `c` to `t`. -/
def addConst (t : LinTerm) (c : ℤ) : LinTerm :=
  ⟨t.const + c, t.coeffs⟩

/-- Negate a linear term. -/
def neg (t : LinTerm) : LinTerm :=
  ⟨-t.const, negCoeffs t.coeffs⟩

/-- Scale a linear term by `k : ℤ`. -/
def scale (k : ℤ) (t : LinTerm) : LinTerm :=
  ⟨k * t.const, scaleCoeffs k t.coeffs⟩

/-- Add two linear terms and canonicalize the result. -/
def add (t₁ t₂ : LinTerm) : LinTerm :=
  ⟨t₁.const + t₂.const, normalizeCoeffs (t₁.coeffs ++ t₂.coeffs)⟩

/-- Subtract two linear terms and canonicalize the result. -/
def sub (t₁ t₂ : LinTerm) : LinTerm :=
  t₁.add t₂.neg

/-- Substitute linear term `s` for variable `v` inside `t`, canonicalizing the result. -/
def substVar (t : LinTerm) (v : ℕ) (s : LinTerm) : LinTerm :=
  (t.dropVar v).add (s.scale (t.coeffOf v))

/-- Rename all variables in `t` via `ren : ℕ → ℕ`, canonicalizing the result. -/
def rename (ren : ℕ → ℕ) (t : LinTerm) : LinTerm :=
  ⟨t.const, normalizeCoeffs (t.coeffs.map fun p => (ren p.1, p.2))⟩

/-- Maximum variable index occurring in `t`, plus 1 (or `0` if constant). -/
def varBound (t : LinTerm) : ℕ :=
  t.coeffs.foldl (fun acc p => max acc (p.1 + 1)) 0

/-- Bit-encoding size of a linear term: `1` plus binary lengths of constant and coefficients. -/
def bitSize (t : LinTerm) : ℕ :=
  1 + (Nat.log2 t.const.natAbs + 1) +
    (t.coeffs.map fun p => Nat.log2 p.2.natAbs + 2).sum

/-- Evaluation of a constant term. -/
@[simp] theorem eval_ofConst (c : ℤ) (ρ : ℕ → ℤ) : (ofConst c).eval ρ = c := by
  simp [ofConst, eval, evalCoeffs]

/-- Evaluation of a single variable term. -/
@[simp] theorem eval_var (v : ℕ) (ρ : ℕ → ℤ) : (var v).eval ρ = ρ v := by
  simp [var, eval, evalCoeffs]

/-- Evaluation of a scaled variable term. -/
@[simp] theorem eval_scaledVar (a : ℤ) (v : ℕ) (ρ : ℕ → ℤ) :
    (scaledVar a v).eval ρ = a * ρ v := by
  by_cases ha : a = 0
  · subst ha; simp [scaledVar, eval, evalCoeffs]
  · simp [scaledVar, ha, eval, evalCoeffs]

/-- Canonicalization preserves evaluation. -/
@[simp] theorem eval_normalize (t : LinTerm) (ρ : ℕ → ℤ) :
    t.normalize.eval ρ = t.eval ρ := by
  simp [normalize, eval]

/-- Canonicalization produces canonical coefficients. -/
theorem canonical_normalize (t : LinTerm) : CanonicalCoeffs t.normalize.coeffs :=
  canonical_normalizeCoeffs t.coeffs

/-- Variable splitting for `LinTerm`: `t.eval ρ = t.coeffOf v * ρ v + (t.dropVar v).eval ρ`. -/
theorem eval_split_var (t : LinTerm) (v : ℕ) (ρ : ℕ → ℤ) :
    t.eval ρ = t.coeffOf v * ρ v + (t.dropVar v).eval ρ := by
  simp only [eval, coeffOf, dropVar, evalCoeffs_split_var t.coeffs v ρ]
  ring

/-- Evaluating `t.dropVar v` ignores updates to `v`. -/
@[simp] theorem eval_dropVar_update (t : LinTerm) (v : ℕ) (ρ : ℕ → ℤ) (z : ℤ) :
    (t.dropVar v).eval (updateEnv ρ v z) = (t.dropVar v).eval ρ := by
  simp [dropVar, eval]

/-- Evaluating `t` at an updated environment splits cleanly around `v`. -/
theorem eval_update (t : LinTerm) (v : ℕ) (ρ : ℕ → ℤ) (z : ℤ) :
    t.eval (updateEnv ρ v z) = t.coeffOf v * z + (t.dropVar v).eval ρ := by
  rw [eval_split_var t v (updateEnv ρ v z), updateEnv_same, eval_dropVar_update]

/-- Adding a constant shifts evaluation. -/
@[simp] theorem eval_addConst (t : LinTerm) (c : ℤ) (ρ : ℕ → ℤ) :
    (t.addConst c).eval ρ = t.eval ρ + c := by
  simp only [addConst, eval]; ring

/-- Negation negates evaluation. -/
@[simp] theorem eval_neg (t : LinTerm) (ρ : ℕ → ℤ) :
    t.neg.eval ρ = -t.eval ρ := by
  simp only [neg, eval, evalCoeffs_negCoeffs]; ring

/-- Scaling multiplies evaluation by `k`. -/
@[simp] theorem eval_scale (k : ℤ) (t : LinTerm) (ρ : ℕ → ℤ) :
    (t.scale k).eval ρ = k * t.eval ρ := by
  simp only [scale, eval, evalCoeffs_scaleCoeffs]; ring

/-- Addition adds evaluations. -/
@[simp] theorem eval_add (t₁ t₂ : LinTerm) (ρ : ℕ → ℤ) :
    (t₁.add t₂).eval ρ = t₁.eval ρ + t₂.eval ρ := by
  simp only [add, eval, evalCoeffs_normalizeCoeffs, evalCoeffs_append]; ring

/-- Subtraction subtracts evaluations. -/
@[simp] theorem eval_sub (t₁ t₂ : LinTerm) (ρ : ℕ → ℤ) :
    (t₁.sub t₂).eval ρ = t₁.eval ρ - t₂.eval ρ := by
  simp only [sub, eval_add, eval_neg]; ring

/-- Substitution matches evaluating in the updated environment. -/
@[simp] theorem eval_substVar (t : LinTerm) (v : ℕ) (s : LinTerm) (ρ : ℕ → ℤ) :
    (t.substVar v s).eval ρ = t.eval (updateEnv ρ v (s.eval ρ)) := by
  rw [substVar, eval_add, eval_scale, eval_update]
  ring

/-- Renaming commutes with evaluation via environment precomposition. -/
@[simp] theorem eval_rename (ren : ℕ → ℕ) (t : LinTerm) (ρ : ℕ → ℤ) :
    (t.rename ren).eval ρ = t.eval (fun v => ρ (ren v)) := by
  simp only [rename, eval, evalCoeffs_normalizeCoeffs]
  congr 1
  induction t.coeffs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp [evalCoeffs, ih]

/-- Evaluation depends only on variables occurring in `t.coeffs`. -/
theorem eval_congr {t : LinTerm} {ρ₁ ρ₂ : ℕ → ℤ} (h : ∀ p ∈ t.coeffs, ρ₁ p.1 = ρ₂ p.1) :
    t.eval ρ₁ = t.eval ρ₂ := by
  simp only [eval, evalCoeffs_congr h]

/-- Every variable in `t.coeffs` is strictly below `t.varBound`. -/
theorem lt_varBound {t : LinTerm} {p : ℕ × ℤ} (hp : p ∈ t.coeffs) : p.1 < t.varBound := by
  suffices ∀ (cs : List (ℕ × ℤ)) (acc : ℕ),
      (∀ q ∈ cs, q.1 < cs.foldl (fun a r => max a (r.1 + 1)) acc) ∧
      acc ≤ cs.foldl (fun a r => max a (r.1 + 1)) acc from
    (this t.coeffs 0).1 p hp
  intro cs
  induction cs with
  | nil => intro acc; exact ⟨fun _ h => by simp at h, Nat.le_refl acc⟩
  | cons r rest ih =>
    intro acc
    have hstep := ih (max acc (r.1 + 1))
    constructor
    · intro q hq
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_trans (Nat.le_max_right acc _) hstep.2)
      · exact hstep.1 q hq'
    · simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left acc _) hstep.2

/-- Magnitude bound on `t.eval ρ` when `|t.const| ≤ K`, every variable coeff `≤ C`,
`t.coeffs.length ≤ V`, and every variable `|ρ i| ≤ R`. -/
theorem eval_natAbs_le (t : LinTerm) (ρ : ℕ → ℤ) {K C V R : ℕ}
    (hK : t.const.natAbs ≤ K) (hC : ∀ p ∈ t.coeffs, p.2.natAbs ≤ C)
    (hV : t.coeffs.length ≤ V) (hR : ∀ p ∈ t.coeffs, (ρ p.1).natAbs ≤ R) :
    (t.eval ρ).natAbs ≤ K + V * C * R := by
  have h1 := Int.natAbs_add_le t.const (evalCoeffs t.coeffs ρ)
  have h2 := evalCoeffs_natAbs_le t.coeffs ρ hC hR
  have h3 : t.coeffs.length * C * R ≤ V * C * R :=
    Nat.mul_le_mul_right R (Nat.mul_le_mul_right C hV)
  exact Nat.le_trans h1 (Nat.add_le_add hK (Nat.le_trans h2 h3))

end LinTerm

/-! ## Section 3: Linear Atoms, Full Presburger Formulas, and Prenex NNF -/

/-- Atomic Presburger predicates: strict inequality `t < 0`, divisibility `d ∣ t`, and
negated divisibility `¬(d ∣ t)`. -/
inductive LinAtom where
  -- Strict inequality `t.eval ρ < 0`.
  | ltZero (t : LinTerm)
  -- Divisibility `(d : ℤ) ∣ t.eval ρ`.
  | dvd (d : ℕ) (t : LinTerm)
  -- Negated divisibility `¬((d : ℤ) ∣ t.eval ρ)`.
  | ndvd (d : ℕ) (t : LinTerm)
  deriving DecidableEq, Repr

namespace LinAtom

/-- Propositional semantics of a linear atom under assignment `ρ : ℕ → ℤ`. -/
def eval : LinAtom → (ℕ → ℤ) → Prop
  | ltZero t, ρ => t.eval ρ < 0
  | dvd d t, ρ => (d : ℤ) ∣ t.eval ρ
  | ndvd d t, ρ => ¬((d : ℤ) ∣ t.eval ρ)

/-- Decidable Boolean semantics of a linear atom under `ρ : ℕ → ℤ`. -/
def evalBool : LinAtom → (ℕ → ℤ) → Bool
  | ltZero t, ρ => decide (t.eval ρ < 0)
  | dvd d t, ρ => decide ((d : ℤ) ∣ t.eval ρ)
  | ndvd d t, ρ => !decide ((d : ℤ) ∣ t.eval ρ)

/-- `evalBool` agrees exactly with `eval`. -/
@[simp] theorem evalBool_eq_true_iff (a : LinAtom) (ρ : ℕ → ℤ) :
    a.evalBool ρ = true ↔ a.eval ρ := by
  cases a with
  | ltZero t => simp [evalBool, eval]
  | dvd d t => simp [evalBool, eval]
  | ndvd d t => simp [evalBool, eval]

/-- Underlying linear term of an atom. -/
def term : LinAtom → LinTerm
  | ltZero t => t
  | dvd _ t => t
  | ndvd _ t => t

/-- Positive-modulus well-formedness: every `dvd` and `ndvd` atom has modulus `d ≥ 1`. -/
def PosMod : LinAtom → Prop
  | ltZero _ => True
  | dvd d _ => 1 ≤ d
  | ndvd d _ => 1 ≤ d

/-- Negation of a linear atom (preserving `PosMod`). -/
def neg : LinAtom → LinAtom
  | ltZero t => ltZero (t.neg.addConst (-1))
  | dvd d t => ndvd d t
  | ndvd d t => dvd d t

/-- `neg` computes exact logical negation over `ℤ`. -/
@[simp] theorem eval_neg (a : LinAtom) (ρ : ℕ → ℤ) :
    a.neg.eval ρ ↔ ¬a.eval ρ := by
  cases a with
  | ltZero t =>
    simp only [neg, eval, LinTerm.eval_addConst, LinTerm.eval_neg]
    omega
  | dvd d t => simp [neg, eval]
  | ndvd d t => simp [neg, eval]

/-- `neg` preserves `PosMod`. -/
theorem posMod_neg {a : LinAtom} (h : a.PosMod) : a.neg.PosMod := by
  cases a <;> exact h

/-- Rename variables inside an atom and canonicalize its term. -/
def rename (ren : ℕ → ℕ) : LinAtom → LinAtom
  | ltZero t => ltZero (t.rename ren)
  | dvd d t => dvd d (t.rename ren)
  | ndvd d t => ndvd d (t.rename ren)

/-- Renaming an atom commutes with evaluation. -/
@[simp] theorem eval_rename (ren : ℕ → ℕ) (a : LinAtom) (ρ : ℕ → ℤ) :
    (a.rename ren).eval ρ ↔ a.eval (fun v => ρ (ren v)) := by
  cases a <;> simp [rename, eval]

/-- Strict upper bound on variable indices occurring in an atom. -/
def varBound (a : LinAtom) : ℕ := a.term.varBound

/-- Bit-encoding size of an atom. -/
def bitSize : LinAtom → ℕ
  | ltZero t => 1 + t.bitSize
  | dvd d t => 1 + (Nat.log2 d + 1) + t.bitSize
  | ndvd d t => 1 + (Nat.log2 d + 1) + t.bitSize

/-- Atom evaluation depends only on variables occurring in its term. -/
theorem eval_congr {a : LinAtom} {ρ₁ ρ₂ : ℕ → ℤ}
    (h : ∀ p ∈ a.term.coeffs, ρ₁ p.1 = ρ₂ p.1) :
    a.eval ρ₁ ↔ a.eval ρ₂ := by
  cases a with
  | ltZero t => dsimp only [term] at h; rw [eval, eval, LinTerm.eval_congr h]
  | dvd d t => dsimp only [term] at h; rw [eval, eval, LinTerm.eval_congr h]
  | ndvd d t => dsimp only [term] at h; rw [eval, eval, LinTerm.eval_congr h]

end LinAtom

/-- Arbitrary first-order Presburger formula over `ℤ`. -/
inductive PresForm where
  -- Logical truth `⊤`.
  | top
  -- Logical falsehood `⊥`.
  | bot
  -- Atomic linear inequality or divisibility predicate.
  | atom (a : LinAtom)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : PresForm)
  -- Disjunction `φ ∨ ψ`.
  | or (φ ψ : PresForm)
  -- Negation `¬φ`.
  | neg (φ : PresForm)
  -- Existential quantification `∃ x_v ∈ ℤ, φ`.
  | ex (v : ℕ) (φ : PresForm)
  -- Universal quantification `∀ x_v ∈ ℤ, φ`.
  | all (v : ℕ) (φ : PresForm)
  deriving DecidableEq, Repr

namespace PresForm

/-- First-order semantics of `PresForm` over `ℤ`. -/
def eval : PresForm → (ℕ → ℤ) → Prop
  | top, _ => True
  | bot, _ => False
  | atom a, ρ => a.eval ρ
  | and φ ψ, ρ => φ.eval ρ ∧ ψ.eval ρ
  | or φ ψ, ρ => φ.eval ρ ∨ ψ.eval ρ
  | neg φ, ρ => ¬φ.eval ρ
  | ex v φ, ρ => ∃ z : ℤ, φ.eval (updateEnv ρ v z)
  | all v φ, ρ => ∀ z : ℤ, φ.eval (updateEnv ρ v z)

/-- Strict inequality `t₁ < t₂`. -/
def lt (t₁ t₂ : LinTerm) : PresForm :=
  .atom (.ltZero (t₁.sub t₂))

/-- Non-strict inequality `t₁ ≤ t₂` (`t₁ - t₂ - 1 < 0`). -/
def le (t₁ t₂ : LinTerm) : PresForm :=
  .atom (.ltZero ((t₁.sub t₂).addConst (-1)))

/-- Equality `t₁ = t₂` encoded as `t₁ ≤ t₂ ∧ t₂ ≤ t₁`. -/
def eq (t₁ t₂ : LinTerm) : PresForm :=
  .and (le t₁ t₂) (le t₂ t₁)

/-- Disequality `t₁ ≠ t₂` encoded as `t₁ < t₂ ∨ t₂ < t₁`. -/
def ne (t₁ t₂ : LinTerm) : PresForm :=
  .or (lt t₁ t₂) (lt t₂ t₁)

/-- Implication `φ → ψ` encoded as `¬φ ∨ ψ`. -/
def imp (φ ψ : PresForm) : PresForm :=
  .or (.neg φ) ψ

/-- Biconditional `φ ↔ ψ`. -/
def iff (φ ψ : PresForm) : PresForm :=
  .and (imp φ ψ) (imp ψ φ)

/-- Semantics of `PresForm.lt`. -/
@[simp] theorem eval_lt (t₁ t₂ : LinTerm) (ρ : ℕ → ℤ) :
    (lt t₁ t₂).eval ρ ↔ t₁.eval ρ < t₂.eval ρ := by
  simp only [lt, eval, LinAtom.eval, LinTerm.eval_sub]; omega

/-- Semantics of `PresForm.le`. -/
@[simp] theorem eval_le (t₁ t₂ : LinTerm) (ρ : ℕ → ℤ) :
    (le t₁ t₂).eval ρ ↔ t₁.eval ρ ≤ t₂.eval ρ := by
  simp only [le, eval, LinAtom.eval, LinTerm.eval_addConst, LinTerm.eval_sub]; omega

/-- Semantics of `PresForm.eq`. -/
@[simp] theorem eval_eq (t₁ t₂ : LinTerm) (ρ : ℕ → ℤ) :
    (eq t₁ t₂).eval ρ ↔ t₁.eval ρ = t₂.eval ρ := by
  simp only [eq, eval, eval_le]; omega

/-- Semantics of `PresForm.ne`. -/
@[simp] theorem eval_ne (t₁ t₂ : LinTerm) (ρ : ℕ → ℤ) :
    (ne t₁ t₂).eval ρ ↔ t₁.eval ρ ≠ t₂.eval ρ := by
  simp only [ne, eval, eval_lt]; omega

/-- Semantics of `PresForm.imp`. -/
@[simp] theorem eval_imp (φ ψ : PresForm) (ρ : ℕ → ℤ) :
    (imp φ ψ).eval ρ ↔ (φ.eval ρ → ψ.eval ρ) := by
  simp only [imp, eval]; tauto

/-- Semantics of `PresForm.iff`. -/
@[simp] theorem eval_iff (φ ψ : PresForm) (ρ : ℕ → ℤ) :
    (iff φ ψ).eval ρ ↔ (φ.eval ρ ↔ ψ.eval ρ) := by
  simp only [iff, eval, eval_imp]; tauto

/-- Strict upper bound on all free and bound variable indices in `φ`. -/
def varBound : PresForm → ℕ
  | top => 0
  | bot => 0
  | atom a => a.varBound
  | and φ ψ => max φ.varBound ψ.varBound
  | or φ ψ => max φ.varBound ψ.varBound
  | neg φ => φ.varBound
  | ex v φ => max (v + 1) φ.varBound
  | all v φ => max (v + 1) φ.varBound

/-- Number of quantifiers in `φ`. -/
def qCount : PresForm → ℕ
  | top => 0
  | bot => 0
  | atom _ => 0
  | and φ ψ => φ.qCount + ψ.qCount
  | or φ ψ => φ.qCount + ψ.qCount
  | neg φ => φ.qCount
  | ex _ φ => 1 + φ.qCount
  | all _ φ => 1 + φ.qCount

/-- Bit-encoding size of `φ` (AST nodes plus binary lengths of constants, coefficients, and
divisibility moduli). -/
def bitSize : PresForm → ℕ
  | top => 1
  | bot => 1
  | atom a => 1 + a.bitSize
  | and φ ψ => 1 + φ.bitSize + ψ.bitSize
  | or φ ψ => 1 + φ.bitSize + ψ.bitSize
  | neg φ => 1 + φ.bitSize
  | ex _ φ => 1 + φ.bitSize
  | all _ φ => 1 + φ.bitSize

/-- Every formula has positive `bitSize`. -/
theorem bitSize_pos (φ : PresForm) : 1 ≤ φ.bitSize := by
  cases φ <;> simp [bitSize] <;> omega

/-- Quantifier count is bounded by `bitSize`. -/
theorem qCount_le_bitSize (φ : PresForm) : φ.qCount ≤ φ.bitSize := by
  induction φ <;> simp [qCount, bitSize] <;> omega

/-- Evaluation depends only on variables strictly below `φ.varBound`. -/
theorem eval_congr_lt {φ : PresForm} {ρ₁ ρ₂ : ℕ → ℤ}
    (h : ∀ u < φ.varBound, ρ₁ u = ρ₂ u) :
    φ.eval ρ₁ ↔ φ.eval ρ₂ := by
  induction φ generalizing ρ₁ ρ₂ with
  | top => rfl
  | bot => rfl
  | atom a =>
    apply LinAtom.eval_congr
    intro p hp
    exact h p.1 (LinTerm.lt_varBound hp)
  | and φ ψ ih₁ ih₂ =>
    simp only [eval]
    exact and_congr
      (ih₁ fun u hu => h u (Nat.lt_of_lt_of_le hu (Nat.le_max_left _ _)))
      (ih₂ fun u hu => h u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _)))
  | or φ ψ ih₁ ih₂ =>
    simp only [eval]
    exact or_congr
      (ih₁ fun u hu => h u (Nat.lt_of_lt_of_le hu (Nat.le_max_left _ _)))
      (ih₂ fun u hu => h u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _)))
  | neg φ ih =>
    simp only [eval]
    exact not_congr (ih h)
  | ex v φ ih =>
    simp only [eval]
    apply exists_congr
    intro z
    apply ih
    intro u hu
    by_cases huv : u = v
    · subst huv; simp
    · simp only [updateEnv_other _ huv]
      exact h u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _))
  | all v φ ih =>
    simp only [eval]
    apply forall_congr'
    intro z
    apply ih
    intro u hu
    by_cases huv : u = v
    · subst huv; simp
    · simp only [updateEnv_other _ huv]
      exact h u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _))

end PresForm

/-! ## Section 4: Quantifier-Free NNF and Prenex Normal Form -/

/-- Quantifier-free negation-normal-form Presburger formula (positive Boolean combinations of
`LinAtom`s). -/
inductive QFForm where
  -- Logical truth `⊤`.
  | top
  -- Logical falsehood `⊥`.
  | bot
  -- Atomic predicate (`ltZero`, `dvd`, or `ndvd`).
  | atom (a : LinAtom)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : QFForm)
  -- Disjunction `φ ∨ ψ`.
  | or (φ ψ : QFForm)
  deriving DecidableEq, Repr

namespace QFForm

/-- Propositional semantics of `QFForm` over `ℤ`. -/
def eval : QFForm → (ℕ → ℤ) → Prop
  | top, _ => True
  | bot, _ => False
  | atom a, ρ => a.eval ρ
  | and φ ψ, ρ => φ.eval ρ ∧ ψ.eval ρ
  | or φ ψ, ρ => φ.eval ρ ∨ ψ.eval ρ

/-- Computable Boolean evaluator of `QFForm` over `ℤ`. -/
def evalBool : QFForm → (ℕ → ℤ) → Bool
  | top, _ => true
  | bot, _ => false
  | atom a, ρ => a.evalBool ρ
  | and φ ψ, ρ => φ.evalBool ρ && ψ.evalBool ρ
  | or φ ψ, ρ => φ.evalBool ρ || ψ.evalBool ρ

/-- `evalBool` matches `eval` exactly. -/
@[simp] theorem evalBool_eq_true_iff (φ : QFForm) (ρ : ℕ → ℤ) :
    φ.evalBool ρ = true ↔ φ.eval ρ := by
  induction φ with
  | top => simp [evalBool, eval]
  | bot => simp [evalBool, eval]
  | atom a => exact a.evalBool_eq_true_iff ρ
  | and φ ψ ih₁ ih₂ => simp [evalBool, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [evalBool, eval, ih₁, ih₂]

/-- All divisibility moduli appearing in `φ` are at least `1`. -/
def PosMod : QFForm → Prop
  | top => True
  | bot => True
  | atom a => a.PosMod
  | and φ ψ => φ.PosMod ∧ ψ.PosMod
  | or φ ψ => φ.PosMod ∧ ψ.PosMod

/-- Every atom in `φ` has a canonical sorted nonzero coefficient list. -/
def Canonical : QFForm → Prop
  | top => True
  | bot => True
  | atom a => CanonicalCoeffs a.term.coeffs
  | and φ ψ => φ.Canonical ∧ ψ.Canonical
  | or φ ψ => φ.Canonical ∧ ψ.Canonical

/-- Every variable occurring in `φ` satisfies predicate `P`. -/
def AllVars (P : ℕ → Prop) : QFForm → Prop
  | top => True
  | bot => True
  | atom a => ∀ p ∈ a.term.coeffs, P p.1
  | and φ ψ => φ.AllVars P ∧ ψ.AllVars P
  | or φ ψ => φ.AllVars P ∧ ψ.AllVars P

/-- Weakening `AllVars` along an implication on variable predicates. -/
theorem allVars_mono {P Q : ℕ → Prop} (h : ∀ v, P v → Q v) {φ : QFForm} (hφ : φ.AllVars P) :
    φ.AllVars Q := by
  induction φ with
  | top => trivial
  | bot => trivial
  | atom a => intro p hp; exact h p.1 (hφ p hp)
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

/-- Evaluation of `QFForm` depends only on variables satisfying `AllVars`. -/
theorem eval_congr_allVars {P : ℕ → Prop} {φ : QFForm} (hφ : φ.AllVars P)
    {ρ₁ ρ₂ : ℕ → ℤ} (h : ∀ u, P u → ρ₁ u = ρ₂ u) :
    φ.eval ρ₁ ↔ φ.eval ρ₂ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a => exact LinAtom.eval_congr fun p hp => h p.1 (hφ p hp)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hφ.1) (ih₂ hφ.2)

/-- Updating a variable absent from `φ` leaves `φ.eval` unchanged. -/
theorem eval_update_of_not_var {φ : QFForm} {v : ℕ} (hv : φ.AllVars (· ≠ v))
    (ρ : ℕ → ℤ) (z : ℤ) :
    φ.eval (updateEnv ρ v z) ↔ φ.eval ρ :=
  eval_congr_allVars hv fun _ hu => updateEnv_other ρ hu z

/-- De Morgan negation on `QFForm`, keeping NNF and `PosMod` intact. -/
def neg : QFForm → QFForm
  | top => bot
  | bot => top
  | atom a => atom a.neg
  | and φ ψ => or φ.neg ψ.neg
  | or φ ψ => and φ.neg ψ.neg

/-- `QFForm.neg` computes exact logical negation. -/
@[simp] theorem eval_neg (φ : QFForm) (ρ : ℕ → ℤ) :
    φ.neg.eval ρ ↔ ¬φ.eval ρ := by
  induction φ with
  | top => simp [neg, eval]
  | bot => simp [neg, eval]
  | atom a => exact a.eval_neg ρ
  | and φ ψ ih₁ ih₂ => simp only [neg, eval, ih₁, ih₂]; tauto
  | or φ ψ ih₁ ih₂ => simp only [neg, eval, ih₁, ih₂]; tauto

/-- `QFForm.neg` preserves `PosMod`. -/
theorem posMod_neg {φ : QFForm} (h : φ.PosMod) : φ.neg.PosMod := by
  induction φ with
  | top => trivial
  | bot => trivial
  | atom a => exact LinAtom.posMod_neg h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `QFForm.neg` preserves `Canonical`. -/
theorem canonical_neg {φ : QFForm} (h : φ.Canonical) : φ.neg.Canonical := by
  induction φ with
  | top => trivial
  | bot => trivial
  | atom a =>
    cases a with
    | ltZero t => exact canonical_negCoeffs h
    | dvd d t => exact h
    | ndvd d t => exact h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `QFForm.neg` preserves `AllVars`. -/
theorem allVars_neg {P : ℕ → Prop} {φ : QFForm} (h : φ.AllVars P) : φ.neg.AllVars P := by
  induction φ with
  | top => trivial
  | bot => trivial
  | atom a =>
    cases a with
    | ltZero t =>
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact h q hq
    | dvd d t => exact h
    | ndvd d t => exact h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Number of atomic occurrences in `φ`. -/
def atomCount : QFForm → ℕ
  | top => 0
  | bot => 0
  | atom _ => 1
  | and φ ψ => φ.atomCount + ψ.atomCount
  | or φ ψ => φ.atomCount + ψ.atomCount

/-- List of all atoms occurring in `φ`. -/
def atoms : QFForm → List LinAtom
  | top => []
  | bot => []
  | atom a => [a]
  | and φ ψ => φ.atoms ++ ψ.atoms
  | or φ ψ => φ.atoms ++ ψ.atoms

/-- Length of `atoms` equals `atomCount`. -/
@[simp] theorem length_atoms (φ : QFForm) : φ.atoms.length = φ.atomCount := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ => rfl
  | and φ ψ ih₁ ih₂ => simp [atoms, atomCount, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [atoms, atomCount, ih₁, ih₂]

/-- Map every atom in a `QFForm` through `f : LinAtom → QFForm`. -/
def bindAtoms (f : LinAtom → QFForm) : QFForm → QFForm
  | top => top
  | bot => bot
  | atom a => f a
  | and φ ψ => and (φ.bindAtoms f) (ψ.bindAtoms f)
  | or φ ψ => or (φ.bindAtoms f) (ψ.bindAtoms f)

/-- Monotonicity for `bindAtoms`. -/
theorem eval_bindAtoms_of_imp {f : LinAtom → QFForm} {φ : QFForm} {ρ₁ ρ₂ : ℕ → ℤ}
    (h : ∀ a ∈ φ.atoms, a.eval ρ₁ → (f a).eval ρ₂) :
    φ.eval ρ₁ → (φ.bindAtoms f).eval ρ₂ := by
  induction φ with
  | top => intro _; trivial
  | bot => intro hb; exact hb
  | atom a => exact h a (List.mem_singleton_self a)
  | and φ ψ ih₁ ih₂ =>
    rintro ⟨h₁, h₂⟩
    exact ⟨ih₁ (fun a ha => h a (List.mem_append_left _ ha)) h₁,
      ih₂ (fun a ha => h a (List.mem_append_right _ ha)) h₂⟩
  | or φ ψ ih₁ ih₂ =>
    rintro (h₁ | h₂)
    · exact Or.inl (ih₁ (fun a ha => h a (List.mem_append_left _ ha)) h₁)
    · exact Or.inr (ih₂ (fun a ha => h a (List.mem_append_right _ ha)) h₂)

/-- Exact equivalence for `bindAtoms` when every atom is mapped to an equivalent formula. -/
theorem eval_bindAtoms_iff {f : LinAtom → QFForm} {φ : QFForm} {ρ₁ ρ₂ : ℕ → ℤ}
    (h : ∀ a ∈ φ.atoms, a.eval ρ₁ ↔ (f a).eval ρ₂) :
    φ.eval ρ₁ ↔ (φ.bindAtoms f).eval ρ₂ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a => exact h a (List.mem_singleton_self a)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr
      (ih₁ fun a ha => h a (List.mem_append_left _ ha))
      (ih₂ fun a ha => h a (List.mem_append_right _ ha))
  | or φ ψ ih₁ ih₂ =>
    exact or_congr
      (ih₁ fun a ha => h a (List.mem_append_left _ ha))
      (ih₂ fun a ha => h a (List.mem_append_right _ ha))

/-- Every atom in `φ.bindAtoms f` comes from `f a` for some `a ∈ φ.atoms`. -/
theorem mem_atoms_bindAtoms {f : LinAtom → QFForm} {φ : QFForm} {b : LinAtom}
    (hb : b ∈ (φ.bindAtoms f).atoms) : ∃ a ∈ φ.atoms, b ∈ (f a).atoms := by
  induction φ with
  | top => simp [bindAtoms, atoms] at hb
  | bot => simp [bindAtoms, atoms] at hb
  | atom a => exact ⟨a, List.mem_singleton_self a, hb⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [bindAtoms, atoms, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · obtain ⟨a, ha, hba⟩ := ih₁ hb; exact ⟨a, Or.inl ha, hba⟩
    · obtain ⟨a, ha, hba⟩ := ih₂ hb; exact ⟨a, Or.inr ha, hba⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [bindAtoms, atoms, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · obtain ⟨a, ha, hba⟩ := ih₁ hb; exact ⟨a, Or.inl ha, hba⟩
    · obtain ⟨a, ha, hba⟩ := ih₂ hb; exact ⟨a, Or.inr ha, hba⟩

/-- `PosMod` holds iff every atom in `φ.atoms` has `PosMod`. -/
theorem posMod_iff_forall_atoms (φ : QFForm) :
    φ.PosMod ↔ ∀ a ∈ φ.atoms, a.PosMod := by
  induction φ with
  | top => simp [PosMod, atoms]
  | bot => simp [PosMod, atoms]
  | atom a => simp [PosMod, atoms]
  | and φ ψ ih₁ ih₂ =>
    simp only [PosMod, atoms, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ a (ha | ha); exact h₁ a ha; exact h₂ a ha
    · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [PosMod, atoms, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ a (ha | ha); exact h₁ a ha; exact h₂ a ha
    · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩

/-- `Canonical` holds iff every atom in `φ.atoms` has canonical coefficients. -/
theorem canonical_iff_forall_atoms (φ : QFForm) :
    φ.Canonical ↔ ∀ a ∈ φ.atoms, CanonicalCoeffs a.term.coeffs := by
  induction φ with
  | top => simp [Canonical, atoms]
  | bot => simp [Canonical, atoms]
  | atom a => simp [Canonical, atoms]
  | and φ ψ ih₁ ih₂ =>
    simp only [Canonical, atoms, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ a (ha | ha); exact h₁ a ha; exact h₂ a ha
    · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [Canonical, atoms, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ a (ha | ha); exact h₁ a ha; exact h₂ a ha
    · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩

/-- `AllVars P` holds iff every atom in `φ.atoms` has all variables satisfying `P`. -/
theorem allVars_iff_forall_atoms (P : ℕ → Prop) (φ : QFForm) :
    φ.AllVars P ↔ ∀ a ∈ φ.atoms, ∀ p ∈ a.term.coeffs, P p.1 := by
  induction φ with
  | top => simp [AllVars, atoms]
  | bot => simp [AllVars, atoms]
  | atom a => simp [AllVars, atoms]
  | and φ ψ ih₁ ih₂ =>
    simp only [AllVars, atoms, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ a (ha | ha); exact h₁ a ha; exact h₂ a ha
    · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [AllVars, atoms, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ a (ha | ha); exact h₁ a ha; exact h₂ a ha
    · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩

end QFForm

/-- Single quantifier in a prenex prefix. -/
inductive Quant where
  -- Existential quantifier `∃ x_v`.
  | ex (v : ℕ)
  -- Universal quantifier `∀ x_v`.
  | all (v : ℕ)
  deriving DecidableEq, Repr

namespace Quant

/-- Variable bound by a quantifier. -/
def var : Quant → ℕ
  | ex v => v
  | all v => v

/-- Polarity of a quantifier: `true` for existential, `false` for universal. -/
def isEx : Quant → Bool
  | ex _ => true
  | all _ => false

end Quant

/-- Prenex negation-normal-form Presburger formula: quantifier prefix plus quantifier-free matrix. -/
structure PrenexForm where
  -- Outer-to-inner quantifier prefix.
  quants : List Quant
  -- Quantifier-free NNF matrix.
  matrix : QFForm
  deriving DecidableEq, Repr

namespace PrenexForm

/-- Evaluate a quantifier prefix around a predicate `P : (ℕ → ℤ) → Prop`. -/
def evalPrefix : List Quant → ((ℕ → ℤ) → Prop) → (ℕ → ℤ) → Prop
  | [], P, ρ => P ρ
  | .ex v :: qs, P, ρ => ∃ z : ℤ, evalPrefix qs P (updateEnv ρ v z)
  | .all v :: qs, P, ρ => ∀ z : ℤ, evalPrefix qs P (updateEnv ρ v z)

/-- Semantics of a prenex Presburger formula over `ℤ`. -/
def eval (pf : PrenexForm) (ρ : ℕ → ℤ) : Prop :=
  evalPrefix pf.quants pf.matrix.eval ρ

/-- Evaluating concatenated quantifier prefixes nests their evaluations. -/
theorem evalPrefix_append (qs₁ qs₂ : List Quant) (P : (ℕ → ℤ) → Prop) (ρ : ℕ → ℤ) :
    evalPrefix (qs₁ ++ qs₂) P ρ ↔ evalPrefix qs₁ (evalPrefix qs₂ P) ρ := by
  induction qs₁ generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | ex v => exact exists_congr fun z => ih (updateEnv ρ v z)
    | all v => exact forall_congr' fun z => ih (updateEnv ρ v z)

/-- Equivalent body predicates give equivalent prefix evaluations. -/
theorem evalPrefix_congr {qs : List Quant} {P Q : (ℕ → ℤ) → Prop}
    (h : ∀ ρ, P ρ ↔ Q ρ) (ρ : ℕ → ℤ) :
    evalPrefix qs P ρ ↔ evalPrefix qs Q ρ := by
  induction qs generalizing ρ with
  | nil => exact h ρ
  | cons q qs ih =>
    cases q with
    | ex v => exact exists_congr fun z => ih (updateEnv ρ v z)
    | all v => exact forall_congr' fun z => ih (updateEnv ρ v z)

/-- Pulling a quantifier prefix past an invariant left conjunct. -/
theorem evalPrefix_and_left (qs : List Quant) {A : (ℕ → ℤ) → Prop} {B : (ℕ → ℤ) → Prop}
    (hA : ∀ q ∈ qs, ∀ ρ z, A (updateEnv ρ q.var z) ↔ A ρ) (ρ : ℕ → ℤ) :
    evalPrefix qs (fun σ => A σ ∧ B σ) ρ ↔ A ρ ∧ evalPrefix qs B ρ := by
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    have hq := hA q (List.mem_cons_self ..)
    have hrest : ∀ q' ∈ qs, ∀ σ z, A (updateEnv σ q'.var z) ↔ A σ :=
      fun q' hq' => hA q' (List.mem_cons_of_mem _ hq')
    cases q with
    | ex v =>
      simp only [evalPrefix]
      calc (∃ z : ℤ, evalPrefix qs (fun σ => A σ ∧ B σ) (updateEnv ρ v z))
          ↔ ∃ z : ℤ, A (updateEnv ρ v z) ∧ evalPrefix qs B (updateEnv ρ v z) :=
            exists_congr fun z => ih hrest (updateEnv ρ v z)
        _ ↔ ∃ z : ℤ, A ρ ∧ evalPrefix qs B (updateEnv ρ v z) :=
            exists_congr fun z => and_congr_left' (hq ρ z)
        _ ↔ A ρ ∧ ∃ z : ℤ, evalPrefix qs B (updateEnv ρ v z) :=
            ⟨fun ⟨z, ha, hb⟩ => ⟨ha, z, hb⟩, fun ⟨ha, z, hb⟩ => ⟨z, ha, hb⟩⟩
    | all v =>
      simp only [evalPrefix]
      calc (∀ z : ℤ, evalPrefix qs (fun σ => A σ ∧ B σ) (updateEnv ρ v z))
          ↔ ∀ z : ℤ, A (updateEnv ρ v z) ∧ evalPrefix qs B (updateEnv ρ v z) :=
            forall_congr' fun z => ih hrest (updateEnv ρ v z)
        _ ↔ ∀ z : ℤ, A ρ ∧ evalPrefix qs B (updateEnv ρ v z) :=
            forall_congr' fun z => and_congr_left' (hq ρ z)
        _ ↔ A ρ ∧ ∀ z : ℤ, evalPrefix qs B (updateEnv ρ v z) :=
            ⟨fun h => ⟨(h 0).1, fun z => (h z).2⟩, fun ⟨ha, hb⟩ z => ⟨ha, hb z⟩⟩

/-- Pulling a quantifier prefix past an invariant right conjunct. -/
theorem evalPrefix_and_right (qs : List Quant) {A : (ℕ → ℤ) → Prop} {B : (ℕ → ℤ) → Prop}
    (hB : ∀ q ∈ qs, ∀ ρ z, B (updateEnv ρ q.var z) ↔ B ρ) (ρ : ℕ → ℤ) :
    evalPrefix qs (fun σ => A σ ∧ B σ) ρ ↔ evalPrefix qs A ρ ∧ B ρ := by
  calc evalPrefix qs (fun σ => A σ ∧ B σ) ρ
      ↔ evalPrefix qs (fun σ => B σ ∧ A σ) ρ :=
        evalPrefix_congr (fun _ => and_comm) ρ
    _ ↔ B ρ ∧ evalPrefix qs A ρ := evalPrefix_and_left qs hB ρ
    _ ↔ evalPrefix qs A ρ ∧ B ρ := and_comm

/-- Pulling a quantifier prefix past an invariant left disjunct. -/
theorem evalPrefix_or_left (qs : List Quant) {A : (ℕ → ℤ) → Prop} {B : (ℕ → ℤ) → Prop}
    (hA : ∀ q ∈ qs, ∀ ρ z, A (updateEnv ρ q.var z) ↔ A ρ) (ρ : ℕ → ℤ) :
    evalPrefix qs (fun σ => A σ ∨ B σ) ρ ↔ A ρ ∨ evalPrefix qs B ρ := by
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    have hq := hA q (List.mem_cons_self ..)
    have hrest : ∀ q' ∈ qs, ∀ σ z, A (updateEnv σ q'.var z) ↔ A σ :=
      fun q' hq' => hA q' (List.mem_cons_of_mem _ hq')
    cases q with
    | ex v =>
      simp only [evalPrefix]
      calc (∃ z : ℤ, evalPrefix qs (fun σ => A σ ∨ B σ) (updateEnv ρ v z))
          ↔ ∃ z : ℤ, A (updateEnv ρ v z) ∨ evalPrefix qs B (updateEnv ρ v z) :=
            exists_congr fun z => ih hrest (updateEnv ρ v z)
        _ ↔ ∃ z : ℤ, A ρ ∨ evalPrefix qs B (updateEnv ρ v z) :=
            exists_congr fun z => or_congr_left (hq ρ z)
        _ ↔ A ρ ∨ ∃ z : ℤ, evalPrefix qs B (updateEnv ρ v z) :=
            ⟨fun ⟨z, h⟩ => h.imp id (fun hb => ⟨z, hb⟩),
             fun h => h.elim (fun ha => ⟨0, Or.inl ha⟩) (fun ⟨z, hb⟩ => ⟨z, Or.inr hb⟩)⟩
    | all v =>
      simp only [evalPrefix]
      calc (∀ z : ℤ, evalPrefix qs (fun σ => A σ ∨ B σ) (updateEnv ρ v z))
          ↔ ∀ z : ℤ, A (updateEnv ρ v z) ∨ evalPrefix qs B (updateEnv ρ v z) :=
            forall_congr' fun z => ih hrest (updateEnv ρ v z)
        _ ↔ ∀ z : ℤ, A ρ ∨ evalPrefix qs B (updateEnv ρ v z) :=
            forall_congr' fun z => or_congr_left (hq ρ z)
        _ ↔ A ρ ∨ ∀ z : ℤ, evalPrefix qs B (updateEnv ρ v z) := by
            by_cases ha : A ρ
            · simp [ha]
            · simp [ha]

/-- Pulling a quantifier prefix past an invariant right disjunct. -/
theorem evalPrefix_or_right (qs : List Quant) {A : (ℕ → ℤ) → Prop} {B : (ℕ → ℤ) → Prop}
    (hB : ∀ q ∈ qs, ∀ ρ z, B (updateEnv ρ q.var z) ↔ B ρ) (ρ : ℕ → ℤ) :
    evalPrefix qs (fun σ => A σ ∨ B σ) ρ ↔ evalPrefix qs A ρ ∨ B ρ := by
  calc evalPrefix qs (fun σ => A σ ∨ B σ) ρ
      ↔ evalPrefix qs (fun σ => B σ ∨ A σ) ρ :=
        evalPrefix_congr (fun _ => or_comm) ρ
    _ ↔ B ρ ∨ evalPrefix qs A ρ := evalPrefix_or_left qs hB ρ
    _ ↔ evalPrefix qs A ρ ∨ B ρ := or_comm

/-- Prefix evaluation is invariant under updates to variables absent from the matrix and not
shadowed (in fact, even if shadowed). -/
theorem evalPrefix_update_of_not_var (qs : List Quant) {φ : QFForm} {v : ℕ}
    (hv : φ.AllVars (· ≠ v)) (ρ : ℕ → ℤ) (z : ℤ) :
    evalPrefix qs φ.eval (updateEnv ρ v z) ↔ evalPrefix qs φ.eval ρ := by
  induction qs generalizing ρ with
  | nil => exact QFForm.eval_update_of_not_var hv ρ z
  | cons q qs ih =>
    cases q with
    | ex w =>
      by_cases hvw : v = w
      · subst hvw
        exact exists_congr fun y => by rw [updateEnv_shadow]
      · exact exists_congr fun y => by
          rw [updateEnv_comm ρ hvw z y]
          exact ih (updateEnv ρ w y)
    | all w =>
      by_cases hvw : v = w
      · subst hvw
        exact forall_congr' fun y => by rw [updateEnv_shadow]
      · exact forall_congr' fun y => by
          rw [updateEnv_comm ρ hvw z y]
          exact ih (updateEnv ρ w y)

/-- Number of polarity alternations (`∃ ↔ ∀` switches) in a quantifier prefix. -/
def altCount : List Quant → ℕ
  | [] => 0
  | [_] => 0
  | q₁ :: q₂ :: qs => (if q₁.isEx = q₂.isEx then 0 else 1) + altCount (q₂ :: qs)

/-- Number of contiguous same-polarity quantifier blocks in a prefix. -/
def altBlocks : List Quant → ℕ
  | [] => 0
  | q :: qs => 1 + altCount (q :: qs)

/-- Alternation count is bounded by the number of quantifiers. -/
theorem altCount_le_length : ∀ qs : List Quant, altCount qs ≤ qs.length
  | [] => Nat.le_refl 0
  | [_] => Nat.zero_le 1
  | q₁ :: q₂ :: qs => by
    have ih := altCount_le_length (q₂ :: qs)
    simp only [altCount, List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- Number of alternation blocks is bounded by the number of quantifiers. -/
theorem altBlocks_le_length : ∀ qs : List Quant, altBlocks qs ≤ qs.length
  | [] => Nat.le_refl 0
  | [q] => by simp [altBlocks, altCount]
  | q₁ :: q₂ :: qs => by
    have ih := altBlocks_le_length (q₂ :: qs)
    simp only [altBlocks, altCount, List.length_cons] at ih ⊢
    split_ifs <;> omega

end PrenexForm

/-! ## Section 5: Capture-Avoiding Prenex NNF Compiler (`toPrenexNNF`) -/

/-- Normalize a positive atom into a `PosMod`, canonical `QFForm` (eliminating `d = 0` via
`t = 0 ↔ t - 1 < 0 ∧ -t - 1 < 0`). -/
def normPosAtom : LinAtom → QFForm
  | .ltZero t => .atom (.ltZero t.normalize)
  | .dvd d t =>
    if d = 0 then
      .and (.atom (.ltZero (t.normalize.addConst (-1))))
           (.atom (.ltZero (t.normalize.neg.addConst (-1))))
    else
      .atom (.dvd d t.normalize)
  | .ndvd d t =>
    if d = 0 then
      .or (.atom (.ltZero t.normalize)) (.atom (.ltZero t.normalize.neg))
    else
      .atom (.ndvd d t.normalize)

/-- Normalize a negated atom into a `PosMod`, canonical `QFForm`. -/
def normNegAtom : LinAtom → QFForm
  | .ltZero t => .atom (.ltZero (t.normalize.neg.addConst (-1)))
  | .dvd d t =>
    if d = 0 then
      .or (.atom (.ltZero t.normalize)) (.atom (.ltZero t.normalize.neg))
    else
      .atom (.ndvd d t.normalize)
  | .ndvd d t =>
    if d = 0 then
      .and (.atom (.ltZero (t.normalize.addConst (-1))))
           (.atom (.ltZero (t.normalize.neg.addConst (-1))))
    else
      .atom (.dvd d t.normalize)

/-- `normPosAtom` preserves exact atom semantics. -/
theorem eval_normPosAtom (a : LinAtom) (ρ : ℕ → ℤ) :
    (normPosAtom a).eval ρ ↔ a.eval ρ := by
  cases a with
  | ltZero t => simp [normPosAtom, QFForm.eval, LinAtom.eval]
  | dvd d t =>
    simp only [normPosAtom]
    split_ifs with hd
    · subst hd
      simp only [QFForm.eval, LinAtom.eval, LinTerm.eval_addConst, LinTerm.eval_neg,
        LinTerm.eval_normalize, Nat.cast_zero, zero_dvd_iff]
      omega
    · simp [QFForm.eval, LinAtom.eval]
  | ndvd d t =>
    simp only [normPosAtom]
    split_ifs with hd
    · subst hd
      simp only [QFForm.eval, LinAtom.eval, LinTerm.eval_neg, LinTerm.eval_normalize,
        Nat.cast_zero, zero_dvd_iff]
      omega
    · simp [QFForm.eval, LinAtom.eval]

/-- `normNegAtom` computes exact negated atom semantics. -/
theorem eval_normNegAtom (a : LinAtom) (ρ : ℕ → ℤ) :
    (normNegAtom a).eval ρ ↔ ¬a.eval ρ := by
  cases a with
  | ltZero t =>
    simp only [normNegAtom, QFForm.eval, LinAtom.eval, LinTerm.eval_addConst, LinTerm.eval_neg,
      LinTerm.eval_normalize]
    omega
  | dvd d t =>
    simp only [normNegAtom]
    split_ifs with hd
    · subst hd
      simp only [QFForm.eval, LinAtom.eval, LinTerm.eval_neg, LinTerm.eval_normalize,
        Nat.cast_zero, zero_dvd_iff]
      omega
    · simp [QFForm.eval, LinAtom.eval]
  | ndvd d t =>
    simp only [normNegAtom]
    split_ifs with hd
    · subst hd
      simp only [QFForm.eval, LinAtom.eval, LinTerm.eval_addConst, LinTerm.eval_neg,
        LinTerm.eval_normalize, Nat.cast_zero, zero_dvd_iff, not_not]
      omega
    · simp [QFForm.eval, LinAtom.eval]

/-- `normPosAtom` always satisfies `PosMod` and `Canonical`. -/
theorem posMod_canonical_normPosAtom (a : LinAtom) :
    (normPosAtom a).PosMod ∧ (normPosAtom a).Canonical := by
  cases a with
  | ltZero t => exact ⟨trivial, t.canonical_normalize⟩
  | dvd d t =>
    simp only [normPosAtom]
    split_ifs with hd
    · exact ⟨⟨trivial, trivial⟩, t.canonical_normalize, canonical_negCoeffs t.canonical_normalize⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hd, t.canonical_normalize⟩
  | ndvd d t =>
    simp only [normPosAtom]
    split_ifs with hd
    · exact ⟨⟨trivial, trivial⟩, t.canonical_normalize, canonical_negCoeffs t.canonical_normalize⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hd, t.canonical_normalize⟩

/-- `normNegAtom` always satisfies `PosMod` and `Canonical`. -/
theorem posMod_canonical_normNegAtom (a : LinAtom) :
    (normNegAtom a).PosMod ∧ (normNegAtom a).Canonical := by
  cases a with
  | ltZero t => exact ⟨trivial, canonical_negCoeffs t.canonical_normalize⟩
  | dvd d t =>
    simp only [normNegAtom]
    split_ifs with hd
    · exact ⟨⟨trivial, trivial⟩, t.canonical_normalize, canonical_negCoeffs t.canonical_normalize⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hd, t.canonical_normalize⟩
  | ndvd d t =>
    simp only [normNegAtom]
    split_ifs with hd
    · exact ⟨⟨trivial, trivial⟩, t.canonical_normalize, canonical_negCoeffs t.canonical_normalize⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hd, t.canonical_normalize⟩

/-- `normPosAtom` preserves any variable predicate `AllVars P` from the input atom. -/
theorem allVars_normPosAtom {P : ℕ → Prop} {a : LinAtom}
    (h : ∀ p ∈ a.term.coeffs, P p.1) : (normPosAtom a).AllVars P := by
  have hnorm : ∀ p ∈ a.term.normalize.coeffs, P p.1 := fun p hp => by
    obtain ⟨q, hq, heq⟩ := mem_normalizeCoeffs_var hp
    rw [heq]; exact h q hq
  have hneg : ∀ p ∈ a.term.normalize.neg.coeffs, P p.1 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hnorm q hq
  cases a with
  | ltZero t => exact hnorm
  | dvd d t =>
    simp only [normPosAtom]
    split_ifs
    · exact ⟨hnorm, hneg⟩
    · exact hnorm
  | ndvd d t =>
    simp only [normPosAtom]
    split_ifs
    · exact ⟨hnorm, hneg⟩
    · exact hnorm

/-- `normNegAtom` preserves any variable predicate `AllVars P` from the input atom. -/
theorem allVars_normNegAtom {P : ℕ → Prop} {a : LinAtom}
    (h : ∀ p ∈ a.term.coeffs, P p.1) : (normNegAtom a).AllVars P := by
  have hnorm : ∀ p ∈ a.term.normalize.coeffs, P p.1 := fun p hp => by
    obtain ⟨q, hq, heq⟩ := mem_normalizeCoeffs_var hp
    rw [heq]; exact h q hq
  have hneg : ∀ p ∈ a.term.normalize.neg.coeffs, P p.1 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hnorm q hq
  cases a with
  | ltZero t => exact hneg
  | dvd d t =>
    simp only [normNegAtom]
    split_ifs
    · exact ⟨hnorm, hneg⟩
    · exact hnorm
  | ndvd d t =>
    simp only [normNegAtom]
    split_ifs
    · exact ⟨hnorm, hneg⟩
    · exact hnorm

/-- Capture-avoiding prenex NNF compiler helper: takes variable renaming `ren`, next fresh
variable index `fresh`, polarity `pol` (`true` positive, `false` negated), and formula `φ`.
Returns the compiled `PrenexForm` and updated `fresh` counter. -/
def toPrenexAux (ren : ℕ → ℕ) (fresh : ℕ) (pol : Bool) : PresForm → PrenexForm × ℕ
  | .top => (⟨[], if pol then .top else .bot⟩, fresh)
  | .bot => (⟨[], if pol then .bot else .top⟩, fresh)
  | .atom a =>
    let a' := a.rename ren
    (⟨[], if pol then normPosAtom a' else normNegAtom a'⟩, fresh)
  | .neg φ => toPrenexAux ren fresh (!pol) φ
  | .and φ ψ =>
    let (p₁, f₁) := toPrenexAux ren fresh pol φ
    let (p₂, f₂) := toPrenexAux ren f₁ pol ψ
    let m := if pol then QFForm.and p₁.matrix p₂.matrix else QFForm.or p₁.matrix p₂.matrix
    (⟨p₁.quants ++ p₂.quants, m⟩, f₂)
  | .or φ ψ =>
    let (p₁, f₁) := toPrenexAux ren fresh pol φ
    let (p₂, f₂) := toPrenexAux ren f₁ pol ψ
    let m := if pol then QFForm.or p₁.matrix p₂.matrix else QFForm.and p₁.matrix p₂.matrix
    (⟨p₁.quants ++ p₂.quants, m⟩, f₂)
  | .ex v φ =>
    let ren' := fun u => if u = v then fresh else ren u
    let (p, f') := toPrenexAux ren' (fresh + 1) pol φ
    let q := if pol then Quant.ex fresh else Quant.all fresh
    (⟨q :: p.quants, p.matrix⟩, f')
  | .all v φ =>
    let ren' := fun u => if u = v then fresh else ren u
    let (p, f') := toPrenexAux ren' (fresh + 1) pol φ
    let q := if pol then Quant.all fresh else Quant.ex fresh
    (⟨q :: p.quants, p.matrix⟩, f')

/-- Structural invariants and semantic correctness of `toPrenexAux`:
1. `fresh' = fresh + φ.qCount` and `p.quants.length = φ.qCount`;
2. every quantifier variable lies in `[fresh, fresh')`;
3. every variable in `p.matrix` is `< fresh'`;
4. `p.matrix` satisfies `PosMod` and `Canonical`;
5. `p.eval ρ ↔ (if pol then φ.eval (ρ ∘ ren) else ¬φ.eval (ρ ∘ ren))`. -/
theorem toPrenexAux_spec (φ : PresForm) :
    ∀ (ren : ℕ → ℕ) (fresh : ℕ) (pol : Bool),
      (∀ u < φ.varBound, ren u < fresh) →
      let res := toPrenexAux ren fresh pol φ
      res.2 = fresh + φ.qCount ∧
      res.1.quants.length = φ.qCount ∧
      (∀ q ∈ res.1.quants, fresh ≤ q.var ∧ q.var < res.2) ∧
      res.1.matrix.AllVars (· < res.2) ∧
      res.1.matrix.PosMod ∧
      res.1.matrix.Canonical ∧
      (∀ ρ, res.1.eval ρ ↔ if pol then φ.eval (fun u => ρ (ren u))
        else ¬φ.eval (fun u => ρ (ren u))) := by
  induction φ with
  | top =>
    intro ren fresh pol _
    refine ⟨by simp [toPrenexAux, PresForm.qCount], rfl, fun _ h => by simp [toPrenexAux] at h,
      ?_, ?_, ?_, ?_⟩
    · cases pol <;> trivial
    · cases pol <;> trivial
    · cases pol <;> trivial
    · intro ρ; cases pol <;> simp [toPrenexAux, PrenexForm.eval, PrenexForm.evalPrefix,
        QFForm.eval, PresForm.eval]
  | bot =>
    intro ren fresh pol _
    refine ⟨by simp [toPrenexAux, PresForm.qCount], rfl, fun _ h => by simp [toPrenexAux] at h,
      ?_, ?_, ?_, ?_⟩
    · cases pol <;> trivial
    · cases pol <;> trivial
    · cases pol <;> trivial
    · intro ρ; cases pol <;> simp [toPrenexAux, PrenexForm.eval, PrenexForm.evalPrefix,
        QFForm.eval, PresForm.eval]
  | atom a =>
    intro ren fresh pol hren
    have hvars : ∀ p ∈ (a.rename ren).term.coeffs, p.1 < fresh := by
      intro p hp
      have hterm : (a.rename ren).term = a.term.rename ren := by cases a <;> rfl
      rw [hterm] at hp
      obtain ⟨q, hq, heq⟩ := mem_normalizeCoeffs_var hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      rw [heq]
      exact hren r.1 (LinTerm.lt_varBound hr)
    refine ⟨by simp [toPrenexAux, PresForm.qCount], rfl, fun _ h => by simp [toPrenexAux] at h,
      ?_, ?_, ?_, ?_⟩
    · cases pol
      · exact allVars_normNegAtom hvars
      · exact allVars_normPosAtom hvars
    · cases pol
      · exact (posMod_canonical_normNegAtom _).1
      · exact (posMod_canonical_normPosAtom _).1
    · cases pol
      · exact (posMod_canonical_normNegAtom _).2
      · exact (posMod_canonical_normPosAtom _).2
    · intro ρ
      cases pol
      · simp only [toPrenexAux, Bool.false_eq_true, ↓reduceIte, PrenexForm.eval,
          PrenexForm.evalPrefix, eval_normNegAtom, LinAtom.eval_rename, PresForm.eval]
      · simp only [toPrenexAux, ↓reduceIte, PrenexForm.eval, PrenexForm.evalPrefix,
          eval_normPosAtom, LinAtom.eval_rename, PresForm.eval]
  | neg φ ih =>
    intro ren fresh pol hren
    obtain ⟨hf, hq, hqb, hv, hpm, hcan, hev⟩ := ih ren fresh (!pol) hren
    refine ⟨hf, hq, hqb, hv, hpm, hcan, fun ρ => ?_⟩
    specialize hev ρ
    cases pol
    · simp only [Bool.not_false, ↓reduceIte] at hev
      simp only [toPrenexAux, Bool.false_eq_true, ↓reduceIte, PresForm.eval, not_not]
      exact hev
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev
      simp only [toPrenexAux, ↓reduceIte, PresForm.eval]
      exact hev
  | and φ ψ ih₁ ih₂ =>
    intro ren fresh pol hren
    have hren₁ : ∀ u < φ.varBound, ren u < fresh :=
      fun u hu => hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_left _ _))
    have hspec₁ := ih₁ ren fresh pol hren₁
    rcases hr₁ : toPrenexAux ren fresh pol φ with ⟨p₁, f₁⟩
    rw [hr₁] at hspec₁
    obtain ⟨hf₁, hq₁, hqb₁, hv₁, hpm₁, hcan₁, hev₁⟩ := hspec₁
    have hren₂ : ∀ u < ψ.varBound, ren u < f₁ :=
      fun u hu => Nat.lt_of_lt_of_le (hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _)))
        (by omega)
    have hspec₂ := ih₂ ren f₁ pol hren₂
    rcases hr₂ : toPrenexAux ren f₁ pol ψ with ⟨p₂, f₂⟩
    rw [hr₂] at hspec₂
    obtain ⟨hf₂, hq₂, hqb₂, hv₂, hpm₂, hcan₂, hev₂⟩ := hspec₂
    have hdisj₂ : ∀ q ∈ p₁.quants, ∀ ρ z,
        p₂.eval (updateEnv ρ q.var z) ↔ p₂.eval ρ := by
      intro q hq ρ z
      have hq_ge : fresh ≤ q.var := (hqb₁ q hq).1
      rw [hev₂ (updateEnv ρ q.var z), hev₂ ρ]
      have hψ_eq : ψ.eval (fun u => updateEnv ρ q.var z (ren u)) ↔ ψ.eval (fun u => ρ (ren u)) :=
        PresForm.eval_congr_lt fun u hu => by
          have hlt : ren u < fresh := hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _))
          exact updateEnv_other ρ (by omega) z
      cases pol <;> simp [hψ_eq]
    have hdisj₁ : ∀ q ∈ p₂.quants, ∀ ρ z,
        p₁.matrix.eval (updateEnv ρ q.var z) ↔ p₁.matrix.eval ρ := by
      intro q hq ρ z
      have hq_ge : f₁ ≤ q.var := (hqb₂ q hq).1
      exact QFForm.eval_update_of_not_var
        (QFForm.allVars_mono (fun u hu => by omega) hv₁) ρ z
    dsimp only [toPrenexAux]
    rw [hr₁, hr₂]
    dsimp only
    refine ⟨by simp [PresForm.qCount]; omega,
      by simp [PresForm.qCount, hq₁, hq₂], ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_append] at hq
      rcases hq with hq | hq
      · have hb := hqb₁ q hq; omega
      · have hb := hqb₂ q hq; omega
    · cases pol <;>
        exact ⟨QFForm.allVars_mono (fun u hu => by omega) hv₁, hv₂⟩
    · cases pol <;> exact ⟨hpm₁, hpm₂⟩
    · cases pol <;> exact ⟨hcan₁, hcan₂⟩
    · intro ρ
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, PrenexForm.eval, QFForm.eval,
          PrenexForm.evalPrefix_append, PresForm.eval]
        have h1 : ∀ σ, PrenexForm.evalPrefix p₂.quants
            (fun τ => p₁.matrix.eval τ ∨ p₂.matrix.eval τ) σ ↔
            p₁.matrix.eval σ ∨ p₂.eval σ :=
          fun σ => PrenexForm.evalPrefix_or_left p₂.quants hdisj₁ σ
        rw [PrenexForm.evalPrefix_congr h1 ρ,
          PrenexForm.evalPrefix_or_right p₁.quants hdisj₂ ρ]
        have he₁ := hev₁ ρ; have he₂ := hev₂ ρ
        simp only [Bool.false_eq_true, ↓reduceIte] at he₁ he₂
        change p₁.eval ρ ∨ p₂.eval ρ ↔ _
        rw [he₁, he₂]; tauto
      · simp only [↓reduceIte, PrenexForm.eval, QFForm.eval,
          PrenexForm.evalPrefix_append, PresForm.eval]
        have h1 : ∀ σ, PrenexForm.evalPrefix p₂.quants
            (fun τ => p₁.matrix.eval τ ∧ p₂.matrix.eval τ) σ ↔
            p₁.matrix.eval σ ∧ p₂.eval σ :=
          fun σ => PrenexForm.evalPrefix_and_left p₂.quants hdisj₁ σ
        rw [PrenexForm.evalPrefix_congr h1 ρ,
          PrenexForm.evalPrefix_and_right p₁.quants hdisj₂ ρ]
        have he₁ := hev₁ ρ; have he₂ := hev₂ ρ
        simp only [↓reduceIte] at he₁ he₂
        change p₁.eval ρ ∧ p₂.eval ρ ↔ _
        rw [he₁, he₂]
  | or φ ψ ih₁ ih₂ =>
    intro ren fresh pol hren
    have hren₁ : ∀ u < φ.varBound, ren u < fresh :=
      fun u hu => hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_left _ _))
    have hspec₁ := ih₁ ren fresh pol hren₁
    rcases hr₁ : toPrenexAux ren fresh pol φ with ⟨p₁, f₁⟩
    rw [hr₁] at hspec₁
    obtain ⟨hf₁, hq₁, hqb₁, hv₁, hpm₁, hcan₁, hev₁⟩ := hspec₁
    have hren₂ : ∀ u < ψ.varBound, ren u < f₁ :=
      fun u hu => Nat.lt_of_lt_of_le (hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _)))
        (by omega)
    have hspec₂ := ih₂ ren f₁ pol hren₂
    rcases hr₂ : toPrenexAux ren f₁ pol ψ with ⟨p₂, f₂⟩
    rw [hr₂] at hspec₂
    obtain ⟨hf₂, hq₂, hqb₂, hv₂, hpm₂, hcan₂, hev₂⟩ := hspec₂
    have hdisj₂ : ∀ q ∈ p₁.quants, ∀ ρ z,
        p₂.eval (updateEnv ρ q.var z) ↔ p₂.eval ρ := by
      intro q hq ρ z
      have hq_ge : fresh ≤ q.var := (hqb₁ q hq).1
      rw [hev₂ (updateEnv ρ q.var z), hev₂ ρ]
      have hψ_eq : ψ.eval (fun u => updateEnv ρ q.var z (ren u)) ↔ ψ.eval (fun u => ρ (ren u)) :=
        PresForm.eval_congr_lt fun u hu => by
          have hlt : ren u < fresh := hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _))
          exact updateEnv_other ρ (by omega) z
      cases pol <;> simp [hψ_eq]
    have hdisj₁ : ∀ q ∈ p₂.quants, ∀ ρ z,
        p₁.matrix.eval (updateEnv ρ q.var z) ↔ p₁.matrix.eval ρ := by
      intro q hq ρ z
      have hq_ge : f₁ ≤ q.var := (hqb₂ q hq).1
      exact QFForm.eval_update_of_not_var
        (QFForm.allVars_mono (fun u hu => by omega) hv₁) ρ z
    dsimp only [toPrenexAux]
    rw [hr₁, hr₂]
    dsimp only
    refine ⟨by simp [PresForm.qCount]; omega,
      by simp [PresForm.qCount, hq₁, hq₂], ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_append] at hq
      rcases hq with hq | hq
      · have hb := hqb₁ q hq; omega
      · have hb := hqb₂ q hq; omega
    · cases pol <;>
        exact ⟨QFForm.allVars_mono (fun u hu => by omega) hv₁, hv₂⟩
    · cases pol <;> exact ⟨hpm₁, hpm₂⟩
    · cases pol <;> exact ⟨hcan₁, hcan₂⟩
    · intro ρ
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, PrenexForm.eval, QFForm.eval,
          PrenexForm.evalPrefix_append, PresForm.eval]
        have h1 : ∀ σ, PrenexForm.evalPrefix p₂.quants
            (fun τ => p₁.matrix.eval τ ∧ p₂.matrix.eval τ) σ ↔
            p₁.matrix.eval σ ∧ p₂.eval σ :=
          fun σ => PrenexForm.evalPrefix_and_left p₂.quants hdisj₁ σ
        rw [PrenexForm.evalPrefix_congr h1 ρ,
          PrenexForm.evalPrefix_and_right p₁.quants hdisj₂ ρ]
        have he₁ := hev₁ ρ; have he₂ := hev₂ ρ
        simp only [Bool.false_eq_true, ↓reduceIte] at he₁ he₂
        change p₁.eval ρ ∧ p₂.eval ρ ↔ _
        rw [he₁, he₂]; tauto
      · simp only [↓reduceIte, PrenexForm.eval, QFForm.eval,
          PrenexForm.evalPrefix_append, PresForm.eval]
        have h1 : ∀ σ, PrenexForm.evalPrefix p₂.quants
            (fun τ => p₁.matrix.eval τ ∨ p₂.matrix.eval τ) σ ↔
            p₁.matrix.eval σ ∨ p₂.eval σ :=
          fun σ => PrenexForm.evalPrefix_or_left p₂.quants hdisj₁ σ
        rw [PrenexForm.evalPrefix_congr h1 ρ,
          PrenexForm.evalPrefix_or_right p₁.quants hdisj₂ ρ]
        have he₁ := hev₁ ρ; have he₂ := hev₂ ρ
        simp only [↓reduceIte] at he₁ he₂
        change p₁.eval ρ ∨ p₂.eval ρ ↔ _
        rw [he₁, he₂]
  | ex v φ ih =>
    intro ren fresh pol hren
    let ren' : ℕ → ℕ := fun u => if u = v then fresh else ren u
    have hren' : ∀ u < φ.varBound, ren' u < fresh + 1 := by
      intro u hu
      dsimp only [ren']
      split_ifs
      · omega
      · have hlt := hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _)); omega
    have hspec := ih ren' (fresh + 1) pol hren'
    rcases hr : toPrenexAux ren' (fresh + 1) pol φ with ⟨p, f'⟩
    rw [hr] at hspec
    obtain ⟨hf, hq, hqb, hv, hpm, hcan, hev⟩ := hspec
    have hcomp : ∀ ρ z,
        φ.eval (fun u => updateEnv ρ fresh z (ren' u)) ↔
        φ.eval (updateEnv (fun u => ρ (ren u)) v z) := by
      intro ρ z
      apply PresForm.eval_congr_lt
      intro u hu
      dsimp only [ren', updateEnv]
      by_cases huv : u = v
      · simp [huv]
      · have hlt : ren u < fresh := hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _))
        have hne : ren u ≠ fresh := Nat.ne_of_lt hlt
        simp [huv, hne]
    dsimp only [toPrenexAux]
    rw [hr]
    dsimp only
    refine ⟨by simp [PresForm.qCount]; omega,
      by simp [PresForm.qCount, hq]; omega, ?_, hv, hpm, hcan, ?_⟩
    · intro q hq'
      simp only [List.mem_cons] at hq'
      rcases hq' with rfl | hmem
      · cases pol <;> simp [Quant.var] <;> omega
      · have hb := hqb q hmem; omega
    · intro ρ
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, PrenexForm.eval,
          PrenexForm.evalPrefix, PresForm.eval, not_exists]
        apply forall_congr'
        intro z
        have hz := hev (updateEnv ρ fresh z)
        simp only [Bool.false_eq_true, ↓reduceIte] at hz
        change p.eval (updateEnv ρ fresh z) ↔ _
        rw [hz, hcomp ρ z]
      · simp only [↓reduceIte, PrenexForm.eval, PrenexForm.evalPrefix, PresForm.eval]
        apply exists_congr
        intro z
        have hz := hev (updateEnv ρ fresh z)
        simp only [↓reduceIte] at hz
        change p.eval (updateEnv ρ fresh z) ↔ _
        rw [hz, hcomp ρ z]
  | all v φ ih =>
    intro ren fresh pol hren
    let ren' : ℕ → ℕ := fun u => if u = v then fresh else ren u
    have hren' : ∀ u < φ.varBound, ren' u < fresh + 1 := by
      intro u hu
      dsimp only [ren']
      split_ifs
      · omega
      · have hlt := hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _)); omega
    have hspec := ih ren' (fresh + 1) pol hren'
    rcases hr : toPrenexAux ren' (fresh + 1) pol φ with ⟨p, f'⟩
    rw [hr] at hspec
    obtain ⟨hf, hq, hqb, hv, hpm, hcan, hev⟩ := hspec
    have hcomp : ∀ ρ z,
        φ.eval (fun u => updateEnv ρ fresh z (ren' u)) ↔
        φ.eval (updateEnv (fun u => ρ (ren u)) v z) := by
      intro ρ z
      apply PresForm.eval_congr_lt
      intro u hu
      dsimp only [ren', updateEnv]
      by_cases huv : u = v
      · simp [huv]
      · have hlt : ren u < fresh := hren u (Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _))
        have hne : ren u ≠ fresh := Nat.ne_of_lt hlt
        simp [huv, hne]
    dsimp only [toPrenexAux]
    rw [hr]
    dsimp only
    refine ⟨by simp [PresForm.qCount]; omega,
      by simp [PresForm.qCount, hq]; omega, ?_, hv, hpm, hcan, ?_⟩
    · intro q hq'
      simp only [List.mem_cons] at hq'
      rcases hq' with rfl | hmem
      · cases pol <;> simp [Quant.var] <;> omega
      · have hb := hqb q hmem; omega
    · intro ρ
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, PrenexForm.eval,
          PrenexForm.evalPrefix, PresForm.eval, not_forall]
        apply exists_congr
        intro z
        have hz := hev (updateEnv ρ fresh z)
        simp only [Bool.false_eq_true, ↓reduceIte] at hz
        change p.eval (updateEnv ρ fresh z) ↔ _
        rw [hz, hcomp ρ z]
      · simp only [↓reduceIte, PrenexForm.eval, PrenexForm.evalPrefix, PresForm.eval]
        apply forall_congr'
        intro z
        have hz := hev (updateEnv ρ fresh z)
        simp only [↓reduceIte] at hz
        change p.eval (updateEnv ρ fresh z) ↔ _
        rw [hz, hcomp ρ z]

/-- Compile any arbitrary `PresForm` into an equivalent prenex NNF formula with positive
divisibility moduli and canonical linear terms. -/
def toPrenexNNF (φ : PresForm) : PrenexForm :=
  (toPrenexAux id φ.varBound true φ).1

/-- Exact semantic equivalence of `toPrenexNNF`. -/
theorem evalPrenex_toPrenexNNF_iff (φ : PresForm) (ρ : ℕ → ℤ) :
    (toPrenexNNF φ).eval ρ ↔ φ.eval ρ := by
  have h := (toPrenexAux_spec φ id φ.varBound true (fun _ hu => hu)).2.2.2.2.2.2 ρ
  simpa [toPrenexNNF] using h

/-- `toPrenexNNF` preserves quantifier count exactly. -/
theorem quants_length_toPrenexNNF (φ : PresForm) :
    (toPrenexNNF φ).quants.length = φ.qCount :=
  (toPrenexAux_spec φ id φ.varBound true (fun _ hu => hu)).2.1

/-- `toPrenexNNF` produces a `PosMod`, canonical matrix. -/
theorem posMod_canonical_toPrenexNNF (φ : PresForm) :
    (toPrenexNNF φ).matrix.PosMod ∧ (toPrenexNNF φ).matrix.Canonical :=
  let h := toPrenexAux_spec φ id φ.varBound true (fun _ hu => hu)
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Every variable in `(toPrenexNNF φ).matrix` is bounded by `φ.varBound + φ.qCount`. -/
theorem allVars_toPrenexNNF (φ : PresForm) :
    (toPrenexNNF φ).matrix.AllVars (· < φ.varBound + φ.qCount) := by
  have h := toPrenexAux_spec φ id φ.varBound true (fun _ hu => hu)
  rw [← h.1]
  exact h.2.2.2.1

/-- Upper bound on the number of atoms produced by `toPrenexAux`. -/
theorem atomCount_toPrenexAux_le (φ : PresForm) :
    ∀ ren fresh pol, (toPrenexAux ren fresh pol φ).1.matrix.atomCount ≤ 2 * φ.bitSize := by
  induction φ with
  | top => intro _ _ pol; cases pol <;> simp [toPrenexAux, QFForm.atomCount, PresForm.bitSize]
  | bot => intro _ _ pol; cases pol <;> simp [toPrenexAux, QFForm.atomCount, PresForm.bitSize]
  | atom a =>
    intro ren fresh pol
    cases a <;> cases pol <;> simp only [toPrenexAux, LinAtom.rename, normPosAtom, normNegAtom,
      PresForm.bitSize, LinAtom.bitSize, LinTerm.bitSize] <;> split_ifs <;>
      simp [QFForm.atomCount] <;> omega
  | neg φ ih =>
    intro ren fresh pol
    have h := ih ren fresh (!pol)
    simp only [toPrenexAux, PresForm.bitSize]; omega
  | and φ ψ ih₁ ih₂ =>
    intro ren fresh pol
    have h₁ := ih₁ ren fresh pol
    have h₂ := ih₂ ren (toPrenexAux ren fresh pol φ).2 pol
    dsimp only [toPrenexAux]
    cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, QFForm.atomCount,
      PresForm.bitSize] <;> omega
  | or φ ψ ih₁ ih₂ =>
    intro ren fresh pol
    have h₁ := ih₁ ren fresh pol
    have h₂ := ih₂ ren (toPrenexAux ren fresh pol φ).2 pol
    dsimp only [toPrenexAux]
    cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, QFForm.atomCount,
      PresForm.bitSize] <;> omega
  | ex v φ ih =>
    intro ren fresh pol
    have h := ih (fun u => if u = v then fresh else ren u) (fresh + 1) pol
    simp only [toPrenexAux, PresForm.bitSize]; omega
  | all v φ ih =>
    intro ren fresh pol
    have h := ih (fun u => if u = v then fresh else ren u) (fresh + 1) pol
    simp only [toPrenexAux, PresForm.bitSize]; omega

/-- The matrix of `toPrenexNNF φ` has at most `2 * φ.bitSize` atoms. -/
theorem atomCount_toPrenexNNF_le (φ : PresForm) :
    (toPrenexNNF φ).matrix.atomCount ≤ 2 * φ.bitSize :=
  atomCount_toPrenexAux_le φ id φ.varBound true

/-- Any natural number `m` satisfies `m < 2 ^ (Nat.log2 m + 1)`. -/
theorem lt_two_pow_log2_succ (m : ℕ) : m < 2 ^ (Nat.log2 m + 1) :=
  Nat.lt_log2_self

/-- Sum of coefficient magnitudes in `normalizeCoeffs cs` is bounded by the sum in `cs`. -/
theorem insertCoeff_natAbs_sum_le (v : ℕ) (a : ℤ) (cs : List (ℕ × ℤ)) :
    ((insertCoeff v a cs).map fun p => p.2.natAbs).sum ≤
      a.natAbs + (cs.map fun p => p.2.natAbs).sum := by
  induction cs with
  | nil =>
    simp only [insertCoeff]
    split_ifs <;> simp
  | cons p rest ih =>
    rcases p with ⟨w, b⟩
    simp only [insertCoeff]
    split_ifs with hlt ha heq hsum
    · simp
    · simp
    · simp; omega
    · simp only [List.map_cons, List.sum_cons]
      have hadd : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega

/-- Sum of coefficient magnitudes after `normalizeCoeffs` is at most the original sum. -/
theorem normalizeCoeffs_natAbs_sum_le (cs : List (ℕ × ℤ)) :
    ((normalizeCoeffs cs).map fun p => p.2.natAbs).sum ≤ (cs.map fun p => p.2.natAbs).sum := by
  induction cs with
  | nil => simp [normalizeCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp only [normalizeCoeffs, List.foldr_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (insertCoeff_natAbs_sum_le v a _) (Nat.add_le_add_left ih _)

/-- Every entry in a coefficient list has magnitude at most the sum of all magnitudes. -/
theorem mem_natAbs_le_sum {cs : List (ℕ × ℤ)} {p : ℕ × ℤ} (hp : p ∈ cs) :
    p.2.natAbs ≤ (cs.map fun q => q.2.natAbs).sum := by
  induction cs with
  | nil => simp at hp
  | cons q rest ih =>
    simp only [List.mem_cons] at hp
    simp only [List.map_cons, List.sum_cons]
    rcases hp with rfl | hrest
    · omega
    · exact Nat.le_trans (ih hrest) (Nat.le_add_left _ _)

/-- Sum of magnitudes of a coefficient list is strictly below `2 ^ (sum of (log2 |a| + 2))`. -/
theorem sum_natAbs_lt_two_pow (cs : List (ℕ × ℤ)) :
    (cs.map fun p => p.2.natAbs).sum < 2 ^ (cs.map fun p => Nat.log2 p.2.natAbs + 2).sum := by
  induction cs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.pow_add]
    have ha : a.natAbs < 2 ^ (Nat.log2 a.natAbs + 1) := lt_two_pow_log2_succ a.natAbs
    have h2 : 2 ^ (Nat.log2 a.natAbs + 2) = 2 * 2 ^ (Nat.log2 a.natAbs + 1) := by
      rw [Nat.pow_succ]; ring
    have hpos : 1 ≤ 2 ^ (rest.map fun q => Nat.log2 q.2.natAbs + 2).sum := Nat.one_le_two_pow
    have hpos_a : 1 ≤ 2 ^ (Nat.log2 a.natAbs + 1) := Nat.one_le_two_pow
    have hle1 : 2 ^ (Nat.log2 a.natAbs + 1) ≤
        2 ^ (Nat.log2 a.natAbs + 1) * 2 ^ (rest.map fun q => Nat.log2 q.2.natAbs + 2).sum :=
      Nat.le_mul_of_pos_right _ hpos
    have hle2 : 2 ^ (rest.map fun q => Nat.log2 q.2.natAbs + 2).sum ≤
        2 ^ (Nat.log2 a.natAbs + 1) * 2 ^ (rest.map fun q => Nat.log2 q.2.natAbs + 2).sum :=
      Nat.le_mul_of_pos_left _ hpos_a
    rw [h2, Nat.mul_assoc]
    omega

/-- Coefficient and constant bounds of an atom normalized from `LinTerm` relative to `t.bitSize`. -/
theorem linTerm_bounds_of_bitSize (t : LinTerm) :
    t.const.natAbs + 1 ≤ 2 ^ t.bitSize ∧
    (∀ p ∈ t.normalize.coeffs, p.2.natAbs ≤ 2 ^ t.bitSize) := by
  have hc : t.const.natAbs < 2 ^ (Nat.log2 t.const.natAbs + 1) := lt_two_pow_log2_succ _
  have hcb : Nat.log2 t.const.natAbs + 1 ≤ t.bitSize := by simp [LinTerm.bitSize]; omega
  have h1 : t.const.natAbs + 1 ≤ 2 ^ t.bitSize :=
    Nat.le_trans hc (Nat.pow_le_pow_right (by omega) hcb)
  refine ⟨h1, fun p hp => ?_⟩
  have hmem := mem_natAbs_le_sum hp
  have hnorm := normalizeCoeffs_natAbs_sum_le t.coeffs
  have hsum := sum_natAbs_lt_two_pow t.coeffs
  have hsb : (t.coeffs.map fun q => Nat.log2 q.2.natAbs + 2).sum ≤ t.bitSize := by
    simp [LinTerm.bitSize]
  exact Nat.le_trans (Nat.le_trans hmem hnorm)
    (Nat.le_of_lt (Nat.lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by omega) hsb)))

/-- Product of all divisibility moduli in a `QFForm` (with `ltZero` contributing `1`). -/
def QFForm.divProd : QFForm → ℕ
  | .top => 1
  | .bot => 1
  | .atom (.ltZero _) => 1
  | .atom (.dvd d _) => if d = 0 then 1 else d
  | .atom (.ndvd d _) => if d = 0 then 1 else d
  | .and φ ψ => φ.divProd * ψ.divProd
  | .or φ ψ => φ.divProd * ψ.divProd

/-- `QFForm.divProd` is always positive. -/
theorem QFForm.divProd_pos (φ : QFForm) : 1 ≤ φ.divProd := by
  induction φ with
  | top => exact Nat.le_refl 1
  | bot => exact Nat.le_refl 1
  | atom a =>
    cases a with
    | ltZero _ => exact Nat.le_refl 1
    | dvd d _ => simp only [divProd]; split_ifs with h <;> omega
    | ndvd d _ => simp only [divProd]; split_ifs with h <;> omega
  | and φ ψ ih₁ ih₂ => exact Nat.mul_pos ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact Nat.mul_pos ih₁ ih₂

/-- Every divisibility modulus in a `PosMod` formula divides `φ.divProd`. -/
theorem QFForm.dvd_divProd {φ : QFForm} (hpm : φ.PosMod) :
    ∀ a ∈ φ.atoms, match a with
      | .ltZero _ => True
      | .dvd d _ => d ∣ φ.divProd
      | .ndvd d _ => d ∣ φ.divProd := by
  induction φ with
  | top => intro _ h; simp [atoms] at h
  | bot => intro _ h; simp [atoms] at h
  | atom a =>
    intro b hb
    simp only [atoms, List.mem_singleton] at hb
    subst hb
    cases b with
    | ltZero _ => trivial
    | dvd d _ =>
      have hd : d ≠ 0 := Nat.ne_of_gt hpm
      simp [divProd, hd]
    | ndvd d _ =>
      have hd : d ≠ 0 := Nat.ne_of_gt hpm
      simp [divProd, hd]
  | and φ ψ ih₁ ih₂ =>
    intro a ha
    simp only [atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · have h := ih₁ hpm.1 a ha
      cases a with
      | ltZero _ => trivial
      | dvd d _ => exact dvd_mul_of_dvd_left h _
      | ndvd d _ => exact dvd_mul_of_dvd_left h _
    · have h := ih₂ hpm.2 a ha
      cases a with
      | ltZero _ => trivial
      | dvd d _ => exact dvd_mul_of_dvd_right h _
      | ndvd d _ => exact dvd_mul_of_dvd_right h _
  | or φ ψ ih₁ ih₂ =>
    intro a ha
    simp only [atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · have h := ih₁ hpm.1 a ha
      cases a with
      | ltZero _ => trivial
      | dvd d _ => exact dvd_mul_of_dvd_left h _
      | ndvd d _ => exact dvd_mul_of_dvd_left h _
    · have h := ih₂ hpm.2 a ha
      cases a with
      | ltZero _ => trivial
      | dvd d _ => exact dvd_mul_of_dvd_right h _
      | ndvd d _ => exact dvd_mul_of_dvd_right h _

/-- Quantitative parameter bounds for `toPrenexAux`: all constants, variable coefficients, and
the product of all divisibility moduli are bounded by `2 ^ φ.bitSize`, and every term has at most
`φ.bitSize` entries. -/
theorem toPrenexAux_param_bounds (φ : PresForm) :
    ∀ ren fresh pol,
      let m := (toPrenexAux ren fresh pol φ).1.matrix
      m.divProd ≤ 2 ^ φ.bitSize ∧
      (∀ a ∈ m.atoms, a.term.const.natAbs ≤ 2 ^ φ.bitSize ∧
        (∀ p ∈ a.term.coeffs, p.2.natAbs ≤ 2 ^ φ.bitSize) ∧
        a.term.coeffs.length ≤ φ.bitSize) := by
  induction φ with
  | top =>
    intro _ _ pol
    cases pol <;> simp [toPrenexAux, QFForm.divProd, QFForm.atoms, PresForm.bitSize]
  | bot =>
    intro _ _ pol
    cases pol <;> simp [toPrenexAux, QFForm.divProd, QFForm.atoms, PresForm.bitSize]
  | atom a =>
    intro ren fresh pol
    have hterm_len : ∀ (t : LinTerm), (t.rename ren).coeffs.length ≤ t.bitSize := by
      intro t
      have hlen : (normalizeCoeffs (t.coeffs.map fun p => (ren p.1, p.2))).length ≤
          (t.coeffs.map fun p => (ren p.1, p.2)).length := by
        suffices ∀ cs : List (ℕ × ℤ), (normalizeCoeffs cs).length ≤ cs.length from this _
        intro cs
        induction cs with
        | nil => simp [normalizeCoeffs]
        | cons p rest ih =>
          have hins : ∀ v x l, (insertCoeff v x l).length ≤ l.length + 1 := by
            intro v x l
            induction l with
            | nil => simp only [insertCoeff]; split_ifs <;> simp
            | cons q r ihr =>
              rcases q with ⟨w, b⟩
              simp only [insertCoeff]; split_ifs <;> simp <;> omega
          exact Nat.le_trans (hins _ _ _) (Nat.add_le_add_right ih 1)
      have hbits : t.coeffs.length ≤ t.bitSize := by
        suffices ∀ cs : List (ℕ × ℤ), cs.length ≤ (cs.map fun p => Nat.log2 p.2.natAbs + 2).sum by
          have h := this t.coeffs; simp [LinTerm.bitSize]; omega
        intro cs
        induction cs with
        | nil => simp
        | cons p rest ih => simp; omega
      rw [List.length_map] at hlen
      simpa [LinTerm.rename] using Nat.le_trans hlen hbits
    have hterm_coeff : ∀ (t : LinTerm),
        t.const.natAbs + 1 ≤ 2 ^ t.bitSize ∧
        (∀ p ∈ (t.rename ren).coeffs, p.2.natAbs ≤ 2 ^ t.bitSize) := by
      intro t
      refine ⟨(linTerm_bounds_of_bitSize t).1, fun p hp => ?_⟩
      have hmem := mem_natAbs_le_sum hp
      have hnorm := normalizeCoeffs_natAbs_sum_le (t.coeffs.map fun q => (ren q.1, q.2))
      have hmap : ((t.coeffs.map fun q => (ren q.1, q.2)).map fun q => q.2.natAbs).sum =
          (t.coeffs.map fun q => q.2.natAbs).sum := by
        induction t.coeffs with
        | nil => rfl
        | cons q rest ih => simp only [List.map_cons, List.sum_cons, ih]
      have hsum := sum_natAbs_lt_two_pow t.coeffs
      have hsb : (t.coeffs.map fun q => Nat.log2 q.2.natAbs + 2).sum ≤ t.bitSize := by
        simp [LinTerm.bitSize]
      rw [hmap] at hnorm
      exact Nat.le_trans (Nat.le_trans hmem hnorm)
        (Nat.le_of_lt (Nat.lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by omega) hsb)))
    have hnorm_id : ∀ t : LinTerm, (t.rename ren).normalize = t.rename ren := by
      intro t
      suffices ∀ cs, CanonicalCoeffs cs → normalizeCoeffs cs = cs by
        exact congrArg (LinTerm.mk t.const) (this _ (canonical_normalizeCoeffs _))
      intro cs hcan
      induction cs with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨v, c⟩
        obtain ⟨hc, hgt, hrest⟩ := hcan
        simp only [normalizeCoeffs, List.foldr_cons]
        rw [show rest.foldr (fun p acc => insertCoeff p.1 p.2 acc) [] = rest from ih hrest]
        cases rest with
        | nil => simp [insertCoeff, hc]
        | cons q r =>
          have hlt : v < q.1 := hgt q (List.mem_cons_self ..)
          simp [insertCoeff, hlt, hc]
    have hterm_pack : ∀ (t : LinTerm) (B : ℕ), t.bitSize ≤ B →
        (∀ b ∈ [LinAtom.ltZero (t.rename ren),
                LinAtom.ltZero ((t.rename ren).neg),
                LinAtom.ltZero ((t.rename ren).addConst (-1)),
                LinAtom.ltZero ((t.rename ren).neg.addConst (-1))],
          b.term.const.natAbs ≤ 2 ^ B ∧
          (∀ p ∈ b.term.coeffs, p.2.natAbs ≤ 2 ^ B) ∧
          b.term.coeffs.length ≤ B) := by
      intro t B htb
      have hpow : 2 ^ t.bitSize ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) htb
      obtain ⟨hc, hco⟩ := hterm_coeff t
      have hlen := hterm_len t
      have hconst0 : (t.rename ren).const.natAbs ≤ 2 ^ B := by
        change t.const.natAbs ≤ 2 ^ B; omega
      have hconst1 : ((t.rename ren).addConst (-1)).const.natAbs ≤ 2 ^ B := by
        change (t.const + -1).natAbs ≤ 2 ^ B
        have h1 : (t.const + -1).natAbs ≤ t.const.natAbs + 1 := by
          have := Int.natAbs_add_le t.const (-1); simpa using this
        omega
      have hconst2 : ((t.rename ren).neg.addConst (-1)).const.natAbs ≤ 2 ^ B := by
        change (-t.const + -1).natAbs ≤ 2 ^ B
        have h1 : (-t.const + -1).natAbs ≤ t.const.natAbs + 1 := by
          have := Int.natAbs_add_le (-t.const) (-1); simpa using this
        omega
      have hneg_co : ∀ p ∈ (t.rename ren).neg.coeffs, p.2.natAbs ≤ 2 ^ B := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        simpa using Nat.le_trans (hco q hq) hpow
      have hneg_len : (t.rename ren).neg.coeffs.length ≤ B := by
        simp only [LinTerm.neg, negCoeffs, List.length_map]; exact Nat.le_trans hlen htb
      intro b hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨hconst0, fun p hp => Nat.le_trans (hco p hp) hpow, Nat.le_trans hlen htb⟩
      · exact ⟨by simpa [LinAtom.term, LinTerm.neg] using hconst0, hneg_co, hneg_len⟩
      · exact ⟨hconst1, fun p hp => Nat.le_trans (hco p hp) hpow, Nat.le_trans hlen htb⟩
      · exact ⟨hconst2, hneg_co, hneg_len⟩
    cases a with
    | ltZero t =>
      have htb : t.bitSize ≤ (PresForm.atom (.ltZero t)).bitSize := by
        simp [PresForm.bitSize, LinAtom.bitSize]; omega
      have hpk := hterm_pack t _ htb
      cases pol
      · refine ⟨by simp [toPrenexAux, normNegAtom]; exact Nat.one_le_two_pow, ?_⟩
        intro b hb
        simp only [toPrenexAux, Bool.false_eq_true, ↓reduceIte, LinAtom.rename, normNegAtom,
          hnorm_id, QFForm.atoms, List.mem_singleton] at hb
        subst hb; exact hpk _ (by simp)
      · refine ⟨by simp [toPrenexAux, normPosAtom]; exact Nat.one_le_two_pow, ?_⟩
        intro b hb
        simp only [toPrenexAux, ↓reduceIte, LinAtom.rename, normPosAtom, hnorm_id, QFForm.atoms,
          List.mem_singleton] at hb
        subst hb; exact hpk _ (by simp)
    | dvd d t =>
      have htb : t.bitSize ≤ (PresForm.atom (.dvd d t)).bitSize := by
        simp [PresForm.bitSize, LinAtom.bitSize]; omega
      have hdb : Nat.log2 d + 1 ≤ (PresForm.atom (.dvd d t)).bitSize := by
        simp [PresForm.bitSize, LinAtom.bitSize]; omega
      have hdpow : d ≤ 2 ^ (PresForm.atom (.dvd d t)).bitSize :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_log2_succ d)
          (Nat.pow_le_pow_right (by omega) hdb))
      have hpk := hterm_pack t _ htb
      cases pol
      · simp only [toPrenexAux, Bool.false_eq_true, ↓reduceIte, LinAtom.rename, normNegAtom,
          hnorm_id]
        split_ifs with hd
        · refine ⟨by simp [QFForm.divProd]; exact Nat.one_le_two_pow, ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_append, List.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact hpk _ (by simp)
          · exact hpk _ (by simp)
        · refine ⟨by simp [QFForm.divProd, hd, hdpow], ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_singleton] at hb
          subst hb; exact hpk (LinAtom.ltZero (t.rename ren)) (by simp)
      · simp only [toPrenexAux, ↓reduceIte, LinAtom.rename, normPosAtom, hnorm_id]
        split_ifs with hd
        · refine ⟨by simp [QFForm.divProd]; exact Nat.one_le_two_pow, ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_append, List.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact hpk _ (by simp)
          · exact hpk _ (by simp)
        · refine ⟨by simp [QFForm.divProd, hd, hdpow], ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_singleton] at hb
          subst hb; exact hpk (LinAtom.ltZero (t.rename ren)) (by simp)
    | ndvd d t =>
      have htb : t.bitSize ≤ (PresForm.atom (.ndvd d t)).bitSize := by
        simp [PresForm.bitSize, LinAtom.bitSize]; omega
      have hdb : Nat.log2 d + 1 ≤ (PresForm.atom (.ndvd d t)).bitSize := by
        simp [PresForm.bitSize, LinAtom.bitSize]; omega
      have hdpow : d ≤ 2 ^ (PresForm.atom (.ndvd d t)).bitSize :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_log2_succ d)
          (Nat.pow_le_pow_right (by omega) hdb))
      have hpk := hterm_pack t _ htb
      cases pol
      · simp only [toPrenexAux, Bool.false_eq_true, ↓reduceIte, LinAtom.rename, normNegAtom,
          hnorm_id]
        split_ifs with hd
        · refine ⟨by simp [QFForm.divProd]; exact Nat.one_le_two_pow, ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_append, List.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact hpk _ (by simp)
          · exact hpk _ (by simp)
        · refine ⟨by simp [QFForm.divProd, hd, hdpow], ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_singleton] at hb
          subst hb; exact hpk (LinAtom.ltZero (t.rename ren)) (by simp)
      · simp only [toPrenexAux, ↓reduceIte, LinAtom.rename, normPosAtom, hnorm_id]
        split_ifs with hd
        · refine ⟨by simp [QFForm.divProd]; exact Nat.one_le_two_pow, ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_append, List.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact hpk _ (by simp)
          · exact hpk _ (by simp)
        · refine ⟨by simp [QFForm.divProd, hd, hdpow], ?_⟩
          intro b hb
          simp only [QFForm.atoms, List.mem_singleton] at hb
          subst hb; exact hpk (LinAtom.ltZero (t.rename ren)) (by simp)
  | neg φ ih =>
    intro ren fresh pol
    obtain ⟨hdp, ha⟩ := ih ren fresh (!pol)
    have hle : φ.bitSize ≤ (PresForm.neg φ).bitSize := by simp [PresForm.bitSize]
    have hpow : 2 ^ φ.bitSize ≤ 2 ^ (PresForm.neg φ).bitSize :=
      Nat.pow_le_pow_right (by omega) hle
    exact ⟨Nat.le_trans hdp hpow, fun a hmem =>
      let ⟨h1, h2, h3⟩ := ha a hmem
      ⟨Nat.le_trans h1 hpow, fun p hp => Nat.le_trans (h2 p hp) hpow, Nat.le_trans h3 hle⟩⟩
  | and φ ψ ih₁ ih₂ =>
    intro ren fresh pol
    obtain ⟨hdp₁, ha₁⟩ := ih₁ ren fresh pol
    obtain ⟨hdp₂, ha₂⟩ := ih₂ ren (toPrenexAux ren fresh pol φ).2 pol
    have hle₁ : φ.bitSize ≤ (PresForm.and φ ψ).bitSize := by simp [PresForm.bitSize]; omega
    have hle₂ : ψ.bitSize ≤ (PresForm.and φ ψ).bitSize := by simp [PresForm.bitSize]
    have hpow₁ : 2 ^ φ.bitSize ≤ 2 ^ (PresForm.and φ ψ).bitSize :=
      Nat.pow_le_pow_right (by omega) hle₁
    have hpow₂ : 2 ^ ψ.bitSize ≤ 2 ^ (PresForm.and φ ψ).bitSize :=
      Nat.pow_le_pow_right (by omega) hle₂
    have hprod : 2 ^ φ.bitSize * 2 ^ ψ.bitSize ≤ 2 ^ (PresForm.and φ ψ).bitSize := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by simp [PresForm.bitSize])
    cases pol <;> refine ⟨Nat.le_trans (Nat.mul_le_mul hdp₁ hdp₂) hprod, fun a hmem => ?_⟩
    · simp only [toPrenexAux, Bool.false_eq_true, ↓reduceIte, QFForm.atoms, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨h1, h2, h3⟩ := ha₁ a hmem
        exact ⟨Nat.le_trans h1 hpow₁, fun p hp => Nat.le_trans (h2 p hp) hpow₁, Nat.le_trans h3 hle₁⟩
      · obtain ⟨h1, h2, h3⟩ := ha₂ a hmem
        exact ⟨Nat.le_trans h1 hpow₂, fun p hp => Nat.le_trans (h2 p hp) hpow₂, Nat.le_trans h3 hle₂⟩
    · simp only [toPrenexAux, ↓reduceIte, QFForm.atoms, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨h1, h2, h3⟩ := ha₁ a hmem
        exact ⟨Nat.le_trans h1 hpow₁, fun p hp => Nat.le_trans (h2 p hp) hpow₁, Nat.le_trans h3 hle₁⟩
      · obtain ⟨h1, h2, h3⟩ := ha₂ a hmem
        exact ⟨Nat.le_trans h1 hpow₂, fun p hp => Nat.le_trans (h2 p hp) hpow₂, Nat.le_trans h3 hle₂⟩
  | or φ ψ ih₁ ih₂ =>
    intro ren fresh pol
    obtain ⟨hdp₁, ha₁⟩ := ih₁ ren fresh pol
    obtain ⟨hdp₂, ha₂⟩ := ih₂ ren (toPrenexAux ren fresh pol φ).2 pol
    have hle₁ : φ.bitSize ≤ (PresForm.or φ ψ).bitSize := by simp [PresForm.bitSize]; omega
    have hle₂ : ψ.bitSize ≤ (PresForm.or φ ψ).bitSize := by simp [PresForm.bitSize]
    have hpow₁ : 2 ^ φ.bitSize ≤ 2 ^ (PresForm.or φ ψ).bitSize :=
      Nat.pow_le_pow_right (by omega) hle₁
    have hpow₂ : 2 ^ ψ.bitSize ≤ 2 ^ (PresForm.or φ ψ).bitSize :=
      Nat.pow_le_pow_right (by omega) hle₂
    have hprod : 2 ^ φ.bitSize * 2 ^ ψ.bitSize ≤ 2 ^ (PresForm.or φ ψ).bitSize := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by simp [PresForm.bitSize])
    cases pol <;> refine ⟨Nat.le_trans (Nat.mul_le_mul hdp₁ hdp₂) hprod, fun a hmem => ?_⟩
    · simp only [toPrenexAux, Bool.false_eq_true, ↓reduceIte, QFForm.atoms, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨h1, h2, h3⟩ := ha₁ a hmem
        exact ⟨Nat.le_trans h1 hpow₁, fun p hp => Nat.le_trans (h2 p hp) hpow₁, Nat.le_trans h3 hle₁⟩
      · obtain ⟨h1, h2, h3⟩ := ha₂ a hmem
        exact ⟨Nat.le_trans h1 hpow₂, fun p hp => Nat.le_trans (h2 p hp) hpow₂, Nat.le_trans h3 hle₂⟩
    · simp only [toPrenexAux, ↓reduceIte, QFForm.atoms, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨h1, h2, h3⟩ := ha₁ a hmem
        exact ⟨Nat.le_trans h1 hpow₁, fun p hp => Nat.le_trans (h2 p hp) hpow₁, Nat.le_trans h3 hle₁⟩
      · obtain ⟨h1, h2, h3⟩ := ha₂ a hmem
        exact ⟨Nat.le_trans h1 hpow₂, fun p hp => Nat.le_trans (h2 p hp) hpow₂, Nat.le_trans h3 hle₂⟩
  | ex v φ ih =>
    intro ren fresh pol
    obtain ⟨hdp, ha⟩ := ih (fun u => if u = v then fresh else ren u) (fresh + 1) pol
    have hle : φ.bitSize ≤ (PresForm.ex v φ).bitSize := by simp [PresForm.bitSize]
    have hpow : 2 ^ φ.bitSize ≤ 2 ^ (PresForm.ex v φ).bitSize :=
      Nat.pow_le_pow_right (by omega) hle
    exact ⟨Nat.le_trans hdp hpow, fun a hmem =>
      let ⟨h1, h2, h3⟩ := ha a hmem
      ⟨Nat.le_trans h1 hpow, fun p hp => Nat.le_trans (h2 p hp) hpow, Nat.le_trans h3 hle⟩⟩
  | all v φ ih =>
    intro ren fresh pol
    obtain ⟨hdp, ha⟩ := ih (fun u => if u = v then fresh else ren u) (fresh + 1) pol
    have hle : φ.bitSize ≤ (PresForm.all v φ).bitSize := by simp [PresForm.bitSize]
    have hpow : 2 ^ φ.bitSize ≤ 2 ^ (PresForm.all v φ).bitSize :=
      Nat.pow_le_pow_right (by omega) hle
    exact ⟨Nat.le_trans hdp hpow, fun a hmem =>
      let ⟨h1, h2, h3⟩ := ha a hmem
      ⟨Nat.le_trans h1 hpow, fun p hp => Nat.le_trans (h2 p hp) hpow, Nat.le_trans h3 hle⟩⟩

/-- Parameter bounds specialized to `toPrenexNNF φ`. -/
theorem toPrenexNNF_param_bounds (φ : PresForm) :
    (toPrenexNNF φ).matrix.divProd ≤ 2 ^ φ.bitSize ∧
    (∀ a ∈ (toPrenexNNF φ).matrix.atoms,
      a.term.const.natAbs ≤ 2 ^ φ.bitSize ∧
      (∀ p ∈ a.term.coeffs, p.2.natAbs ≤ 2 ^ φ.bitSize) ∧
      a.term.coeffs.length ≤ φ.bitSize) :=
  toPrenexAux_param_bounds φ id φ.varBound true

/-! ## Section 6: Exact `ℕ ↔ ℤ` Presburger Translation (`NatPresForm`) -/

/-- Affine linear term over `ℕ`: `const + ∑ a_i x_i`. -/
structure NatTerm where
  -- Constant natural-number offset.
  const : ℕ
  -- Association list of `(variable, natural-number coefficient)` pairs.
  coeffs : List (ℕ × ℕ)
  deriving DecidableEq, Repr

namespace NatTerm

/-- Evaluate a `NatTerm` under `ρ : ℕ → ℕ`. -/
def eval (t : NatTerm) (ρ : ℕ → ℕ) : ℕ :=
  t.const + (t.coeffs.map fun p => p.2 * ρ p.1).sum

/-- Constant term over `ℕ`. -/
def ofConst (c : ℕ) : NatTerm := ⟨c, []⟩

/-- Single variable term over `ℕ`. -/
def var (v : ℕ) : NatTerm := ⟨0, [(v, 1)]⟩

/-- Convert a `NatTerm` into an integer `LinTerm`. -/
def toInt (t : NatTerm) : LinTerm :=
  ⟨(t.const : ℤ), t.coeffs.map fun p => (p.1, (p.2 : ℤ))⟩

/-- Bit-encoding size of a `NatTerm`. -/
def bitSize (t : NatTerm) : ℕ :=
  1 + (Nat.log2 t.const + 1) + (t.coeffs.map fun p => Nat.log2 p.2 + 2).sum

/-- Converting `NatTerm` to `LinTerm` preserves exact evaluation. -/
@[simp] theorem eval_toInt (t : NatTerm) (ρ : ℕ → ℕ) :
    t.toInt.eval (fun v => (ρ v : ℤ)) = (t.eval ρ : ℤ) := by
  simp only [toInt, LinTerm.eval, eval, Nat.cast_add]
  congr 1
  induction t.coeffs with
  | nil => simp [evalCoeffs]
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    simp [evalCoeffs, ih]

end NatTerm

/-- Atomic predicates of first-order Presburger arithmetic over `(ℕ, +, <, =)`. -/
inductive NatAtom where
  -- Strict inequality `s < t`.
  | lt (s t : NatTerm)
  -- Equality `s = t`.
  | eq (s t : NatTerm)
  deriving DecidableEq, Repr

namespace NatAtom

/-- Semantics of `NatAtom` over `ℕ`. -/
def eval : NatAtom → (ℕ → ℕ) → Prop
  | lt s t, ρ => s.eval ρ < t.eval ρ
  | eq s t, ρ => s.eval ρ = t.eval ρ

/-- Bit-encoding size of a `NatAtom`. -/
def bitSize : NatAtom → ℕ
  | lt s t => 1 + s.bitSize + t.bitSize
  | eq s t => 1 + s.bitSize + t.bitSize

end NatAtom

/-- First-order Presburger arithmetic over `(ℕ, +, <, =)`. -/
inductive NatPresForm where
  -- Logical truth `⊤`.
  | top
  -- Logical falsehood `⊥`.
  | bot
  -- Atomic arithmetic predicate over `ℕ`.
  | atom (a : NatAtom)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : NatPresForm)
  -- Disjunction `φ ∨ ψ`.
  | or (φ ψ : NatPresForm)
  -- Negation `¬φ`.
  | neg (φ : NatPresForm)
  -- Existential quantification `∃ x_v ∈ ℕ, φ`.
  | ex (v : ℕ) (φ : NatPresForm)
  -- Universal quantification `∀ x_v ∈ ℕ, φ`.
  | all (v : ℕ) (φ : NatPresForm)
  deriving DecidableEq, Repr

namespace NatPresForm

/-- First-order semantics of `NatPresForm` over `ℕ`. -/
def eval : NatPresForm → (ℕ → ℕ) → Prop
  | top, _ => True
  | bot, _ => False
  | atom a, ρ => a.eval ρ
  | and φ ψ, ρ => φ.eval ρ ∧ ψ.eval ρ
  | or φ ψ, ρ => φ.eval ρ ∨ ψ.eval ρ
  | neg φ, ρ => ¬φ.eval ρ
  | ex v φ, ρ => ∃ n : ℕ, φ.eval (updateNatEnv ρ v n)
  | all v φ, ρ => ∀ n : ℕ, φ.eval (updateNatEnv ρ v n)

/-- Implication `φ → ψ` over `ℕ`. -/
def imp (φ ψ : NatPresForm) : NatPresForm := .or (.neg φ) ψ

/-- Non-strict inequality `s ≤ t` over `ℕ` (`¬(t < s)`). -/
def le (s t : NatTerm) : NatPresForm := .neg (.atom (.lt t s))

/-- Bit-encoding size of a `NatPresForm`. -/
def bitSize : NatPresForm → ℕ
  | top => 1
  | bot => 1
  | atom a => 1 + a.bitSize
  | and φ ψ => 1 + φ.bitSize + ψ.bitSize
  | or φ ψ => 1 + φ.bitSize + ψ.bitSize
  | neg φ => 1 + φ.bitSize
  | ex _ φ => 1 + φ.bitSize
  | all _ φ => 1 + φ.bitSize

/-- Quantifier count of a `NatPresForm`. -/
def qCount : NatPresForm → ℕ
  | top => 0
  | bot => 0
  | atom _ => 0
  | and φ ψ => φ.qCount + ψ.qCount
  | or φ ψ => φ.qCount + ψ.qCount
  | neg φ => φ.qCount
  | ex _ φ => 1 + φ.qCount
  | all _ φ => 1 + φ.qCount

/-- Integer guard `0 ≤ x_v`. -/
def geZeroGuard (v : ℕ) : PresForm :=
  PresForm.le (LinTerm.ofConst 0) (LinTerm.var v)

/-- Integer guard `x_v < 0`. -/
def ltZeroGuard (v : ℕ) : PresForm :=
  PresForm.lt (LinTerm.var v) (LinTerm.ofConst 0)

/-- Translate a `NatPresForm` over `(ℕ, +, <, =)` into an equivalent guarded `PresForm` over `ℤ`. -/
def natToIntPres : NatPresForm → PresForm
  | top => .top
  | bot => .bot
  | atom (.lt s t) => PresForm.lt s.toInt t.toInt
  | atom (.eq s t) => PresForm.eq s.toInt t.toInt
  | and φ ψ => .and φ.natToIntPres ψ.natToIntPres
  | or φ ψ => .or φ.natToIntPres ψ.natToIntPres
  | neg φ => .neg φ.natToIntPres
  | ex v φ => .ex v (.and (geZeroGuard v) φ.natToIntPres)
  | all v φ => .all v (.or (ltZeroGuard v) φ.natToIntPres)

/-- Exact semantic equivalence between `(ℕ, +, <, =)` truth and guarded `(ℤ, +, <, ∣)` truth. -/
theorem evalPres_natToIntPres_iff (φ : NatPresForm) (ρ : ℕ → ℕ) :
    φ.natToIntPres.eval (fun v => (ρ v : ℤ)) ↔ φ.eval ρ := by
  induction φ generalizing ρ with
  | top => rfl
  | bot => rfl
  | atom a =>
    cases a with
    | lt s t =>
      simp only [natToIntPres, PresForm.eval_lt, NatTerm.eval_toInt, eval, NatAtom.eval]
      exact Int.ofNat_lt
    | eq s t =>
      simp only [natToIntPres, PresForm.eval_eq, NatTerm.eval_toInt, eval, NatAtom.eval]
      exact Int.ofNat_inj
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ ρ) (ih₂ ρ)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ ρ) (ih₂ ρ)
  | neg φ ih => exact not_congr (ih ρ)
  | ex v φ ih =>
    simp only [natToIntPres, PresForm.eval, geZeroGuard, PresForm.eval_le, LinTerm.eval_ofConst,
      LinTerm.eval_var, updateEnv_same, eval]
    constructor
    · rintro ⟨z, hz, hφ⟩
      lift z to ℕ using hz
      refine ⟨z, (ih (updateNatEnv ρ v z)).mp ?_⟩
      rwa [coe_updateNatEnv]
    · rintro ⟨n, hφ⟩
      refine ⟨(n : ℤ), Int.natCast_nonneg n, ?_⟩
      rw [← coe_updateNatEnv]
      exact (ih (updateNatEnv ρ v n)).mpr hφ
  | all v φ ih =>
    simp only [natToIntPres, PresForm.eval, ltZeroGuard, PresForm.eval_lt, LinTerm.eval_ofConst,
      LinTerm.eval_var, updateEnv_same, eval]
    constructor
    · intro h n
      rcases h (n : ℤ) with hlt | hφ
      · exact absurd hlt (by omega)
      · rw [← coe_updateNatEnv] at hφ
        exact (ih (updateNatEnv ρ v n)).mp hφ
    · intro h z
      by_cases hz : z < 0
      · exact Or.inl hz
      · right
        have hnn : 0 ≤ z := by omega
        lift z to ℕ using hnn
        rw [← coe_updateNatEnv]
        exact (ih (updateNatEnv ρ v z)).mpr (h z)

/-- `natToIntPres` preserves quantifier count identically. -/
theorem qCount_natToIntPres (φ : NatPresForm) :
    φ.natToIntPres.qCount = φ.qCount := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a => cases a <;> rfl
  | and φ ψ ih₁ ih₂ => simp [natToIntPres, PresForm.qCount, qCount, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [natToIntPres, PresForm.qCount, qCount, ih₁, ih₂]
  | neg φ ih => simp [natToIntPres, PresForm.qCount, qCount, ih]
  | ex v φ ih => simp [natToIntPres, PresForm.qCount, qCount, geZeroGuard, PresForm.le, ih]
  | all v φ ih => simp [natToIntPres, PresForm.qCount, qCount, ltZeroGuard, PresForm.lt, ih]

/-- Linear bit-size bound on `natToIntPres`: `(natToIntPres φ).bitSize ≤ 16 * φ.bitSize`. -/
theorem bitSize_natToIntPres_le (φ : NatPresForm) :
    φ.natToIntPres.bitSize ≤ 16 * φ.bitSize := by
  have hsub : ∀ s t : NatTerm, (s.toInt.sub t.toInt).bitSize ≤ 2 * (s.bitSize + t.bitSize) + 4 := by
    intro s t
    -- Bound constant and coefficient list lengths/bits.
    have hnorm_sum : ∀ cs : List (ℕ × ℤ),
        ((normalizeCoeffs cs).map (fun p => Nat.log2 p.2.natAbs + 2)).sum ≤
          (cs.map fun p => Nat.log2 p.2.natAbs + 2).sum := by
      intro cs
      have hlog_add : ∀ a b : ℤ,
          Nat.log2 (a + b).natAbs + 2 ≤ (Nat.log2 a.natAbs + 2) + (Nat.log2 b.natAbs + 2) := by
        intro a b
        have h1 : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
        have h2 : a.natAbs < 2 ^ (Nat.log2 a.natAbs + 1) := lt_two_pow_log2_succ _
        have h3 : b.natAbs < 2 ^ (Nat.log2 b.natAbs + 1) := lt_two_pow_log2_succ _
        have h4 : (a + b).natAbs < 2 ^ (max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 2) := by
          have ha : 2 ^ (Nat.log2 a.natAbs + 1) ≤ 2 ^ (max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hb : 2 ^ (Nat.log2 b.natAbs + 1) ≤ 2 ^ (max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hpow : 2 ^ (max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 2) =
              2 * 2 ^ (max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 1) := by
            rw [Nat.pow_succ]; ring
          omega
        by_cases hz : (a + b).natAbs = 0
        · simp [hz]; omega
        · have hlog := Nat.log2_lt hz |>.mpr h4
          omega
      have hins : ∀ v a l,
          ((insertCoeff v a l).map fun p => Nat.log2 p.2.natAbs + 2).sum ≤
            (Nat.log2 a.natAbs + 2) + (l.map fun p => Nat.log2 p.2.natAbs + 2).sum := by
        intro v a l
        induction l with
        | nil => simp only [insertCoeff]; split_ifs <;> simp
        | cons p rest ihr =>
          rcases p with ⟨w, b⟩
          simp only [insertCoeff]
          split_ifs with hlt ha heq hsum
          · simp
          · simp
          · simp; omega
          · simp only [List.map_cons, List.sum_cons]
            have := hlog_add a b; omega
          · simp only [List.map_cons, List.sum_cons]; omega
      induction cs with
      | nil => simp [normalizeCoeffs]
      | cons p rest ih =>
        rcases p with ⟨v, a⟩
        simp only [normalizeCoeffs, List.foldr_cons, List.map_cons, List.sum_cons]
        exact Nat.le_trans (hins v a _) (Nat.add_le_add_left ih _)
    have hconst : Nat.log2 ((s.const : ℤ) + -(t.const : ℤ)).natAbs ≤
        Nat.log2 s.const + Nat.log2 t.const + 2 := by
      have h1 : ((s.const : ℤ) + -(t.const : ℤ)).natAbs ≤ s.const + t.const := by
        have := Int.natAbs_add_le (s.const : ℤ) (-(t.const : ℤ)); simpa using this
      have h2 : s.const < 2 ^ (Nat.log2 s.const + 1) := lt_two_pow_log2_succ _
      have h3 : t.const < 2 ^ (Nat.log2 t.const + 1) := lt_two_pow_log2_succ _
      have h4 : ((s.const : ℤ) + -(t.const : ℤ)).natAbs <
          2 ^ (Nat.log2 s.const + Nat.log2 t.const + 2) := by
        have ha : 2 ^ (Nat.log2 s.const + 1) ≤ 2 ^ (Nat.log2 s.const + Nat.log2 t.const + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hb : 2 ^ (Nat.log2 t.const + 1) ≤ 2 ^ (Nat.log2 s.const + Nat.log2 t.const + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ (Nat.log2 s.const + Nat.log2 t.const + 2) =
            2 * 2 ^ (Nat.log2 s.const + Nat.log2 t.const + 1) := by rw [Nat.pow_succ]; ring
        omega
      by_cases hz : ((s.const : ℤ) + -(t.const : ℤ)).natAbs = 0
      · simp [hz]
      · exact Nat.le_of_lt ((Nat.log2_lt hz).mpr h4)
    have hmap_s : ((s.toInt.coeffs).map fun p => Nat.log2 p.2.natAbs + 2).sum =
        (s.coeffs.map fun p => Nat.log2 p.2 + 2).sum := by
      simp only [NatTerm.toInt]
      induction s.coeffs with
      | nil => rfl
      | cons p rest ih => simp only [List.map_cons, List.sum_cons, Int.natAbs_natCast, ih]
    have hmap_t : ((t.toInt.neg.coeffs).map fun p => Nat.log2 p.2.natAbs + 2).sum =
        (t.coeffs.map fun p => Nat.log2 p.2 + 2).sum := by
      simp only [NatTerm.toInt, LinTerm.neg, negCoeffs]
      induction t.coeffs with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, Int.natAbs_neg, Int.natAbs_natCast, ih]
    simp only [LinTerm.sub, LinTerm.add, LinTerm.neg, LinTerm.bitSize, NatTerm.toInt]
    have hns := hnorm_sum (s.toInt.coeffs ++ t.toInt.neg.coeffs)
    simp only [NatTerm.toInt, LinTerm.neg, List.map_append, List.sum_append] at hns
    simp only [NatTerm.toInt] at hmap_s
    simp only [NatTerm.toInt, LinTerm.neg] at hmap_t
    rw [hmap_s, hmap_t] at hns
    simp only [NatTerm.bitSize]
    omega
  have hle_sub : ∀ s t : NatTerm,
      ((s.toInt.sub t.toInt).addConst (-1)).bitSize ≤ 2 * (s.bitSize + t.bitSize) + 6 := by
    intro s t
    have hs := hsub s t
    have hinc : ∀ c : ℤ, Nat.log2 (c + -1).natAbs ≤ Nat.log2 c.natAbs + 2 := by
      intro c
      have h1 : (c + -1).natAbs ≤ c.natAbs + 1 := by
        have := Int.natAbs_add_le c (-1); simpa using this
      have h2 : c.natAbs < 2 ^ (Nat.log2 c.natAbs + 1) := lt_two_pow_log2_succ _
      have h3 : 1 ≤ 2 ^ (Nat.log2 c.natAbs + 1) := Nat.one_le_two_pow
      have h4 : (c + -1).natAbs < 2 ^ (Nat.log2 c.natAbs + 2) := by
        have hp : 2 ^ (Nat.log2 c.natAbs + 2) = 2 * 2 ^ (Nat.log2 c.natAbs + 1) := by
          rw [Nat.pow_succ]; ring
        omega
      by_cases hz : (c + -1).natAbs = 0
      · simp [hz]
      · exact Nat.le_of_lt ((Nat.log2_lt hz).mpr h4)
    simp only [LinTerm.addConst, LinTerm.bitSize] at hs ⊢
    have := hinc (s.toInt.sub t.toInt).const
    omega
  induction φ with
  | top => simp [natToIntPres, PresForm.bitSize, bitSize]
  | bot => simp [natToIntPres, PresForm.bitSize, bitSize]
  | atom a =>
    cases a with
    | lt s t =>
      have hs := hsub s t
      have hsb : 2 ≤ s.bitSize := by simp [NatTerm.bitSize]; omega
      have htb : 2 ≤ t.bitSize := by simp [NatTerm.bitSize]; omega
      simp only [natToIntPres, PresForm.lt, PresForm.bitSize, LinAtom.bitSize, bitSize,
        NatAtom.bitSize]
      omega
    | eq s t =>
      have h1 := hle_sub s t
      have h2 := hle_sub t s
      have hsb : 2 ≤ s.bitSize := by simp [NatTerm.bitSize]; omega
      have htb : 2 ≤ t.bitSize := by simp [NatTerm.bitSize]; omega
      simp only [natToIntPres, PresForm.eq, PresForm.le, PresForm.bitSize, LinAtom.bitSize,
        bitSize, NatAtom.bitSize]
      omega
  | and φ ψ ih₁ ih₂ =>
    simp only [natToIntPres, PresForm.bitSize, bitSize]; omega
  | or φ ψ ih₁ ih₂ =>
    simp only [natToIntPres, PresForm.bitSize, bitSize]; omega
  | neg φ ih =>
    simp only [natToIntPres, PresForm.bitSize, bitSize]; omega
  | ex v φ ih =>
    have hg : (geZeroGuard v).bitSize ≤ 10 := by
      simp [geZeroGuard, PresForm.le, PresForm.bitSize, LinAtom.bitSize, LinTerm.bitSize,
        LinTerm.sub, LinTerm.add, LinTerm.neg, LinTerm.ofConst, LinTerm.var, LinTerm.addConst,
        normalizeCoeffs, insertCoeff, negCoeffs]
      decide
    simp only [natToIntPres, PresForm.bitSize, bitSize]
    omega
  | all v φ ih =>
    have hg : (ltZeroGuard v).bitSize ≤ 10 := by
      simp [ltZeroGuard, PresForm.lt, PresForm.bitSize, LinAtom.bitSize, LinTerm.bitSize,
        LinTerm.sub, LinTerm.add, LinTerm.neg, LinTerm.ofConst, LinTerm.var,
        normalizeCoeffs, insertCoeff, negCoeffs]
      decide
    simp only [natToIntPres, PresForm.bitSize, bitSize]
    omega

end NatPresForm

end PNP.Berman80LinearFormulaCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt
import PNP.PigeonholeTreeResolution

/-!
# Weakly Linear CNF Formulas, Restriction Potential, & Walk Thresholds (SCH10 §1 & §3)

Formalizes the foundational data structures, cleanliness invariants, restriction operators,
degree bounds, potential inequality, and exact integer walk thresholds from Section 1 and
Section 3 of Dominik Scheder, *Unsatisfiable Linear CNF Formulas Are Large and Complex*
(`https://arxiv.org/abs/0905.1587`, STACS 2010, `https://doi.org/10.4230/LIPIcs.STACS.2010.2490`):

1. **Clean Clauses, `k`-CNFs, Linearity, & Weak Linearity (`Section 1`):**
   - `clauseIsClean` enforces `(c.map Lit.var).Nodup` over `PigeonholeTreeResolution.Clause n`,
     forbidding both duplicate literals and complementary literal pairs in the same clause.
   - `IsKClause`, `IsKCNF`, `IsLinearCNF`, `IsWeaklyLinearCNF`, `IsBLinearCNF`, and
     `IsWeaklyBLinearCNF`, comparing distinct clauses by `c₁.toFinset ≠ c₂.toFinset`.
2. **Set-CNF Representation & Partial-Assignment Restriction (`Section 2`):**
   - `cnfToClauseFinsets`, `restrictClauseSetVar`, and `restrictClauseSetByAssign`, preserving
     cleanliness, cardinality bounds, linearity, and weak linearity.
3. **`(k - 1)`-Clause Degree Growth & Potential Inequality (`Section 3`):**
   - `degKMinusOne k x G` (`d_{k-1}(x, G)`) satisfies `≤ +2` step growth for weakly linear CNFs
     and `≤ +1` for linear CNFs, with `decide`-verified `+2` weakly linear, `+1` linear, and
     `+3` non-weakly-linear controls.
   - `formulaWeight k G` (`w(G) = ∑_{|C| ≤ k-2} 2^{k - |C|}`) satisfies the one-step branching
     inequality `w(G[y ↦ 0]) + w(G[y ↦ 1]) ≤ 2 * w(G) + 4 * d_{k-1}(y, G)` (`Lemma 3.1` core).
4. **Exact Integer Walk Threshold `[SCH10-E1]` (`Section 4`):**
   - Defines `lFloor k = ⌊√(2^{k-2})⌋` and exact `lTight k = max {ℓ | ℓ(ℓ - 1) ≤ 2^{k-2}}`,
     proving feasibility, maximality, `k < lTight k` for all `k ≥ 9`, the `k = 9 → ℓ = 11`
     odd-`k` witness (`2 * 12 * 11 = 264 > 256`), and `k ≤ 7` vacuity (`lTight k < k`).
-/

set_option autoImplicit false

namespace PNP.WeaklyLinearResolutionCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution

/-! ## Section 1: Clean Clauses, `k`-CNFs, Linearity, and Weak Linearity -/

/-- Negate a literal (`sign` flipped, `var` unchanged). -/
def litNegate {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Negating a literal twice recovers the original literal. -/
@[simp] theorem litNegate_litNegate {n : Nat} (l : Lit n) :
    litNegate (litNegate l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

/-- Negating a literal preserves its underlying variable index. -/
@[simp] theorem litNegate_var {n : Nat} (l : Lit n) :
    (litNegate l).var = l.var := rfl

/-- Evaluating the negated literal gives the Boolean negation of `l.eval a`. -/
@[simp] theorem litNegate_eval {n : Nat} (l : Lit n) (a : Assignment n) :
    (litNegate l).eval a = !l.eval a := by
  rcases l with ⟨v, b⟩
  cases ha : a v <;> cases b <;> simp [litNegate, Lit.eval, ha]

/-- A list clause is clean when its variable list has no duplicates, forbidding both
repeated literals and complementary literals `x, ¬x`. -/
def clauseIsClean {n : Nat} (c : Clause n) : Prop :=
  (c.map Lit.var).Nodup

instance decidableClauseIsClean {n : Nat} (c : Clause n) : Decidable (clauseIsClean c) :=
  inferInstanceAs (Decidable (c.map Lit.var).Nodup)

/-- Variable set `vbl(c)` of a list clause as a `Finset (Fin n)`. -/
def clauseVars {n : Nat} (c : Clause n) : Finset (Fin n) :=
  (c.map Lit.var).toFinset

/-- Literal set of a list clause as a `Finset (Lit n)`. -/
def clauseLitSet {n : Nat} (c : Clause n) : Finset (Lit n) :=
  c.toFinset

/-- Every clean clause has no duplicate literals. -/
theorem clauseIsClean_nodup {n : Nat} {c : Clause n} (hc : clauseIsClean c) : c.Nodup :=
  List.Nodup.of_map Lit.var hc

/-- In a clean clause, two literals with the same variable must be equal. -/
theorem clauseIsClean_var_inj {n : Nat} {c : Clause n} (hc : clauseIsClean c)
    {l₁ l₂ : Lit n} (h₁ : l₁ ∈ c) (h₂ : l₂ ∈ c) (hv : l₁.var = l₂.var) : l₁ = l₂ := by
  induction c with
  | nil => cases h₁
  | cons l ls ih =>
      simp only [clauseIsClean, List.map_cons, List.nodup_cons, List.mem_map] at hc
      rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
        rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact False.elim (hc.1 ⟨l₂, h₂', hv.symm⟩)
      · exact False.elim (hc.1 ⟨l₁, h₁', hv⟩)
      · exact ih hc.2 h₁' h₂'

/-- A clean clause cannot contain both a literal and its negation. -/
theorem clauseIsClean_no_negate {n : Nat} {c : Clause n} (hc : clauseIsClean c)
    {l : Lit n} (hl : l ∈ c) : litNegate l ∉ c := by
  intro hneg
  have heq := clauseIsClean_var_inj hc hl hneg rfl
  rcases l with ⟨v, b⟩
  cases b <;> cases heq

/-- The literal finset of a clean clause has cardinality equal to `c.length`. -/
theorem clauseIsClean_litSet_card {n : Nat} {c : Clause n} (hc : clauseIsClean c) :
    (clauseLitSet c).card = c.length :=
  List.toFinset_card_of_nodup (clauseIsClean_nodup hc)

/-- The variable finset of a clean clause has cardinality equal to `c.length`. -/
theorem clauseIsClean_vars_card {n : Nat} {c : Clause n} (hc : clauseIsClean c) :
    (clauseVars c).card = c.length := by
  dsimp only [clauseVars]
  rw [List.toFinset_card_of_nodup hc, List.length_map]

/-- Membership in `clauseVars c` holds iff some literal in `c` has that variable. -/
theorem mem_clauseVars_iff {n : Nat} {c : Clause n} {v : Fin n} :
    v ∈ clauseVars c ↔ ∃ l ∈ c, l.var = v := by
  simp only [clauseVars, List.mem_toFinset, List.mem_map]

/-- Membership in `clauseLitSet c` holds iff `l ∈ c`. -/
@[simp] theorem mem_clauseLitSet_iff {n : Nat} {c : Clause n} {l : Lit n} :
    l ∈ clauseLitSet c ↔ l ∈ c :=
  List.mem_toFinset

/-- Predicate asserting that `c` is a clean `k`-clause (`|c.toFinset| = k`). -/
def IsKClause {n : Nat} (k : Nat) (c : Clause n) : Prop :=
  clauseIsClean c ∧ c.toFinset.card = k

instance decidableIsKClause {n : Nat} (k : Nat) (c : Clause n) : Decidable (IsKClause k c) :=
  inferInstanceAs (Decidable (clauseIsClean c ∧ c.toFinset.card = k))

/-- Predicate asserting that every clause in `F` is a clean `k`-clause. -/
def IsKCNF {n : Nat} (k : Nat) (F : CNF n) : Prop :=
  ∀ c ∈ F, IsKClause k c

instance decidableIsKCNF {n : Nat} (k : Nat) (F : CNF n) : Decidable (IsKCNF k F) :=
  inferInstanceAs (Decidable (∀ c ∈ F, IsKClause k c))

/-- Every clause in a `IsKCNF k F` has length `k`. -/
theorem IsKClause.length_eq {n k : Nat} {c : Clause n} (hc : IsKClause k c) :
    c.length = k := by
  rw [← clauseIsClean_litSet_card hc.1]
  exact hc.2

/-- A CNF formula is `b`-linear if every clause is clean and any two clauses with
distinct literal sets share at most `b` variables. -/
def IsBLinearCNF {n : Nat} (b : Nat) (F : CNF n) : Prop :=
  (∀ c ∈ F, clauseIsClean c) ∧
    ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁.toFinset ≠ c₂.toFinset →
      (clauseVars c₁ ∩ clauseVars c₂).card ≤ b

instance decidableIsBLinearCNF {n : Nat} (b : Nat) (F : CNF n) : Decidable (IsBLinearCNF b F) :=
  inferInstanceAs (Decidable ((∀ c ∈ F, clauseIsClean c) ∧
    ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁.toFinset ≠ c₂.toFinset →
      (clauseVars c₁ ∩ clauseVars c₂).card ≤ b))

/-- A CNF formula is weakly `b`-linear if every clause is clean and any two clauses with
distinct literal sets share at most `b` literals. -/
def IsWeaklyBLinearCNF {n : Nat} (b : Nat) (F : CNF n) : Prop :=
  (∀ c ∈ F, clauseIsClean c) ∧
    ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁.toFinset ≠ c₂.toFinset →
      (clauseLitSet c₁ ∩ clauseLitSet c₂).card ≤ b

instance decidableIsWeaklyBLinearCNF {n : Nat} (b : Nat) (F : CNF n) :
    Decidable (IsWeaklyBLinearCNF b F) :=
  inferInstanceAs (Decidable ((∀ c ∈ F, clauseIsClean c) ∧
    ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁.toFinset ≠ c₂.toFinset →
      (clauseLitSet c₁ ∩ clauseLitSet c₂).card ≤ b))

/-- A CNF formula is linear (`1`-linear) if distinct clauses share at most `1` variable. -/
def IsLinearCNF {n : Nat} (F : CNF n) : Prop :=
  IsBLinearCNF 1 F

instance decidableIsLinearCNF {n : Nat} (F : CNF n) : Decidable (IsLinearCNF F) :=
  inferInstanceAs (Decidable (IsBLinearCNF 1 F))

/-- A CNF formula is weakly linear (`1`-weakly linear) if distinct clauses share at most
`1` literal. -/
def IsWeaklyLinearCNF {n : Nat} (F : CNF n) : Prop :=
  IsWeaklyBLinearCNF 1 F

instance decidableIsWeaklyLinearCNF {n : Nat} (F : CNF n) : Decidable (IsWeaklyLinearCNF F) :=
  inferInstanceAs (Decidable (IsWeaklyBLinearCNF 1 F))

/-- Every `b`-linear CNF is weakly `b`-linear. -/
theorem IsBLinearCNF.isWeaklyBLinearCNF {n b : Nat} {F : CNF n} (hF : IsBLinearCNF b F) :
    IsWeaklyBLinearCNF b F := by
  refine ⟨hF.1, fun c₁ hc₁ c₂ hc₂ hne => ?_⟩
  have hclean₁ := hF.1 c₁ hc₁
  have hsub : (clauseLitSet c₁ ∩ clauseLitSet c₂).image Lit.var ⊆
      clauseVars c₁ ∩ clauseVars c₂ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
    rw [Finset.mem_inter] at hl ⊢
    exact ⟨mem_clauseVars_iff.mpr ⟨l, List.mem_toFinset.mp hl.1, rfl⟩,
      mem_clauseVars_iff.mpr ⟨l, List.mem_toFinset.mp hl.2, rfl⟩⟩
  have hinj : Set.InjOn Lit.var (↑(clauseLitSet c₁ ∩ clauseLitSet c₂) : Set (Lit n)) := by
    intro l₁ hl₁ l₂ hl₂ heqv
    rw [Finset.mem_coe, Finset.mem_inter, mem_clauseLitSet_iff] at hl₁ hl₂
    exact clauseIsClean_var_inj hclean₁ hl₁.1 hl₂.1 heqv
  have hcard : (clauseLitSet c₁ ∩ clauseLitSet c₂).card =
      ((clauseLitSet c₁ ∩ clauseLitSet c₂).image Lit.var).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  exact le_trans (Finset.card_le_card hsub) (hF.2 c₁ hc₁ c₂ hc₂ hne)

/-- Every linear CNF is weakly linear. -/
theorem IsLinearCNF.isWeaklyLinearCNF {n : Nat} {F : CNF n} (hF : IsLinearCNF F) :
    IsWeaklyLinearCNF F :=
  IsBLinearCNF.isWeaklyBLinearCNF hF

/-! ## Section 2: Set-CNF Representation & Partial-Assignment Restriction -/

/-- A `Finset (Lit n)` clause is clean if no two literals share the same variable. -/
def clauseSetIsClean {n : Nat} (C : Finset (Lit n)) : Prop :=
  ∀ ⦃l₁ l₂ : Lit n⦄, l₁ ∈ C → l₂ ∈ C → l₁.var = l₂.var → l₁ = l₂

/-- Variable set `C.image Lit.var` of a `Finset (Lit n)` clause. -/
def clauseSetVars {n : Nat} (C : Finset (Lit n)) : Finset (Fin n) :=
  C.image Lit.var

/-- Cleanliness transfers from `Clause n` to `c.toFinset`. -/
theorem clauseIsClean_toFinset {n : Nat} {c : Clause n} (hc : clauseIsClean c) :
    clauseSetIsClean c.toFinset := fun _ _ h₁ h₂ hv =>
  clauseIsClean_var_inj hc (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) hv

/-- Cleanliness of `clauseSetIsClean` is inherited by arbitrary subsets. -/
theorem clauseSetIsClean_subset {n : Nat} {C₁ C₂ : Finset (Lit n)}
    (hsub : C₁ ⊆ C₂) (hc : clauseSetIsClean C₂) : clauseSetIsClean C₁ :=
  fun _ _ h₁ h₂ hv => hc (hsub h₁) (hsub h₂) hv

/-- Erasing a literal preserves `clauseSetIsClean`. -/
theorem clauseSetIsClean_erase {n : Nat} {C : Finset (Lit n)} (hc : clauseSetIsClean C)
    (l : Lit n) : clauseSetIsClean (C.erase l) :=
  clauseSetIsClean_subset (Finset.erase_subset l C) hc

/-- Filtering literals preserves `clauseSetIsClean`. -/
theorem clauseSetIsClean_filter {n : Nat} {C : Finset (Lit n)} (hc : clauseSetIsClean C)
    (p : Lit n → Bool) : clauseSetIsClean (C.filter (fun l => p l = true)) :=
  clauseSetIsClean_subset (Finset.filter_subset _ C) hc

/-- A clean `Finset (Lit n)` cannot contain both `l` and `litNegate l`. -/
theorem clauseSetIsClean_no_negate {n : Nat} {C : Finset (Lit n)} (hc : clauseSetIsClean C)
    {l : Lit n} (hl : l ∈ C) : litNegate l ∉ C := by
  intro hneg
  have heq := hc hl hneg rfl
  rcases l with ⟨v, b⟩
  cases b <;> cases heq

/-- Variable cardinality of a clean `Finset (Lit n)` equals its literal cardinality. -/
theorem clauseSetIsClean_vars_card {n : Nat} {C : Finset (Lit n)} (hc : clauseSetIsClean C) :
    (clauseSetVars C).card = C.card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ hv => hc h₁ h₂ hv

/-- Convert a list `CNF n` into its canonical set of clause finsets. -/
def cnfToClauseFinsets {n : Nat} (F : CNF n) : Finset (Finset (Lit n)) :=
  (F.map List.toFinset).toFinset

/-- Every clause in `cnfToClauseFinsets F` comes from some `c ∈ F` with `C = c.toFinset`. -/
theorem mem_cnfToClauseFinsets_iff {n : Nat} {F : CNF n} {C : Finset (Lit n)} :
    C ∈ cnfToClauseFinsets F ↔ ∃ c ∈ F, c.toFinset = C := by
  simp only [cnfToClauseFinsets, List.mem_toFinset, List.mem_map]

/-- Clause falsification in `Clause.falsifiedBy` depends only on `c.toFinset`. -/
theorem clause_falsifiedBy_toFinset_iff {n : Nat} (ρ : PartialAssign n) (c : Clause n) :
    c.falsifiedBy ρ = true ↔ ∀ l ∈ c.toFinset, ρ l.var = some (!l.sign) := by
  rw [Clause.falsifiedBy_iff]
  simp only [List.mem_toFinset]

/-- All clauses in a `Finset (Finset (Lit n))` are clean. -/
def IsCleanClauseSet {n : Nat} (G : Finset (Finset (Lit n))) : Prop :=
  ∀ C ∈ G, clauseSetIsClean C

/-- A `Finset (Finset (Lit n))` formula is `b`-linear if any two distinct clause sets share
at most `b` variables. -/
def IsBLinearClauseSet {n : Nat} (b : Nat) (G : Finset (Finset (Lit n))) : Prop :=
  IsCleanClauseSet G ∧
    ∀ C₁ ∈ G, ∀ C₂ ∈ G, C₁ ≠ C₂ → (clauseSetVars C₁ ∩ clauseSetVars C₂).card ≤ b

/-- A `Finset (Finset (Lit n))` formula is weakly `b`-linear if any two distinct clause sets
share at most `b` literals. -/
def IsWeaklyBLinearClauseSet {n : Nat} (b : Nat) (G : Finset (Finset (Lit n))) : Prop :=
  IsCleanClauseSet G ∧
    ∀ C₁ ∈ G, ∀ C₂ ∈ G, C₁ ≠ C₂ → (C₁ ∩ C₂).card ≤ b

/-- Linear set-CNF (`1`-linear). -/
abbrev IsLinearClauseSet {n : Nat} (G : Finset (Finset (Lit n))) : Prop :=
  IsBLinearClauseSet 1 G

/-- Weakly linear set-CNF (`1`-weakly linear). -/
abbrev IsWeaklyLinearClauseSet {n : Nat} (G : Finset (Finset (Lit n))) : Prop :=
  IsWeaklyBLinearClauseSet 1 G

/-- `IsKCNF k F` transfers to `cnfToClauseFinsets F` as clean size-`k` finsets. -/
theorem IsKCNF.toClauseFinsets {n k : Nat} {F : CNF n} (hF : IsKCNF k F) :
    ∀ C ∈ cnfToClauseFinsets F, clauseSetIsClean C ∧ C.card = k := by
  intro C hC
  rcases mem_cnfToClauseFinsets_iff.mp hC with ⟨c, hc, rfl⟩
  exact ⟨clauseIsClean_toFinset (hF c hc).1, (hF c hc).2⟩

/-- `IsBLinearCNF b F` transfers directly to `cnfToClauseFinsets F`. -/
theorem IsBLinearCNF.toClauseFinsets {n b : Nat} {F : CNF n} (hF : IsBLinearCNF b F) :
    IsBLinearClauseSet b (cnfToClauseFinsets F) := by
  refine ⟨fun C hC => ?_, fun C₁ h₁ C₂ h₂ hne => ?_⟩
  · rcases mem_cnfToClauseFinsets_iff.mp hC with ⟨c, hc, rfl⟩
    exact clauseIsClean_toFinset (hF.1 c hc)
  · rcases mem_cnfToClauseFinsets_iff.mp h₁ with ⟨c₁, hc₁, rfl⟩
    rcases mem_cnfToClauseFinsets_iff.mp h₂ with ⟨c₂, hc₂, rfl⟩
    have hv : ∀ c : Clause n, clauseSetVars c.toFinset = clauseVars c := by
      intro c; ext v
      simp only [clauseSetVars, clauseVars, Finset.mem_image, List.mem_toFinset, List.mem_map]
    rw [hv c₁, hv c₂]
    exact hF.2 c₁ hc₁ c₂ hc₂ hne

/-- `IsWeaklyBLinearCNF b F` transfers directly to `cnfToClauseFinsets F`. -/
theorem IsWeaklyBLinearCNF.toClauseFinsets {n b : Nat} {F : CNF n} (hF : IsWeaklyBLinearCNF b F) :
    IsWeaklyBLinearClauseSet b (cnfToClauseFinsets F) := by
  refine ⟨fun C hC => ?_, fun C₁ h₁ C₂ h₂ hne => ?_⟩
  · rcases mem_cnfToClauseFinsets_iff.mp hC with ⟨c, hc, rfl⟩
    exact clauseIsClean_toFinset (hF.1 c hc)
  · rcases mem_cnfToClauseFinsets_iff.mp h₁ with ⟨c₁, hc₁, rfl⟩
    rcases mem_cnfToClauseFinsets_iff.mp h₂ with ⟨c₂, hc₂, rfl⟩
    exact hF.2 c₁ hc₁ c₂ hc₂ hne

/-- Restrict a set-CNF `G` by setting variable `v` to Boolean `b`: delete satisfied clauses
(`⟨v, b⟩ ∈ C`) and remove falsified literal `⟨v, !b⟩` from remaining clauses. -/
def restrictClauseSetVar {n : Nat} (G : Finset (Finset (Lit n)))
    (v : Fin n) (b : Bool) : Finset (Finset (Lit n)) :=
  (G.filter (fun C => ⟨v, b⟩ ∉ C)).image (fun C => C.erase ⟨v, !b⟩)

/-- Boolean predicate checking whether clause finset `C` contains a literal satisfied by `ρ`. -/
def clauseSetIsSatBy {n : Nat} (ρ : PartialAssign n) (C : Finset (Lit n)) : Bool :=
  decide (∃ l ∈ C, ρ l.var = some l.sign)

/-- Restrict a set-CNF `G` by an arbitrary partial assignment `ρ`. -/
def restrictClauseSetByAssign {n : Nat} (G : Finset (Finset (Lit n)))
    (ρ : PartialAssign n) : Finset (Finset (Lit n)) :=
  (G.filter (fun C => !clauseSetIsSatBy ρ C)).image
    (fun C => C.filter (fun l => (ρ l.var).isNone))

/-- Restricting by `emptyAssign n` leaves `G` unchanged. -/
theorem restrictClauseSetByAssign_emptyAssign {n : Nat}
    (G : Finset (Finset (Lit n))) :
    restrictClauseSetByAssign G (emptyAssign n) = G := by
  ext C
  simp only [restrictClauseSetByAssign, Finset.mem_image, Finset.mem_filter,
    clauseSetIsSatBy, emptyAssign, Bool.not_eq_true', Option.isNone_none, Finset.filter_true]
  constructor
  · rintro ⟨C₀, ⟨hmem, _⟩, rfl⟩; exact hmem
  · intro hmem
    exact ⟨C, ⟨hmem, by simp⟩, rfl⟩

/-- If `C ∈ G` is falsified by `ρ`, then `∅` belongs to `restrictClauseSetByAssign G ρ`. -/
theorem empty_mem_restrictClauseSetByAssign_of_falsified {n : Nat}
    {G : Finset (Finset (Lit n))} {ρ : PartialAssign n} {C : Finset (Lit n)}
    (hC : C ∈ G) (hf : ∀ l ∈ C, ρ l.var = some (!l.sign)) :
    ∅ ∈ restrictClauseSetByAssign G ρ := by
  refine Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ?_⟩, ?_⟩
  · simp only [clauseSetIsSatBy, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
    intro l hl hsat
    rw [hf l hl] at hsat
    cases h : l.sign <;> simp [h] at hsat
  · ext l
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hl
    rw [hf l hl]
    simp

/-- Assigning an unassigned variable `v` (`ρ v = none`) commutes `restrictClauseSetByAssign`
with single-variable `restrictClauseSetVar`. -/
theorem restrictClauseSetByAssign_assignSet {n : Nat}
    (G : Finset (Finset (Lit n))) {ρ : PartialAssign n} {v : Fin n} {b : Bool}
    (hnone : ρ v = none) :
    restrictClauseSetByAssign G (assignSet ρ v b) =
      restrictClauseSetVar (restrictClauseSetByAssign G ρ) v b := by
  ext D
  simp only [restrictClauseSetByAssign, restrictClauseSetVar, Finset.mem_image, Finset.mem_filter,
    clauseSetIsSatBy, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · rintro ⟨C, ⟨hC, hunsat⟩, rfl⟩
    have hunsat_rho : ∀ l ∈ C, ρ l.var ≠ some l.sign := by
      intro l hl heq
      have hne : l.var ≠ v := fun h => by rw [h, hnone] at heq; cases heq
      exact hunsat l hl (by rw [assignSet_ne ρ hne]; exact heq)
    have hnotvb : ⟨v, b⟩ ∉ C.filter (fun l => (ρ l.var).isNone) := by
      intro hm
      have hvbC := (Finset.mem_filter.mp hm).1
      exact hunsat ⟨v, b⟩ hvbC (assignSet_self ρ v b)
    refine ⟨C.filter (fun l => (ρ l.var).isNone),
      ⟨⟨C, ⟨hC, hunsat_rho⟩, rfl⟩, hnotvb⟩, ?_⟩
    ext l
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hlC, hln⟩
      refine ⟨hlC, ?_⟩
      by_cases hlv : l.var = v
      · have hne_s : l.sign ≠ !b := fun hs => hne (by cases l; simp_all)
        have hs : l.sign = b := by cases hb : l.sign <;> cases b <;> simp_all
        exfalso
        exact hunsat ⟨v, b⟩ (by cases l; simp_all) (assignSet_self ρ v b)
      · rw [assignSet_ne ρ hlv]; exact hln
    · rintro ⟨hlC, hln⟩
      have hne_v : l.var ≠ v := fun h => by rw [h, assignSet_self] at hln; cases hln
      refine ⟨fun h => hne_v (congrArg Lit.var h), hlC, ?_⟩
      rwa [assignSet_ne ρ hne_v] at hln
  · rintro ⟨C', ⟨⟨C, ⟨hC, hunsat_rho⟩, rfl⟩, hnotvb⟩, rfl⟩
    have hvbC : ⟨v, b⟩ ∉ C := fun hmem =>
      hnotvb (Finset.mem_filter.mpr ⟨hmem, by simp [hnone]⟩)
    refine ⟨C, ⟨hC, fun l hl heq => ?_⟩, ?_⟩
    · by_cases hlv : l.var = v
      · rw [hlv, assignSet_self] at heq
        have hs : l.sign = b := by cases Option.some.inj heq; rfl
        exact hvbC (by cases l; simp_all)
      · rw [assignSet_ne ρ hlv] at heq
        exact hunsat_rho l hl heq
    · ext l
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hlC, hln⟩
        have hne_v : l.var ≠ v := fun h => by rw [h, assignSet_self] at hln; cases hln
        refine ⟨fun h => hne_v (congrArg Lit.var h), hlC, ?_⟩
        rwa [assignSet_ne ρ hne_v] at hln
      · rintro ⟨hne, hlC, hln⟩
        refine ⟨hlC, ?_⟩
        by_cases hlv : l.var = v
        · exfalso
          rcases l with ⟨lv, ls⟩
          dsimp only at hlv
          subst hlv
          cases b <;> cases ls
          · exact hvbC hlC
          · exact hne rfl
          · exact hne rfl
          · exact hvbC hlC
        · rwa [assignSet_ne ρ hlv]

/-- Single-variable restriction preserves `IsCleanClauseSet`. -/
theorem restrictClauseSetVar_clean {n : Nat} {G : Finset (Finset (Lit n))}
    (hG : IsCleanClauseSet G) (v : Fin n) (b : Bool) :
    IsCleanClauseSet (restrictClauseSetVar G v b) := by
  intro C' hC'
  rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
  exact clauseSetIsClean_erase (hG C (Finset.mem_filter.mp hCf).1) _

/-- Single-variable restriction preserves an upper bound on clause sizes. -/
theorem restrictClauseSetVar_card_le {n k : Nat} {G : Finset (Finset (Lit n))}
    (hG : ∀ C ∈ G, C.card ≤ k) (v : Fin n) (b : Bool) :
    ∀ C' ∈ restrictClauseSetVar G v b, C'.card ≤ k := by
  intro C' hC'
  rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
  exact le_trans (Finset.card_erase_le) (hG C (Finset.mem_filter.mp hCf).1)

/-- Single-variable restriction preserves weak `b`-linearity. -/
theorem restrictClauseSetVar_weaklyBLinear {n r : Nat} {G : Finset (Finset (Lit n))}
    (hG : IsWeaklyBLinearClauseSet r G) (v : Fin n) (b : Bool) :
    IsWeaklyBLinearClauseSet r (restrictClauseSetVar G v b) := by
  refine ⟨restrictClauseSetVar_clean hG.1 v b, fun C₁' h₁ C₂' h₂ hne => ?_⟩
  rcases Finset.mem_image.mp h₁ with ⟨C₁, hC₁f, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨C₂, hC₂f, rfl⟩
  have hC₁ := (Finset.mem_filter.mp hC₁f).1
  have hC₂ := (Finset.mem_filter.mp hC₂f).1
  have hneC : C₁ ≠ C₂ := fun h => hne (by rw [h])
  have hsub : C₁.erase ⟨v, !b⟩ ∩ C₂.erase ⟨v, !b⟩ ⊆ C₁ ∩ C₂ :=
    Finset.inter_subset_inter (Finset.erase_subset _ C₁) (Finset.erase_subset _ C₂)
  exact le_trans (Finset.card_le_card hsub) (hG.2 C₁ hC₁ C₂ hC₂ hneC)

/-- Single-variable restriction preserves `b`-linearity. -/
theorem restrictClauseSetVar_bLinear {n r : Nat} {G : Finset (Finset (Lit n))}
    (hG : IsBLinearClauseSet r G) (v : Fin n) (b : Bool) :
    IsBLinearClauseSet r (restrictClauseSetVar G v b) := by
  refine ⟨restrictClauseSetVar_clean hG.1 v b, fun C₁' h₁ C₂' h₂ hne => ?_⟩
  rcases Finset.mem_image.mp h₁ with ⟨C₁, hC₁f, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨C₂, hC₂f, rfl⟩
  have hC₁ := (Finset.mem_filter.mp hC₁f).1
  have hC₂ := (Finset.mem_filter.mp hC₂f).1
  have hneC : C₁ ≠ C₂ := fun h => hne (by rw [h])
  have hsub : clauseSetVars (C₁.erase ⟨v, !b⟩) ∩ clauseSetVars (C₂.erase ⟨v, !b⟩) ⊆
      clauseSetVars C₁ ∩ clauseSetVars C₂ :=
    Finset.inter_subset_inter
      (Finset.image_subset_image (Finset.erase_subset _ C₁))
      (Finset.image_subset_image (Finset.erase_subset _ C₂))
  exact le_trans (Finset.card_le_card hsub) (hG.2 C₁ hC₁ C₂ hC₂ hneC)

/-- Partial-assignment restriction preserves cleanliness, clause-size upper bound,
and weak `b`-linearity. -/
theorem restrictClauseSetByAssign_preserves {n k r : Nat}
    {G : Finset (Finset (Lit n))} (hclean : IsCleanClauseSet G)
    (hcard : ∀ C ∈ G, C.card ≤ k) (hwl : IsWeaklyBLinearClauseSet r G)
    (ρ : PartialAssign n) :
    IsCleanClauseSet (restrictClauseSetByAssign G ρ) ∧
    (∀ C' ∈ restrictClauseSetByAssign G ρ, C'.card ≤ k) ∧
    IsWeaklyBLinearClauseSet r (restrictClauseSetByAssign G ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
    exact clauseSetIsClean_filter (hclean C (Finset.mem_filter.mp hCf).1) _
  · intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
    exact le_trans (Finset.card_filter_le _ _) (hcard C (Finset.mem_filter.mp hCf).1)
  · refine ⟨fun C' hC' => ?_, fun C₁' h₁ C₂' h₂ hne => ?_⟩
    · rcases Finset.mem_image.mp hC' with ⟨C, hCf, rfl⟩
      exact clauseSetIsClean_filter (hclean C (Finset.mem_filter.mp hCf).1) _
    · rcases Finset.mem_image.mp h₁ with ⟨C₁, hC₁f, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨C₂, hC₂f, rfl⟩
      have hC₁ := (Finset.mem_filter.mp hC₁f).1
      have hC₂ := (Finset.mem_filter.mp hC₂f).1
      have hneC : C₁ ≠ C₂ := fun h => hne (by rw [h])
      have hsub : C₁.filter (fun l => (ρ l.var).isNone) ∩
          C₂.filter (fun l => (ρ l.var).isNone) ⊆ C₁ ∩ C₂ :=
        Finset.inter_subset_inter (Finset.filter_subset _ C₁) (Finset.filter_subset _ C₂)
      exact le_trans (Finset.card_le_card hsub) (hwl.2 C₁ hC₁ C₂ hC₂ hneC)

/-! ## Section 3: `(k - 1)`-Clause Degree Growth & Potential Inequality (`Lemma 3.1`) -/

/-- Number of `(k - 1)`-clauses in `G` containing variable `x` (positively or negatively):
Scheder's `d_{k-1}(x, G)`. -/
def degKMinusOne {n : Nat} (k : Nat) (x : Fin n) (G : Finset (Finset (Lit n))) : Nat :=
  (G.filter (fun C => C.card = k - 1 ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))).card

/-- In a uniform `k`-CNF (`k ≥ 1`), `degKMinusOne k x G = 0` for every variable `x`. -/
theorem degKMinusOne_of_uniform {n k : Nat} (hk : 1 ≤ k) {G : Finset (Finset (Lit n))}
    (hG : ∀ C ∈ G, C.card = k) (x : Fin n) :
    degKMinusOne k x G = 0 := by
  dsimp only [degKMinusOne]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C hC hcond
  have hcard := hG C hC
  omega

-- Helper: any subset of clean clauses containing fixed literal `ly` and variable `x`
-- has at most 2 clauses under weak linearity (one with `⟨x, true⟩`, one with `⟨x, false⟩`),
-- and at most 1 clause under full linearity.
private theorem card_filter_pair_weaklyLinear {n : Nat} {G : Finset (Finset (Lit n))}
    (hwl : IsWeaklyLinearClauseSet G) (ly : Lit n) (x : Fin n) (hne : ly.var ≠ x) :
    (G.filter (fun C => ly ∈ C ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))).card ≤ 2 := by
  let S := G.filter (fun C => ly ∈ C ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))
  let St := S.filter (fun C => ⟨x, true⟩ ∈ C)
  let Sf := S.filter (fun C => ⟨x, false⟩ ∈ C)
  have hcov : S ⊆ St ∪ Sf := by
    intro C hC
    have hc := (Finset.mem_filter.mp hC).2.2
    rcases hc with ht | hf
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, ht⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hf⟩)
  have hSt : St.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => by
    by_contra hneC
    have h₁' := Finset.mem_filter.mp h₁
    have h₂' := Finset.mem_filter.mp h₂
    have hG₁ := (Finset.mem_filter.mp h₁'.1).1
    have hG₂ := (Finset.mem_filter.mp h₂'.1).1
    have hly₁ := (Finset.mem_filter.mp h₁'.1).2.1
    have hly₂ := (Finset.mem_filter.mp h₂'.1).2.1
    have hsub : ({ly, ⟨x, true⟩} : Finset (Lit n)) ⊆ C₁ ∩ C₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter]
      rcases hz with rfl | rfl
      · exact ⟨hly₁, hly₂⟩
      · exact ⟨h₁'.2, h₂'.2⟩
    have hneL : ly ≠ ⟨x, true⟩ := fun h => hne (congrArg Lit.var h)
    have h2le : 2 ≤ (C₁ ∩ C₂).card := by
      simpa [Finset.card_pair hneL] using Finset.card_le_card hsub
    have hle1 := hwl.2 C₁ hG₁ C₂ hG₂ hneC
    omega
  have hSf : Sf.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => by
    by_contra hneC
    have h₁' := Finset.mem_filter.mp h₁
    have h₂' := Finset.mem_filter.mp h₂
    have hG₁ := (Finset.mem_filter.mp h₁'.1).1
    have hG₂ := (Finset.mem_filter.mp h₂'.1).1
    have hly₁ := (Finset.mem_filter.mp h₁'.1).2.1
    have hly₂ := (Finset.mem_filter.mp h₂'.1).2.1
    have hsub : ({ly, ⟨x, false⟩} : Finset (Lit n)) ⊆ C₁ ∩ C₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter]
      rcases hz with rfl | rfl
      · exact ⟨hly₁, hly₂⟩
      · exact ⟨h₁'.2, h₂'.2⟩
    have hneL : ly ≠ ⟨x, false⟩ := fun h => hne (congrArg Lit.var h)
    have h2le : 2 ≤ (C₁ ∩ C₂).card := by
      simpa [Finset.card_pair hneL] using Finset.card_le_card hsub
    have hle1 := hwl.2 C₁ hG₁ C₂ hG₂ hneC
    omega
  calc S.card ≤ (St ∪ Sf).card := Finset.card_le_card hcov
    _ ≤ St.card + Sf.card := Finset.card_union_le St Sf
    _ ≤ 1 + 1 := Nat.add_le_add hSt hSf

private theorem card_filter_pair_linear {n : Nat} {G : Finset (Finset (Lit n))}
    (hlin : IsLinearClauseSet G) (ly : Lit n) (x : Fin n) (hne : ly.var ≠ x) :
    (G.filter (fun C => ly ∈ C ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => ?_
  by_contra hneC
  have h₁' := Finset.mem_filter.mp h₁
  have h₂' := Finset.mem_filter.mp h₂
  have hsub : ({ly.var, x} : Finset (Fin n)) ⊆ clauseSetVars C₁ ∩ clauseSetVars C₂ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_inter]
    rcases hz with hz | hz
    · rw [hz]; exact ⟨Finset.mem_image_of_mem _ h₁'.2.1, Finset.mem_image_of_mem _ h₂'.2.1⟩
    · rw [hz]; constructor
      · rcases h₁'.2.2 with ht | hf
        · exact Finset.mem_image.mpr ⟨⟨x, true⟩, ht, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨x, false⟩, hf, rfl⟩
      · rcases h₂'.2.2 with ht | hf
        · exact Finset.mem_image.mpr ⟨⟨x, true⟩, ht, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨x, false⟩, hf, rfl⟩
  have h2le : 2 ≤ (clauseSetVars C₁ ∩ clauseSetVars C₂).card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hle1 := hlin.2 C₁ h₁'.1 C₂ h₂'.1 hneC
  omega

/-- **Weakly Linear `d_{k-1}` Step Bound (`+2`):**
Restricting a clean, weakly linear clause set `G` by `y ↦ b` increases `d_{k-1}(x, G)` by
at most `2` (tight for weakly linear CNFs). -/
theorem degKMinusOne_restrictVar_weaklyLinear {n k : Nat}
    {G : Finset (Finset (Lit n))} (hwl : IsWeaklyLinearClauseSet G) (x y : Fin n) (b : Bool) :
    degKMinusOne k x (restrictClauseSetVar G y b) ≤ degKMinusOne k x G + 2 := by
  let ly : Lit n := ⟨y, !b⟩
  let T := (restrictClauseSetVar G y b).filter
    (fun C' => C'.card = k - 1 ∧ (⟨x, true⟩ ∈ C' ∨ ⟨x, false⟩ ∈ C'))
  let A := G.filter (fun C => C.card = k - 1 ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))
  let B := G.filter (fun C => ly ∈ C ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))
  have hT_sub : T ⊆ A.image (fun C => C.erase ly) ∪ B.image (fun C => C.erase ly) := by
    intro C' hC'
    have hC'_mem := Finset.mem_filter.mp hC'
    rcases Finset.mem_image.mp hC'_mem.1 with ⟨C, hCf, rfl⟩
    have hCG := (Finset.mem_filter.mp hCf).1
    have hxC : ⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C := by
      rcases hC'_mem.2.2 with ht | hf
      · exact Or.inl (Finset.mem_of_mem_erase ht)
      · exact Or.inr (Finset.mem_of_mem_erase hf)
    by_cases hly : ly ∈ C
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hCG, hly, hxC⟩))
    · have her : C.erase ly = C := Finset.erase_eq_of_notMem hly
      have hCcard : C.card = k - 1 := by
        rw [← her]
        exact hC'_mem.2.1
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hCG, hCcard, hxC⟩))
  by_cases hxy : y = x
  · subst hxy
    have hT_sub_A : T ⊆ A.image (fun C => C.erase ly) := by
      intro C' hC'
      have hC'_mem := Finset.mem_filter.mp hC'
      rcases Finset.mem_image.mp hC'_mem.1 with ⟨C, hCf, rfl⟩
      have hnotyb : ⟨y, b⟩ ∉ C := (Finset.mem_filter.mp hCf).2
      have hnot_neg : ⟨y, !b⟩ ∉ C.erase ly := Finset.notMem_erase _ _
      have hnot_pos : ⟨y, b⟩ ∉ C.erase ly := fun hm => hnotyb (Finset.mem_of_mem_erase hm)
      have hmem_other : (⟨y, true⟩ ∈ C.erase ly ∨ ⟨y, false⟩ ∈ C.erase ly) := hC'_mem.2.2
      exfalso
      cases b
      · simp only [ly, Bool.not_false] at hnot_neg hnot_pos
        rcases hmem_other with ht | hf
        · exact hnot_neg ht
        · exact hnot_pos hf
      · simp only [ly, Bool.not_true] at hnot_neg hnot_pos
        rcases hmem_other with ht | hf
        · exact hnot_pos ht
        · exact hnot_neg hf
    have hle := Finset.card_le_card hT_sub_A
    have himg : (A.image (fun C => C.erase ly)).card ≤ A.card := Finset.card_image_le
    exact le_trans hle (le_trans himg (Nat.le_add_right _ 2))
  · have hB_le : B.card ≤ 2 := card_filter_pair_weaklyLinear hwl ly x hxy
    calc T.card
        ≤ (A.image (fun C => C.erase ly) ∪ B.image (fun C => C.erase ly)).card :=
          Finset.card_le_card hT_sub
      _ ≤ (A.image (fun C => C.erase ly)).card + (B.image (fun C => C.erase ly)).card :=
          Finset.card_union_le _ _
      _ ≤ A.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ degKMinusOne k x G + 2 := Nat.add_le_add le_rfl hB_le

/-- **Linear `d_{k-1}` Step Bound (`+1`):**
For a clean, **linear** (`1`-linear) clause set `G`, restricting by `y ↦ b` increases
`d_{k-1}(x, G)` by at most `1`. -/
theorem degKMinusOne_restrictVar_linear {n k : Nat}
    {G : Finset (Finset (Lit n))} (hlin : IsLinearClauseSet G) (x y : Fin n) (b : Bool) :
    degKMinusOne k x (restrictClauseSetVar G y b) ≤ degKMinusOne k x G + 1 := by
  let ly : Lit n := ⟨y, !b⟩
  let T := (restrictClauseSetVar G y b).filter
    (fun C' => C'.card = k - 1 ∧ (⟨x, true⟩ ∈ C' ∨ ⟨x, false⟩ ∈ C'))
  let A := G.filter (fun C => C.card = k - 1 ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))
  let B := G.filter (fun C => ly ∈ C ∧ (⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C))
  have hT_sub : T ⊆ A.image (fun C => C.erase ly) ∪ B.image (fun C => C.erase ly) := by
    intro C' hC'
    have hC'_mem := Finset.mem_filter.mp hC'
    rcases Finset.mem_image.mp hC'_mem.1 with ⟨C, hCf, rfl⟩
    have hCG := (Finset.mem_filter.mp hCf).1
    have hxC : ⟨x, true⟩ ∈ C ∨ ⟨x, false⟩ ∈ C := by
      rcases hC'_mem.2.2 with ht | hf
      · exact Or.inl (Finset.mem_of_mem_erase ht)
      · exact Or.inr (Finset.mem_of_mem_erase hf)
    by_cases hly : ly ∈ C
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hCG, hly, hxC⟩))
    · have her : C.erase ly = C := Finset.erase_eq_of_notMem hly
      have hCcard : C.card = k - 1 := by
        rw [← her]
        exact hC'_mem.2.1
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hCG, hCcard, hxC⟩))
  by_cases hxy : y = x
  · subst hxy
    have hT_sub_A : T ⊆ A.image (fun C => C.erase ly) := by
      intro C' hC'
      have hC'_mem := Finset.mem_filter.mp hC'
      rcases Finset.mem_image.mp hC'_mem.1 with ⟨C, hCf, rfl⟩
      have hnotyb : ⟨y, b⟩ ∉ C := (Finset.mem_filter.mp hCf).2
      have hnot_neg : ⟨y, !b⟩ ∉ C.erase ly := Finset.notMem_erase _ _
      have hnot_pos : ⟨y, b⟩ ∉ C.erase ly := fun hm => hnotyb (Finset.mem_of_mem_erase hm)
      exfalso
      cases b
      · simp only [ly, Bool.not_false] at hnot_neg hnot_pos
        rcases hC'_mem.2.2 with ht | hf <;> [exact hnot_neg ht; exact hnot_pos hf]
      · simp only [ly, Bool.not_true] at hnot_neg hnot_pos
        rcases hC'_mem.2.2 with ht | hf <;> [exact hnot_pos ht; exact hnot_neg hf]
    exact le_trans (Finset.card_le_card hT_sub_A)
      (le_trans Finset.card_image_le (Nat.le_add_right _ 1))
  · have hB_le : B.card ≤ 1 := card_filter_pair_linear hlin ly x hxy
    calc T.card
        ≤ (A.image (fun C => C.erase ly) ∪ B.image (fun C => C.erase ly)).card :=
          Finset.card_le_card hT_sub
      _ ≤ (A.image (fun C => C.erase ly)).card + (B.image (fun C => C.erase ly)).card :=
          Finset.card_union_le _ _
      _ ≤ A.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ degKMinusOne k x G + 1 := Nat.add_le_add le_rfl hB_le

/-- Concrete `+2` (weakly linear), `+1` (linear), and `+3` (non-weakly-linear) step controls
on `5` variables (`y, x, z, w, u`) and `k = 3`, verified cleanly by `decide`. -/
theorem sch10_deg_step_controls :
    let y : Fin 5 := 0
    let x : Fin 5 := 1
    let z : Fin 5 := 2
    let w : Fin 5 := 3
    let u : Fin 5 := 4
    let F_wl : CNF 5 := [[⟨y, true⟩, ⟨x, true⟩, ⟨z, true⟩], [⟨y, true⟩, ⟨x, false⟩, ⟨w, true⟩]]
    let F_lin : CNF 5 := [[⟨y, true⟩, ⟨x, true⟩, ⟨z, true⟩], [⟨y, false⟩, ⟨u, true⟩, ⟨w, true⟩]]
    let F_bad : CNF 5 := [
      [⟨y, true⟩, ⟨x, true⟩, ⟨z, true⟩],
      [⟨y, true⟩, ⟨x, true⟩, ⟨w, true⟩],
      [⟨y, true⟩, ⟨x, true⟩, ⟨u, true⟩]
    ]
    (IsKCNF 3 F_wl ∧ IsWeaklyLinearCNF F_wl ∧ ¬ IsLinearCNF F_wl ∧
      degKMinusOne 3 x (cnfToClauseFinsets F_wl) = 0 ∧
      degKMinusOne 3 x (restrictClauseSetVar (cnfToClauseFinsets F_wl) y false) = 2) ∧
    (IsKCNF 3 F_lin ∧ IsLinearCNF F_lin ∧
      degKMinusOne 3 x (cnfToClauseFinsets F_lin) = 0 ∧
      degKMinusOne 3 x (restrictClauseSetVar (cnfToClauseFinsets F_lin) y false) = 1) ∧
    (IsKCNF 3 F_bad ∧ ¬ IsWeaklyLinearCNF F_bad ∧
      degKMinusOne 3 x (cnfToClauseFinsets F_bad) = 0 ∧
      degKMinusOne 3 x (restrictClauseSetVar (cnfToClauseFinsets F_bad) y false) = 3) := by
  decide

/-- Clause potential weight `2^{k - |C|}` if `|C| ≤ k - 2`, else `0` (Scheder Eq. `3.1`). -/
def clauseWeight {n : Nat} (k : Nat) (C : Finset (Lit n)) : Nat :=
  if C.card ≤ k - 2 then 2 ^ (k - C.card) else 0

/-- Formula potential weight `w(G) = ∑_{|C| ≤ k - 2} 2^{k - |C|}` (Scheder Eq. `3.1`). -/
def formulaWeight {n : Nat} (k : Nat) (G : Finset (Finset (Lit n))) : Nat :=
  ∑ C ∈ G, clauseWeight k C

/-- `formulaWeight k G` equals the restricted sum over clauses of size `≤ k - 2`. -/
theorem formulaWeight_eq_sum_filter {n : Nat} (k : Nat) (G : Finset (Finset (Lit n))) :
    formulaWeight k G = ∑ C ∈ G.filter (fun C => C.card ≤ k - 2), 2 ^ (k - C.card) := by
  dsimp only [formulaWeight, clauseWeight]
  rw [Finset.sum_filter]

/-- Any `k`-CNF (`k ≥ 2`) has potential weight `w(G) = 0`. -/
theorem formulaWeight_zero_of_uniform {n k : Nat} (hk : 2 ≤ k)
    {G : Finset (Finset (Lit n))} (hG : ∀ C ∈ G, C.card = k) :
    formulaWeight k G = 0 := by
  dsimp only [formulaWeight]
  refine Finset.sum_eq_zero fun C hC => ?_
  have hc := hG C hC
  dsimp only [clauseWeight]
  rw [hc, ite_eq_right_iff]
  intro hle
  omega

/-- Containing the empty clause `∅` forces `2 ^ k ≤ formulaWeight k G`. -/
theorem two_pow_le_formulaWeight_of_empty_mem {n k : Nat}
    {G : Finset (Finset (Lit n))} (hem : ∅ ∈ G) :
    2 ^ k ≤ formulaWeight k G := by
  have hsingle : clauseWeight k (∅ : Finset (Lit n)) ≤ formulaWeight k G :=
    Finset.single_le_sum (f := clauseWeight k) (fun _ _ => Nat.zero_le _) hem
  have hcw : clauseWeight k (∅ : Finset (Lit n)) = 2 ^ k := by
    simp [clauseWeight]
  omega

private theorem clauseWeight_pair_step {n k : Nat} (hk : 2 ≤ k) (y : Fin n)
    {C : Finset (Lit n)} (hclean : clauseSetIsClean C) (hcard : C.card ≤ k) :
    (if ⟨y, false⟩ ∉ C then clauseWeight k (C.erase ⟨y, true⟩) else 0) +
      (if ⟨y, true⟩ ∉ C then clauseWeight k (C.erase ⟨y, false⟩) else 0) ≤
    2 * clauseWeight k C +
      4 * (if C.card = k - 1 ∧ (⟨y, true⟩ ∈ C ∨ ⟨y, false⟩ ∈ C) then 1 else 0) := by
  by_cases hT : ⟨y, true⟩ ∈ C
  · have hF : ⟨y, false⟩ ∉ C := clauseSetIsClean_no_negate hclean hT
    have her : (C.erase ⟨y, true⟩).card = C.card - 1 := Finset.card_erase_of_mem hT
    have h1le : 1 ≤ C.card := Finset.card_pos.mpr ⟨⟨y, true⟩, hT⟩
    simp only [hF, not_false_eq_true, ↓reduceIte, hT, not_true_eq_false, add_zero, or_false]
    by_cases hle2 : C.card ≤ k - 2
    · have her_le : (C.erase ⟨y, true⟩).card ≤ k - 2 := by omega
      have hpow : 2 ^ (k - (C.erase ⟨y, true⟩).card) = 2 * 2 ^ (k - C.card) := by
        rw [her, show k - (C.card - 1) = (k - C.card) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      simp only [clauseWeight, hle2, her_le, ↓reduceIte, hpow]
      omega
    · by_cases heq1 : C.card = k - 1
      · have her_eq : (C.erase ⟨y, true⟩).card = k - 2 := by omega
        have hpow : 2 ^ (k - (C.erase ⟨y, true⟩).card) = 4 := by
          rw [her_eq, show k - (k - 2) = 2 by omega]
          rfl
        have hle_er : (C.erase ⟨y, true⟩).card ≤ k - 2 := by omega
        have hnot_le : ¬(k - 1 ≤ k - 2) := by omega
        dsimp only [clauseWeight]
        simp only [heq1, hnot_le, ↓reduceIte, hle_er, hpow, and_self]
        omega
      · have hck : C.card = k := by omega
        have her_gt : ¬((C.erase ⟨y, true⟩).card ≤ k - 2) := by omega
        dsimp only [clauseWeight]
        simp only [hle2, her_gt, ↓reduceIte, heq1, false_and]
        omega
  · by_cases hF : ⟨y, false⟩ ∈ C
    · have her : (C.erase ⟨y, false⟩).card = C.card - 1 := Finset.card_erase_of_mem hF
      have h1le : 1 ≤ C.card := Finset.card_pos.mpr ⟨⟨y, false⟩, hF⟩
      simp only [hF, not_true_eq_false, ↓reduceIte, hT, not_false_eq_true, zero_add, false_or]
      by_cases hle2 : C.card ≤ k - 2
      · have her_le : (C.erase ⟨y, false⟩).card ≤ k - 2 := by omega
        have hpow : 2 ^ (k - (C.erase ⟨y, false⟩).card) = 2 * 2 ^ (k - C.card) := by
          rw [her, show k - (C.card - 1) = (k - C.card) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        simp only [clauseWeight, hle2, her_le, ↓reduceIte, hpow]
        omega
      · by_cases heq1 : C.card = k - 1
        · have her_eq : (C.erase ⟨y, false⟩).card = k - 2 := by omega
          have hpow : 2 ^ (k - (C.erase ⟨y, false⟩).card) = 4 := by
            rw [her_eq, show k - (k - 2) = 2 by omega]
            rfl
          have hle_er : (C.erase ⟨y, false⟩).card ≤ k - 2 := by omega
          have hnot_le : ¬(k - 1 ≤ k - 2) := by omega
          dsimp only [clauseWeight]
          simp only [heq1, hnot_le, ↓reduceIte, hle_er, hpow, and_self]
          omega
        · have hck : C.card = k := by omega
          have her_gt : ¬((C.erase ⟨y, false⟩).card ≤ k - 2) := by omega
          dsimp only [clauseWeight]
          simp only [hle2, her_gt, ↓reduceIte, heq1, false_and]
          omega
    · have herT : C.erase ⟨y, true⟩ = C := Finset.erase_eq_of_notMem hT
      have herF : C.erase ⟨y, false⟩ = C := Finset.erase_eq_of_notMem hF
      simp only [hF, hT, not_false_eq_true, ↓reduceIte, herT, herF, or_self, and_false,
        Nat.mul_zero, Nat.add_zero]
      omega

/-- **Scheder `Lemma 3.1` Core One-Step Branching Potential Inequality:**
For `k ≥ 2` and any clean set-CNF `G` with clauses of size `≤ k`,
`w(G[y ↦ 0]) + w(G[y ↦ 1]) ≤ 2 * w(G) + 4 * d_{k-1}(y, G)`. -/
theorem formulaWeight_restrict_pair_le {n k : Nat} (hk : 2 ≤ k)
    {G : Finset (Finset (Lit n))} (hclean : IsCleanClauseSet G)
    (hcard : ∀ C ∈ G, C.card ≤ k) (y : Fin n) :
    formulaWeight k (restrictClauseSetVar G y false) +
      formulaWeight k (restrictClauseSetVar G y true) ≤
    2 * formulaWeight k G + 4 * degKMinusOne k y G := by
  have himgF : formulaWeight k (restrictClauseSetVar G y false) ≤
      ∑ C ∈ G.filter (fun C => ⟨y, false⟩ ∉ C), clauseWeight k (C.erase ⟨y, true⟩) := by
    dsimp only [formulaWeight, restrictClauseSetVar]
    exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have himgT : formulaWeight k (restrictClauseSetVar G y true) ≤
      ∑ C ∈ G.filter (fun C => ⟨y, true⟩ ∉ C), clauseWeight k (C.erase ⟨y, false⟩) := by
    dsimp only [formulaWeight, restrictClauseSetVar]
    exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  rw [Finset.sum_filter] at himgF himgT
  have hsum_add : (∑ C ∈ G, if ⟨y, false⟩ ∉ C then clauseWeight k (C.erase ⟨y, true⟩) else 0) +
      (∑ C ∈ G, if ⟨y, true⟩ ∉ C then clauseWeight k (C.erase ⟨y, false⟩) else 0) =
      ∑ C ∈ G, ((if ⟨y, false⟩ ∉ C then clauseWeight k (C.erase ⟨y, true⟩) else 0) +
        (if ⟨y, true⟩ ∉ C then clauseWeight k (C.erase ⟨y, false⟩) else 0)) :=
    (Finset.sum_add_distrib).symm
  have hterm : ∑ C ∈ G, ((if ⟨y, false⟩ ∉ C then clauseWeight k (C.erase ⟨y, true⟩) else 0) +
      (if ⟨y, true⟩ ∉ C then clauseWeight k (C.erase ⟨y, false⟩) else 0)) ≤
      ∑ C ∈ G, (2 * clauseWeight k C +
        4 * (if C.card = k - 1 ∧ (⟨y, true⟩ ∈ C ∨ ⟨y, false⟩ ∈ C) then 1 else 0)) :=
    Finset.sum_le_sum fun C hC => clauseWeight_pair_step hk y (hclean C hC) (hcard C hC)
  have hrhs : ∑ C ∈ G, (2 * clauseWeight k C +
      4 * (if C.card = k - 1 ∧ (⟨y, true⟩ ∈ C ∨ ⟨y, false⟩ ∈ C) then 1 else 0)) =
      2 * formulaWeight k G + 4 * degKMinusOne k y G := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    dsimp only [degKMinusOne]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  omega

/-! ## Section 4: Exact Integer Walk Threshold `[SCH10-E1]` & Vacuity Analysis -/

/-- Scheder's printed floor threshold `⌊√(2^{k - 2})⌋` (for `k ≥ 2`, else `0`). -/
def lFloor (k : Nat) : Nat :=
  if k < 2 then 0 else Nat.sqrt (2 ^ (k - 2))

/-- Exact maximal integer walk length `max {ℓ | ℓ(ℓ - 1) ≤ 2^{k - 2}}` (`[SCH10-E1]`,
for `k ≥ 2`, else `0`). -/
def lTight (k : Nat) : Nat :=
  if k < 2 then 0
  else
    let s := Nat.sqrt (2 ^ (k - 2))
    if (s + 1) * s ≤ 2 ^ (k - 2) then s + 1 else s

/-- `lFloor k ≤ lTight k` for all `k`. -/
theorem lFloor_le_lTight (k : Nat) : lFloor k ≤ lTight k := by
  dsimp only [lFloor, lTight]
  split_ifs <;> omega

/-- `lTight k ≤ lFloor k + 1` for all `k`. -/
theorem lTight_le_lFloor_add_one (k : Nat) : lTight k ≤ lFloor k + 1 := by
  dsimp only [lFloor, lTight]
  split_ifs <;> omega

/-- Exact walk budget feasibility: `lTight k * (lTight k - 1) ≤ 2 ^ (k - 2)` for `k ≥ 2`. -/
theorem lTight_mul_le {k : Nat} (hk : 2 ≤ k) :
    lTight k * (lTight k - 1) ≤ 2 ^ (k - 2) := by
  have hnlt : ¬(k < 2) := by omega
  unfold lTight
  simp only [hnlt, ↓reduceIte]
  split_ifs with h
  · simpa only [Nat.add_sub_cancel] using h
  · have hsq : Nat.sqrt (2 ^ (k - 2)) * Nat.sqrt (2 ^ (k - 2)) ≤ 2 ^ (k - 2) :=
      Nat.sqrt_le (2 ^ (k - 2))
    exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)) hsq

/-- Scaled Markov budget feasibility: `2 * lTight k * (lTight k - 1) ≤ 2 ^ (k - 1)` for `k ≥ 2`. -/
theorem two_mul_lTight_mul_le {k : Nat} (hk : 2 ≤ k) :
    2 * lTight k * (lTight k - 1) ≤ 2 ^ (k - 1) := by
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (lTight_mul_le hk)

/-- Maximality of `lTight k`: every `ℓ` satisfying `ℓ * (ℓ - 1) ≤ 2 ^ (k - 2)` obeys
`ℓ ≤ lTight k`. -/
theorem lTight_maximal {k ℓ : Nat} (hk : 2 ≤ k) (h : ℓ * (ℓ - 1) ≤ 2 ^ (k - 2)) :
    ℓ ≤ lTight k := by
  have hnlt : ¬(k < 2) := by omega
  unfold lTight
  simp only [hnlt, ↓reduceIte]
  set s := Nat.sqrt (2 ^ (k - 2))
  have hlt : 2 ^ (k - 2) < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 ^ (k - 2))
  have hlt_s2 : 2 ^ (k - 2) < (s + 2) * (s + 1) :=
    lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (Nat.le_succ _))
  by_contra hgt
  split_ifs at hgt with hs
  · have hge : s + 2 ≤ ℓ := by omega
    have hmul : (s + 2) * (s + 1) ≤ ℓ * (ℓ - 1) :=
      Nat.mul_le_mul hge (by omega)
    omega
  · have hge : s + 1 ≤ ℓ := by omega
    have hmul : (s + 1) * s ≤ ℓ * (ℓ - 1) :=
      Nat.mul_le_mul hge (by omega)
    omega

/-- Above `k ≥ 9`, `lTight k` strictly exceeds `k`, making the `2 ^ (lTight k)` tree-resolution
lower bound strictly stronger than the trivial `2 ^ k` bound (`[SCH10-E1]`). -/
theorem forall_ge9_lt_lTight : ∀ k : Nat, 9 ≤ k → k < lTight k := by
  intro k hk
  have hpow : ∀ m : Nat, 9 ≤ m → (m + 1) * m ≤ 2 ^ (m - 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have hstep : (m + 2) * (m + 1) ≤ 2 * ((m + 1) * m) := by
          have h1 : (m + 2) * (m + 1) = (m + 1) * (m + 2) := Nat.mul_comm _ _
          have h2 : m + 2 ≤ 2 * m := by omega
          calc (m + 2) * (m + 1) = (m + 1) * (m + 2) := h1
            _ ≤ (m + 1) * (2 * m) := Nat.mul_le_mul_left (m + 1) h2
            _ = 2 * ((m + 1) * m) := by rw [Nat.mul_left_comm]
        have hpow_succ : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
          rw [show m + 1 - 2 = (m - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow_succ]
        exact le_trans hstep (Nat.mul_le_mul_left 2 ih)
  have hmax := lTight_maximal (k := k) (ℓ := k + 1) (by omega) (by simpa using hpow k hk)
  omega

private theorem nat_sqrt_eq_of_bounds {n s : Nat} (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [Nat.pow_two] using h2)))
    (Nat.le_sqrt.mpr h1)

private theorem lFloor_eq_of_bounds (k s : Nat) (hk : 2 ≤ k)
    (h1 : s * s ≤ 2 ^ (k - 2)) (h2 : 2 ^ (k - 2) < (s + 1) * (s + 1)) :
    lFloor k = s := by
  unfold lFloor
  have hnlt : ¬(k < 2) := by omega
  simp only [hnlt, ↓reduceIte]
  exact nat_sqrt_eq_of_bounds h1 h2

private theorem lTight_eq_of_bounds (k s t : Nat) (hk : 2 ≤ k)
    (h1 : s * s ≤ 2 ^ (k - 2)) (h2 : 2 ^ (k - 2) < (s + 1) * (s + 1))
    (ht : t = if (s + 1) * s ≤ 2 ^ (k - 2) then s + 1 else s) :
    lTight k = t := by
  unfold lTight
  have hnlt : ¬(k < 2) := by omega
  simp only [hnlt, ↓reduceIte]
  rw [nat_sqrt_eq_of_bounds h1 h2, ht]

/-- `[SCH10-E1]` kernel-checked controls: exact `(lFloor, lTight)` values for `k = 2..15`,
`k = 9 → ℓ = 11` odd-`k` non-integer failure (`2 * 12 * 11 = 264 > 256`), `k ≤ 7` vacuity,
and `k = 8` exact tie `lTight 8 = 8`. -/
theorem sch10_e1_controls :
    (lFloor 2 = 1 ∧ lTight 2 = 1) ∧
    (lFloor 3 = 1 ∧ lTight 3 = 2) ∧
    (lFloor 4 = 2 ∧ lTight 4 = 2) ∧
    (lFloor 5 = 2 ∧ lTight 5 = 3) ∧
    (lFloor 6 = 4 ∧ lTight 6 = 4) ∧
    (lFloor 7 = 5 ∧ lTight 7 = 6) ∧
    (lFloor 8 = 8 ∧ lTight 8 = 8) ∧
    (lFloor 9 = 11 ∧ lTight 9 = 11 ∧ 2 * 12 * 11 > 2 ^ (9 - 1)) ∧
    (lFloor 11 = 22 ∧ lTight 11 = 23) ∧
    (lFloor 15 = 90 ∧ lTight 15 = 91) ∧
    (lTight 2 < 2 ∧ lTight 3 < 3 ∧ lTight 4 < 4 ∧ lTight 5 < 5 ∧ lTight 6 < 6 ∧ lTight 7 < 7) := by
  have hf2 := lFloor_eq_of_bounds 2 1 (by decide) (by decide) (by decide)
  have ht2 := lTight_eq_of_bounds 2 1 1 (by decide) (by decide) (by decide) (by decide)
  have hf3 := lFloor_eq_of_bounds 3 1 (by decide) (by decide) (by decide)
  have ht3 := lTight_eq_of_bounds 3 1 2 (by decide) (by decide) (by decide) (by decide)
  have hf4 := lFloor_eq_of_bounds 4 2 (by decide) (by decide) (by decide)
  have ht4 := lTight_eq_of_bounds 4 2 2 (by decide) (by decide) (by decide) (by decide)
  have hf5 := lFloor_eq_of_bounds 5 2 (by decide) (by decide) (by decide)
  have ht5 := lTight_eq_of_bounds 5 2 3 (by decide) (by decide) (by decide) (by decide)
  have hf6 := lFloor_eq_of_bounds 6 4 (by decide) (by decide) (by decide)
  have ht6 := lTight_eq_of_bounds 6 4 4 (by decide) (by decide) (by decide) (by decide)
  have hf7 := lFloor_eq_of_bounds 7 5 (by decide) (by decide) (by decide)
  have ht7 := lTight_eq_of_bounds 7 5 6 (by decide) (by decide) (by decide) (by decide)
  have hf8 := lFloor_eq_of_bounds 8 8 (by decide) (by decide) (by decide)
  have ht8 := lTight_eq_of_bounds 8 8 8 (by decide) (by decide) (by decide) (by decide)
  have hf9 := lFloor_eq_of_bounds 9 11 (by decide) (by decide) (by decide)
  have ht9 := lTight_eq_of_bounds 9 11 11 (by decide) (by decide) (by decide) (by decide)
  have hf11 := lFloor_eq_of_bounds 11 22 (by decide) (by decide) (by decide)
  have ht11 := lTight_eq_of_bounds 11 22 23 (by decide) (by decide) (by decide) (by decide)
  have hf15 := lFloor_eq_of_bounds 15 90 (by decide) (by decide) (by decide)
  have ht15 := lTight_eq_of_bounds 15 90 91 (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨hf2, ht2⟩, ⟨hf3, ht3⟩, ⟨hf4, ht4⟩, ⟨hf5, ht5⟩, ⟨hf6, ht6⟩, ⟨hf7, ht7⟩,
    ⟨hf8, ht8⟩, ⟨hf9, ht9, by decide⟩, ⟨hf11, ht11⟩, ⟨hf15, ht15⟩, ?_⟩
  rw [ht2, ht3, ht4, ht5, ht6, ht7]
  decide

end PNP.WeaklyLinearResolutionCore

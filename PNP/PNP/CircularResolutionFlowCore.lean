/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SheraliAdamsCore

/-!
# Circular Resolution (`CircRes`): Flow-Balanced Cyclic Proofs, Soundness, & `DAGRes` Simulation

This module formalizes the Circular Resolution (`CircRes`) proof system introduced by
Atserias and Lauria (SAT 2019; ACM Trans. Comput. Logic 2023), in which propositional
Resolution is augmented with symmetric splitting (`C ⊢ C ∨ x, C ∨ ¬x`) and arbitrary
directed cycles governed by a positive flow-balance invariant:

1. **Canonical Clauses (`CClause n`):**
   - Represents clauses over `n` Boolean variables as strictly increasing, duplicate-free
     literal lists ordered by `litKey l = 2 * l.var + (if l.sign then 0 else 1)`.
   - Provides extensional equality by literal membership (`CClause.ext_mem`), idempotent
     commutative literal insertion (`CClause.insert`), canonicalization from raw `Clause n`
     (`CClause.ofClause`), exact width preservation (`CClause.ofClause_width`), and
     Boolean evaluation invariance (`CClause.ofClause_eval`).

2. **Flow-Balanced Circular Resolution (`CircResRule`, `CircResProof`, `CircResProofRat`):**
   - Formalizes the four `CircRes` inference rules: Axiom (`∅ ⊢ C` for `C ∈ F`),
     Symmetric Split (`C ⊢ C ∨ x, C ∨ ¬x`), Symmetric Resolution (`C ∨ x, C ∨ ¬x ⊢ C`),
     and Weakening (`C ⊢ C ∨ ℓ`), each weighted by a positive flow (`Nat` in `CircResProof`
     and positive `ℚ` in `CircResProofRat`).
   - Enforces the Atserias–Lauria flow-balance invariant: strictly positive net inflow at
     the empty clause (`outflow ⊥ < inflow ⊥`) and non-negative net inflow at every
     non-empty clause (`outflow C ≤ inflow C`), allowing arbitrary directed cycles.
   - Proves exact size- and width-preserving conversion between rational-flow proofs
     (`CircResProofRat`) and integer-flow proofs (`CircResProof`) by clearing denominators.

3. **Soundness of Circular Resolution (`circRes_sound`, `circResRat_sound`):**
   - Proves unconditionally that any CNF possessing a flow-balanced `CircRes` refutation
     (even with arbitrary directed cycles) is unsatisfiable, via the falsified-clause
     double-counting telescoping argument.

4. **Simulation of `DAGRes` and `TreeRes` (`dagRes_to_circRes`, `treeRes_to_circRes`):**
   - Compiles every general `DAGResProof cnf` of size `S` and width `w` into a flow-balanced
     `CircResProof cnf` of size `≤ (2 * w + 3) * S`, width `≤ w + 1`, and polynomial bit-size
     by propagating backward flow demand and decomposing asymmetric resolution into
     single-literal weakenings followed by symmetric resolution.

5. **Concrete Genuinely Cyclic Witness (`circRes_explicit_cyclic_witness`):**
   - Defines directed clause-dependency cycles (`HasDirectedCycle`) and constructs an
     explicit 8-step, width-2, unit-flow genuinely cyclic `CircResProof (phpCNF 1)` carrying
     a non-trivial directed 2-cycle `⊥ → ¬x₀ → ⊥`.

## References

- Albert Atserias and Massimo Lauria (2019), *Circular (Yet Sound) Proofs in Propositional
  Logic*, Proc. SAT 2019, LNCS 11628, pp. 1–18, doi:10.1007/978-3-030-24258-9_1.
- Albert Atserias and Massimo Lauria (2023), *Circular (Yet Sound) Proofs in Propositional
  Logic*, ACM Trans. Comput. Logic 24(3), Article 20, pp. 1–26, doi:10.1145/3579997.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CircularResolutionFlowCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.SheraliAdamsCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Arithmetic Helpers & Canonical Clauses (`CClause n`) -/

/-- Sum a `Nat`-valued function over a list. -/
def natSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + natSum xs f

/-- `natSum` over the empty list is `0`. -/
@[simp] theorem natSum_nil {α : Type} (f : α → Nat) : natSum [] f = 0 := rfl

/-- `natSum` over `x :: xs`. -/
@[simp] theorem natSum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    natSum (x :: xs) f = f x + natSum xs f := rfl

/-- `natSum` distributes over list append. -/
theorem natSum_append {α : Type} (xs ys : List α) (f : α → Nat) :
    natSum (xs ++ ys) f = natSum xs f + natSum ys f := by
  induction xs with
  | nil => simp only [List.nil_append, natSum_nil, Nat.zero_add]
  | cons x rest ih => simp only [List.cons_append, natSum_cons, ih, Nat.add_assoc]

/-- `natSum` over a mapped list. -/
theorem natSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    natSum (xs.map g) f = natSum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, natSum_cons, ih]

/-- Pointwise congruence for `natSum`. -/
theorem natSum_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : natSum xs f = natSum xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [natSum_cons, natSum_cons, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Monotonicity of `natSum`. -/
theorem natSum_le_natSum {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : natSum xs f ≤ natSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
      rw [natSum_cons, natSum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Constant `natSum` equals `xs.length * c`. -/
theorem natSum_const {α : Type} (xs : List α) (c : Nat) :
    natSum xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp only [natSum_nil, List.length_nil, Nat.zero_mul]
  | cons x rest ih => rw [natSum_cons, List.length_cons, Nat.succ_mul, ih, Nat.add_comm]

/-- `natSum` vanishes when every summand is `0`. -/
theorem natSum_zero_of_all {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : natSum xs f = 0 := by
  rw [natSum_congr (g := fun _ => 0) h, natSum_const, Nat.mul_zero]

/-- Pull a left constant factor out of `natSum`. -/
theorem natSum_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    natSum xs (fun x => c * f x) = c * natSum xs f := by
  induction xs with
  | nil => simp only [natSum_nil, Nat.mul_zero]
  | cons x rest ih => rw [natSum_cons, natSum_cons, ih, Nat.mul_add]

/-- Pull a right constant factor out of `natSum`. -/
theorem natSum_mul_right {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    natSum xs (fun x => f x * c) = natSum xs f * c := by
  induction xs with
  | nil => simp only [natSum_nil, Nat.zero_mul]
  | cons x rest ih => rw [natSum_cons, natSum_cons, ih, Nat.add_mul]

/-- Swap the order of summation in a double `natSum`. -/
theorem natSum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    natSum xs (fun x => natSum ys (fun y => f x y)) =
      natSum ys (fun y => natSum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      rw [natSum_nil]
      exact (natSum_zero_of_all fun _ _ => rfl).symm
  | cons x rest ih =>
      rw [natSum_cons, ih]
      have hadd : ∀ (zs : List β) (g h : β → Nat),
          natSum zs g + natSum zs h = natSum zs (fun z => g z + h z) := by
        intro zs g h
        induction zs with
        | nil => rfl
        | cons z zs' ihz =>
            simp only [natSum_cons]
            omega
      rw [hadd]
      exact natSum_congr fun y _ => rfl

/-- Casting `natSum` to `Int` matches `intSum`. -/
theorem natSum_intCast {α : Type} (xs : List α) (f : α → Nat) :
    (natSum xs f : Int) = intSum xs (fun x => (f x : Int)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [natSum_cons, intSum_cons, Int.natCast_add, ih]

/-- Casting `natSum` to `ℚ` matches `ratSum`. -/
theorem natSum_ratCast {α : Type} (xs : List α) (f : α → Nat) :
    (natSum xs f : ℚ) = ratSum xs (fun x => (f x : ℚ)) := by
  induction xs with
  | nil => simp only [natSum_nil, Nat.cast_zero]; rfl
  | cons x rest ih =>
      rw [natSum_cons, Nat.cast_add, ih]
      rfl

/-- Canonical injective key `2 * l.var + (if l.sign then 0 else 1)` ordering `Lit n`. -/
def litKey {n : Nat} (l : Lit n) : Nat :=
  2 * l.var.val + (if l.sign then 0 else 1)

/-- Injectivity of `litKey` on `Lit n`. -/
theorem litKey_inj {n : Nat} {l₁ l₂ : Lit n} (h : litKey l₁ = litKey l₂) : l₁ = l₂ := by
  rcases l₁ with ⟨v₁, s₁⟩
  rcases l₂ with ⟨v₂, s₂⟩
  dsimp only [litKey] at h
  cases s₁ <;> cases s₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h
  · have hv : v₁.val = v₂.val := by omega
    cases Fin.ext hv; rfl
  · omega
  · omega
  · have hv : v₁.val = v₂.val := by omega
    cases Fin.ext hv; rfl

/-- Check whether a list of literals is strictly increasing by `litKey`. -/
def IsClauseSorted {n : Nat} : List (Lit n) → Bool
  | [] => true
  | [_] => true
  | l₁ :: l₂ :: rest => decide (litKey l₁ < litKey l₂) && IsClauseSorted (l₂ :: rest)

private theorem isClauseSorted_cons_iff {n : Nat} {l : Lit n} {ls : List (Lit n)} :
    IsClauseSorted (l :: ls) = true ↔
      IsClauseSorted ls = true ∧ (∀ x ∈ ls, litKey l < litKey x) := by
  induction ls generalizing l with
  | nil => exact ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
  | cons l₂ rest ih =>
      dsimp only [IsClauseSorted]
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (l := l₂)]
      constructor
      · rintro ⟨hlt, hrest, hall⟩
        refine ⟨⟨hrest, hall⟩, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hlt
        · exact Nat.lt_trans hlt (hall w hmem)
      · rintro ⟨⟨hrest, hall'⟩, hall⟩
        exact ⟨hall l₂ List.mem_cons_self, hrest, hall'⟩

/-- Every strictly `litKey`-sorted literal list is duplicate-free (`Nodup`). -/
theorem nodup_of_isClauseSorted {n : Nat} {ls : List (Lit n)}
    (hs : IsClauseSorted ls = true) : ls.Nodup := by
  induction ls with
  | nil => exact List.nodup_nil
  | cons l rest ih =>
      obtain ⟨hrest, hall⟩ := isClauseSorted_cons_iff.mp hs
      refine List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl (litKey l) (hall l hmem), ih hrest⟩

/-- Two strictly `litKey`-sorted literal lists with identical membership are equal. -/
theorem eq_of_isClauseSorted_mem_iff {n : Nat} {xs ys : List (Lit n)}
    (hx : IsClauseSorted xs = true) (hy : IsClauseSorted ys = true)
    (hmem : ∀ l : Lit n, l ∈ xs ↔ l ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y _ => exact False.elim ((hmem y).mpr List.mem_cons_self |> List.not_mem_nil)
  | cons x xrest ih =>
      cases ys with
      | nil => exact False.elim ((hmem x).mp List.mem_cons_self |> List.not_mem_nil)
      | cons y yrest =>
          obtain ⟨hx_s, hx_lt⟩ := isClauseSorted_cons_iff.mp hx
          obtain ⟨hy_s, hy_lt⟩ := isClauseSorted_cons_iff.mp hy
          have hxy : x = y := by
            rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with heq | hxin
            · exact heq
            · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with heq | hyin
              · exact heq.symm
              · exfalso
                exact Nat.lt_irrefl (litKey x)
                  (Nat.lt_trans (hx_lt y hyin) (hy_lt x hxin))
          subst hxy
          congr 1
          refine ih hx_s hy_s fun w => ?_
          constructor
          · intro hw
            rcases List.mem_cons.mp ((hmem w).mp (List.mem_cons_of_mem x hw)) with rfl | hwy
            · exact False.elim (Nat.lt_irrefl (litKey w) (hx_lt w hw))
            · exact hwy
          · intro hw
            rcases List.mem_cons.mp ((hmem w).mpr (List.mem_cons_of_mem x hw)) with rfl | hwx
            · exact False.elim (Nat.lt_irrefl (litKey w) (hy_lt w hw))
            · exact hwx

/-- Insert literal `l` into a `litKey`-sorted literal list while deduplicating. -/
def insertClauseLit {n : Nat} (l : Lit n) : List (Lit n) → List (Lit n)
  | [] => [l]
  | x :: rest =>
      if litKey l < litKey x then l :: x :: rest
      else if l = x then x :: rest
      else x :: insertClauseLit l rest

private theorem mem_insertClauseLit {n : Nat} (l w : Lit n) (ls : List (Lit n)) :
    w ∈ insertClauseLit l ls ↔ w = l ∨ w ∈ ls := by
  induction ls with
  | nil => simp only [insertClauseLit, List.mem_singleton, List.not_mem_nil, or_false]
  | cons x rest ih =>
      dsimp only [insertClauseLit]
      split_ifs with hlt heq
      · simp only [List.mem_cons]
      · subst heq
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim Or.inl (Or.inr ∘ Or.inr), fun h => h.elim Or.inl id⟩
      · simp only [List.mem_cons, ih]
        exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
          fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr))⟩

private theorem isClauseSorted_insertClauseLit {n : Nat} (l : Lit n) {ls : List (Lit n)}
    (hs : IsClauseSorted ls = true) : IsClauseSorted (insertClauseLit l ls) = true := by
  induction ls with
  | nil => rfl
  | cons x rest ih =>
      obtain ⟨hrest, hall⟩ := isClauseSorted_cons_iff.mp hs
      dsimp only [insertClauseLit]
      split_ifs with hlt heq
      · refine isClauseSorted_cons_iff.mpr ⟨hs, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hlt
        · exact Nat.lt_trans hlt (hall w hmem)
      · exact hs
      · have hxl : litKey x < litKey l := by
          have hne : litKey l ≠ litKey x := fun h => heq (litKey_inj h)
          omega
        refine isClauseSorted_cons_iff.mpr ⟨ih hrest, fun w hw => ?_⟩
        rcases (mem_insertClauseLit l w rest).mp hw with rfl | hmem
        · exact hxl
        · exact hall w hmem

private theorem length_insertClauseLit_le {n : Nat} (l : Lit n) (ls : List (Lit n)) :
    (insertClauseLit l ls).length ≤ ls.length + 1 := by
  induction ls with
  | nil => exact Nat.le_refl 1
  | cons x rest ih =>
      dsimp only [insertClauseLit]
      split_ifs
      · exact Nat.le_refl _
      · exact Nat.le_succ _
      · simp only [List.length_cons]
        exact Nat.succ_le_succ ih

/-- Canonical sorted duplicate-free clause over `n` Boolean variables. -/
structure CClause (n : Nat) where
  lits : List (Lit n)
  sorted : IsClauseSorted lits = true
  deriving DecidableEq, Repr

/-- Extensionality of canonical clauses by literal membership. -/
theorem CClause.ext_mem {n : Nat} {C₁ C₂ : CClause n}
    (h : ∀ l : Lit n, l ∈ C₁.lits ↔ l ∈ C₂.lits) : C₁ = C₂ := by
  cases C₁ with
  | mk l₁ s₁ =>
      cases C₂ with
      | mk l₂ s₂ =>
          have hl : l₁ = l₂ := eq_of_isClauseSorted_mem_iff s₁ s₂ h
          subst hl
          rfl

/-- Canonical empty clause `⊥`. -/
def CClause.empty (n : Nat) : CClause n := ⟨[], rfl⟩

/-- Insert a literal `l` into a canonical clause (`C ∨ l`). -/
def CClause.insert {n : Nat} (l : Lit n) (C : CClause n) : CClause n :=
  ⟨insertClauseLit l C.lits, isClauseSorted_insertClauseLit l C.sorted⟩

/-- Literal membership in `C.insert l`. -/
@[simp] theorem CClause.mem_insert {n : Nat} (l w : Lit n) (C : CClause n) :
    w ∈ (C.insert l).lits ↔ w = l ∨ w ∈ C.lits :=
  mem_insertClauseLit l w C.lits

/-- Inserting an already-present literal leaves a canonical clause unchanged. -/
theorem CClause.insert_eq_self_of_mem {n : Nat} {l : Lit n} {C : CClause n}
    (hl : l ∈ C.lits) : C.insert l = C :=
  CClause.ext_mem fun w => by
    rw [CClause.mem_insert]
    exact ⟨fun h => h.elim (fun hw => hw ▸ hl) id, Or.inr⟩

/-- Commutativity of canonical literal insertion. -/
theorem CClause.insert_comm {n : Nat} (l₁ l₂ : Lit n) (C : CClause n) :
    (C.insert l₁).insert l₂ = (C.insert l₂).insert l₁ :=
  CClause.ext_mem fun w => by
    simp only [CClause.mem_insert]
    tauto

/-- Idempotence of canonical literal insertion. -/
@[simp] theorem CClause.insert_self {n : Nat} (l : Lit n) (C : CClause n) :
    (C.insert l).insert l = C.insert l :=
  CClause.insert_eq_self_of_mem ((CClause.mem_insert l l C).mpr (Or.inl rfl))

/-- Insert a list of literals into a canonical clause. -/
def CClause.insertList {n : Nat} : List (Lit n) → CClause n → CClause n
  | [], C => C
  | l :: ls, C => (C.insertList ls).insert l

/-- Literal membership in `C.insertList ls`. -/
@[simp] theorem CClause.mem_insertList {n : Nat} (ls : List (Lit n)) (C : CClause n) (w : Lit n) :
    w ∈ (C.insertList ls).lits ↔ w ∈ ls ∨ w ∈ C.lits := by
  induction ls with
  | nil => simp only [CClause.insertList, List.not_mem_nil, false_or]
  | cons l rest ih =>
      dsimp only [CClause.insertList]
      rw [CClause.mem_insert, ih, List.mem_cons, or_assoc]

/-- Canonicalize an arbitrary raw `Clause n` into a `CClause n`. -/
def CClause.ofClause {n : Nat} (c : Clause n) : CClause n :=
  (CClause.empty n).insertList c

/-- Literal membership in `CClause.ofClause c` matches membership in `c`. -/
@[simp] theorem CClause.mem_ofClause {n : Nat} (c : Clause n) (w : Lit n) :
    w ∈ (CClause.ofClause c).lits ↔ w ∈ c := by
  dsimp only [CClause.ofClause]
  rw [CClause.mem_insertList]
  simp only [CClause.empty, List.not_mem_nil, or_false]

/-- Union of two canonical clauses (`C₁ ∨ C₂`). -/
def CClause.union {n : Nat} (C₁ C₂ : CClause n) : CClause n :=
  C₂.insertList C₁.lits

/-- Literal membership in `C₁.union C₂`. -/
@[simp] theorem CClause.mem_union {n : Nat} (C₁ C₂ : CClause n) (w : Lit n) :
    w ∈ (C₁.union C₂).lits ↔ w ∈ C₁.lits ∨ w ∈ C₂.lits :=
  CClause.mem_insertList C₁.lits C₂ w

/-- Width (number of distinct literals) of a canonical clause. -/
def CClause.width {n : Nat} (C : CClause n) : Nat := C.lits.length

/-- The empty canonical clause has width `0`. -/
@[simp] theorem CClause.width_empty (n : Nat) : (CClause.empty n).width = 0 := rfl

/-- Inserting one literal increases width by at most `1`. -/
theorem CClause.width_insert_le {n : Nat} (l : Lit n) (C : CClause n) :
    (C.insert l).width ≤ C.width + 1 :=
  length_insertClauseLit_le l C.lits

/-- Canonical clause width is monotone under literal-set inclusion. -/
theorem CClause.width_le_of_subset {n : Nat} {C₁ C₂ : CClause n}
    (h : ∀ l ∈ C₁.lits, l ∈ C₂.lits) : C₁.width ≤ C₂.width :=
  nodup_length_le_of_subset C₁.lits C₂.lits (nodup_of_isClauseSorted C₁.sorted) h

/-- Exact width preservation: `(CClause.ofClause c).width = clauseWidth c`. -/
@[simp] theorem CClause.ofClause_width {n : Nat} (c : Clause n) :
    (CClause.ofClause c).width = clauseWidth c := by
  have h1 : (CClause.ofClause c).width ≤ clauseWidth c :=
    nodup_length_le_of_subset (CClause.ofClause c).lits (dedupLits c)
      (nodup_of_isClauseSorted (CClause.ofClause c).sorted)
      (fun l hl => mem_dedupLits.mpr ((CClause.mem_ofClause c l).mp hl))
  have h2 : clauseWidth c ≤ (CClause.ofClause c).width :=
    nodup_length_le_of_subset (dedupLits c) (CClause.ofClause c).lits
      (nodup_dedupLits c)
      (fun l hl => (CClause.mem_ofClause c l).mpr (mem_dedupLits.mp hl))
  omega

/-- `CClause.ofClause c = CClause.empty n` iff `c = []`. -/
theorem CClause.ofClause_eq_empty_iff {n : Nat} (c : Clause n) :
    CClause.ofClause c = CClause.empty n ↔ c = [] := by
  constructor
  · intro h
    cases c with
    | nil => rfl
    | cons l ls =>
        have hm : l ∈ (CClause.ofClause (l :: ls)).lits :=
          (CClause.mem_ofClause (l :: ls) l).mpr List.mem_cons_self
        rw [h] at hm
        cases hm
  · rintro rfl; rfl

/-- `CClause.ofClause C.lits = C` for every canonical clause `C`. -/
@[simp] theorem CClause.ofClause_lits {n : Nat} (C : CClause n) :
    CClause.ofClause C.lits = C :=
  CClause.ext_mem fun w => CClause.mem_ofClause C.lits w

/-- Boolean evaluation of a canonical clause under assignment `a`. -/
def CClause.eval {n : Nat} (C : CClause n) (a : Assignment n) : Bool :=
  Clause.eval C.lits a

/-- The empty canonical clause evaluates to `false` under every assignment. -/
@[simp] theorem CClause.eval_empty {n : Nat} (a : Assignment n) :
    (CClause.empty n).eval a = false := rfl

/-- Evaluation characterization `C.eval a = true ↔ ∃ l ∈ C.lits, l.eval a = true`. -/
theorem CClause.eval_eq_true_iff {n : Nat} (C : CClause n) (a : Assignment n) :
    C.eval a = true ↔ ∃ l ∈ C.lits, l.eval a = true :=
  Clause.eval_eq_true_iff C.lits a

/-- Evaluation of `C.insert l` is `l.eval a || C.eval a`. -/
@[simp] theorem CClause.eval_insert {n : Nat} (l : Lit n) (C : CClause n) (a : Assignment n) :
    (C.insert l).eval a = (l.eval a || C.eval a) := by
  cases h : (l.eval a || C.eval a) with
  | true =>
      refine (CClause.eval_eq_true_iff (C.insert l) a).mpr ?_
      rcases Bool.or_eq_true_iff.mp h with hl | hc
      · exact ⟨l, (CClause.mem_insert l l C).mpr (Or.inl rfl), hl⟩
      · obtain ⟨x, hx, hxt⟩ := (CClause.eval_eq_true_iff C a).mp hc
        exact ⟨x, (CClause.mem_insert l x C).mpr (Or.inr hx), hxt⟩
  | false =>
      cases hev : (C.insert l).eval a with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨x, hx, hxt⟩ := (CClause.eval_eq_true_iff (C.insert l) a).mp hev
          have hboth : l.eval a = false ∧ C.eval a = false := by
            cases hl : l.eval a <;> cases hc : C.eval a <;> rw [hl, hc] at h
            · exact ⟨rfl, rfl⟩
            · cases h
            · cases h
            · cases h
          rcases (CClause.mem_insert l x C).mp hx with rfl | hxc
          · rw [hboth.1] at hxt; cases hxt
          · have hct := (CClause.eval_eq_true_iff C a).mpr ⟨x, hxc, hxt⟩
            rw [hboth.2] at hct; cases hct

/-- Canonicalization preserves Boolean evaluation on every assignment. -/
@[simp] theorem CClause.ofClause_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (CClause.ofClause c).eval a = c.eval a := by
  cases h : c.eval a with
  | true =>
      obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff c a).mp h
      exact (CClause.eval_eq_true_iff _ a).mpr ⟨l, (CClause.mem_ofClause c l).mpr hl, hlt⟩
  | false =>
      cases hev : (CClause.ofClause c).eval a with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨l, hl, hlt⟩ := (CClause.eval_eq_true_iff _ a).mp hev
          have hct := (Clause.eval_eq_true_iff c a).mpr ⟨l, (CClause.mem_ofClause c l).mp hl, hlt⟩
          rw [h] at hct; cases hct

/-! ## Section 2: Circular Resolution (`CircRes`) Rules, Flow Balance, & Proof Graphs -/

/-- Inference rule in Circular Resolution (`CircRes`, Atserias–Lauria 2019/2023):
Axiom `∅ ⊢ C`, Symmetric Split `C ⊢ C ∨ x_v, C ∨ ¬x_v`,
Symmetric Resolution `C ∨ x_v, C ∨ ¬x_v ⊢ C`, and Weakening `C ⊢ C ∨ l`. -/
inductive CircResRule (n : Nat) where
  | axiomRule (c : Clause n)
  | split (base : CClause n) (v : Fin n)
  | symRes (base : CClause n) (v : Fin n)
  | weaken (base : CClause n) (l : Lit n)
  deriving DecidableEq, Repr

/-- Premise clauses consumed by a `CircResRule`. -/
def CircResRule.premises {n : Nat} : CircResRule n → List (CClause n)
  | .axiomRule _ => []
  | .split base _ => [base]
  | .symRes base v => [base.insert ⟨v, true⟩, base.insert ⟨v, false⟩]
  | .weaken base _ => [base]

/-- Conclusion clauses produced by a `CircResRule`. -/
def CircResRule.conclusions {n : Nat} : CircResRule n → List (CClause n)
  | .axiomRule c => [CClause.ofClause c]
  | .split base v => [base.insert ⟨v, true⟩, base.insert ⟨v, false⟩]
  | .symRes base _ => [base]
  | .weaken base l => [base.insert l]

/-- Local validity of a `CircResRule` relative to `cnf`: axiom rules must reference `c ∈ cnf`. -/
def CircResRule.isValid {n : Nat} (cnf : CNF n) : CircResRule n → Bool
  | .axiomRule c => decide (c ∈ cnf)
  | .split _ _ => true
  | .symRes _ _ => true
  | .weaken _ _ => true

/-- Maximum canonical clause width across all premises and conclusions of a `CircResRule`. -/
def CircResRule.maxWidth {n : Nat} : CircResRule n → Nat
  | .axiomRule c => (CClause.ofClause c).width
  | .split base v =>
      max base.width (max (base.insert ⟨v, true⟩).width (base.insert ⟨v, false⟩).width)
  | .symRes base v =>
      max base.width (max (base.insert ⟨v, true⟩).width (base.insert ⟨v, false⟩).width)
  | .weaken base l => max base.width (base.insert l).width

/-- Every premise clause of `r` has width at most `r.maxWidth`. -/
theorem CircResRule.width_le_maxWidth_of_mem_premises {n : Nat} {r : CircResRule n}
    {C : CClause n} (hC : C ∈ r.premises) : C.width ≤ r.maxWidth := by
  cases r with
  | axiomRule _ => cases hC
  | split base v =>
      obtain rfl := List.mem_singleton.mp hC
      exact Nat.le_max_left _ _
  | symRes base v =>
      dsimp only [CircResRule.premises, CircResRule.maxWidth] at hC ⊢
      rcases List.mem_cons.mp hC with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · obtain rfl := List.mem_singleton.mp hrest
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  | weaken base l =>
      obtain rfl := List.mem_singleton.mp hC
      exact Nat.le_max_left _ _

/-- Every conclusion clause of `r` has width at most `r.maxWidth`. -/
theorem CircResRule.width_le_maxWidth_of_mem_conclusions {n : Nat} {r : CircResRule n}
    {C : CClause n} (hC : C ∈ r.conclusions) : C.width ≤ r.maxWidth := by
  cases r with
  | axiomRule c =>
      obtain rfl := List.mem_singleton.mp hC
      exact Nat.le_refl _
  | split base v =>
      dsimp only [CircResRule.conclusions, CircResRule.maxWidth] at hC ⊢
      rcases List.mem_cons.mp hC with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · obtain rfl := List.mem_singleton.mp hrest
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  | symRes base v =>
      obtain rfl := List.mem_singleton.mp hC
      exact Nat.le_max_left _ _
  | weaken base l =>
      obtain rfl := List.mem_singleton.mp hC
      exact Nat.le_max_right _ _

/-- A flow-weighted inference step `(rule, flow)` in a `CircRes` proof graph. -/
structure CircResStep (n : Nat) where
  rule : CircResRule n
  flow : Nat
  deriving DecidableEq, Repr

/-- Total inflow into canonical clause `C` across a list of `CircResStep`s. -/
def inflow {n : Nat} (steps : List (CircResStep n)) (C : CClause n) : Nat :=
  natSum steps (fun s => s.flow * countEq s.rule.conclusions C)

/-- Total outflow out of canonical clause `C` across a list of `CircResStep`s. -/
def outflow {n : Nat} (steps : List (CircResStep n)) (C : CClause n) : Nat :=
  natSum steps (fun s => s.flow * countEq s.rule.premises C)

/-- Signed net flow `inflow steps C - outflow steps C` at clause `C`. -/
def netFlow {n : Nat} (steps : List (CircResStep n)) (C : CClause n) : Int :=
  (inflow steps C : Int) - (outflow steps C : Int)

/-- `inflow` on the empty step list is `0`. -/
@[simp] theorem inflow_nil {n : Nat} (C : CClause n) : inflow ([] : List (CircResStep n)) C = 0 := rfl

/-- `outflow` on the empty step list is `0`. -/
@[simp] theorem outflow_nil {n : Nat} (C : CClause n) : outflow ([] : List (CircResStep n)) C = 0 := rfl

/-- `netFlow` on the empty step list is `0`. -/
@[simp] theorem netFlow_nil {n : Nat} (C : CClause n) : netFlow ([] : List (CircResStep n)) C = 0 := rfl

/-- `inflow` adds over step-list concatenation. -/
theorem inflow_append {n : Nat} (s₁ s₂ : List (CircResStep n)) (C : CClause n) :
    inflow (s₁ ++ s₂) C = inflow s₁ C + inflow s₂ C :=
  natSum_append s₁ s₂ _

/-- `outflow` adds over step-list concatenation. -/
theorem outflow_append {n : Nat} (s₁ s₂ : List (CircResStep n)) (C : CClause n) :
    outflow (s₁ ++ s₂) C = outflow s₁ C + outflow s₂ C :=
  natSum_append s₁ s₂ _

/-- `netFlow` adds over step-list concatenation. -/
theorem netFlow_append {n : Nat} (s₁ s₂ : List (CircResStep n)) (C : CClause n) :
    netFlow (s₁ ++ s₂) C = netFlow s₁ C + netFlow s₂ C := by
  dsimp only [netFlow]
  rw [inflow_append, outflow_append, Int.natCast_add, Int.natCast_add]
  omega

/-- `netFlow` of `s :: ss` splits cleanly into `[s]` plus `ss`. -/
theorem netFlow_cons {n : Nat} (s : CircResStep n) (ss : List (CircResStep n)) (C : CClause n) :
    netFlow (s :: ss) C = netFlow [s] C + netFlow ss C :=
  netFlow_append [s] ss C

/-- `countEq` vanishes when `x` is not a member of `xs`. -/
theorem countEq_eq_zero_of_not_mem {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (hx : x ∉ xs) : countEq xs x = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      dsimp only [countEq]
      have hne : y ≠ x := fun h => hx (h ▸ List.mem_cons_self)
      simp only [hne, ↓reduceIte, Nat.zero_add]
      exact ih fun hm => hx (List.mem_cons_of_mem y hm)

/-- `outflow steps C = 0` when `C` never appears in any step's premises. -/
theorem outflow_eq_zero_of_not_mem_premises {n : Nat} {steps : List (CircResStep n)}
    {C : CClause n} (h : ∀ s ∈ steps, C ∉ s.rule.premises) : outflow steps C = 0 :=
  natSum_zero_of_all fun s hs => by
    rw [countEq_eq_zero_of_not_mem (h s hs), Nat.mul_zero]

/-- `inflow steps C = 0` when `C` never appears in any step's conclusions. -/
theorem inflow_eq_zero_of_not_mem_conclusions {n : Nat} {steps : List (CircResStep n)}
    {C : CClause n} (h : ∀ s ∈ steps, C ∉ s.rule.conclusions) : inflow steps C = 0 :=
  natSum_zero_of_all fun s hs => by
    rw [countEq_eq_zero_of_not_mem (h s hs), Nat.mul_zero]

/-- Signed net flow of a single `axiomRule c` step. -/
theorem netFlow_singleton_axiom {n : Nat} (c : Clause n) (w : Nat) (C : CClause n) :
    netFlow [⟨.axiomRule c, w⟩] C = if CClause.ofClause c = C then (w : Int) else 0 := by
  dsimp only [netFlow, inflow, outflow, CircResRule.conclusions, CircResRule.premises,
    natSum, countEq]
  split_ifs <;> omega

/-- Signed net flow of a single `weaken base l` step. -/
theorem netFlow_singleton_weaken {n : Nat} (base : CClause n) (l : Lit n) (w : Nat)
    (C : CClause n) :
    netFlow [⟨.weaken base l, w⟩] C =
      (if base.insert l = C then (w : Int) else 0) - (if base = C then (w : Int) else 0) := by
  dsimp only [netFlow, inflow, outflow, CircResRule.conclusions, CircResRule.premises,
    natSum, countEq]
  split_ifs <;> omega

/-- Signed net flow of a single `split base v` step. -/
theorem netFlow_singleton_split {n : Nat} (base : CClause n) (v : Fin n) (w : Nat)
    (C : CClause n) :
    netFlow [⟨.split base v, w⟩] C =
      (if base.insert ⟨v, true⟩ = C then (w : Int) else 0) +
      (if base.insert ⟨v, false⟩ = C then (w : Int) else 0) -
      (if base = C then (w : Int) else 0) := by
  dsimp only [netFlow, inflow, outflow, CircResRule.conclusions, CircResRule.premises,
    natSum, countEq]
  split_ifs <;> omega

/-- Signed net flow of a single `symRes base v` step. -/
theorem netFlow_singleton_symRes {n : Nat} (base : CClause n) (v : Fin n) (w : Nat)
    (C : CClause n) :
    netFlow [⟨.symRes base v, w⟩] C =
      (if base = C then (w : Int) else 0) -
      (if base.insert ⟨v, true⟩ = C then (w : Int) else 0) -
      (if base.insert ⟨v, false⟩ = C then (w : Int) else 0) := by
  dsimp only [netFlow, inflow, outflow, CircResRule.conclusions, CircResRule.premises,
    natSum, countEq]
  split_ifs <;> omega

/-- Flow-balanced Circular Resolution (`CircRes`) refutation of a CNF `cnf` with positive
integer flows (allowing arbitrary directed cycles). -/
structure CircResProof {n : Nat} (cnf : CNF n) where
  steps : List (CircResStep n)
  flows_pos : ∀ s ∈ steps, 0 < s.flow
  axioms_valid : ∀ s ∈ steps, s.rule.isValid cnf = true
  empty_net_pos : outflow steps (CClause.empty n) < inflow steps (CClause.empty n)
  nonempty_balanced : ∀ C : CClause n, C ≠ CClause.empty n →
    outflow steps C ≤ inflow steps C

/-- Number of inference steps (hyperedges) in a `CircResProof`. -/
def CircResProof.size {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : Nat :=
  π.steps.length

/-- Maximum clause width across a list of `CircResStep`s. -/
def circStepsWidth {n : Nat} (steps : List (CircResStep n)) : Nat :=
  steps.foldl (fun m s => max m s.rule.maxWidth) 0

/-- Proof width of a `CircResProof`: maximum canonical clause width over all rules. -/
def CircResProof.width {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : Nat :=
  circStepsWidth π.steps

/-- Total unary flow sum across all steps in a `CircResProof`. -/
def CircResProof.totalFlow {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : Nat :=
  natSum π.steps (fun s => s.flow)

/-- Binary encoding size of a `CircResProof` counting flow bit-lengths and clause widths. -/
def CircResProof.bitSize {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : Nat :=
  natSum π.steps (fun s => (Nat.log2 s.flow + 1) + s.rule.maxWidth + 1)

/-- Every `CircResProof` has at least `1` step. -/
theorem CircResProof.one_le_size {n : Nat} {cnf : CNF n} (π : CircResProof cnf) :
    1 ≤ π.size := by
  cases h : π.steps with
  | nil =>
      have hpos := π.empty_net_pos
      rw [h, outflow_nil, inflow_nil] at hpos
      exact False.elim (Nat.lt_irrefl 0 hpos)
  | cons _ _ =>
      simp only [CircResProof.size, h, List.length_cons]
      omega

/-- Every step's `maxWidth` is bounded by `circStepsWidth steps`. -/
theorem maxWidth_le_circStepsWidth {n : Nat} {steps : List (CircResStep n)}
    {s : CircResStep n} (hs : s ∈ steps) : s.rule.maxWidth ≤ circStepsWidth steps := by
  suffices h : ∀ (ss : List (CircResStep n)) (init : Nat),
      (∀ x ∈ ss, x.rule.maxWidth ≤ ss.foldl (fun m d => max m d.rule.maxWidth) init) ∧
      init ≤ ss.foldl (fun m d => max m d.rule.maxWidth) init from
    (h steps 0).1 s hs
  intro ss
  induction ss with
  | nil => intro init; exact ⟨(fun _ hx => nomatch hx), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init d.rule.maxWidth)
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- Upper-bound characterization: if every step has `maxWidth ≤ B`, then `circStepsWidth ≤ B`. -/
theorem circStepsWidth_le_of_all {n : Nat} {steps : List (CircResStep n)} {B : Nat}
    (h : ∀ s ∈ steps, s.rule.maxWidth ≤ B) : circStepsWidth steps ≤ B := by
  suffices hgen : ∀ (ss : List (CircResStep n)) (init : Nat), init ≤ B →
      (∀ s ∈ ss, s.rule.maxWidth ≤ B) →
      ss.foldl (fun m d => max m d.rule.maxWidth) init ≤ B from
    hgen steps 0 (Nat.zero_le B) h
  intro ss
  induction ss with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hss
      exact ih (max init d.rule.maxWidth) (Nat.max_le.mpr ⟨hi, hss d List.mem_cons_self⟩)
        (fun s hs => hss s (List.mem_cons_of_mem _ hs))

/-- Every `CircResProof` satisfies `π.size ≤ π.bitSize`. -/
theorem CircResProof.size_le_bitSize {n : Nat} {cnf : CNF n} (π : CircResProof cnf) :
    π.size ≤ π.bitSize := by
  dsimp only [CircResProof.size, CircResProof.bitSize]
  have h1 : π.steps.length = natSum π.steps (fun _ => 1) := by
    rw [natSum_const, Nat.mul_one]
  rw [h1]
  exact natSum_le_natSum fun s _ => by omega

/-! ### Rational-Flow Circular Resolution (`CircResProofRat`) & Denominator Clearing -/

/-- A rational-flow-weighted inference step `(rule, flow)` in a `CircResProofRat`. -/
structure CircResStepRat (n : Nat) where
  rule : CircResRule n
  flow : ℚ
  deriving DecidableEq, Repr

/-- Rational total inflow into canonical clause `C`. -/
def inflowRat {n : Nat} (steps : List (CircResStepRat n)) (C : CClause n) : ℚ :=
  ratSum steps (fun s => s.flow * (countEq s.rule.conclusions C : ℚ))

/-- Rational total outflow out of canonical clause `C`. -/
def outflowRat {n : Nat} (steps : List (CircResStepRat n)) (C : CClause n) : ℚ :=
  ratSum steps (fun s => s.flow * (countEq s.rule.premises C : ℚ))

/-- Flow-balanced Circular Resolution refutation with positive rational flows `ℚ_{>0}`. -/
structure CircResProofRat {n : Nat} (cnf : CNF n) where
  steps : List (CircResStepRat n)
  flows_pos : ∀ s ∈ steps, (0 : ℚ) < s.flow
  axioms_valid : ∀ s ∈ steps, s.rule.isValid cnf = true
  empty_net_pos : outflowRat steps (CClause.empty n) < inflowRat steps (CClause.empty n)
  nonempty_balanced : ∀ C : CClause n, C ≠ CClause.empty n →
    outflowRat steps C ≤ inflowRat steps C

/-- Number of inference steps in a `CircResProofRat`. -/
def CircResProofRat.size {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf) : Nat :=
  π.steps.length

/-- Proof width of a `CircResProofRat`. -/
def CircResProofRat.width {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf) : Nat :=
  π.steps.foldl (fun m s => max m s.rule.maxWidth) 0

/-- Embed any integer-flow `CircResProof cnf` into `CircResProofRat cnf` preserving size & width. -/
def CircResProof.toRat {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : CircResProofRat cnf where
  steps := π.steps.map fun s => ⟨s.rule, (s.flow : ℚ)⟩
  flows_pos := fun s hs => by
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    dsimp only
    exact_mod_cast π.flows_pos s₀ hs₀
  axioms_valid := fun s hs => by
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    exact π.axioms_valid s₀ hs₀
  empty_net_pos := by
    have hin : inflowRat (π.steps.map fun s => ⟨s.rule, (s.flow : ℚ)⟩) (CClause.empty n) =
        (inflow π.steps (CClause.empty n) : ℚ) := by
      dsimp only [inflowRat, inflow]
      rw [ratSum_map, natSum_ratCast]
      exact ratSum_congr fun s _ => by simp only [Nat.cast_mul]
    have hout : outflowRat (π.steps.map fun s => ⟨s.rule, (s.flow : ℚ)⟩) (CClause.empty n) =
        (outflow π.steps (CClause.empty n) : ℚ) := by
      dsimp only [outflowRat, outflow]
      rw [ratSum_map, natSum_ratCast]
      exact ratSum_congr fun s _ => by simp only [Nat.cast_mul]
    rw [hin, hout]
    exact_mod_cast π.empty_net_pos
  nonempty_balanced := fun C hne => by
    have hin : inflowRat (π.steps.map fun s => ⟨s.rule, (s.flow : ℚ)⟩) C =
        (inflow π.steps C : ℚ) := by
      dsimp only [inflowRat, inflow]
      rw [ratSum_map, natSum_ratCast]
      exact ratSum_congr fun s _ => by simp only [Nat.cast_mul]
    have hout : outflowRat (π.steps.map fun s => ⟨s.rule, (s.flow : ℚ)⟩) C =
        (outflow π.steps C : ℚ) := by
      dsimp only [outflowRat, outflow]
      rw [ratSum_map, natSum_ratCast]
      exact ratSum_congr fun s _ => by simp only [Nat.cast_mul]
    rw [hin, hout]
    exact_mod_cast π.nonempty_balanced C hne

/-- `CircResProof.toRat` preserves proof size. -/
@[simp] theorem CircResProof.toRat_size {n : Nat} {cnf : CNF n} (π : CircResProof cnf) :
    π.toRat.size = π.size :=
  List.length_map _

/-- `CircResProof.toRat` preserves proof width. -/
@[simp] theorem CircResProof.toRat_width {n : Nat} {cnf : CNF n} (π : CircResProof cnf) :
    π.toRat.width = π.width := by
  dsimp only [CircResProofRat.width, CircResProof.toRat, CircResProof.width, circStepsWidth]
  rw [List.foldl_map]

private def prodDen {n : Nat} : List (CircResStepRat n) → Nat
  | [] => 1
  | s :: ss => s.flow.den * prodDen ss

private theorem prodDen_pos {n : Nat} (steps : List (CircResStepRat n)) : 0 < prodDen steps := by
  induction steps with
  | nil => exact Nat.zero_lt_one
  | cons s ss ih =>
      dsimp only [prodDen]
      exact Nat.mul_pos s.flow.den_pos ih

private theorem den_dvd_prodDen {n : Nat} {steps : List (CircResStepRat n)}
    {s : CircResStepRat n} (hs : s ∈ steps) : s.flow.den ∣ prodDen steps := by
  induction steps with
  | nil => cases hs
  | cons x xs ih =>
      dsimp only [prodDen]
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left _ _)

/-- Clear rational denominators to compile `CircResProofRat cnf` into `CircResProof cnf`
with identical step count (`size`) and exact `width`. -/
def CircResProofRat.toInt {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf) : CircResProof cnf :=
  let D := prodDen π.steps
  have hDpos : 0 < D := prodDen_pos π.steps
  have hDposQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
  let scaleStep : CircResStepRat n → CircResStep n :=
    fun s => ⟨s.rule, s.flow.num.natAbs * (D / s.flow.den)⟩
  have hscale_eq : ∀ s ∈ π.steps, ((scaleStep s).flow : ℚ) = (D : ℚ) * s.flow := fun s hs => by
    have hpos := π.flows_pos s hs
    have hdvd : s.flow.den ∣ D := den_dvd_prodDen hs
    have hnum_pos : 0 < s.flow.num := Rat.num_pos.mpr hpos
    have hnum_cast : ((s.flow.num.natAbs : Nat) : ℚ) = (s.flow.num : ℚ) := by
      have h1 : ((s.flow.num.natAbs : Int) : ℚ) = (s.flow.num : ℚ) := by
        exact_mod_cast Int.natAbs_of_nonneg (le_of_lt hnum_pos)
      simpa only [Int.cast_natCast] using h1
    have hdiv_cast : ((D / s.flow.den : Nat) : ℚ) * (s.flow.den : ℚ) = (D : ℚ) := by
      have hmul : (D / s.flow.den) * s.flow.den = D := Nat.div_mul_cancel hdvd
      exact_mod_cast hmul
    have hden_ne : (s.flow.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.flow.den_pos
    have hrat_eq : s.flow = (s.flow.num : ℚ) / (s.flow.den : ℚ) := (Rat.num_div_den s.flow).symm
    dsimp only [scaleStep]
    calc ((s.flow.num.natAbs * (D / s.flow.den) : Nat) : ℚ)
        = (s.flow.num : ℚ) * ((D / s.flow.den : Nat) : ℚ) := by rw [Nat.cast_mul, hnum_cast]
      _ = ((D / s.flow.den : Nat) : ℚ) * (s.flow.den : ℚ) *
            ((s.flow.num : ℚ) / (s.flow.den : ℚ)) := by
            field_simp [hden_ne]
      _ = (D : ℚ) * s.flow := by rw [hdiv_cast, ← hrat_eq]
  have hin_eq : ∀ C : CClause n, (inflow (π.steps.map scaleStep) C : ℚ) =
      (D : ℚ) * inflowRat π.steps C := fun C => by
    dsimp only [inflow, inflowRat]
    rw [natSum_ratCast, ratSum_map, ← ratSum_mul_left]
    refine ratSum_congr fun s hs => ?_
    rw [Nat.cast_mul, hscale_eq s hs, mul_assoc]
  have hout_eq : ∀ C : CClause n, (outflow (π.steps.map scaleStep) C : ℚ) =
      (D : ℚ) * outflowRat π.steps C := fun C => by
    dsimp only [outflow, outflowRat]
    rw [natSum_ratCast, ratSum_map, ← ratSum_mul_left]
    refine ratSum_congr fun s hs => ?_
    rw [Nat.cast_mul, hscale_eq s hs, mul_assoc]
  { steps := π.steps.map scaleStep
    flows_pos := fun s hs => by
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      have hpos := π.flows_pos s₀ hs₀
      have hnum_pos : 0 < s₀.flow.num := Rat.num_pos.mpr hpos
      have hdvd : s₀.flow.den ∣ D := den_dvd_prodDen hs₀
      have h1 : 0 < s₀.flow.num.natAbs := by omega
      have h2 : 0 < D / s₀.flow.den := Nat.div_pos (Nat.le_of_dvd hDpos hdvd) s₀.flow.den_pos
      exact Nat.mul_pos h1 h2
    axioms_valid := fun s hs => by
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      exact π.axioms_valid s₀ hs₀
    empty_net_pos := by
      have hq : (outflow (π.steps.map scaleStep) (CClause.empty n) : ℚ) <
          (inflow (π.steps.map scaleStep) (CClause.empty n) : ℚ) := by
        rw [hout_eq, hin_eq]
        exact mul_lt_mul_of_pos_left π.empty_net_pos hDposQ
      exact_mod_cast hq
    nonempty_balanced := fun C hne => by
      have hq : (outflow (π.steps.map scaleStep) C : ℚ) ≤
          (inflow (π.steps.map scaleStep) C : ℚ) := by
        rw [hout_eq, hin_eq]
        exact mul_le_mul_of_nonneg_left (π.nonempty_balanced C hne) (le_of_lt hDposQ)
      exact_mod_cast hq }

/-- `CircResProofRat.toInt` preserves exact proof size. -/
@[simp] theorem CircResProofRat.toInt_size {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf) :
    π.toInt.size = π.size :=
  List.length_map _

/-- `CircResProofRat.toInt` preserves exact proof width. -/
@[simp] theorem CircResProofRat.toInt_width {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf) :
    π.toInt.width = π.width := by
  dsimp only [CircResProof.width, circStepsWidth, CircResProofRat.toInt, CircResProofRat.width]
  rw [List.foldl_map]

/-! ## Section 3: Unconditional Soundness of Circular Resolution (`circRes_sound`) -/

/-- Deduplicated list of all clauses appearing as premises or conclusions in `steps`. -/
def activeClauses {n : Nat} (steps : List (CircResStep n)) : List (CClause n) :=
  dedupLits (steps.flatMap fun s => s.rule.premises ++ s.rule.conclusions)

/-- `activeClauses steps` is duplicate-free (`Nodup`). -/
theorem nodup_activeClauses {n : Nat} (steps : List (CircResStep n)) :
    (activeClauses steps).Nodup :=
  nodup_dedupLits _

/-- Every premise clause of a step in `steps` belongs to `activeClauses steps`. -/
theorem mem_activeClauses_of_premise {n : Nat} {steps : List (CircResStep n)}
    {s : CircResStep n} {C : CClause n} (hs : s ∈ steps) (hC : C ∈ s.rule.premises) :
    C ∈ activeClauses steps :=
  mem_dedupLits.mpr (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_left _ hC⟩)

/-- Every conclusion clause of a step in `steps` belongs to `activeClauses steps`. -/
theorem mem_activeClauses_of_conclusion {n : Nat} {steps : List (CircResStep n)}
    {s : CircResStep n} {C : CClause n} (hs : s ∈ steps) (hC : C ∈ s.rule.conclusions) :
    C ∈ activeClauses steps :=
  mem_dedupLits.mpr (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_right _ hC⟩)

/-- Every clause in `activeClauses steps` has width at most `circStepsWidth steps`. -/
theorem width_le_circStepsWidth_of_mem_active {n : Nat} {steps : List (CircResStep n)}
    {C : CClause n} (hC : C ∈ activeClauses steps) : C.width ≤ circStepsWidth steps := by
  obtain ⟨s, hs, hmem⟩ := List.mem_flatMap.mp (mem_dedupLits.mp hC)
  rcases List.mem_append.mp hmem with hp | hc
  · exact Nat.le_trans (s.rule.width_le_maxWidth_of_mem_premises hp) (maxWidth_le_circStepsWidth hs)
  · exact Nat.le_trans (s.rule.width_le_maxWidth_of_mem_conclusions hc)
      (maxWidth_le_circStepsWidth hs)

/-- Length bound: `(activeClauses steps).length ≤ 3 * steps.length`. -/
theorem length_activeClauses_le {n : Nat} (steps : List (CircResStep n)) :
    (activeClauses steps).length ≤ 3 * steps.length := by
  have h2 : (steps.flatMap fun s => s.rule.premises ++ s.rule.conclusions).length ≤
      3 * steps.length := by
    induction steps with
    | nil => exact Nat.le_refl 0
    | cons s rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
        have hr : (s.rule.premises ++ s.rule.conclusions).length ≤ 3 := by
          cases s.rule <;> simp [CircResRule.premises, CircResRule.conclusions]
        omega
  exact Nat.le_trans (length_dedupLits_le _) h2

/-- Summing `countEq xs C * g C` over any duplicate-free superset `S ⊇ xs` equals `natSum xs g`. -/
theorem natSum_countEq_mul {α : Type} [DecidableEq α] (S xs : List α)
    (hnd : S.Nodup) (hsub : ∀ x ∈ xs, x ∈ S) (g : α → Nat) :
    natSum S (fun C => countEq xs C * g C) = natSum xs g := by
  induction xs with
  | nil =>
      exact natSum_zero_of_all fun C _ => by simp only [countEq, Nat.zero_mul]
  | cons y ys ih =>
      have hy : y ∈ S := hsub y List.mem_cons_self
      have hys : ∀ x ∈ ys, x ∈ S := fun x hx => hsub x (List.mem_cons_of_mem y hx)
      have hsplit : natSum S (fun C => countEq (y :: ys) C * g C) =
          natSum S (fun C => (if y = C then g C else 0) + countEq ys C * g C) :=
        natSum_congr fun C _ => by
          dsimp only [countEq]
          split_ifs <;> ring
      have hadd : ∀ (l : List α) (f₁ f₂ : α → Nat),
          natSum l (fun x => f₁ x + f₂ x) = natSum l f₁ + natSum l f₂ := by
        intro l f₁ f₂
        induction l with
        | nil => rfl
        | cons z zs ihz => simp only [natSum_cons]; omega
      have hsingle : natSum S (fun C => if y = C then g C else 0) = g y := by
        have hgen : ∀ (l : List α), l.Nodup → y ∈ l →
            natSum l (fun C => if y = C then g C else 0) = g y := by
          intro l
          induction l with
          | nil => intro _ hm; cases hm
          | cons z zs ihs =>
              intro hl_nd hmem_l
              obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hl_nd
              rw [natSum_cons]
              rcases List.mem_cons.mp hmem_l with hyz | hmem
              · subst hyz
                simp only [↓reduceIte]
                have hz0 : natSum zs (fun C => if y = C then g C else 0) = 0 :=
                  natSum_zero_of_all fun C hC => by
                    have hne : y ≠ C := fun heq => hz_nin (heq ▸ hC)
                    simp only [hne, ↓reduceIte]
                rw [hz0, Nat.add_zero]
              · have hne : y ≠ z := fun heq => hz_nin (heq ▸ hmem)
                simp only [hne, ↓reduceIte, Nat.zero_add]
                exact ihs hzs_nd hmem
        exact hgen S hnd hy
      rw [hsplit, hadd, hsingle, ih hys, natSum_cons]

/-- Falsified-clause indicator: `1` if `a` falsifies `C`, and `0` if `a` satisfies `C`. -/
def falsInd {n : Nat} (a : Assignment n) (C : CClause n) : Nat :=
  if C.eval a then 0 else 1

/-- Every valid `CircResRule` has `#(falsified conclusions) ≤ #(falsified premises)` under
any assignment satisfying `cnf` (exact equality for Axiom, Split, and SymRes). -/
theorem rule_falsified_conclusions_le_premises {n : Nat} {cnf : CNF n} {r : CircResRule n}
    (a : Assignment n) (ha : cnf.eval a = true) (hv : r.isValid cnf = true) :
    natSum r.conclusions (falsInd a) ≤ natSum r.premises (falsInd a) := by
  cases r with
  | axiomRule c =>
      have hc_mem : c ∈ cnf := of_decide_eq_true hv
      have hc_sat : c.eval a = true := (CNF.eval_eq_true_iff cnf a).mp ha c hc_mem
      dsimp only [CircResRule.conclusions, CircResRule.premises, natSum, falsInd]
      rw [CClause.ofClause_eval, hc_sat]
      simp only [↓reduceIte, Nat.add_zero, Nat.le_refl]
  | split base v =>
      dsimp only [CircResRule.conclusions, CircResRule.premises, natSum, falsInd]
      simp only [CClause.eval_insert, Lit.eval, Nat.add_zero]
      cases base.eval a <;> cases a v <;> decide
  | symRes base v =>
      dsimp only [CircResRule.conclusions, CircResRule.premises, natSum, falsInd]
      simp only [CClause.eval_insert, Lit.eval, Nat.add_zero]
      cases base.eval a <;> cases a v <;> decide
  | weaken base l =>
      dsimp only [CircResRule.conclusions, CircResRule.premises, natSum, falsInd]
      simp only [CClause.eval_insert, Nat.add_zero]
      cases base.eval a <;> cases l.eval a <;> decide

/-- **Unconditional Soundness of Circular Resolution (`circRes_sound`, `[propext, Quot.sound]`):**
If a CNF formula `cnf` possesses a flow-balanced `CircResProof cnf` (with arbitrary directed
cycles), then `cnf` is unsatisfiable. -/
theorem circRes_sound {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      let S := dedupLits (CClause.empty n :: activeClauses π.steps)
      have hS_nd : S.Nodup := nodup_dedupLits _
      have h_emp_S : CClause.empty n ∈ S := mem_dedupLits.mpr List.mem_cons_self
      have h_prem_S : ∀ s ∈ π.steps, ∀ C ∈ s.rule.premises, C ∈ S := fun s hs C hC =>
        mem_dedupLits.mpr (List.mem_cons_of_mem _ (mem_activeClauses_of_premise hs hC))
      have h_conc_S : ∀ s ∈ π.steps, ∀ C ∈ s.rule.conclusions, C ∈ S := fun s hs C hC =>
        mem_dedupLits.mpr (List.mem_cons_of_mem _ (mem_activeClauses_of_conclusion hs hC))
      -- Double count total falsified inflow vs. total falsified outflow over `S`:
      have hin_swap : natSum S (fun C => inflow π.steps C * falsInd a C) =
          natSum π.steps (fun s => s.flow * natSum s.rule.conclusions (falsInd a)) := by
        dsimp only [inflow]
        calc natSum S (fun C => natSum π.steps (fun s => s.flow * countEq s.rule.conclusions C) *
              falsInd a C)
            = natSum S (fun C => natSum π.steps
                (fun s => s.flow * (countEq s.rule.conclusions C * falsInd a C))) := by
                refine natSum_congr fun C _ => ?_
                rw [← natSum_mul_right]
                exact natSum_congr fun s _ => Nat.mul_assoc _ _ _
          _ = natSum π.steps (fun s => natSum S
                (fun C => s.flow * (countEq s.rule.conclusions C * falsInd a C))) :=
                natSum_comm S π.steps _
          _ = natSum π.steps (fun s => s.flow * natSum s.rule.conclusions (falsInd a)) := by
                refine natSum_congr fun s hs => ?_
                rw [natSum_mul_left, natSum_countEq_mul S s.rule.conclusions hS_nd (h_conc_S s hs)]
      have hout_swap : natSum S (fun C => outflow π.steps C * falsInd a C) =
          natSum π.steps (fun s => s.flow * natSum s.rule.premises (falsInd a)) := by
        dsimp only [outflow]
        calc natSum S (fun C => natSum π.steps (fun s => s.flow * countEq s.rule.premises C) *
              falsInd a C)
            = natSum S (fun C => natSum π.steps
                (fun s => s.flow * (countEq s.rule.premises C * falsInd a C))) := by
                refine natSum_congr fun C _ => ?_
                rw [← natSum_mul_right]
                exact natSum_congr fun s _ => Nat.mul_assoc _ _ _
          _ = natSum π.steps (fun s => natSum S
                (fun C => s.flow * (countEq s.rule.premises C * falsInd a C))) :=
                natSum_comm S π.steps _
          _ = natSum π.steps (fun s => s.flow * natSum s.rule.premises (falsInd a)) := by
                refine natSum_congr fun s hs => ?_
                rw [natSum_mul_left, natSum_countEq_mul S s.rule.premises hS_nd (h_prem_S s hs)]
      -- Step-by-step upper bound: `falsified_inflow ≤ falsified_outflow`:
      have h_le : natSum S (fun C => inflow π.steps C * falsInd a C) ≤
          natSum S (fun C => outflow π.steps C * falsInd a C) := by
        rw [hin_swap, hout_swap]
        exact natSum_le_natSum fun s hs =>
          Nat.mul_le_mul_left s.flow
            (rule_falsified_conclusions_le_premises a ha (π.axioms_valid s hs))
      -- Clause-by-clause strict lower bound: `falsified_outflow < falsified_inflow` via `⊥ ∈ S`:
      have h_lt : natSum S (fun C => outflow π.steps C * falsInd a C) <
          natSum S (fun C => inflow π.steps C * falsInd a C) := by
        have hstrict : ∀ (xs : List (CClause n)), CClause.empty n ∈ xs →
            (∀ C ∈ xs, C ≠ CClause.empty n → outflow π.steps C ≤ inflow π.steps C) →
            natSum xs (fun C => outflow π.steps C * falsInd a C) <
              natSum xs (fun C => inflow π.steps C * falsInd a C) := by
          intro xs
          induction xs with
          | nil => intro hm; cases hm
          | cons C rest ih =>
              intro hmem hbal
              rw [natSum_cons, natSum_cons]
              by_cases hC : C = CClause.empty n
              · subst hC
                have hfe : falsInd a (CClause.empty n) = 1 := rfl
                rw [hfe, Nat.mul_one, Nat.mul_one]
                have hrest_le : natSum rest (fun D => outflow π.steps D * falsInd a D) ≤
                    natSum rest (fun D => inflow π.steps D * falsInd a D) :=
                  natSum_le_natSum fun D hD => by
                    by_cases hDe : D = CClause.empty n
                    · subst hDe
                      exact Nat.mul_le_mul_right _ (Nat.le_of_lt π.empty_net_pos)
                    · exact Nat.mul_le_mul_right _ (hbal D (List.mem_cons_of_mem _ hD) hDe)
                exact Nat.add_lt_add_of_lt_of_le π.empty_net_pos hrest_le
              · rcases List.mem_cons.mp hmem with rfl | hrest
                · exact False.elim (hC rfl)
                · have hCle := Nat.mul_le_mul_right (falsInd a C)
                    (hbal C List.mem_cons_self hC)
                  have hrest_lt := ih hrest fun D hD hne => hbal D (List.mem_cons_of_mem _ hD) hne
                  exact Nat.add_lt_add_of_le_of_lt hCle hrest_lt
        exact hstrict S h_emp_S fun C _ hne => π.nonempty_balanced C hne
      omega

/-- Word-level soundness of `CircResProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem circRes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : CircResProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (circRes_sound π)

/-- Unconditional soundness of rational-flow Circular Resolution (`CircResProofRat`). -/
theorem circResRat_sound {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf) : cnf.Unsatisfiable :=
  circRes_sound π.toInt

/-- Concrete `CNFProofSystem` instance for Circular Resolution (`CircResProof`). -/
def circResSystem : CNFProofSystem where
  Proof := CircResProof
  size := CircResProof.bitSize
  sound := circRes_sound

/-! ## Section 4: Weakening Chains & Simulation of `DAGRes` and `TreeRes` -/

/-- Chain of single-literal weakening steps adding each literal of `lits` to `base` with flow `w`. -/
def weakenChain {n : Nat} (base : CClause n) : List (Lit n) → Nat → List (CircResStep n)
  | [], _ => []
  | l :: ls, w => ⟨.weaken base l, w⟩ :: weakenChain (base.insert l) ls w

/-- Length of `weakenChain base ls w` equals `ls.length`. -/
@[simp] theorem weakenChain_length {n : Nat} (base : CClause n) (ls : List (Lit n)) (w : Nat) :
    (weakenChain base ls w).length = ls.length := by
  induction ls generalizing base with
  | nil => rfl
  | cons l rest ih => simp only [weakenChain, List.length_cons, ih]

/-- Every step in `weakenChain base ls w` has flow `w` and is valid for any `cnf`. -/
theorem weakenChain_step_props {n : Nat} (cnf : CNF n) (base : CClause n)
    (ls : List (Lit n)) (w : Nat) :
    ∀ s ∈ weakenChain base ls w, s.flow = w ∧ s.rule.isValid cnf = true := by
  induction ls generalizing base with
  | nil => intro _ h; cases h
  | cons l rest ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact ⟨rfl, rfl⟩
      · exact ih (base.insert l) s hmem

/-- Width bound: if `base` and all `ls` lie inside `target`, every step in `weakenChain`
has `maxWidth ≤ target.width`. -/
theorem weakenChain_maxWidth_le {n : Nat} (base target : CClause n) (ls : List (Lit n)) (w : Nat)
    (hb : ∀ l ∈ base.lits, l ∈ target.lits) (hls : ∀ l ∈ ls, l ∈ target.lits) :
    ∀ s ∈ weakenChain base ls w, s.rule.maxWidth ≤ target.width := by
  induction ls generalizing base with
  | nil => intro _ h; cases h
  | cons l rest ih =>
      have hl_t : l ∈ target.lits := hls l List.mem_cons_self
      have hb' : ∀ x ∈ (base.insert l).lits, x ∈ target.lits := fun x hx =>
        ((CClause.mem_insert l x base).mp hx).elim (fun hxl => hxl ▸ hl_t) (hb x)
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · dsimp only [CircResRule.maxWidth]
        exact Nat.max_le.mpr
          ⟨CClause.width_le_of_subset hb, CClause.width_le_of_subset hb'⟩
      · exact ih (base.insert l) hb' (fun x hx => hls x (List.mem_cons_of_mem _ hx)) s hmem

/-- Exact telescoping net-flow identity for `weakenChain`:
consumes `w` at `base`, produces `w` at `base.insertList ls`, and cancels all intermediates. -/
theorem netFlow_weakenChain {n : Nat} (base : CClause n) (ls : List (Lit n)) (w : Nat)
    (C : CClause n) :
    netFlow (weakenChain base ls w) C =
      (if base.insertList ls = C then (w : Int) else 0) - (if base = C then (w : Int) else 0) := by
  induction ls generalizing base with
  | nil =>
      dsimp only [weakenChain, CClause.insertList]
      rw [netFlow_nil]
      exact (sub_self _).symm
  | cons l rest ih =>
      dsimp only [weakenChain]
      rw [netFlow_cons, netFlow_singleton_weaken, ih (base.insert l)]
      have hfin : (base.insert l).insertList rest = base.insertList (l :: rest) := by
        apply CClause.ext_mem
        intro x
        simp only [CClause.mem_insertList, CClause.mem_insert, List.mem_cons]
        tauto
      rw [hfin]
      omega

/-- Single-literal weakening chain transforming `base` into `target` (when `base ⊆ target`). -/
def weakenTo {n : Nat} (base target : CClause n) (w : Nat) : List (CircResStep n) :=
  weakenChain base (target.lits.filter (fun l => decide (l ∉ base.lits))) w

/-- Length of `weakenTo base target w` is at most `target.width`. -/
theorem weakenTo_length_le {n : Nat} (base target : CClause n) (w : Nat) :
    (weakenTo base target w).length ≤ target.width := by
  dsimp only [weakenTo, CClause.width]
  rw [weakenChain_length]
  exact List.length_filter_le _ _

/-- Step properties of `weakenTo`: all flows equal `w`, all steps are valid, and
every step has `maxWidth ≤ target.width` whenever `base ⊆ target`. -/
theorem weakenTo_props {n : Nat} (cnf : CNF n) {base target : CClause n} (w : Nat)
    (hsub : ∀ l ∈ base.lits, l ∈ target.lits) :
    ∀ s ∈ weakenTo base target w,
      s.flow = w ∧ s.rule.isValid cnf = true ∧ s.rule.maxWidth ≤ target.width := by
  intro s hs
  obtain ⟨hf, hv⟩ := weakenChain_step_props cnf base _ w s hs
  have hw := weakenChain_maxWidth_le base target _ w hsub
    (fun l hl => (List.mem_filter.mp hl).1) s hs
  exact ⟨hf, hv, hw⟩

/-- Exact net flow of `weakenTo base target w` when `base ⊆ target`. -/
theorem netFlow_weakenTo {n : Nat} {base target : CClause n} (w : Nat)
    (hsub : ∀ l ∈ base.lits, l ∈ target.lits) (C : CClause n) :
    netFlow (weakenTo base target w) C =
      (if target = C then (w : Int) else 0) - (if base = C then (w : Int) else 0) := by
  dsimp only [weakenTo]
  rw [netFlow_weakenChain]
  have heq : base.insertList (target.lits.filter (fun l => decide (l ∉ base.lits))) = target := by
    apply CClause.ext_mem
    intro x
    rw [CClause.mem_insertList, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨hxt, _⟩ | hxb)
      · exact hxt
      · exact hsub x hxb
    · intro hxt
      by_cases hxb : x ∈ base.lits
      · exact Or.inr hxb
      · exact Or.inl ⟨hxt, hxb⟩
  rw [heq]

private theorem dagStepsValid_step_at {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (k : Nat) (hk : k < steps.length),
      dagStepsValid cnf prev steps = true →
      steps[k].isValid cnf (prev ++ (steps.take k).map DAGResStep.clause) = true
  | [], _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | s :: ss, prev, 0, _, hv => by
      simp only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero]
      exact (Bool.and_eq_true _ _).mp hv |>.1
  | s :: ss, prev, k + 1, hk, hv => by
      have hk' : k < ss.length := Nat.lt_of_succ_lt_succ hk
      have hv2 := (Bool.and_eq_true _ _).mp hv |>.2
      have ih := dagStepsValid_step_at ss (prev ++ [s.clause]) k hk' hv2
      simpa only [List.take_succ_cons, List.map_cons, List.append_assoc,
        List.singleton_append, List.getElem_cons_succ] using ih

/-- Compile the first `k` steps of a `DAGResStep` list into flow-balanced `CircResStep`s
meeting backward flow demand `w : Nat → Nat`. -/
def compileDAGToCircRes {n : Nat} (steps : List (DAGResStep n)) :
    Nat → (Nat → Nat) → List (CircResStep n)
  | 0, _ => []
  | k + 1, w =>
      let wk := w k
      if wk = 0 then
        compileDAGToCircRes steps k w
      else
        match steps[k]? with
        | none => compileDAGToCircRes steps k w
        | some (.axiomClause c) =>
            ⟨.axiomRule c, wk⟩ :: compileDAGToCircRes steps k w
        | some (.weaken idx c) =>
            let c₀ := (steps[idx]?.map DAGResStep.clause).getD []
            let w' := fun i => if i = idx then w i + wk else w i
            weakenTo (CClause.ofClause c₀) (CClause.ofClause c) wk ++
              compileDAGToCircRes steps k w'
        | some (.resolve v iL iR c) =>
            let cL := (steps[iL]?.map DAGResStep.clause).getD []
            let cR := (steps[iR]?.map DAGResStep.clause).getD []
            let C := CClause.ofClause c
            let w' := fun i => w i + (if i = iL then wk else 0) + (if i = iR then wk else 0)
            weakenTo (CClause.ofClause cL) (C.insert ⟨v, true⟩) wk ++
              weakenTo (CClause.ofClause cR) (C.insert ⟨v, false⟩) wk ++
              [⟨.symRes C v, wk⟩] ++
              compileDAGToCircRes steps k w'

private def dagDemandNet {n : Nat} (steps : List (DAGResStep n)) (k : Nat)
    (w : Nat → Nat) (C : CClause n) : Int :=
  intSum (List.range k) (fun i =>
    if CClause.ofClause ((steps[i]?.map DAGResStep.clause).getD []) = C then (w i : Int) else 0)

private theorem dagDemandNet_succ {n : Nat} (steps : List (DAGResStep n)) (k : Nat)
    (w : Nat → Nat) (C : CClause n) :
    dagDemandNet steps (k + 1) w C =
      dagDemandNet steps k w C +
      (if CClause.ofClause ((steps[k]?.map DAGResStep.clause).getD []) = C then (w k : Int) else 0) := by
  dsimp only [dagDemandNet]
  rw [List.range_succ, intSum_append, intSum_cons, intSum_nil, Int.add_zero]

private theorem dagDemandNet_add_single {n : Nat} (steps : List (DAGResStep n)) {k idx : Nat}
    (hidx : idx < k) (w : Nat → Nat) (d : Nat) (C : CClause n) :
    dagDemandNet steps k (fun i => if i = idx then w i + d else w i) C =
      dagDemandNet steps k w C +
      (if CClause.ofClause ((steps[idx]?.map DAGResStep.clause).getD []) = C then (d : Int) else 0) := by
  dsimp only [dagDemandNet]
  have hgen : ∀ (xs : List Nat), xs.Nodup → idx ∈ xs →
      intSum xs (fun i =>
        if CClause.ofClause ((steps[i]?.map DAGResStep.clause).getD []) = C
        then ((if i = idx then w i + d else w i : Nat) : Int) else 0) =
      intSum xs (fun i =>
        if CClause.ofClause ((steps[i]?.map DAGResStep.clause).getD []) = C
        then (w i : Int) else 0) +
      (if CClause.ofClause ((steps[idx]?.map DAGResStep.clause).getD []) = C then (d : Int) else 0) := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons x rest ih =>
        obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        rw [intSum_cons, intSum_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · have hrest_eq : intSum rest (fun i =>
              if CClause.ofClause ((steps[i]?.map DAGResStep.clause).getD []) = C
              then ((if i = idx then w i + d else w i : Nat) : Int) else 0) =
            intSum rest (fun i =>
              if CClause.ofClause ((steps[i]?.map DAGResStep.clause).getD []) = C
              then (w i : Int) else 0) :=
            intSum_congr fun i hi => by
              have hne : i ≠ idx := fun h => hx_nin (h ▸ hi)
              simp only [hne, ↓reduceIte]
          simp only [↓reduceIte, hrest_eq]
          split_ifs <;> omega
        · have hne : x ≠ idx := fun h => hx_nin (h ▸ hrest)
          simp only [hne, ↓reduceIte]
          rw [ih hrest_nd hrest]
          omega
  exact hgen (List.range k) List.nodup_range (List.mem_range.mpr hidx)

private theorem dagDemandNet_add_two {n : Nat} (steps : List (DAGResStep n)) {k iL iR : Nat}
    (hL : iL < k) (hR : iR < k) (w : Nat → Nat) (d : Nat) (C : CClause n) :
    dagDemandNet steps k (fun i => w i + (if i = iL then d else 0) + (if i = iR then d else 0)) C =
      dagDemandNet steps k w C +
      (if CClause.ofClause ((steps[iL]?.map DAGResStep.clause).getD []) = C then (d : Int) else 0) +
      (if CClause.ofClause ((steps[iR]?.map DAGResStep.clause).getD []) = C then (d : Int) else 0) := by
  let w₁ : Nat → Nat := fun i => if i = iL then w i + d else w i
  have hw₁ : (fun i => w i + (if i = iL then d else 0) + (if i = iR then d else 0)) =
      (fun i => if i = iR then w₁ i + d else w₁ i) := by
    funext i
    dsimp only [w₁]
    split_ifs <;> omega
  rw [hw₁, dagDemandNet_add_single steps hR w₁ d C, dagDemandNet_add_single steps hL w d C]

private theorem compileDAGToCircRes_spec {n : Nat} {cnf : CNF n} {steps : List (DAGResStep n)}
    (hval : dagStepsValid cnf [] steps = true) :
    ∀ (k : Nat), k ≤ steps.length → ∀ (w : Nat → Nat) (B : Nat),
      (∀ i < k, w i ≤ B) →
      let out := compileDAGToCircRes steps k w
      (∀ C : CClause n, netFlow out C = dagDemandNet steps k w C) ∧
      (∀ s ∈ out, 0 < s.flow ∧ s.flow ≤ B * 3 ^ k ∧ s.rule.isValid cnf = true ∧
        s.rule.maxWidth ≤ dagStepsWidth steps + 1) ∧
      out.length ≤ (2 * dagStepsWidth steps + 3) * k := by
  intro k
  induction k with
  | zero =>
      intro _ w B _
      dsimp only
      exact ⟨fun _ => rfl, (fun _ h => nomatch h), Nat.le_refl 0⟩
  | succ k ih =>
      intro hk w B hB
      have hkl : k < steps.length := Nat.lt_of_succ_le hk
      have hkle : k ≤ steps.length := Nat.le_of_lt hkl
      have hpow_le : B * 3 ^ k ≤ B * 3 ^ (k + 1) :=
        Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
      have hlen_step : (2 * dagStepsWidth steps + 3) * k ≤
          (2 * dagStepsWidth steps + 3) * (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ k)
      dsimp only [compileDAGToCircRes]
      split_ifs with hwk0
      · obtain ⟨ih_net, ih_props, ih_len⟩ := ih hkle w B (fun i hi => hB i (Nat.lt_succ_of_lt hi))
        refine ⟨fun C => ?_, fun s hs => ?_, Nat.le_trans ih_len hlen_step⟩
        · rw [dagDemandNet_succ, hwk0]
          have hz : (if CClause.ofClause ((steps[k]?.map DAGResStep.clause).getD []) = C
              then ((0 : Nat) : Int) else 0) = 0 := by split_ifs <;> rfl
          rw [hz, Int.add_zero]
          exact ih_net C
        · obtain ⟨h1, h2, h3, h4⟩ := ih_props s hs
          exact ⟨h1, Nat.le_trans h2 hpow_le, h3, h4⟩
      · have hwk_pos : 0 < w k := Nat.pos_of_ne_zero hwk0
        have hwk_B : w k ≤ B := hB k (Nat.lt_succ_self k)
        have hget : steps[k]? = some steps[k] := List.getElem?_eq_getElem hkl
        have hstep_mem : steps[k] ∈ steps := List.getElem_mem hkl
        have hstep_val := dagStepsValid_step_at steps [] k hkl hval
        simp only [List.nil_append] at hstep_val
        have hstep_w : clauseWidth steps[k].clause ≤ dagStepsWidth steps :=
          clauseWidth_le_dagStepsWidth hstep_mem
        rw [hget]
        cases hsk : steps[k] with
        | axiomClause c =>
            rw [hsk] at hstep_val hstep_w
            have hc_mem : c ∈ cnf := of_decide_eq_true hstep_val
            obtain ⟨ih_net, ih_props, ih_len⟩ :=
              ih hkle w B (fun i hi => hB i (Nat.lt_succ_of_lt hi))
            refine ⟨fun C => ?_, fun s hs => ?_, ?_⟩
            · dsimp only
              rw [netFlow_cons, netFlow_singleton_axiom, ih_net C, dagDemandNet_succ, hget, hsk]
              simp only [Option.map_some, Option.getD_some, DAGResStep.clause]
              by_cases hC : CClause.ofClause c = C <;> simp only [hC, ↓reduceIte] <;> omega
            · rcases List.mem_cons.mp hs with rfl | hmem
              · refine ⟨hwk_pos, Nat.le_trans hwk_B ?_, decide_eq_true hc_mem, ?_⟩
                · exact Nat.le_mul_of_pos_right B (Nat.pow_pos (by decide))
                · dsimp only [CircResRule.maxWidth]
                  rw [CClause.ofClause_width]
                  exact Nat.le_trans hstep_w (Nat.le_succ _)
              · obtain ⟨h1, h2, h3, h4⟩ := ih_props s hmem
                exact ⟨h1, Nat.le_trans h2 hpow_le, h3, h4⟩
            · simp only [List.length_cons]
              rw [Nat.mul_succ]
              omega
        | weaken idx c =>
            rw [hsk] at hstep_val hstep_w
            dsimp only [DAGResStep.isValid] at hstep_val
            let prev := (steps.take k).map DAGResStep.clause
            cases hpi : prev[idx]? with
            | none => rw [hpi] at hstep_val; cases hstep_val
            | some c₀ =>
                rw [hpi] at hstep_val
                have hidx_lt : idx < k := by
                  have hlt := (List.getElem?_eq_some_iff.mp hpi).1
                  have hplen : prev.length = k := by
                    dsimp only [prev]; rw [List.length_map, List.length_take]; omega
                  omega
                have hidx_s : idx < steps.length := Nat.lt_trans hidx_lt hkl
                have hc0_eq : (steps[idx]?.map DAGResStep.clause).getD [] = c₀ := by
                  have h1 : prev[idx]? = some (steps[idx].clause) := by
                    dsimp only [prev]
                    rw [List.getElem?_map, List.getElem?_take_of_lt hidx_lt,
                      List.getElem?_eq_getElem hidx_s]
                    rfl
                  rw [h1] at hpi
                  cases hpi
                  rw [List.getElem?_eq_getElem hidx_s]
                  rfl
                have hsub : ∀ l ∈ (CClause.ofClause c₀).lits, l ∈ (CClause.ofClause c).lits := by
                  intro l hl
                  rw [CClause.mem_ofClause] at hl ⊢
                  exact of_decide_eq_true (List.all_eq_true.mp hstep_val l hl)
                let w' : Nat → Nat := fun i => if i = idx then w i + w k else w i
                have hw'_le : ∀ i < k, w' i ≤ 3 * B := fun i hi => by
                  dsimp only [w']
                  have hwi := hB i (Nat.lt_succ_of_lt hi)
                  split_ifs <;> omega
                obtain ⟨ih_net, ih_props, ih_len⟩ := ih hkle w' (3 * B) hw'_le
                have hpow_3 : 3 * B * 3 ^ k = B * 3 ^ (k + 1) := by
                  rw [Nat.pow_succ]; ring
                refine ⟨fun C => ?_, fun s hs => ?_, ?_⟩
                · dsimp only
                  rw [netFlow_append, hc0_eq, netFlow_weakenTo (w k) hsub C, ih_net C,
                    dagDemandNet_add_single steps hidx_lt w (w k) C, hc0_eq,
                    dagDemandNet_succ, hget, hsk]
                  simp only [Option.map_some, Option.getD_some, DAGResStep.clause]
                  by_cases h1 : CClause.ofClause c = C <;>
                    by_cases h2 : CClause.ofClause c₀ = C <;>
                    simp only [h1, h2, ↓reduceIte] <;> omega
                · rcases List.mem_append.mp hs with hwt | hrec
                  · rw [hc0_eq] at hwt
                    obtain ⟨hf, hv, hw⟩ := weakenTo_props cnf (w k) hsub s hwt
                    rw [CClause.ofClause_width] at hw
                    refine ⟨hf ▸ hwk_pos, ?_, hv, Nat.le_trans hw (Nat.le_trans hstep_w (Nat.le_succ _))⟩
                    rw [hf]
                    exact Nat.le_trans hwk_B (Nat.le_mul_of_pos_right B (Nat.pow_pos (by decide)))
                  · obtain ⟨h1, h2, h3, h4⟩ := ih_props s hrec
                    exact ⟨h1, hpow_3 ▸ h2, h3, h4⟩
                · dsimp only
                  rw [List.length_append]
                  have hwl := weakenTo_length_le (CClause.ofClause ((steps[idx]?.map DAGResStep.clause).getD []))
                    (CClause.ofClause c) (w k)
                  rw [CClause.ofClause_width] at hwl
                  dsimp only [w', DAGResStep.clause] at ih_len hstep_w
                  rw [Nat.mul_succ]
                  omega
        | resolve v iL iR c =>
            rw [hsk] at hstep_val hstep_w
            dsimp only [DAGResStep.isValid] at hstep_val
            let prev := (steps.take k).map DAGResStep.clause
            cases hpL : prev[iL]? with
            | none => rw [hpL] at hstep_val; cases hstep_val
            | some cL =>
                cases hpR : prev[iR]? with
                | none => rw [hpL, hpR] at hstep_val; cases hstep_val
                | some cR =>
                    rw [hpL, hpR] at hstep_val
                    have hplen : prev.length = k := by
                      dsimp only [prev]; rw [List.length_map, List.length_take]; omega
                    have hiL_lt : iL < k := by
                      have h := (List.getElem?_eq_some_iff.mp hpL).1; omega
                    have hiR_lt : iR < k := by
                      have h := (List.getElem?_eq_some_iff.mp hpR).1; omega
                    have hcL_eq : (steps[iL]?.map DAGResStep.clause).getD [] = cL := by
                      have h1 : prev[iL]? = some (steps[iL].clause) := by
                        dsimp only [prev]
                        rw [List.getElem?_map, List.getElem?_take_of_lt hiL_lt,
                          List.getElem?_eq_getElem (Nat.lt_trans hiL_lt hkl)]
                        rfl
                      rw [h1] at hpL; cases hpL
                      rw [List.getElem?_eq_getElem (Nat.lt_trans hiL_lt hkl)]; rfl
                    have hcR_eq : (steps[iR]?.map DAGResStep.clause).getD [] = cR := by
                      have h1 : prev[iR]? = some (steps[iR].clause) := by
                        dsimp only [prev]
                        rw [List.getElem?_map, List.getElem?_take_of_lt hiR_lt,
                          List.getElem?_eq_getElem (Nat.lt_trans hiR_lt hkl)]
                        rfl
                      rw [h1] at hpR; cases hpR
                      rw [List.getElem?_eq_getElem (Nat.lt_trans hiR_lt hkl)]; rfl
                    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq] at hstep_val
                    let C := CClause.ofClause c
                    have hsubL : ∀ l ∈ (CClause.ofClause cL).lits,
                        l ∈ (C.insert ⟨v, true⟩).lits := fun l hl => by
                      rw [CClause.mem_ofClause] at hl
                      rw [CClause.mem_insert, CClause.mem_ofClause]
                      exact hstep_val.1.2 l hl
                    have hsubR : ∀ l ∈ (CClause.ofClause cR).lits,
                        l ∈ (C.insert ⟨v, false⟩).lits := fun l hl => by
                      rw [CClause.mem_ofClause] at hl
                      rw [CClause.mem_insert, CClause.mem_ofClause]
                      exact hstep_val.2 l hl
                    have hCw : C.width ≤ dagStepsWidth steps := by
                      dsimp only [C]; rw [CClause.ofClause_width]; exact hstep_w
                    have hCp_w : (C.insert ⟨v, true⟩).width ≤ dagStepsWidth steps + 1 :=
                      Nat.le_trans (CClause.width_insert_le _ C) (Nat.add_le_add_right hCw 1)
                    have hCn_w : (C.insert ⟨v, false⟩).width ≤ dagStepsWidth steps + 1 :=
                      Nat.le_trans (CClause.width_insert_le _ C) (Nat.add_le_add_right hCw 1)
                    let w' : Nat → Nat :=
                      fun i => w i + (if i = iL then w k else 0) + (if i = iR then w k else 0)
                    have hw'_le : ∀ i < k, w' i ≤ 3 * B := fun i hi => by
                      dsimp only [w']
                      have hwi := hB i (Nat.lt_succ_of_lt hi)
                      split_ifs <;> omega
                    obtain ⟨ih_net, ih_props, ih_len⟩ := ih hkle w' (3 * B) hw'_le
                    have hpow_3 : 3 * B * 3 ^ k = B * 3 ^ (k + 1) := by
                      rw [Nat.pow_succ]; ring
                    refine ⟨fun D => ?_, fun s hs => ?_, ?_⟩
                    · dsimp only
                      rw [netFlow_append, netFlow_append, netFlow_append, hcL_eq, hcR_eq,
                        netFlow_weakenTo (w k) hsubL D, netFlow_weakenTo (w k) hsubR D,
                        netFlow_singleton_symRes C v (w k) D, ih_net D,
                        dagDemandNet_add_two steps hiL_lt hiR_lt w (w k) D,
                        hcL_eq, hcR_eq, dagDemandNet_succ, hget, hsk]
                      simp only [Option.map_some, Option.getD_some, DAGResStep.clause, C]
                      by_cases h1 : CClause.ofClause cL = D <;>
                        by_cases h2 : CClause.ofClause cR = D <;>
                        by_cases h3 : CClause.ofClause c = D <;>
                        by_cases h4 : CClause.insert ⟨v, true⟩ (CClause.ofClause c) = D <;>
                        by_cases h5 : CClause.insert ⟨v, false⟩ (CClause.ofClause c) = D <;>
                        simp only [h1, h2, h3, h4, h5, ↓reduceIte] <;> omega
                    · rcases List.mem_append.mp hs with hpre | hrec
                      · rcases List.mem_append.mp hpre with hlr | hsym
                        · rcases List.mem_append.mp hlr with hwL | hwR
                          · rw [hcL_eq] at hwL
                            obtain ⟨hf, hv, hw⟩ := weakenTo_props cnf (w k) hsubL s hwL
                            refine ⟨hf ▸ hwk_pos, ?_, hv, Nat.le_trans hw hCp_w⟩
                            rw [hf]
                            exact Nat.le_trans hwk_B
                              (Nat.le_mul_of_pos_right B (Nat.pow_pos (by decide)))
                          · rw [hcR_eq] at hwR
                            obtain ⟨hf, hv, hw⟩ := weakenTo_props cnf (w k) hsubR s hwR
                            refine ⟨hf ▸ hwk_pos, ?_, hv, Nat.le_trans hw hCn_w⟩
                            rw [hf]
                            exact Nat.le_trans hwk_B
                              (Nat.le_mul_of_pos_right B (Nat.pow_pos (by decide)))
                        · obtain rfl := List.mem_singleton.mp hsym
                          refine ⟨hwk_pos, Nat.le_trans hwk_B
                              (Nat.le_mul_of_pos_right B (Nat.pow_pos (by decide))), rfl, ?_⟩
                          dsimp only [CircResRule.maxWidth]
                          exact Nat.max_le.mpr ⟨Nat.le_trans hCw (Nat.le_succ _),
                            Nat.max_le.mpr ⟨hCp_w, hCn_w⟩⟩
                      · obtain ⟨h1, h2, h3, h4⟩ := ih_props s hrec
                        exact ⟨h1, hpow_3 ▸ h2, h3, h4⟩
                    · dsimp only
                      simp only [List.length_append, List.length_singleton]
                      have hlL := weakenTo_length_le
                        (CClause.ofClause ((steps[iL]?.map DAGResStep.clause).getD []))
                        (C.insert ⟨v, true⟩) (w k)
                      have hlR := weakenTo_length_le
                        (CClause.ofClause ((steps[iR]?.map DAGResStep.clause).getD []))
                        (C.insert ⟨v, false⟩) (w k)
                      dsimp only [w', C] at ih_len hlL hlR hCp_w hCn_w
                      rw [Nat.mul_succ]
                      omega

private theorem log2_le_two_mul_of_le_pow3 {x m : Nat} (h : x ≤ 3 ^ m) : Nat.log2 x ≤ 2 * m := by
  have hpow : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
  have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [Nat.pow_mul]
  have hle : x ≤ 2 ^ (2 * m) := h4 ▸ Nat.le_trans h hpow
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · exact Nat.zero_le _
  · by_cases hlt : 2 * m < Nat.log2 x
    · exfalso
      have hge : 2 * m + 1 ≤ Nat.log2 x := hlt
      have h2 := (Nat.log2_self_le (Nat.ne_of_gt hpos))
      have h3 : 2 ^ (2 * m + 1) ≤ 2 ^ (Nat.log2 x) := Nat.pow_le_pow_right (by decide) hge
      have h4' : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [Nat.pow_succ]; ring
      have h5 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ 2 (by decide)
      omega
    · omega

/-- Compile any general `DAGResProof cnf` into an explicit flow-balanced `CircResProof cnf`. -/
def dagResToCircRes {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : CircResProof cnf :=
  let S := π.steps.length
  let w0 : Nat → Nat := fun i => if i = S - 1 then 1 else 0
  let out := compileDAGToCircRes π.steps S w0
  have hspec := compileDAGToCircRes_spec π.valid S (Nat.le_refl S) w0 1
    (fun i _ => by dsimp only [w0]; split_ifs <;> omega)
  have hSpos : 0 < S := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : S - 1 < S := Nat.sub_lt hSpos Nat.one_pos
  have hlast_cl : (π.steps[S - 1]?.map DAGResStep.clause).getD [] = [] := by
    simp only [List.getElem?_eq_getElem hlast_lt, Option.map_some, Option.getD_some]
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  have hdem : ∀ C : CClause n, dagDemandNet π.steps S w0 C =
      if CClause.empty n = C then 1 else 0 := fun C => by
    have h0 : dagDemandNet π.steps S (fun _ => 0) C = 0 := by
      dsimp only [dagDemandNet]
      have hz : ∀ i ∈ List.range S,
          (if CClause.ofClause ((π.steps[i]?.map DAGResStep.clause).getD []) = C
            then ((0 : Nat) : Int) else 0) = 0 := fun i _ => by split_ifs <;> rfl
      rw [intSum_congr (g := fun _ => (0 : Int)) hz, intSum_const, Int.mul_zero]
    have hw0_eq : w0 = (fun i => if i = S - 1 then (fun _ => 0) i + 1 else (fun _ => 0) i) := rfl
    rw [hw0_eq, dagDemandNet_add_single π.steps hlast_lt (fun _ => 0) 1 C, h0, Int.zero_add,
      hlast_cl]
    rfl
  { steps := out
    flows_pos := fun s hs => (hspec.2.1 s hs).1
    axioms_valid := fun s hs => (hspec.2.1 s hs).2.2.1
    empty_net_pos := by
      have hnet := hspec.1 (CClause.empty n)
      rw [hdem (CClause.empty n)] at hnet
      simp only [↓reduceIte] at hnet
      dsimp only [out, netFlow] at hnet ⊢
      omega
    nonempty_balanced := fun C hne => by
      have hnet := hspec.1 C
      rw [hdem C] at hnet
      have hne' : CClause.empty n ≠ C := Ne.symm hne
      simp only [hne', ↓reduceIte] at hnet
      dsimp only [out, netFlow] at hnet ⊢
      omega }

/-- **Simulation of General DAG Resolution (`dagRes_to_circRes`):**
Every `DAGResProof cnf` of size `S` and width `w` compiles via `dagResToCircRes π` into a
flow-balanced `CircResProof cnf` with:
1. `width ≤ π.width + 1`,
2. `size ≤ (2 * π.width + 3) * π.size`, and
3. `bitSize ≤ (2 * π.width + 3) * π.size * (2 * π.size + π.width + 3)`
   (explicit polynomial bit-size, proving `DAGRes ≤_p CircRes`). -/
theorem dagRes_to_circRes {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToCircRes π).width ≤ π.width + 1 ∧
    (dagResToCircRes π).size ≤ (2 * π.width + 3) * π.size ∧
    (dagResToCircRes π).bitSize ≤
      (2 * π.width + 3) * π.size * (2 * π.size + π.width + 3) := by
  let S := π.steps.length
  let w0 : Nat → Nat := fun i => if i = S - 1 then 1 else 0
  have hspec := compileDAGToCircRes_spec π.valid S (Nat.le_refl S) w0 1
    (fun i _ => by dsimp only [w0]; split_ifs <;> omega)
  refine ⟨?_, ?_, ?_⟩
  · exact circStepsWidth_le_of_all fun s hs => (hspec.2.1 s hs).2.2.2
  · exact hspec.2.2
  · dsimp only [CircResProof.bitSize, dagResToCircRes]
    have hstep_le : ∀ s ∈ compileDAGToCircRes π.steps S w0,
        (Nat.log2 s.flow + 1) + s.rule.maxWidth + 1 ≤ 2 * π.size + π.width + 3 := fun s hs => by
      obtain ⟨_, hflow, _, hwid⟩ := hspec.2.1 s hs
      rw [Nat.one_mul] at hflow
      have hlog := log2_le_two_mul_of_le_pow3 hflow
      dsimp only [DAGResProof.size, DAGResProof.width, S] at hlog hwid ⊢
      omega
    have hsum_le : natSum (compileDAGToCircRes π.steps S w0)
        (fun s => (Nat.log2 s.flow + 1) + s.rule.maxWidth + 1) ≤
        (compileDAGToCircRes π.steps S w0).length * (2 * π.size + π.width + 3) := by
      rw [← natSum_const]
      exact natSum_le_natSum hstep_le
    exact Nat.le_trans hsum_le (Nat.mul_le_mul_right _ hspec.2.2)

/-- **Simulation of Tree Resolution (`treeRes_to_circRes`):**
Every `TreeResProof cnf` compiles via `treeResToDAGRes` and `dagResToCircRes` into a
flow-balanced `CircResProof cnf` of width `≤ treeResWidth t.tree + 1` and
size `≤ (2 * treeResWidth t.tree + 3) * t.tree.size`. -/
theorem treeRes_to_circRes {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    ∃ π : CircResProof cnf,
      π.width ≤ treeResWidth t.tree + 1 ∧
      π.size ≤ (2 * treeResWidth t.tree + 3) * t.tree.size := by
  obtain ⟨d, hdsz, hdw⟩ := treeRes_embeds_in_dagRes t
  obtain ⟨hw, hsz, _⟩ := dagRes_to_circRes d
  refine ⟨dagResToCircRes d, by omega, ?_⟩
  rw [hdw] at hsz
  exact Nat.le_trans hsz (Nat.mul_le_mul_left _ hdsz)

/-! ## Section 5: Directed Cycles & Explicit Genuinely Cyclic `CircRes` Witness -/

/-- One-step directed clause-dependency edge `C₁ → C₂` induced by an active rule in `steps`. -/
def ClauseEdge {n : Nat} (steps : List (CircResStep n)) (C₁ C₂ : CClause n) : Prop :=
  ∃ s ∈ steps, C₁ ∈ s.rule.premises ∧ C₂ ∈ s.rule.conclusions

/-- Non-empty directed path (`≥ 1` edge) from `C₁` to `C₂` in the clause-dependency graph. -/
inductive ClauseReach {n : Nat} (steps : List (CircResStep n)) :
    CClause n → CClause n → Prop where
  | single {C₁ C₂ : CClause n} (h : ClauseEdge steps C₁ C₂) : ClauseReach steps C₁ C₂
  | step {C₁ C₂ C₃ : CClause n} (h : ClauseEdge steps C₁ C₂) (hr : ClauseReach steps C₂ C₃) :
      ClauseReach steps C₁ C₃

/-- A `CircRes` step list is genuinely cyclic if some canonical clause reaches itself along
a non-empty directed path of premise-to-conclusion edges. -/
def HasDirectedCycle {n : Nat} (steps : List (CircResStep n)) : Prop :=
  ∃ C : CClause n, ClauseReach steps C C

private def php1V0 : Fin ((1 + 1) * 1) := phpVar 1 ⟨0, by decide⟩ ⟨0, by decide⟩
private def php1V1 : Fin ((1 + 1) * 1) := phpVar 1 ⟨1, by decide⟩ ⟨0, by decide⟩

private def php1CyclicSteps : List (CircResStep ((1 + 1) * 1)) :=
  let emp := CClause.empty ((1 + 1) * 1)
  let cX0 := emp.insert ⟨php1V0, true⟩
  let cNX1 := emp.insert ⟨php1V1, false⟩
  [ ⟨.axiomRule (phpTotalityClause 1 ⟨0, by decide⟩), 1⟩,
    ⟨.symRes emp php1V0, 1⟩,
    ⟨.axiomRule (phpTotalityClause 1 ⟨1, by decide⟩), 1⟩,
    ⟨.symRes emp php1V1, 1⟩,
    ⟨.split emp php1V0, 1⟩,
    ⟨.split cX0 php1V1, 1⟩,
    ⟨.axiomRule (phpInjectivityClause 1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩), 1⟩,
    ⟨.symRes cNX1 php1V0, 1⟩ ]

/-- Explicit 8-step, width-2, unit-flow genuinely cyclic `CircResProof (phpCNF 1)` carrying
directed 2-cycles `⊥ → [¬x₀] → ⊥` and `⊥ → [x₀] → ⊥` as well as a 4-cycle. -/
def php1CyclicProof : CircResProof (phpCNF 1) where
  steps := php1CyclicSteps
  flows_pos := by decide
  axioms_valid := by
    intro s hs
    simp only [php1CyclicSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact decide_eq_true (phpTotalityClause_mem_phpCNF 1 ⟨0, by decide⟩)
    · rfl
    · exact decide_eq_true (phpTotalityClause_mem_phpCNF 1 ⟨1, by decide⟩)
    · rfl
    · rfl
    · rfl
    · exact decide_eq_true
        (phpInjectivityClause_mem_phpCNF (n := 1) (i₁ := ⟨0, by decide⟩) (i₂ := ⟨1, by decide⟩)
          (by decide) ⟨0, by decide⟩)
    · rfl
  empty_net_pos := by decide
  nonempty_balanced := fun C hne => by
    by_cases hmem : ∃ s ∈ php1CyclicSteps, C ∈ s.rule.premises
    · obtain ⟨s, hs, hCp⟩ := hmem
      simp only [php1CyclicSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hCp
      · simp only [CircResRule.premises, List.mem_cons, List.not_mem_nil, or_false] at hCp
        rcases hCp with rfl | rfl <;> decide
      · cases hCp
      · simp only [CircResRule.premises, List.mem_cons, List.not_mem_nil, or_false] at hCp
        rcases hCp with rfl | rfl <;> decide
      · simp only [CircResRule.premises, List.mem_singleton] at hCp
        exact False.elim (hne hCp)
      · simp only [CircResRule.premises, List.mem_singleton] at hCp
        subst hCp; decide
      · cases hCp
      · simp only [CircResRule.premises, List.mem_cons, List.not_mem_nil, or_false] at hCp
        rcases hCp with rfl | rfl <;> decide
    · have h0 : outflow php1CyclicSteps C = 0 :=
        outflow_eq_zero_of_not_mem_premises fun s hs hCp => hmem ⟨s, hs, hCp⟩
      rw [h0]
      exact Nat.zero_le _

/-- **Concrete Genuinely Cyclic Proof Witness (`circRes_explicit_cyclic_witness`):**
`php1CyclicProof` is a valid, flow-balanced `CircResProof (phpCNF 1)` of size `8`, width `2`,
all unit flows (`totalFlow = 8`), and genuinely cyclic (`HasDirectedCycle`, via the 2-cycle
`⊥ → [¬x₀] → ⊥`), demonstrating that non-trivial cycles carry positive flow soundly. -/
theorem circRes_explicit_cyclic_witness :
    ∃ π : CircResProof (phpCNF 1),
      π.size = 8 ∧ π.width = 2 ∧ π.totalFlow = 8 ∧
      HasDirectedCycle π.steps ∧ (phpCNF 1).Unsatisfiable := by
  refine ⟨php1CyclicProof, by decide, by decide, by decide, ?_, circRes_sound php1CyclicProof⟩
  let emp := CClause.empty ((1 + 1) * 1)
  let cNX0 := emp.insert ⟨php1V0, false⟩
  have he1 : ClauseEdge php1CyclicSteps emp cNX0 := by
    refine ⟨⟨.split emp php1V0, 1⟩, ?_, List.mem_cons_self,
      List.mem_cons_of_mem _ List.mem_cons_self⟩
    dsimp only [emp]; decide
  have he2 : ClauseEdge php1CyclicSteps cNX0 emp := by
    refine ⟨⟨.symRes emp php1V0, 1⟩, ?_, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_self⟩
    dsimp only [emp]; decide
  exact ⟨emp, ClauseReach.step he1 (ClauseReach.single he2)⟩

end PNP.CircularResolutionFlowCore

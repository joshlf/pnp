/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Probabilistic `GF(2)` Polynomials and `AC⁰` Composition (`PNP.Allender89ProbGF2PolyAndParityCore`)

This module formalizes the probabilistic `GF(2)` polynomial approximation layer of Eric Allender's
1989 theorem placing `AC⁰` inside depth-3 quasipolynomial threshold circuits:

- Eric Allender (1989), *"A note on the power of threshold circuits"*,
  *Proceedings of the 30th Annual Symposium on Foundations of Computer Science (FOCS 1989)*,
  pp. 580–584 (`doi:10.1109/sfcs.1989.63538`).

Following the Razborov–Smolensky probabilistic polynomial method over `GF(2)`:

1. **Concrete Multilinear `GF(2)` Polynomials (`GF2Poly n`):**
   Explicit lists of multilinear monomials `List (Finset (Fin n))` evaluated over `GF(2)` via
   XOR (`eval`), with degree (`deg`), monomial count (`monomialCount`), exact algebraic operations
   (`zero`, `one`, `var`, `xor`, `negOne`, `mul`, `listProd`, `linComb`), and computable
   modulo-2 deduplication (`reduce`) proving that every degree-`D` multilinear `GF(2)` polynomial
   reduces to at most `(n + 1) ^ D` distinct monomials (`reduce_monomialCount_le`).
2. **Exact Pure-`ℕ` Probabilistic `GF(2)` `OR_m` and `AND_m` Approximation:**
   Given `t` uniform random `GF(2)`-linear combinations `r : Fin t → Fin m → Bool`,
   `probOrGF2 m t r y = 1 ⊕ ∏_{j=1}^t (1 ⊕ ⟨r_j, y⟩)` has:
   - zero false positives (`probOrGF2_zero`),
   - exact error count `2 ^ ((m - 1) * t)` out of `2 ^ (m * t)` seeds on every nonzero input `y`,
     proved via an explicit single-coordinate pivot involution (`probOrGF2_nonzero_err_card`,
     `probOrGF2_err_bound`),
   - dual zero-false-negative `AND_m` approximation (`probAndGF2_one`, `probAndGF2_err_bound`),
   - polynomial degree at most `t` (`probOrGF2Poly_deg_le`, `probAndGF2Poly_deg_le`).
3. **Concrete Layered `AC⁰` DAGs and Inductive Composition (`allender89_ac0_prob_gf2_poly`):**
   Layered unbounded-fan-in `AC⁰` circuits (`AC0Gate`, `AC0Layers`, `AC0Circuit`) with arbitrary
   fan-out, explicit depth `d`, gate count `size`, and fan-in bound `maxFanIn`. Composing
   `probOrGF2Poly` and `probAndGF2Poly` across all `d` layers with repetition parameter
   `t = Nat.log 2 (4 * C.size) + 1` yields a probabilistic multilinear `GF(2)` polynomial of
   degree `D ≤ t ^ d` and reduced monomial count `≤ (n + 1) ^ D` agreeing with `C.eval x` on at
   least `3/4` of all seeds for every input `x : Fin n → Bool`.
-/

namespace PNP.Allender89ProbGF2PolyAndParityCore

/-! ## Section 1: Concrete Multilinear `GF(2)` Polynomials -/

/-- Evaluates a single multilinear monomial `m : Finset (Fin n)` on a Boolean assignment `x`,
returning `true` iff every variable in `m` is `true`. -/
def evalMono {n : Nat} (m : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∀ i ∈ m, x i = true)

/-- The empty monomial evaluates identically to `true` (the constant `1` in `GF(2)`). -/
@[simp] theorem evalMono_empty {n : Nat} (x : Fin n → Bool) :
    evalMono (∅ : Finset (Fin n)) x = true := by
  simp [evalMono]

/-- A singleton monomial `{i}` evaluates to `x i`. -/
@[simp] theorem evalMono_singleton {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    evalMono ({i} : Finset (Fin n)) x = x i := by
  cases h : x i <;> simp [evalMono, h]

/-- Over `GF(2)`, multiplying two multilinear monomials corresponds to taking their union
(`x_i^2 = x_i` idempotence). -/
theorem evalMono_union {n : Nat} (m₁ m₂ : Finset (Fin n)) (x : Fin n → Bool) :
    evalMono (m₁ ∪ m₂) x = (evalMono m₁ x && evalMono m₂ x) := by
  simp only [evalMono, Finset.mem_union]
  by_cases h₁ : ∀ i ∈ m₁, x i = true <;> by_cases h₂ : ∀ i ∈ m₂, x i = true
  · have h₁₂ : ∀ i, i ∈ m₁ ∨ i ∈ m₂ → x i = true := fun i hi => hi.elim (h₁ i) (h₂ i)
    simp only [decide_eq_true_eq.mpr h₁, decide_eq_true_eq.mpr h₂, decide_eq_true_eq.mpr h₁₂,
      Bool.and_self]
  · have h₁₂ : ¬ ∀ i, i ∈ m₁ ∨ i ∈ m₂ → x i = true := fun h => h₂ (fun i hi => h i (Or.inr hi))
    simp only [decide_eq_false_iff_not.mpr h₂, decide_eq_false_iff_not.mpr h₁₂, Bool.and_false]
  · have h₁₂ : ¬ ∀ i, i ∈ m₁ ∨ i ∈ m₂ → x i = true := fun h => h₁ (fun i hi => h i (Or.inl hi))
    simp only [decide_eq_false_iff_not.mpr h₁, decide_eq_false_iff_not.mpr h₁₂, Bool.false_and]
  · have h₁₂ : ¬ ∀ i, i ∈ m₁ ∨ i ∈ m₂ → x i = true := fun h => h₁ (fun i hi => h i (Or.inl hi))
    simp only [decide_eq_false_iff_not.mpr h₁, decide_eq_false_iff_not.mpr h₁₂, Bool.false_and]

/-- Concrete multilinear polynomial over `GF(2)` on `n` variables, represented as the XOR-sum of an
explicit list of monomials `Finset (Fin n)`. -/
abbrev GF2Poly (n : Nat) := List (Finset (Fin n))

namespace GF2Poly

/-- Evaluates a multilinear `GF(2)` polynomial `p` on an input `x : Fin n → Bool` by XORing the
values of its monomials. -/
def eval {n : Nat} (p : GF2Poly n) (x : Fin n → Bool) : Bool :=
  p.foldr (fun m acc => xor (evalMono m x) acc) false

/-- Total degree of a `GF2Poly`, defined as the maximum cardinality of any listed monomial (`0` for
the empty polynomial). -/
def deg {n : Nat} (p : GF2Poly n) : Nat :=
  p.foldr (fun m acc => max m.card acc) 0

/-- Number of monomial terms currently stored in the list representation of `p`. -/
def monomialCount {n : Nat} (p : GF2Poly n) : Nat :=
  p.length

/-- The identically zero `GF(2)` polynomial. -/
def zero {n : Nat} : GF2Poly n := []

/-- The identically one `GF(2)` polynomial (containing the empty monomial). -/
def one {n : Nat} : GF2Poly n := [∅]

/-- The degree-1 coordinate polynomial `x_i`. -/
def var {n : Nat} (i : Fin n) : GF2Poly n := [{i}]

/-- Addition (XOR) of two `GF(2)` polynomials by concatenating their monomial lists. -/
def xor {n : Nat} (p q : GF2Poly n) : GF2Poly n := p ++ q

/-- Boolean negation `1 ⊕ p` in `GF(2)`, formed by prepending the constant monomial `∅`. -/
def negOne {n : Nat} (p : GF2Poly n) : GF2Poly n := ∅ :: p

/-- Multiplication of two `GF(2)` polynomials by distributive monomial union (`x_i^2 = x_i`). -/
def mul {n : Nat} (p q : GF2Poly n) : GF2Poly n :=
  p.flatMap (fun m₁ => q.map (fun m₂ => m₁ ∪ m₂))

/-- Product of a list of `GF(2)` polynomials, starting from `GF2Poly.one`. -/
def listProd {n : Nat} (ps : List (GF2Poly n)) : GF2Poly n :=
  ps.foldr mul one

/-- XOR-sum of a list of `GF(2)` polynomials, starting from `GF2Poly.zero`. -/
def listXor {n : Nat} (ps : List (GF2Poly n)) : GF2Poly n :=
  ps.foldr xor zero

/-- Evaluates the empty polynomial to `false`. -/
@[simp] theorem eval_nil {n : Nat} (x : Fin n → Bool) :
    eval ([] : GF2Poly n) x = false := rfl

/-- Evaluates a cons polynomial `m :: p` as `evalMono m x ⊕ eval p x`. -/
@[simp] theorem eval_cons {n : Nat} (m : Finset (Fin n)) (p : GF2Poly n) (x : Fin n → Bool) :
    eval (m :: p) x = Bool.xor (evalMono m x) (eval p x) := rfl

/-- `GF2Poly.zero` evaluates to `false`. -/
@[simp] theorem eval_zero {n : Nat} (x : Fin n → Bool) :
    eval (zero : GF2Poly n) x = false := rfl

/-- `GF2Poly.one` evaluates to `true`. -/
@[simp] theorem eval_one {n : Nat} (x : Fin n → Bool) :
    eval (one : GF2Poly n) x = true := by
  simp [one]

/-- `GF2Poly.var i` evaluates to `x i`. -/
@[simp] theorem eval_var {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    eval (var i) x = x i := by
  simp [var]

/-- `GF2Poly.xor` evaluates to the Boolean XOR of the evaluations of its operands. -/
theorem eval_xor {n : Nat} (p q : GF2Poly n) (x : Fin n → Bool) :
    eval (xor p q) x = Bool.xor (eval p x) (eval q x) := by
  induction p with
  | nil => simp [xor]
  | cons m ps ih =>
      simp only [xor, List.cons_append, eval_cons] at ih ⊢
      rw [ih, Bool.xor_assoc]

/-- `GF2Poly.negOne` evaluates to the Boolean negation of `eval p x`. -/
@[simp] theorem eval_negOne {n : Nat} (p : GF2Poly n) (x : Fin n → Bool) :
    eval (negOne p) x = !(eval p x) := by
  simp [negOne]

private theorem eval_map_union {n : Nat} (m₁ : Finset (Fin n)) (q : GF2Poly n) (x : Fin n → Bool) :
    eval (q.map (fun m₂ => m₁ ∪ m₂)) x = (evalMono m₁ x && eval q x) := by
  induction q with
  | nil => simp
  | cons m₂ qs ih =>
      simp only [List.map_cons, eval_cons, evalMono_union, ih]
      cases evalMono m₁ x <;> cases evalMono m₂ x <;> cases eval qs x <;> rfl

/-- `GF2Poly.mul` evaluates to the Boolean conjunction of the evaluations of its operands. -/
theorem eval_mul {n : Nat} (p q : GF2Poly n) (x : Fin n → Bool) :
    eval (mul p q) x = (eval p x && eval q x) := by
  induction p with
  | nil => simp [mul]
  | cons m₁ ps ih =>
      change eval (xor (q.map (fun m₂ => m₁ ∪ m₂)) (mul ps q)) x = _
      rw [eval_xor, eval_map_union, ih, eval_cons]
      cases evalMono m₁ x <;> cases eval ps x <;> cases eval q x <;> rfl

/-- `GF2Poly.listProd` evaluates to `true` iff every polynomial in `ps` evaluates to `true`. -/
theorem eval_listProd {n : Nat} (ps : List (GF2Poly n)) (x : Fin n → Bool) :
    eval (listProd ps) x = ps.all (fun p => eval p x) := by
  induction ps with
  | nil => simp [listProd]
  | cons p rest ih =>
      simp only [listProd, List.foldr_cons, List.all_cons] at ih ⊢
      rw [eval_mul, ih]

/-- `GF2Poly.listXor` evaluates to the foldr XOR of the evaluations of the polynomials in `ps`. -/
theorem eval_listXor {n : Nat} (ps : List (GF2Poly n)) (x : Fin n → Bool) :
    eval (listXor ps) x = ps.foldr (fun p acc => Bool.xor (eval p x) acc) false := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      simp only [listXor, List.foldr_cons] at ih ⊢
      rw [eval_xor, ih]

/-- Degree of the empty polynomial is `0`. -/
@[simp] theorem deg_nil {n : Nat} : deg ([] : GF2Poly n) = 0 := rfl

/-- Degree of `m :: p` is `max m.card (deg p)`. -/
@[simp] theorem deg_cons {n : Nat} (m : Finset (Fin n)) (p : GF2Poly n) :
    deg (m :: p) = max m.card (deg p) := rfl

/-- Characterization of `deg p ≤ D` as a uniform cardinality bound on all monomials in `p`. -/
theorem deg_le_iff {n : Nat} (p : GF2Poly n) (D : Nat) :
    deg p ≤ D ↔ ∀ m ∈ p, m.card ≤ D := by
  induction p with
  | nil => simp
  | cons m ps ih =>
      simp only [deg_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

/-- Every monomial in `p` has cardinality at most `deg p`. -/
theorem card_le_deg {n : Nat} {p : GF2Poly n} {m : Finset (Fin n)} (hm : m ∈ p) :
    m.card ≤ deg p :=
  (deg_le_iff p (deg p)).mp (Nat.le_refl _) m hm

/-- `GF2Poly.zero` has degree `0`. -/
@[simp] theorem deg_zero {n : Nat} : deg (zero : GF2Poly n) = 0 := rfl

/-- `GF2Poly.one` has degree `0`. -/
@[simp] theorem deg_one {n : Nat} : deg (one : GF2Poly n) = 0 := by
  simp [one]

/-- `GF2Poly.var i` has degree `1`. -/
@[simp] theorem deg_var {n : Nat} (i : Fin n) : deg (var i) = 1 := by
  simp [var]

/-- `GF2Poly.negOne` leaves the degree unchanged because `∅.card = 0`. -/
@[simp] theorem deg_negOne {n : Nat} (p : GF2Poly n) : deg (negOne p) = deg p := by
  simp [negOne]

/-- Degree of `xor p q` equals `max (deg p) (deg q)`. -/
theorem deg_xor {n : Nat} (p q : GF2Poly n) : deg (xor p q) = max (deg p) (deg q) := by
  induction p with
  | nil => simp [xor]
  | cons m ps ih =>
      simp only [xor, List.cons_append, deg_cons] at ih ⊢
      rw [ih, Nat.max_assoc]

/-- Degree of `mul p q` is at most `deg p + deg q`. -/
theorem deg_mul_le {n : Nat} (p q : GF2Poly n) : deg (mul p q) ≤ deg p + deg q := by
  rw [deg_le_iff]
  intro m hm
  simp only [mul, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact Nat.le_trans (Finset.card_union_le m₁ m₂)
    (Nat.add_le_add (card_le_deg hm₁) (card_le_deg hm₂))

/-- Degree of `listXor ps` is at most `D` whenever every polynomial in `ps` has degree `≤ D`. -/
theorem deg_listXor_le {n : Nat} (ps : List (GF2Poly n)) (D : Nat)
    (h : ∀ p ∈ ps, deg p ≤ D) : deg (listXor ps) ≤ D := by
  induction ps with
  | nil => simp [listXor]
  | cons p rest ih =>
      simp only [listXor, List.foldr_cons]
      rw [deg_xor]
      exact Nat.max_le.mpr ⟨h p List.mem_cons_self,
        ih (fun q hq => h q (List.mem_cons_of_mem p hq))⟩

/-- Degree of `listProd ps` is at most `ps.length * D` whenever every factor has degree `≤ D`. -/
theorem deg_listProd_le {n : Nat} (ps : List (GF2Poly n)) (D : Nat)
    (h : ∀ p ∈ ps, deg p ≤ D) : deg (listProd ps) ≤ ps.length * D := by
  induction ps with
  | nil => simp [listProd]
  | cons p rest ih =>
      simp only [listProd, List.foldr_cons, List.length_cons]
      have h1 : deg (mul p (listProd rest)) ≤ deg p + deg (listProd rest) := deg_mul_le _ _
      have h2 : deg p ≤ D := h p List.mem_cons_self
      have h3 : deg (listProd rest) ≤ rest.length * D :=
        ih (fun q hq => h q (List.mem_cons_of_mem p hq))
      calc deg (mul p (listProd rest))
          ≤ deg p + deg (listProd rest) := h1
        _ ≤ D + rest.length * D := Nat.add_le_add h2 h3
        _ = (rest.length + 1) * D := by rw [Nat.succ_mul, Nat.add_comm]

/-! ### Computable Modulo-2 Monomial Deduplication and `(n + 1)^D` Cardinality Bound -/

/-- Inserts monomial `m` into a duplicate-free list over `GF(2)`: if `m` is already present it
cancels (`m ⊕ m = 0`), otherwise it is appended at the end. -/
def insertXor {n : Nat} (m : Finset (Fin n)) : GF2Poly n → GF2Poly n
  | [] => [m]
  | m' :: rest => if m' = m then rest else m' :: insertXor m rest

/-- Reduces a `GF2Poly` modulo 2 by cancelling duplicate monomials, preserving evaluation and degree
while ensuring every monomial appears at most once. -/
def reduce {n : Nat} (p : GF2Poly n) : GF2Poly n :=
  p.foldr insertXor []

private theorem eval_insertXor {n : Nat} (m : Finset (Fin n)) (q : GF2Poly n)
    (x : Fin n → Bool) :
    eval (insertXor m q) x = Bool.xor (evalMono m x) (eval q x) := by
  induction q with
  | nil => simp [insertXor]
  | cons m' rest ih =>
      simp only [insertXor]
      split
      · rename_i heq
        subst heq
        simp only [eval_cons]
        cases evalMono m' x <;> cases eval rest x <;> rfl
      · simp only [eval_cons, ih]
        cases evalMono m x <;> cases evalMono m' x <;> cases eval rest x <;> rfl

private theorem mem_insertXor_subset {n : Nat} (m m₀ : Finset (Fin n)) (q : GF2Poly n)
    (hm₀ : m₀ ∈ insertXor m q) : m₀ = m ∨ m₀ ∈ q := by
  induction q with
  | nil =>
      simp only [insertXor, List.mem_singleton] at hm₀
      exact Or.inl hm₀
  | cons m' rest ih =>
      simp only [insertXor] at hm₀
      split at hm₀
      · exact Or.inr (List.mem_cons_of_mem m' hm₀)
      · simp only [List.mem_cons] at hm₀
        rcases hm₀ with rfl | hrest
        · exact Or.inr List.mem_cons_self
        · rcases ih hrest with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem m' hmem)

private theorem nodup_insertXor {n : Nat} (m : Finset (Fin n)) (q : GF2Poly n)
    (hq : q.Nodup) : (insertXor m q).Nodup := by
  induction q with
  | nil => simp [insertXor]
  | cons m' rest ih =>
      simp only [insertXor]
      rw [List.nodup_cons] at hq
      split
      · exact hq.2
      · rename_i hne
        rw [List.nodup_cons]
        refine ⟨?_, ih hq.2⟩
        intro hmem
        rcases mem_insertXor_subset m m' rest hmem with rfl | hrest
        · exact hne rfl
        · exact hq.1 hrest

/-- Modulo-2 reduction preserves the Boolean function computed by `p` on every input `x`. -/
theorem eval_reduce {n : Nat} (p : GF2Poly n) (x : Fin n → Bool) :
    eval (reduce p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons m rest ih =>
      simp only [reduce, List.foldr_cons] at ih ⊢
      rw [eval_insertXor, ih, eval_cons]

/-- Modulo-2 reduction produces a duplicate-free list of monomials. -/
theorem reduce_nodup {n : Nat} (p : GF2Poly n) : (reduce p).Nodup := by
  induction p with
  | nil => simp [reduce]
  | cons m rest ih =>
      simp only [reduce, List.foldr_cons]
      exact nodup_insertXor m (reduce rest) ih

/-- Every monomial surviving `reduce p` already appeared in `p`. -/
theorem mem_of_mem_reduce {n : Nat} {p : GF2Poly n} {m : Finset (Fin n)}
    (hm : m ∈ reduce p) : m ∈ p := by
  induction p with
  | nil => simp [reduce] at hm
  | cons m' rest ih =>
      simp only [reduce, List.foldr_cons] at hm
      rcases mem_insertXor_subset m' m (reduce rest) hm with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem m' (ih hrest)

/-- Modulo-2 reduction never increases polynomial degree. -/
theorem deg_reduce_le {n : Nat} (p : GF2Poly n) : deg (reduce p) ≤ deg p := by
  rw [deg_le_iff]
  intro m hm
  exact card_le_deg (mem_of_mem_reduce hm)

/-- Surjective decoder from `Fin D → Option (Fin n)` onto subsets of `Fin n` of size `≤ D`:
collects all `some i` coordinates into a `Finset (Fin n)`. -/
def decodeSubset {n D : Nat} (f : Fin D → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion (fun k => (f k).toFinset)

/-- Every subset `m : Finset (Fin n)` of cardinality `≤ D` is in the image of `decodeSubset`. -/
theorem exists_decodeSubset_eq {n D : Nat} (m : Finset (Fin n)) (hm : m.card ≤ D) :
    ∃ f : Fin D → Option (Fin n), decodeSubset f = m := by
  let L : List (Fin n) := (List.finRange n).filter (fun i => decide (i ∈ m))
  have hL_mem : ∀ i : Fin n, i ∈ L ↔ i ∈ m := by
    intro i
    simp [L]
  have hL_nodup : L.Nodup := (List.nodup_finRange n).filter _
  have hL_toFinset : L.toFinset = m := by
    ext i
    simp [hL_mem]
  have hL_len : L.length = m.card := by
    rw [← hL_toFinset, List.toFinset_card_of_nodup hL_nodup]
  refine ⟨fun k => L[k.val]?, ?_⟩
  ext i
  simp only [decodeSubset, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : i ∈ L := List.mem_of_getElem? hk
    exact (hL_mem i).mp hmem
  · intro hi
    have hmem : i ∈ L := (hL_mem i).mpr hi
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
    have hidxD : idx < D := Nat.lt_of_lt_of_le (hL_len ▸ hidx) hm
    exact ⟨⟨idx, hidxD⟩, List.getElem?_eq_getElem hidx⟩

/-- The number of subsets of `Fin n` of cardinality at most `D` is at most `(n + 1) ^ D`. -/
theorem card_subsets_card_le (n D : Nat) :
    (Finset.univ.filter (fun m : Finset (Fin n) => m.card ≤ D)).card ≤ (n + 1) ^ D := by
  have hsub : Finset.univ.filter (fun m : Finset (Fin n) => m.card ≤ D) ⊆
      Finset.univ.image (decodeSubset (n := n) (D := D)) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_image]
    rcases exists_decodeSubset_eq m hm.2 with ⟨f, hf⟩
    exact ⟨f, Finset.mem_univ f, hf⟩
  calc (Finset.univ.filter (fun m : Finset (Fin n) => m.card ≤ D)).card
      ≤ (Finset.univ.image (decodeSubset (n := n) (D := D))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin D → Option (Fin n))).card := Finset.card_image_le
    _ = Fintype.card (Fin D → Option (Fin n)) := rfl
    _ = (Fintype.card (Option (Fin n))) ^ Fintype.card (Fin D) := Fintype.card_fun
    _ = (n + 1) ^ D := by simp [Fintype.card_option, Fintype.card_fin]

/-- Every reduced multilinear `GF(2)` polynomial of degree `≤ D` has at most `(n + 1) ^ D`
monomials. -/
theorem reduce_monomialCount_le {n : Nat} (p : GF2Poly n) {D : Nat} (hD : deg p ≤ D) :
    monomialCount (reduce p) ≤ (n + 1) ^ D := by
  have hnodup := reduce_nodup p
  have hlen : monomialCount (reduce p) = (reduce p).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  rw [hlen]
  have hsub : (reduce p).toFinset ⊆
      Finset.univ.filter (fun m : Finset (Fin n) => m.card ≤ D) := by
    intro m hm
    rw [List.mem_toFinset] at hm
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ m, Nat.le_trans (card_le_deg (mem_of_mem_reduce hm)) hD⟩
  exact Nat.le_trans (Finset.card_le_card hsub) (card_subsets_card_le n D)

end GF2Poly

/-! ## Section 2: Exact Pure-`ℕ` Probabilistic `GF(2)` `OR_m` and `AND_m` Approximation -/

/-- Exact `GF(2)` inner product `⟨v, y⟩ = ⊕_{i : Fin m} (v i ∧ y i)`. -/
def innerProdGF2 {m : Nat} (v y : Fin m → Bool) : Bool :=
  (List.finRange m).foldr (fun i acc => xor (v i && y i) acc) false

/-- Evaluates the `t`-trial probabilistic `GF(2)` polynomial approximation to `OR_m`:
`1 ⊕ ∏_{j : Fin t} (1 ⊕ ⟨r j, y⟩)`. -/
def probOrGF2 (m t : Nat) (r : Fin t → Fin m → Bool) (y : Fin m → Bool) : Bool :=
  !((List.finRange t).all (fun j => !(innerProdGF2 (r j) y)))

/-- Evaluates the dual `t`-trial probabilistic `GF(2)` polynomial approximation to `AND_m`:
`!probOrGF2 m t r (fun i => !(y i))`. -/
def probAndGF2 (m t : Nat) (r : Fin t → Fin m → Bool) (y : Fin m → Bool) : Bool :=
  !(probOrGF2 m t r (fun i => !(y i)))

/-- Exact Boolean `OR_m` on a vector `y : Fin m → Bool`. -/
def exactOr {m : Nat} (y : Fin m → Bool) : Bool :=
  (List.finRange m).any y

/-- Exact Boolean `AND_m` on a vector `y : Fin m → Bool`. -/
def exactAnd {m : Nat} (y : Fin m → Bool) : Bool :=
  (List.finRange m).all y

/-- `exactOr y = true` iff some coordinate `k : Fin m` satisfies `y k = true`. -/
theorem exactOr_eq_true_iff {m : Nat} (y : Fin m → Bool) :
    exactOr y = true ↔ ∃ k : Fin m, y k = true := by
  simp [exactOr]

/-- `exactOr y = false` iff every coordinate `k : Fin m` satisfies `y k = false`. -/
theorem exactOr_eq_false_iff {m : Nat} (y : Fin m → Bool) :
    exactOr y = false ↔ ∀ k : Fin m, y k = false := by
  simp [exactOr]

/-- `exactAnd y = true` iff every coordinate `k : Fin m` satisfies `y k = true`. -/
theorem exactAnd_eq_true_iff {m : Nat} (y : Fin m → Bool) :
    exactAnd y = true ↔ ∀ k : Fin m, y k = true := by
  simp [exactAnd]

/-- De Morgan duality between `exactAnd` and `exactOr`. -/
theorem exactAnd_eq_not_exactOr {m : Nat} (y : Fin m → Bool) :
    exactAnd y = !(exactOr (fun i => !(y i))) := by
  cases h : exactAnd y
  · rw [Bool.eq_false_iff] at h
    have hex : ∃ k : Fin m, y k = false := by
      by_contra hall
      push Not at hall
      apply h
      rw [exactAnd_eq_true_iff]
      intro k
      cases hy : y k
      · exact False.elim (hall k hy)
      · rfl
    rcases hex with ⟨k, hk⟩
    have hor : exactOr (fun i => !(y i)) = true :=
      (exactOr_eq_true_iff _).mpr ⟨k, by simp [hk]⟩
    simp [hor]
  · rw [exactAnd_eq_true_iff] at h
    have hor : exactOr (fun i => !(y i)) = false :=
      (exactOr_eq_false_iff _).mpr (fun k => by simp [h k])
    simp [hor]

private theorem foldr_xor_zero_list {m : Nat} (l : List (Fin m)) (v y : Fin m → Bool)
    (hy : ∀ i ∈ l, y i = false) :
    l.foldr (fun i acc => xor (v i && y i) acc) false = false := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldr_cons, hy a List.mem_cons_self, Bool.and_false, Bool.false_xor]
      exact ih (fun i hi => hy i (List.mem_cons_of_mem a hi))

/-- When `y` is the all-false vector, `⟨v, y⟩ = false` for every vector `v`. -/
theorem innerProdGF2_zero {m : Nat} (v y : Fin m → Bool) (hy : ∀ i, y i = false) :
    innerProdGF2 v y = false :=
  foldr_xor_zero_list (List.finRange m) v y (fun i _ => hy i)

/-- Zero false positives: when `exactOr y = false`, `probOrGF2 m t r y = false` for EVERY seed
`r : Fin t → Fin m → Bool`. -/
theorem probOrGF2_zero (m t : Nat) (r : Fin t → Fin m → Bool) (y : Fin m → Bool)
    (hy : exactOr y = false) : probOrGF2 m t r y = false := by
  have hall : ∀ i, y i = false := (exactOr_eq_false_iff y).mp hy
  simp only [probOrGF2, Bool.not_eq_false', List.all_eq_true]
  intro j _
  simp [innerProdGF2_zero (r j) y hall]

/-- Zero false negatives: when `exactAnd y = true`, `probAndGF2 m t r y = true` for EVERY seed
`r : Fin t → Fin m → Bool`. -/
theorem probAndGF2_one (m t : Nat) (r : Fin t → Fin m → Bool) (y : Fin m → Bool)
    (hy : exactAnd y = true) : probAndGF2 m t r y = true := by
  have hall : ∀ i, y i = true := (exactAnd_eq_true_iff y).mp hy
  have hor : exactOr (fun i => !(y i)) = false :=
    (exactOr_eq_false_iff _).mpr (fun i => by simp [hall i])
  simp [probAndGF2, probOrGF2_zero m t r _ hor]

/-- Flips coordinate `k` of a Boolean vector `v : Fin m → Bool`. -/
def flipCoord {m : Nat} (k : Fin m) (v : Fin m → Bool) : Fin m → Bool :=
  fun i => if i = k then !(v i) else v i

/-- `flipCoord k` is an involution on `Fin m → Bool`. -/
theorem flipCoord_involutive {m : Nat} (k : Fin m) (v : Fin m → Bool) :
    flipCoord k (flipCoord k v) = v := by
  funext i
  by_cases hi : i = k <;> simp [flipCoord, hi]

private theorem foldr_xor_flipCoord_not_mem {m : Nat} (l : List (Fin m)) (k : Fin m)
    (hk : k ∉ l) (v y : Fin m → Bool) :
    l.foldr (fun i acc => xor (flipCoord k v i && y i) acc) false =
      l.foldr (fun i acc => xor (v i && y i) acc) false := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      have hne : a ≠ k := fun h => hk (h ▸ List.mem_cons_self)
      have hk' : k ∉ rest := fun h => hk (List.mem_cons_of_mem a h)
      rw [List.foldr_cons, List.foldr_cons, ih hk']
      simp [flipCoord, hne]

private theorem foldr_xor_flipCoord_mem {m : Nat} (l : List (Fin m)) (hl : l.Nodup) (k : Fin m)
    (hk : k ∈ l) (v y : Fin m → Bool) (hyk : y k = true) :
    l.foldr (fun i acc => xor (flipCoord k v i && y i) acc) false =
      !(l.foldr (fun i acc => xor (v i && y i) acc) false) := by
  induction l with
  | nil => simp at hk
  | cons a rest ih =>
      rw [List.nodup_cons] at hl
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hrest
      · rw [List.foldr_cons, List.foldr_cons, foldr_xor_flipCoord_not_mem rest k hl.1 v y]
        simp only [flipCoord, ↓reduceIte, hyk, Bool.and_true]
        cases v k <;> cases rest.foldr (fun i acc => xor (v i && y i) acc) false <;> rfl
      · have hne : a ≠ k := fun h => hl.1 (h ▸ hrest)
        rw [List.foldr_cons, List.foldr_cons, ih hl.2 hrest]
        have hfa : flipCoord k v a = v a := by simp [flipCoord, hne]
        rw [hfa]
        cases (v a && y a) <;>
          cases rest.foldr (fun i acc => xor (v i && y i) acc) false <;> rfl

/-- Pivot lemma: if `y k = true`, flipping coordinate `k` of `v` flips `⟨v, y⟩`. -/
theorem innerProdGF2_flipCoord {m : Nat} (k : Fin m) (v y : Fin m → Bool) (hyk : y k = true) :
    innerProdGF2 (flipCoord k v) y = !(innerProdGF2 v y) :=
  foldr_xor_flipCoord_mem (List.finRange m) (List.nodup_finRange m) k (List.mem_finRange k) v y hyk

/-- Exact half-space balance: for every nonzero `y : Fin m → Bool`, exactly `2 ^ (m - 1)` of the
`2 ^ m` vectors `v : Fin m → Bool` satisfy `⟨v, y⟩ = false`. -/
theorem innerProdGF2_zero_card {m : Nat} (y : Fin m → Bool) (hy : exactOr y = true) :
    (Finset.univ.filter (fun v : Fin m → Bool => innerProdGF2 v y = false)).card = 2 ^ (m - 1) := by
  rcases (exactOr_eq_true_iff y).mp hy with ⟨k, hyk⟩
  have hm : 1 ≤ m := by have hk := k.isLt; omega
  let S₀ := Finset.univ.filter (fun v : Fin m → Bool => innerProdGF2 v y = false)
  let S₁ := Finset.univ.filter (fun v : Fin m → Bool => innerProdGF2 v y = true)
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun v _ => flipCoord k v) ?_ ?_ ?_
    · intro v hv
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [innerProdGF2_flipCoord k v y hyk, hv]
      rfl
    · intro v₁ _ v₂ _ heq
      have := congrArg (flipCoord k) heq
      simpa [flipCoord_involutive] using this
    · intro w hw
      refine ⟨flipCoord k w, ?_, flipCoord_involutive k w⟩
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [innerProdGF2_flipCoord k w y hyk, hw]
      rfl
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro v hv₀ hv₁
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀ hv₁
    rw [hv₀] at hv₁
    cases hv₁
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext v
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases innerProdGF2 v y <;> simp
  have hsum : S₀.card + S₁.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have h2 : 2 * S₀.card = 2 * 2 ^ (m - 1) := by
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm_eq, Nat.pow_succ, Nat.mul_comm]
    omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

/-- Exact pure-`ℕ` error count for `probOrGF2`: for every nonzero `y : Fin m → Bool`, `probOrGF2`
outputs `false` on **exactly `2 ^ ((m - 1) * t)`** of the `2 ^ (m * t)` seeds (exact error
probability `2 ^ (-t)`). -/
theorem probOrGF2_nonzero_err_card (m t : Nat) (y : Fin m → Bool) (hy : exactOr y = true) :
    (Finset.univ.filter (fun r : Fin t → Fin m → Bool => probOrGF2 m t r y ≠ exactOr y)).card =
      2 ^ ((m - 1) * t) := by
  let S₀ : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun v : Fin m → Bool => innerProdGF2 v y = false)
  have hfilt :
      Finset.univ.filter (fun r : Fin t → Fin m → Bool => probOrGF2 m t r y ≠ exactOr y) =
        Fintype.piFinset (fun _ : Fin t => S₀) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S₀, hy,
      ne_eq, probOrGF2]
    constructor
    · intro h j
      have hall : (List.finRange t).all (fun j => !(innerProdGF2 (r j) y)) = true := by
        cases hc : (List.finRange t).all (fun j => !(innerProdGF2 (r j) y))
        · simp [hc] at h
        · rfl
      have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
      simpa using hj
    · intro hall
      have htrue : (List.finRange t).all (fun j => !(innerProdGF2 (r j) y)) = true := by
        rw [List.all_eq_true]
        intro j _
        simp [hall j]
      simp [htrue]
  rw [hfilt, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [innerProdGF2_zero_card y hy, ← Nat.pow_mul]

/-- Universal pure-`ℕ` error bound for `probOrGF2`: for ALL `y : Fin m → Bool` (zero or nonzero),
`2 ^ t * #{ r | probOrGF2 m t r y ≠ exactOr y } ≤ 2 ^ (m * t)`. -/
theorem probOrGF2_err_bound (m t : Nat) (y : Fin m → Bool) :
    2 ^ t * (Finset.univ.filter
      (fun r : Fin t → Fin m → Bool => probOrGF2 m t r y ≠ exactOr y)).card ≤
      2 ^ (m * t) := by
  by_cases hy : exactOr y = true
  · rcases (exactOr_eq_true_iff y).mp hy with ⟨k, _⟩
    have hm : 1 ≤ m := by have hk := k.isLt; omega
    rw [probOrGF2_nonzero_err_card m t y hy, ← Nat.pow_add]
    have hexp : t + (m - 1) * t = m * t := by
      calc t + (m - 1) * t
          = 1 * t + (m - 1) * t := by rw [Nat.one_mul]
        _ = (1 + (m - 1)) * t := (Nat.add_mul 1 (m - 1) t).symm
        _ = m * t := by rw [Nat.add_comm, Nat.sub_add_cancel hm]
    rw [hexp]
  · have hyf : exactOr y = false := Bool.eq_false_iff.mpr hy
    have hemp : Finset.univ.filter
        (fun r : Fin t → Fin m → Bool => probOrGF2 m t r y ≠ exactOr y) = ∅ := by
      ext r
      simp [hyf, probOrGF2_zero m t r y hyf]
    rw [hemp]
    simp

/-- Universal pure-`ℕ` error bound for `probAndGF2`: for ALL `y : Fin m → Bool`,
`2 ^ t * #{ r | probAndGF2 m t r y ≠ exactAnd y } ≤ 2 ^ (m * t)`. -/
theorem probAndGF2_err_bound (m t : Nat) (y : Fin m → Bool) :
    2 ^ t * (Finset.univ.filter
      (fun r : Fin t → Fin m → Bool => probAndGF2 m t r y ≠ exactAnd y)).card ≤
      2 ^ (m * t) := by
  have heq :
      Finset.univ.filter (fun r : Fin t → Fin m → Bool => probAndGF2 m t r y ≠ exactAnd y) =
      Finset.univ.filter (fun r : Fin t → Fin m → Bool =>
        probOrGF2 m t r (fun i => !(y i)) ≠ exactOr (fun i => !(y i))) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, probAndGF2,
      exactAnd_eq_not_exactOr y, ne_eq, Bool.not_inj_iff]
  rw [heq]
  exact probOrGF2_err_bound m t (fun i => !(y i))

/-! ## Section 3: Explicit `GF2Poly` Construction of `probOrGF2` and `probAndGF2` -/

/-- Builds the `GF(2)` linear combination `⊕_{i : Fin m} (if v i then children i else 0)`. -/
def linCombGF2 {n m : Nat} (v : Fin m → Bool) (children : Fin m → GF2Poly n) : GF2Poly n :=
  GF2Poly.listXor ((List.finRange m).map (fun i => if v i then children i else GF2Poly.zero))

private theorem eval_linCombGF2_list {n m : Nat} (l : List (Fin m)) (v : Fin m → Bool)
    (children : Fin m → GF2Poly n) (x : Fin n → Bool) :
    (l.map (fun i => if v i then children i else GF2Poly.zero)).foldr
      (fun p acc => xor (GF2Poly.eval p x) acc) false =
      l.foldr (fun i acc => xor (v i && GF2Poly.eval (children i) x) acc) false := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      cases v a <;> simp

/-- `linCombGF2 v children` evaluates to the exact `GF(2)` inner product of `v` with the vector of
child polynomial values. -/
theorem eval_linCombGF2 {n m : Nat} (v : Fin m → Bool) (children : Fin m → GF2Poly n)
    (x : Fin n → Bool) :
    GF2Poly.eval (linCombGF2 v children) x =
      innerProdGF2 v (fun i => GF2Poly.eval (children i) x) := by
  unfold linCombGF2 innerProdGF2
  rw [GF2Poly.eval_listXor]
  exact eval_linCombGF2_list (List.finRange m) v children x

/-- `linCombGF2` preserves any uniform degree bound `D` on the child polynomials. -/
theorem deg_linCombGF2_le {n m : Nat} (v : Fin m → Bool) (children : Fin m → GF2Poly n)
    (D : Nat) (hD : ∀ i, GF2Poly.deg (children i) ≤ D) :
    GF2Poly.deg (linCombGF2 v children) ≤ D := by
  apply GF2Poly.deg_listXor_le
  intro p hp
  simp only [List.mem_map] at hp
  rcases hp with ⟨i, _, rfl⟩
  cases v i
  · simp
  · exact hD i

/-- Explicit `GF2Poly` implementing `probOrGF2` composed with child polynomials `children`. -/
def probOrGF2Poly {n m t : Nat} (r : Fin t → Fin m → Bool) (children : Fin m → GF2Poly n) :
    GF2Poly n :=
  GF2Poly.negOne
    (GF2Poly.listProd ((List.finRange t).map (fun j => GF2Poly.negOne (linCombGF2 (r j) children))))

/-- Explicit `GF2Poly` implementing `probAndGF2` composed with child polynomials `children` via
De Morgan negation. -/
def probAndGF2Poly {n m t : Nat} (r : Fin t → Fin m → Bool) (children : Fin m → GF2Poly n) :
    GF2Poly n :=
  GF2Poly.negOne (probOrGF2Poly r (fun i => GF2Poly.negOne (children i)))

/-- `probOrGF2Poly` evaluates identically to `probOrGF2` applied to the child polynomial values. -/
theorem eval_probOrGF2Poly {n m t : Nat} (r : Fin t → Fin m → Bool)
    (children : Fin m → GF2Poly n) (x : Fin n → Bool) :
    GF2Poly.eval (probOrGF2Poly r children) x =
      probOrGF2 m t r (fun i => GF2Poly.eval (children i) x) := by
  unfold probOrGF2Poly probOrGF2
  rw [GF2Poly.eval_negOne, GF2Poly.eval_listProd, List.all_map]
  congr 1
  have hfun : (fun j => GF2Poly.eval (GF2Poly.negOne (linCombGF2 (r j) children)) x) =
      (fun j => !(innerProdGF2 (r j) (fun i => GF2Poly.eval (children i) x))) := by
    funext j
    simp [eval_linCombGF2]
  exact congrArg (fun f => (List.finRange t).all f) hfun

/-- `probAndGF2Poly` evaluates identically to `probAndGF2` applied to the child polynomial values. -/
theorem eval_probAndGF2Poly {n m t : Nat} (r : Fin t → Fin m → Bool)
    (children : Fin m → GF2Poly n) (x : Fin n → Bool) :
    GF2Poly.eval (probAndGF2Poly r children) x =
      probAndGF2 m t r (fun i => GF2Poly.eval (children i) x) := by
  unfold probAndGF2Poly probAndGF2
  rw [GF2Poly.eval_negOne, eval_probOrGF2Poly]
  congr 2
  funext i
  exact GF2Poly.eval_negOne (children i) x

/-- Degree bound for `probOrGF2Poly`: multiplying `t` degree-`≤ D` factors yields degree `≤ t * D`. -/
theorem probOrGF2Poly_deg_le {n m t : Nat} (r : Fin t → Fin m → Bool)
    (children : Fin m → GF2Poly n) (D : Nat) (hD : ∀ i, GF2Poly.deg (children i) ≤ D) :
    GF2Poly.deg (probOrGF2Poly r children) ≤ t * D := by
  unfold probOrGF2Poly
  rw [GF2Poly.deg_negOne]
  let ps := (List.finRange t).map (fun j => GF2Poly.negOne (linCombGF2 (r j) children))
  have hlen : ps.length = t := by simp [ps]
  have hdeg : GF2Poly.deg (GF2Poly.listProd ps) ≤ ps.length * D := by
    apply GF2Poly.deg_listProd_le
    intro p hp
    simp only [ps, List.mem_map] at hp
    rcases hp with ⟨j, _, rfl⟩
    rw [GF2Poly.deg_negOne]
    exact deg_linCombGF2_le (r j) children D hD
  simpa [hlen] using hdeg

/-- Degree bound for `probAndGF2Poly`: at most `t * D`. -/
theorem probAndGF2Poly_deg_le {n m t : Nat} (r : Fin t → Fin m → Bool)
    (children : Fin m → GF2Poly n) (D : Nat) (hD : ∀ i, GF2Poly.deg (children i) ≤ D) :
    GF2Poly.deg (probAndGF2Poly r children) ≤ t * D := by
  unfold probAndGF2Poly
  rw [GF2Poly.deg_negOne]
  apply probOrGF2Poly_deg_le
  intro i
  rw [GF2Poly.deg_negOne]
  exact hD i

/-! ## Section 4: Concrete Layered `AC⁰` Circuits and Inductive `GF(2)` Composition -/

/-- A single gate in a layered unbounded-fan-in `AC⁰` circuit drawing its inputs from a previous
layer of width `w`. -/
inductive AC0Gate (w : Nat) where
  -- Wire pass-through reading coordinate `i` of the previous layer.
  | input (i : Fin w)
  -- Unary negation gate computing `!(prev i)`.
  | notGate (i : Fin w)
  -- Unbounded-fan-in disjunction over a list of previous-layer wires.
  | orGate (ins : List (Fin w))
  -- Unbounded-fan-in conjunction over a list of previous-layer wires.
  | andGate (ins : List (Fin w))
  deriving DecidableEq

namespace AC0Gate

/-- Fan-in of an `AC0Gate`. -/
def fanIn {w : Nat} : AC0Gate w → Nat
  | input _ => 1
  | notGate _ => 1
  | orGate ins => ins.length
  | andGate ins => ins.length

/-- Exact Boolean evaluation of an `AC0Gate` on a previous-layer wire assignment `v`. -/
def eval {w : Nat} (g : AC0Gate w) (v : Fin w → Bool) : Bool :=
  match g with
  | input i => v i
  | notGate i => !(v i)
  | orGate ins => ins.any v
  | andGate ins => ins.all v

end AC0Gate

/-- Layered unbounded-fan-in `AC⁰` circuit body of depth `d` mapping `w₁` input wires to `w₂`
output wires with arbitrary fan-out between layers. -/
inductive AC0Layers : Nat → Nat → Nat → Type where
  -- Zero-depth identity layer of width `w`.
  | nil (w : Nat) : AC0Layers 0 w w
  -- Prepends one layer of `w₂` gates reading from `w₁` wires before a depth-`d` tail.
  | cons {d w₁ w₂ w₃ : Nat} (layer : Fin w₂ → AC0Gate w₁) (rest : AC0Layers d w₂ w₃) :
      AC0Layers (d + 1) w₁ w₃

namespace AC0Layers

/-- Total number of gates across all layers of an `AC0Layers` DAG. -/
def gateCount : {d w₁ w₂ : Nat} → AC0Layers d w₁ w₂ → Nat
  | _, _, _, nil _ => 0
  | _, _, _, @cons _ _ w₂ _ _ rest => w₂ + rest.gateCount

/-- Maximum gate fan-in across all layers (at least `1`). -/
def maxFanIn : {d w₁ w₂ : Nat} → AC0Layers d w₁ w₂ → Nat
  | _, _, _, nil _ => 1
  | _, _, _, @cons _ _ w₂ _ layer rest =>
      max (max 1 ((List.finRange w₂).foldr (fun j acc => max (layer j).fanIn acc) 1)) rest.maxFanIn

/-- Evaluates an `AC0Layers` DAG layer by layer on an input vector `x : Fin w₁ → Bool`. -/
def eval : {d w₁ w₂ : Nat} → AC0Layers d w₁ w₂ → (Fin w₁ → Bool) → (Fin w₂ → Bool)
  | _, _, _, nil _, x => x
  | _, _, _, cons layer rest, x => rest.eval (fun j => (layer j).eval x)

private theorem foldr_max_ge {α : Type} (l : List α) (f : α → Nat) (b : Nat) :
    ∀ a ∈ l, f a ≤ l.foldr (fun x acc => max (f x) acc) b := by
  induction l with
  | nil => intro _ h; cases h
  | cons x rest ih =>
      intro a ha
      simp only [List.foldr_cons]
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih a hrest) (Nat.le_max_right _ _)

/-- Every gate in the leading layer of `AC0Layers.cons` has fan-in at most `maxFanIn`. -/
theorem head_fanIn_le {d w₁ w₂ w₃ : Nat} (layer : Fin w₂ → AC0Gate w₁)
    (rest : AC0Layers d w₂ w₃) (j : Fin w₂) :
    (layer j).fanIn ≤ (cons layer rest).maxFanIn := by
  simp only [maxFanIn]
  have h1 := foldr_max_ge (List.finRange w₂) (fun k => (layer k).fanIn) 1 j (List.mem_finRange j)
  exact Nat.le_trans (Nat.le_trans h1 (Nat.le_max_right 1 _)) (Nat.le_max_left _ _)

/-- `maxFanIn` of a tail `rest` is at most `maxFanIn` of `cons layer rest`. -/
theorem rest_maxFanIn_le {d w₁ w₂ w₃ : Nat} (layer : Fin w₂ → AC0Gate w₁)
    (rest : AC0Layers d w₂ w₃) :
    rest.maxFanIn ≤ (cons layer rest).maxFanIn :=
  Nat.le_max_right _ _

/-- `maxFanIn` is always at least `1`. -/
theorem one_le_maxFanIn : {d w₁ w₂ : Nat} → (L : AC0Layers d w₁ w₂) → 1 ≤ L.maxFanIn
  | _, _, _, nil _ => Nat.le_refl 1
  | _, _, _, cons _ _ => Nat.le_trans (Nat.le_max_left 1 _) (Nat.le_max_left _ _)

end AC0Layers

/-- Concrete depth-`d` unbounded-fan-in `AC⁰` circuit on `n` Boolean inputs, consisting of an
`AC0Layers d n outWidth` DAG together with a designated output wire. -/
structure AC0Circuit (n d : Nat) where
  -- Number of wires emerging from the final layer.
  outWidth : Nat
  -- Layered `AC⁰` DAG from `n` inputs to `outWidth` outputs.
  layers : AC0Layers d n outWidth
  -- Index of the designated circuit output wire.
  outWire : Fin outWidth

namespace AC0Circuit

/-- Total gate count (`size`) of an `AC0Circuit`. -/
def size {n d : Nat} (C : AC0Circuit n d) : Nat :=
  C.layers.gateCount

/-- Maximum gate fan-in across all layers of an `AC0Circuit` (at least `1`). -/
def maxFanIn {n d : Nat} (C : AC0Circuit n d) : Nat :=
  C.layers.maxFanIn

/-- Evaluates an `AC0Circuit` on an input `x : Fin n → Bool`. -/
def eval {n d : Nat} (C : AC0Circuit n d) (x : Fin n → Bool) : Bool :=
  C.layers.eval x C.outWire

end AC0Circuit

/-- Uniform seed space `Fin t → Fin W → Bool` shared across all gates of an `AC⁰` circuit of
maximum fan-in `≤ W` with per-gate repetition parameter `t`. -/
abbrev PolySeed (W t : Nat) := Fin t → Fin W → Bool

/-- Pads an `ins.length`-element input vector of wire evaluations to width `W` by zero-extending
unused coordinates beyond `ins.length`. -/
def padListEval {w W : Nat} (ins : List (Fin w)) (v : Fin w → Bool) : Fin W → Bool :=
  fun k => if h : k.val < ins.length then v ins[k.val] else false

/-- Pads a list of `ins.length` child polynomials to a `Fin W → GF2Poly n` array by filling unused
slots with `GF2Poly.zero`. -/
def padListPoly {n w W : Nat} (ins : List (Fin w)) (polys : Fin w → GF2Poly n) :
    Fin W → GF2Poly n :=
  fun k => if h : k.val < ins.length then polys ins[k.val] else GF2Poly.zero

/-- Evaluates `padListPoly` coordinatewise as `padListEval`. -/
theorem eval_padListPoly {n w W : Nat} (ins : List (Fin w)) (polys : Fin w → GF2Poly n)
    (x : Fin n → Bool) (k : Fin W) :
    GF2Poly.eval (padListPoly ins polys k) x =
      padListEval ins (fun i => GF2Poly.eval (polys i) x) k := by
  unfold padListPoly padListEval
  split
  · rfl
  · rfl

/-- Exact `OR` of `padListEval ins v` equals `ins.any v` whenever `ins.length ≤ W`. -/
theorem exactOr_padListEval {w W : Nat} (ins : List (Fin w)) (v : Fin w → Bool)
    (hlen : ins.length ≤ W) :
    exactOr (padListEval (W := W) ins v) = ins.any v := by
  cases h : ins.any v
  · rw [exactOr_eq_false_iff]
    intro k
    unfold padListEval
    split
    · rename_i hk
      have hmem : ins[k.val] ∈ ins := List.getElem_mem hk
      have hall := List.any_eq_false.mp h ins[k.val] hmem
      exact Bool.eq_false_iff.mpr hall
    · rfl
  · rw [exactOr_eq_true_iff]
    rcases List.any_eq_true.mp h with ⟨i, hi_mem, hi_true⟩
    rcases List.getElem_of_mem hi_mem with ⟨idx, hidx, rfl⟩
    refine ⟨⟨idx, Nat.lt_of_lt_of_le hidx hlen⟩, ?_⟩
    simp [padListEval, hidx, hi_true]

/-- Pads an `ins.length`-element negated input vector to width `W` by `true`-extending unused
coordinates (for `AND_m`). -/
def padListEvalAnd {w W : Nat} (ins : List (Fin w)) (v : Fin w → Bool) : Fin W → Bool :=
  fun k => if h : k.val < ins.length then v ins[k.val] else true

/-- Pads a list of `ins.length` child polynomials to width `W` by filling unused slots with
`GF2Poly.one` (for `AND_m`). -/
def padListPolyAnd {n w W : Nat} (ins : List (Fin w)) (polys : Fin w → GF2Poly n) :
    Fin W → GF2Poly n :=
  fun k => if h : k.val < ins.length then polys ins[k.val] else GF2Poly.one

/-- Evaluates `padListPolyAnd` coordinatewise as `padListEvalAnd`. -/
theorem eval_padListPolyAnd {n w W : Nat} (ins : List (Fin w)) (polys : Fin w → GF2Poly n)
    (x : Fin n → Bool) (k : Fin W) :
    GF2Poly.eval (padListPolyAnd ins polys k) x =
      padListEvalAnd ins (fun i => GF2Poly.eval (polys i) x) k := by
  unfold padListPolyAnd padListEvalAnd
  split
  · rfl
  · exact GF2Poly.eval_one x

/-- Exact `AND` of `padListEvalAnd ins v` equals `ins.all v` whenever `ins.length ≤ W`. -/
theorem exactAnd_padListEvalAnd {w W : Nat} (ins : List (Fin w)) (v : Fin w → Bool)
    (hlen : ins.length ≤ W) :
    exactAnd (padListEvalAnd (W := W) ins v) = ins.all v := by
  cases h : ins.all v
  · rw [Bool.eq_false_iff]
    intro hall
    have htrue := (exactAnd_eq_true_iff _).mp hall
    have hall_ins : ins.all v = true := by
      rw [List.all_eq_true]
      intro i hi
      rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
      have hk := htrue ⟨idx, Nat.lt_of_lt_of_le hidx hlen⟩
      simpa [padListEvalAnd, hidx] using hk
    rw [hall_ins] at h
    cases h
  · rw [exactAnd_eq_true_iff]
    intro k
    unfold padListEvalAnd
    split
    · rename_i hk
      exact List.all_eq_true.mp h ins[k.val] (List.getElem_mem hk)
    · rfl

/-- Compiles a single `AC0Gate` into a `GF2Poly` given child polynomials `polys` and seed `r`. -/
def approxGatePoly {n w W t : Nat} (r : PolySeed W t) (g : AC0Gate w)
    (polys : Fin w → GF2Poly n) : GF2Poly n :=
  match g with
  | .input i => polys i
  | .notGate i => GF2Poly.negOne (polys i)
  | .orGate ins => probOrGF2Poly r (padListPoly (W := W) ins polys)
  | .andGate ins => probAndGF2Poly r (padListPolyAnd (W := W) ins polys)

/-- Scalar evaluation of the randomized gate approximation on a wire vector `v` and seed `r`. -/
def approxGateEval {w W t : Nat} (r : PolySeed W t) (g : AC0Gate w) (v : Fin w → Bool) : Bool :=
  match g with
  | .input i => v i
  | .notGate i => !(v i)
  | .orGate ins => probOrGF2 W t r (padListEval (W := W) ins v)
  | .andGate ins => probAndGF2 W t r (padListEvalAnd (W := W) ins v)

/-- `approxGatePoly` evaluates identically to `approxGateEval` on the child polynomial values. -/
theorem eval_approxGatePoly {n w W t : Nat} (r : PolySeed W t) (g : AC0Gate w)
    (polys : Fin w → GF2Poly n) (x : Fin n → Bool) :
    GF2Poly.eval (approxGatePoly r g polys) x =
      approxGateEval r g (fun i => GF2Poly.eval (polys i) x) := by
  cases g with
  | input i => rfl
  | notGate i => exact GF2Poly.eval_negOne (polys i) x
  | orGate ins =>
      simp only [approxGatePoly, approxGateEval, eval_probOrGF2Poly]
      congr 1
      funext k
      exact eval_padListPoly ins polys x k
  | andGate ins =>
      simp only [approxGatePoly, approxGateEval, eval_probAndGF2Poly]
      congr 1
      funext k
      exact eval_padListPolyAnd ins polys x k

/-- Degree bound for `approxGatePoly`: each gate multiplies the ambient degree by at most `t`
(assuming `1 ≤ t`). -/
theorem deg_approxGatePoly_le {n w W t : Nat} (ht : 1 ≤ t) (r : PolySeed W t) (g : AC0Gate w)
    (polys : Fin w → GF2Poly n) (D : Nat) (hD : ∀ i, GF2Poly.deg (polys i) ≤ D) :
    GF2Poly.deg (approxGatePoly r g polys) ≤ t * D := by
  have hD_le : D ≤ t * D := by
    calc D = 1 * D := (Nat.one_mul D).symm
      _ ≤ t * D := Nat.mul_le_mul_right D ht
  cases g with
  | input i => exact Nat.le_trans (hD i) hD_le
  | notGate i =>
      simp only [approxGatePoly, GF2Poly.deg_negOne]
      exact Nat.le_trans (hD i) hD_le
  | orGate ins =>
      apply probOrGF2Poly_deg_le
      intro k
      unfold padListPoly
      split
      · exact hD _
      · simp
  | andGate ins =>
      apply probAndGF2Poly_deg_le
      intro k
      unfold padListPolyAnd
      split
      · exact hD _
      · simp

/-- Per-gate pure-`ℕ` error count bound: for any `AC0Gate` with `g.fanIn ≤ W` and any fixed wire
vector `v`, at most `2 ^ (W * t) / 2 ^ t` seeds cause `approxGateEval r g v ≠ g.eval v`. -/
theorem approxGateEval_err_bound {w W t : Nat} (g : AC0Gate w) (hg : g.fanIn ≤ W)
    (v : Fin w → Bool) :
    2 ^ t * (Finset.univ.filter
      (fun r : PolySeed W t => approxGateEval r g v ≠ g.eval v)).card ≤ 2 ^ (W * t) := by
  cases g with
  | input i =>
      have hemp : Finset.univ.filter
          (fun r : PolySeed W t => approxGateEval r (.input i) v ≠ (AC0Gate.input i).eval v) = ∅ := by
        ext r; simp [approxGateEval, AC0Gate.eval]
      simp [hemp]
  | notGate i =>
      have hemp : Finset.univ.filter
          (fun r : PolySeed W t => approxGateEval r (.notGate i) v ≠ (AC0Gate.notGate i).eval v) =
            ∅ := by
        ext r; simp [approxGateEval, AC0Gate.eval]
      simp [hemp]
  | orGate ins =>
      have hlen : ins.length ≤ W := hg
      have heq :
          Finset.univ.filter
            (fun r : PolySeed W t => approxGateEval r (.orGate ins) v ≠ (AC0Gate.orGate ins).eval v) =
          Finset.univ.filter
            (fun r : PolySeed W t =>
              probOrGF2 W t r (padListEval (W := W) ins v) ≠
                exactOr (padListEval (W := W) ins v)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [approxGateEval, AC0Gate.eval, exactOr_padListEval ins v hlen]
      rw [heq]
      exact probOrGF2_err_bound W t (padListEval (W := W) ins v)
  | andGate ins =>
      have hlen : ins.length ≤ W := hg
      have heq :
          Finset.univ.filter
            (fun r : PolySeed W t =>
              approxGateEval r (.andGate ins) v ≠ (AC0Gate.andGate ins).eval v) =
          Finset.univ.filter
            (fun r : PolySeed W t =>
              probAndGF2 W t r (padListEvalAnd (W := W) ins v) ≠
                exactAnd (padListEvalAnd (W := W) ins v)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [approxGateEval, AC0Gate.eval, exactAnd_padListEvalAnd ins v hlen]
      rw [heq]
      exact probAndGF2_err_bound W t (padListEvalAnd (W := W) ins v)

/-- Inductively compiles an `AC0Layers` DAG into a vector of probabilistic `GF2Poly n`s driven by
seed `r : PolySeed W t`. -/
def compileLayersPoly {n W t : Nat} (r : PolySeed W t) :
    {d w₁ w₂ : Nat} → AC0Layers d w₁ w₂ → (Fin w₁ → GF2Poly n) → (Fin w₂ → GF2Poly n)
  | _, _, _, .nil _, polys => polys
  | _, _, _, .cons layer rest, polys =>
      compileLayersPoly r rest (fun j => approxGatePoly r (layer j) polys)

/-- Degree bound for `compileLayersPoly`: after `d` layers starting from degree `≤ D`, every output
wire polynomial has degree `≤ t ^ d * D` (assuming `1 ≤ t`). -/
theorem deg_compileLayersPoly_le {n W t : Nat} (ht : 1 ≤ t) (r : PolySeed W t) :
    ∀ {d w₁ w₂ : Nat} (L : AC0Layers d w₁ w₂) (polys : Fin w₁ → GF2Poly n) (D : Nat),
      (∀ i, GF2Poly.deg (polys i) ≤ D) →
      ∀ j, GF2Poly.deg (compileLayersPoly r L polys j) ≤ t ^ d * D
  | 0, _, _, .nil _, _, D, hD, j => by
      simpa [compileLayersPoly] using hD j
  | d + 1, _, _, .cons layer rest, polys, D, hD, j => by
      simp only [compileLayersPoly]
      have hnext : ∀ k, GF2Poly.deg (approxGatePoly r (layer k) polys) ≤ t * D :=
        fun k => deg_approxGatePoly_le ht r (layer k) polys D hD
      have hrec := deg_compileLayersPoly_le ht r rest _ (t * D) hnext j
      calc GF2Poly.deg (compileLayersPoly r rest (fun k => approxGatePoly r (layer k) polys) j)
          ≤ t ^ d * (t * D) := hrec
        _ = t ^ (d + 1) * D := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Union of all per-gate local failure events on the true intermediate wire values of `L` at
input `v`. -/
def layersBadSeeds {W t : Nat} :
    {d w₁ w₂ : Nat} → AC0Layers d w₁ w₂ → (Fin w₁ → Bool) → Finset (PolySeed W t)
  | _, _, _, .nil _, _ => ∅
  | _, _, _, .cons layer rest, v =>
      let headBad : Finset (PolySeed W t) :=
        Finset.univ.biUnion (fun j =>
          Finset.univ.filter (fun r : PolySeed W t => approxGateEval r (layer j) v ≠ (layer j).eval v))
      headBad ∪ layersBadSeeds rest (fun j => (layer j).eval v)

/-- Outside `layersBadSeeds`, `compileLayersPoly` computes the exact Boolean output vector of `L`. -/
theorem compileLayersPoly_exact_outside_bad {n W t : Nat} (r : PolySeed W t) :
    ∀ {d w₁ w₂ : Nat} (L : AC0Layers d w₁ w₂) (polys : Fin w₁ → GF2Poly n) (x : Fin n → Bool)
      (v : Fin w₁ → Bool),
      (∀ i, GF2Poly.eval (polys i) x = v i) →
      r ∉ layersBadSeeds (W := W) (t := t) L v →
      ∀ j, GF2Poly.eval (compileLayersPoly r L polys j) x = L.eval v j
  | 0, _, _, .nil _, _, _, _, hagree, _, j => hagree j
  | d + 1, _, _, .cons layer rest, polys, x, v, hagree, hgood, j => by
      simp only [layersBadSeeds, Finset.mem_union, not_or] at hgood
      have hlayer : ∀ k, GF2Poly.eval (approxGatePoly r (layer k) polys) x = (layer k).eval v := by
        intro k
        rw [eval_approxGatePoly]
        have hfun : (fun i => GF2Poly.eval (polys i) x) = v := funext hagree
        rw [hfun]
        have hnotbad : r ∉ Finset.univ.filter
            (fun r' : PolySeed W t => approxGateEval r' (layer k) v ≠ (layer k).eval v) := by
          intro hmem
          apply hgood.1
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hnotbad
        exact hnotbad
      exact compileLayersPoly_exact_outside_bad r rest _ x (fun k => (layer k).eval v)
        hlayer hgood.2 j

/-- Pure-`ℕ` union bound across all gates of `AC0Layers`:
`2 ^ t * (layersBadSeeds L v).card ≤ L.gateCount * 2 ^ (W * t)` whenever `L.maxFanIn ≤ W`. -/
theorem layersBadSeeds_card_bound {W t : Nat} :
    ∀ {d w₁ w₂ : Nat} (L : AC0Layers d w₁ w₂) (_hW : L.maxFanIn ≤ W) (v : Fin w₁ → Bool),
      2 ^ t * (layersBadSeeds (W := W) (t := t) L v).card ≤ L.gateCount * 2 ^ (W * t)
  | 0, _, _, .nil _, _, _ => by
      simp [layersBadSeeds, AC0Layers.gateCount]
  | d + 1, w₁, w₃, @AC0Layers.cons _ _ w₂ _ layer rest, hW, v => by
      simp only [layersBadSeeds, AC0Layers.gateCount]
      let headBad : Finset (PolySeed W t) :=
        Finset.univ.biUnion (fun j : Fin w₂ =>
          Finset.univ.filter (fun r : PolySeed W t => approxGateEval r (layer j) v ≠ (layer j).eval v))
      have hhead : 2 ^ t * headBad.card ≤ w₂ * 2 ^ (W * t) := by
        have hbu : headBad.card ≤ ∑ j : Fin w₂,
            (Finset.univ.filter
              (fun r : PolySeed W t => approxGateEval r (layer j) v ≠ (layer j).eval v)).card :=
          Finset.card_biUnion_le
        calc 2 ^ t * headBad.card
            ≤ 2 ^ t * ∑ j : Fin w₂,
                (Finset.univ.filter
                  (fun r : PolySeed W t =>
                    approxGateEval r (layer j) v ≠ (layer j).eval v)).card :=
              Nat.mul_le_mul_left _ hbu
          _ = ∑ j : Fin w₂, 2 ^ t * (Finset.univ.filter
                (fun r : PolySeed W t =>
                  approxGateEval r (layer j) v ≠ (layer j).eval v)).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _j : Fin w₂, 2 ^ (W * t) := by
              apply Finset.sum_le_sum
              intro j _
              exact approxGateEval_err_bound (layer j)
                (Nat.le_trans (AC0Layers.head_fanIn_le layer rest j) hW) v
          _ = w₂ * 2 ^ (W * t) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have htail :
          2 ^ t * (layersBadSeeds (W := W) (t := t) rest (fun j => (layer j).eval v)).card ≤
            rest.gateCount * 2 ^ (W * t) :=
        layersBadSeeds_card_bound rest (Nat.le_trans (AC0Layers.rest_maxFanIn_le layer rest) hW) _
      calc 2 ^ t * (headBad ∪ layersBadSeeds rest (fun j => (layer j).eval v)).card
          ≤ 2 ^ t * (headBad.card +
              (layersBadSeeds rest (fun j => (layer j).eval v)).card) :=
            Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = 2 ^ t * headBad.card +
              2 ^ t * (layersBadSeeds rest (fun j => (layer j).eval v)).card :=
            Nat.mul_add _ _ _
        _ ≤ w₂ * 2 ^ (W * t) + rest.gateCount * 2 ^ (W * t) := Nat.add_le_add hhead htail
        _ = (w₂ + rest.gateCount) * 2 ^ (W * t) := (Nat.add_mul _ _ _).symm

/-- Repetition parameter `t = Nat.log 2 (4 * s) + 1` guaranteeing per-gate error `≤ 1 / (4 * s)`. -/
def allenderRepParam (s : Nat) : Nat :=
  Nat.log 2 (4 * s) + 1

/-- `allenderRepParam s` is always at least `1`. -/
theorem one_le_allenderRepParam (s : Nat) : 1 ≤ allenderRepParam s :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Key logarithmic threshold: `4 * s ≤ 2 ^ (allenderRepParam s)` for every `s : Nat`. -/
theorem four_mul_le_two_pow_repParam (s : Nat) : 4 * s ≤ 2 ^ (allenderRepParam s) := by
  unfold allenderRepParam
  cases s with
  | zero => simp
  | succ s' =>
      exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * (s' + 1)))

/-- Compiles an `AC0Circuit n d` with seed `r : PolySeed C.maxFanIn (allenderRepParam C.size)` into
a reduced multilinear `GF2Poly n`. -/
def compileAC0Poly {n d : Nat} (C : AC0Circuit n d)
    (r : PolySeed C.maxFanIn (allenderRepParam C.size)) : GF2Poly n :=
  GF2Poly.reduce
    (compileLayersPoly r C.layers (fun i => GF2Poly.var i) C.outWire)

/-- Cardinality of the `PolySeed W t` space is `2 ^ (W * t)`. -/
theorem card_polySeed (W t : Nat) : Fintype.card (PolySeed W t) = 2 ^ (W * t) := by
  unfold PolySeed
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ← Nat.pow_mul]

/-- **Razborov–Smolensky / Allender (1989) Inductive `AC⁰` Probabilistic `GF(2)` Polynomial
Theorem (`allender89_ac0_prob_gf2_poly`):**
Every depth-`d`, size-`s` layered `AC⁰` circuit `C` on `n` inputs compiles into an explicit
probabilistic multilinear `GF(2)` polynomial `compileAC0Poly C r` over the finite seed space
`PolySeed C.maxFanIn (allenderRepParam s)` such that:
1. Every seed `r` produces a reduced polynomial of degree `≤ (allenderRepParam s) ^ d`,
2. Every seed `r` has reduced monomial count `≤ (n + 1) ^ ((allenderRepParam s) ^ d)` (a depth-2
   `PARITY ∘ AND` circuit of size `≤ (n + 1) ^ D`),
3. For EVERY input `x : Fin n → Bool`, the failure seed count is at most `1/4` of all seeds
   (`4 * bad ≤ 2 ^ (W * t)`), equivalently `compileAC0Poly C r` agrees with `C.eval x` on at least
   `3/4` of all seeds (`4 * good ≥ 3 * 2 ^ (W * t)`). -/
theorem allender89_ac0_prob_gf2_poly {n d : Nat} (C : AC0Circuit n d) :
    let t := allenderRepParam C.size
    let D := t ^ d
    (∀ r : PolySeed C.maxFanIn t, GF2Poly.deg (compileAC0Poly C r) ≤ D) ∧
    (∀ r : PolySeed C.maxFanIn t, GF2Poly.monomialCount (compileAC0Poly C r) ≤ (n + 1) ^ D) ∧
    (∀ x : Fin n → Bool,
      4 * (Finset.univ.filter
        (fun r : PolySeed C.maxFanIn t => GF2Poly.eval (compileAC0Poly C r) x ≠ C.eval x)).card ≤
        Fintype.card (PolySeed C.maxFanIn t)) ∧
    (∀ x : Fin n → Bool,
      3 * Fintype.card (PolySeed C.maxFanIn t) ≤
        4 * (Finset.univ.filter
          (fun r : PolySeed C.maxFanIn t => GF2Poly.eval (compileAC0Poly C r) x = C.eval x)).card) := by
  intro t D
  have ht : 1 ≤ t := one_le_allenderRepParam C.size
  have hdeg_raw : ∀ r : PolySeed C.maxFanIn t,
      GF2Poly.deg (compileLayersPoly r C.layers (fun i => GF2Poly.var i) C.outWire) ≤ D := by
    intro r
    have h := deg_compileLayersPoly_le ht r C.layers (fun i => GF2Poly.var i) 1
      (fun i => by simp) C.outWire
    simpa [D, Nat.mul_one] using h
  have hdeg : ∀ r : PolySeed C.maxFanIn t, GF2Poly.deg (compileAC0Poly C r) ≤ D :=
    fun r => Nat.le_trans (GF2Poly.deg_reduce_le _) (hdeg_raw r)
  have hmon : ∀ r : PolySeed C.maxFanIn t,
      GF2Poly.monomialCount (compileAC0Poly C r) ≤ (n + 1) ^ D :=
    fun r => GF2Poly.reduce_monomialCount_le _ (hdeg_raw r)
  have herr : ∀ x : Fin n → Bool,
      4 * (Finset.univ.filter
        (fun r : PolySeed C.maxFanIn t => GF2Poly.eval (compileAC0Poly C r) x ≠ C.eval x)).card ≤
        Fintype.card (PolySeed C.maxFanIn t) := by
    intro x
    let ErrSet := Finset.univ.filter
      (fun r : PolySeed C.maxFanIn t => GF2Poly.eval (compileAC0Poly C r) x ≠ C.eval x)
    have hsub : ErrSet ⊆ layersBadSeeds (W := C.maxFanIn) (t := t) C.layers x := by
      intro r hr
      by_contra hnot
      simp only [ErrSet, Finset.mem_filter, Finset.mem_univ, true_and, compileAC0Poly,
        GF2Poly.eval_reduce] at hr
      have hexact := compileLayersPoly_exact_outside_bad r C.layers (fun i => GF2Poly.var i) x x
        (fun i => GF2Poly.eval_var i x) hnot C.outWire
      exact hr hexact
    have hbad_le : 2 ^ t * ErrSet.card ≤ C.size * 2 ^ (C.maxFanIn * t) :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
        (layersBadSeeds_card_bound C.layers (Nat.le_refl _) x)
    have hmul : 2 ^ t * (4 * ErrSet.card) ≤ 2 ^ t * 2 ^ (C.maxFanIn * t) := by
      calc 2 ^ t * (4 * ErrSet.card)
          = 4 * (2 ^ t * ErrSet.card) := by rw [Nat.mul_left_comm]
        _ ≤ 4 * (C.size * 2 ^ (C.maxFanIn * t)) := Nat.mul_le_mul_left 4 hbad_le
        _ = (4 * C.size) * 2 ^ (C.maxFanIn * t) := (Nat.mul_assoc 4 C.size _).symm
        _ ≤ 2 ^ t * 2 ^ (C.maxFanIn * t) :=
            Nat.mul_le_mul_right _ (four_mul_le_two_pow_repParam C.size)
    rw [card_polySeed]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))
  have hgood : ∀ x : Fin n → Bool,
      3 * Fintype.card (PolySeed C.maxFanIn t) ≤
        4 * (Finset.univ.filter
          (fun r : PolySeed C.maxFanIn t => GF2Poly.eval (compileAC0Poly C r) x = C.eval x)).card := by
    intro x
    let GoodSet := Finset.univ.filter
      (fun r : PolySeed C.maxFanIn t => GF2Poly.eval (compileAC0Poly C r) x = C.eval x)
    let ErrSet := Finset.univ.filter
      (fun r : PolySeed C.maxFanIn t => GF2Poly.eval (compileAC0Poly C r) x ≠ C.eval x)
    have hdisj : Disjoint GoodSet ErrSet := by
      rw [Finset.disjoint_left]
      intro r hg he
      simp only [GoodSet, ErrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg he
      exact he hg
    have hunion : GoodSet ∪ ErrSet = Finset.univ := by
      ext r
      simp only [GoodSet, ErrSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    have hsum : GoodSet.card + ErrSet.card = Fintype.card (PolySeed C.maxFanIn t) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have h4err : 4 * ErrSet.card ≤ Fintype.card (PolySeed C.maxFanIn t) := herr x
    change 3 * Fintype.card (PolySeed C.maxFanIn t) ≤ 4 * GoodSet.card
    omega
  exact ⟨hdeg, hmon, herr, hgood⟩

end PNP.Allender89ProbGF2PolyAndParityCore

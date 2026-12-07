/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Context-Free Grammars, Parikh Vectors, Semilinear Sets, and Pump Trees

This module lays the algebraic and combinatorial foundation for formalizing Rohit J. Parikh's
theorem (*On Context-Free Languages*, Journal of the ACM 13(4):570–581, 1966,
`doi:10.1145/321356.321364`).

## Main definitions and results

1. **Parikh letter-count vectors (`ParikhVec`, `parikhVec`, `canonicalWord`):**
   - `parikhVec w : Fin k → ℕ` counts occurrences of each terminal symbol in `w : List (Fin k)`,
     satisfying exact additive homomorphism laws (`parikhVec_nil`, `parikhVec_cons`,
     `parikhVec_append`, `parikhVec_flatten`, `parikhVec_replicate`, `parikhVec_eq_count`).
   - `canonicalWord v` provides an explicit right inverse (`parikhVec_canonicalWord`), and for
     unary alphabets (`k = 1`), `parikhVec` is injective (`parikhVec_unary_injective`).
2. **Linear and semilinear sets (`LinearSet`, `SemilinearSet`, `IsSemilinear`):**
   - Finite-period linear subsets `L(b, P) = { b + ∑_{p ∈ P} c(p) • p }` and finite unions
     thereof.
   - Closure under finite union (`IsSemilinear.union`, `IsSemilinear.biUnion`), Minkowski sum
     (`IsSemilinear.minkowskiAdd`), additive Kleene star (`IsSemilinear.kleeneStar`), arbitrary
     `AddMonoidHom` images (`IsSemilinear.mapHom`), coordinate projections (`IsSemilinear.proj`),
     and coordinate permutations (`IsSemilinear.permute`).
3. **Concrete CFGs, derivation trees, contexts, and pump trees (`ParikhCFG`, `ParseTree`,
   `TreeCtx`, `PumpTree`):**
   - Mutual inductive `ParseTree` / `ParseForest` over finite terminal alphabet `Fin k` and
     nonterminal type `V`, with computable `yield`, `height`, `size`, and `interiorNTs : Finset V`.
   - One-hole contexts `TreeCtx G A B` / `ForestCtx G rhs B` with `plug`, `comp`, `yieldLeft`,
     `yieldRight`, `height`, `holeDepth`, `size`, and `interiorNTs`, obeying exact Parikh-vector
     additivity (`parikhVec_plug`) and nonterminal-set union (`interiorNTs_plug`).
   - Proper pump trees `PumpTree G A` (non-empty `TreeCtx G A A`), computable first-occurrence
     grafting (`graftPump`), and context-indexed grafting/excision (`graftAt`, `excisePump`).
-/

namespace PNP.Parikh66CFGSemilinearCore

open scoped BigOperators

/-! ## Section 1: Parikh Letter-Count Vectors -/

/-- A Parikh count vector over a `k`-letter alphabet `Fin k`. -/
abbrev ParikhVec (k : ℕ) := Fin k → ℕ

/-- The unit basis vector with `1` at coordinate `a` and `0` elsewhere. -/
def singleVec {k : ℕ} (a : Fin k) : ParikhVec k :=
  fun i => if i = a then 1 else 0

/-- Evaluation of `singleVec a` at coordinate `a`. -/
@[simp] theorem singleVec_self {k : ℕ} (a : Fin k) : singleVec a a = 1 := by
  simp [singleVec]

/-- Evaluation of `singleVec a` at a distinct coordinate `i ≠ a`. -/
@[simp] theorem singleVec_ne {k : ℕ} {a i : Fin k} (h : i ≠ a) : singleVec a i = 0 := by
  simp [singleVec, h]

/-- The Parikh map sending a word `w : List (Fin k)` to its letter-count vector. -/
def parikhVec {k : ℕ} : List (Fin k) → ParikhVec k
  | [] => 0
  | a :: w => singleVec a + parikhVec w

/-- The Parikh vector of the empty word is zero. -/
@[simp] theorem parikhVec_nil {k : ℕ} : parikhVec ([] : List (Fin k)) = 0 := rfl

/-- The Parikh vector of `a :: w` adds `singleVec a` to `parikhVec w`. -/
@[simp] theorem parikhVec_cons {k : ℕ} (a : Fin k) (w : List (Fin k)) :
    parikhVec (a :: w) = singleVec a + parikhVec w := rfl

/-- The Parikh vector of a singleton word `[a]` is `singleVec a`. -/
@[simp] theorem parikhVec_singleton {k : ℕ} (a : Fin k) :
    parikhVec [a] = singleVec a := by
  ext i
  simp [parikhVec]

/-- `parikhVec` is an additive monoid homomorphism from word concatenation to vector addition. -/
@[simp] theorem parikhVec_append {k : ℕ} (u v : List (Fin k)) :
    parikhVec (u ++ v) = parikhVec u + parikhVec v := by
  induction u with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, parikhVec_cons, ih, add_assoc]

/-- Each coordinate `parikhVec w i` equals the list occurrence count `w.count i`. -/
theorem parikhVec_eq_count {k : ℕ} (w : List (Fin k)) (i : Fin k) :
    parikhVec w i = w.count i := by
  induction w with
  | nil => simp
  | cons a w ih =>
      by_cases h : i = a
      · subst h
        simp [parikhVec, singleVec, ih, List.count_cons_self, add_comm]
      · have h' : a ≠ i := Ne.symm h
        simp [parikhVec, singleVec, h, ih, List.count_cons_of_ne h']

/-- The Parikh vector of a flattened list of words is the sum of their Parikh vectors. -/
theorem parikhVec_flatten {k : ℕ} (ws : List (List (Fin k))) :
    parikhVec ws.flatten = (ws.map parikhVec).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [List.flatten_cons, ih]

/-- The Parikh vector of `n` copies of letter `a` is `n • singleVec a`. -/
@[simp] theorem parikhVec_replicate {k : ℕ} (n : ℕ) (a : Fin k) :
    parikhVec (List.replicate n a) = n • singleVec a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, parikhVec_cons, ih, succ_nsmul']

/-- The coordinate sum of `parikhVec w` equals the word length `w.length`. -/
theorem parikhVec_sum_eq_length {k : ℕ} (w : List (Fin k)) :
    ∑ i : Fin k, parikhVec w i = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
      have hsingle : ∑ i : Fin k, singleVec a i = 1 := by
        simp [singleVec]
      simp only [parikhVec_cons, Pi.add_apply, Finset.sum_add_distrib, hsingle, ih,
        List.length_cons]
      omega

/-- A word has zero Parikh vector if and only if it is the empty word. -/
theorem parikhVec_eq_zero_iff {k : ℕ} (w : List (Fin k)) :
    parikhVec w = 0 ↔ w = [] := by
  constructor
  · intro h
    have hlen : w.length = 0 := by
      rw [← parikhVec_sum_eq_length w, h]
      simp
    exact List.eq_nil_of_length_eq_zero hlen
  · intro h
    subst h
    rfl

/-- Canonical sorted word realizing a given Parikh vector `v : ParikhVec k`. -/
def canonicalWord {k : ℕ} (v : ParikhVec k) : List (Fin k) :=
  (List.ofFn (fun i : Fin k => List.replicate (v i) i)).flatten

/-- `canonicalWord v` has exact Parikh vector `v`. -/
@[simp] theorem parikhVec_canonicalWord {k : ℕ} (v : ParikhVec k) :
    parikhVec (canonicalWord v) = v := by
  unfold canonicalWord
  rw [parikhVec_flatten, List.map_ofFn]
  ext j
  have heval :
      ∀ (xs : List (ParikhVec k)), xs.sum j = (xs.map (fun f => f j)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]
  have hfin : ∀ (f : Fin k → ℕ), ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
    intro f
    rw [← Multiset.sum_coe]
    rfl
  rw [heval, List.map_ofFn, List.ofFn_eq_map, hfin]
  have hterm : ∀ i : Fin k, (parikhVec (List.replicate (v i) i)) j =
      if j = i then v i else 0 := by
    intro i
    rw [parikhVec_replicate]
    by_cases h : j = i
    · subst h; simp [singleVec]
    · simp [singleVec, h]
  simp only [Function.comp_apply, hterm]
  rw [Finset.sum_ite_eq Finset.univ j v]
  simp

/-- Every word over the unary alphabet `Fin 1` is determined by its single Parikh count. -/
theorem unary_eq_replicate_parikhVec (w : List (Fin 1)) :
    w = List.replicate (parikhVec w 0) 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
      have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      rw [parikhVec_cons, Pi.add_apply, singleVec_self, add_comm]
      calc (0 : Fin 1) :: w = 0 :: List.replicate (parikhVec w 0) 0 := by rw [← ih]
        _ = List.replicate (parikhVec w 0 + 1) 0 := by rw [List.replicate_succ]

/-- Over a unary alphabet (`k = 1`), the Parikh map is injective. -/
theorem parikhVec_unary_injective : Function.Injective (parikhVec (k := 1)) := by
  intro u v h
  rw [unary_eq_replicate_parikhVec u, unary_eq_replicate_parikhVec v, h]

/-! ## Section 2: Linear and Semilinear Subsets of `ℕ^k` -/

/-- A linear subset of `ℕ^k`, given by a base vector `base` and a finite set of period vectors. -/
structure LinearSet (k : ℕ) where
  -- The base (offset) vector of the linear set.
  base : ParikhVec k
  -- The finite set of period vectors.
  periods : Finset (ParikhVec k)
  deriving DecidableEq

/-- The subset of `ℕ^k` generated by a `LinearSet k`. -/
def LinearSet.toSet {k : ℕ} (L : LinearSet k) : Set (ParikhVec k) :=
  { v | ∃ c : ParikhVec k → ℕ, v = L.base + ∑ p ∈ L.periods, c p • p }

/-- Membership characterization for `LinearSet.toSet`. -/
theorem LinearSet.mem_toSet {k : ℕ} {L : LinearSet k} {v : ParikhVec k} :
    v ∈ L.toSet ↔ ∃ c : ParikhVec k → ℕ, v = L.base + ∑ p ∈ L.periods, c p • p :=
  Iff.rfl

/-- The base vector always belongs to `L.toSet`. -/
theorem LinearSet.base_mem {k : ℕ} (L : LinearSet k) : L.base ∈ L.toSet :=
  ⟨fun _ => 0, by simp⟩

/-- Adding a period vector `p ∈ L.periods` preserves membership in `L.toSet`. -/
theorem LinearSet.add_period_mem {k : ℕ} {L : LinearSet k} {v p : ParikhVec k}
    (hv : v ∈ L.toSet) (hp : p ∈ L.periods) : v + p ∈ L.toSet := by
  classical
  rcases hv with ⟨c, rfl⟩
  refine ⟨fun q => if q = p then c q + 1 else c q, ?_⟩
  have hsum :
      ∑ q ∈ L.periods, (if q = p then c q + 1 else c q) • q =
        (∑ q ∈ L.periods, c q • q) + p := by
    have hsplit :
        ∀ q ∈ L.periods,
          (if q = p then c q + 1 else c q) • q = c q • q + (if q = p then p else 0) := by
      intro q _
      by_cases hqp : q = p
      · subst hqp; simp [add_nsmul, one_nsmul]
      · simp [hqp]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp [hp]
  rw [hsum, add_assoc]

/-- Adding a non-negative integer multiple `m • p` of a period `p ∈ L.periods` preserves `L.toSet`. -/
theorem LinearSet.add_nsmul_period_mem {k : ℕ} {L : LinearSet k} {v p : ParikhVec k}
    (hv : v ∈ L.toSet) (hp : p ∈ L.periods) (m : ℕ) : v + m • p ∈ L.toSet := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
      rw [succ_nsmul, ← add_assoc]
      exact L.add_period_mem ih hp

/-- Adding any finite list sum of periods from `L.periods` to `L.base` lies in `L.toSet`, and
conversely every element of `L.toSet` has this form. -/
theorem LinearSet.mem_toSet_iff_exists_list {k : ℕ} {L : LinearSet k} {v : ParikhVec k} :
    v ∈ L.toSet ↔ ∃ ps : List (ParikhVec k), (∀ p ∈ ps, p ∈ L.periods) ∧ v = L.base + ps.sum := by
  constructor
  · rintro ⟨c, rfl⟩
    suffices h : ∀ (S : Finset (ParikhVec k)), S ⊆ L.periods →
        ∃ ps : List (ParikhVec k),
          (∀ p ∈ ps, p ∈ L.periods) ∧ ∑ p ∈ S, c p • p = ps.sum by
      rcases h L.periods (Finset.Subset.refl _) with ⟨ps, hps, hsum⟩
      exact ⟨ps, hps, by rw [hsum]⟩
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨[], by simp, by simp⟩
    | @insert a s ha ih =>
        intro hsub
        have haL : a ∈ L.periods := hsub (Finset.mem_insert_self a s)
        have hsL : s ⊆ L.periods := Finset.Subset.trans (Finset.subset_insert a s) hsub
        rcases ih hsL with ⟨ps, hps, hsum⟩
        refine ⟨List.replicate (c a) a ++ ps, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rw [List.eq_of_mem_replicate hp1]
            exact haL
          · exact hps p hp2
        · rw [Finset.sum_insert ha, List.sum_append, List.sum_replicate, hsum]
  · rintro ⟨ps, hps, rfl⟩
    induction ps with
    | nil =>
        simpa using L.base_mem
    | cons p ps ih =>
        have hp : p ∈ L.periods := hps p (List.mem_cons_self ..)
        have hps' : ∀ q ∈ ps, q ∈ L.periods := fun q hq => hps q (List.mem_cons_of_mem p hq)
        have hmem := ih hps'
        have hres := L.add_period_mem hmem hp
        simpa [List.sum_cons, add_comm, add_left_comm, add_assoc] using hres

/-- A semilinear representation: a finite set of `LinearSet k` components. -/
abbrev SemilinearSet (k : ℕ) := Finset (LinearSet k)

/-- The subset of `ℕ^k` represented by a `SemilinearSet k`. -/
def SemilinearSet.toSet {k : ℕ} (S : SemilinearSet k) : Set (ParikhVec k) :=
  ⋃ L ∈ S, L.toSet

/-- Membership characterization for `SemilinearSet.toSet`. -/
theorem SemilinearSet.mem_toSet {k : ℕ} {S : SemilinearSet k} {v : ParikhVec k} :
    v ∈ S.toSet ↔ ∃ L ∈ S, v ∈ L.toSet := by
  simp [SemilinearSet.toSet]

/-- Predicate asserting that a set `A ⊆ ℕ^k` is semilinear. -/
def IsSemilinear {k : ℕ} (A : Set (ParikhVec k)) : Prop :=
  ∃ S : SemilinearSet k, A = S.toSet

/-- Every single linear set is semilinear. -/
theorem LinearSet.isSemilinear {k : ℕ} (L : LinearSet k) : IsSemilinear L.toSet :=
  ⟨{L}, by ext v; simp [SemilinearSet.toSet]⟩

/-- The empty set is semilinear. -/
theorem isSemilinear_empty {k : ℕ} : IsSemilinear (∅ : Set (ParikhVec k)) :=
  ⟨∅, by ext v; simp [SemilinearSet.toSet]⟩

/-- Every singleton `{b}` is semilinear. -/
theorem isSemilinear_singleton {k : ℕ} (b : ParikhVec k) :
    IsSemilinear ({b} : Set (ParikhVec k)) := by
  refine ⟨{⟨b, ∅⟩}, ?_⟩
  ext v
  simp [SemilinearSet.toSet, LinearSet.toSet]

/-- Semilinear sets are closed under binary union. -/
theorem SemilinearSet.union_toSet {k : ℕ} (S₁ S₂ : SemilinearSet k) :
    (S₁ ∪ S₂).toSet = S₁.toSet ∪ S₂.toSet := by
  ext v
  simp [SemilinearSet.toSet, or_and_right, exists_or]

/-- `IsSemilinear` is closed under binary union. -/
theorem IsSemilinear.union {k : ℕ} {A B : Set (ParikhVec k)}
    (hA : IsSemilinear A) (hB : IsSemilinear B) : IsSemilinear (A ∪ B) := by
  rcases hA with ⟨S₁, rfl⟩
  rcases hB with ⟨S₂, rfl⟩
  exact ⟨S₁ ∪ S₂, (SemilinearSet.union_toSet S₁ S₂).symm⟩

/-- `IsSemilinear` is closed under arbitrary finite unions indexed by a `Finset`. -/
theorem IsSemilinear.biUnion {k : ℕ} {ι : Type*} (I : Finset ι)
    (F : ι → Set (ParikhVec k)) (hF : ∀ i ∈ I, IsSemilinear (F i)) :
    IsSemilinear (⋃ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simpa using isSemilinear_empty (k := k)
  | @insert a s ha ih =>
      have h1 : IsSemilinear (F a) := hF a (Finset.mem_insert_self a s)
      have h2 : IsSemilinear (⋃ i ∈ s, F i) :=
        ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
        ext v; simp
      rw [heq]
      exact h1.union h2

/-- Minkowski (pointwise) sum of two subsets of `ℕ^k`. -/
def minkowskiAdd {k : ℕ} (A B : Set (ParikhVec k)) : Set (ParikhVec k) :=
  { v | ∃ a ∈ A, ∃ b ∈ B, v = a + b }

/-- Minkowski sum of two linear sets: add bases and take the union of period sets. -/
def LinearSet.minkowskiAdd {k : ℕ} (L₁ L₂ : LinearSet k) : LinearSet k where
  base := L₁.base + L₂.base
  periods := L₁.periods ∪ L₂.periods

/-- The Minkowski sum of two linear sets is exact. -/
theorem LinearSet.minkowskiAdd_toSet {k : ℕ} (L₁ L₂ : LinearSet k) :
    (L₁.minkowskiAdd L₂).toSet =
      PNP.Parikh66CFGSemilinearCore.minkowskiAdd L₁.toSet L₂.toSet := by
  classical
  ext v
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨L₁.base + ∑ p ∈ L₁.periods, c p • p, ⟨c, rfl⟩,
            L₂.base + ∑ p ∈ L₂.periods \ L₁.periods, c p • p, ?_, ?_⟩
    · refine ⟨fun p => if p ∈ L₁.periods then 0 else c p, ?_⟩
      congr 1
      have hfilt : L₂.periods.filter (fun p => p ∉ L₁.periods) = L₂.periods \ L₁.periods := by
        ext p; simp [Finset.mem_sdiff]
      have hcongr :
          ∑ p ∈ L₂.periods, (if p ∈ L₁.periods then 0 else c p) • p =
            ∑ p ∈ L₂.periods, if p ∉ L₁.periods then c p • p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p ∈ L₁.periods <;> simp [hp]
      rw [hcongr, ← Finset.sum_filter, hfilt]
    · have hunion : L₁.periods ∪ L₂.periods = L₁.periods ∪ (L₂.periods \ L₁.periods) :=
        (Finset.union_sdiff_self_eq_union).symm
      have hdisj : Disjoint L₁.periods (L₂.periods \ L₁.periods) := Finset.disjoint_sdiff
      change L₁.base + L₂.base + ∑ p ∈ L₁.periods ∪ L₂.periods, c p • p = _
      rw [hunion, Finset.sum_union hdisj]
      abel
  · rintro ⟨a, ⟨c₁, rfl⟩, b, ⟨c₂, rfl⟩, rfl⟩
    refine ⟨fun p => (if p ∈ L₁.periods then c₁ p else 0) + (if p ∈ L₂.periods then c₂ p else 0),
      ?_⟩
    change _ = L₁.base + L₂.base + ∑ p ∈ L₁.periods ∪ L₂.periods, _
    have hsum :
        ∑ p ∈ L₁.periods ∪ L₂.periods,
            ((if p ∈ L₁.periods then c₁ p else 0) + (if p ∈ L₂.periods then c₂ p else 0)) • p =
          (∑ p ∈ L₁.periods, c₁ p • p) + (∑ p ∈ L₂.periods, c₂ p • p) := by
      have hdist :
          ∀ p ∈ L₁.periods ∪ L₂.periods,
            ((if p ∈ L₁.periods then c₁ p else 0) + (if p ∈ L₂.periods then c₂ p else 0)) • p =
              (if p ∈ L₁.periods then c₁ p • p else 0) +
              (if p ∈ L₂.periods then c₂ p • p else 0) := by
        intro p _
        by_cases h1 : p ∈ L₁.periods <;> by_cases h2 : p ∈ L₂.periods <;>
          simp [h1, h2, add_nsmul]
      rw [Finset.sum_congr rfl hdist, Finset.sum_add_distrib]
      have h1 :
          ∑ p ∈ L₁.periods ∪ L₂.periods, (if p ∈ L₁.periods then c₁ p • p else 0) =
            ∑ p ∈ L₁.periods, c₁ p • p := by
        rw [← Finset.sum_filter]
        congr 1
        ext p; simp
      have h2 :
          ∑ p ∈ L₁.periods ∪ L₂.periods, (if p ∈ L₂.periods then c₂ p • p else 0) =
            ∑ p ∈ L₂.periods, c₂ p • p := by
        rw [← Finset.sum_filter]
        congr 1
        ext p; simp
      rw [h1, h2]
    rw [hsum]
    abel

/-- Minkowski sum of two semilinear sets, formed by distributing over component pairs. -/
def SemilinearSet.minkowskiAdd {k : ℕ} (S₁ S₂ : SemilinearSet k) : SemilinearSet k :=
  (S₁ ×ˢ S₂).image (fun p => p.1.minkowskiAdd p.2)

/-- `SemilinearSet.minkowskiAdd` computes the exact Minkowski sum. -/
theorem SemilinearSet.minkowskiAdd_toSet {k : ℕ} (S₁ S₂ : SemilinearSet k) :
    (S₁.minkowskiAdd S₂).toSet = PNP.Parikh66CFGSemilinearCore.minkowskiAdd S₁.toSet S₂.toSet := by
  ext v
  simp only [SemilinearSet.mem_toSet, SemilinearSet.minkowskiAdd, Finset.mem_image,
    Finset.mem_product, PNP.Parikh66CFGSemilinearCore.minkowskiAdd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨L, ⟨⟨L₁, L₂⟩, ⟨h1, h2⟩, rfl⟩, hv⟩
    rw [LinearSet.minkowskiAdd_toSet] at hv
    rcases hv with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ⟨L₁, h1, ha⟩, b, ⟨L₂, h2, hb⟩, rfl⟩
  · rintro ⟨a, ⟨L₁, h1, ha⟩, b, ⟨L₂, h2, hb⟩, rfl⟩
    refine ⟨L₁.minkowskiAdd L₂, ⟨⟨L₁, L₂⟩, ⟨h1, h2⟩, rfl⟩, ?_⟩
    rw [LinearSet.minkowskiAdd_toSet]
    exact ⟨a, ha, b, hb, rfl⟩

/-- `IsSemilinear` is closed under Minkowski sum. -/
theorem IsSemilinear.minkowskiAdd {k : ℕ} {A B : Set (ParikhVec k)}
    (hA : IsSemilinear A) (hB : IsSemilinear B) :
    IsSemilinear (PNP.Parikh66CFGSemilinearCore.minkowskiAdd A B) := by
  rcases hA with ⟨S₁, rfl⟩
  rcases hB with ⟨S₂, rfl⟩
  exact ⟨S₁.minkowskiAdd S₂, (SemilinearSet.minkowskiAdd_toSet S₁ S₂).symm⟩

/-- Additive Kleene star of a subset `A ⊆ ℕ^k`: all finite sums of elements of `A`. -/
def vecKleeneStar {k : ℕ} (A : Set (ParikhVec k)) : Set (ParikhVec k) :=
  { v | ∃ xs : List (ParikhVec k), (∀ x ∈ xs, x ∈ A) ∧ v = xs.sum }

/-- Zero belongs to the additive Kleene star of any set. -/
theorem zero_mem_vecKleeneStar {k : ℕ} (A : Set (ParikhVec k)) : 0 ∈ vecKleeneStar A :=
  ⟨[], by simp, rfl⟩

/-- Every element of `A` belongs to `vecKleeneStar A`. -/
theorem mem_vecKleeneStar_of_mem {k : ℕ} {A : Set (ParikhVec k)} {v : ParikhVec k} (hv : v ∈ A) :
    v ∈ vecKleeneStar A :=
  ⟨[v], by simpa using hv, by simp⟩

/-- `vecKleeneStar A` is closed under vector addition. -/
theorem vecKleeneStar_add_mem {k : ℕ} {A : Set (ParikhVec k)} {u v : ParikhVec k}
    (hu : u ∈ vecKleeneStar A) (hv : v ∈ vecKleeneStar A) : u + v ∈ vecKleeneStar A := by
  rcases hu with ⟨xs, hxs, rfl⟩
  rcases hv with ⟨ys, hys, rfl⟩
  refine ⟨xs ++ ys, ?_, by simp⟩
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hxs x h1
  · exact hys x h2

/-- Semilinear representation of the additive Kleene star of a single linear set `L(b, P)`:
it equals `{0} ∪ L(b, insert b P)`. -/
def LinearSet.kleeneStar {k : ℕ} (L : LinearSet k) : SemilinearSet k :=
  {⟨0, ∅⟩, ⟨L.base, insert L.base L.periods⟩}

/-- Exactness of `LinearSet.kleeneStar`. -/
theorem LinearSet.kleeneStar_toSet {k : ℕ} (L : LinearSet k) :
    L.kleeneStar.toSet = vecKleeneStar L.toSet := by
  ext v
  simp only [LinearSet.kleeneStar, SemilinearSet.mem_toSet, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (h0 | hpos)
    · rcases h0 with ⟨_, rfl⟩
      simpa using zero_mem_vecKleeneStar L.toSet
    · rw [LinearSet.mem_toSet_iff_exists_list] at hpos
      rcases hpos with ⟨ps, hps, rfl⟩
      have hbase : L.base ∈ vecKleeneStar L.toSet := mem_vecKleeneStar_of_mem L.base_mem
      suffices htail : ∀ (qs : List (ParikhVec k)), (∀ q ∈ qs, q ∈ insert L.base L.periods) →
          L.base + qs.sum ∈ vecKleeneStar L.toSet by
        exact htail ps hps
      intro qs hqs
      induction qs with
      | nil => simpa using hbase
      | cons q qs ih =>
          have hq := hqs q (List.mem_cons_self ..)
          have hqs' : ∀ r ∈ qs, r ∈ insert L.base L.periods :=
            fun r hr => hqs r (List.mem_cons_of_mem q hr)
          have hprev := ih hqs'
          rcases Finset.mem_insert.mp hq with rfl | hqp
          · have := vecKleeneStar_add_mem hprev hbase
            simpa [List.sum_cons, add_comm, add_left_comm, add_assoc] using this
          · rcases hprev with ⟨xs, hxs, heq⟩
            cases xs with
            | nil =>
                refine ⟨[L.base + q], ?_, ?_⟩
                · intro x hx
                  rw [List.mem_singleton.mp hx]
                  exact L.add_period_mem L.base_mem hqp
                · have hzero : L.base + qs.sum = 0 := by simpa using heq
                  have hbase0 : L.base = 0 := by
                    ext i
                    have := congr_fun hzero i
                    simp at this
                    exact this.1
                  have hqs0 : qs.sum = 0 := by
                    ext i
                    have := congr_fun hzero i
                    simp at this
                    exact this.2
                  simp [List.sum_cons, hbase0, hqs0]
            | cons x xs' =>
                refine ⟨(x + q) :: xs', ?_, ?_⟩
                · intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact L.add_period_mem (hxs x (List.mem_cons_self ..)) hqp
                  · exact hxs y (List.mem_cons_of_mem x hy')
                · have : L.base + (q + qs.sum) = (L.base + qs.sum) + q := by abel
                  rw [List.sum_cons, this, heq]
                  simp only [List.sum_cons]
                  abel
  · rintro ⟨xs, hxs, rfl⟩
    cases xs with
    | nil =>
        left
        exact ⟨fun _ => 0, by simp⟩
    | cons x xs =>
        right
        have hstep : ∀ (ys : List (ParikhVec k)), (∀ y ∈ ys, y ∈ L.toSet) →
            ∀ w ∈ (⟨L.base, insert L.base L.periods⟩ : LinearSet k).toSet,
              w + ys.sum ∈ (⟨L.base, insert L.base L.periods⟩ : LinearSet k).toSet := by
          intro ys hys
          induction ys with
          | nil => intro w hw; simpa using hw
          | cons y ys ih =>
              intro w hw
              have hy : y ∈ L.toSet := hys y (List.mem_cons_self ..)
              have hys' : ∀ z ∈ ys, z ∈ L.toSet := fun z hz => hys z (List.mem_cons_of_mem y hz)
              rw [LinearSet.mem_toSet_iff_exists_list] at hy
              rcases hy with ⟨ps, hps, rfl⟩
              have hw1 : w + L.base ∈ (⟨L.base, insert L.base L.periods⟩ : LinearSet k).toSet :=
                LinearSet.add_period_mem hw (Finset.mem_insert_self L.base L.periods)
              have hw2 : w + L.base + ps.sum ∈
                  (⟨L.base, insert L.base L.periods⟩ : LinearSet k).toSet := by
                have haddList :
                    ∀ (rs : List (ParikhVec k)), (∀ r ∈ rs, r ∈ L.periods) →
                      ∀ u ∈ (⟨L.base, insert L.base L.periods⟩ : LinearSet k).toSet,
                        u + rs.sum ∈ (⟨L.base, insert L.base L.periods⟩ : LinearSet k).toSet := by
                  intro rs
                  induction rs with
                  | nil => intro _ u hu; simpa using hu
                  | cons p rs ihp =>
                      intro hrs u hu
                      have hp : p ∈ insert L.base L.periods :=
                        Finset.mem_insert_of_mem (hrs p (List.mem_cons_self ..))
                      have hrs' : ∀ r ∈ rs, r ∈ L.periods :=
                        fun r hr => hrs r (List.mem_cons_of_mem p hr)
                      have hrec := ihp hrs' u hu
                      have hadd := LinearSet.add_period_mem hrec hp
                      simpa [List.sum_cons, add_comm, add_left_comm, add_assoc] using hadd
                exact haddList ps hps (w + L.base) hw1
              have hfin := ih hys' (w + L.base + ps.sum) hw2
              simpa [List.sum_cons, add_comm, add_left_comm, add_assoc] using hfin
        have hx0 : x ∈ (⟨L.base, insert L.base L.periods⟩ : LinearSet k).toSet := by
          have hx : x ∈ L.toSet := hxs x (List.mem_cons_self ..)
          rw [LinearSet.mem_toSet_iff_exists_list] at hx ⊢
          rcases hx with ⟨ps, hps, rfl⟩
          exact ⟨ps, fun p hp => Finset.mem_insert_of_mem (hps p hp), rfl⟩
        have hxs' : ∀ y ∈ xs, y ∈ L.toSet := fun y hy => hxs y (List.mem_cons_of_mem x hy)
        simpa [List.sum_cons] using hstep xs hxs' x hx0

/-- Commutative decomposition of Kleene star over binary union: `(A ∪ B)^* = A^* + B^*`. -/
theorem vecKleeneStar_union {k : ℕ} (A B : Set (ParikhVec k)) :
    vecKleeneStar (A ∪ B) =
      PNP.Parikh66CFGSemilinearCore.minkowskiAdd (vecKleeneStar A) (vecKleeneStar B) := by
  ext v
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    induction xs with
    | nil =>
        exact ⟨0, zero_mem_vecKleeneStar A, 0, zero_mem_vecKleeneStar B, by simp⟩
    | cons x xs ih =>
        have hxs' : ∀ y ∈ xs, y ∈ A ∪ B := fun y hy => hxs y (List.mem_cons_of_mem x hy)
        rcases ih hxs' with ⟨a, ha, b, hb, hsum⟩
        rcases hxs x (List.mem_cons_self ..) with hxA | hxB
        · refine ⟨x + a, vecKleeneStar_add_mem (mem_vecKleeneStar_of_mem hxA) ha, b, hb, ?_⟩
          rw [List.sum_cons, hsum, add_assoc]
        · refine ⟨a, ha, x + b, vecKleeneStar_add_mem (mem_vecKleeneStar_of_mem hxB) hb, ?_⟩
          rw [List.sum_cons, hsum]
          abel
  · rintro ⟨a, ⟨xs, hxs, rfl⟩, b, ⟨ys, hys, rfl⟩, rfl⟩
    refine ⟨xs ++ ys, ?_, by simp⟩
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact Or.inl (hxs x h1)
    · exact Or.inr (hys x h2)

/-- `IsSemilinear` is closed under additive Kleene star. -/
theorem IsSemilinear.kleeneStar {k : ℕ} {A : Set (ParikhVec k)} (hA : IsSemilinear A) :
    IsSemilinear (vecKleeneStar A) := by
  rcases hA with ⟨S, rfl⟩
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hempty : vecKleeneStar (∅ : SemilinearSet k).toSet = {0} := by
        ext v
        constructor
        · rintro ⟨xs, hxs, rfl⟩
          cases xs with
          | nil => simp
          | cons x xs =>
              exfalso
              have := hxs x (List.mem_cons_self ..)
              simp [SemilinearSet.toSet] at this
        · intro hv
          rw [Set.mem_singleton_iff.mp hv]
          exact zero_mem_vecKleeneStar _
      rw [hempty]
      exact isSemilinear_singleton 0
  | @insert L s hL ih =>
      have hunion : SemilinearSet.toSet (insert L s) = L.toSet ∪ SemilinearSet.toSet s := by
        ext v; simp [SemilinearSet.toSet]
      rw [hunion, vecKleeneStar_union]
      have hLstar : IsSemilinear (vecKleeneStar L.toSet) :=
        ⟨L.kleeneStar, L.kleeneStar_toSet.symm⟩
      exact hLstar.minkowskiAdd ih

/-- Image of a linear set under an additive monoid homomorphism `f : ℕ^k →+ ℕ^m`. -/
def LinearSet.mapHom {k m : ℕ} (f : ParikhVec k →+ ParikhVec m) (L : LinearSet k) :
    LinearSet m where
  base := f L.base
  periods := L.periods.image f

/-- `LinearSet.mapHom f L` represents the exact image `f '' L.toSet`. -/
theorem LinearSet.mapHom_toSet {k m : ℕ} (f : ParikhVec k →+ ParikhVec m) (L : LinearSet k) :
    (L.mapHom f).toSet = f '' L.toSet := by
  ext w
  constructor
  · intro hw
    rw [LinearSet.mem_toSet_iff_exists_list] at hw
    rcases hw with ⟨qs, hqs, rfl⟩
    suffices hlift : ∀ (rs : List (ParikhVec m)), (∀ r ∈ rs, r ∈ L.periods.image f) →
        ∃ ps : List (ParikhVec k), (∀ p ∈ ps, p ∈ L.periods) ∧ rs = ps.map f by
      rcases hlift qs hqs with ⟨ps, hps, rfl⟩
      refine ⟨L.base + ps.sum, (LinearSet.mem_toSet_iff_exists_list).mpr ⟨ps, hps, rfl⟩, ?_⟩
      simp [LinearSet.mapHom, map_list_sum]
    intro rs hrs
    induction rs with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons r rs ih =>
        have hr := hrs r (List.mem_cons_self ..)
        rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
        rcases ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs)) with ⟨ps, hps, rfl⟩
        refine ⟨p :: ps, ?_, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hp
        · exact hps x hx'
  · rintro ⟨v, hv, rfl⟩
    rw [LinearSet.mem_toSet_iff_exists_list] at hv ⊢
    rcases hv with ⟨ps, hps, rfl⟩
    refine ⟨ps.map f, ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact Finset.mem_image_of_mem f (hps p hp)
    · simp [LinearSet.mapHom, map_list_sum]

/-- `IsSemilinear` is closed under arbitrary additive monoid homomorphisms `f : ℕ^k →+ ℕ^m`. -/
theorem IsSemilinear.mapHom {k m : ℕ} (f : ParikhVec k →+ ParikhVec m)
    {A : Set (ParikhVec k)} (hA : IsSemilinear A) :
    IsSemilinear (f '' A) := by
  rcases hA with ⟨S, rfl⟩
  refine ⟨S.image (LinearSet.mapHom f), ?_⟩
  ext w
  simp only [Set.mem_image, SemilinearSet.mem_toSet, Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨L, hL, hv⟩, rfl⟩
    refine ⟨L.mapHom f, ⟨L, hL, rfl⟩, ?_⟩
    rw [LinearSet.mapHom_toSet]
    exact ⟨v, hv, rfl⟩
  · rintro ⟨M, ⟨L, hL, rfl⟩, hw⟩
    rw [LinearSet.mapHom_toSet] at hw
    rcases hw with ⟨v, hv, rfl⟩
    exact ⟨v, ⟨L, hL, hv⟩, rfl⟩

/-- Coordinate reindexing / projection homomorphism induced by a map `π : Fin m → Fin k`. -/
def projHom {k m : ℕ} (π : Fin m → Fin k) : ParikhVec k →+ ParikhVec m where
  toFun v := fun j => v (π j)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `IsSemilinear` is closed under coordinate projections `v ↦ v ∘ π`. -/
theorem IsSemilinear.proj {k m : ℕ} (π : Fin m → Fin k) {A : Set (ParikhVec k)}
    (hA : IsSemilinear A) : IsSemilinear ((fun v : ParikhVec k => fun j => v (π j)) '' A) :=
  hA.mapHom (projHom π)

/-- `IsSemilinear` is closed under coordinate permutations `σ : Equiv.Perm (Fin k)`. -/
theorem IsSemilinear.permute {k : ℕ} (σ : Equiv.Perm (Fin k)) {A : Set (ParikhVec k)}
    (hA : IsSemilinear A) : IsSemilinear ((fun v : ParikhVec k => fun j => v (σ j)) '' A) :=
  hA.proj σ

/-! ## Section 3: Concrete Context-Free Grammars, Derivation Trees, and Pump Trees -/

/-- A grammar symbol is either a terminal in `Fin k` or a nonterminal in `V`. -/
inductive GrammarSymbol (k : ℕ) (V : Type) where
  -- A terminal symbol.
  | term : Fin k → GrammarSymbol k V
  -- A nonterminal symbol.
  | nonterm : V → GrammarSymbol k V
  deriving DecidableEq, Repr

/-- A single context-free production rule `lhs → rhs`. -/
structure CFGProd (k : ℕ) (V : Type) where
  -- Left-hand-side nonterminal.
  lhs : V
  -- Right-hand-side list of grammar symbols.
  rhs : List (GrammarSymbol k V)
  deriving DecidableEq, Repr

/-- A concrete context-free grammar over terminal alphabet `Fin k` and nonterminal type `V`. -/
structure ParikhCFG (k : ℕ) (V : Type) where
  -- The designated start nonterminal.
  start : V
  -- The finite list of production rules.
  prods : List (CFGProd k V)

mutual
  /-- An inductive derivation (parse) tree for grammar `G` rooted at nonterminal `A`. -/
  inductive ParseTree {k : ℕ} {V : Type} (G : ParikhCFG k V) : V → Type
    -- Expand nonterminal `A` via a rule `A → rhs ∈ G.prods` and a child forest for `rhs`.
    | node {A : V} {rhs : List (GrammarSymbol k V)}
        (hrule : CFGProd.mk A rhs ∈ G.prods)
        (children : ParseForest G rhs) : ParseTree G A

  /-- A forest of parse trees matching a production right-hand side `rhs`. -/
  inductive ParseForest {k : ℕ} {V : Type} (G : ParikhCFG k V) :
      List (GrammarSymbol k V) → Type
    -- Empty forest for the empty right-hand side `[]`.
    | nil : ParseForest G []
    -- A terminal leaf `a` followed by the remaining forest.
    | consTerm {a : Fin k} {rest : List (GrammarSymbol k V)}
        (tl : ParseForest G rest) : ParseForest G (GrammarSymbol.term a :: rest)
    -- A nonterminal subtree rooted at `B` followed by the remaining forest.
    | consNonterm {B : V} {rest : List (GrammarSymbol k V)}
        (hd : ParseTree G B) (tl : ParseForest G rest) :
        ParseForest G (GrammarSymbol.nonterm B :: rest)
end

mutual
  /-- The terminal yield word of a parse tree. -/
  def ParseTree.yield {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V} :
      ParseTree G A → List (Fin k)
    | .node _ ch => ch.yield

  /-- The terminal yield word of a parse forest. -/
  def ParseForest.yield {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} : ParseForest G rhs → List (Fin k)
    | .nil => []
    | .consTerm (a := a) tl => a :: tl.yield
    | .consNonterm hd tl => hd.yield ++ tl.yield
end

mutual
  /-- The nonterminal height of a parse tree (longest root-to-leaf chain of nonterminal nodes). -/
  def ParseTree.height {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V} :
      ParseTree G A → ℕ
    | .node _ ch => ch.height + 1

  /-- The maximum height of subtrees in a parse forest (`0` if there are no nonterminal children). -/
  def ParseForest.height {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} : ParseForest G rhs → ℕ
    | .nil => 0
    | .consTerm tl => tl.height
    | .consNonterm hd tl => max hd.height tl.height
end

/-- Every parse tree has height at least `1`. -/
theorem ParseTree.height_pos {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (t : ParseTree G A) : 1 ≤ t.height := by
  cases t with
  | node _ ch => simp [ParseTree.height]

mutual
  /-- The total number of nonterminal expansion nodes in a parse tree. -/
  def ParseTree.size {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V} :
      ParseTree G A → ℕ
    | .node _ ch => ch.size + 1

  /-- The total number of nonterminal expansion nodes in a parse forest. -/
  def ParseForest.size {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} : ParseForest G rhs → ℕ
    | .nil => 0
    | .consTerm tl => tl.size
    | .consNonterm hd tl => hd.size + tl.size
end

/-- Every parse tree has size at least `1`. -/
theorem ParseTree.size_pos {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (t : ParseTree G A) : 1 ≤ t.size := by
  cases t with
  | node _ ch => simp [ParseTree.size]

mutual
  /-- The finite set of all nonterminal symbols occurring in a parse tree (including its root). -/
  def ParseTree.interiorNTs {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {A : V} :
      ParseTree G A → Finset V
    | .node _ ch => insert A ch.interiorNTs

  /-- The finite set of all nonterminal symbols occurring in a parse forest. -/
  def ParseForest.interiorNTs {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} : ParseForest G rhs → Finset V
    | .nil => ∅
    | .consTerm tl => tl.interiorNTs
    | .consNonterm hd tl => hd.interiorNTs ∪ tl.interiorNTs
end

/-- The root nonterminal always belongs to `t.interiorNTs`. -/
theorem ParseTree.root_mem_interiorNTs {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {A : V} (t : ParseTree G A) : A ∈ t.interiorNTs := by
  cases t with
  | node _ ch => exact Finset.mem_insert_self A ch.interiorNTs

/-- The language generated by a context-free grammar `G`: yields of all `G.start` parse trees. -/
def cfgLanguage {k : ℕ} {V : Type} (G : ParikhCFG k V) : Set (List (Fin k)) :=
  { w | ∃ t : ParseTree G G.start, t.yield = w }

/-- The Parikh image of a context-free grammar `G`: Parikh vectors of all words in `cfgLanguage G`. -/
def parikhImage {k : ℕ} {V : Type} (G : ParikhCFG k V) : Set (ParikhVec k) :=
  { v | ∃ w ∈ cfgLanguage G, parikhVec w = v }

/-- Characterization of `parikhImage G` directly via parse trees. -/
theorem mem_parikhImage_iff {k : ℕ} {V : Type} {G : ParikhCFG k V} {v : ParikhVec k} :
    v ∈ parikhImage G ↔ ∃ t : ParseTree G G.start, parikhVec t.yield = v := by
  constructor
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.yield, ⟨t, rfl⟩, rfl⟩

/-- The Parikh image of an arbitrary language `L : Set (List (Fin k))`. -/
def langParikhImage {k : ℕ} (L : Set (List (Fin k))) : Set (ParikhVec k) :=
  parikhVec '' L

/-- `parikhImage G` coincides with `langParikhImage (cfgLanguage G)`. -/
theorem parikhImage_eq_langParikhImage {k : ℕ} {V : Type} (G : ParikhCFG k V) :
    parikhImage G = langParikhImage (cfgLanguage G) := rfl

/-! ### One-Hole Tree Contexts and Pump Trees -/

mutual
  /-- A derivation context taking a hole subtree rooted at `B` to a parse tree rooted at `A`
  (mirroring the function direction `ParseTree G B → ParseTree G A`). -/
  inductive TreeCtx {k : ℕ} {V : Type} (G : ParikhCFG k V) (B : V) : V → Type
    -- The empty context consisting solely of a hole of type `B`.
    | hole : TreeCtx G B B
    -- A nonterminal node `A → rhs` whose single hole of type `B` lies in `children`.
    | node {A : V} {rhs : List (GrammarSymbol k V)}
        (hrule : CFGProd.mk A rhs ∈ G.prods)
        (children : ForestCtx G B rhs) : TreeCtx G B A

  /-- A forest context matching `rhs` with a single hole of type `B` in one nonterminal child. -/
  inductive ForestCtx {k : ℕ} {V : Type} (G : ParikhCFG k V) (B : V) :
      List (GrammarSymbol k V) → Type
    -- A terminal leaf followed by a forest context.
    | consTerm {a : Fin k} {rest : List (GrammarSymbol k V)}
        (tl : ForestCtx G B rest) : ForestCtx G B (GrammarSymbol.term a :: rest)
    -- The hole lies inside the first nonterminal child `hd`; the tail `tl` is complete.
    | consHere {A : V} {rest : List (GrammarSymbol k V)}
        (hd : TreeCtx G B A) (tl : ParseForest G rest) :
        ForestCtx G B (GrammarSymbol.nonterm A :: rest)
    -- The first nonterminal child `hd` is complete; the hole lies inside the tail `tl`.
    | consThere {A : V} {rest : List (GrammarSymbol k V)}
        (hd : ParseTree G A) (tl : ForestCtx G B rest) :
        ForestCtx G B (GrammarSymbol.nonterm A :: rest)
end

mutual
  /-- Plug a parse tree `t : ParseTree G B` into the hole of `c : TreeCtx G B A`. -/
  def TreeCtx.plug {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V} :
      TreeCtx G B A → ParseTree G B → ParseTree G A
    | .hole, t => t
    | .node hrule ch, t => .node hrule (ch.plug t)

  /-- Plug a parse tree `t : ParseTree G B` into the hole of `fc : ForestCtx G B rhs`. -/
  def ForestCtx.plug {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} :
      ForestCtx G B rhs → ParseTree G B → ParseForest G rhs
    | .consTerm tl, t => .consTerm (tl.plug t)
    | .consHere hd tl, t => .consNonterm (hd.plug t) tl
    | .consThere hd tl, t => .consNonterm hd (tl.plug t)
end

mutual
  /-- Compose outer context `c₁ : TreeCtx G B A` with inner context `c₂ : TreeCtx G C B`. -/
  def TreeCtx.comp {k : ℕ} {V : Type} {G : ParikhCFG k V} {A B C : V} :
      TreeCtx G B A → TreeCtx G C B → TreeCtx G C A
    | .hole, c₂ => c₂
    | .node hrule ch, c₂ => .node hrule (ch.comp c₂)

  /-- Compose a forest context with a tree context at its hole. -/
  def ForestCtx.comp {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B C : V} {rhs : List (GrammarSymbol k V)} :
      ForestCtx G B rhs → TreeCtx G C B → ForestCtx G C rhs
    | .consTerm tl, c₂ => .consTerm (tl.comp c₂)
    | .consHere hd tl, c₂ => .consHere (hd.comp c₂) tl
    | .consThere hd tl, c₂ => .consThere hd (tl.comp c₂)
end

mutual
  /-- Plugging into a composed context equals nested plugging. -/
  theorem TreeCtx.plug_comp {k : ℕ} {V : Type} {G : ParikhCFG k V} {A B C : V}
      (c₁ : TreeCtx G B A) (c₂ : TreeCtx G C B) (t : ParseTree G C) :
      (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
    cases c₁ with
    | hole => rfl
    | node hrule ch =>
        simp only [TreeCtx.comp, TreeCtx.plug]
        rw [ForestCtx.plug_comp]

  /-- Forest-context analogue of `TreeCtx.plug_comp`. -/
  theorem ForestCtx.plug_comp {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B C : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (c₂ : TreeCtx G C B) (t : ParseTree G C) :
      (fc.comp c₂).plug t = fc.plug (c₂.plug t) := by
    cases fc with
    | consTerm tl =>
        simp only [ForestCtx.comp, ForestCtx.plug]
        rw [ForestCtx.plug_comp]
    | consHere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.plug]
        rw [TreeCtx.plug_comp]
    | consThere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.plug]
        rw [ForestCtx.plug_comp]
end

mutual
  /-- Terminals appearing to the left of the hole in a tree context. -/
  def TreeCtx.yieldLeft {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V} :
      TreeCtx G B A → List (Fin k)
    | .hole => []
    | .node _ ch => ch.yieldLeft

  /-- Terminals appearing to the left of the hole in a forest context. -/
  def ForestCtx.yieldLeft {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} : ForestCtx G B rhs → List (Fin k)
    | .consTerm (a := a) tl => a :: tl.yieldLeft
    | .consHere hd _ => hd.yieldLeft
    | .consThere hd tl => hd.yield ++ tl.yieldLeft
end

mutual
  /-- Terminals appearing to the right of the hole in a tree context. -/
  def TreeCtx.yieldRight {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V} :
      TreeCtx G B A → List (Fin k)
    | .hole => []
    | .node _ ch => ch.yieldRight

  /-- Terminals appearing to the right of the hole in a forest context. -/
  def ForestCtx.yieldRight {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} : ForestCtx G B rhs → List (Fin k)
    | .consTerm tl => tl.yieldRight
    | .consHere hd tl => hd.yieldRight ++ tl.yield
    | .consThere _ tl => tl.yieldRight
end

mutual
  /-- Plugging `t` into `c` splices `t.yield` between `c.yieldLeft` and `c.yieldRight`. -/
  theorem TreeCtx.yield_plug {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
      (c : TreeCtx G B A) (t : ParseTree G B) :
      (c.plug t).yield = c.yieldLeft ++ t.yield ++ c.yieldRight := by
    cases c with
    | hole => simp [TreeCtx.plug, TreeCtx.yieldLeft, TreeCtx.yieldRight]
    | node _ ch => exact ForestCtx.yield_plug ch t

  /-- Forest-context analogue of `TreeCtx.yield_plug`. -/
  theorem ForestCtx.yield_plug {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (t : ParseTree G B) :
      (fc.plug t).yield = fc.yieldLeft ++ t.yield ++ fc.yieldRight := by
    cases fc with
    | consTerm tl =>
        simp only [ForestCtx.plug, ParseForest.yield, ForestCtx.yieldLeft, ForestCtx.yieldRight,
          List.cons_append]
        rw [ForestCtx.yield_plug]
    | consHere hd tl =>
        simp only [ForestCtx.plug, ParseForest.yield, ForestCtx.yieldLeft, ForestCtx.yieldRight]
        rw [TreeCtx.yield_plug, List.append_assoc]
    | consThere hd tl =>
        simp only [ForestCtx.plug, ParseForest.yield, ForestCtx.yieldLeft, ForestCtx.yieldRight]
        rw [ForestCtx.yield_plug]
        simp [List.append_assoc]
end

/-- The Parikh vector contributed by a tree context `c` (excluding whatever is plugged in). -/
def TreeCtx.parikhVec {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) : ParikhVec k :=
  PNP.Parikh66CFGSemilinearCore.parikhVec c.yieldLeft +
    PNP.Parikh66CFGSemilinearCore.parikhVec c.yieldRight

/-- Exact Parikh-vector additivity for context plugging. -/
theorem parikhVec_plug {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) (t : ParseTree G B) :
    parikhVec (c.plug t).yield = c.parikhVec + parikhVec t.yield := by
  rw [TreeCtx.yield_plug, parikhVec_append, parikhVec_append, TreeCtx.parikhVec]
  abel

mutual
  /-- Left yield of a composed context is the concatenation of left yields. -/
  theorem TreeCtx.yieldLeft_comp {k : ℕ} {V : Type} {G : ParikhCFG k V} {A B C : V}
      (c₁ : TreeCtx G B A) (c₂ : TreeCtx G C B) :
      (c₁.comp c₂).yieldLeft = c₁.yieldLeft ++ c₂.yieldLeft := by
    cases c₁ with
    | hole => simp [TreeCtx.comp, TreeCtx.yieldLeft]
    | node _ ch => exact ForestCtx.yieldLeft_comp ch c₂

  /-- Forest-context analogue of `TreeCtx.yieldLeft_comp`. -/
  theorem ForestCtx.yieldLeft_comp {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B C : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (c₂ : TreeCtx G C B) :
      (fc.comp c₂).yieldLeft = fc.yieldLeft ++ c₂.yieldLeft := by
    cases fc with
    | consTerm tl =>
        simp only [ForestCtx.comp, ForestCtx.yieldLeft, List.cons_append]
        rw [ForestCtx.yieldLeft_comp]
    | consHere hd _ =>
        simp only [ForestCtx.comp, ForestCtx.yieldLeft]
        exact TreeCtx.yieldLeft_comp hd c₂
    | consThere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.yieldLeft, List.append_assoc]
        rw [ForestCtx.yieldLeft_comp]
end

mutual
  /-- Right yield of a composed context is the reversed concatenation of right yields. -/
  theorem TreeCtx.yieldRight_comp {k : ℕ} {V : Type} {G : ParikhCFG k V} {A B C : V}
      (c₁ : TreeCtx G B A) (c₂ : TreeCtx G C B) :
      (c₁.comp c₂).yieldRight = c₂.yieldRight ++ c₁.yieldRight := by
    cases c₁ with
    | hole => simp [TreeCtx.comp, TreeCtx.yieldRight]
    | node _ ch => exact ForestCtx.yieldRight_comp ch c₂

  /-- Forest-context analogue of `TreeCtx.yieldRight_comp`. -/
  theorem ForestCtx.yieldRight_comp {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B C : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (c₂ : TreeCtx G C B) :
      (fc.comp c₂).yieldRight = c₂.yieldRight ++ fc.yieldRight := by
    cases fc with
    | consTerm tl =>
        simp only [ForestCtx.comp, ForestCtx.yieldRight]
        exact ForestCtx.yieldRight_comp tl c₂
    | consHere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.yieldRight]
        rw [TreeCtx.yieldRight_comp, List.append_assoc]
    | consThere _ tl =>
        simp only [ForestCtx.comp, ForestCtx.yieldRight]
        exact ForestCtx.yieldRight_comp tl c₂
end

/-- Parikh vector of a composed context is the sum of the component Parikh vectors. -/
theorem TreeCtx.parikhVec_comp {k : ℕ} {V : Type} {G : ParikhCFG k V} {A B C : V}
    (c₁ : TreeCtx G B A) (c₂ : TreeCtx G C B) :
    (c₁.comp c₂).parikhVec = c₁.parikhVec + c₂.parikhVec := by
  simp only [TreeCtx.parikhVec, TreeCtx.yieldLeft_comp, TreeCtx.yieldRight_comp, parikhVec_append]
  abel

mutual
  /-- Total number of nonterminal expansion nodes in a tree context (excluding the hole). -/
  def TreeCtx.size {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V} : TreeCtx G B A → ℕ
    | .hole => 0
    | .node _ ch => ch.size + 1

  /-- Total number of nonterminal expansion nodes in a forest context. -/
  def ForestCtx.size {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} : ForestCtx G B rhs → ℕ
    | .consTerm tl => tl.size
    | .consHere hd tl => hd.size + tl.size
    | .consThere hd tl => hd.size + tl.size
end

mutual
  /-- Size of a plugged tree equals the sum of context size and subtree size. -/
  theorem TreeCtx.size_plug {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
      (c : TreeCtx G B A) (t : ParseTree G B) :
      (c.plug t).size = c.size + t.size := by
    cases c with
    | hole => simp [TreeCtx.plug, TreeCtx.size]
    | node _ ch =>
        simp only [TreeCtx.plug, ParseTree.size, TreeCtx.size]
        rw [ForestCtx.size_plug]
        omega

  /-- Forest-context analogue of `TreeCtx.size_plug`. -/
  theorem ForestCtx.size_plug {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (t : ParseTree G B) :
      (fc.plug t).size = fc.size + t.size := by
    cases fc with
    | consTerm tl => exact ForestCtx.size_plug tl t
    | consHere hd tl =>
        simp only [ForestCtx.plug, ParseForest.size, ForestCtx.size]
        rw [TreeCtx.size_plug]
        omega
    | consThere hd tl =>
        simp only [ForestCtx.plug, ParseForest.size, ForestCtx.size]
        rw [ForestCtx.size_plug]
        omega
end

mutual
  /-- Size of a composed context is the sum of component sizes. -/
  theorem TreeCtx.size_comp {k : ℕ} {V : Type} {G : ParikhCFG k V} {A B C : V}
      (c₁ : TreeCtx G B A) (c₂ : TreeCtx G C B) :
      (c₁.comp c₂).size = c₁.size + c₂.size := by
    cases c₁ with
    | hole => simp [TreeCtx.comp, TreeCtx.size]
    | node _ ch =>
        simp only [TreeCtx.comp, TreeCtx.size]
        rw [ForestCtx.size_comp]
        omega

  /-- Forest-context analogue of `TreeCtx.size_comp`. -/
  theorem ForestCtx.size_comp {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B C : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (c₂ : TreeCtx G C B) :
      (fc.comp c₂).size = fc.size + c₂.size := by
    cases fc with
    | consTerm tl => exact ForestCtx.size_comp tl c₂
    | consHere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.size]
        rw [TreeCtx.size_comp]
        omega
    | consThere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.size]
        rw [ForestCtx.size_comp]
        omega
end

mutual
  /-- Height of a tree context (counting the hole as height `0`). -/
  def TreeCtx.height {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V} : TreeCtx G B A → ℕ
    | .hole => 0
    | .node _ ch => ch.height + 1

  /-- Height of a forest context. -/
  def ForestCtx.height {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} : ForestCtx G B rhs → ℕ
    | .consTerm tl => tl.height
    | .consHere hd tl => max hd.height tl.height
    | .consThere hd tl => max hd.height tl.height
end

mutual
  /-- Depth of the hole in a tree context (number of nonterminal nodes strictly above the hole). -/
  def TreeCtx.holeDepth {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V} : TreeCtx G B A → ℕ
    | .hole => 0
    | .node _ ch => ch.holeDepth + 1

  /-- Depth of the hole in a forest context. -/
  def ForestCtx.holeDepth {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} : ForestCtx G B rhs → ℕ
    | .consTerm tl => tl.holeDepth
    | .consHere hd _ => hd.holeDepth
    | .consThere _ tl => tl.holeDepth
end

mutual
  /-- The hole depth of a tree context never exceeds its size. -/
  theorem TreeCtx.holeDepth_le_size {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
      (c : TreeCtx G B A) : c.holeDepth ≤ c.size := by
    cases c with
    | hole => simp [TreeCtx.holeDepth, TreeCtx.size]
    | node _ ch =>
        simp only [TreeCtx.holeDepth, TreeCtx.size]
        have := ForestCtx.holeDepth_le_size ch
        omega

  /-- Forest-context analogue of `TreeCtx.holeDepth_le_size`. -/
  theorem ForestCtx.holeDepth_le_size {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} (fc : ForestCtx G B rhs) :
      fc.holeDepth ≤ fc.size := by
    cases fc with
    | consTerm tl => exact ForestCtx.holeDepth_le_size tl
    | consHere hd tl =>
        simp only [ForestCtx.holeDepth, ForestCtx.size]
        have := TreeCtx.holeDepth_le_size hd
        omega
    | consThere hd tl =>
        simp only [ForestCtx.holeDepth, ForestCtx.size]
        have := ForestCtx.holeDepth_le_size tl
        omega
end

/-- A tree context has positive size if and only if its hole depth is positive. -/
theorem TreeCtx.size_pos_iff_holeDepth_pos {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) : 0 < c.size ↔ 0 < c.holeDepth := by
  cases c with
  | hole => simp [TreeCtx.size, TreeCtx.holeDepth]
  | node _ ch => simp [TreeCtx.size, TreeCtx.holeDepth]

mutual
  /-- Hole depth of a composed context is the sum of component hole depths. -/
  theorem TreeCtx.holeDepth_comp {k : ℕ} {V : Type} {G : ParikhCFG k V} {A B C : V}
      (c₁ : TreeCtx G B A) (c₂ : TreeCtx G C B) :
      (c₁.comp c₂).holeDepth = c₁.holeDepth + c₂.holeDepth := by
    cases c₁ with
    | hole => simp [TreeCtx.comp, TreeCtx.holeDepth]
    | node _ ch =>
        simp only [TreeCtx.comp, TreeCtx.holeDepth]
        rw [ForestCtx.holeDepth_comp]
        omega

  /-- Forest-context analogue of `TreeCtx.holeDepth_comp`. -/
  theorem ForestCtx.holeDepth_comp {k : ℕ} {V : Type} {G : ParikhCFG k V}
      {B C : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (c₂ : TreeCtx G C B) :
      (fc.comp c₂).holeDepth = fc.holeDepth + c₂.holeDepth := by
    cases fc with
    | consTerm tl => exact ForestCtx.holeDepth_comp tl c₂
    | consHere hd _ => exact TreeCtx.holeDepth_comp hd c₂
    | consThere _ tl => exact ForestCtx.holeDepth_comp tl c₂
end

mutual
  /-- Set of nonterminals appearing in a tree context (including the hole label). -/
  def TreeCtx.interiorNTs {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {B A : V} :
      TreeCtx G B A → Finset V
    | .hole => {B}
    | .node _ ch => insert A ch.interiorNTs

  /-- Set of nonterminals appearing in a forest context. -/
  def ForestCtx.interiorNTs {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V}
      {B : V} {rhs : List (GrammarSymbol k V)} : ForestCtx G B rhs → Finset V
    | .consTerm tl => tl.interiorNTs
    | .consHere hd tl => hd.interiorNTs ∪ tl.interiorNTs
    | .consThere hd tl => hd.interiorNTs ∪ tl.interiorNTs
end

/-- The root nonterminal always belongs to `c.interiorNTs`. -/
theorem TreeCtx.root_mem_interiorNTs {k : ℕ} {V : Type} [DecidableEq V]
    {G : ParikhCFG k V} {B A : V} (c : TreeCtx G B A) : A ∈ c.interiorNTs := by
  cases c with
  | hole => simp [TreeCtx.interiorNTs]
  | node _ _ => simp [TreeCtx.interiorNTs]

mutual
  /-- The hole nonterminal `B` always belongs to `c.interiorNTs`. -/
  theorem TreeCtx.hole_mem_interiorNTs {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B A : V} (c : TreeCtx G B A) : B ∈ c.interiorNTs := by
    cases c with
    | hole => simp [TreeCtx.interiorNTs]
    | node _ ch =>
        exact Finset.mem_insert_of_mem (ForestCtx.hole_mem_interiorNTs ch)

  /-- Forest-context analogue of `TreeCtx.hole_mem_interiorNTs`. -/
  theorem ForestCtx.hole_mem_interiorNTs {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) : B ∈ fc.interiorNTs := by
    cases fc with
    | consTerm tl => exact ForestCtx.hole_mem_interiorNTs tl
    | consHere hd _ =>
        exact Finset.mem_union_left _ (TreeCtx.hole_mem_interiorNTs hd)
    | consThere _ tl =>
        exact Finset.mem_union_right _ (ForestCtx.hole_mem_interiorNTs tl)
end

mutual
  /-- Plugging `t` into `c` takes the exact union of their interior nonterminal sets. -/
  theorem TreeCtx.interiorNTs_plug {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B A : V} (c : TreeCtx G B A) (t : ParseTree G B) :
      (c.plug t).interiorNTs = c.interiorNTs ∪ t.interiorNTs := by
    cases c with
    | hole =>
        simp only [TreeCtx.plug, TreeCtx.interiorNTs]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hx; exact Or.inr hx
        · rintro (rfl | hx)
          · exact t.root_mem_interiorNTs
          · exact hx
    | node _ ch =>
        simp only [TreeCtx.plug, ParseTree.interiorNTs, TreeCtx.interiorNTs]
        rw [ForestCtx.interiorNTs_plug, Finset.insert_union]

  /-- Forest-context analogue of `TreeCtx.interiorNTs_plug`. -/
  theorem ForestCtx.interiorNTs_plug {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (t : ParseTree G B) :
      (fc.plug t).interiorNTs = fc.interiorNTs ∪ t.interiorNTs := by
    cases fc with
    | consTerm tl => exact ForestCtx.interiorNTs_plug tl t
    | consHere hd tl =>
        simp only [ForestCtx.plug, ParseForest.interiorNTs, ForestCtx.interiorNTs]
        rw [TreeCtx.interiorNTs_plug]
        ext x; simp [or_comm]
    | consThere hd tl =>
        simp only [ForestCtx.plug, ParseForest.interiorNTs, ForestCtx.interiorNTs]
        rw [ForestCtx.interiorNTs_plug]
        ext x; simp [or_comm]
end

mutual
  /-- Interior nonterminals of a composed context equal the union of component interior sets. -/
  theorem TreeCtx.interiorNTs_comp {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {A B C : V} (c₁ : TreeCtx G B A) (c₂ : TreeCtx G C B) :
      (c₁.comp c₂).interiorNTs = c₁.interiorNTs ∪ c₂.interiorNTs := by
    cases c₁ with
    | hole =>
        simp only [TreeCtx.comp, TreeCtx.interiorNTs]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hx; exact Or.inr hx
        · rintro (rfl | hx)
          · exact c₂.root_mem_interiorNTs
          · exact hx
    | node _ ch =>
        simp only [TreeCtx.comp, TreeCtx.interiorNTs]
        rw [ForestCtx.interiorNTs_comp, Finset.insert_union]

  /-- Forest-context analogue of `TreeCtx.interiorNTs_comp`. -/
  theorem ForestCtx.interiorNTs_comp {k : ℕ} {V : Type} [DecidableEq V]
      {G : ParikhCFG k V} {B C : V} {rhs : List (GrammarSymbol k V)}
      (fc : ForestCtx G B rhs) (c₂ : TreeCtx G C B) :
      (fc.comp c₂).interiorNTs = fc.interiorNTs ∪ c₂.interiorNTs := by
    cases fc with
    | consTerm tl => exact ForestCtx.interiorNTs_comp tl c₂
    | consHere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.interiorNTs]
        rw [TreeCtx.interiorNTs_comp]
        ext x; simp [or_comm, or_left_comm]
    | consThere hd tl =>
        simp only [ForestCtx.comp, ForestCtx.interiorNTs]
        rw [ForestCtx.interiorNTs_comp]
        ext x; simp [or_left_comm]
end

/-- A proper pump tree rooted at `A` with one hole of type `A` and at least one expansion node. -/
structure PumpTree {k : ℕ} {V : Type} (G : ParikhCFG k V) (A : V) where
  -- The underlying one-hole tree context from `A` to `A`.
  ctx : TreeCtx G A A
  -- Witness that the pump tree contains at least one nonterminal expansion node.
  nonempty : 0 < ctx.size

/-- The Parikh vector contributed by one application of a pump tree. -/
def PumpTree.parikhVec {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) : ParikhVec k :=
  p.ctx.parikhVec

/-- The number of nonterminal expansion nodes in a pump tree. -/
def PumpTree.size {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) : ℕ :=
  p.ctx.size

/-- The height of a pump tree. -/
def PumpTree.height {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) : ℕ :=
  p.ctx.height

/-- The hole depth of a pump tree. -/
def PumpTree.holeDepth {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) : ℕ :=
  p.ctx.holeDepth

/-- The interior nonterminal set of a pump tree. -/
def PumpTree.interiorNTs {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) : Finset V :=
  p.ctx.interiorNTs

/-- Iteratively plug a pump tree `p` `n` times around a subtree `t : ParseTree G A`. -/
def PumpTree.iterPlug {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) : ℕ → ParseTree G A → ParseTree G A
  | 0, t => t
  | n + 1, t => p.ctx.plug (p.iterPlug n t)

/-- The Parikh vector of `p.iterPlug n t` adds `n • p.parikhVec` to `parikhVec t.yield`. -/
theorem PumpTree.parikhVec_iterPlug {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) (n : ℕ) (t : ParseTree G A) :
    PNP.Parikh66CFGSemilinearCore.parikhVec (p.iterPlug n t).yield =
      n • p.parikhVec + PNP.Parikh66CFGSemilinearCore.parikhVec t.yield := by
  induction n with
  | zero => simp [PumpTree.iterPlug]
  | succ n ih =>
      simp only [PumpTree.iterPlug]
      rw [parikhVec_plug, ih, PumpTree.parikhVec, succ_nsmul']
      abel

/-- Exact yield of `p.iterPlug n t`: left yields repeated `n` times, `t.yield`, right yields `n`
times. -/
theorem PumpTree.yield_iterPlug {k : ℕ} {V : Type} {G : ParikhCFG k V} {A : V}
    (p : PumpTree G A) (n : ℕ) (t : ParseTree G A) :
    (p.iterPlug n t).yield =
      (List.replicate n p.ctx.yieldLeft).flatten ++ t.yield ++
        (List.replicate n p.ctx.yieldRight).flatten := by
  induction n with
  | zero => simp [PumpTree.iterPlug]
  | succ n ih =>
      simp only [PumpTree.iterPlug]
      rw [TreeCtx.yield_plug, ih, List.replicate_succ, List.flatten_cons, List.replicate_succ']
      simp [List.append_assoc]

/-! ### Explicit Tree Grafting and Un-Grafting (Excision) -/

/-- Context-indexed excision of a pump: given outer context `c` and inner subtree `sub`,
discard the pump between them to obtain `c.plug sub`. -/
def excisePump {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) (sub : ParseTree G B) : ParseTree G A :=
  c.plug sub

/-- Context-indexed grafting of a pump `p` at hole position `c` around `sub`. -/
def graftAt {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) (p : PumpTree G B) (sub : ParseTree G B) : ParseTree G A :=
  c.plug (p.ctx.plug sub)

/-- Grafting at context `c` adds `p.parikhVec` to the excised tree's Parikh vector. -/
theorem parikhVec_graftAt {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) (p : PumpTree G B) (sub : ParseTree G B) :
    parikhVec (graftAt c p sub).yield = parikhVec (excisePump c sub).yield + p.parikhVec := by
  simp only [graftAt, excisePump, parikhVec_plug, PumpTree.parikhVec]
  abel

/-- Grafting at context `c` increases tree size by `p.size`. -/
theorem size_graftAt {k : ℕ} {V : Type} {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) (p : PumpTree G B) (sub : ParseTree G B) :
    (graftAt c p sub).size = (excisePump c sub).size + p.size := by
  simp only [graftAt, excisePump, TreeCtx.size_plug, PumpTree.size]
  omega

/-- Grafting at context `c` takes the union of interior nonterminals. -/
theorem interiorNTs_graftAt {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {B A : V}
    (c : TreeCtx G B A) (p : PumpTree G B) (sub : ParseTree G B) :
    (graftAt c p sub).interiorNTs = (excisePump c sub).interiorNTs ∪ p.interiorNTs := by
  simp only [graftAt, excisePump, TreeCtx.interiorNTs_plug, PumpTree.interiorNTs]
  ext x; simp [or_comm]

mutual
  /-- Computable grafting of a pump tree `p : PumpTree G B` at the first occurrence of `B`
  inside `t : ParseTree G A` (returning `t` unchanged when `B ∉ t.interiorNTs`). -/
  def graftPump {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {A B : V}
      (t : ParseTree G A) (p : PumpTree G B) : ParseTree G A :=
    match t with
    | .node hrule ch =>
        if h : A = B then
          h ▸ p.ctx.plug (h ▸ (.node hrule ch))
        else
          .node hrule (graftPumpForest ch p)

  /-- Forest helper for `graftPump`: grafts `p` into the first nonterminal child whose
  `interiorNTs` contains `B`. -/
  def graftPumpForest {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} {B : V}
      (f : ParseForest G rhs) (p : PumpTree G B) : ParseForest G rhs :=
    match f with
    | .nil => .nil
    | .consTerm tl => .consTerm (graftPumpForest tl p)
    | .consNonterm hd tl =>
        if B ∈ hd.interiorNTs then
          .consNonterm (graftPump hd p) tl
        else
          .consNonterm hd (graftPumpForest tl p)
end

mutual
  /-- Exact Parikh-vector additivity of `graftPump` whenever `B ∈ t.interiorNTs`. -/
  theorem parikhVec_graftPump {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {A B : V}
      (t : ParseTree G A) (p : PumpTree G B) (hB : B ∈ t.interiorNTs) :
      parikhVec (graftPump t p).yield = parikhVec t.yield + p.parikhVec := by
    cases t with
    | node hrule ch =>
        by_cases h : A = B
        · subst h
          simp only [graftPump, dite_true]
          rw [parikhVec_plug, PumpTree.parikhVec, add_comm]
        · simp only [graftPump, h, ↓reduceDIte, ParseTree.yield]
          have hch : B ∈ ch.interiorNTs := by
            simp only [ParseTree.interiorNTs, Finset.mem_insert] at hB
            rcases hB with rfl | hch
            · exact absurd rfl h
            · exact hch
          exact parikhVec_graftPumpForest ch p hch

  /-- Forest helper for `parikhVec_graftPump`. -/
  theorem parikhVec_graftPumpForest {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} {B : V}
      (f : ParseForest G rhs) (p : PumpTree G B) (hB : B ∈ f.interiorNTs) :
      parikhVec (graftPumpForest f p).yield = parikhVec f.yield + p.parikhVec := by
    cases f with
    | nil => simp [ParseForest.interiorNTs] at hB
    | consTerm tl =>
        simp only [graftPumpForest, ParseForest.yield, parikhVec_cons]
        rw [parikhVec_graftPumpForest tl p hB, add_assoc]
    | consNonterm hd tl =>
        by_cases hhd : B ∈ hd.interiorNTs
        · simp only [graftPumpForest, hhd, ↓reduceIte, ParseForest.yield, parikhVec_append]
          rw [parikhVec_graftPump hd p hhd]
          abel
        · have htl : B ∈ tl.interiorNTs := by
            simp only [ParseForest.interiorNTs, Finset.mem_union] at hB
            exact hB.resolve_left hhd
          simp only [graftPumpForest, hhd, ↓reduceIte, ParseForest.yield, parikhVec_append]
          rw [parikhVec_graftPumpForest tl p htl, add_assoc]
end

mutual
  /-- Exact interior-nonterminal union law for `graftPump` whenever `B ∈ t.interiorNTs`. -/
  theorem interiorNTs_graftPump {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {A B : V}
      (t : ParseTree G A) (p : PumpTree G B) (hB : B ∈ t.interiorNTs) :
      (graftPump t p).interiorNTs = t.interiorNTs ∪ p.interiorNTs := by
    cases t with
    | node hrule ch =>
        by_cases h : A = B
        · subst h
          simp only [graftPump, dite_true]
          rw [TreeCtx.interiorNTs_plug, PumpTree.interiorNTs, Finset.union_comm]
        · simp only [graftPump, h, ↓reduceDIte, ParseTree.interiorNTs]
          have hch : B ∈ ch.interiorNTs := by
            simp only [ParseTree.interiorNTs, Finset.mem_insert] at hB
            exact hB.resolve_left (Ne.symm h)
          rw [interiorNTs_graftPumpForest ch p hch, Finset.insert_union]

  /-- Forest helper for `interiorNTs_graftPump`. -/
  theorem interiorNTs_graftPumpForest {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} {B : V}
      (f : ParseForest G rhs) (p : PumpTree G B) (hB : B ∈ f.interiorNTs) :
      (graftPumpForest f p).interiorNTs = f.interiorNTs ∪ p.interiorNTs := by
    cases f with
    | nil => simp [ParseForest.interiorNTs] at hB
    | consTerm tl =>
        simp only [graftPumpForest, ParseForest.interiorNTs]
        exact interiorNTs_graftPumpForest tl p hB
    | consNonterm hd tl =>
        by_cases hhd : B ∈ hd.interiorNTs
        · simp only [graftPumpForest, hhd, ↓reduceIte, ParseForest.interiorNTs]
          rw [interiorNTs_graftPump hd p hhd]
          ext x; simp [or_left_comm, or_comm]
        · have htl : B ∈ tl.interiorNTs := by
            simp only [ParseForest.interiorNTs, Finset.mem_union] at hB
            exact hB.resolve_left hhd
          simp only [graftPumpForest, hhd, ↓reduceIte, ParseForest.interiorNTs]
          rw [interiorNTs_graftPumpForest tl p htl, Finset.union_assoc]
end

mutual
  /-- Exact size additivity for `graftPump` whenever `B ∈ t.interiorNTs`. -/
  theorem size_graftPump {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V} {A B : V}
      (t : ParseTree G A) (p : PumpTree G B) (hB : B ∈ t.interiorNTs) :
      (graftPump t p).size = t.size + p.size := by
    cases t with
    | node hrule ch =>
        by_cases h : A = B
        · subst h
          simp only [graftPump, dite_true]
          rw [TreeCtx.size_plug, PumpTree.size, add_comm]
        · simp only [graftPump, h, ↓reduceDIte, ParseTree.size]
          have hch : B ∈ ch.interiorNTs := by
            simp only [ParseTree.interiorNTs, Finset.mem_insert] at hB
            exact hB.resolve_left (Ne.symm h)
          rw [size_graftPumpForest ch p hch]
          omega

  /-- Forest helper for `size_graftPump`. -/
  theorem size_graftPumpForest {k : ℕ} {V : Type} [DecidableEq V] {G : ParikhCFG k V}
      {rhs : List (GrammarSymbol k V)} {B : V}
      (f : ParseForest G rhs) (p : PumpTree G B) (hB : B ∈ f.interiorNTs) :
      (graftPumpForest f p).size = f.size + p.size := by
    cases f with
    | nil => simp [ParseForest.interiorNTs] at hB
    | consTerm tl =>
        simp only [graftPumpForest, ParseForest.size]
        exact size_graftPumpForest tl p hB
    | consNonterm hd tl =>
        by_cases hhd : B ∈ hd.interiorNTs
        · simp only [graftPumpForest, hhd, ↓reduceIte, ParseForest.size]
          rw [size_graftPump hd p hhd]
          omega
        · have htl : B ∈ tl.interiorNTs := by
            simp only [ParseForest.interiorNTs, Finset.mem_union] at hB
            exact hB.resolve_left hhd
          simp only [graftPumpForest, hhd, ↓reduceIte, ParseForest.size]
          rw [size_graftPumpForest tl p htl]
          omega
end

end PNP.Parikh66CFGSemilinearCore


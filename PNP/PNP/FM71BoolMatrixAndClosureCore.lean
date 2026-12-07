/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean Matrix Algebra, Transitive Closure, and Block Star Identity

This module develops the concrete algebra of finite Boolean matrices and directed graph
reachability underlying Michael J. Fischer and Albert R. Meyer, *"Boolean matrix multiplication
and transitive closure"*, *12th Annual Symposium on Switching and Automata Theory (SWAT 1971)*,
pp. 129–131 (`doi:10.1109/swat.1971.4`):

1. **Rectangular and Square Boolean Matrices (`BoolRect`, `BoolMat`):**
   Computable Boolean semiring operations `bmmZero`, `bmmId`, `bmmOr`, `bmmMul`, `bmmTranspose`,
   and entrywise order `bmmLe`, together with full associativity, distributivity, monotonicity,
   and transposition laws.
2. **Powers, Directed Walks, and Reflexive-Transitive Closure (`bmmPow`, `bmmStar`, `bmmPlus`):**
   - Exact equivalence between `bmmPow A k i j = true` and the existence of a length-`k`
     directed walk in the graph of `A` (`bmmPow_iff_exists_walk`).
   - Pigeonhole walk-shortening (`exists_short_walk_of_walk`): any directed walk in an `n`-vertex
     graph shortens to a walk of length `< n` (hence `≤ n - 1`).
   - Equivalence of the computable closure `bmmStar A = ⋁_{t ≤ n} A^t` with
     `Relation.ReflTransGen` (`bmmStar_iff_reflTransGen`), strict transitive closure
     `bmmPlus A = A ⊗ A*` with `Relation.TransGen` (`bmmPlus_iff_transGen`), Kleene fixpoint
     and induction laws (`bmmStar_fixpoint_left`, `bmmStar_induct_left`, `bmmStar_induct_right`),
     and the iterative-squaring identity `(I ∨ A)^k = ⋁_{t ≤ k} A^t` (`bmmPow_id_or_eq_sumUpTo`).
3. **Exact `2 × 2` Block Decomposition and Kleene / Fischer–Meyer Block Star Identity
   (`block2x2`, `split2x2`, `fm71_block_star_identity`):**
   Unconditional proof over all finite dimensions `m, k : ℕ` that for `M = [[A, B], [C, D]]`
   and `E = (D ∨ C ⊗ A* ⊗ B)*`:
   `M* = [[A* ∨ A* ⊗ B ⊗ E ⊗ C ⊗ A*, A* ⊗ B ⊗ E], [E ⊗ C ⊗ A*, E]]`.
4. **Boolean-to-Integer Ring Reduction (`bmm_via_int_matmul`, `bmm_via_nat_matmul`):**
   Exact equivalence `(A ⊗ B) i j = true ↔ 0 < intMatMul (matToInt A) (matToInt B) i j`,
   together with entry bounds `0 ≤ intMatMul (matToInt A) (matToInt B) i j ≤ p`, connecting
   Boolean matrix multiplication directly to any fast integer or ring matrix multiplication
   algorithm.
-/

namespace PNP.FM71

/-! ## Section 1: Rectangular and Square Boolean Matrices -/

/-- Concrete `m × n` Boolean matrix represented as a function `Fin m → Fin n → Bool`. -/
abbrev BoolRect (m n : ℕ) := Fin m → Fin n → Bool

/-- Concrete `n × n` square Boolean matrix. -/
abbrev BoolMat (n : ℕ) := BoolRect n n

/-- The `m × n` all-`false` Boolean matrix. -/
def bmmZero (m n : ℕ) : BoolRect m n := fun _ _ => false

/-- The `n × n` Boolean identity matrix. -/
def bmmId (n : ℕ) : BoolMat n := fun i j => decide (i = j)

/-- Entrywise Boolean disjunction (`A ∨ B`) of two `m × n` Boolean matrices. -/
def bmmOr {m n : ℕ} (A B : BoolRect m n) : BoolRect m n := fun i j => A i j || B i j

/-- Computable Boolean matrix product `(A ⊗ B) i j = ⋁_k (A i k ∧ B k j)`. -/
def bmmMul {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n) : BoolRect m n :=
  fun i j => (List.finRange p).any (fun k => A i k && B k j)

/-- Transpose of an `m × n` Boolean matrix. -/
def bmmTranspose {m n : ℕ} (A : BoolRect m n) : BoolRect n m := fun i j => A j i

/-- Entrywise implication order `A ≤ B` on `m × n` Boolean matrices. -/
def bmmLe {m n : ℕ} (A B : BoolRect m n) : Prop :=
  ∀ i j, A i j = true → B i j = true

/-- Characterization of `(A ⊗ B) i j = true` as an existential witness `k : Fin p`. -/
theorem bmmMul_iff {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n)
    (i : Fin m) (j : Fin n) :
    bmmMul A B i j = true ↔ ∃ k : Fin p, A i k = true ∧ B k j = true := by
  simp [bmmMul, List.any_eq_true, List.mem_finRange]

/-- Entrywise characterization of `bmmOr`. -/
@[simp] theorem bmmOr_apply {m n : ℕ} (A B : BoolRect m n) (i : Fin m) (j : Fin n) :
    bmmOr A B i j = (A i j || B i j) := rfl

/-- Entrywise characterization of `bmmZero`. -/
@[simp] theorem bmmZero_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    bmmZero m n i j = false := rfl

/-- Entrywise characterization of `bmmId`. -/
@[simp] theorem bmmId_apply {n : ℕ} (i j : Fin n) :
    bmmId n i j = decide (i = j) := rfl

/-- Entrywise characterization of `bmmTranspose`. -/
@[simp] theorem bmmTranspose_apply {m n : ℕ} (A : BoolRect m n) (i : Fin n) (j : Fin m) :
    bmmTranspose A i j = A j i := rfl

/-- Extensionality for Boolean matrices from entrywise `= true` equivalence. -/
theorem boolRect_ext_iff {m n : ℕ} {A B : BoolRect m n}
    (h : ∀ i j, A i j = true ↔ B i j = true) : A = B := by
  funext i j
  cases ha : A i j <;> cases hb : B i j
  · rfl
  · exact absurd ((h i j).mpr hb) (by simp [ha])
  · exact absurd ((h i j).mp ha) (by simp [hb])
  · rfl

/-- Reflexivity of `bmmLe`. -/
theorem bmmLe_refl {m n : ℕ} (A : BoolRect m n) : bmmLe A A := fun _ _ h => h

/-- Transitivity of `bmmLe`. -/
theorem bmmLe_trans {m n : ℕ} {A B C : BoolRect m n}
    (h1 : bmmLe A B) (h2 : bmmLe B C) : bmmLe A C :=
  fun i j h => h2 i j (h1 i j h)

/-- Antisymmetry of `bmmLe`. -/
theorem bmmLe_antisymm {m n : ℕ} {A B : BoolRect m n}
    (h1 : bmmLe A B) (h2 : bmmLe B A) : A = B :=
  boolRect_ext_iff fun i j => ⟨h1 i j, h2 i j⟩

/-- `bmmZero` is the bottom element under `bmmLe`. -/
theorem bmmZero_le {m n : ℕ} (A : BoolRect m n) : bmmLe (bmmZero m n) A := by
  intro i j h
  simp at h

/-- Left injection into `bmmOr`. -/
theorem bmmLe_or_left {m n : ℕ} (A B : BoolRect m n) : bmmLe A (bmmOr A B) := by
  intro i j h
  simp [h]

/-- Right injection into `bmmOr`. -/
theorem bmmLe_or_right {m n : ℕ} (A B : BoolRect m n) : bmmLe B (bmmOr A B) := by
  intro i j h
  simp [h]

/-- Least upper bound property of `bmmOr`. -/
theorem bmmOr_le {m n : ℕ} {A B C : BoolRect m n}
    (hA : bmmLe A C) (hB : bmmLe B C) : bmmLe (bmmOr A B) C := by
  intro i j h
  simp only [bmmOr_apply, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hA i j h
  · exact hB i j h

/-- Monotonicity of `bmmOr` in both arguments. -/
theorem bmmOr_mono {m n : ℕ} {A₁ A₂ B₁ B₂ : BoolRect m n}
    (hA : bmmLe A₁ A₂) (hB : bmmLe B₁ B₂) : bmmLe (bmmOr A₁ B₁) (bmmOr A₂ B₂) :=
  bmmOr_le (bmmLe_trans hA (bmmLe_or_left _ _)) (bmmLe_trans hB (bmmLe_or_right _ _))

/-- Monotonicity of `bmmMul` in both arguments. -/
theorem bmmMul_mono {m p n : ℕ} {A₁ A₂ : BoolRect m p} {B₁ B₂ : BoolRect p n}
    (hA : bmmLe A₁ A₂) (hB : bmmLe B₁ B₂) : bmmLe (bmmMul A₁ B₁) (bmmMul A₂ B₂) := by
  intro i j h
  rw [bmmMul_iff] at h ⊢
  rcases h with ⟨k, hk1, hk2⟩
  exact ⟨k, hA i k hk1, hB k j hk2⟩

/-- Commutativity of `bmmOr`. -/
theorem bmmOr_comm {m n : ℕ} (A B : BoolRect m n) : bmmOr A B = bmmOr B A := by
  funext i j
  exact Bool.or_comm _ _

/-- Associativity of `bmmOr`. -/
theorem bmmOr_assoc {m n : ℕ} (A B C : BoolRect m n) :
    bmmOr (bmmOr A B) C = bmmOr A (bmmOr B C) := by
  funext i j
  exact Bool.or_assoc _ _ _

/-- Idempotence of `bmmOr`. -/
@[simp] theorem bmmOr_idem {m n : ℕ} (A : BoolRect m n) : bmmOr A A = A := by
  funext i j
  exact Bool.or_self _

/-- Left identity of `bmmZero` for `bmmOr`. -/
@[simp] theorem bmmOr_zero_left {m n : ℕ} (A : BoolRect m n) : bmmOr (bmmZero m n) A = A := by
  funext i j
  simp

/-- Right identity of `bmmZero` for `bmmOr`. -/
@[simp] theorem bmmOr_zero_right {m n : ℕ} (A : BoolRect m n) : bmmOr A (bmmZero m n) = A := by
  funext i j
  simp

/-- Absorption: if `A ≤ B` then `A ∨ B = B`. -/
theorem bmmOr_eq_right_of_le {m n : ℕ} {A B : BoolRect m n} (h : bmmLe A B) :
    bmmOr A B = B :=
  bmmLe_antisymm (bmmOr_le h (bmmLe_refl B)) (bmmLe_or_right A B)

/-- Absorption: if `B ≤ A` then `A ∨ B = A`. -/
theorem bmmOr_eq_left_of_le {m n : ℕ} {A B : BoolRect m n} (h : bmmLe B A) :
    bmmOr A B = A :=
  bmmLe_antisymm (bmmOr_le (bmmLe_refl A) h) (bmmLe_or_left A B)

/-- Associativity of Boolean matrix multiplication `bmmMul`. -/
theorem bmmMul_assoc {m p q n : ℕ} (A : BoolRect m p) (B : BoolRect p q) (C : BoolRect q n) :
    bmmMul (bmmMul A B) C = bmmMul A (bmmMul B C) := by
  apply boolRect_ext_iff
  intro i j
  simp only [bmmMul_iff]
  constructor
  · rintro ⟨l, ⟨k, h1, h2⟩, h3⟩
    exact ⟨k, h1, l, h2, h3⟩
  · rintro ⟨k, h1, l, h2, h3⟩
    exact ⟨l, ⟨k, h1, h2⟩, h3⟩

/-- Left identity of `bmmId` for `bmmMul`. -/
@[simp] theorem bmmMul_id_left {m n : ℕ} (A : BoolRect m n) : bmmMul (bmmId m) A = A := by
  apply boolRect_ext_iff
  intro i j
  simp [bmmMul_iff]

/-- Right identity of `bmmId` for `bmmMul`. -/
@[simp] theorem bmmMul_id_right {m n : ℕ} (A : BoolRect m n) : bmmMul A (bmmId n) = A := by
  apply boolRect_ext_iff
  intro i j
  simp [bmmMul_iff]

/-- Left annihilation of `bmmZero` for `bmmMul`. -/
@[simp] theorem bmmMul_zero_left {m p n : ℕ} (B : BoolRect p n) :
    bmmMul (bmmZero m p) B = bmmZero m n := by
  apply boolRect_ext_iff
  intro i j
  simp [bmmMul_iff]

/-- Right annihilation of `bmmZero` for `bmmMul`. -/
@[simp] theorem bmmMul_zero_right {m p n : ℕ} (A : BoolRect m p) :
    bmmMul A (bmmZero p n) = bmmZero m n := by
  apply boolRect_ext_iff
  intro i j
  simp [bmmMul_iff]

/-- Left distributivity of `bmmMul` over `bmmOr`. -/
theorem bmmMul_or_left {m p n : ℕ} (A : BoolRect m p) (B C : BoolRect p n) :
    bmmMul A (bmmOr B C) = bmmOr (bmmMul A B) (bmmMul A C) := by
  apply boolRect_ext_iff
  intro i j
  simp only [bmmMul_iff, bmmOr_apply, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hA, hB | hC⟩
    · exact Or.inl ⟨k, hA, hB⟩
    · exact Or.inr ⟨k, hA, hC⟩
  · rintro (⟨k, hA, hB⟩ | ⟨k, hA, hC⟩)
    · exact ⟨k, hA, Or.inl hB⟩
    · exact ⟨k, hA, Or.inr hC⟩

/-- Right distributivity of `bmmMul` over `bmmOr`. -/
theorem bmmMul_or_right {m p n : ℕ} (A B : BoolRect m p) (C : BoolRect p n) :
    bmmMul (bmmOr A B) C = bmmOr (bmmMul A C) (bmmMul B C) := by
  apply boolRect_ext_iff
  intro i j
  simp only [bmmMul_iff, bmmOr_apply, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hA | hB, hC⟩
    · exact Or.inl ⟨k, hA, hC⟩
    · exact Or.inr ⟨k, hB, hC⟩
  · rintro (⟨k, hA, hC⟩ | ⟨k, hB, hC⟩)
    · exact ⟨k, Or.inl hA, hC⟩
    · exact ⟨k, Or.inr hB, hC⟩

/-- Involution law for `bmmTranspose`. -/
@[simp] theorem bmmTranspose_transpose {m n : ℕ} (A : BoolRect m n) :
    bmmTranspose (bmmTranspose A) = A := rfl

/-- Transpose of `bmmZero`. -/
@[simp] theorem bmmTranspose_zero (m n : ℕ) :
    bmmTranspose (bmmZero m n) = bmmZero n m := rfl

/-- Transpose of `bmmId`. -/
@[simp] theorem bmmTranspose_id (n : ℕ) :
    bmmTranspose (bmmId n) = bmmId n := by
  funext i j
  simp [eq_comm]

/-- Contravariance of `bmmTranspose` with respect to `bmmMul`. -/
theorem bmmTranspose_mul {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n) :
    bmmTranspose (bmmMul A B) = bmmMul (bmmTranspose B) (bmmTranspose A) := by
  apply boolRect_ext_iff
  intro i j
  simp only [bmmTranspose_apply, bmmMul_iff]
  exact ⟨fun ⟨k, h1, h2⟩ => ⟨k, h2, h1⟩, fun ⟨k, h1, h2⟩ => ⟨k, h2, h1⟩⟩

/-! ## Section 2: Powers, Directed Walks, and Transitive Closure -/

/-- `k`-th Boolean matrix power `A^k`, with `A^0 = I`. -/
def bmmPow {n : ℕ} (A : BoolMat n) : ℕ → BoolMat n
  | 0 => bmmId n
  | k + 1 => bmmMul A (bmmPow A k)

/-- Partial Boolean power sum `⋁_{t ≤ k} A^t`. -/
def bmmSumUpTo {n : ℕ} (A : BoolMat n) : ℕ → BoolMat n
  | 0 => bmmId n
  | k + 1 => bmmOr (bmmSumUpTo A k) (bmmPow A (k + 1))

/-- Computable reflexive-transitive closure `A* = ⋁_{t ≤ n} A^t` of an `n × n` Boolean matrix. -/
def bmmStar {n : ℕ} (A : BoolMat n) : BoolMat n := bmmSumUpTo A n

/-- Computable strict transitive closure `A⁺ = A ⊗ A*` of an `n × n` Boolean matrix. -/
def bmmPlus {n : ℕ} (A : BoolMat n) : BoolMat n := bmmMul A (bmmStar A)

/-- Power law `A^(a + b) = A^a ⊗ A^b`. -/
theorem bmmPow_add {n : ℕ} (A : BoolMat n) (a b : ℕ) :
    bmmPow A (a + b) = bmmMul (bmmPow A a) (bmmPow A b) := by
  induction a with
  | zero => simp [bmmPow]
  | succ a ih =>
    rw [Nat.succ_add, bmmPow, ih, bmmPow, bmmMul_assoc]

/-- `A^1 = A`. -/
@[simp] theorem bmmPow_one {n : ℕ} (A : BoolMat n) : bmmPow A 1 = A := by
  simp [bmmPow]

/-- `A^(k + 1) = A^k ⊗ A`. -/
theorem bmmPow_succ_right {n : ℕ} (A : BoolMat n) (k : ℕ) :
    bmmPow A (k + 1) = bmmMul (bmmPow A k) A := by
  rw [bmmPow_add, bmmPow_one]

/-- Power-of-power law `A^(a * b) = (A^a)^b`. -/
theorem bmmPow_mul {n : ℕ} (A : BoolMat n) (a b : ℕ) :
    bmmPow A (a * b) = bmmPow (bmmPow A a) b := by
  induction b with
  | zero => simp [bmmPow]
  | succ b ih =>
    rw [Nat.mul_succ, bmmPow_add, ih, bmmPow_succ_right]

/-- Monotonicity of `bmmPow` in the base matrix. -/
theorem bmmPow_mono {n : ℕ} {A B : BoolMat n} (h : bmmLe A B) :
    ∀ k : ℕ, bmmLe (bmmPow A k) (bmmPow B k)
  | 0 => bmmLe_refl _
  | k + 1 => bmmMul_mono h (bmmPow_mono h k)

/-- Any power of the identity matrix is the identity matrix. -/
@[simp] theorem bmmPow_id (n k : ℕ) : bmmPow (bmmId n) k = bmmId n := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bmmPow, ih]

/-- Entrywise characterization of `bmmSumUpTo`. -/
theorem bmmSumUpTo_iff {n : ℕ} (A : BoolMat n) (k : ℕ) (i j : Fin n) :
    bmmSumUpTo A k i j = true ↔ ∃ t ≤ k, bmmPow A t i j = true := by
  induction k with
  | zero =>
    simp [bmmSumUpTo, bmmPow]
  | succ k ih =>
    simp only [bmmSumUpTo, bmmOr_apply, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨t, ht, h⟩ | h)
      · exact ⟨t, Nat.le_succ_of_le ht, h⟩
      · exact ⟨k + 1, le_refl _, h⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_or_eq_of_le ht with hlt | rfl
      · exact Or.inl ⟨t, Nat.le_of_lt_succ hlt, h⟩
      · exact Or.inr h

/-- Monotonicity of `bmmSumUpTo` in the upper bound `k`. -/
theorem bmmSumUpTo_mono_k {n : ℕ} (A : BoolMat n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    bmmLe (bmmSumUpTo A k₁) (bmmSumUpTo A k₂) := by
  intro i j h
  rw [bmmSumUpTo_iff] at h ⊢
  rcases h with ⟨t, ht, hp⟩
  exact ⟨t, le_trans ht hk, hp⟩

/-- Concrete vertex-list predicate for a directed walk in the graph of `A` from `i` to `j`
of edge-length `vs.length` (ending at `j`, starting at `i` with internal/starting vertices `vs`). -/
def IsWalk {n : ℕ} (A : BoolMat n) : Fin n → Fin n → List (Fin n) → Prop
  | i, j, [] => i = j
  | i, j, v :: vs => A i v = true ∧ IsWalk A v j vs

/-- `bmmPow A k i j = true` iff there exists a directed walk of edge-length `k` from `i` to `j`. -/
theorem bmmPow_iff_exists_walk {n : ℕ} (A : BoolMat n) :
    ∀ (k : ℕ) (i j : Fin n),
      bmmPow A k i j = true ↔ ∃ ws : List (Fin n), ws.length = k ∧ IsWalk A i j ws
  | 0, i, j => by
    constructor
    · intro h
      simp only [bmmPow, bmmId_apply, decide_eq_true_eq] at h
      exact ⟨[], rfl, h⟩
    · rintro ⟨ws, hlen, hw⟩
      cases ws with
      | nil =>
        simp only [IsWalk] at hw
        simp [bmmPow, hw]
      | cons _ _ => simp at hlen
  | k + 1, i, j => by
    rw [bmmPow, bmmMul_iff]
    constructor
    · rintro ⟨v, hv, hk⟩
      obtain ⟨ws, hlen, hw⟩ := (bmmPow_iff_exists_walk A k v j).mp hk
      exact ⟨v :: ws, by simp [hlen], hv, hw⟩
    · rintro ⟨ws, hlen, hw⟩
      cases ws with
      | nil => simp at hlen
      | cons v ws =>
        refine ⟨v, hw.1, (bmmPow_iff_exists_walk A k v j).mpr ⟨ws, by simpa using hlen, hw.2⟩⟩

/-- Splitting a walk across list concatenation `ws₁ ++ u :: ws₂`. -/
private theorem isWalk_append_cons {n : ℕ} {A : BoolMat n} {i j u : Fin n}
    {ws₁ ws₂ : List (Fin n)} (h : IsWalk A i j (ws₁ ++ u :: ws₂)) :
    IsWalk A i u (ws₁ ++ [u]) ∧ IsWalk A u j ws₂ := by
  induction ws₁ generalizing i with
  | nil =>
    simp only [List.nil_append, IsWalk] at h ⊢
    exact ⟨⟨h.1, trivial⟩, h.2⟩
  | cons v vs ih =>
    simp only [List.cons_append, IsWalk] at h ⊢
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

/-- Concatenating a walk from `i` to `u` with a walk from `u` to `j`. -/
private theorem isWalk_append {n : ℕ} {A : BoolMat n} {i u j : Fin n}
    {ws₁ ws₂ : List (Fin n)} (h1 : IsWalk A i u ws₁) (h2 : IsWalk A u j ws₂) :
    IsWalk A i j (ws₁ ++ ws₂) := by
  induction ws₁ generalizing i with
  | nil =>
    simp only [IsWalk] at h1
    subst h1
    exact h2
  | cons v vs ih =>
    simp only [List.cons_append, IsWalk] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

/-- Removing a cycle around a repeated vertex strictly shortens a directed walk. -/
private theorem shorten_walk_of_not_nodup {n : ℕ} {A : BoolMat n} {i j : Fin n}
    {ws : List (Fin n)} (hw : IsWalk A i j ws) (hdup : ¬ (i :: ws).Nodup) :
    ∃ ws' : List (Fin n), ws'.length < ws.length ∧ IsWalk A i j ws' := by
  rw [List.nodup_cons] at hdup
  by_cases hi : i ∈ ws
  · obtain ⟨ws₁, ws₂, rfl⟩ := List.append_of_mem hi
    have hsplit := isWalk_append_cons hw
    refine ⟨ws₂, ?_, hsplit.2⟩
    simp
    omega
  · have hws_dup : ¬ ws.Nodup := fun h => hdup ⟨hi, h⟩
    have hdecomp : ∃ (u : Fin n) (p₁ p₂ p₃ : List (Fin n)),
        ws = p₁ ++ u :: p₂ ++ u :: p₃ := by
      clear hw hi hdup
      induction ws with
      | nil => exact absurd List.nodup_nil hws_dup
      | cons a as ih =>
        rw [List.nodup_cons] at hws_dup
        by_cases ha : a ∈ as
        · obtain ⟨p₂, p₃, rfl⟩ := List.append_of_mem ha
          exact ⟨a, [], p₂, p₃, by simp⟩
        · have has : ¬ as.Nodup := fun h => hws_dup ⟨ha, h⟩
          obtain ⟨u, p₁, p₂, p₃, rfl⟩ := ih has
          exact ⟨u, a :: p₁, p₂, p₃, by simp⟩
    obtain ⟨u, p₁, p₂, p₃, rfl⟩ := hdecomp
    have hw1 : IsWalk A i j (p₁ ++ u :: (p₂ ++ u :: p₃)) := by
      simpa [List.append_assoc] using hw
    have h1 := (isWalk_append_cons hw1).1
    have h2 := (isWalk_append_cons (isWalk_append_cons hw1).2).2
    refine ⟨p₁ ++ [u] ++ p₃, ?_, isWalk_append h1 h2⟩
    simp
    omega

/-- Pigeonhole walk-shortening: any directed walk in an `n`-vertex graph shortens to a walk
of length strictly less than `n` (hence `≤ n - 1`). -/
theorem exists_short_walk_of_walk {n : ℕ} {A : BoolMat n} {i j : Fin n}
    {ws : List (Fin n)} (hw : IsWalk A i j ws) :
    ∃ ws' : List (Fin n), ws'.length < n ∧ IsWalk A i j ws' := by
  suffices ∀ k (ws : List (Fin n)), ws.length = k → IsWalk A i j ws →
      ∃ ws' : List (Fin n), ws'.length < n ∧ IsWalk A i j ws' from
    this ws.length ws rfl hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ws hlen hw
    by_cases hlt : ws.length < n
    · exact ⟨ws, hlt, hw⟩
    · have hdup : ¬ (i :: ws).Nodup := by
        intro hnodup
        have hcard : (i :: ws).length ≤ Fintype.card (Fin n) := hnodup.length_le_card
        simp only [List.length_cons, Fintype.card_fin] at hcard
        omega
      obtain ⟨ws', hlt', hw'⟩ := shorten_walk_of_not_nodup hw hdup
      exact ih ws'.length (by omega) ws' rfl hw'

/-- Every power `A^t` is bounded by `bmmSumUpTo A (n - 1)` (and hence by `bmmStar A`). -/
theorem bmmPow_le_bmmStar {n : ℕ} (A : BoolMat n) (t : ℕ) :
    bmmLe (bmmPow A t) (bmmStar A) := by
  intro i j h
  rw [bmmPow_iff_exists_walk] at h
  obtain ⟨ws, _, hw⟩ := h
  obtain ⟨ws', hlt, hw'⟩ := exists_short_walk_of_walk hw
  show bmmSumUpTo A n i j = true
  rw [bmmSumUpTo_iff]
  exact ⟨ws'.length, Nat.le_of_lt hlt, (bmmPow_iff_exists_walk A ws'.length i j).mpr ⟨ws', rfl, hw'⟩⟩

/-- For `n ≥ 1`, `bmmStar A` already stabilizes at `n - 1` steps: `bmmSumUpTo A (n - 1) = bmmStar A`. -/
theorem bmmStar_eq_sumUpTo_pred {n : ℕ} (hn : 1 ≤ n) (A : BoolMat n) :
    bmmSumUpTo A (n - 1) = bmmStar A := by
  apply bmmLe_antisymm (bmmSumUpTo_mono_k A (Nat.sub_le n 1))
  intro i j h
  change bmmSumUpTo A n i j = true at h
  rw [bmmSumUpTo_iff] at h
  obtain ⟨t, _, ht⟩ := h
  rw [bmmPow_iff_exists_walk] at ht
  obtain ⟨ws, _, hw⟩ := ht
  obtain ⟨ws', hlt, hw'⟩ := exists_short_walk_of_walk hw
  rw [bmmSumUpTo_iff]
  exact ⟨ws'.length, by omega, (bmmPow_iff_exists_walk A ws'.length i j).mpr ⟨ws', rfl, hw'⟩⟩

/-- Algebraic characterization of `bmmStar`: `A* i j = true ↔ ∃ t, A^t i j = true`. -/
theorem bmmStar_iff_exists_pow {n : ℕ} (A : BoolMat n) (i j : Fin n) :
    bmmStar A i j = true ↔ ∃ t : ℕ, bmmPow A t i j = true := by
  constructor
  · intro h
    rw [bmmStar, bmmSumUpTo_iff] at h
    rcases h with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact bmmPow_le_bmmStar A t i j ht

/-- Graph-theoretic characterization of `bmmStar`: `A* i j = true` iff `j` is reachable from `i`
via `Relation.ReflTransGen (fun u v => A u v = true)`. -/
theorem bmmStar_iff_reflTransGen {n : ℕ} (A : BoolMat n) (i j : Fin n) :
    bmmStar A i j = true ↔ Relation.ReflTransGen (fun u v => A u v = true) i j := by
  rw [bmmStar_iff_exists_pow]
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing i with
    | zero =>
      simp only [bmmPow, bmmId_apply, decide_eq_true_eq] at ht
      subst ht
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      rw [bmmPow, bmmMul_iff] at ht
      rcases ht with ⟨k, hik, hkj⟩
      exact Relation.ReflTransGen.head hik (ih k hkj)
  · intro h
    induction h with
    | refl => exact ⟨0, by simp [bmmPow]⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      rw [bmmPow_succ_right, bmmMul_iff]
      exact ⟨b, ht, hbc⟩

/-- Graph-theoretic characterization of strict transitive closure `bmmPlus A = A ⊗ A*`:
`A⁺ i j = true` iff `j` is reachable from `i` in at least one step (`Relation.TransGen`). -/
theorem bmmPlus_iff_transGen {n : ℕ} (A : BoolMat n) (i j : Fin n) :
    bmmPlus A i j = true ↔ Relation.TransGen (fun u v => A u v = true) i j := by
  rw [bmmPlus, bmmMul_iff]
  constructor
  · rintro ⟨k, hik, hkj⟩
    rw [bmmStar_iff_reflTransGen] at hkj
    exact Relation.TransGen.head' hik hkj
  · intro h
    rcases Relation.TransGen.head'_iff.mp h with ⟨k, hik, hkj⟩
    exact ⟨k, hik, (bmmStar_iff_reflTransGen A k j).mpr hkj⟩

/-- `I ≤ A*`. -/
theorem bmmId_le_bmmStar {n : ℕ} (A : BoolMat n) : bmmLe (bmmId n) (bmmStar A) :=
  bmmPow_le_bmmStar A 0

/-- `A ≤ A*`. -/
theorem bmmSelf_le_bmmStar {n : ℕ} (A : BoolMat n) : bmmLe A (bmmStar A) := by
  simpa [bmmPow_one] using bmmPow_le_bmmStar A 1

/-- Transitivity of closure: `A* ⊗ A* = A*`. -/
@[simp] theorem bmmStar_mul_self {n : ℕ} (A : BoolMat n) :
    bmmMul (bmmStar A) (bmmStar A) = bmmStar A := by
  apply bmmLe_antisymm
  · intro i j h
    rw [bmmMul_iff] at h
    rcases h with ⟨k, h1, h2⟩
    rw [bmmStar_iff_exists_pow] at h1 h2 ⊢
    rcases h1 with ⟨t₁, ht₁⟩
    rcases h2 with ⟨t₂, ht₂⟩
    refine ⟨t₁ + t₂, ?_⟩
    rw [bmmPow_add, bmmMul_iff]
    exact ⟨k, ht₁, ht₂⟩
  · simpa using bmmMul_mono (bmmId_le_bmmStar A) (bmmLe_refl (bmmStar A))

/-- Left Kleene fixpoint identity: `I ∨ A ⊗ A* = A*`. -/
theorem bmmStar_fixpoint_left {n : ℕ} (A : BoolMat n) :
    bmmOr (bmmId n) (bmmMul A (bmmStar A)) = bmmStar A := by
  apply bmmLe_antisymm
  · refine bmmOr_le (bmmId_le_bmmStar A) ?_
    have := bmmMul_mono (bmmSelf_le_bmmStar A) (bmmLe_refl (bmmStar A))
    rwa [bmmStar_mul_self] at this
  · intro i j h
    rw [bmmStar_iff_exists_pow] at h
    rcases h with ⟨t, ht⟩
    cases t with
    | zero => exact bmmLe_or_left _ _ i j ht
    | succ t =>
      rw [bmmPow, bmmMul_iff] at ht
      rcases ht with ⟨k, hik, hkj⟩
      refine bmmLe_or_right _ _ i j ?_
      rw [bmmMul_iff]
      exact ⟨k, hik, bmmPow_le_bmmStar A t k j hkj⟩

/-- `bmmStar A = I ∨ bmmPlus A`. -/
theorem bmmStar_eq_id_or_plus {n : ℕ} (A : BoolMat n) :
    bmmStar A = bmmOr (bmmId n) (bmmPlus A) :=
  (bmmStar_fixpoint_left A).symm

/-- Right Kleene fixpoint identity: `I ∨ A* ⊗ A = A*`. -/
theorem bmmStar_fixpoint_right {n : ℕ} (A : BoolMat n) :
    bmmOr (bmmId n) (bmmMul (bmmStar A) A) = bmmStar A := by
  apply bmmLe_antisymm
  · refine bmmOr_le (bmmId_le_bmmStar A) ?_
    have := bmmMul_mono (bmmLe_refl (bmmStar A)) (bmmSelf_le_bmmStar A)
    rwa [bmmStar_mul_self] at this
  · intro i j h
    rw [bmmStar_iff_exists_pow] at h
    rcases h with ⟨t, ht⟩
    cases t with
    | zero => exact bmmLe_or_left _ _ i j ht
    | succ t =>
      rw [bmmPow_succ_right, bmmMul_iff] at ht
      rcases ht with ⟨k, hik, hkj⟩
      refine bmmLe_or_right _ _ i j ?_
      rw [bmmMul_iff]
      exact ⟨k, bmmPow_le_bmmStar A t i k hik, hkj⟩

/-- Left Kleene induction rule (for rectangular `B, X`): if `B ≤ X` and `A ⊗ X ≤ X`
then `A* ⊗ B ≤ X`. -/
theorem bmmStar_induct_left {m n : ℕ} {A : BoolMat m} {B X : BoolRect m n}
    (hB : bmmLe B X) (hAX : bmmLe (bmmMul A X) X) :
    bmmLe (bmmMul (bmmStar A) B) X := by
  have hpow : ∀ t : ℕ, bmmLe (bmmMul (bmmPow A t) B) X := by
    intro t
    induction t with
    | zero => simpa [bmmPow] using hB
    | succ t ih =>
      rw [bmmPow, bmmMul_assoc]
      exact bmmLe_trans (bmmMul_mono (bmmLe_refl A) ih) hAX
  intro i j h
  rw [bmmMul_iff] at h
  rcases h with ⟨k, hk1, hk2⟩
  rw [bmmStar_iff_exists_pow] at hk1
  rcases hk1 with ⟨t, ht⟩
  exact hpow t i j ((bmmMul_iff _ _ i j).mpr ⟨k, ht, hk2⟩)

/-- Right Kleene induction rule (for rectangular `B, X`): if `B ≤ X` and `X ⊗ A ≤ X`
then `B ⊗ A* ≤ X`. -/
theorem bmmStar_induct_right {m n : ℕ} {A : BoolMat n} {B X : BoolRect m n}
    (hB : bmmLe B X) (hXA : bmmLe (bmmMul X A) X) :
    bmmLe (bmmMul B (bmmStar A)) X := by
  have hpow : ∀ t : ℕ, bmmLe (bmmMul B (bmmPow A t)) X := by
    intro t
    induction t with
    | zero => simpa [bmmPow] using hB
    | succ t ih =>
      rw [bmmPow_succ_right, ← bmmMul_assoc]
      exact bmmLe_trans (bmmMul_mono ih (bmmLe_refl A)) hXA
  intro i j h
  rw [bmmMul_iff] at h
  rcases h with ⟨k, hk1, hk2⟩
  rw [bmmStar_iff_exists_pow] at hk2
  rcases hk2 with ⟨t, ht⟩
  exact hpow t i j ((bmmMul_iff _ _ i j).mpr ⟨k, hk1, ht⟩)

/-- Monotonicity of `bmmStar`. -/
theorem bmmStar_mono {n : ℕ} {A B : BoolMat n} (h : bmmLe A B) :
    bmmLe (bmmStar A) (bmmStar B) := by
  have h1 := bmmStar_induct_left (A := A) (B := bmmId n) (X := bmmStar B)
    (bmmId_le_bmmStar B)
    (bmmLe_trans (bmmMul_mono h (bmmLe_refl _))
      (bmmLe_trans (bmmLe_or_right (bmmId n) _)
        (by rw [bmmStar_fixpoint_left]; exact bmmLe_refl _)))
  simpa using h1

/-- Idempotence of `bmmStar`: `(A*)* = A*`. -/
@[simp] theorem bmmStar_idem {n : ℕ} (A : BoolMat n) : bmmStar (bmmStar A) = bmmStar A := by
  apply bmmLe_antisymm
  · have h := bmmStar_induct_left (A := bmmStar A) (B := bmmId n) (X := bmmStar A)
      (bmmId_le_bmmStar A) (by rw [bmmStar_mul_self]; exact bmmLe_refl _)
    simpa using h
  · exact bmmSelf_le_bmmStar (bmmStar A)

/-- `0* = I`. -/
@[simp] theorem bmmStar_zero (n : ℕ) : bmmStar (bmmZero n n) = bmmId n := by
  apply bmmLe_antisymm
  · have h := bmmStar_induct_left (A := bmmZero n n) (B := bmmId n) (X := bmmId n)
      (bmmLe_refl _) (by simp [bmmZero_le])
    simpa using h
  · exact bmmId_le_bmmStar _

/-- Adding self-loops does not change reflexive-transitive closure: `(I ∨ A)* = A*`. -/
@[simp] theorem bmmStar_id_or {n : ℕ} (A : BoolMat n) :
    bmmStar (bmmOr (bmmId n) A) = bmmStar A := by
  apply bmmLe_antisymm
  · have h := bmmStar_induct_left (A := bmmOr (bmmId n) A) (B := bmmId n) (X := bmmStar A)
      (bmmId_le_bmmStar A)
      (by
        rw [bmmMul_or_right, bmmMul_id_left]
        refine bmmOr_le (bmmLe_refl _) ?_
        have := bmmMul_mono (bmmSelf_le_bmmStar A) (bmmLe_refl (bmmStar A))
        rwa [bmmStar_mul_self] at this)
    simpa using h
  · exact bmmStar_mono (bmmLe_or_right (bmmId n) A)

/-- Exact binomial expansion over the Boolean semiring: `(I ∨ A)^k = ⋁_{t ≤ k} A^t`. -/
theorem bmmPow_id_or_eq_sumUpTo {n : ℕ} (A : BoolMat n) (k : ℕ) :
    bmmPow (bmmOr (bmmId n) A) k = bmmSumUpTo A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bmmPow, ih, bmmMul_or_right, bmmMul_id_left]
    apply bmmLe_antisymm
    · refine bmmOr_le (bmmSumUpTo_mono_k A (Nat.le_succ k)) ?_
      intro i j h
      rw [bmmMul_iff] at h
      rcases h with ⟨u, h1, h2⟩
      rw [bmmSumUpTo_iff] at h2 ⊢
      rcases h2 with ⟨t, ht, hpow⟩
      refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
      rw [bmmPow, bmmMul_iff]
      exact ⟨u, h1, hpow⟩
    · intro i j h
      rw [bmmSumUpTo_iff] at h
      rcases h with ⟨t, ht, hpow⟩
      cases t with
      | zero =>
        exact bmmLe_or_left _ _ i j ((bmmSumUpTo_iff A k i j).mpr ⟨0, Nat.zero_le k, hpow⟩)
      | succ t =>
        rw [bmmPow, bmmMul_iff] at hpow
        rcases hpow with ⟨u, h1, h2⟩
        refine bmmLe_or_right _ _ i j ?_
        rw [bmmMul_iff]
        exact ⟨u, h1, (bmmSumUpTo_iff A k u j).mpr ⟨t, Nat.le_of_succ_le_succ ht, h2⟩⟩

/-- Iterative squaring stabilization: for every `m ≥ n`, `(I ∨ A)^m = A*`. -/
theorem bmmPow_id_or_eq_bmmStar {n m : ℕ} (hm : n ≤ m) (A : BoolMat n) :
    bmmPow (bmmOr (bmmId n) A) m = bmmStar A := by
  rw [bmmPow_id_or_eq_sumUpTo]
  apply bmmLe_antisymm
  · intro i j h
    rw [bmmSumUpTo_iff] at h
    rcases h with ⟨t, _, ht⟩
    exact bmmPow_le_bmmStar A t i j ht
  · exact bmmSumUpTo_mono_k A hm

/-- Commutativity of `bmmStar` with `bmmTranspose`: `(Aᵀ)* = (A*)ᵀ`. -/
theorem bmmTranspose_star {n : ℕ} (A : BoolMat n) :
    bmmTranspose (bmmStar A) = bmmStar (bmmTranspose A) := by
  have hpow : ∀ t : ℕ, bmmTranspose (bmmPow A t) = bmmPow (bmmTranspose A) t := by
    intro t
    induction t with
    | zero => simp [bmmPow]
    | succ t ih => rw [bmmPow, bmmTranspose_mul, ih, bmmPow_succ_right]
  apply boolRect_ext_iff
  intro i j
  simp only [bmmTranspose_apply, bmmStar_iff_exists_pow]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have := hpow t
    have heq : bmmPow (bmmTranspose A) t i j = bmmPow A t j i := by
      rw [← this]; rfl
    rw [heq]; exact ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have := hpow t
    have heq : bmmPow (bmmTranspose A) t i j = bmmPow A t j i := by
      rw [← this]; rfl
    rw [← heq]; exact ht

/-! ## Section 3: Exact `2 × 2` Block Decomposition and Block Star Identity -/

/-- Construct a `(m + k) × (m + k)` Boolean matrix from four sub-blocks `[[A, B], [C, D]]`. -/
def block2x2 {m k : ℕ} (A : BoolMat m) (B : BoolRect m k)
    (C : BoolRect k m) (D : BoolMat k) : BoolMat (m + k) :=
  fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => A i₁ j₁) (fun j₂ => B i₁ j₂) j)
      (fun i₂ => Fin.addCases (fun j₁ => C i₂ j₁) (fun j₂ => D i₂ j₂) j)
      i

/-- Top-left `m × m` block of `M : BoolMat (m + k)`. -/
def topLeft {m k : ℕ} (M : BoolMat (m + k)) : BoolMat m :=
  fun i j => M (Fin.castAdd k i) (Fin.castAdd k j)

/-- Top-right `m × k` block of `M : BoolMat (m + k)`. -/
def topRight {m k : ℕ} (M : BoolMat (m + k)) : BoolRect m k :=
  fun i j => M (Fin.castAdd k i) (Fin.natAdd m j)

/-- Bottom-left `k × m` block of `M : BoolMat (m + k)`. -/
def botLeft {m k : ℕ} (M : BoolMat (m + k)) : BoolRect k m :=
  fun i j => M (Fin.natAdd m i) (Fin.castAdd k j)

/-- Bottom-right `k × k` block of `M : BoolMat (m + k)`. -/
def botRight {m k : ℕ} (M : BoolMat (m + k)) : BoolMat k :=
  fun i j => M (Fin.natAdd m i) (Fin.natAdd m j)

/-- Decompose `M : BoolMat (m + k)` into its four `2 × 2` blocks `(A, B, C, D)`. -/
def split2x2 {m k : ℕ} (M : BoolMat (m + k)) :
    BoolMat m × BoolRect m k × BoolRect k m × BoolMat k :=
  (topLeft M, topRight M, botLeft M, botRight M)

/-- Top-left block of `block2x2 A B C D` is `A`. -/
@[simp] theorem topLeft_block2x2 {m k : ℕ} (A : BoolMat m) (B : BoolRect m k)
    (C : BoolRect k m) (D : BoolMat k) :
    topLeft (block2x2 A B C D) = A := by
  funext i j
  simp [topLeft, block2x2]

/-- Top-right block of `block2x2 A B C D` is `B`. -/
@[simp] theorem topRight_block2x2 {m k : ℕ} (A : BoolMat m) (B : BoolRect m k)
    (C : BoolRect k m) (D : BoolMat k) :
    topRight (block2x2 A B C D) = B := by
  funext i j
  simp [topRight, block2x2]

/-- Bottom-left block of `block2x2 A B C D` is `C`. -/
@[simp] theorem botLeft_block2x2 {m k : ℕ} (A : BoolMat m) (B : BoolRect m k)
    (C : BoolRect k m) (D : BoolMat k) :
    botLeft (block2x2 A B C D) = C := by
  funext i j
  simp [botLeft, block2x2]

/-- Bottom-right block of `block2x2 A B C D` is `D`. -/
@[simp] theorem botRight_block2x2 {m k : ℕ} (A : BoolMat m) (B : BoolRect m k)
    (C : BoolRect k m) (D : BoolMat k) :
    botRight (block2x2 A B C D) = D := by
  funext i j
  simp [botRight, block2x2]

/-- Reassembling the four blocks of `M` recovers `M` identically. -/
theorem block2x2_split {m k : ℕ} (M : BoolMat (m + k)) :
    block2x2 (topLeft M) (topRight M) (botLeft M) (botRight M) = M := by
  funext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [block2x2, topLeft, topRight, botLeft, botRight]

/-- Block decomposition of the `(m + k) × (m + k)` zero matrix. -/
theorem block2x2_zero (m k : ℕ) :
    block2x2 (bmmZero m m) (bmmZero m k) (bmmZero k m) (bmmZero k k) =
      bmmZero (m + k) (m + k) := by
  funext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [block2x2]

/-- Block decomposition of the `(m + k) × (m + k)` identity matrix. -/
theorem block2x2_id (m k : ℕ) :
    block2x2 (bmmId m) (bmmZero m k) (bmmZero k m) (bmmId k) = bmmId (m + k) := by
  funext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp [block2x2, Fin.castAdd_inj]
  · simp only [block2x2, Fin.addCases_left, Fin.addCases_right, bmmZero_apply, bmmId_apply]
    symm; rw [decide_eq_false_iff_not]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  · simp only [block2x2, Fin.addCases_left, Fin.addCases_right, bmmZero_apply, bmmId_apply]
    symm; rw [decide_eq_false_iff_not]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  · simp [block2x2, Fin.natAdd_inj]

/-- Entrywise `bmmOr` distributes blockwise over `block2x2`. -/
theorem block2x2_or {m k : ℕ}
    (A₁ : BoolMat m) (B₁ : BoolRect m k) (C₁ : BoolRect k m) (D₁ : BoolMat k)
    (A₂ : BoolMat m) (B₂ : BoolRect m k) (C₂ : BoolRect k m) (D₂ : BoolMat k) :
    bmmOr (block2x2 A₁ B₁ C₁ D₁) (block2x2 A₂ B₂ C₂ D₂) =
      block2x2 (bmmOr A₁ A₂) (bmmOr B₁ B₂) (bmmOr C₁ C₂) (bmmOr D₁ D₂) := by
  funext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [block2x2]

/-- Entrywise `bmmLe` on `block2x2` splits into the four block inequalities. -/
theorem block2x2_le_iff {m k : ℕ}
    (A₁ : BoolMat m) (B₁ : BoolRect m k) (C₁ : BoolRect k m) (D₁ : BoolMat k)
    (A₂ : BoolMat m) (B₂ : BoolRect m k) (C₂ : BoolRect k m) (D₂ : BoolMat k) :
    bmmLe (block2x2 A₁ B₁ C₁ D₁) (block2x2 A₂ B₂ C₂ D₂) ↔
      bmmLe A₁ A₂ ∧ bmmLe B₁ B₂ ∧ bmmLe C₁ C₂ ∧ bmmLe D₁ D₂ := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · have := h (Fin.castAdd k i) (Fin.castAdd k j) (by simpa [block2x2] using hij)
      simpa [block2x2] using this
    · have := h (Fin.castAdd k i) (Fin.natAdd m j) (by simpa [block2x2] using hij)
      simpa [block2x2] using this
    · have := h (Fin.natAdd m i) (Fin.castAdd k j) (by simpa [block2x2] using hij)
      simpa [block2x2] using this
    · have := h (Fin.natAdd m i) (Fin.natAdd m j) (by simpa [block2x2] using hij)
      simpa [block2x2] using this
  · rintro ⟨hA, hB, hC, hD⟩ i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;> intro hij
    · simpa [block2x2] using hA i₁ j₁ (by simpa [block2x2] using hij)
    · simpa [block2x2] using hB i₁ j₂ (by simpa [block2x2] using hij)
    · simpa [block2x2] using hC i₂ j₁ (by simpa [block2x2] using hij)
    · simpa [block2x2] using hD i₂ j₂ (by simpa [block2x2] using hij)

/-- Splitting an existential over `Fin (m + k)` into `Fin m` and `Fin k`. -/
private theorem exists_fin_add {m k : ℕ} {P : Fin (m + k) → Prop} :
    (∃ t : Fin (m + k), P t) ↔
      (∃ t₁ : Fin m, P (Fin.castAdd k t₁)) ∨ (∃ t₂ : Fin k, P (Fin.natAdd m t₂)) := by
  constructor
  · rintro ⟨t, ht⟩
    revert ht
    refine Fin.addCases (fun t₁ ht => ?_) (fun t₂ ht => ?_) t
    · exact Or.inl ⟨t₁, ht⟩
    · exact Or.inr ⟨t₂, ht⟩
  · rintro (⟨t₁, ht₁⟩ | ⟨t₂, ht₂⟩)
    · exact ⟨Fin.castAdd k t₁, ht₁⟩
    · exact ⟨Fin.natAdd m t₂, ht₂⟩

/-- Exact `2 × 2` block Boolean matrix multiplication law. -/
theorem block2x2_mul {m k : ℕ}
    (A₁ : BoolMat m) (B₁ : BoolRect m k) (C₁ : BoolRect k m) (D₁ : BoolMat k)
    (A₂ : BoolMat m) (B₂ : BoolRect m k) (C₂ : BoolRect k m) (D₂ : BoolMat k) :
    bmmMul (block2x2 A₁ B₁ C₁ D₁) (block2x2 A₂ B₂ C₂ D₂) =
      block2x2
        (bmmOr (bmmMul A₁ A₂) (bmmMul B₁ C₂))
        (bmmOr (bmmMul A₁ B₂) (bmmMul B₁ D₂))
        (bmmOr (bmmMul C₁ A₂) (bmmMul D₁ C₂))
        (bmmOr (bmmMul C₁ B₂) (bmmMul D₁ D₂)) := by
  apply boolRect_ext_iff
  intro i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [bmmMul_iff, exists_fin_add, block2x2]

/-- Transpose of a `2 × 2` block matrix. -/
theorem block2x2_transpose {m k : ℕ}
    (A : BoolMat m) (B : BoolRect m k) (C : BoolRect k m) (D : BoolMat k) :
    bmmTranspose (block2x2 A B C D) =
      block2x2 (bmmTranspose A) (bmmTranspose C) (bmmTranspose B) (bmmTranspose D) := by
  funext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [block2x2]

/-- **Kleene / Fischer–Meyer `2 × 2` Block Star Identity (`fm71_block_star_identity`):**
For arbitrary finite dimensions `m, k : ℕ` and any block Boolean matrix `M = [[A, B], [C, D]]`,
letting `E = (D ∨ C ⊗ A* ⊗ B)*`:
`M* = [[A* ∨ A* ⊗ B ⊗ E ⊗ C ⊗ A*, A* ⊗ B ⊗ E], [E ⊗ C ⊗ A*, E]]`. -/
theorem fm71_block_star_identity {m k : ℕ}
    (A : BoolMat m) (B : BoolRect m k) (C : BoolRect k m) (D : BoolMat k) :
    let As := bmmStar A
    let E := bmmStar (bmmOr D (bmmMul (bmmMul C As) B))
    bmmStar (block2x2 A B C D) =
      block2x2
        (bmmOr As (bmmMul (bmmMul (bmmMul (bmmMul As B) E) C) As))
        (bmmMul (bmmMul As B) E)
        (bmmMul (bmmMul E C) As)
        E := by
  intro As E
  set M := block2x2 A B C D with hM_def
  set S₁₁ := bmmOr As (bmmMul (bmmMul (bmmMul (bmmMul As B) E) C) As)
  set S₁₂ := bmmMul (bmmMul As B) E
  set S₂₁ := bmmMul (bmmMul E C) As
  set S := block2x2 S₁₁ S₁₂ S₂₁ E
  -- Helper Kleene bounds for `As` and `E`
  have hAAs : bmmLe (bmmMul A As) As := by
    have h := bmmLe_or_right (bmmId m) (bmmMul A As)
    rwa [bmmStar_fixpoint_left] at h
  have hDE : bmmLe (bmmMul D E) E := by
    have h1 : bmmLe D (bmmOr D (bmmMul (bmmMul C As) B)) := bmmLe_or_left _ _
    have h2 : bmmLe (bmmMul (bmmOr D (bmmMul (bmmMul C As) B)) E) E := by
      have := bmmLe_or_right (bmmId k) (bmmMul (bmmOr D (bmmMul (bmmMul C As) B)) E)
      rwa [bmmStar_fixpoint_left] at this
    exact bmmLe_trans (bmmMul_mono h1 (bmmLe_refl E)) h2
  have hCAsBE : bmmLe (bmmMul (bmmMul (bmmMul C As) B) E) E := by
    have h1 : bmmLe (bmmMul (bmmMul C As) B) (bmmOr D (bmmMul (bmmMul C As) B)) :=
      bmmLe_or_right _ _
    have h2 : bmmLe (bmmMul (bmmOr D (bmmMul (bmmMul C As) B)) E) E := by
      have := bmmLe_or_right (bmmId k) (bmmMul (bmmOr D (bmmMul (bmmMul C As) B)) E)
      rwa [bmmStar_fixpoint_left] at this
    exact bmmLe_trans (bmmMul_mono h1 (bmmLe_refl E)) h2
  have hIE : bmmLe (bmmId k) E := bmmId_le_bmmStar _
  apply bmmLe_antisymm
  · -- Direction 1: `M* ≤ S` via left Kleene induction (`I ≤ S` and `M ⊗ S ≤ S`)
    have hIS : bmmLe (bmmId (m + k)) S := by
      rw [← block2x2_id m k, block2x2_le_iff]
      exact ⟨bmmLe_trans (bmmId_le_bmmStar A) (bmmLe_or_left _ _),
             bmmZero_le _, bmmZero_le _, hIE⟩
    have hMS : bmmLe (bmmMul M S) S := by
      rw [hM_def, block2x2_mul, block2x2_le_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- Block (1, 1): `A ⊗ S₁₁ ∨ B ⊗ S₂₁ ≤ S₁₁`
        refine bmmOr_le ?_ ?_
        · rw [bmmMul_or_left]
          refine bmmOr_le (bmmLe_trans hAAs (bmmLe_or_left _ _)) ?_
          have h1 : bmmMul A (bmmMul (bmmMul (bmmMul (bmmMul As B) E) C) As) =
              bmmMul (bmmMul (bmmMul (bmmMul (bmmMul A As) B) E) C) As := by
            simp only [bmmMul_assoc]
          rw [h1]
          exact bmmLe_trans
            (bmmMul_mono (bmmMul_mono (bmmMul_mono (bmmMul_mono hAAs (bmmLe_refl B))
              (bmmLe_refl E)) (bmmLe_refl C)) (bmmLe_refl As))
            (bmmLe_or_right _ _)
        · have h1 : bmmMul B S₂₁ =
              bmmMul (bmmMul (bmmMul (bmmMul (bmmId m) B) E) C) As := by
            simp only [S₂₁, bmmMul_id_left, bmmMul_assoc]
          rw [h1]
          exact bmmLe_trans
            (bmmMul_mono (bmmMul_mono (bmmMul_mono (bmmMul_mono (bmmId_le_bmmStar A)
              (bmmLe_refl B)) (bmmLe_refl E)) (bmmLe_refl C)) (bmmLe_refl As))
            (bmmLe_or_right _ _)
      · -- Block (1, 2): `A ⊗ S₁₂ ∨ B ⊗ E ≤ S₁₂`
        refine bmmOr_le ?_ ?_
        · have h1 : bmmMul A S₁₂ = bmmMul (bmmMul (bmmMul A As) B) E := by
            simp only [S₁₂, bmmMul_assoc]
          rw [h1]
          exact bmmMul_mono (bmmMul_mono hAAs (bmmLe_refl B)) (bmmLe_refl E)
        · have h1 : bmmMul B E = bmmMul (bmmMul (bmmId m) B) E := by
            simp only [bmmMul_id_left]
          rw [h1]
          exact bmmMul_mono (bmmMul_mono (bmmId_le_bmmStar A) (bmmLe_refl B)) (bmmLe_refl E)
      · -- Block (2, 1): `C ⊗ S₁₁ ∨ D ⊗ S₂₁ ≤ S₂₁`
        refine bmmOr_le ?_ ?_
        · rw [bmmMul_or_left]
          refine bmmOr_le ?_ ?_
          · have h1 : bmmMul C As = bmmMul (bmmMul (bmmId k) C) As := by
              simp only [bmmMul_id_left]
            rw [h1]
            exact bmmMul_mono (bmmMul_mono hIE (bmmLe_refl C)) (bmmLe_refl As)
          · have h1 : bmmMul C (bmmMul (bmmMul (bmmMul (bmmMul As B) E) C) As) =
                bmmMul (bmmMul (bmmMul (bmmMul (bmmMul C As) B) E) C) As := by
              simp only [bmmMul_assoc]
            rw [h1]
            exact bmmMul_mono (bmmMul_mono hCAsBE (bmmLe_refl C)) (bmmLe_refl As)
        · have h1 : bmmMul D S₂₁ = bmmMul (bmmMul (bmmMul D E) C) As := by
            simp only [S₂₁, bmmMul_assoc]
          rw [h1]
          exact bmmMul_mono (bmmMul_mono hDE (bmmLe_refl C)) (bmmLe_refl As)
      · -- Block (2, 2): `C ⊗ S₁₂ ∨ D ⊗ E ≤ E`
        refine bmmOr_le ?_ hDE
        have h1 : bmmMul C S₁₂ = bmmMul (bmmMul (bmmMul C As) B) E := by
          simp only [S₁₂, bmmMul_assoc]
        rw [h1]
        exact hCAsBE
    have hfinal := bmmStar_induct_left hIS hMS
    simpa using hfinal
  · -- Direction 2: `S ≤ M*` by reading off block inequalities from `I ≤ M*`, `M ≤ M*`, `M* ⊗ M* = M*`
    set X := topLeft (bmmStar M)
    set Y := topRight (bmmStar M)
    set Z := botLeft (bmmStar M)
    set W := botRight (bmmStar M)
    have hMstar_split : bmmStar M = block2x2 X Y Z W := (block2x2_split (bmmStar M)).symm
    have hI_le : bmmLe (bmmId (m + k)) (block2x2 X Y Z W) := by
      rw [← hMstar_split]; exact bmmId_le_bmmStar M
    rw [← block2x2_id m k, block2x2_le_iff] at hI_le
    obtain ⟨hIX, _, _, hIW⟩ := hI_le
    have hM_le : bmmLe (block2x2 A B C D) (block2x2 X Y Z W) := by
      rw [← hMstar_split]; exact bmmSelf_le_bmmStar M
    rw [block2x2_le_iff] at hM_le
    obtain ⟨hAX, hBY, hCZ, hDW⟩ := hM_le
    have hMul_le : bmmLe (bmmMul (block2x2 X Y Z W) (block2x2 X Y Z W)) (block2x2 X Y Z W) := by
      rw [← hMstar_split, bmmStar_mul_self]; exact bmmLe_refl _
    rw [block2x2_mul, block2x2_le_iff] at hMul_le
    obtain ⟨hXX_YZ, hXY_YW, hZX_WZ, hZY_WW⟩ := hMul_le
    have hXX : bmmLe (bmmMul X X) X := bmmLe_trans (bmmLe_or_left _ _) hXX_YZ
    have hYZ : bmmLe (bmmMul Y Z) X := bmmLe_trans (bmmLe_or_right _ _) hXX_YZ
    have hXY : bmmLe (bmmMul X Y) Y := bmmLe_trans (bmmLe_or_left _ _) hXY_YW
    have hYW : bmmLe (bmmMul Y W) Y := bmmLe_trans (bmmLe_or_right _ _) hXY_YW
    have hZX : bmmLe (bmmMul Z X) Z := bmmLe_trans (bmmLe_or_left _ _) hZX_WZ
    have hWZ : bmmLe (bmmMul W Z) Z := bmmLe_trans (bmmLe_or_right _ _) hZX_WZ
    have hZY : bmmLe (bmmMul Z Y) W := bmmLe_trans (bmmLe_or_left _ _) hZY_WW
    have hWW : bmmLe (bmmMul W W) W := bmmLe_trans (bmmLe_or_right _ _) hZY_WW
    -- `As ≤ X`
    have hAsX : bmmLe As X := by
      have h := bmmStar_induct_left (A := A) (B := bmmId m) (X := X) hIX
        (bmmLe_trans (bmmMul_mono hAX (bmmLe_refl X)) hXX)
      simpa using h
    -- `C ⊗ As ≤ Z`, hence `C ⊗ As ⊗ B ≤ W`
    have hCAsZ : bmmLe (bmmMul C As) Z :=
      bmmLe_trans (bmmMul_mono hCZ hAsX) hZX
    have hCAsBW : bmmLe (bmmMul (bmmMul C As) B) W :=
      bmmLe_trans (bmmMul_mono hCAsZ hBY) hZY
    -- `E ≤ W`
    have hEW : bmmLe E W := by
      have h := bmmStar_induct_left (A := bmmOr D (bmmMul (bmmMul C As) B))
        (B := bmmId k) (X := W) hIW
        (bmmLe_trans (bmmMul_mono (bmmOr_le hDW hCAsBW) (bmmLe_refl W)) hWW)
      simpa using h
    -- Remaining three blocks: `S₁₂ ≤ Y`, `S₂₁ ≤ Z`, `S₁₁ ≤ X`
    have hAsBY : bmmLe (bmmMul As B) Y :=
      bmmLe_trans (bmmMul_mono hAsX hBY) hXY
    have hS12 : bmmLe S₁₂ Y :=
      bmmLe_trans (bmmMul_mono hAsBY hEW) hYW
    have hS21 : bmmLe S₂₁ Z := by
      have h1 : S₂₁ = bmmMul E (bmmMul C As) := by simp only [S₂₁, bmmMul_assoc]
      rw [h1]
      exact bmmLe_trans (bmmMul_mono hEW hCAsZ) hWZ
    have hS11 : bmmLe S₁₁ X := by
      refine bmmOr_le hAsX ?_
      have h1 : bmmMul (bmmMul (bmmMul (bmmMul As B) E) C) As = bmmMul S₁₂ (bmmMul C As) := by
        simp only [S₁₂, bmmMul_assoc]
      rw [h1]
      exact bmmLe_trans (bmmMul_mono hS12 hCAsZ) hYZ
    rw [hMstar_split, block2x2_le_iff]
    exact ⟨hS11, hS12, hS21, hEW⟩

/-! ## Section 4: Boolean-to-Integer and Natural-Number Ring Reduction -/

/-- Embed a Boolean value into `ℤ` (`false ↦ 0`, `true ↦ 1`). -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- Embed a Boolean value into `ℕ` (`false ↦ 0`, `true ↦ 1`). -/
def boolToNat (b : Bool) : ℕ := if b then 1 else 0

/-- Lift an `m × n` Boolean matrix to an integer matrix with `{0, 1}` entries. -/
def matToInt {m n : ℕ} (A : BoolRect m n) : Fin m → Fin n → ℤ :=
  fun i j => boolToInt (A i j)

/-- Lift an `m × n` Boolean matrix to a natural-number matrix with `{0, 1}` entries. -/
def matToNat {m n : ℕ} (A : BoolRect m n) : Fin m → Fin n → ℕ :=
  fun i j => boolToNat (A i j)

/-- Standard integer matrix multiplication `(X · Y)_{i,j} = ∑_k X_{i,k} * Y_{k,j}`. -/
def intMatMul {m p n : ℕ} (X : Fin m → Fin p → ℤ) (Y : Fin p → Fin n → ℤ) :
    Fin m → Fin n → ℤ :=
  fun i j => ∑ k : Fin p, X i k * Y k j

/-- Standard natural-number matrix multiplication `(X · Y)_{i,j} = ∑_k X_{i,k} * Y_{k,j}`. -/
def natMatMul {m p n : ℕ} (X : Fin m → Fin p → ℕ) (Y : Fin p → Fin n → ℕ) :
    Fin m → Fin n → ℕ :=
  fun i j => ∑ k : Fin p, X i k * Y k j

/-- Every product of `{0, 1}`-valued integer entries is non-negative. -/
theorem boolToInt_mul_nonneg (a b : Bool) : 0 ≤ boolToInt a * boolToInt b := by
  cases a <;> cases b <;> decide

/-- Every product of `{0, 1}`-valued integer entries is at most `1`. -/
theorem boolToInt_mul_le_one (a b : Bool) : boolToInt a * boolToInt b ≤ 1 := by
  cases a <;> cases b <;> decide

/-- `boolToInt a * boolToInt b > 0` iff `a = true ∧ b = true`. -/
theorem boolToInt_mul_pos_iff (a b : Bool) :
    0 < boolToInt a * boolToInt b ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-- Entrywise bounds on the integer matrix product of `{0, 1}` matrices:
`0 ≤ (toInt A · toInt B)_{i,j} ≤ p`. -/
theorem intMatMul_bounds {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n)
    (i : Fin m) (j : Fin n) :
    0 ≤ intMatMul (matToInt A) (matToInt B) i j ∧
      intMatMul (matToInt A) (matToInt B) i j ≤ (p : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun k _ => boolToInt_mul_nonneg (A i k) (B k j)
  · calc intMatMul (matToInt A) (matToInt B) i j
        ≤ ∑ _k : Fin p, (1 : ℤ) :=
          Finset.sum_le_sum fun k _ => boolToInt_mul_le_one (A i k) (B k j)
      _ = (p : ℤ) := by simp

/-- **Boolean-to-Integer Ring Matrix Multiplication Reduction (`bmm_via_int_matmul`):**
`(A ⊗ B)_{i,j} = true ↔ (matToInt A · matToInt B)_{i,j} > 0`.
Any fast ring matrix multiplication algorithm (e.g. Strassen's `O(n^{\log_2 7})` algorithm over
`ℤ`) therefore computes Boolean matrix multiplication with the same asymptotic arithmetic cost
followed by `m · n` positivity tests. -/
theorem bmm_via_int_matmul {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n)
    (i : Fin m) (j : Fin n) :
    bmmMul A B i j = true ↔ 0 < intMatMul (matToInt A) (matToInt B) i j := by
  rw [bmmMul_iff]
  unfold intMatMul matToInt
  constructor
  · rintro ⟨k, hA, hB⟩
    have hpos : 0 < boolToInt (A i k) * boolToInt (B k j) :=
      (boolToInt_mul_pos_iff _ _).mpr ⟨hA, hB⟩
    have hle : boolToInt (A i k) * boolToInt (B k j) ≤
        ∑ t : Fin p, boolToInt (A i t) * boolToInt (B t j) :=
      Finset.single_le_sum (fun t _ => boolToInt_mul_nonneg (A i t) (B t j)) (Finset.mem_univ k)
    linarith
  · intro hpos
    by_contra hall
    push Not at hall
    have hzero : ∀ k : Fin p, boolToInt (A i k) * boolToInt (B k j) = 0 := by
      intro k
      cases ha : A i k
      · simp [boolToInt]
      · have hb : B k j = false := Bool.eq_false_iff.mpr (hall k ha)
        simp [boolToInt, hb]
    have hsum : ∑ k : Fin p, boolToInt (A i k) * boolToInt (B k j) = 0 :=
      Finset.sum_eq_zero fun k _ => hzero k
    linarith

/-- Functional form of `bmm_via_int_matmul`: `bmmMul A B` equals entrywise positivity of the
integer matrix product. -/
theorem bmm_eq_pos_intMatMul {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n) :
    bmmMul A B = fun i j => decide (0 < intMatMul (matToInt A) (matToInt B) i j) := by
  apply boolRect_ext_iff
  intro i j
  simp [bmm_via_int_matmul]

/-- Natural-number analogue of `bmm_via_int_matmul`: `(A ⊗ B)_{i,j} = true` iff the `{0, 1}`
natural-number matrix product entry is positive, and every entry is bounded by `p`. -/
theorem bmm_via_nat_matmul {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n)
    (i : Fin m) (j : Fin n) :
    (bmmMul A B i j = true ↔ 0 < natMatMul (matToNat A) (matToNat B) i j) ∧
      natMatMul (matToNat A) (matToNat B) i j ≤ p := by
  have hcast : ((natMatMul (matToNat A) (matToNat B) i j : ℕ) : ℤ) =
      intMatMul (matToInt A) (matToInt B) i j := by
    unfold natMatMul intMatMul matToNat matToInt
    have hsum : ∀ (s : Finset (Fin p)),
        ((∑ k ∈ s, boolToNat (A i k) * boolToNat (B k j) : ℕ) : ℤ) =
          ∑ k ∈ s, boolToInt (A i k) * boolToInt (B k j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Nat.cast_add, ih]
        cases A i a <;> cases B a j <;> simp [boolToNat, boolToInt]
    exact hsum Finset.univ
  constructor
  · rw [bmm_via_int_matmul, ← hcast]
    exact Nat.cast_pos
  · have hle := (intMatMul_bounds A B i j).2
    rw [← hcast] at hle
    exact_mod_cast hle

end PNP.FM71

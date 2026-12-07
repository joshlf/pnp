/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sipser (1983) Linear Hash Coding Lemma: Core Combinatorics

This module formalizes the finite combinatorial heart of Michael Sipser,
*"A complexity theoretic approach to randomness"*, *Proceedings of the Fifteenth Annual ACM
Symposium on Theory of Computing (STOC '83)*, pp. 330–335 (April 1983),
`doi:10.1145/800061.808762`: universal hashing by random linear maps over `GF(2)`.

## Main Components

1. **Concrete `GF(2)` linear hash maps (Section 1).** Boolean vectors `BinVec m`, Boolean
   matrices `BinMat k m`, the XOR inner product `dotBit`, and the matrix-vector product
   `applyBinMat`, together with linearity in the vector argument (`dotBit_vecXor`,
   `applyBinMat_vecXor`) and the column-flip pivot identity (`applyBinMat_flipCol`).
2. **Exact uniformity and collision counting (Section 2).** For every nonzero vector `d` and
   every target `v`, exactly `2 ^ (k * m - k)` matrices satisfy `H d = v`
   (`card_binMat_apply_eq`); consequently any two distinct vectors collide under exactly
   `2 ^ (k * m - k)` matrices (`card_binMat_collide`, `two_pow_mul_card_binMat_collide`).
3. **Isolation and Sipser's Coding Lemma (Section 3).** `Isolates H S x` says that `H` separates
   `x` from every other element of `S`; `FamilyIsolates Hs S` says that every element of `S` is
   isolated by some member of the family. `sipser83_coding_lemma` proves that every set of at
   most `2 ^ (k - 1)` vectors is isolated by some family of `k` matrices of shape `k × m`;
   `two_pow_mul_card_nonIsolatingFamilies_le` is the quantitative form (all but an
   `|S| / 2 ^ l` fraction of `l`-families isolate `S`).
4. **Converse pigeonhole bound (Section 4).** `sipser83_large_set_collision` proves that no
   family of `l` matrices with `k` output bits isolates a set of more than `l * 2 ^ k` vectors.

All counting is carried out over `ℕ` with explicit finite sets; no measure theory or real analysis
is used.
-/

set_option autoImplicit false

namespace PNP.Sipser83

/-! ## Section 1: Concrete `GF(2)` Vectors, Matrices, and Linear Hash Maps -/

/-- Boolean column vectors of dimension `m`, viewed as elements of `GF(2)^m`. -/
abbrev BinVec (m : Nat) : Type := Fin m → Bool

/-- Boolean matrices with `k` rows and `m` columns, viewed as linear maps `GF(2)^m → GF(2)^k`. -/
abbrev BinMat (k m : Nat) : Type := Fin k → Fin m → Bool

/-- Exclusive-or is commutative, as required for order-independent finite folds. -/
instance xorCommutative : Std.Commutative (xor : Bool → Bool → Bool) := ⟨Bool.xor_comm⟩

/-- Exclusive-or is associative, as required for order-independent finite folds. -/
instance xorAssociative : Std.Associative (xor : Bool → Bool → Bool) := ⟨Bool.xor_assoc⟩

/-- The `GF(2)` sum (iterated exclusive-or) of a finite family of bits. -/
def xorSum {m : Nat} (f : Fin m → Bool) : Bool :=
  Finset.univ.fold xor false f

/-- The `GF(2)` sum of the all-`false` family is `false`. -/
@[simp] theorem xorSum_false {m : Nat} : xorSum (fun _ : Fin m => false) = false := by
  unfold xorSum
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha, ih]; rfl

/-- The `GF(2)` sum is additive: it commutes with pointwise exclusive-or. -/
theorem xorSum_xor {m : Nat} (f g : Fin m → Bool) :
    xorSum (fun j => xor (f j) (g j)) = xor (xorSum f) (xorSum g) := by
  unfold xorSum
  have h := Finset.fold_op_distrib (op := xor) (s := (Finset.univ : Finset (Fin m)))
    (f := f) (g := g) (b₁ := false) (b₂ := false)
  simpa using h

/-- The `GF(2)` sum of a family supported on a single index `j₀` is the bit at `j₀`. -/
theorem xorSum_single {m : Nat} (j₀ : Fin m) (b : Bool) :
    xorSum (fun j => if j = j₀ then b else false) = b := by
  unfold xorSum
  have hins : (Finset.univ : Finset (Fin m)) = insert j₀ (Finset.univ.erase j₀) := by
    simp
  rw [hins, Finset.fold_insert (Finset.notMem_erase j₀ _)]
  have hc : (Finset.univ.erase j₀).fold xor false (fun j => if j = j₀ then b else false) =
      (Finset.univ.erase j₀).fold xor false (fun _ => false) :=
    Finset.fold_congr (fun j hj => by simp [Finset.ne_of_mem_erase hj])
  rw [hc]
  have hz : (Finset.univ.erase j₀).fold xor false (fun _ : Fin m => false) = false := by
    induction (Finset.univ.erase j₀) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha, ih]; rfl
  rw [hz]
  simp

/-- The `GF(2)` inner product `⟨a, x⟩ = ⊕_j (a j ∧ x j)` of two Boolean vectors. -/
def dotBit {m : Nat} (a x : BinVec m) : Bool :=
  xorSum (fun j => a j && x j)

/-- Pointwise exclusive-or (vector addition in `GF(2)^m`). -/
def vecXor {m : Nat} (x y : BinVec m) : BinVec m := fun j => xor (x j) (y j)

/-- The all-`false` vector (the zero of `GF(2)^m`). -/
def zeroVec (m : Nat) : BinVec m := fun _ => false

/-- Vector addition in `GF(2)^m` is self-inverse: `x ⊕ x = 0`. -/
@[simp] theorem vecXor_self {m : Nat} (x : BinVec m) : vecXor x x = zeroVec m := by
  funext j
  simp [vecXor, zeroVec]

/-- Adding the zero vector on the left is the identity. -/
@[simp] theorem zeroVec_vecXor {m : Nat} (x : BinVec m) : vecXor (zeroVec m) x = x := by
  funext j
  simp [vecXor, zeroVec]

/-- Two vectors have zero difference exactly when they are equal. -/
theorem vecXor_eq_zero_iff {m : Nat} (x y : BinVec m) : vecXor x y = zeroVec m ↔ x = y := by
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    simp only [vecXor, zeroVec] at hj
    cases hx : x j <;> cases hy : y j <;> simp [hx, hy] at hj ⊢
  · rintro rfl
    exact vecXor_self x

/-- A vector different from zero has a coordinate equal to `true` (a pivot). -/
theorem exists_true_of_ne_zeroVec {m : Nat} {d : BinVec m} (hd : d ≠ zeroVec m) :
    ∃ j₀ : Fin m, d j₀ = true := by
  by_contra h
  push Not at h
  exact hd (funext fun j => by simpa [zeroVec] using h j)

/-- Linearity of the `GF(2)` inner product in its second argument. -/
theorem dotBit_vecXor {m : Nat} (a x y : BinVec m) :
    dotBit a (vecXor x y) = xor (dotBit a x) (dotBit a y) := by
  unfold dotBit vecXor
  rw [← xorSum_xor]
  congr 1
  funext j
  cases a j <;> cases x j <;> cases y j <;> rfl

/-- The inner product with the all-`false` row vanishes. -/
@[simp] theorem dotBit_zero_left {m : Nat} (x : BinVec m) : dotBit (zeroVec m) x = false := by
  simp [dotBit, zeroVec]

/-- Flipping the pivot coordinate `j₀` of a row by the bit `c` changes its inner product with any
vector `d` having `d j₀ = true` by exactly `c`. -/
theorem dotBit_flip {m : Nat} (j₀ : Fin m) (a d : BinVec m) (c : Bool) (hd : d j₀ = true) :
    dotBit (fun j => if j = j₀ then xor (a j) c else a j) d = xor (dotBit a d) c := by
  unfold dotBit
  have hfun : (fun j => (if j = j₀ then xor (a j) c else a j) && d j) =
      fun j => xor (a j && d j) (if j = j₀ then c else false) := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp only [ite_true, hd]
      cases a j <;> cases c <;> rfl
    · simp [h]
  rw [hfun, xorSum_xor, xorSum_single]

/-- The linear hash map `x ↦ H x` over `GF(2)` determined by the matrix `H`: output bit `r` is
the XOR inner product of row `r` with `x`. -/
def applyBinMat {k m : Nat} (H : BinMat k m) (x : BinVec m) : BinVec k :=
  fun r => dotBit (H r) x

/-- The all-`false` matrix. -/
def zeroMat (k m : Nat) : BinMat k m := fun _ _ => false

/-- The zero matrix sends every vector to the zero vector. -/
@[simp] theorem applyBinMat_zeroMat {k m : Nat} (x : BinVec m) :
    applyBinMat (zeroMat k m) x = zeroVec k := by
  funext r
  exact dotBit_zero_left x

/-- Linearity of the hash map: `H (x ⊕ y) = H x ⊕ H y`. -/
theorem applyBinMat_vecXor {k m : Nat} (H : BinMat k m) (x y : BinVec m) :
    applyBinMat H (vecXor x y) = vecXor (applyBinMat H x) (applyBinMat H y) := by
  funext r
  exact dotBit_vecXor (H r) x y

/-- Two vectors collide under `H` exactly when `H` annihilates their difference. -/
theorem applyBinMat_eq_iff {k m : Nat} (H : BinMat k m) (x y : BinVec m) :
    applyBinMat H x = applyBinMat H y ↔ applyBinMat H (vecXor x y) = zeroVec k := by
  rw [applyBinMat_vecXor, vecXor_eq_zero_iff]

/-- Two vectors are separated by `H` exactly when some row of `H` has inner product `true` with
their difference. This row-wise form is what a polynomial-time verifier evaluates. -/
theorem applyBinMat_ne_iff {k m : Nat} (H : BinMat k m) (x y : BinVec m) :
    applyBinMat H x ≠ applyBinMat H y ↔ ∃ r : Fin k, dotBit (H r) (vecXor x y) = true := by
  rw [Ne, applyBinMat_eq_iff]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    exact h (funext fun r => by simpa [applyBinMat, zeroVec] using hno r)
  · rintro ⟨r, hr⟩ h
    have hr' := congrFun h r
    simp [applyBinMat, zeroVec, hr] at hr'

/-- Adds the column vector `c` to column `j₀` of the matrix `H` (the pivot operation). -/
def flipCol {k m : Nat} (j₀ : Fin m) (c : BinVec k) (H : BinMat k m) : BinMat k m :=
  fun r j => if j = j₀ then xor (H r j) (c r) else H r j

/-- The pivot operation is an involution. -/
@[simp] theorem flipCol_flipCol {k m : Nat} (j₀ : Fin m) (c : BinVec k) (H : BinMat k m) :
    flipCol j₀ c (flipCol j₀ c H) = H := by
  funext r j
  unfold flipCol
  by_cases h : j = j₀
  · simp [h]
  · simp [h]

/-- **Pivot identity.** If `d j₀ = true`, adding `c` to column `j₀` shifts the hash value of `d`
by exactly `c`. -/
theorem applyBinMat_flipCol {k m : Nat} (j₀ : Fin m) (c : BinVec k) (H : BinMat k m)
    (d : BinVec m) (hd : d j₀ = true) :
    applyBinMat (flipCol j₀ c H) d = vecXor (applyBinMat H d) c := by
  funext r
  exact dotBit_flip j₀ (H r) d (c r) hd

/-! ## Section 2: Exact Uniformity and Collision Counting -/

/-- There are exactly `2 ^ (k * m)` Boolean matrices of shape `k × m`. -/
theorem card_binMat (k m : Nat) : Fintype.card (BinMat k m) = 2 ^ (k * m) := by
  simp only [BinMat, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_mul, Nat.mul_comm]

/-- There are exactly `2 ^ k` Boolean vectors of dimension `k`. -/
theorem card_binVec (k : Nat) : Fintype.card (BinVec k) = 2 ^ k := by
  simp [BinVec]

/-- The set of matrices sending the vector `d` to the target `v`. -/
def applyFiber (k : Nat) {m : Nat} (d : BinVec m) (v : BinVec k) : Finset (BinMat k m) :=
  Finset.univ.filter (fun H => applyBinMat H d = v)

/-- For a vector `d` with pivot `j₀`, the pivot operation is a bijection between the fiber over
any target `v` and the kernel fiber over zero. -/
theorem card_applyFiber_eq_zero {k m : Nat} (d : BinVec m) (j₀ : Fin m) (hd : d j₀ = true)
    (v : BinVec k) : (applyFiber k d v).card = (applyFiber k d (zeroVec k)).card := by
  refine Finset.card_nbij' (flipCol j₀ v) (flipCol j₀ v) ?_ ?_ ?_ ?_
  · intro H hH
    have hH' : applyBinMat H d = v := by simpa [applyFiber] using hH
    have : applyBinMat (flipCol j₀ v H) d = zeroVec k := by
      rw [applyBinMat_flipCol j₀ v H d hd, hH', vecXor_self]
    simpa [applyFiber] using this
  · intro H hH
    have hH' : applyBinMat H d = zeroVec k := by simpa [applyFiber] using hH
    have : applyBinMat (flipCol j₀ v H) d = v := by
      rw [applyBinMat_flipCol j₀ v H d hd, hH', zeroVec_vecXor]
    simpa [applyFiber] using this
  · intro H _
    exact flipCol_flipCol j₀ v H
  · intro H _
    exact flipCol_flipCol j₀ v H

/-- **Exact uniformity (multiplicative form).** For every nonzero `d` and every target `v`,
the fiber `{H | H d = v}` is exactly a `2 ^ (-k)` fraction of all `k × m` matrices. -/
theorem two_pow_mul_card_applyFiber {k m : Nat} {d : BinVec m} (hd : d ≠ zeroVec m)
    (v : BinVec k) : 2 ^ k * (applyFiber k d v).card = 2 ^ (k * m) := by
  obtain ⟨j₀, hj₀⟩ := exists_true_of_ne_zeroVec hd
  have hsum : (Finset.univ : Finset (BinMat k m)).card =
      ∑ v' : BinVec k, (applyFiber k d v').card :=
    Finset.card_eq_sum_card_fiberwise (fun H _ => Finset.mem_univ (applyBinMat H d))
  have hall : ∀ v' : BinVec k, (applyFiber k d v').card = (applyFiber k d v).card := fun v' =>
    (card_applyFiber_eq_zero d j₀ hj₀ v').trans (card_applyFiber_eq_zero d j₀ hj₀ v).symm
  rw [Finset.card_univ, card_binMat] at hsum
  rw [hsum, Finset.sum_congr rfl (fun v' _ => hall v'), Finset.sum_const, Finset.card_univ,
    card_binVec, Nat.nsmul_eq_mul]

/-- **Exact uniformity.** For every nonzero `d` and every target `v`, exactly `2 ^ (k * m - k)`
matrices `H` satisfy `H d = v`: the hash value of a fixed nonzero vector is uniformly distributed. -/
theorem card_binMat_apply_eq {k m : Nat} {d : BinVec m} (hd : d ≠ zeroVec m) (v : BinVec k) :
    (applyFiber k d v).card = 2 ^ (k * m - k) := by
  obtain ⟨j₀, _⟩ := exists_true_of_ne_zeroVec hd
  have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
  have hk : k ≤ k * m := Nat.le_mul_of_pos_right k hm
  have h := two_pow_mul_card_applyFiber hd v
  have hsplit : 2 ^ (k * m) = 2 ^ k * 2 ^ (k * m - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hsplit] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) h

/-- The set of matrices under which the vectors `x` and `y` collide. -/
def collideSet (k : Nat) {m : Nat} (x y : BinVec m) : Finset (BinMat k m) :=
  Finset.univ.filter (fun H => applyBinMat H x = applyBinMat H y)

/-- Colliding matrices are exactly the matrices annihilating the difference `x ⊕ y`. -/
theorem collideSet_eq_applyFiber (k : Nat) {m : Nat} (x y : BinVec m) :
    collideSet k x y = applyFiber k (vecXor x y) (zeroVec k) := by
  ext H
  simp [collideSet, applyFiber, applyBinMat_eq_iff]

/-- **Uniform collision counting (multiplicative form).** For distinct `x ≠ y`,
`2 ^ k * |{H | H x = H y}| = |BinMat k m|`. -/
theorem two_pow_mul_card_binMat_collide {k m : Nat} {x y : BinVec m} (hxy : x ≠ y) :
    2 ^ k * (collideSet k x y).card = 2 ^ (k * m) := by
  rw [collideSet_eq_applyFiber]
  exact two_pow_mul_card_applyFiber (fun h => hxy ((vecXor_eq_zero_iff x y).mp h)) _

/-- **Uniform collision counting (`card_binMat_collide`).** For any two distinct vectors
`x ≠ y`, the number of `k × m` matrices `H` with `H x = H y` is exactly `2 ^ (k * m - k)`. -/
theorem card_binMat_collide {k m : Nat} {x y : BinVec m} (hxy : x ≠ y) :
    (collideSet k x y).card = 2 ^ (k * m - k) := by
  rw [collideSet_eq_applyFiber]
  exact card_binMat_apply_eq (fun h => hxy ((vecXor_eq_zero_iff x y).mp h)) _

/-! ## Section 3: Isolation and Sipser's Coding Lemma -/

/-- **Isolation.** The matrix `H` isolates `x` within `S` when no other element of `S` has the
same hash value as `x`. -/
def Isolates {k m : Nat} (H : BinMat k m) (S : Finset (BinVec m)) (x : BinVec m) : Prop :=
  ∀ y ∈ S, y ≠ x → applyBinMat H x ≠ applyBinMat H y

/-- Isolation is decidable: it is a finite conjunction of decidable disequalities. -/
instance isolatesDecidable {k m : Nat} (H : BinMat k m) (S : Finset (BinVec m)) (x : BinVec m) :
    Decidable (Isolates H S x) := by
  unfold Isolates
  infer_instance

/-- **Family isolation.** The family `Hs` isolates `S` when every element of `S` is isolated
within `S` by at least one member of the family. -/
def FamilyIsolates {l k m : Nat} (Hs : Fin l → BinMat k m) (S : Finset (BinVec m)) : Prop :=
  ∀ x ∈ S, ∃ i : Fin l, Isolates (Hs i) S x

/-- Family isolation is decidable. -/
instance familyIsolatesDecidable {l k m : Nat} (Hs : Fin l → BinMat k m)
    (S : Finset (BinVec m)) : Decidable (FamilyIsolates Hs S) := by
  unfold FamilyIsolates
  infer_instance

/-- An isolating hash value identifies its element: if `H` isolates `x` within `S`, then `x` is
the only element of `S` with hash value `H x`. -/
theorem Isolates.eq_of_apply_eq {k m : Nat} {H : BinMat k m} {S : Finset (BinVec m)}
    {x y : BinVec m} (h : Isolates H S x) (hy : y ∈ S)
    (heq : applyBinMat H y = applyBinMat H x) : y = x := by
  by_contra hne
  exact h y hy hne heq.symm

/-- Isolation is antitone in the ambient set. -/
theorem Isolates.mono {k m : Nat} {H : BinMat k m} {S T : Finset (BinVec m)} {x : BinVec m}
    (h : Isolates H T x) (hST : S ⊆ T) : Isolates H S x :=
  fun y hy hne => h y (hST hy) hne

/-- Every family isolates the empty set. -/
theorem familyIsolates_empty {l k m : Nat} (Hs : Fin l → BinMat k m) :
    FamilyIsolates Hs (∅ : Finset (BinVec m)) := by
  intro x hx
  simp at hx

/-- The matrices that fail to isolate `x` within `S`. -/
def badHashes (k : Nat) {m : Nat} (S : Finset (BinVec m)) (x : BinVec m) : Finset (BinMat k m) :=
  Finset.univ.filter (fun H => ¬ Isolates H S x)

/-- A matrix failing to isolate `x` collides `x` with some other element of `S`. -/
theorem badHashes_subset_biUnion (k : Nat) {m : Nat} (S : Finset (BinVec m)) (x : BinVec m) :
    badHashes k S x ⊆ (S.erase x).biUnion (fun y => collideSet k x y) := by
  intro H hH
  have hH' : ¬ Isolates H S x := by simpa [badHashes] using hH
  unfold Isolates at hH'
  push Not at hH'
  obtain ⟨y, hyS, hne, heq⟩ := hH'
  refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hne, hyS⟩, ?_⟩
  simpa [collideSet] using heq

/-- **Union bound.** For `x ∈ S`, the matrices failing to isolate `x` number at most
`(|S| - 1) * 2 ^ (k * m - k)`; stated multiplicatively. -/
theorem two_pow_mul_card_badHashes_le {k m : Nat} {S : Finset (BinVec m)} {x : BinVec m}
    (hx : x ∈ S) : 2 ^ k * (badHashes k S x).card ≤ (S.card - 1) * 2 ^ (k * m) := by
  calc 2 ^ k * (badHashes k S x).card
      ≤ 2 ^ k * ∑ y ∈ S.erase x, (collideSet k x y).card :=
        Nat.mul_le_mul_left _
          ((Finset.card_le_card (badHashes_subset_biUnion k S x)).trans Finset.card_biUnion_le)
    _ = ∑ y ∈ S.erase x, 2 ^ k * (collideSet k x y).card := Finset.mul_sum _ _ _
    _ = ∑ _y ∈ S.erase x, 2 ^ (k * m) :=
        Finset.sum_congr rfl (fun y hy =>
          two_pow_mul_card_binMat_collide (Finset.ne_of_mem_erase hy).symm)
    _ = (S.card - 1) * 2 ^ (k * m) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, Nat.nsmul_eq_mul]

/-- If `|S| ≤ 2 ^ (k - 1)` (stated as `2 * |S| ≤ 2 ^ k`), then for each `x ∈ S` at most half of
all `k × m` matrices fail to isolate `x`. -/
theorem two_mul_card_badHashes_le {k m : Nat} {S : Finset (BinVec m)} {x : BinVec m}
    (hx : x ∈ S) (hS : 2 * S.card ≤ 2 ^ k) :
    2 * (badHashes k S x).card ≤ 2 ^ (k * m) := by
  have h := two_pow_mul_card_badHashes_le (k := k) hx
  have hle : 2 * (S.card - 1) ≤ 2 ^ k := by omega
  have h2 : 2 ^ k * (2 * (badHashes k S x).card) ≤ 2 ^ k * 2 ^ (k * m) := by
    calc 2 ^ k * (2 * (badHashes k S x).card)
        = 2 * (2 ^ k * (badHashes k S x).card) := by ring
      _ ≤ 2 * ((S.card - 1) * 2 ^ (k * m)) := Nat.mul_le_mul_left _ h
      _ = (2 * (S.card - 1)) * 2 ^ (k * m) := by ring
      _ ≤ 2 ^ k * 2 ^ (k * m) := Nat.mul_le_mul_right _ hle
  exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos k)

/-- The families of `l` matrices none of whose members isolates `x` within `S`. -/
def badFamilies (l k : Nat) {m : Nat} (S : Finset (BinVec m)) (x : BinVec m) :
    Finset (Fin l → BinMat k m) :=
  Fintype.piFinset (fun _ => badHashes k S x)

/-- Independent choices multiply: exactly `|badHashes| ^ l` families fail on all `l` members. -/
theorem card_badFamilies (l k : Nat) {m : Nat} (S : Finset (BinVec m)) (x : BinVec m) :
    (badFamilies l k S x).card = (badHashes k S x).card ^ l := by
  simp [badFamilies, Fintype.card_piFinset]

/-- The families of `l` matrices that fail to isolate `S`. -/
def nonIsolatingFamilies (l k : Nat) {m : Nat} (S : Finset (BinVec m)) :
    Finset (Fin l → BinMat k m) :=
  Finset.univ.filter (fun Hs => ¬ FamilyIsolates Hs S)

/-- A family failing to isolate `S` fails, in all of its members, on some single `x ∈ S`. -/
theorem nonIsolatingFamilies_subset_biUnion (l k : Nat) {m : Nat} (S : Finset (BinVec m)) :
    nonIsolatingFamilies l k S ⊆ S.biUnion (fun x => badFamilies l k S x) := by
  intro Hs hHs
  have hHs' : ¬ FamilyIsolates Hs S := by simpa [nonIsolatingFamilies] using hHs
  unfold FamilyIsolates at hHs'
  push Not at hHs'
  obtain ⟨x, hx, hall⟩ := hHs'
  refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
  simpa [badFamilies, badHashes, Fintype.mem_piFinset] using hall

/-- **Quantitative Coding Lemma.** If `|S| ≤ 2 ^ (k - 1)`, then at most an `|S| / 2 ^ l` fraction
of all families of `l` linear hash maps `GF(2)^m → GF(2)^k` fail to isolate `S`: a uniformly
random family isolates `S` except with probability `|S| / 2 ^ l`. Each `x ∈ S` is missed by at
most half of all matrices, hence by at most a `2 ^ (-l)` fraction of all `l`-families, and the
union bound over `x ∈ S` gives the claim. -/
theorem two_pow_mul_card_nonIsolatingFamilies_le {l k m : Nat} (S : Finset (BinVec m))
    (h1 : 2 * S.card ≤ 2 ^ k) :
    2 ^ l * (nonIsolatingFamilies l k S).card ≤ S.card * (2 ^ (k * m)) ^ l := by
  have hcard := (Finset.card_le_card (nonIsolatingFamilies_subset_biUnion l k S)).trans
    Finset.card_biUnion_le
  have hterm : ∀ x ∈ S, 2 ^ l * (badFamilies l k S x).card ≤ (2 ^ (k * m)) ^ l := by
    intro x hx
    rw [card_badFamilies, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_card_badHashes_le hx h1) l
  calc 2 ^ l * (nonIsolatingFamilies l k S).card
      ≤ 2 ^ l * ∑ x ∈ S, (badFamilies l k S x).card := Nat.mul_le_mul_left _ hcard
    _ = ∑ x ∈ S, 2 ^ l * (badFamilies l k S x).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _x ∈ S, (2 ^ (k * m)) ^ l := Finset.sum_le_sum hterm
    _ = S.card * (2 ^ (k * m)) ^ l := by rw [Finset.sum_const, Nat.nsmul_eq_mul]

/-- **Sipser's Coding Lemma, general shape.** If `|S| ≤ 2 ^ (k - 1)` (stated as
`2 * |S| ≤ 2 ^ k`) and `|S| < 2 ^ l`, then some family of `l` linear hash maps
`GF(2)^m → GF(2)^k` isolates every element of `S`: by the quantitative bound, strictly fewer than
all families fail. -/
theorem sipser83_coding_lemma_general {l k m : Nat} (S : Finset (BinVec m))
    (h1 : 2 * S.card ≤ 2 ^ k) (h2 : S.card < 2 ^ l) :
    ∃ Hs : Fin l → BinMat k m, FamilyIsolates Hs S := by
  by_contra hno
  push Not at hno
  have hall : nonIsolatingFamilies l k S = (Finset.univ : Finset (Fin l → BinMat k m)) := by
    ext Hs
    simpa [nonIsolatingFamilies] using hno Hs
  have htot : (Finset.univ : Finset (Fin l → BinMat k m)).card = (2 ^ (k * m)) ^ l := by
    rw [Finset.card_univ, Fintype.card_fun, card_binMat, Fintype.card_fin]
  have hle := two_pow_mul_card_nonIsolatingFamilies_le (l := l) S h1
  rw [hall, htot] at hle
  have hpos : 0 < (2 ^ (k * m)) ^ l := Nat.pow_pos (Nat.two_pow_pos _)
  have hlt : S.card * (2 ^ (k * m)) ^ l < 2 ^ l * (2 ^ (k * m)) ^ l :=
    Nat.mul_lt_mul_of_pos_right h2 hpos
  omega

/-- **Flagship Theorem 1A (Sipser's 1983 Coding Lemma).** For every `m` and `k` and every set
`S ⊆ GF(2)^m` with `|S| ≤ 2 ^ (k - 1)` (stated as `2 * |S| ≤ 2 ^ k`), there are `k` linear hash
maps `H_1, …, H_k : GF(2)^m → GF(2)^k` such that every `x ∈ S` is isolated within `S` by some
`H_i`. -/
theorem sipser83_coding_lemma {m k : Nat} (S : Finset (BinVec m)) (hS : 2 * S.card ≤ 2 ^ k) :
    ∃ Hs : Fin k → BinMat k m, FamilyIsolates Hs S := by
  have hpos := Nat.two_pow_pos k
  exact sipser83_coding_lemma_general S hS (by omega)

/-- Sipser's Coding Lemma in the paper's phrasing: `k ≥ 1` and `|S| ≤ 2 ^ (k - 1)`. -/
theorem sipser83_coding_lemma_pred {m k : Nat} (hk : 1 ≤ k) (S : Finset (BinVec m))
    (hS : S.card ≤ 2 ^ (k - 1)) : ∃ Hs : Fin k → BinMat k m, FamilyIsolates Hs S := by
  refine sipser83_coding_lemma S ?_
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  omega

/-! ## Section 4: Converse Pigeonhole Collision Bound -/

/-- A single linear hash map with `k` output bits isolates at most `2 ^ k` elements of any set,
because it is injective on the elements it isolates. -/
theorem card_isolated_le {k m : Nat} (H : BinMat k m) (S : Finset (BinVec m)) :
    (S.filter (fun x => Isolates H S x)).card ≤ 2 ^ k := by
  have hinj : Set.InjOn (applyBinMat H) ((S.filter (fun x => Isolates H S x) : Finset _) : Set _) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    exact (hx'.2.eq_of_apply_eq hy'.1 hxy.symm).symm
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (BinVec k))) (applyBinMat H)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rwa [Finset.card_univ, card_binVec] at h

/-- **Flagship Theorem 1B (Converse Pigeonhole Collision Bound).** No family of `l` linear hash
maps with `k` output bits isolates a set of more than `l * 2 ^ k` vectors. -/
theorem sipser83_large_set_collision_general {l k m : Nat} (S : Finset (BinVec m))
    (hS : l * 2 ^ k < S.card) (Hs : Fin l → BinMat k m) : ¬ FamilyIsolates Hs S := by
  intro hiso
  have hcover : S ⊆ (Finset.univ : Finset (Fin l)).biUnion
      (fun i => S.filter (fun x => Isolates (Hs i) S x)) := by
    intro x hx
    obtain ⟨i, hi⟩ := hiso x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hcard := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum : ∑ i : Fin l, (S.filter (fun x => Isolates (Hs i) S x)).card ≤
      ∑ _i : Fin l, 2 ^ k :=
    Finset.sum_le_sum (fun i _ => card_isolated_le (Hs i) S)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
  omega

/-- **Flagship Theorem 1B (Sipser's shape).** For every `S ⊆ GF(2)^m` with `k * 2 ^ k < |S|` and
every `k` linear hash maps `H_1, …, H_k : GF(2)^m → GF(2)^k`, the family fails to isolate `S`. -/
theorem sipser83_large_set_collision {m k : Nat} (S : Finset (BinVec m))
    (hS : k * 2 ^ k < S.card) (Hs : Fin k → BinMat k m) : ¬ FamilyIsolates Hs S :=
  sipser83_large_set_collision_general S hS Hs

/-- Explicit witness form of the converse bound: some `x ∈ S` collides, under every member of the
family, with another element of `S`. -/
theorem sipser83_large_set_collision_witness {l k m : Nat} (S : Finset (BinVec m))
    (hS : l * 2 ^ k < S.card) (Hs : Fin l → BinMat k m) :
    ∃ x ∈ S, ∀ i : Fin l, ∃ y ∈ S, y ≠ x ∧ applyBinMat (Hs i) x = applyBinMat (Hs i) y := by
  have h := sipser83_large_set_collision_general S hS Hs
  unfold FamilyIsolates at h
  push Not at h
  obtain ⟨x, hx, hall⟩ := h
  refine ⟨x, hx, fun i => ?_⟩
  have hi := hall i
  unfold Isolates at hi
  push Not at hi
  exact hi

/-- **Gap dichotomy.** The two flagship theorems combine into the exact dichotomy driving the
approximate set-size protocol: for `k` hash maps with `k` output bits, sets of size at most
`2 ^ (k - 1)` are isolated by some family, while sets of size above `k * 2 ^ k` are isolated by
none. -/
theorem sipser83_isolation_gap (m k : Nat) (S : Finset (BinVec m)) :
    (2 * S.card ≤ 2 ^ k → ∃ Hs : Fin k → BinMat k m, FamilyIsolates Hs S) ∧
    (k * 2 ^ k < S.card → ∀ Hs : Fin k → BinMat k m, ¬ FamilyIsolates Hs S) :=
  ⟨sipser83_coding_lemma S, fun h Hs => sipser83_large_set_collision S h Hs⟩

end PNP.Sipser83

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ConicalJuntaAndNonnegRankCore

/-!
# Göös–Jayram (2016) Module 1: LP-Dual Composition Theorem for Conical Juntas

This module mechanizes the core linear-programming duality and composition framework of
Mika Göös and T. S. Jayram, *"A Composition Theorem for Conical Juntas"*, *31st Conference on
Computational Complexity (CCC 2016)*, LIPIcs Vol. 50, Art. 5, pp. 5:1–5:16,
`https://doi.org/10.4230/LIPIcs.CCC.2016.5`:

1. **Canonical Pattern Cubes & Block Composition (`Section 1`):**
   - `PatCube n := Fin n → Option Bool` provides a canonical extensional representation of
     duplicate-free conjunctions `Cube n` (`Cube.toPat`, `Cube.ofPat`), making literal counts
     (`zerosCount`, `onesCount`, `width`) and `n × m` block slicing (`splitBlocks`, `joinBlocks`,
     `composeFn`, `sliceCube`) completely algebraic.
2. **Generalized Input Costs, Average Degree, & LP Weak Duality (`Section 2`, GJ '16 §§3.1, 3.3–3.4):**
   - Generalized literal cost `Cube.weightedWidth C b₀ b₁ = b₀ · (# 0-literals) + b₁ · (# 1-literals)`,
     pointwise weighted average degree `adegAt J b₀ b₁ x`, distributional average degree
     `adegDistCube` / `adegDistJunta`, LP weak duality (`lp_weak_duality_adeg`), and exact optimal
     average degrees `adeg(OR₂) = 3 / 2`, `adeg(¬OR₂) = 2`, and `adeg(Maj₃) = 8 / 3`.
3. **Section 3.2 Non-Composition Counterexample (`Section 3`, `adeg(OR₂ ∘ Maj₃²) = 47 / 12 < 4`):**
   - Explicit 9-orbit rational conical junta `orMaj3SqJunta` (`98` conjunctions) achieving worst-case
     average degree `47 / 12 < 4 = (3 / 2) · (8 / 3)` on all `64` inputs, together with a matching
     exact dual witness (`orMaj3Sq_adeg_eq_47_div_12`), justifying the balance hypothesis in
     Definition 4.1.
4. **Balanced Dual Certificates, Lift Operators, Composition Theorems 4.2 & 6.2, & Lemma 6.1
   (`Sections 4–6`):**
   - `(a₀, a₁; b₀, b₁)`-certificates (`ConicalDualCert`, Definition 4.1) and `ℓ₁`-bounded
     `(a₀, a₁; b₀, b₁; c)`-certificates (`NormedConicalDualCert`, §6), identity, scaling, and
     self-duality constructors, lift operators `liftFn`, `prodDist`, `modProdDist`, explicit
     projection conical junta `projConicalJunta`, **Lemma 5.1**, **Lemma 5.2**,
     **Theorem 4.2** (`gj16_thm4_2_composition`), **Theorem 6.2** (`gj16_thm6_2_normed_composition`),
     and **Lemma 6.1** (`gj16_lemma6_1_approx_deg_lb`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.GJ16ConicalJuntaCompositionCore

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.ConicalJuntaAndNonnegRankCore

private theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  simp [hc]

private theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (hnc : ¬c) :
    (if c then a else b) = b := by
  simp [hnc]

private theorem bool_not_self_ne (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-! ## Section 1: Finite Sum Bridges, Pattern Cubes, and Block Composition -/

/-- Sum over `allAssignments n` via `listSum` coincides with `Finset.univ` sum over `Assignment n`. -/
theorem listSum_allAssignments_eq_univ_sum {n : Nat} {F : Type} [AddCommMonoid F]
    (g : Assignment n → F) :
    listSum (allAssignments n) g = ∑ z : Assignment n, g z := by
  rw [listSum_eq_fin_sum]
  symm
  refine Fintype.sum_equiv (assignmentFinEquiv n) g
    (fun i => g (listAt (allAssignments n) i)) fun z =>
      congrArg g ((assignmentFinEquiv n).left_inv z).symm

/-- `dotAssign ψ h` equals `∑ z : Assignment n, ψ z * h z`. -/
theorem dotAssign_eq_sum {n : Nat} {F : Type} [AddCommMonoid F] [Mul F]
    (ψ h : Assignment n → F) :
    dotAssign ψ h = ∑ z : Assignment n, ψ z * h z :=
  listSum_allAssignments_eq_univ_sum fun z => ψ z * h z

/-- `l1NormAssign ψ` equals `∑ z : Assignment n, |ψ z|`. -/
theorem l1NormAssign_eq_sum {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (ψ : Assignment n → F) :
    l1NormAssign ψ = ∑ z : Assignment n, |ψ z| :=
  listSum_allAssignments_eq_univ_sum fun z => |ψ z|

/-- Pointwise bitwise negation `¬z` of an assignment `z : Assignment n`. -/
def negAssign {n : Nat} (z : Assignment n) : Assignment n :=
  fun i => !(z i)

/-- Bitwise negation `negAssign` is an involution (`¬¬z = z`). -/
@[simp] theorem negAssign_involutive {n : Nat} (z : Assignment n) :
    negAssign (negAssign z) = z := by
  funext i; simp [negAssign]

/-- Equivalence `(Assignment n) ≃ (Assignment n)` induced by `negAssign`. -/
def negAssignEquiv (n : Nat) : Assignment n ≃ Assignment n where
  toFun := negAssign
  invFun := negAssign
  left_inv := negAssign_involutive
  right_inv := negAssign_involutive

/-- Canonical extensional pattern representation of a conjunction on `n` bits:
`none` denotes a free variable (`*`), `some false` a negated literal, and `some true` a positive
literal. -/
abbrev PatCube (n : Nat) := Fin n → Option Bool

/-- Extract the canonical pattern `PatCube n` of a duplicate-free conjunction `C : Cube n`. -/
def _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.toPat {n : Nat} (C : Cube n) : PatCube n :=
  fun i => if i ∈ C.fixed then some (C.assign i) else none

/-- Build a canonical `Cube n` from a pattern `p : PatCube n`. -/
def _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.ofPat {n : Nat} (p : PatCube n) : Cube n where
  fixed := (List.finRange n).filter fun i => (p i).isSome
  fixed_nodup := (List.nodup_finRange n).filter _
  assign i := (p i).getD false

/-- Boolean membership test for a pattern conjunction `p : PatCube n` at `z : Assignment n`. -/
def PatCube.mem {n : Nat} (p : PatCube n) (z : Assignment n) : Bool :=
  (List.finRange n).all fun i =>
    match p i with
    | none => true
    | some b => z i == b

/-- Number of `0`-literals (`some false`) in a pattern `p : PatCube n`. -/
def PatCube.zerosCount {n : Nat} (p : PatCube n) : Nat :=
  (univ.filter fun i : Fin n => p i = some false).card

/-- Number of `1`-literals (`some true`) in a pattern `p : PatCube n`. -/
def PatCube.onesCount {n : Nat} (p : PatCube n) : Nat :=
  (univ.filter fun i : Fin n => p i = some true).card

/-- Total literal width of a pattern `p : PatCube n`. -/
def PatCube.width {n : Nat} (p : PatCube n) : Nat :=
  (univ.filter fun i : Fin n => (p i).isSome = true).card

/-- Width of `p : PatCube n` decomposes as `zerosCount + onesCount`. -/
theorem PatCube.zeros_add_ones {n : Nat} (p : PatCube n) :
    p.zerosCount + p.onesCount = p.width := by
  dsimp only [PatCube.zerosCount, PatCube.onesCount, PatCube.width]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p i with
    | none => simp
    | some b => cases b <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h0 h1
    rw [h0] at h1
    cases h1

/-- Number of `0`-literals (`assign v = false`) fixed by `C : Cube n`. -/
def _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.zerosCount {n : Nat} (C : Cube n) : Nat :=
  (C.fixed.filter fun v => !(C.assign v)).length

/-- Number of `1`-literals (`assign v = true`) fixed by `C : Cube n`. -/
def _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.onesCount {n : Nat} (C : Cube n) : Nat :=
  (C.fixed.filter fun v => C.assign v).length

private theorem list_filter_neg_add_len {α : Type} (l : List α) (p : α → Bool) :
    (l.filter fun x => !(p x)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega

/-- Every `C : Cube n` satisfies `C.zerosCount + C.onesCount = C.width`. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.zeros_add_ones {n : Nat} (C : Cube n) :
    C.zerosCount + C.onesCount = C.width :=
  list_filter_neg_add_len C.fixed C.assign

/-- Generalized `(b₀, b₁)`-weighted width `|C|_{b₀, b₁} = b₀ · (# 0s) + b₁ · (# 1s)` (GJ '16 §3.3). -/
def _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.weightedWidth {n : Nat} {F : Type}
    [Semiring F] (C : Cube n) (b₀ b₁ : F) : F :=
  b₀ * (C.zerosCount : F) + b₁ * (C.onesCount : F)

/-- At unit costs `(1, 1)`, `C.weightedWidth 1 1 = (C.width : F)`. -/
@[simp] theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.weightedWidth_one_one
    {n : Nat} {F : Type} [Semiring F] (C : Cube n) :
    C.weightedWidth (1 : F) (1 : F) = (C.width : F) := by
  dsimp only [Cube.weightedWidth]
  rw [one_mul, one_mul, ← Nat.cast_add, C.zeros_add_ones]

/-- At uniform costs `(α, α)`, `C.weightedWidth α α = α * (C.width : F)`. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.weightedWidth_same
    {n : Nat} {F : Type} [Semiring F] (C : Cube n) (α : F) :
    C.weightedWidth α α = α * (C.width : F) := by
  dsimp only [Cube.weightedWidth]
  rw [← mul_add, ← Nat.cast_add, C.zeros_add_ones]

/-- `C.toPat` preserves Boolean membership on every `z : Assignment n`. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.toPat_mem
    {n : Nat} (C : Cube n) (z : Assignment n) :
    C.toPat.mem z = C.mem z := by
  dsimp only [PatCube.mem, Cube.toPat, Cube.mem]
  cases h : C.fixed.all (fun v => z v == C.assign v) with
  | true =>
      rw [List.all_eq_true] at h ⊢
      intro i _
      by_cases hi : i ∈ C.fixed
      · simp [hi, h i hi]
      · simp [hi]
  | false =>
      rw [Bool.eq_false_iff] at h ⊢
      intro hall
      apply h
      rw [List.all_eq_true] at hall ⊢
      intro i hi
      have := hall i (List.mem_finRange i)
      simpa [hi] using this

/-- `Cube.ofPat p` has canonical pattern equal to `p`. -/
@[simp] theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.toPat_ofPat
    {n : Nat} (p : PatCube n) :
    (Cube.ofPat p).toPat = p := by
  funext i
  dsimp only [Cube.toPat, Cube.ofPat]
  simp only [List.mem_filter, List.mem_finRange, true_and]
  cases p i with
  | none => simp
  | some b => simp

/-- `(Cube.ofPat p).mem z = p.mem z` for all `z`. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.ofPat_mem
    {n : Nat} (p : PatCube n) (z : Assignment n) :
    (Cube.ofPat p).mem z = p.mem z := by
  rw [← (Cube.ofPat p).toPat_mem z, Cube.toPat_ofPat]

private theorem nodup_list_filter_eq_finset_card {α : Type} [Fintype α] [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (q : α → Bool) :
    (l.filter q).length = (univ.filter fun i : α => i ∈ l ∧ q i = true).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter q)]
  congr 1
  ext i
  simp [List.mem_toFinset]

/-- `C.toPat` preserves `zerosCount` identically. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.toPat_zerosCount
    {n : Nat} (C : Cube n) :
    C.toPat.zerosCount = C.zerosCount := by
  dsimp only [PatCube.zerosCount, Cube.zerosCount, Cube.toPat]
  rw [nodup_list_filter_eq_finset_card C.fixed C.fixed_nodup]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ C.fixed
  · cases h : C.assign i <;> simp [hi, h]
  · simp [hi]

/-- `C.toPat` preserves `onesCount` identically. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.toPat_onesCount
    {n : Nat} (C : Cube n) :
    C.toPat.onesCount = C.onesCount := by
  dsimp only [PatCube.onesCount, Cube.onesCount, Cube.toPat]
  rw [nodup_list_filter_eq_finset_card C.fixed C.fixed_nodup]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ C.fixed
  · cases h : C.assign i <;> simp [hi, h]
  · simp [hi]

/-- `C.toPat` preserves `width` identically. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.toPat_width
    {n : Nat} (C : Cube n) :
    C.toPat.width = C.width := by
  rw [← C.toPat.zeros_add_ones, C.toPat_zerosCount, C.toPat_onesCount, C.zeros_add_ones]

/-- `Cube.ofPat p` has `zerosCount`, `onesCount`, and `width` matching `p`. -/
theorem _root_.PNP.ConicalJuntaAndNonnegRankCore.Cube.ofPat_counts
    {n : Nat} (p : PatCube n) :
    (Cube.ofPat p).zerosCount = p.zerosCount ∧
    (Cube.ofPat p).onesCount = p.onesCount ∧
    (Cube.ofPat p).width = p.width := by
  have hz := (Cube.ofPat p).toPat_zerosCount
  have ho := (Cube.ofPat p).toPat_onesCount
  have hw := (Cube.ofPat p).toPat_width
  rw [Cube.toPat_ofPat] at hz ho hw
  exact ⟨hz.symm, ho.symm, hw.symm⟩

/-- Flattened coordinate index `(i, j) ↦ i * m + j` in `Fin (n * m)`. -/
def blockFinIdx {n m : Nat} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hj : j.val < m := j.isLt
    calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m hi⟩

/-- Equivalence `Fin n × Fin m ≃ Fin (n * m)` via `blockFinIdx`. -/
def blockFinEquiv (n m : Nat) : Fin n × Fin m ≃ Fin (n * m) where
  toFun p := blockFinIdx p.1 p.2
  invFun k :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      subst h0; simp at k; exact Fin.elim0 k
    (⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩,
     ⟨k.val % m, Nat.mod_lt k.val hm⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    ext
    · dsimp only [blockFinIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · dsimp only [blockFinIdx]
      rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv k := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      subst h0; simp at k; exact Fin.elim0 k
    ext
    dsimp only [blockFinIdx]
    rw [Nat.mul_comm (k.val / m) m]
    exact Nat.div_add_mod k.val m

/-- Extract the `i`-th `m`-bit block from an `(n * m)`-bit assignment. -/
def splitBlocks {n m : Nat} (x : Assignment (n * m)) (i : Fin n) : Assignment m :=
  fun j => x (blockFinIdx i j)

/-- Join `n` blocks of `m`-bit assignments into an `(n * m)`-bit assignment. -/
def joinBlocks {n m : Nat} (xs : Fin n → Assignment m) : Assignment (n * m) :=
  fun k =>
    let p := (blockFinEquiv n m).symm k
    xs p.1 p.2

/-- `splitBlocks (joinBlocks xs) = xs`. -/
@[simp] theorem splitBlocks_joinBlocks {n m : Nat} (xs : Fin n → Assignment m) :
    splitBlocks (joinBlocks xs) = xs := by
  funext i j
  dsimp only [splitBlocks, joinBlocks]
  have h : (blockFinEquiv n m).symm (blockFinIdx i j) = (i, j) :=
    (blockFinEquiv n m).left_inv (i, j)
  rw [h]

/-- `joinBlocks (splitBlocks x) = x`. -/
@[simp] theorem joinBlocks_splitBlocks {n m : Nat} (x : Assignment (n * m)) :
    joinBlocks (splitBlocks x) = x := by
  funext k
  dsimp only [joinBlocks, splitBlocks]
  have h := (blockFinEquiv n m).right_inv k
  exact congrArg x h

/-- Equivalence `Assignment (n * m) ≃ (Fin n → Assignment m)`. -/
def blocksEquiv (n m : Nat) : Assignment (n * m) ≃ (Fin n → Assignment m) where
  toFun := splitBlocks
  invFun := joinBlocks
  left_inv := joinBlocks_splitBlocks
  right_inv := splitBlocks_joinBlocks

/-- Block composition `(f ∘ g^n)(x) = f(g(x₁), …, g(xₙ))` on `n * m` Boolean variables (GJ '16 §2). -/
def composeFn {n m : Nat} (f : Assignment n → Bool) (g : Assignment m → Bool) :
    Assignment (n * m) → Bool :=
  fun x => f (fun i => g (splitBlocks x i))

/-- Slice a conjunction `C : Cube (n * m)` onto its `i`-th `m`-bit input block. -/
def sliceCube {n m : Nat} (C : Cube (n * m)) (i : Fin n) : Cube m :=
  Cube.ofPat fun j => C.toPat (blockFinIdx i j)

/-- A conjunction `C : Cube (n * m)` accepts `x` iff every block slice `sliceCube C i` accepts
`splitBlocks x i`. -/
theorem sliceCube_mem_iff {n m : Nat} (C : Cube (n * m)) (x : Assignment (n * m)) :
    C.mem x = true ↔ ∀ i : Fin n, (sliceCube C i).mem (splitBlocks x i) = true := by
  rw [← C.toPat_mem x]
  simp only [sliceCube, Cube.ofPat_mem, PatCube.mem, List.all_eq_true, List.mem_finRange,
    forall_true_left]
  constructor
  · intro h i j
    exact h (blockFinIdx i j)
  · intro h k
    let p := (blockFinEquiv n m).symm k
    have hk : blockFinIdx p.1 p.2 = k := (blockFinEquiv n m).right_inv k
    have hp := h p.1 p.2
    dsimp only [splitBlocks] at hp
    rwa [hk] at hp

/-- Conjunction indicator `C.ind F x` factors across `Fin n` as `∏ i, (sliceCube C i).ind F (x_i)`. -/
theorem sliceCube_ind_prod {n m : Nat} {F : Type} [CommSemiring F] (C : Cube (n * m))
    (x : Assignment (n * m)) :
    C.ind F x = ∏ i : Fin n, (sliceCube C i).ind F (splitBlocks x i) := by
  by_cases h : C.mem x = true
  · have hall := (sliceCube_mem_iff C x).mp h
    simp only [Cube.ind, h, ↓reduceIte]
    symm
    exact Finset.prod_eq_one fun i _ => by simp [hall i]
  · have hfalse : C.mem x = false := Bool.eq_false_iff.mpr h
    simp only [Cube.ind, hfalse, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ ∀ i : Fin n, (sliceCube C i).mem (splitBlocks x i) = true :=
      fun hall => h ((sliceCube_mem_iff C x).mpr hall)
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hi₀f : (sliceCube C i₀).mem (splitBlocks x i₀) = false := Bool.eq_false_iff.mpr hi₀
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀f])

/-- Width of `C : Cube (n * m)` is the sum of widths of its `n` block slices `sliceCube C i`. -/
theorem sliceCube_width_sum {n m : Nat} (C : Cube (n * m)) :
    C.width = ∑ i : Fin n, (sliceCube C i).width := by
  rw [← C.toPat_width]
  have hsum : ∑ i : Fin n, (sliceCube C i).width =
      ∑ i : Fin n, (univ.filter fun j : Fin m => (C.toPat (blockFinIdx i j)).isSome = true).card := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Cube.ofPat_counts _).2.2
  rw [hsum]
  dsimp only [PatCube.width]
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (blockFinEquiv n m)
    (fun p : Fin n × Fin m => if (C.toPat (blockFinIdx p.1 p.2)).isSome = true then 1 else 0)
    (fun k : Fin (n * m) => if (C.toPat k).isSome = true then 1 else 0)
    (fun _ => rfl)]
  exact Fintype.sum_prod_type _

/-! ## Section 2: Generalized Average Degree, LP Weak Duality, and Tame Examples (§§3.1, 3.3–3.4) -/

/-- Pointwise `(b₀, b₁)`-weighted average degree `adeg_x(J; b₀, b₁)` of `J : ConicalJunta n F`
at input `x` (GJ '16 §3.3). -/
def adegAt {n : Nat} {F : Type} [Semiring F] [LE F]
    (J : ConicalJunta n F) (b₀ b₁ : F) (x : Assignment n) : F :=
  listSum J.terms fun t => t.weight * t.cube.weightedWidth b₀ b₁ * t.cube.ind F x

/-- Pointwise unit-cost average degree is bounded by `(J.width : F) * J.eval x`. -/
theorem adegAt_one_one_le_width_mul_eval {n : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (J : ConicalJunta n F) (x : Assignment n) :
    adegAt J 1 1 x ≤ (J.width : F) * J.eval x := by
  dsimp only [adegAt, ConicalJunta.eval]
  rw [← listSum_mul_left]
  refine listSum_le_listSum fun t ht => ?_
  rw [Cube.weightedWidth_one_one]
  have hw : (t.cube.width : F) ≤ (J.width : F) := Nat.mono_cast (J.term_width_le ht)
  have hwt : 0 ≤ t.weight := J.nonneg t ht
  have hind : (0 : F) ≤ t.cube.ind F x := by
    dsimp only [Cube.ind]; split <;> [exact zero_le_one; exact le_rfl]
  calc t.weight * (t.cube.width : F) * t.cube.ind F x
      = (t.cube.width : F) * (t.weight * t.cube.ind F x) := by ring
    _ ≤ (J.width : F) * (t.weight * t.cube.ind F x) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg hwt hind)

/-- Predicate `HasAdegLe f b₀ b₁ d`: `f` is computed exactly by a conical junta `J` whose
`(b₀, b₁)`-weighted average degree is at most `d` on every input `x`. -/
def HasAdegLe {n : Nat} {F : Type} [Semiring F] [LE F]
    (f : Assignment n → Bool) (b₀ b₁ d : F) : Prop :=
  ∃ J : ConicalJunta n F, J.Computes (boolInd F f) ∧ ∀ x : Assignment n, adegAt J b₀ b₁ x ≤ d

/-- Probability distribution predicate on `Assignment n` supported on the `v`-fiber `f⁻¹(v)`. -/
structure IsFiberProbDist {n : Nat} {F : Type} [Semiring F] [LE F]
    (D : Assignment n → F) (f : Assignment n → Bool) (v : Bool) : Prop where
  nonneg : ∀ z : Assignment n, 0 ≤ D z
  sum_one : (∑ z : Assignment n, D z) = 1
  support : ∀ z : Assignment n, f z ≠ v → D z = 0

/-- Distributional `(b₀, b₁)`-weighted average degree `adeg_D(C; b₀, b₁)` of a conjunction `C`
under distribution `D` (GJ '16 §3.3). -/
def adegDistCube {n : Nat} {F : Type} [Semiring F]
    (D : Assignment n → F) (C : Cube n) (b₀ b₁ : F) : F :=
  C.weightedWidth b₀ b₁ * dotAssign D (C.ind F)

/-- Distributional `(b₀, b₁)`-weighted average degree `adeg_D(J; b₀, b₁)` of a conical junta `J`
under distribution `D` (GJ '16 §3.3). -/
def adegDistJunta {n : Nat} {F : Type} [Semiring F] [LE F]
    (D : Assignment n → F) (J : ConicalJunta n F) (b₀ b₁ : F) : F :=
  dotAssign D (adegAt J b₀ b₁)

/-- `dotAssign ψ J.eval` expands linearly over the terms of `J`. -/
theorem dotAssign_junta_eval {n : Nat} {F : Type} [CommSemiring F] [LE F]
    (ψ : Assignment n → F) (J : ConicalJunta n F) :
    dotAssign ψ J.eval = listSum J.terms fun t => t.weight * dotAssign ψ (t.cube.ind F) := by
  dsimp only [dotAssign, ConicalJunta.eval]
  have h1 : ∀ z ∈ allAssignments n,
      ψ z * listSum J.terms (fun t => t.weight * t.cube.ind F z) =
      listSum J.terms (fun t => t.weight * (ψ z * t.cube.ind F z)) := fun z _ => by
    rw [← listSum_mul_left]
    exact listSum_congr fun t _ => by ring
  rw [listSum_congr h1, listSum_swap]
  refine listSum_congr fun t _ => ?_
  rw [← listSum_mul_left]

/-- `adegDistJunta D J b₀ b₁` expands linearly over `J.terms` into `adegDistCube`. -/
theorem adegDistJunta_eq_listSum {n : Nat} {F : Type} [CommSemiring F] [LE F]
    (D : Assignment n → F) (J : ConicalJunta n F) (b₀ b₁ : F) :
    adegDistJunta D J b₀ b₁ =
      listSum J.terms fun t => t.weight * adegDistCube D t.cube b₀ b₁ := by
  dsimp only [adegDistJunta, adegAt, adegDistCube, dotAssign]
  have h1 : ∀ z ∈ allAssignments n,
      D z * listSum J.terms (fun t => t.weight * t.cube.weightedWidth b₀ b₁ * t.cube.ind F z) =
      listSum J.terms (fun t => (t.weight * t.cube.weightedWidth b₀ b₁) * (D z * t.cube.ind F z)) :=
    fun z _ => by
      rw [← listSum_mul_left]
      exact listSum_congr fun t _ => by ring
  rw [listSum_congr h1, listSum_swap]
  refine listSum_congr fun t _ => ?_
  rw [listSum_mul_left, mul_assoc]

/-- Distributional average degree never exceeds a uniform pointwise upper bound `d`. -/
theorem adegDistJunta_le_of_pointwise {n : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {D : Assignment n → F} {f : Assignment n → Bool} {v : Bool}
    (hD : IsFiberProbDist D f v) (J : ConicalJunta n F) (b₀ b₁ d : F)
    (hpt : ∀ x : Assignment n, adegAt J b₀ b₁ x ≤ d) :
    adegDistJunta D J b₀ b₁ ≤ d := by
  dsimp only [adegDistJunta]
  rw [dotAssign_eq_sum]
  calc ∑ z : Assignment n, D z * adegAt J b₀ b₁ z
      ≤ ∑ z : Assignment n, D z * d :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hD.nonneg z)
    _ = (∑ z : Assignment n, D z) * d := (Finset.sum_mul _ _ _).symm
    _ = d := by rw [hD.sum_one, one_mul]

/-- **LP Weak Duality for Weighted Average Degree (`lp_weak_duality_adeg`, GJ '16 §3.4 Eq. `(2)`):**
For any conical junta `J` computing `h`, any distribution `D`, and any dual feasible function
`Ψ : Assignment n → F` satisfying `∀ C, ⟨Ψ, C⟩ ≤ adeg_D(C; b₀, b₁)`, we have
`⟨Ψ, J⟩ ≤ adeg_D(J; b₀, b₁)`. In particular, if `J` computes `boolInd F f` with pointwise
average degree `≤ d` and `D` is a probability distribution, then `⟨Ψ, boolInd F f⟩ ≤ d`. -/
theorem lp_weak_duality_junta {n : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (D Ψ : Assignment n → F) (J : ConicalJunta n F) (b₀ b₁ : F)
    (hdual : ∀ C : Cube n, dotAssign Ψ (C.ind F) ≤ adegDistCube D C b₀ b₁) :
    dotAssign Ψ J.eval ≤ adegDistJunta D J b₀ b₁ := by
  rw [dotAssign_junta_eval, adegDistJunta_eq_listSum]
  refine listSum_le_listSum fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (hdual t.cube) (J.nonneg t ht)

/-- Corollary of `lp_weak_duality_junta` for exact Boolean computation `HasAdegLe f b₀ b₁ d`. -/
theorem lp_weak_duality_adeg {n : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {f : Assignment n → Bool} {D : Assignment n → F} {v : Bool}
    (hD : IsFiberProbDist D f v) (Ψ : Assignment n → F) (b₀ b₁ d : F)
    (hdual : ∀ C : Cube n, dotAssign Ψ (C.ind F) ≤ adegDistCube D C b₀ b₁)
    (hadeg : HasAdegLe f b₀ b₁ d) :
    dotAssign Ψ (boolInd F f) ≤ d := by
  obtain ⟨J, hcomp, hpt⟩ := hadeg
  have heq : dotAssign Ψ (boolInd F f) = dotAssign Ψ J.eval := by
    simp only [dotAssign_eq_sum]
    refine Finset.sum_congr rfl fun z _ => by rw [hcomp z]
  rw [heq]
  exact le_trans (lp_weak_duality_junta D Ψ J b₀ b₁ hdual)
    (adegDistJunta_le_of_pointwise hD J b₀ b₁ d hpt)

private theorem listSum_natCast_div {α F : Type} [Field F] (l : List α) (g : α → Nat) (c : F) :
    listSum l (fun x => (g x : F) / c) = ((listSum l g : Nat) : F) / c := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [listSum_cons, listSum_cons, Nat.cast_add, add_div, ih]

private theorem listSum_intCast_div {α F : Type} [Field F] (l : List α) (g : α → Int) (c : F) :
    listSum l (fun x => (g x : F) / c) = ((listSum l g : Int) : F) / c := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [listSum_cons, listSum_cons, Int.cast_add, add_div, ih]

private def natWeightedJunta {n : Nat} (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (wts : List (Nat × PatCube n)) (denom : Nat) : ConicalJunta n F where
  terms := wts.map fun wp => ⟨(wp.1 : F) / (denom : F), Cube.ofPat wp.2⟩
  nonneg t ht := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    positivity

private theorem eval_and_adeg_of_nat_junta {n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (wts : List (Nat × PatCube n)) (denom : Nat) :
    (∀ z : Assignment n,
      (natWeightedJunta F wts denom).eval z =
        ((listSum wts (fun wp => if wp.2.mem z then wp.1 else 0) : Nat) : F) / (denom : F)) ∧
    (∀ z : Assignment n,
      adegAt (natWeightedJunta F wts denom) 1 1 z =
        ((listSum wts (fun wp => if wp.2.mem z then wp.1 * wp.2.width else 0) : Nat) : F) /
          (denom : F)) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · dsimp only [ConicalJunta.eval, natWeightedJunta]
    rw [listSum_map]
    have hcongr : ∀ wp ∈ wts,
        ((wp.1 : F) / (denom : F)) * (Cube.ofPat wp.2).ind F z =
        (((if wp.2.mem z then wp.1 else 0 : Nat) : F) / (denom : F)) := fun wp _ => by
      rw [Cube.ind, Cube.ofPat_mem]
      cases wp.2.mem z <;> simp
    rw [listSum_congr hcongr, listSum_natCast_div]
  · dsimp only [adegAt, natWeightedJunta]
    rw [listSum_map]
    have hcongr : ∀ wp ∈ wts,
        ((wp.1 : F) / (denom : F)) * (Cube.ofPat wp.2).weightedWidth 1 1 *
          (Cube.ofPat wp.2).ind F z =
        (((if wp.2.mem z then wp.1 * wp.2.width else 0 : Nat) : F) / (denom : F)) := fun wp _ => by
      rw [Cube.weightedWidth_one_one, (Cube.ofPat_counts wp.2).2.2, Cube.ind, Cube.ofPat_mem]
      cases wp.2.mem z <;> (simp; try ring)
    rw [listSum_congr hcongr, listSum_natCast_div]

private theorem adeg_lb_of_int_witness {n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool}
    (dNat : Assignment n → Nat) (ψInt : Assignment n → Int)
    (denom : Nat) (hden : 0 < denom) (valNum : Int)
    (hDsum : listSum (allAssignments n) dNat = denom)
    (hDsupp : (allAssignments n).all (fun z => f z || decide (dNat z = 0)) = true)
    (hFeas : ∀ C : Cube n,
      listSum (allAssignments n) (fun z => if C.toPat.mem z then ψInt z else 0) ≤
        (C.toPat.width : Int) *
          ((listSum (allAssignments n)
            (fun z => if C.toPat.mem z then dNat z else 0) : Nat) : Int))
    (hVal : listSum (allAssignments n) (fun z => if f z then ψInt z else 0) = valNum) :
    ∀ d : F, HasAdegLe f (1 : F) 1 d → (valNum : F) / (denom : F) ≤ d := by
  intro d hd
  have hdenF : (0 : F) < (denom : F) := Nat.cast_pos.mpr hden
  let D₁ : Assignment n → F := fun z => (dNat z : F) / (denom : F)
  let Ψ : Assignment n → F := fun z => (ψInt z : F) / (denom : F)
  have hD₁ : IsFiberProbDist D₁ f true := by
    refine ⟨fun z => div_nonneg (Nat.cast_nonneg _) (le_of_lt hdenF), ?_, fun z hz => ?_⟩
    · rw [← listSum_allAssignments_eq_univ_sum, listSum_natCast_div, hDsum,
        div_self (ne_of_gt hdenF)]
    · have hall := (List.all_eq_true.mp hDsupp) z (mem_allAssignments_cube z)
      cases hfz : f z with
      | true => exact False.elim (hz hfz)
      | false =>
          simp only [hfz, Bool.false_or, decide_eq_true_eq] at hall
          dsimp only [D₁]; rw [hall]; simp
  have hdual : ∀ C : Cube n, dotAssign Ψ (C.ind F) ≤ adegDistCube D₁ C 1 1 := by
    intro C
    dsimp only [adegDistCube, dotAssign]
    rw [Cube.weightedWidth_one_one, ← C.toPat_width]
    have hL : listSum (allAssignments n) (fun z => Ψ z * C.ind F z) =
        ((listSum (allAssignments n) (fun z => if C.toPat.mem z then ψInt z else 0) : Int) : F) /
          (denom : F) := by
      rw [← listSum_intCast_div (F := F)]
      refine listSum_congr fun z _ => ?_
      dsimp only [Ψ, Cube.ind]; rw [← C.toPat_mem]; cases C.toPat.mem z <;> simp
    have hR : listSum (allAssignments n) (fun z => D₁ z * C.ind F z) =
        ((listSum (allAssignments n) (fun z => if C.toPat.mem z then dNat z else 0) : Nat) : F) /
          (denom : F) := by
      rw [← listSum_natCast_div (F := F)]
      refine listSum_congr fun z _ => ?_
      dsimp only [D₁, Cube.ind]; rw [← C.toPat_mem]; cases C.toPat.mem z <;> simp
    rw [hL, hR, ← mul_div_assoc]
    have hpF : ((listSum (allAssignments n)
          (fun z => if C.toPat.mem z then ψInt z else 0) : Int) : F) ≤
        (((C.toPat.width : Int) *
          ((listSum (allAssignments n)
            (fun z => if C.toPat.mem z then dNat z else 0) : Nat) : Int) : Int) : F) :=
      Int.cast_le.mpr (hFeas C)
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hpF
    exact div_le_div_of_nonneg_right hpF (le_of_lt hdenF)
  have hvalEq : dotAssign Ψ (boolInd F f) = (valNum : F) / (denom : F) := by
    dsimp only [dotAssign]
    have hL : listSum (allAssignments n) (fun z => Ψ z * boolInd F f z) =
        ((listSum (allAssignments n) (fun z => if f z then ψInt z else 0) : Int) : F) /
          (denom : F) := by
      rw [← listSum_intCast_div (F := F)]
      refine listSum_congr fun z _ => ?_
      dsimp only [Ψ, boolInd]; cases f z <;> simp
    rw [hL, hVal]
  rw [← hvalEq]
  exact lp_weak_duality_adeg hD₁ Ψ 1 1 d hdual hd

/-- Two-bit Boolean `OR₂(x₀, x₁) = x₀ ∨ x₁`. -/
def or2Fn (x : Assignment 2) : Bool :=
  x ⟨0, by decide⟩ || x ⟨1, by decide⟩

/-- Two-bit Boolean `NOR₂(x₀, x₁) = ¬(x₀ ∨ x₁)`. -/
def nor2Fn (x : Assignment 2) : Bool :=
  !(or2Fn x)

/-- Three-bit Boolean majority `Maj₃(y₀, y₁, y₂)`. -/
def maj3Fn (y : Assignment 3) : Bool :=
  let y0 := y ⟨0, by decide⟩
  let y1 := y ⟨1, by decide⟩
  let y2 := y ⟨2, by decide⟩
  (y0 && y1) || (y1 && y2) || (y0 && y2)

/-- Tame Example 1 (`GJ '16` §3.1, Eq. `(1)`): `adeg(OR₂) = 3 / 2` (optimal primal junta `h₁`
attaining `3 / 2` paired with matching weak-duality lower bound over any linearly ordered field). -/
theorem gj16_or2_adeg_three_halves {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    HasAdegLe or2Fn (1 : F) 1 (3 / 2 : F) ∧
      ∀ d : F, HasAdegLe or2Fn (1 : F) 1 d → (3 / 2 : F) ≤ d := by
  let wts : List (Nat × PatCube 2) :=
    [(1, ![some true, none]), (1, ![none, some true]),
     (1, ![some false, some true]), (1, ![some true, some false])]
  obtain ⟨hEv, hAd⟩ := eval_and_adeg_of_nat_junta (F := F) wts 2
  have hEvalNat : ∀ z : Assignment 2,
      listSum wts (fun wp => if wp.2.mem z then wp.1 else 0) =
        if or2Fn z then 2 else 0 := by decide
  have hAdegNat : ∀ z : Assignment 2,
      listSum wts (fun wp => if wp.2.mem z then wp.1 * wp.2.width else 0) ≤ 3 := by decide
  refine ⟨⟨natWeightedJunta F wts 2, fun z => ?_, fun z => ?_⟩, ?_⟩
  · rw [hEv z, hEvalNat z]; dsimp only [boolInd]; cases or2Fn z <;> norm_num
  · rw [hAd z]
    have hle : ((listSum wts (fun wp => if wp.2.mem z then wp.1 * wp.2.width else 0) : Nat) : F) ≤
        3 := by exact_mod_cast hAdegNat z
    linarith
  · let d2 : Assignment 2 → Nat := fun z => if z 0 != z 1 then 1 else 0
    let ψ2 : Assignment 2 → Int := fun z =>
      match z 0, z 1 with
      | false, false => -4
      | true, false => 2
      | false, true => 2
      | true, true => -1
    have hFeas : ∀ p : PatCube 2,
        listSum (allAssignments 2) (fun z => if p.mem z then ψ2 z else 0) ≤
          (p.width : Int) *
            ((listSum (allAssignments 2)
              (fun z => if p.mem z then d2 z else 0) : Nat) : Int) := by decide
    have hlb := adeg_lb_of_int_witness (F := F) (f := or2Fn) d2 ψ2 2 (by decide) 3
      (by decide) (by decide) (fun C => hFeas C.toPat) (by decide)
    simpa using hlb

/-- One-sided asymmetry (`GJ '16` §3.1): `adeg(¬OR₂) = 2 > 3 / 2 = adeg(OR₂)`. -/
theorem gj16_nor2_adeg_two {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    HasAdegLe nor2Fn (1 : F) 1 (2 : F) ∧
      ∀ d : F, HasAdegLe nor2Fn (1 : F) 1 d → (2 : F) ≤ d := by
  let wts : List (Nat × PatCube 2) := [(1, ![some false, some false])]
  obtain ⟨hEv, hAd⟩ := eval_and_adeg_of_nat_junta (F := F) wts 1
  have hEvalNat : ∀ z : Assignment 2,
      listSum wts (fun wp => if wp.2.mem z then wp.1 else 0) =
        if nor2Fn z then 1 else 0 := by decide
  have hAdegNat : ∀ z : Assignment 2,
      listSum wts (fun wp => if wp.2.mem z then wp.1 * wp.2.width else 0) ≤ 2 := by decide
  refine ⟨⟨natWeightedJunta F wts 1, fun z => ?_, fun z => ?_⟩, ?_⟩
  · rw [hEv z, hEvalNat z]; dsimp only [boolInd]; cases nor2Fn z <;> norm_num
  · rw [hAd z]
    have hle : ((listSum wts (fun wp => if wp.2.mem z then wp.1 * wp.2.width else 0) : Nat) : F) ≤
        2 := by exact_mod_cast hAdegNat z
    linarith
  · let d1 : Assignment 2 → Nat := fun z => if nor2Fn z then 1 else 0
    let ψ1 : Assignment 2 → Int := fun z => if nor2Fn z then 2 else -2
    have hFeas : ∀ p : PatCube 2,
        listSum (allAssignments 2) (fun z => if p.mem z then ψ1 z else 0) ≤
          (p.width : Int) *
            ((listSum (allAssignments 2)
              (fun z => if p.mem z then d1 z else 0) : Nat) : Int) := by decide
    have hlb := adeg_lb_of_int_witness (F := F) (f := nor2Fn) d1 ψ1 1 (by decide) 2
      (by decide) (by decide) (fun C => hFeas C.toPat) (by decide)
    simpa using hlb

/-- Tame Example 2 (`GJ '16` §3.1, Eq. `(1)`): `adeg(Maj₃) = 8 / 3` (optimal primal junta `h₂`
attaining `8 / 3` paired with matching weak-duality lower bound). -/
theorem gj16_maj3_adeg_eight_thirds {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    HasAdegLe maj3Fn (1 : F) 1 (8 / 3 : F) ∧
      ∀ d : F, HasAdegLe maj3Fn (1 : F) 1 d → (8 / 3 : F) ≤ d := by
  let wts : List (Nat × PatCube 3) :=
    [(1, ![some true, some true, none]),
     (1, ![none, some true, some true]),
     (1, ![some true, none, some true]),
     (2, ![some false, some true, some true]),
     (2, ![some true, some false, some true]),
     (2, ![some true, some true, some false])]
  obtain ⟨hEv, hAd⟩ := eval_and_adeg_of_nat_junta (F := F) wts 3
  have hEvalNat : ∀ y : Assignment 3,
      listSum wts (fun wp => if wp.2.mem y then wp.1 else 0) =
        if maj3Fn y then 3 else 0 := by decide
  have hAdegNat : ∀ y : Assignment 3,
      listSum wts (fun wp => if wp.2.mem y then wp.1 * wp.2.width else 0) ≤ 8 := by decide
  refine ⟨⟨natWeightedJunta F wts 3, fun y => ?_, fun y => ?_⟩, ?_⟩
  · rw [hEv y, hEvalNat y]; dsimp only [boolInd]; cases maj3Fn y <;> norm_num
  · rw [hAd y]
    have hle : ((listSum wts (fun wp => if wp.2.mem y then wp.1 * wp.2.width else 0) : Nat) : F) ≤
        8 := by exact_mod_cast hAdegNat y
    linarith
  · let wt3 : Assignment 3 → Nat := fun z =>
      (if z 0 then 1 else 0) + (if z 1 then 1 else 0) + (if z 2 then 1 else 0)
    let d3 : Assignment 3 → Nat := fun z => if wt3 z = 2 then 1 else 0
    let ψ3 : Assignment 3 → Int := fun z =>
      if wt3 z = 2 then 3 else if wt3 z = 3 then -1 else -9
    have hFeas : ∀ p : PatCube 3,
        listSum (allAssignments 3) (fun z => if p.mem z then ψ3 z else 0) ≤
          (p.width : Int) *
            ((listSum (allAssignments 3)
              (fun z => if p.mem z then d3 z else 0) : Nat) : Int) := by decide
    have hlb := adeg_lb_of_int_witness (F := F) (f := maj3Fn) d3 ψ3 3 (by decide) 8
      (by decide) (by decide) (fun C => hFeas C.toPat) (by decide)
    simpa using hlb

/-! ## Section 3: Wild Example `OR₂ ∘ Maj₃²` (`adeg = 47 / 12 < 4`, GJ '16 §3.2) -/

/-- The 6-bit composed function `OR₂ ∘ Maj₃²` of Göös–Jayram Section 3.2. -/
def orMaj3SqFn : Assignment 6 → Bool :=
  fun z => composeFn or2Fn maj3Fn z

/-- Fast computable 3-bit zero-literal count avoiding `Finset.filter` in kernel `decide`. -/
def zerosCount3 (p : PatCube 3) : Nat :=
  (if p 0 == some false then 1 else 0) +
  (if p 1 == some false then 1 else 0) +
  (if p 2 == some false then 1 else 0)

/-- Fast computable 3-bit one-literal count avoiding `Finset.filter` in kernel `decide`. -/
def onesCount3 (p : PatCube 3) : Nat :=
  (if p 0 == some true then 1 else 0) +
  (if p 1 == some true then 1 else 0) +
  (if p 2 == some true then 1 else 0)

/-- Fast computable 6-bit literal count avoiding `Finset.filter` in kernel `decide`. -/
def fastWidth6 (p : PatCube 6) : Nat :=
  (if (p 0).isSome then 1 else 0) + (if (p 1).isSome then 1 else 0) +
  (if (p 2).isSome then 1 else 0) + (if (p 3).isSome then 1 else 0) +
  (if (p 4).isSome then 1 else 0) + (if (p 5).isSome then 1 else 0)

private theorem fastWidth6_eq (p : PatCube 6) : fastWidth6 p = p.width := by
  dsimp only [fastWidth6, PatCube.width]
  rw [Finset.card_filter]
  have huniv : (univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton]
  ac_rfl

/-- Canonical unordered orbit key `((n0_A, n1_A), (n0_B, n1_B))` of a 6-bit pattern `p : PatCube 6`
under `(S₃ × S₃) ⋊ S₂`, returning its scaled integer weight `1944 · w_p` in the optimal 9-orbit
conical junta for `OR₂ ∘ Maj₃²` (`0` outside the 9 active 1-monochromatic orbits). -/
def orMaj3SqWeight1944 (p : PatCube 6) : Nat :=
  let a0 := (if p 0 == some false then 1 else 0) + (if p 1 == some false then 1 else 0) +
    (if p 2 == some false then 1 else 0)
  let a1 := (if p 0 == some true then 1 else 0) + (if p 1 == some true then 1 else 0) +
    (if p 2 == some true then 1 else 0)
  let b0 := (if p 3 == some false then 1 else 0) + (if p 4 == some false then 1 else 0) +
    (if p 5 == some false then 1 else 0)
  let b1 := (if p 3 == some true then 1 else 0) + (if p 4 == some true then 1 else 0) +
    (if p 5 == some true then 1 else 0)
  let (x0, x1, y0, y1) :=
    if a0 < b0 || (a0 == b0 && a1 ≤ b1) then (a0, a1, b0, b1) else (b0, b1, a0, a1)
  if x0 == 0 && x1 == 0 && y0 == 0 && y1 == 2 then 117
  else if x0 == 0 && x1 == 0 && y0 == 1 && y1 == 2 then 369
  else if x0 == 0 && x1 == 2 && y0 == 0 && y1 == 3 then 207
  else if x0 == 0 && x1 == 2 && y0 == 1 && y1 == 0 then 98
  else if x0 == 0 && x1 == 2 && y0 == 2 && y1 == 1 then 335
  else if x0 == 0 && x1 == 3 && y0 == 1 && y1 == 2 then 606
  else if x0 == 0 && x1 == 3 && y0 == 3 && y1 == 0 then 711
  else if x0 == 1 && x1 == 0 && y0 == 1 && y1 == 2 then 388
  else if x0 == 1 && x1 == 2 && y0 == 2 && y1 == 1 then 151
  else 0

private def allBools2 : List Bool := [false, true]

private def allOptBools : List (Option Bool) := [none, some false, some true]

private theorem mem_allBools2 (b : Bool) : b ∈ allBools2 := by
  cases b <;> decide

private theorem mem_allOptBools (ob : Option Bool) : ob ∈ allOptBools := by
  cases ob with
  | none => decide
  | some b => cases b <;> decide

private def mkPat3 (o0 o1 o2 : Option Bool) : PatCube 3 :=
  fun i => match i.val with | 0 => o0 | 1 => o1 | _ => o2

private def joinPat3 (pA pB : PatCube 3) : PatCube 6 :=
  fun k => match k.val with
    | 0 => pA 0 | 1 => pA 1 | 2 => pA 2
    | 3 => pB 0 | 4 => pB 1 | _ => pB 2

private def allPatCubes3 : List (PatCube 3) :=
  allOptBools.flatMap fun o0 =>
    allOptBools.flatMap fun o1 =>
      allOptBools.map fun o2 => mkPat3 o0 o1 o2

private theorem mem_allPatCubes3 (p : PatCube 3) : p ∈ allPatCubes3 := by
  have hp : mkPat3 (p 0) (p 1) (p 2) = p := by
    funext ⟨i, hi⟩
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | i + 3 => omega
  rw [← hp]
  dsimp only [allPatCubes3]
  rw [List.mem_flatMap]
  refine ⟨p 0, mem_allOptBools _, List.mem_flatMap.mpr ⟨p 1, mem_allOptBools _, ?_⟩⟩
  exact List.mem_map.mpr ⟨p 2, mem_allOptBools _, rfl⟩

private def mkAssign6 (b0 b1 b2 b3 b4 b5 : Bool) : Assignment 6 :=
  fun k => match k.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5

private theorem mkAssign6_eta (z : Assignment 6) :
    mkAssign6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = z := by
  funext ⟨k, hk⟩
  match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | k + 6 => omega

private theorem listSum_allAssignments6_eq {M : Type} [AddCommMonoid M] (g : Assignment 6 → M) :
    listSum (allAssignments 6) g =
      listSum allBools2 fun b0 => listSum allBools2 fun b1 => listSum allBools2 fun b2 =>
        listSum allBools2 fun b3 => listSum allBools2 fun b4 => listSum allBools2 fun b5 =>
          g (mkAssign6 b0 b1 b2 b3 b4 b5) := by
  rw [listSum_allAssignments_eq_univ_sum]
  let e : (Bool × Bool × Bool × Bool × Bool × Bool) ≃ Assignment 6 :=
    { toFun := fun ⟨b0, b1, b2, b3, b4, b5⟩ => mkAssign6 b0 b1 b2 b3 b4 b5
      invFun := fun z => (z 0, z 1, z 2, z 3, z 4, z 5)
      left_inv := fun ⟨b0, b1, b2, b3, b4, b5⟩ => rfl
      right_inv := mkAssign6_eta }
  rw [← Fintype.sum_equiv e (fun t => g (e t)) g (fun _ => rfl)]
  have hbool : ∀ (f : Bool → M), (∑ b : Bool, f b) = listSum allBools2 f := fun f => by
    have hu : (univ : Finset Bool) = {false, true} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [allBools2, listSum, List.foldr]
    rw [add_zero]
  simp only [Fintype.sum_prod_type, hbool]
  rfl

private def activeOrMaj3SqPats : List (PatCube 6) :=
  allPatCubes3.flatMap fun pA =>
    (allPatCubes3.map (joinPat3 pA)).filter fun p => decide (0 < orMaj3SqWeight1944 p)

/-- Explicit 9-orbit (`98`-conjunction) conical junta over `F` computing `OR₂ ∘ Maj₃²` with
worst-case average degree `47 / 12 < 4` (`GJ '16` §3.2). -/
def orMaj3SqJunta (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ConicalJunta 6 F :=
  natWeightedJunta F (activeOrMaj3SqPats.map fun p => (orMaj3SqWeight1944 p, p)) 1944

private def fastMem6 (p : PatCube 6) (z : Assignment 6) : Bool :=
  (match p 0 with | none => true | some b => z 0 == b) &&
  (match p 1 with | none => true | some b => z 1 == b) &&
  (match p 2 with | none => true | some b => z 2 == b) &&
  (match p 3 with | none => true | some b => z 3 == b) &&
  (match p 4 with | none => true | some b => z 4 == b) &&
  (match p 5 with | none => true | some b => z 5 == b)

private theorem fastMem6_eq (p : PatCube 6) (z : Assignment 6) : fastMem6 p z = p.mem z := by
  dsimp only [fastMem6, PatCube.mem]
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hfr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

private def orMaj3SqEvalNat (z : Assignment 6) : Nat :=
  listSum activeOrMaj3SqPats fun p => if fastMem6 p z then orMaj3SqWeight1944 p else 0

private def orMaj3SqAdegNat (z : Assignment 6) : Nat :=
  listSum activeOrMaj3SqPats fun p => if fastMem6 p z then orMaj3SqWeight1944 p * fastWidth6 p else 0

private theorem activeOrMaj3SqPats_length : activeOrMaj3SqPats.length = 98 := by decide

private theorem orMaj3SqEvalNat_all :
    (allBools2.all fun b0 => allBools2.all fun b1 => allBools2.all fun b2 =>
      allBools2.all fun b3 => allBools2.all fun b4 => allBools2.all fun b5 =>
        let z := mkAssign6 b0 b1 b2 b3 b4 b5
        decide (orMaj3SqEvalNat z = if orMaj3SqFn z then 1944 else 0)) = true := by decide

private theorem orMaj3SqAdegNat_all :
    (allBools2.all fun b0 => allBools2.all fun b1 => allBools2.all fun b2 =>
      allBools2.all fun b3 => allBools2.all fun b4 => allBools2.all fun b5 =>
        let z := mkAssign6 b0 b1 b2 b3 b4 b5
        decide (orMaj3SqAdegNat z ≤ 7614)) = true := by decide

private theorem orMaj3SqAdegNat_attained :
    orMaj3SqAdegNat (mkAssign6 false true true false false true) = 7614 := by decide

private def orMaj3SqD36 (z : Assignment 6) : Nat :=
  let wtA := (if z 0 then 1 else 0) + (if z 1 then 1 else 0) + (if z 2 then 1 else 0)
  let wtB := (if z 3 then 1 else 0) + (if z 4 then 1 else 0) + (if z 5 then 1 else 0)
  if (wtA == 1 && wtB == 2) || (wtA == 2 && wtB == 1) then 2 else 0

private def orMaj3SqPsi36 (z : Assignment 6) : Int :=
  let wtA := (if z 0 then 1 else 0) + (if z 1 then 1 else 0) + (if z 2 then 1 else 0)
  let wtB := (if z 3 then 1 else 0) + (if z 4 then 1 else 0) + (if z 5 then 1 else 0)
  let u := min wtA wtB
  let v := max wtA wtB
  if v ≤ 1 then -216
  else if u == 0 && v == 2 then -3
  else if u == 1 && v == 2 then 12
  else if u == 1 && v == 3 then -2
  else if u == 2 && v == 2 then -5
  else 0

private def sum6Int (g : Assignment 6 → Int) : Int :=
  listSum allBools2 fun b0 => listSum allBools2 fun b1 => listSum allBools2 fun b2 =>
    listSum allBools2 fun b3 => listSum allBools2 fun b4 => listSum allBools2 fun b5 =>
      g (mkAssign6 b0 b1 b2 b3 b4 b5)

private def sum6Nat (g : Assignment 6 → Nat) : Nat :=
  listSum allBools2 fun b0 => listSum allBools2 fun b1 => listSum allBools2 fun b2 =>
    listSum allBools2 fun b3 => listSum allBools2 fun b4 => listSum allBools2 fun b5 =>
      g (mkAssign6 b0 b1 b2 b3 b4 b5)

private theorem orMaj3Sq_dual_check :
    (allPatCubes3.all fun pA =>
      allPatCubes3.all fun pB =>
        let p := joinPat3 pA pB
        decide (sum6Int (fun z => if fastMem6 p z then orMaj3SqPsi36 z else 0) ≤
          (fastWidth6 p : Int) *
            (sum6Nat (fun z => if fastMem6 p z then orMaj3SqD36 z else 0) : Int))) =
      true := by decide

/-- **Göös–Jayram Section 3.2 Wild Example (`gj16_orMaj3Sq_adeg_eq_47_div_12`):**
`orMaj3SqJunta F` (`98` conjunctions across `9` symmetry orbits) computes `OR₂ ∘ Maj₃²` on all `64`
inputs with exact worst-case average degree `47 / 12 < 4 = adeg(OR₂) · adeg(Maj₃)`, and no conical
junta computing `OR₂ ∘ Maj₃²` can achieve average degree strictly below `47 / 12`. -/
theorem gj16_orMaj3Sq_adeg_eq_47_div_12
    {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (orMaj3SqJunta F).terms.length = 98 ∧
    (orMaj3SqJunta F).Computes (boolInd F orMaj3SqFn) ∧
    (∀ z : Assignment 6, adegAt (orMaj3SqJunta F) 1 1 z ≤ (47 / 12 : F)) ∧
    adegAt (orMaj3SqJunta F) 1 1 ![false, true, true, false, false, true] = (47 / 12 : F) ∧
    (47 / 12 : F) < (3 / 2 : F) * (8 / 3 : F) ∧
    (∀ d : F, HasAdegLe orMaj3SqFn (1 : F) 1 d → (47 / 12 : F) ≤ d) := by
  let wts := activeOrMaj3SqPats.map fun p => (orMaj3SqWeight1944 p, p)
  obtain ⟨hEv0, hAd0⟩ := eval_and_adeg_of_nat_junta (F := F) wts 1944
  have hEvalEq : ∀ z : Assignment 6,
      (orMaj3SqJunta F).eval z = ((orMaj3SqEvalNat z : Nat) : F) / (1944 : Nat) := fun z => by
    have h1 : listSum wts (fun wp => if wp.2.mem z then wp.1 else 0) = orMaj3SqEvalNat z := by
      dsimp only [wts, orMaj3SqEvalNat]
      rw [listSum_map]
      exact listSum_congr fun p _ => by rw [fastMem6_eq p z]
    have h0 : (natWeightedJunta F wts 1944).eval z =
        ((listSum wts (fun wp => if wp.2.mem z then wp.1 else 0) : Nat) : F) / (1944 : Nat) :=
      hEv0 z
    change (natWeightedJunta F wts 1944).eval z = _
    rw [h0, h1]
  have hAdegEq : ∀ z : Assignment 6,
      adegAt (orMaj3SqJunta F) 1 1 z = ((orMaj3SqAdegNat z : Nat) : F) / (1944 : Nat) := fun z => by
    have h1 : listSum wts (fun wp => if wp.2.mem z then wp.1 * wp.2.width else 0) =
        orMaj3SqAdegNat z := by
      dsimp only [wts, orMaj3SqAdegNat]
      rw [listSum_map]
      exact listSum_congr fun p _ => by rw [fastMem6_eq p z, fastWidth6_eq p]
    have h0 : adegAt (natWeightedJunta F wts 1944) 1 1 z =
        ((listSum wts (fun wp => if wp.2.mem z then wp.1 * wp.2.width else 0) : Nat) : F) /
          (1944 : Nat) :=
      hAd0 z
    change adegAt (natWeightedJunta F wts 1944) 1 1 z = _
    rw [h0, h1]
  have hextract : ∀ (P : Assignment 6 → Bool),
      (allBools2.all fun b0 => allBools2.all fun b1 => allBools2.all fun b2 =>
        allBools2.all fun b3 => allBools2.all fun b4 => allBools2.all fun b5 =>
          P (mkAssign6 b0 b1 b2 b3 b4 b5)) = true →
      ∀ z : Assignment 6, P z = true := by
    intro P hall z
    rw [← mkAssign6_eta z]
    have h0 := (List.all_eq_true.mp hall) (z 0) (mem_allBools2 _)
    have h1 := (List.all_eq_true.mp h0) (z 1) (mem_allBools2 _)
    have h2 := (List.all_eq_true.mp h1) (z 2) (mem_allBools2 _)
    have h3 := (List.all_eq_true.mp h2) (z 3) (mem_allBools2 _)
    have h4 := (List.all_eq_true.mp h3) (z 4) (mem_allBools2 _)
    exact (List.all_eq_true.mp h4) (z 5) (mem_allBools2 _)
  refine ⟨by simp [orMaj3SqJunta, natWeightedJunta, activeOrMaj3SqPats_length],
    fun z => ?_, fun z => ?_, ?_, by norm_num, ?_⟩
  · have hspec : orMaj3SqEvalNat z = if orMaj3SqFn z then 1944 else 0 :=
      of_decide_eq_true
        (hextract (fun w => decide (orMaj3SqEvalNat w = if orMaj3SqFn w then 1944 else 0))
          orMaj3SqEvalNat_all z)
    rw [hEvalEq z, hspec]; push_cast; dsimp only [boolInd]; cases orMaj3SqFn z <;> norm_num
  · have hleNat : orMaj3SqAdegNat z ≤ 7614 :=
      of_decide_eq_true
        (hextract (fun w => decide (orMaj3SqAdegNat w ≤ 7614)) orMaj3SqAdegNat_all z)
    rw [hAdegEq z]; push_cast
    have hle : (orMaj3SqAdegNat z : F) ≤ 7614 := by exact_mod_cast hleNat
    calc (orMaj3SqAdegNat z : F) / 1944 ≤ 7614 / 1944 := by linarith
      _ = (47 / 12 : F) := by norm_num
  · have hvec : (![false, true, true, false, false, true] : Assignment 6) =
        mkAssign6 false true true false false true := by
      funext ⟨k, hk⟩
      match k with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | k + 6 => omega
    rw [hAdegEq, hvec, orMaj3SqAdegNat_attained]; push_cast; norm_num
  · have hFeas : ∀ C : Cube 6,
        listSum (allAssignments 6) (fun z => if C.toPat.mem z then orMaj3SqPsi36 z else 0) ≤
          (C.toPat.width : Int) *
            ((listSum (allAssignments 6)
              (fun z => if C.toPat.mem z then orMaj3SqD36 z else 0) : Nat) : Int) := by
      intro C
      let pA : PatCube 3 := mkPat3 (C.toPat 0) (C.toPat 1) (C.toPat 2)
      let pB : PatCube 3 := mkPat3 (C.toPat 3) (C.toPat 4) (C.toPat 5)
      have hjoin : joinPat3 pA pB = C.toPat := by
        funext ⟨k, hk⟩
        match k with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | k + 6 => omega
      have h1 := (List.all_eq_true.mp orMaj3Sq_dual_check) pA (mem_allPatCubes3 pA)
      have h2 := of_decide_eq_true ((List.all_eq_true.mp h1) pB (mem_allPatCubes3 pB))
      rw [fastWidth6_eq, hjoin] at h2
      have hL : listSum (allAssignments 6)
            (fun z => if C.toPat.mem z then orMaj3SqPsi36 z else 0) =
          sum6Int (fun z => if fastMem6 C.toPat z then orMaj3SqPsi36 z else 0) := by
        have hc : ∀ z ∈ allAssignments 6,
            (if C.toPat.mem z then orMaj3SqPsi36 z else 0) =
            (if fastMem6 C.toPat z then orMaj3SqPsi36 z else 0) := fun z _ => by
          rw [fastMem6_eq]
        rw [listSum_congr hc, listSum_allAssignments6_eq]; rfl
      have hR : listSum (allAssignments 6)
            (fun z => if C.toPat.mem z then orMaj3SqD36 z else 0) =
          sum6Nat (fun z => if fastMem6 C.toPat z then orMaj3SqD36 z else 0) := by
        have hc : ∀ z ∈ allAssignments 6,
            (if C.toPat.mem z then orMaj3SqD36 z else 0) =
            (if fastMem6 C.toPat z then orMaj3SqD36 z else 0) := fun z _ => by
          rw [fastMem6_eq]
        rw [listSum_congr hc, listSum_allAssignments6_eq]; rfl
      rwa [hL, hR]
    have hDsum : listSum (allAssignments 6) orMaj3SqD36 = 36 := by
      rw [listSum_allAssignments6_eq]; decide
    have hDsupp : (allAssignments 6).all
        (fun z => orMaj3SqFn z || decide (orMaj3SqD36 z = 0)) = true := by
      rw [List.all_eq_true]
      intro z _
      exact hextract (fun z => orMaj3SqFn z || decide (orMaj3SqD36 z = 0)) (by decide) z
    have hVal : listSum (allAssignments 6)
        (fun z => if orMaj3SqFn z then orMaj3SqPsi36 z else 0) = 141 := by
      rw [listSum_allAssignments6_eq]; decide
    have hlb := adeg_lb_of_int_witness (F := F) (f := orMaj3SqFn)
      orMaj3SqD36 orMaj3SqPsi36 36 (by decide) 141 hDsum hDsupp hFeas hVal
    intro d hd
    have h1 := hlb d hd
    push_cast at h1
    linarith

/-! ## Section 4: Balanced LP-Dual Certificates (Definition 4.1) & Constructors -/

/-- Nonnegative part `X_{≥ 0} := max X 0` (GJ '16 Definition 4.1). -/
def posPart {F : Type} [Zero F] [LinearOrder F] (x : F) : F :=
  max x 0

/-- `posPart x = max x 0` satisfies `0 ≤ posPart x` and `x ≤ posPart x`. -/
theorem posPart_bounds {F : Type} [Zero F] [LinearOrder F] (x : F) :
    0 ≤ posPart x ∧ x ≤ posPart x :=
  ⟨le_max_right x 0, le_max_left x 0⟩

/-- Equivalence of `posPart x + y ≤ z` with the pair of linear inequalities `x + y ≤ z ∧ y ≤ z`
(GJ '16 Eq. `(5)` vs. `(5')`). -/
theorem posPart_add_le_iff {F : Type} [AddCommGroup F] [LinearOrder F] [IsOrderedAddMonoid F]
    (x y z : F) :
    posPart x + y ≤ z ↔ (x + y ≤ z ∧ y ≤ z) := by
  dsimp only [posPart]
  constructor
  · intro h
    have h1 : x + y ≤ max x 0 + y := add_le_add (le_max_left x 0) (le_refl y)
    have h2 : 0 + y ≤ max x 0 + y := add_le_add (le_max_right x 0) (le_refl y)
    rw [zero_add] at h2
    exact ⟨le_trans h1 h, le_trans h2 h⟩
  · rintro ⟨h1, h2⟩
    rcases le_total x 0 with hx | hx
    · rwa [max_eq_right hx, zero_add]
    · rwa [max_eq_left hx]

/-- Nonnegative homogeneity of `posPart`: `posPart (α * x) = α * posPart x` for `0 ≤ α`. -/
theorem posPart_mul_nonneg {F : Type} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {α : F} (hα : 0 ≤ α) (x : F) :
    posPart (α * x) = α * posPart x := by
  dsimp only [posPart]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hα hx)]
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hα hx)]

/-- A function `Ψ : Assignment n → F` is **balanced** if `∑ x, Ψ x = 0` (GJ '16 Definition 4.1). -/
def IsBalanced {n : Nat} {F : Type} [AddCommMonoid F] (Ψ : Assignment n → F) : Prop :=
  (∑ x : Assignment n, Ψ x) = 0

/-- An **`(a₀, a₁; b₀, b₁)`-certificate** for `f : Assignment n → Bool` over `F`
(GJ '16 Definition 4.1):
- `D false` and `D true` are probability distributions supported on `f⁻¹(false)` and `f⁻¹(true)`,
- `Ψ v z = a_v * (D v z - D (!v) z)` (automatically balanced),
- `ΨHat v` is balanced and supported on `f⁻¹(v)`,
- for every conjunction `C : Cube n` and `v : Bool`,
  `⟨Ψ_v, C⟩_{≥ 0} + ⟨Ψ̂_v, C⟩ ≤ adeg_{D_v}(C; b₀, b₁)`. -/
structure ConicalDualCert {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    (f : Assignment n → Bool) (a₀ a₁ b₀ b₁ : F) where
  D : Bool → Assignment n → F
  ΨHat : Bool → Assignment n → F
  ha₀ : 0 ≤ a₀
  ha₁ : 0 ≤ a₁
  hb₀ : 0 ≤ b₀
  hb₁ : 0 ≤ b₁
  dist_valid : ∀ v : Bool, IsFiberProbDist (D v) f v
  hat_balanced : ∀ v : Bool, IsBalanced (ΨHat v)
  hat_support : ∀ (v : Bool) (z : Assignment n), f z ≠ v → ΨHat v z = 0
  feasible : ∀ (v : Bool) (C : Cube n),
    let a := if v then a₁ else a₀
    let Ψv : Assignment n → F := fun z => a * (D v z - D (!v) z)
    posPart (dotAssign Ψv (C.ind F)) + dotAssign (ΨHat v) (C.ind F) ≤
      adegDistCube (D v) C b₀ b₁

/-- Primary dual component `Ψ_v = a_v (D_v - D_{1 - v})` of a `ConicalDualCert`. -/
def ConicalDualCert.Ψ {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    {f : Assignment n → Bool} {a₀ a₁ b₀ b₁ : F}
    (cert : ConicalDualCert f a₀ a₁ b₀ b₁) (v : Bool) (z : Assignment n) : F :=
  (if v then a₁ else a₀) * (cert.D v z - cert.D (!v) z)

/-- `cert.Ψ v` is always balanced (`∑ z, Ψ_v(z) = 0`). -/
theorem ConicalDualCert.Ψ_balanced {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    {f : Assignment n → Bool} {a₀ a₁ b₀ b₁ : F}
    (cert : ConicalDualCert f a₀ a₁ b₀ b₁) (v : Bool) :
    IsBalanced (cert.Ψ v) := by
  dsimp only [IsBalanced, ConicalDualCert.Ψ]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    (cert.dist_valid v).sum_one, (cert.dist_valid (!v)).sum_one, sub_self, mul_zero]

/-- Correlation identity `⟨Ψ₁ + Ψ̂₁, boolInd F f⟩ = a₁` (GJ '16 §4 Discussion). -/
theorem ConicalDualCert.dot_true_eq {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    {f : Assignment n → Bool} {a₀ a₁ b₀ b₁ : F}
    (cert : ConicalDualCert f a₀ a₁ b₀ b₁) :
    dotAssign (fun z => cert.Ψ true z + cert.ΨHat true z) (boolInd F f) = a₁ := by
  rw [dotAssign_eq_sum]
  have hsplit : (∑ z : Assignment n, (cert.Ψ true z + cert.ΨHat true z) * boolInd F f z) =
      (∑ z : Assignment n, cert.Ψ true z * boolInd F f z) +
      (∑ z : Assignment n, cert.ΨHat true z * boolInd F f z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => add_mul _ _ _
  rw [hsplit]
  have hhat : (∑ z : Assignment n, cert.ΨHat true z * boolInd F f z) = 0 := by
    have heq : ∀ z : Assignment n, cert.ΨHat true z * boolInd F f z = cert.ΨHat true z := by
      intro z
      dsimp only [boolInd]
      cases hf : f z with
      | false =>
          rw [ite_neg (by decide), mul_zero, cert.hat_support true z (by rw [hf]; decide)]
      | true => simp
    simp only [heq]
    exact cert.hat_balanced true
  have hψ : (∑ z : Assignment n, cert.Ψ true z * boolInd F f z) = a₁ := by
    have heq : ∀ z : Assignment n, cert.Ψ true z * boolInd F f z = a₁ * cert.D true z := by
      intro z
      rw [ConicalDualCert.Ψ, boolInd]
      cases hf : f z with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
          rw [(cert.dist_valid true).support z (by rw [hf]; decide), mul_zero]
      | true =>
          simp only [↓reduceIte, mul_one, Bool.not_true]
          rw [(cert.dist_valid false).support z (by rw [hf]; decide), sub_zero]
    simp only [heq, ← Finset.mul_sum, (cert.dist_valid true).sum_one, mul_one]
  rw [hψ, hhat, add_zero]

/-- `‖cert.Ψ v‖₁ ≤ 2 * a_v` because `D_v` and `D_{!v}` have disjoint supports and sum to `1`. -/
theorem ConicalDualCert.l1Norm_Ψ_eq {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {a₀ a₁ b₀ b₁ : F}
    (cert : ConicalDualCert f a₀ a₁ b₀ b₁) (v : Bool) :
    l1NormAssign (cert.Ψ v) = 2 * (if v then a₁ else a₀) := by
  rw [l1NormAssign_eq_sum]
  set a := if v then a₁ else a₀
  have ha : 0 ≤ a := by cases v <;> [exact cert.ha₀; exact cert.ha₁]
  have hpt : ∀ z : Assignment n, |cert.Ψ v z| = a * (cert.D v z + cert.D (!v) z) := by
    intro z
    dsimp only [ConicalDualCert.Ψ]
    rw [abs_mul, abs_of_nonneg ha]
    congr 1
    by_cases hfv : f z = v
    · have h0 : cert.D (!v) z = 0 :=
        (cert.dist_valid (!v)).support z (by rw [hfv]; cases v <;> decide)
      rw [h0, sub_zero, add_zero, abs_of_nonneg ((cert.dist_valid v).nonneg z)]
    · have h0 : cert.D v z = 0 := (cert.dist_valid v).support z hfv
      rw [h0, zero_sub, zero_add, abs_neg, abs_of_nonneg ((cert.dist_valid (!v)).nonneg z)]
  simp only [hpt, ← Finset.mul_sum, Finset.sum_add_distrib,
    (cert.dist_valid v).sum_one, (cert.dist_valid (!v)).sum_one]
  ring

/-- Every `(a₀, a₁; b₀, b₁)`-certificate witnesses `adeg(f; b₀, b₁) ≥ a₁` and
`adeg(¬f; b₀, b₁) ≥ a₀` (GJ '16 Eq. `(3)`). -/
theorem ConicalDualCert.adeg_lower_bounds {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {a₀ a₁ b₀ b₁ : F}
    (cert : ConicalDualCert f a₀ a₁ b₀ b₁) :
    (∀ d : F, HasAdegLe f b₀ b₁ d → a₁ ≤ d) ∧
    (∀ d : F, HasAdegLe (fun z => !(f z)) b₀ b₁ d → a₀ ≤ d) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · rw [← cert.dot_true_eq]
    refine lp_weak_duality_adeg (cert.dist_valid true)
      (fun z => cert.Ψ true z + cert.ΨHat true z) b₀ b₁ d (fun C => ?_) hd
    have hf := (posPart_add_le_iff _ _ _).mp (cert.feasible true C)
    have hlin : dotAssign (fun z => cert.Ψ true z + cert.ΨHat true z) (C.ind F) =
        dotAssign (cert.Ψ true) (C.ind F) + dotAssign (cert.ΨHat true) (C.ind F) := by
      simp only [dotAssign_eq_sum, add_mul, Finset.sum_add_distrib]
    rw [hlin]
    exact hf.1
  · have hdot0 : dotAssign (fun z => cert.Ψ false z + cert.ΨHat false z)
        (boolInd F (fun z => !(f z))) = a₀ := by
      rw [dotAssign_eq_sum]
      have hpt : ∀ z : Assignment n,
          (cert.Ψ false z + cert.ΨHat false z) * boolInd F (fun z => !(f z)) z =
          a₀ * cert.D false z + cert.ΨHat false z := by
        intro z
        rw [ConicalDualCert.Ψ, boolInd]
        cases hf : f z with
        | false =>
            simp only [hf, Bool.false_eq_true, Bool.not_false, ↓reduceIte, mul_one]
            rw [(cert.dist_valid true).support z (by rw [hf]; decide), sub_zero]
        | true =>
            simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_zero]
            rw [(cert.dist_valid false).support z (by rw [hf]; decide),
              cert.hat_support false z (by rw [hf]; decide), mul_zero, add_zero]
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [(cert.dist_valid false).sum_one, cert.hat_balanced false, mul_one, add_zero]
    rw [← hdot0]
    have hD0 : IsFiberProbDist (cert.D false) (fun z => !(f z)) true :=
      ⟨(cert.dist_valid false).nonneg, (cert.dist_valid false).sum_one,
       fun z hz => (cert.dist_valid false).support z (by cases hfz : f z <;> simp_all)⟩
    refine lp_weak_duality_adeg hD0 (fun z => cert.Ψ false z + cert.ΨHat false z)
      b₀ b₁ d (fun C => ?_) hd
    have hf := (posPart_add_le_iff _ _ _).mp (cert.feasible false C)
    have hlin : dotAssign (fun z => cert.Ψ false z + cert.ΨHat false z) (C.ind F) =
        dotAssign (cert.Ψ false) (C.ind F) + dotAssign (cert.ΨHat false) (C.ind F) := by
      simp only [dotAssign_eq_sum, add_mul, Finset.sum_add_distrib]
    rw [hlin]
    exact hf.1

/-- An **`(a₀, a₁; b₀, b₁; c)`-certificate** for `f : Assignment n → Bool` (GJ '16 §6):
a `ConicalDualCert f a₀ a₁ b₀ b₁` additionally satisfying `max_v ‖Ψ̂_v‖₁ ≤ c`. -/
structure NormedConicalDualCert {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    (f : Assignment n → Bool) (a₀ a₁ b₀ b₁ c : F) extends ConicalDualCert f a₀ a₁ b₀ b₁ where
  hc : 0 ≤ c
  hat_l1_le : ∀ v : Bool, l1NormAssign (ΨHat v) ≤ c

/-- The 1-bit identity function `idFn(x) = x₀`. -/
def id1Fn (x : Assignment 1) : Bool :=
  x ⟨0, by decide⟩

/-- Exact `(1, 1; 1, 1; 0)`-certificate for the 1-bit identity `id1Fn` (`γ₀ = 0`). -/
def id1NormedCert (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    NormedConicalDualCert id1Fn (1 : F) 1 1 1 0 where
  D v z := if z 0 = v then 1 else 0
  ΨHat _ _ := 0
  ha₀ := zero_le_one
  ha₁ := zero_le_one
  hb₀ := zero_le_one
  hb₁ := zero_le_one
  hc := le_rfl
  dist_valid v := by
    refine ⟨fun z => by split <;> norm_num, ?_, fun z hz => ite_neg (by simpa [id1Fn] using hz)⟩
    have hcard : (univ.filter fun z : Assignment 1 => z 0 = v).card = 1 := by
      cases v <;> decide
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard]
    norm_num
  hat_balanced _ := by simp [IsBalanced]
  hat_support _ _ _ := rfl
  feasible v C := by
    dsimp only [adegDistCube]
    rw [Cube.weightedWidth_one_one, ← C.toPat_width]
    simp only [dotAssign_eq_sum, Cube.ind, ← C.toPat_mem, zero_mul, Finset.sum_const_zero, add_zero]
    have hInt : ∀ (vb : Bool) (p : PatCube 1),
        max (∑ z : Assignment 1,
          if p.mem z then ((if z 0 = vb then (1 : Int) else 0) -
            (if z 0 = !vb then 1 else 0)) else 0) 0 ≤
          (p.width : Int) *
            (∑ z : Assignment 1, if p.mem z then (if z 0 = vb then (1 : Int) else 0) else 0) := by
      decide
    have hpF := Int.cast_le (R := F).mpr (hInt v C.toPat)
    push_cast at hpF
    have hL : posPart (∑ z : Assignment 1,
          (if v = true then (1 : F) else 1) *
            ((if z 0 = v then 1 else 0) - (if z 0 = !v then 1 else 0)) *
            (if C.toPat.mem z = true then 1 else 0)) =
        max (∑ z : Assignment 1,
          if C.toPat.mem z = true then
            ((if z 0 = v then (1 : F) else 0) - (if z 0 = !v then 1 else 0)) else 0) 0 := by
      dsimp only [posPart]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      cases v <;> cases C.toPat.mem z <;> simp
    have hR : (∑ z : Assignment 1,
          (if z 0 = v then (1 : F) else 0) * (if C.toPat.mem z = true then 1 else 0)) =
        ∑ z : Assignment 1, if C.toPat.mem z = true then (if z 0 = v then (1 : F) else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      cases C.toPat.mem z <;> simp
    rw [hL, hR]
    simpa using hpF
  hat_l1_le _ := by simp [l1NormAssign_eq_sum]

/-- Transport a `NormedConicalDualCert` along any coordinate bijection `e : Fin n₁ ≃ Fin n₂`
intertwining `f₁` and `f₂` (`∀ z₂, f₂ z₂ = f₁ (fun i => z₂ (e i))`). -/
def NormedConicalDualCert.reindex {n₁ n₂ : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f₁ : Assignment n₁ → Bool} {f₂ : Assignment n₂ → Bool}
    {a₀ a₁ b₀ b₁ c : F}
    (cert : NormedConicalDualCert f₁ a₀ a₁ b₀ b₁ c)
    (e : Fin n₁ ≃ Fin n₂)
    (hf : ∀ z₂ : Assignment n₂, f₂ z₂ = f₁ (fun i => z₂ (e i))) :
    NormedConicalDualCert f₂ a₀ a₁ b₀ b₁ c :=
  let pull : Assignment n₂ ≃ Assignment n₁ :=
    { toFun := fun z₂ i => z₂ (e i)
      invFun := fun z₁ j => z₁ (e.symm j)
      left_inv := fun z₂ => by funext j; simp
      right_inv := fun z₁ => by funext i; simp }
  { D := fun v z₂ => cert.D v (pull z₂)
    ΨHat := fun v z₂ => cert.ΨHat v (pull z₂)
    ha₀ := cert.ha₀
    ha₁ := cert.ha₁
    hb₀ := cert.hb₀
    hb₁ := cert.hb₁
    hc := cert.hc
    dist_valid := fun v =>
      { nonneg := fun z₂ => (cert.dist_valid v).nonneg (pull z₂)
        sum_one := by
          rw [Fintype.sum_equiv pull (fun z₂ => cert.D v (pull z₂)) (cert.D v) (fun _ => rfl)]
          exact (cert.dist_valid v).sum_one
        support := fun z₂ hz₂ =>
          (cert.dist_valid v).support (pull z₂) (by
            have hp : pull z₂ = fun i => z₂ (e i) := rfl
            rw [hp, ← hf z₂]; exact hz₂) }
    hat_balanced := fun v => by
      dsimp only [IsBalanced]
      rw [Fintype.sum_equiv pull (fun z₂ => cert.ΨHat v (pull z₂)) (cert.ΨHat v) (fun _ => rfl)]
      exact cert.hat_balanced v
    hat_support := fun v z₂ hz₂ =>
      cert.hat_support v (pull z₂) (by
        have hp : pull z₂ = fun i => z₂ (e i) := rfl
        rw [hp, ← hf z₂]; exact hz₂)
    feasible := fun v C₂ => by
      let C₁ : Cube n₁ := Cube.ofPat fun i => C₂.toPat (e i)
      have hmem : ∀ z₂ : Assignment n₂, C₁.mem (pull z₂) = C₂.mem z₂ := by
        intro z₂
        rw [Cube.ofPat_mem, ← C₂.toPat_mem z₂]
        dsimp only [PatCube.mem]
        cases h : (List.finRange n₂).all (fun j =>
            match C₂.toPat j with | none => true | some b => z₂ j == b) with
        | true =>
            rw [List.all_eq_true] at h ⊢
            intro i _
            exact h (e i) (List.mem_finRange _)
        | false =>
            rw [Bool.eq_false_iff] at h ⊢
            intro hall; apply h
            rw [List.all_eq_true] at hall ⊢
            intro j _
            have := hall (e.symm j) (List.mem_finRange _)
            simpa [pull] using this
      have hdot : ∀ g : Assignment n₁ → F,
          dotAssign (fun z₂ => g (pull z₂)) (C₂.ind F) = dotAssign g (C₁.ind F) := by
        intro g
        simp only [dotAssign_eq_sum]
        refine Fintype.sum_equiv pull
          (fun z₂ => g (pull z₂) * C₂.ind F z₂)
          (fun z₁ => g z₁ * C₁.ind F z₁) fun z₂ => ?_
        dsimp only [Cube.ind]; rw [hmem z₂]
      have hz0 : C₁.zerosCount = C₂.zerosCount := by
        rw [(Cube.ofPat_counts _).1, ← C₂.toPat_zerosCount]
        dsimp only [PatCube.zerosCount]
        simp only [Finset.card_filter]
        exact Fintype.sum_equiv e
          (fun i => if C₂.toPat (e i) = some false then 1 else 0)
          (fun j => if C₂.toPat j = some false then 1 else 0) (fun _ => rfl)
      have hz1 : C₁.onesCount = C₂.onesCount := by
        rw [(Cube.ofPat_counts _).2.1, ← C₂.toPat_onesCount]
        dsimp only [PatCube.onesCount]
        simp only [Finset.card_filter]
        exact Fintype.sum_equiv e
          (fun i => if C₂.toPat (e i) = some true then 1 else 0)
          (fun j => if C₂.toPat j = some true then 1 else 0) (fun _ => rfl)
      have hww : C₂.weightedWidth b₀ b₁ = C₁.weightedWidth b₀ b₁ := by
        dsimp only [Cube.weightedWidth]; rw [hz0, hz1]
      dsimp only [adegDistCube]
      rw [hww, hdot (cert.D v), hdot (cert.ΨHat v),
        hdot (fun z₁ => (if v = true then a₁ else a₀) * (cert.D v z₁ - cert.D (!v) z₁))]
      exact cert.feasible v C₁
    hat_l1_le := fun v => by
      have heq : l1NormAssign (fun z₂ => cert.ΨHat v (pull z₂)) = l1NormAssign (cert.ΨHat v) := by
        simp only [l1NormAssign_eq_sum]
        exact Fintype.sum_equiv pull (fun z₂ => |cert.ΨHat v (pull z₂)|)
          (fun z₁ => |cert.ΨHat v z₁|) (fun _ => rfl)
      rw [heq]; exact cert.hat_l1_le v }

/-- Uniform scalar rescaling: any `(a₀, a₁; 1, 1; c)`-certificate scales by `α ≥ 0` to an
`(α * a₀, α * a₁; α, α; α * c)`-certificate (GJ '16 Figure 3 & §6.3). -/
def NormedConicalDualCert.scale {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {a₀ a₁ c : F}
    (cert : NormedConicalDualCert f a₀ a₁ 1 1 c) (α : F) (hα : 0 ≤ α) :
    NormedConicalDualCert f (α * a₀) (α * a₁) α α (α * c) where
  D := cert.D
  ΨHat v z := α * cert.ΨHat v z
  ha₀ := mul_nonneg hα cert.ha₀
  ha₁ := mul_nonneg hα cert.ha₁
  hb₀ := hα
  hb₁ := hα
  hc := mul_nonneg hα cert.hc
  dist_valid := cert.dist_valid
  hat_balanced v := by
    dsimp only [IsBalanced]
    rw [← Finset.mul_sum, cert.hat_balanced v, mul_zero]
  hat_support v z hz := by rw [cert.hat_support v z hz, mul_zero]
  feasible v C := by
    dsimp only [adegDistCube]
    rw [Cube.weightedWidth_same]
    have hf := mul_le_mul_of_nonneg_left (cert.feasible v C) hα
    dsimp only [adegDistCube] at hf
    rw [Cube.weightedWidth_one_one] at hf
    have hpos : posPart (dotAssign
          (fun z => (if v = true then α * a₁ else α * a₀) * (cert.D v z - cert.D (!v) z))
          (C.ind F)) =
        α * posPart (dotAssign
          (fun z => (if v = true then a₁ else a₀) * (cert.D v z - cert.D (!v) z))
          (C.ind F)) := by
      rw [← posPart_mul_nonneg hα]
      congr 1
      simp only [dotAssign_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      cases v <;> (simp; ring)
    have hhat : dotAssign (fun z => α * cert.ΨHat v z) (C.ind F) =
        α * dotAssign (cert.ΨHat v) (C.ind F) := by
      simp only [dotAssign_eq_sum, Finset.mul_sum, mul_assoc]
    rw [hpos, hhat]
    linarith
  hat_l1_le v := by
    have hl1 : l1NormAssign (fun z => α * cert.ΨHat v z) = α * l1NormAssign (cert.ΨHat v) := by
      simp only [l1NormAssign_eq_sum, abs_mul, abs_of_nonneg hα, ← Finset.mul_sum]
    rw [hl1]
    exact mul_le_mul_of_nonneg_left (cert.hat_l1_le v) hα

/-- Self-dual certificate constructor (`GJ '16` Figure 3 & Table 1): when `f(¬z) = ¬f(z)` and
`b₀ = b₁ = b`, verifying the `v = true` conditions on `(D₁, ΨHat₁)` automatically generates a
complete `(a, a; b, b; c)`-certificate with `D₀(z) = D₁(¬z)` and `ΨHat₀(z) = ΨHat₁(¬z)`. -/
def NormedConicalDualCert.ofSelfDual {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool}
    (hsd : ∀ z : Assignment n, f (negAssign z) = !(f z))
    (D₁ ΨHat₁ : Assignment n → F) (a b c : F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD₁ : IsFiberProbDist D₁ f true)
    (hbal₁ : IsBalanced ΨHat₁)
    (hsupp₁ : ∀ z : Assignment n, f z ≠ true → ΨHat₁ z = 0)
    (hfeas₁ : ∀ C : Cube n,
      posPart (dotAssign (fun z => a * (D₁ z - D₁ (negAssign z))) (C.ind F)) +
        dotAssign ΨHat₁ (C.ind F) ≤ adegDistCube D₁ C b b)
    (hl1 : l1NormAssign ΨHat₁ ≤ c) :
    NormedConicalDualCert f a a b b c where
  D v z := if v then D₁ z else D₁ (negAssign z)
  ΨHat v z := if v then ΨHat₁ z else ΨHat₁ (negAssign z)
  ha₀ := ha
  ha₁ := ha
  hb₀ := hb
  hb₁ := hb
  hc := hc
  dist_valid v := by
    cases v with
    | true => simpa using hD₁
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun z => hD₁.nonneg (negAssign z), ?_, fun z hz => ?_⟩
        · rw [Fintype.sum_equiv (negAssignEquiv n) (fun z => D₁ (negAssign z)) D₁
            (fun _ => rfl)]
          exact hD₁.sum_one
        · refine hD₁.support (negAssign z) fun htr => hz ?_
          rw [hsd z] at htr
          cases hfz : f z <;> simp_all
  hat_balanced v := by
    cases v with
    | true => exact hbal₁
    | false =>
        dsimp only [IsBalanced]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Fintype.sum_equiv (negAssignEquiv n) (fun z => ΨHat₁ (negAssign z)) ΨHat₁
          (fun _ => rfl)]
        exact hbal₁
  hat_support v z hz := by
    cases v with
    | true => exact hsupp₁ z hz
    | false =>
        refine hsupp₁ (negAssign z) fun htr => hz ?_
        rw [hsd z] at htr
        cases hfz : f z <;> simp_all
  feasible v C := by
    cases v with
    | true => simpa using hfeas₁ C
    | false =>
        simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        let Cneg : Cube n :=
          { fixed := C.fixed
            fixed_nodup := C.fixed_nodup
            assign := fun i => !(C.assign i) }
        have hmem_neg : ∀ z : Assignment n, Cneg.mem (negAssign z) = C.mem z := by
          intro z
          dsimp only [Cube.mem, Cneg, negAssign]
          have : ∀ i : Fin n, ((!(z i)) == (!(C.assign i))) = (z i == C.assign i) := by
            intro i; cases z i <;> cases C.assign i <;> rfl
          simp [this]
        have hw_neg : Cneg.width = C.width := rfl
        have hdot_eq : ∀ g : Assignment n → F,
            dotAssign (fun z => g (negAssign z)) (C.ind F) = dotAssign g (Cneg.ind F) := by
          intro g
          simp only [dotAssign_eq_sum]
          refine Fintype.sum_equiv (negAssignEquiv n)
            (fun z => g (negAssign z) * C.ind F z)
            (fun u => g u * Cneg.ind F u) fun z => ?_
          dsimp only [negAssignEquiv, Equiv.coe_fn_mk, Cube.ind]
          rw [hmem_neg z]
        have h1 : dotAssign (fun z => a * (D₁ (negAssign z) - D₁ z)) (C.ind F) =
            dotAssign (fun u => a * (D₁ u - D₁ (negAssign u))) (Cneg.ind F) := by
          rw [← hdot_eq (fun u => a * (D₁ u - D₁ (negAssign u)))]
          congr 1; funext z; simp [negAssign_involutive]
        have h2 : dotAssign (fun z => ΨHat₁ (negAssign z)) (C.ind F) =
            dotAssign ΨHat₁ (Cneg.ind F) := hdot_eq ΨHat₁
        have h3 : adegDistCube (fun z => D₁ (negAssign z)) C b b =
            adegDistCube D₁ Cneg b b := by
          dsimp only [adegDistCube]
          rw [Cube.weightedWidth_same, Cube.weightedWidth_same, hw_neg, hdot_eq D₁]
        rw [h1, h2, h3]
        exact hfeas₁ Cneg
  hat_l1_le v := by
    cases v with
    | true => exact hl1
    | false =>
        have heq : l1NormAssign (fun z => ΨHat₁ (negAssign z)) = l1NormAssign ΨHat₁ := by
          simp only [l1NormAssign_eq_sum]
          exact Fintype.sum_equiv (negAssignEquiv n) (fun z => |ΨHat₁ (negAssign z)|)
            (fun u => |ΨHat₁ u|) (fun _ => rfl)
        simpa [heq] using hl1

/-- Cast a `NormedConicalDualCert` over `ℚ` into any linearly ordered field `F` via `Rat.cast`. -/
def NormedConicalDualCert.castField {n : Nat} (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {a₀ a₁ b₀ b₁ c : ℚ}
    (cert : NormedConicalDualCert f a₀ a₁ b₀ b₁ c) :
    NormedConicalDualCert f (a₀ : F) (a₁ : F) (b₀ : F) (b₁ : F) (c : F) where
  D v z := (cert.D v z : F)
  ΨHat v z := (cert.ΨHat v z : F)
  ha₀ := Rat.cast_nonneg.mpr cert.ha₀
  ha₁ := Rat.cast_nonneg.mpr cert.ha₁
  hb₀ := Rat.cast_nonneg.mpr cert.hb₀
  hb₁ := Rat.cast_nonneg.mpr cert.hb₁
  hc := Rat.cast_nonneg.mpr cert.hc
  dist_valid v :=
    { nonneg := fun z => Rat.cast_nonneg.mpr ((cert.dist_valid v).nonneg z)
      sum_one := by
        rw [← Rat.cast_sum, (cert.dist_valid v).sum_one, Rat.cast_one]
      support := fun z hz => by rw [(cert.dist_valid v).support z hz, Rat.cast_zero] }
  hat_balanced v := by
    dsimp only [IsBalanced]
    rw [← Rat.cast_sum, cert.hat_balanced v, Rat.cast_zero]
  hat_support v z hz := by rw [cert.hat_support v z hz, Rat.cast_zero]
  feasible v C := by
    have hf := Rat.cast_le (K := F).mpr (cert.feasible v C)
    have hind : ∀ q : Assignment n → ℚ,
        ((dotAssign q (C.ind ℚ) : ℚ) : F) = dotAssign (fun z => (q z : F)) (C.ind F) := by
      intro q
      simp only [dotAssign_eq_sum, Rat.cast_sum, Rat.cast_mul, Cube.ind]
      refine Finset.sum_congr rfl fun z _ => ?_
      cases C.mem z <;> simp
    have hpos : ∀ x : ℚ, ((posPart x : ℚ) : F) = posPart (x : F) := by
      intro x
      dsimp only [posPart]
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, max_eq_right (Rat.cast_nonpos.mpr hx), Rat.cast_zero]
      · rw [max_eq_left hx, max_eq_left (Rat.cast_nonneg.mpr hx)]
    have hw : ((C.weightedWidth b₀ b₁ : ℚ) : F) = C.weightedWidth (b₀ : F) (b₁ : F) := by
      dsimp only [Cube.weightedWidth]; push_cast; rfl
    dsimp only [adegDistCube] at hf ⊢
    push_cast at hf
    rw [hpos, hind, hind, hw, hind] at hf
    have hfn :
        (fun z => (((if v = true then a₁ else a₀) * (cert.D v z - cert.D (!v) z) : ℚ) : F)) =
        (fun z => (if v = true then (a₁ : F) else (a₀ : F)) *
          ((cert.D v z : F) - (cert.D (!v) z : F))) := by
      funext z; cases v <;> simp
    rwa [hfn] at hf
  hat_l1_le v := by
    have hf := Rat.cast_le (K := F).mpr (cert.hat_l1_le v)
    have hl1 : ((l1NormAssign (cert.ΨHat v) : ℚ) : F) =
        l1NormAssign (fun z => (cert.ΨHat v z : F)) := by
      simp only [l1NormAssign_eq_sum, Rat.cast_sum, Rat.cast_abs]
    rwa [hl1] at hf

/-! ## Section 5: Lift Operators, Lemmas 5.1 & 5.2, and Proof of Theorem 4.2 & Theorem 6.2 -/

/-- Lift `Γ^H(x) := ∑_{y ∈ {0, 1}^n} Γ(y) · H_y(x)` of `Γ : Assignment n → F` by fiber functions
`H : Assignment n → Assignment (n * m) → F` (GJ '16 §5.1). -/
def liftFn {n m : Nat} {F : Type} [Semiring F]
    (Γ : Assignment n → F) (H : Assignment n → Assignment (n * m) → F)
    (x : Assignment (n * m)) : F :=
  ∑ y : Assignment n, Γ y * H y x

/-- Canonical product distribution `G_y(x) := ∏_{j = 1}^n G_{y_j}(x_j)` on `(g^n)⁻¹(y)`
(GJ '16 §5.1). -/
def prodDist {n m : Nat} {F : Type} [CommSemiring F]
    (G : Bool → Assignment m → F) (y : Assignment n) (x : Assignment (n * m)) : F :=
  ∏ j : Fin n, G (y j) (splitBlocks x j)

/-- Modified product `(G ←_i Φ̂)_y(x) := Φ̂_{y_i}(x_i) · ∏_{j ≠ i} G_{y_j}(x_j)` (GJ '16 §5.1). -/
def modProdDist {n m : Nat} {F : Type} [CommSemiring F]
    (G ΦHat : Bool → Assignment m → F) (i : Fin n)
    (y : Assignment n) (x : Assignment (n * m)) : F :=
  ΦHat (y i) (splitBlocks x i) * ∏ j ∈ univ.erase i, G (y j) (splitBlocks x j)

/-- If `G false` and `G true` are fiber probability distributions for `g`, then for every `y`,
`prodDist G y` is nonnegative, sums to `1`, and vanishes whenever `(fun j => g (splitBlocks x j)) ≠ y`. -/
theorem prodDist_fiber_props {n m : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {G : Bool → Assignment m → F} {g : Assignment m → Bool}
    (hG : ∀ b : Bool, IsFiberProbDist (G b) g b) (y : Assignment n) :
    (∀ x : Assignment (n * m), 0 ≤ prodDist G y x) ∧
    (∑ x : Assignment (n * m), prodDist G y x) = 1 ∧
    (∀ x : Assignment (n * m), (fun j => g (splitBlocks x j)) ≠ y → prodDist G y x = 0) := by
  refine ⟨fun x => Finset.prod_nonneg fun j _ => (hG (y j)).nonneg _, ?_, fun x hne => ?_⟩
  · rw [Fintype.sum_equiv (blocksEquiv n m) (prodDist G y)
      (fun xs : Fin n → Assignment m => ∏ j : Fin n, G (y j) (xs j))
      (fun _ => rfl)]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ => (hG (y j)).sum_one
  · have hex : ∃ j : Fin n, g (splitBlocks x j) ≠ y j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hG (y j)).support _ hj)

/-- Lifting a fiber probability distribution `F_v` for `f` along `prodDist G` yields a fiber
probability distribution for `composeFn f g` (GJ '16 §5.1). -/
theorem liftFn_prodDist_isFiberProbDist {n m : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {f : Assignment n → Bool} {g : Assignment m → Bool}
    {Fv : Assignment n → F} {v : Bool} (hF : IsFiberProbDist Fv f v)
    {G : Bool → Assignment m → F} (hG : ∀ b : Bool, IsFiberProbDist (G b) g b) :
    IsFiberProbDist (liftFn Fv (prodDist G)) (composeFn f g) v where
  nonneg x := Finset.sum_nonneg fun y _ =>
    mul_nonneg (hF.nonneg y) ((prodDist_fiber_props hG y).1 x)
  sum_one := by
    dsimp only [liftFn]
    rw [Finset.sum_comm]
    have h1 : ∀ y : Assignment n,
        (∑ x : Assignment (n * m), Fv y * prodDist G y x) = Fv y := fun y => by
      rw [← Finset.mul_sum, (prodDist_fiber_props hG y).2.1, mul_one]
    simp only [h1]
    exact hF.sum_one
  support x hx := by
    dsimp only [liftFn]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : (fun j => g (splitBlocks x j)) = y
    · subst hy
      rw [hF.support _ hx, zero_mul]
    · rw [(prodDist_fiber_props hG y).2.2 x hy, mul_zero]

/-- For every `y` and `i`, `modProdDist G ΦHat i y` is balanced, supported on `(g^n)⁻¹(y)`, and
has `ℓ₁` norm equal to `‖ΦHat (y i)‖₁`. -/
theorem modProdDist_props {n m : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {g : Assignment m → Bool}
    {G ΦHat : Bool → Assignment m → F}
    (hG : ∀ b : Bool, IsFiberProbDist (G b) g b)
    (hbal : ∀ b : Bool, IsBalanced (ΦHat b))
    (hsupp : ∀ (b : Bool) (u : Assignment m), g u ≠ b → ΦHat b u = 0)
    (i : Fin n) (y : Assignment n) :
    IsBalanced (modProdDist G ΦHat i y) ∧
    (∀ x : Assignment (n * m), (fun j => g (splitBlocks x j)) ≠ y →
      modProdDist G ΦHat i y x = 0) ∧
    l1NormAssign (modProdDist G ΦHat i y) = l1NormAssign (ΦHat (y i)) := by
  have hFactor : ∀ (φ : Assignment m → F) (rest : Fin n → Assignment m → F),
      (∑ x : Assignment (n * m),
        φ (splitBlocks x i) * ∏ j ∈ univ.erase i, rest j (splitBlocks x j)) =
      (∑ u : Assignment m, φ u) *
        ∏ j ∈ univ.erase i, (∑ u : Assignment m, rest j u) := by
    intro φ rest
    let term : Fin n → Assignment m → F := fun j u => if j = i then φ u else rest j u
    have hpt : ∀ xs : Fin n → Assignment m,
        φ (xs i) * (∏ j ∈ univ.erase i, rest j (xs j)) = ∏ j : Fin n, term j (xs j) := by
      intro xs
      rw [← Finset.mul_prod_erase univ (fun j => term j (xs j)) (Finset.mem_univ i)]
      simp only [term, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (ite_neg (Finset.ne_of_mem_erase hj)).symm
    rw [Fintype.sum_equiv (blocksEquiv n m)
      (fun x => φ (splitBlocks x i) * ∏ j ∈ univ.erase i, rest j (splitBlocks x j))
      (fun xs => ∏ j : Fin n, term j (xs j))
      (fun x => hpt (splitBlocks x))]
    rw [← Fintype.prod_sum,
      ← Finset.mul_prod_erase univ (fun j => ∑ u : Assignment m, term j u) (Finset.mem_univ i)]
    simp only [term, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  refine ⟨?_, fun x hne => ?_, ?_⟩
  · dsimp only [IsBalanced, modProdDist]
    rw [hFactor, hbal (y i), zero_mul]
  · dsimp only [modProdDist]
    have hex : ∃ j : Fin n, g (splitBlocks x j) ≠ y j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    by_cases hji : j = i
    · subst hji; rw [hsupp (y j) _ hj, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        ((hG (y j)).support _ hj), mul_zero]
  · simp only [l1NormAssign_eq_sum, modProdDist]
    have habs : ∀ x : Assignment (n * m),
        |ΦHat (y i) (splitBlocks x i) * ∏ j ∈ univ.erase i, G (y j) (splitBlocks x j)| =
        |ΦHat (y i) (splitBlocks x i)| * ∏ j ∈ univ.erase i, G (y j) (splitBlocks x j) := by
      intro x
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => (hG (y j)).nonneg _)]
    simp only [habs]
    rw [hFactor (fun u => |ΦHat (y i) u|) (fun j u => G (y j) u),
      Finset.prod_eq_one fun j _ => (hG (y j)).sum_one, mul_one]

/-- Inner product `<prodDist G y, C>` factors across blocks as `∏ i, <G (y i), sliceCube C i>`. -/
theorem dotAssign_prodDist_cube {n m : Nat} {F : Type} [CommSemiring F]
    (G : Bool → Assignment m → F) (y : Assignment n) (C : Cube (n * m)) :
    dotAssign (prodDist G y) (C.ind F) =
      ∏ i : Fin n, dotAssign (G (y i)) ((sliceCube C i).ind F) := by
  simp only [dotAssign_eq_sum, prodDist, sliceCube_ind_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.sum_equiv (blocksEquiv n m)
    (fun x => ∏ i : Fin n, (G (y i) (splitBlocks x i) * (sliceCube C i).ind F (splitBlocks x i)))
    (fun xs : Fin n → Assignment m => ∏ i : Fin n, (G (y i) (xs i) * (sliceCube C i).ind F (xs i)))
    (fun _ => rfl)]
  exact (Fintype.prod_sum (fun i u => G (y i) u * (sliceCube C i).ind F u)).symm

/-- Inner product `<modProdDist G ΦHat i y, C>` factors as
`<ΦHat (y i), C_i> * ∏_{j ≠ i} <G (y j), C_j>`. -/
theorem dotAssign_modProdDist_cube {n m : Nat} {F : Type} [CommSemiring F]
    (G ΦHat : Bool → Assignment m → F) (i : Fin n) (y : Assignment n) (C : Cube (n * m)) :
    dotAssign (modProdDist G ΦHat i y) (C.ind F) =
      dotAssign (ΦHat (y i)) ((sliceCube C i).ind F) *
        ∏ j ∈ univ.erase i, dotAssign (G (y j)) ((sliceCube C j).ind F) := by
  simp only [dotAssign_eq_sum, modProdDist, sliceCube_ind_prod]
  let term : Fin n → Assignment m → F := fun j u =>
    (if j = i then ΦHat (y i) u else G (y j) u) * (sliceCube C j).ind F u
  have hpt : ∀ x : Assignment (n * m),
      (ΦHat (y i) (splitBlocks x i) * ∏ j ∈ univ.erase i, G (y j) (splitBlocks x j)) *
        (∏ j : Fin n, (sliceCube C j).ind F (splitBlocks x j)) =
      ∏ j : Fin n, term j (splitBlocks x j) := by
    intro x
    rw [← Finset.mul_prod_erase univ (fun j => (sliceCube C j).ind F (splitBlocks x j))
      (Finset.mem_univ i)]
    have hmul : (ΦHat (y i) (splitBlocks x i) * ∏ j ∈ univ.erase i, G (y j) (splitBlocks x j)) *
        ((sliceCube C i).ind F (splitBlocks x i) *
          ∏ j ∈ univ.erase i, (sliceCube C j).ind F (splitBlocks x j)) =
        (ΦHat (y i) (splitBlocks x i) * (sliceCube C i).ind F (splitBlocks x i)) *
          ∏ j ∈ univ.erase i, (G (y j) (splitBlocks x j) * (sliceCube C j).ind F (splitBlocks x j)) := by
      rw [Finset.prod_mul_distrib]; ring
    rw [hmul, ← Finset.mul_prod_erase univ (fun j => term j (splitBlocks x j)) (Finset.mem_univ i)]
    simp only [term, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  simp only [hpt]
  rw [Fintype.sum_equiv (blocksEquiv n m)
    (fun x => ∏ j : Fin n, term j (splitBlocks x j))
    (fun xs : Fin n → Assignment m => ∏ j : Fin n, term j (xs j))
    (fun _ => rfl)]
  rw [← Fintype.prod_sum,
    ← Finset.mul_prod_erase univ (fun j => ∑ u : Assignment m, term j u) (Finset.mem_univ i)]
  simp only [term, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [Finset.ne_of_mem_erase hj]

/-- Conjunction fixing coordinates in `S : Finset (Fin n)` to `yStar`. -/
def finsetCube {n : Nat} (S : Finset (Fin n)) (yStar : Assignment n) : Cube n :=
  Cube.ofPat fun i => if i ∈ S then some (yStar i) else none

private theorem finsetCube_ind_eq_prod {n : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) (yStar y : Assignment n) :
    (finsetCube S yStar).ind F y = ∏ i ∈ S, (if y i = yStar i then (1 : F) else 0) := by
  dsimp only [finsetCube, Cube.ind]
  rw [Cube.ofPat_mem]
  by_cases hall : ∀ i ∈ S, y i = yStar i
  · have hm : PatCube.mem (fun i => if i ∈ S then some (yStar i) else none) y = true := by
      rw [PatCube.mem, List.all_eq_true]
      intro i _
      by_cases hi : i ∈ S <;> simp [hi, hall i]
    rw [hm, ite_pos rfl]
    symm
    exact Finset.prod_eq_one fun i hi => ite_pos (hall i hi)
  · push Not at hall
    obtain ⟨i₀, hi₀S, hne⟩ := hall
    have hm : PatCube.mem (fun i => if i ∈ S then some (yStar i) else none) y = false := by
      rw [Bool.eq_false_iff]
      intro htr
      rw [PatCube.mem, List.all_eq_true] at htr
      have := htr i₀ (List.mem_finRange i₀)
      simp [hi₀S, hne] at this
    rw [hm, ite_neg Bool.false_ne_true]
    symm
    exact Finset.prod_eq_zero hi₀S (ite_neg hne)

private theorem finsetCube_weightedWidth {n : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) (yStar : Assignment n) (b₀ b₁ : F) :
    (finsetCube S yStar).weightedWidth b₀ b₁ =
      ∑ i ∈ S, (if yStar i then b₁ else b₀) := by
  dsimp only [finsetCube, Cube.weightedWidth]
  obtain ⟨hz, ho, _⟩ := Cube.ofPat_counts (fun i => if i ∈ S then some (yStar i) else none)
  rw [hz, ho]
  dsimp only [PatCube.zerosCount, PatCube.onesCount]
  have h0 : (univ.filter fun i : Fin n =>
      (if i ∈ S then some (yStar i) else none) = some false) =
      S.filter fun i => yStar i = false := by
    ext i; by_cases hi : i ∈ S <;> cases yStar i <;> simp [hi]
  have h1 : (univ.filter fun i : Fin n =>
      (if i ∈ S then some (yStar i) else none) = some true) =
      S.filter fun i => yStar i = true := by
    ext i; by_cases hi : i ∈ S <;> cases yStar i <;> simp [hi]
  rw [h0, h1]
  have hsum : ∑ i ∈ S, (if yStar i then b₁ else b₀) =
      (∑ i ∈ S.filter (fun i => yStar i = false), b₀) +
      (∑ i ∈ S.filter (fun i => yStar i = true), b₁) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => yStar i = false)
      (fun i => if yStar i then b₁ else b₀)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]; simp
    · refine Finset.sum_congr ?_ fun i hi => ?_
      · ext j; cases yStar j <;> simp
      · rw [(Finset.mem_filter.mp hi).2]; simp
  rw [hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem listSum_nodup_eq_finset_sum {α F : Type} [DecidableEq α] [AddCommMonoid F] :
    ∀ {l : List α}, l.Nodup → ∀ f : α → F, listSum l f = ∑ x ∈ l.toFinset, f x
  | [], _, _ => by simp
  | a :: as, hnd, f => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      simp only [listSum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using ha), listSum_nodup_eq_finset_sum has f]

private theorem listSum_toList_eq_sum {α F : Type} [DecidableEq α] [AddCommMonoid F]
    (s : Finset α) (f : α → F) :
    listSum s.toList f = ∑ x ∈ s, f x := by
  rw [listSum_nodup_eq_finset_sum s.nodup_toList f]
  have htf : s.toList.toFinset = s := by ext x; simp
  rw [htf]

/-- Projection conical junta `h(y) = ∏_{i = 1}^n (p_{i, 1 - y*_i} + (p_{i, y*_i} - p_{i, 1 - y*_i}) ℓ_i)`
expanded explicitly as a `2^n`-term `ConicalJunta n F` computing `y ↦ ⟨G_y, C⟩` (GJ '16 §5.2 Eq. `(8)`). -/
noncomputable def projConicalJunta {n m : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {g : Assignment m → Bool} {G : Bool → Assignment m → F}
    (hG : ∀ b : Bool, IsFiberProbDist (G b) g b) (C : Cube (n * m)) :
    ConicalJunta n F :=
  let p : Fin n → Bool → F := fun i b => dotAssign (G b) ((sliceCube C i).ind F)
  let yStar : Assignment n := fun i => decide (p i false ≤ p i true)
  let α : Fin n → F := fun i => p i (!(yStar i))
  let β : Fin n → F := fun i => p i (yStar i) - p i (!(yStar i))
  { terms := (univ : Finset (Finset (Fin n))).toList.map fun S =>
      ⟨(∏ i ∈ S, β i) * (∏ i ∈ univ \ S, α i), finsetCube S yStar⟩
    nonneg := fun t ht => by
      obtain ⟨S, _, rfl⟩ := List.mem_map.mp ht
      have hp_nn : ∀ (i : Fin n) (b : Bool), 0 ≤ p i b := fun i b => by
        dsimp only [p]; rw [dotAssign_eq_sum]
        refine Finset.sum_nonneg fun u _ => mul_nonneg ((hG b).nonneg u) ?_
        dsimp only [Cube.ind]; split <;> [exact zero_le_one; exact le_rfl]
      refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_)
        (Finset.prod_nonneg fun i _ => hp_nn i _)
      dsimp only [β, yStar]
      by_cases hle : p i false ≤ p i true
      · simp only [decide_eq_true hle, Bool.not_true]; linarith
      · simp only [decide_eq_false hle, Bool.not_false]; linarith }

/-- Evaluation of `projConicalJunta`: `(projConicalJunta hG C).eval y = dotAssign (prodDist G y) (C.ind F)`
(GJ '16 §5.2 Eq. `(8)`). -/
theorem projConicalJunta_eval {n m : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {g : Assignment m → Bool} {G : Bool → Assignment m → F}
    (hG : ∀ b : Bool, IsFiberProbDist (G b) g b) (C : Cube (n * m)) (y : Assignment n) :
    (projConicalJunta hG C).eval y = dotAssign (prodDist G y) (C.ind F) := by
  let p : Fin n → Bool → F := fun i b => dotAssign (G b) ((sliceCube C i).ind F)
  let yStar : Assignment n := fun i => decide (p i false ≤ p i true)
  let α : Fin n → F := fun i => p i (!(yStar i))
  let β : Fin n → F := fun i => p i (yStar i) - p i (!(yStar i))
  dsimp only [ConicalJunta.eval, projConicalJunta]
  rw [listSum_map, listSum_toList_eq_sum]
  have hterm : ∀ S : Finset (Fin n),
      ((∏ i ∈ S, β i) * ∏ i ∈ univ \ S, α i) * (finsetCube S yStar).ind F y =
      (∏ i ∈ S, (β i * if y i = yStar i then 1 else 0)) * (∏ i ∈ univ \ S, α i) := by
    intro S
    rw [finsetCube_ind_eq_prod, mul_right_comm, ← Finset.prod_mul_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun S _ => hterm S) ?_
  have hpow : (univ : Finset (Finset (Fin n))) = (univ : Finset (Fin n)).powerset := by
    ext S; simp
  rw [hpow, ← Finset.prod_add, dotAssign_prodDist_cube]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hy : y i = yStar i
  · simp only [hy, ↓reduceIte, mul_one, β, α]
    ring
  · have hnot : y i = !(yStar i) := bool_eq_not_of_ne hy
    rw [ite_neg hy, mul_zero, zero_add]
    dsimp only [α, p]; rw [hnot]

/-- **Göös–Jayram Lemma 5.1 (`gj16_lemma5_1_proj_adeg`):**
`adeg_y(h; b₀, b₁) = ∑_{i = 1}^n ⟨Φ_{y_i}, C_i⟩_{≥ 0} · ∏_{j ≠ i} ⟨G_{y_j}, C_j⟩`, where
`Φ_b = b_b (G_b - G_{!b})`. -/
theorem gj16_lemma5_1_proj_adeg {n m : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {g : Assignment m → Bool} {G : Bool → Assignment m → F}
    (hG : ∀ b : Bool, IsFiberProbDist (G b) g b) (C : Cube (n * m))
    (b₀ b₁ : F) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (y : Assignment n) :
    adegAt (projConicalJunta hG C) b₀ b₁ y =
      ∑ i : Fin n,
        posPart (dotAssign (fun u => (if y i then b₁ else b₀) * (G (y i) u - G (!(y i)) u))
          ((sliceCube C i).ind F)) *
        (∏ j ∈ univ.erase i, dotAssign (G (y j)) ((sliceCube C j).ind F)) := by
  let p : Fin n → Bool → F := fun i b => dotAssign (G b) ((sliceCube C i).ind F)
  let yStar : Assignment n := fun i => decide (p i false ≤ p i true)
  let α : Fin n → F := fun i => p i (!(yStar i))
  let β : Fin n → F := fun i => p i (yStar i) - p i (!(yStar i))
  let litVal : Fin n → F := fun i => if y i = yStar i then 1 else 0
  let cost : Fin n → F := fun i => if yStar i then b₁ else b₀
  dsimp only [adegAt, projConicalJunta]
  rw [listSum_map, listSum_toList_eq_sum]
  have h1 : ∀ S : Finset (Fin n),
      ((∏ j ∈ S, β j) * ∏ j ∈ univ \ S, α j) *
        (finsetCube S yStar).weightedWidth b₀ b₁ * (finsetCube S yStar).ind F y =
      ∑ i ∈ S, cost i * ((∏ j ∈ S, (β j * litVal j)) * (∏ j ∈ univ \ S, α j)) := by
    intro S
    rw [finsetCube_weightedWidth, finsetCube_ind_eq_prod]
    have hw : ((∏ j ∈ S, β j) * ∏ j ∈ univ \ S, α j) * (∑ i ∈ S, cost i) * (∏ j ∈ S, litVal j) =
        (∑ i ∈ S, cost i) * ((∏ j ∈ S, (β j * litVal j)) * ∏ j ∈ univ \ S, α j) := by
      rw [Finset.prod_mul_distrib]; ring
    rw [hw, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun S _ => h1 S) ?_
  -- Swap `∑ S : Finset (Fin n), ∑ i ∈ S` to `∑ i : Fin n, ∑ S ∈ univ.filter (i ∈ ·)`:
  have hswap : (∑ S : Finset (Fin n), ∑ i ∈ S,
        cost i * ((∏ j ∈ S, (β j * litVal j)) * (∏ j ∈ univ \ S, α j))) =
      ∑ i : Fin n, cost i * ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
        ((∏ j ∈ S, (β j * litVal j)) * (∏ j ∈ univ \ S, α j)) := by
    trans (∑ S : Finset (Fin n), ∑ i : Fin n,
        if i ∈ S then cost i * ((∏ j ∈ S, (β j * litVal j)) * (∏ j ∈ univ \ S, α j)) else 0)
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Evaluate the inner sum over `S` containing `i` by bijection `T ↦ insert i T` for `T ⊆ univ.erase i`:
  have hinner : (∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
        ((∏ j ∈ S, (β j * litVal j)) * (∏ j ∈ univ \ S, α j))) =
      (β i * litVal i) * ∏ j ∈ univ.erase i, p j (y j) := by
    have hbij : (univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S) =
        (univ.erase i).powerset.image (insert i) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · intro hi
        refine ⟨S.erase i, fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, mem_univ j⟩,
          Finset.insert_erase hi⟩
      · rintro ⟨T, _, rfl⟩
        exact Finset.mem_insert_self i T
    rw [hbij, Finset.sum_image (by
      intro T₁ hT₁ T₂ hT₂ heq
      have hi1 : i ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have hi2 : i ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this)]
    have hT : ∀ T ∈ (univ.erase i).powerset,
        (∏ j ∈ insert i T, (β j * litVal j)) * (∏ j ∈ univ \ insert i T, α j) =
        (β i * litVal i) * ((∏ j ∈ T, (β j * litVal j)) * (∏ j ∈ (univ.erase i) \ T, α j)) := by
      intro T hT
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      rw [Finset.prod_insert hiT]
      have hsdiff : univ \ insert i T = (univ.erase i) \ T := by
        ext j; by_cases hji : j = i <;> simp [hji]
      rw [hsdiff]; ring
    rw [Finset.sum_congr rfl hT, ← Finset.mul_sum, ← Finset.prod_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hy : y j = yStar j
    · simp only [litVal, hy, ↓reduceIte, mul_one, β, α]; ring
    · have hnot : y j = !(yStar j) := bool_eq_not_of_ne hy
      dsimp only [litVal, α]
      rw [ite_neg hy, mul_zero, zero_add, hnot]
  rw [hinner, ← mul_assoc]
  congr 1
  -- Show `cost i * (β i * litVal i) = posPart ⟨Φ_{y_i}, C_i⟩`:
  have hdot_diff : dotAssign (fun u => (if y i then b₁ else b₀) * (G (y i) u - G (!(y i)) u))
      ((sliceCube C i).ind F) = (if y i then b₁ else b₀) * (p i (y i) - p i (!(y i))) := by
    dsimp only [p]
    simp only [dotAssign_eq_sum, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      mul_assoc]
  rw [hdot_diff]
  have hbi : 0 ≤ (if y i then b₁ else b₀) := by cases y i <;> assumption
  rw [posPart_mul_nonneg hbi]
  by_cases hy : y i = yStar i
  · simp only [litVal, hy, ↓reduceIte, mul_one, cost, β]
    have hβ_nn : 0 ≤ p i (yStar i) - p i (!(yStar i)) := by
      dsimp only [yStar]
      by_cases hle : p i false ≤ p i true
      · simp only [decide_eq_true hle, Bool.not_true]; linarith
      · simp only [decide_eq_false hle, Bool.not_false]; linarith
    rw [posPart, max_eq_left hβ_nn]
  · have hnot : y i = !(yStar i) := bool_eq_not_of_ne hy
    dsimp only [litVal]
    rw [ite_neg hy, mul_zero, mul_zero, hnot, Bool.not_not]
    have hβ_np : p i (!(yStar i)) - p i (yStar i) ≤ 0 := by
      dsimp only [yStar]
      by_cases hle : p i false ≤ p i true
      · simp only [decide_eq_true hle, Bool.not_true]; linarith
      · simp only [decide_eq_false hle, Bool.not_false]; linarith
    rw [posPart, max_eq_right hβ_np, mul_zero]

/-- **Göös–Jayram Lemma 5.2 (`gj16_lemma5_2_lift_dot`):**
`⟨Γ, h⟩ = ⟨Γ^G, C⟩` for every `Γ : Assignment n → F`. -/
theorem gj16_lemma5_2_lift_dot {n m : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {g : Assignment m → Bool} {G : Bool → Assignment m → F}
    (hG : ∀ b : Bool, IsFiberProbDist (G b) g b) (C : Cube (n * m))
    (Γ : Assignment n → F) :
    dotAssign Γ (projConicalJunta hG C).eval =
      dotAssign (liftFn Γ (prodDist G)) (C.ind F) := by
  simp only [dotAssign_eq_sum, projConicalJunta_eval, liftFn]
  trans (∑ y : Assignment n, ∑ x : Assignment (n * m), Γ y * (prodDist G y x * C.ind F x))
  · refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- Certificate feasibility extends linearly from single conjunctions to arbitrary `J : ConicalJunta n F`:
`⟨Ψ_v, J⟩_{≥ 0} + ⟨Ψ̂_v, J⟩ ≤ adeg_{D_v}(J; b₀, b₁)` (GJ '16 §5.2 `(I)` step). -/
theorem ConicalDualCert.feasible_junta {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {a₀ a₁ b₀ b₁ : F}
    (cert : ConicalDualCert f a₀ a₁ b₀ b₁) (v : Bool) (J : ConicalJunta n F) :
    posPart (dotAssign (cert.Ψ v) J.eval) + dotAssign (cert.ΨHat v) J.eval ≤
      adegDistJunta (cert.D v) J b₀ b₁ := by
  rw [posPart_add_le_iff]
  constructor
  · have hlin : dotAssign (cert.Ψ v) J.eval + dotAssign (cert.ΨHat v) J.eval =
        dotAssign (fun z => cert.Ψ v z + cert.ΨHat v z) J.eval := by
      simp only [dotAssign_eq_sum, add_mul, Finset.sum_add_distrib]
    rw [hlin]
    refine lp_weak_duality_junta (cert.D v) _ J b₀ b₁ fun C => ?_
    have hf := (posPart_add_le_iff _ _ _).mp (cert.feasible v C)
    have hc : dotAssign (fun z => cert.Ψ v z + cert.ΨHat v z) (C.ind F) =
        dotAssign (cert.Ψ v) (C.ind F) + dotAssign (cert.ΨHat v) (C.ind F) := by
      simp only [dotAssign_eq_sum, add_mul, Finset.sum_add_distrib]
    rw [hc]; exact hf.1
  · refine lp_weak_duality_junta (cert.D v) _ J b₀ b₁ fun C => ?_
    exact ((posPart_add_le_iff _ _ _).mp (cert.feasible v C)).2

/-- **Göös–Jayram Composition Theorem (`gj16_thm4_2_composition`, Theorem 4.2):**
If `f : {0, 1}^n → {0, 1}` admits an `(a₀, a₁; b₀, b₁)`-certificate and `g : {0, 1}^m → {0, 1}`
admits a `(b₀, b₁; 1, 1)`-certificate, then `f ∘ g^n` admits an `(a₀, a₁; 1, 1)`-certificate. -/
noncomputable def gj16_thm4_2_composition {n m : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {g : Assignment m → Bool}
    {a₀ a₁ b₀ b₁ : F}
    (certF : ConicalDualCert f a₀ a₁ b₀ b₁)
    (certG : ConicalDualCert g b₀ b₁ 1 1) :
    ConicalDualCert (composeFn f g) a₀ a₁ 1 1 where
  D v := liftFn (certF.D v) (prodDist certG.D)
  ΨHat v x :=
    liftFn (certF.ΨHat v) (prodDist certG.D) x +
      ∑ i : Fin n, liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x
  ha₀ := certF.ha₀
  ha₁ := certF.ha₁
  hb₀ := zero_le_one
  hb₁ := zero_le_one
  dist_valid v := liftFn_prodDist_isFiberProbDist (certF.dist_valid v) certG.dist_valid
  hat_balanced v := by
    dsimp only [IsBalanced]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ x : Assignment (n * m), liftFn (certF.ΨHat v) (prodDist certG.D) x) = 0 := by
      dsimp only [liftFn]
      rw [Finset.sum_comm]
      have hy : ∀ y : Assignment n,
          (∑ x : Assignment (n * m), certF.ΨHat v y * prodDist certG.D y x) = certF.ΨHat v y :=
        fun y => by rw [← Finset.mul_sum, (prodDist_fiber_props certG.dist_valid y).2.1, mul_one]
      simp only [hy]
      exact certF.hat_balanced v
    have h2 : (∑ x : Assignment (n * m),
        ∑ i : Fin n, liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [liftFn]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [← Finset.mul_sum,
        (modProdDist_props certG.dist_valid certG.hat_balanced certG.hat_support i y).1, mul_zero]
    rw [h1, h2, add_zero]
  hat_support v x hx := by
    have h1 : liftFn (certF.ΨHat v) (prodDist certG.D) x = 0 := by
      dsimp only [liftFn]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : (fun j => g (splitBlocks x j)) = y
      · subst hy; rw [certF.hat_support v _ hx, zero_mul]
      · rw [(prodDist_fiber_props certG.dist_valid y).2.2 x hy, mul_zero]
    have h2 : (∑ i : Fin n, liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [liftFn]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : (fun j => g (splitBlocks x j)) = y
      · subst hy; rw [(certF.dist_valid v).support _ hx, zero_mul]
      · rw [(modProdDist_props certG.dist_valid certG.hat_balanced certG.hat_support i y).2.1 x hy,
          mul_zero]
    rw [h1, h2, add_zero]
  feasible v C := by
    let h := projConicalJunta certG.dist_valid C
    -- RHS expansion: `adeg_{D_v}(C; 1, 1) = E_{y ~ F_v}[ ∑_i adeg_{G_{y_i}}(C_i) ∏_{j ≠ i} <G_{y_j}, C_j> ]`
    have hRHS : adegDistCube (liftFn (certF.D v) (prodDist certG.D)) C 1 1 =
        ∑ y : Assignment n, certF.D v y *
          (∑ i : Fin n, adegDistCube (certG.D (y i)) (sliceCube C i) 1 1 *
            ∏ j ∈ univ.erase i, dotAssign (certG.D (y j)) ((sliceCube C j).ind F)) := by
      dsimp only [adegDistCube]
      rw [Cube.weightedWidth_one_one, ← gj16_lemma5_2_lift_dot certG.dist_valid C (certF.D v)]
      rw [dotAssign_eq_sum, sliceCube_width_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [projConicalJunta_eval, dotAssign_prodDist_cube]
      have hmid : ((∑ i : Fin n, ((sliceCube C i).width : F)) *
            (certF.D v y * ∏ i : Fin n, dotAssign (certG.D (y i)) ((sliceCube C i).ind F))) =
          certF.D v y * ∑ i : Fin n, ((sliceCube C i).width : F) *
            ∏ j : Fin n, dotAssign (certG.D (y j)) ((sliceCube C j).ind F) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hmid]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Cube.weightedWidth_one_one (F := F),
        ← Finset.mul_prod_erase univ (fun j => dotAssign (certG.D (y j)) ((sliceCube C j).ind F))
          (Finset.mem_univ i)]
      ring
    -- Apply feasibility of `certG` at each coordinate `i`:
    have hG_step :
        (∑ y : Assignment n, certF.D v y * adegAt h b₀ b₁ y) +
        (∑ y : Assignment n, certF.D v y *
          ∑ i : Fin n, dotAssign (modProdDist certG.D certG.ΨHat i y) (C.ind F)) ≤
        adegDistCube (liftFn (certF.D v) (prodDist certG.D)) C 1 1 := by
      rw [hRHS, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((certF.dist_valid v).nonneg y)
      rw [gj16_lemma5_1_proj_adeg certG.dist_valid C b₀ b₁ certF.hb₀ certF.hb₁ y,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [dotAssign_modProdDist_cube, ← add_mul]
      have hprod_nn : 0 ≤ ∏ j ∈ univ.erase i, dotAssign (certG.D (y j)) ((sliceCube C j).ind F) := by
        refine Finset.prod_nonneg fun j _ => ?_
        rw [dotAssign_eq_sum]
        refine Finset.sum_nonneg fun u _ => mul_nonneg ((certG.dist_valid (y j)).nonneg u) ?_
        dsimp only [Cube.ind]; split <;> [exact zero_le_one; exact le_rfl]
      exact mul_le_mul_of_nonneg_right (certG.feasible (y i) (sliceCube C i)) hprod_nn
    -- Term `(I)` via `certF.feasible_junta` and Lemma 5.2:
    have hTermI :
        posPart (dotAssign
          (fun x => (if v then a₁ else a₀) *
            (liftFn (certF.D v) (prodDist certG.D) x -
              liftFn (certF.D (!v)) (prodDist certG.D) x)) (C.ind F)) +
        dotAssign (liftFn (certF.ΨHat v) (prodDist certG.D)) (C.ind F) ≤
        ∑ y : Assignment n, certF.D v y * adegAt h b₀ b₁ y := by
      have hψ_lift : (fun x => (if v then a₁ else a₀) *
            (liftFn (certF.D v) (prodDist certG.D) x -
              liftFn (certF.D (!v)) (prodDist certG.D) x)) =
          liftFn (certF.Ψ v) (prodDist certG.D) := by
        funext x
        dsimp only [liftFn, ConicalDualCert.Ψ]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hψ_lift,
        ← gj16_lemma5_2_lift_dot certG.dist_valid C (certF.Ψ v),
        ← gj16_lemma5_2_lift_dot certG.dist_valid C (certF.ΨHat v)]
      have hD_eq : (∑ y : Assignment n, certF.D v y * adegAt h b₀ b₁ y) =
          adegDistJunta (certF.D v) h b₀ b₁ := (dotAssign_eq_sum _ _).symm
      rw [hD_eq]
      exact certF.feasible_junta v h
    -- Term `(II)` identity:
    have hTermII :
        dotAssign (fun x => ∑ i : Fin n,
          liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x) (C.ind F) =
        ∑ y : Assignment n, certF.D v y *
          ∑ i : Fin n, dotAssign (modProdDist certG.D certG.ΨHat i y) (C.ind F) := by
      simp only [dotAssign_eq_sum, liftFn, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ i : Fin n, ∑ y : Assignment n, certF.D v y *
          ∑ x : Assignment (n * m), modProdDist certG.D certG.ΨHat i y x * C.ind F x)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hhat_split :
        dotAssign (fun x => liftFn (certF.ΨHat v) (prodDist certG.D) x +
          ∑ i : Fin n, liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x) (C.ind F) =
        dotAssign (liftFn (certF.ΨHat v) (prodDist certG.D)) (C.ind F) +
        dotAssign (fun x => ∑ i : Fin n,
          liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x) (C.ind F) := by
      simp only [dotAssign_eq_sum, add_mul, Finset.sum_add_distrib]
    rw [hhat_split, hTermII]
    linarith

/-- **Göös–Jayram Normed Composition Theorem (`gj16_thm6_2_normed_composition`, Theorem 6.2):**
If `f : {0, 1}^n → {0, 1}` admits an `(a₀, a₁; b₀, b₁; c)`-certificate and `g : {0, 1}^m → {0, 1}`
admits a `(b₀, b₁; 1, 1; d)`-certificate, then `f ∘ g^n` admits an
`(a₀, a₁; 1, 1; c + n · d)`-certificate. -/
noncomputable def gj16_thm6_2_normed_composition {n m : Nat} {F : Type} [CommRing F]
    [LinearOrder F] [IsStrictOrderedRing F] {f : Assignment n → Bool} {g : Assignment m → Bool}
    {a₀ a₁ b₀ b₁ c d : F}
    (certF : NormedConicalDualCert f a₀ a₁ b₀ b₁ c)
    (certG : NormedConicalDualCert g b₀ b₁ 1 1 d) :
    NormedConicalDualCert (composeFn f g) a₀ a₁ 1 1 (c + (n : F) * d) where
  toConicalDualCert := gj16_thm4_2_composition certF.toConicalDualCert certG.toConicalDualCert
  hc := add_nonneg certF.hc (mul_nonneg (Nat.cast_nonneg n) certG.hc)
  hat_l1_le v := by
    dsimp only [gj16_thm4_2_composition]
    rw [l1NormAssign_eq_sum]
    have htri : ∀ x : Assignment (n * m),
        |liftFn (certF.ΨHat v) (prodDist certG.D) x +
          ∑ i : Fin n, liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x| ≤
        |liftFn (certF.ΨHat v) (prodDist certG.D) x| +
          ∑ i : Fin n, |liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x| := fun x => by
      have h1 := abs_add_le (liftFn (certF.ΨHat v) (prodDist certG.D) x)
        (∑ i : Fin n, liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x)
      have h2 := Finset.abs_sum_le_sum_abs
        (fun i : Fin n => liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x) univ
      linarith
    refine le_trans (Finset.sum_le_sum fun x _ => htri x) ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · -- First term: `‖(Ψ̂_v)^G‖₁ ≤ ‖Ψ̂_v‖₁ ≤ c`
      have h1 : (∑ x : Assignment (n * m), |liftFn (certF.ΨHat v) (prodDist certG.D) x|) ≤
          l1NormAssign (certF.ΨHat v) := by
        rw [l1NormAssign_eq_sum]
        calc ∑ x : Assignment (n * m), |∑ y : Assignment n, certF.ΨHat v y * prodDist certG.D y x|
            ≤ ∑ x : Assignment (n * m), ∑ y : Assignment n,
                |certF.ΨHat v y| * prodDist certG.D y x := by
              refine Finset.sum_le_sum fun x _ => ?_
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
              rw [abs_mul, abs_of_nonneg ((prodDist_fiber_props certG.dist_valid y).1 x)]
          _ = ∑ y : Assignment n, |certF.ΨHat v y| * ∑ x : Assignment (n * m), prodDist certG.D y x := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ y : Assignment n, |certF.ΨHat v y| := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [(prodDist_fiber_props certG.dist_valid y).2.1, mul_one]
      exact le_trans h1 (certF.hat_l1_le v)
    · -- Second term: `∑_i ‖(F_v)^{G ←_i Φ̂}‖₁ ≤ n · d`
      rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ x : Assignment (n * m),
              |liftFn (certF.D v) (modProdDist certG.D certG.ΨHat i) x|
          ≤ ∑ _i : Fin n, d := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ∑ x : Assignment (n * m),
                    |∑ y : Assignment n, certF.D v y * modProdDist certG.D certG.ΨHat i y x|
                ≤ ∑ x : Assignment (n * m), ∑ y : Assignment n,
                    certF.D v y * |modProdDist certG.D certG.ΨHat i y x| := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
                  rw [abs_mul, abs_of_nonneg ((certF.dist_valid v).nonneg y)]
              _ = ∑ y : Assignment n, certF.D v y * l1NormAssign (modProdDist certG.D certG.ΨHat i y) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [l1NormAssign_eq_sum, Finset.mul_sum]
              _ = ∑ y : Assignment n, certF.D v y * l1NormAssign (certG.ΨHat (y i)) := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [(modProdDist_props certG.dist_valid certG.hat_balanced certG.hat_support i y).2.2]
              _ ≤ ∑ y : Assignment n, certF.D v y * d :=
                  Finset.sum_le_sum fun y _ =>
                    mul_le_mul_of_nonneg_left (certG.hat_l1_le (y i)) ((certF.dist_valid v).nonneg y)
              _ = d := by rw [← Finset.sum_mul, (certF.dist_valid v).sum_one, one_mul]
        _ = (n : F) * d := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ## Section 6: Approximate Conical Junta Degree Lower Bound (`Lemma 6.1`) -/

/-- **Göös–Jayram Lemma 6.1 (`gj16_lemma6_1_approx_deg_lb`):**
Suppose `f : {0, 1}^n → {0, 1}` admits an `(a₀, a₁; 1, 1; c)`-certificate over `F`. If
`0 ≤ ε ≤ 1 / 4` and `c * ε ≤ a₁ / 4`, then every `ε`-approximate conical junta of width `≤ d`
for `f` satisfies `a₁ / (4 * (1 + ε)) ≤ (d : F)` and `a₁ / 5 ≤ (d : F)`. -/
theorem gj16_lemma6_1_approx_deg_lb {n d : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {a₀ a₁ c ε : F}
    (cert : NormedConicalDualCert f a₀ a₁ 1 1 c)
    (hε0 : 0 ≤ ε) (hε_quarter : ε ≤ 1 / 4) (hcε : c * ε ≤ a₁ / 4)
    (happrox : HasApproxConicalDeg f ε d) :
    a₁ / (4 * (1 + ε)) ≤ (d : F) ∧ a₁ / 5 ≤ (d : F) := by
  obtain ⟨J, hJw, hJerr⟩ := happrox
  let Φ : Assignment n → F := fun z => cert.Ψ true z + cert.ΨHat true z
  -- Step 1: `dotAssign Φ J.eval ≤ adegDistJunta (cert.D true) J 1 1 ≤ (1 + ε) * (d : F)`
  have hdual : ∀ C : Cube n, dotAssign Φ (C.ind F) ≤ adegDistCube (cert.D true) C 1 1 := by
    intro C
    have hf := (posPart_add_le_iff _ _ _).mp (cert.feasible true C)
    have hlin : dotAssign Φ (C.ind F) =
        dotAssign (cert.Ψ true) (C.ind F) + dotAssign (cert.ΨHat true) (C.ind F) := by
      simp only [Φ, dotAssign_eq_sum, add_mul, Finset.sum_add_distrib]
    rw [hlin]; exact hf.1
  have h1 : dotAssign Φ J.eval ≤ adegDistJunta (cert.D true) J 1 1 :=
    lp_weak_duality_junta (cert.D true) Φ J 1 1 hdual
  have h2 : adegDistJunta (cert.D true) J 1 1 ≤ (1 + ε) * (d : F) := by
    refine adegDistJunta_le_of_pointwise (cert.dist_valid true) J 1 1 ((1 + ε) * (d : F)) fun x => ?_
    have hev : J.eval x ≤ 1 + ε := by
      have herr := (abs_sub_le_iff.mp (hJerr x)).1
      have hbi : boolInd F f x ≤ 1 := by dsimp only [boolInd]; split <;> norm_num
      linarith
    have hwF : (J.width : F) ≤ (d : F) := Nat.cast_le.mpr hJw
    calc adegAt J 1 1 x ≤ (J.width : F) * J.eval x := adegAt_one_one_le_width_mul_eval J x
      _ ≤ (d : F) * J.eval x := mul_le_mul_of_nonneg_right hwF (J.eval_nonneg x)
      _ ≤ (d : F) * (1 + ε) := mul_le_mul_of_nonneg_left hev (Nat.cast_nonneg d)
      _ = (1 + ε) * (d : F) := mul_comm _ _
  -- Step 2: `a₁ / 4 ≤ dotAssign Φ J.eval` via Hölder `ℓ₁–ℓ_∞` bound!
  have h3 : a₁ / 4 ≤ dotAssign Φ J.eval := by
    have hdiff : dotAssign Φ (boolInd F f) - dotAssign Φ J.eval ≤ l1NormAssign Φ * ε := by
      simp only [dotAssign_eq_sum, l1NormAssign_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => ?_
      have heq : Φ z * boolInd F f z - Φ z * J.eval z = Φ z * (boolInd F f z - J.eval z) := by ring
      rw [heq]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hJerr z) (abs_nonneg (Φ z))
    have hl1 : l1NormAssign Φ ≤ 2 * a₁ + c := by
      calc l1NormAssign Φ
          ≤ l1NormAssign (cert.Ψ true) + l1NormAssign (cert.ΨHat true) := by
            simp only [Φ, l1NormAssign_eq_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun z _ => abs_add_le _ _
        _ = 2 * a₁ + l1NormAssign (cert.ΨHat true) := by
            rw [cert.l1Norm_Ψ_eq true]; simp
        _ ≤ 2 * a₁ + c := by linarith [cert.hat_l1_le true]
    have hdotf : dotAssign Φ (boolInd F f) = a₁ := cert.dot_true_eq
    rw [hdotf] at hdiff
    have hprod : l1NormAssign Φ * ε ≤ (2 * a₁ + c) * ε :=
      mul_le_mul_of_nonneg_right hl1 hε0
    have ha1_nn : 0 ≤ a₁ := cert.ha₁
    nlinarith
  have hmain : a₁ / 4 ≤ (1 + ε) * (d : F) := le_trans h3 (le_trans h1 h2)
  have h1e_pos : 0 < 1 + ε := by linarith
  have hdiv1 : a₁ / (4 * (1 + ε)) ≤ (d : F) := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * (1 + ε))]
    nlinarith
  have hdiv2 : a₁ / 5 ≤ (d : F) := by
    refine le_trans ?_ hdiv1
    rw [div_le_div_iff₀ (by norm_num : (0 : F) < 5) (by positivity : 0 < 4 * (1 + ε))]
    have ha1 : 0 ≤ a₁ := cert.ha₁
    nlinarith
  exact ⟨hdiv1, hdiv2⟩

end PNP.GJ16ConicalJuntaCompositionCore

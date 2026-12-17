/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlaserJP17GreedyCommRankPTASCore

/-!
# Tight Greedy Lower Bounds, Small-Field Sharpness, and Boundary Witnesses

This module formalizes Section 7 of Markus Bläser, Gorav Jindal, and Anurag Pandey, *"Greedy
Strikes Again: A Deterministic PTAS for Commutative Rank of Matrix Spaces"* (*CCC 2017*,
LIPIcs Vol. 79, Art. 33, pp. 33:1–33:16, `doi:10.4230/LIPIcs.CCC.2017.33`), together with sharp
small-field counterexamples and kernel-checked boundary and converse witnesses:

1. **Concrete Small Prime Fields (`GF2`, `GF3`, `GF5`) and Cardinality-2/3 Structure Lemmas:**
   - Self-contained computable fields of cardinalities `2`, `3`, and `5`, plus universal element
     classifications for every finite field of cardinality `2` or `3`.
2. **General Section 7 Tight Family (`∀ ℓ ≥ 1, ∀ b ≥ 1`, `n = (ℓ + 1) * b`):**
   - Constructs `tightGen F ℓ b` of `(2ℓ + 1) b` matrix units and the stuck matrix
     `tightStuck F ℓ b` of rank `ℓ b`, proving `commRank = (ℓ + 1) b`, exact `wongIndex = ℓ`,
     and that no `ℓ`-subset of generators can improve rank beyond `ℓ b` (proved via upper-triangular
     block determinants and block-diagonal rank subadditivity).
   - Instantiates explicit ratio corollaries for `ℓ = 1` (`1/2`), `ℓ = 2` (`2/3`), and `ℓ = 3`
     (`3/4`).
3. **Sharp Small-Field Counterexamples (`|F| = 2` and `|F| = 3`):**
   - At `n = |F|` (`|F| = 2, n = 2` and `|F| = 3, n = 3`), exhibits explicit pencils `(A, B)` with
     `wongIndex = 0` and `rank B > rank A` where every affine shift `A + c • B` fails to beat
     `rank A`.
   - At `n = |F| + 1` (`|F| = 2, n = 3` and `|F| = 3, n = 4`), exhibits explicit 2-generator spaces
     where `commRank B = n - 1 < n = (symbolicMatrixFrac B).rank` and `A = B₀` attains maximum rank
     across the entire linear span while `wongIndex = 0 < n`, refuting `Fact 14` when `|F| < n`.
4. **Boundary and Converse Witnesses:**
   - Division-free `Lemma 19` at `wongIndex = 0`.
   - Small-generator guard `m < ℓ` comparing unguarded `chooseSubsets` against `greedyPTAS`.
   - Large-generator basis extraction `m > n²` shrinking dimension to `m' ≤ n²`.
   - Counterexample showing `Lemma 11` requires `A ∈ InMatrixSpan B`.
   - Three-generator skew-symmetric space showing `Fact 14`'s `wongIndex = n` fails for `m ≥ 3`
     even when `|F| > n`.
-/

set_option autoImplicit false

namespace PNP.BlaserJP17TightExamplesAndFact14Theorem

open scoped BigOperators Matrix
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.BlaserJP17WongIndexAndRankBoundCore
open PNP.BlaserJP17GreedyCommRankPTASCore

/-! ## Section 1: Concrete Small Prime Fields (`GF2`, `GF3`, `GF5`) and Cardinality Lemmas -/

/-- Prime field of cardinality `2` represented as `Fin 2`. -/
structure GF2 where
  -- Canonical residue in `Fin 2`.
  val : Fin 2
  deriving DecidableEq

/-- Prime field of cardinality `3` represented as `Fin 3`. -/
structure GF3 where
  -- Canonical residue in `Fin 3`.
  val : Fin 3
  deriving DecidableEq

/-- Prime field of cardinality `5` represented as `Fin 5`. -/
structure GF5 where
  -- Canonical residue in `Fin 5`.
  val : Fin 5
  deriving DecidableEq

private theorem GF2.ext {a b : GF2} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private theorem GF3.ext {a b : GF3} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private theorem GF5.ext {a b : GF5} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : Fintype GF2 :=
  Fintype.ofEquiv (Fin 2)
    { toFun := GF2.mk, invFun := GF2.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance : Fintype GF3 :=
  Fintype.ofEquiv (Fin 3)
    { toFun := GF3.mk, invFun := GF3.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance : Fintype GF5 :=
  Fintype.ofEquiv (Fin 5)
    { toFun := GF5.mk, invFun := GF5.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- `Fintype.card GF2 = 2`. -/
theorem card_GF2 : Fintype.card GF2 = 2 :=
  (Fintype.card_congr
    { toFun := GF2.val, invFun := GF2.mk, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans
    (Fintype.card_fin 2)

/-- `Fintype.card GF3 = 3`. -/
theorem card_GF3 : Fintype.card GF3 = 3 :=
  (Fintype.card_congr
    { toFun := GF3.val, invFun := GF3.mk, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans
    (Fintype.card_fin 3)

/-- `Fintype.card GF5 = 5`. -/
theorem card_GF5 : Fintype.card GF5 = 5 :=
  (Fintype.card_congr
    { toFun := GF5.val, invFun := GF5.mk, left_inv := fun _ => rfl, right_inv := fun _ => rfl }).trans
    (Fintype.card_fin 5)

instance : Zero GF2 := ⟨⟨0⟩⟩
instance : One GF2 := ⟨⟨1⟩⟩
instance : Add GF2 := ⟨fun a b => ⟨⟨(a.val.val + b.val.val) % 2, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Neg GF2 := ⟨fun a => a⟩
instance : Mul GF2 := ⟨fun a b => ⟨⟨(a.val.val * b.val.val) % 2, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Inv GF2 := ⟨fun a => a⟩

instance : Field GF2 where
  add_assoc a b c := GF2.ext (Fin.ext (by
    change ((a.val.val + b.val.val) % 2 + c.val.val) % 2 =
      (a.val.val + (b.val.val + c.val.val) % 2) % 2
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]))
  zero_add a := GF2.ext (Fin.ext (by
    change (0 + a.val.val) % 2 = a.val.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.val.isLt]))
  add_zero a := GF2.ext (Fin.ext (by
    change (a.val.val + 0) % 2 = a.val.val; rw [Nat.add_zero, Nat.mod_eq_of_lt a.val.isLt]))
  add_comm a b := GF2.ext (Fin.ext (by
    change (a.val.val + b.val.val) % 2 = (b.val.val + a.val.val) % 2; rw [Nat.add_comm]))
  neg_add_cancel a := GF2.ext (Fin.ext (by
    change (a.val.val + a.val.val) % 2 = 0; omega))
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := GF2.ext (Fin.ext (by
    change ((a.val.val * b.val.val) % 2 * c.val.val) % 2 =
      (a.val.val * ((b.val.val * c.val.val) % 2)) % 2
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]))
  one_mul a := GF2.ext (Fin.ext (by
    change (1 * a.val.val) % 2 = a.val.val; rw [Nat.one_mul, Nat.mod_eq_of_lt a.val.isLt]))
  mul_one a := GF2.ext (Fin.ext (by
    change (a.val.val * 1) % 2 = a.val.val; rw [Nat.mul_one, Nat.mod_eq_of_lt a.val.isLt]))
  zero_mul a := GF2.ext (Fin.ext (by change (0 * a.val.val) % 2 = 0; simp))
  mul_zero a := GF2.ext (Fin.ext (by change (a.val.val * 0) % 2 = 0; simp))
  left_distrib a b c := GF2.ext (Fin.ext (by
    change (a.val.val * ((b.val.val + c.val.val) % 2)) % 2 =
      ((a.val.val * b.val.val) % 2 + (a.val.val * c.val.val) % 2) % 2
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]))
  right_distrib a b c := GF2.ext (Fin.ext (by
    change (((a.val.val + b.val.val) % 2) * c.val.val) % 2 =
      ((a.val.val * c.val.val) % 2 + (b.val.val * c.val.val) % 2) % 2
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]))
  mul_comm a b := GF2.ext (Fin.ext (by
    change (a.val.val * b.val.val) % 2 = (b.val.val * a.val.val) % 2; rw [Nat.mul_comm]))
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := GF2.ext (Fin.ext (by
    change (a.val.val * a.val.val) % 2 = 1
    have h0 : a.val.val ≠ 0 := fun h => ha (GF2.ext (Fin.ext h))
    have hlt := a.val.isLt
    have h1 : a.val.val = 1 := by omega
    rw [h1]))
  nnqsmul := _
  qsmul := _

instance : Zero GF3 := ⟨⟨0⟩⟩
instance : One GF3 := ⟨⟨1⟩⟩
instance : Add GF3 := ⟨fun a b => ⟨⟨(a.val.val + b.val.val) % 3, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Neg GF3 := ⟨fun a => ⟨⟨(3 - a.val.val) % 3, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Mul GF3 := ⟨fun a b => ⟨⟨(a.val.val * b.val.val) % 3, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Inv GF3 := ⟨fun a => a⟩

instance : Field GF3 where
  add_assoc a b c := GF3.ext (Fin.ext (by
    change ((a.val.val + b.val.val) % 3 + c.val.val) % 3 =
      (a.val.val + (b.val.val + c.val.val) % 3) % 3
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]))
  zero_add a := GF3.ext (Fin.ext (by
    change (0 + a.val.val) % 3 = a.val.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.val.isLt]))
  add_zero a := GF3.ext (Fin.ext (by
    change (a.val.val + 0) % 3 = a.val.val; rw [Nat.add_zero, Nat.mod_eq_of_lt a.val.isLt]))
  add_comm a b := GF3.ext (Fin.ext (by
    change (a.val.val + b.val.val) % 3 = (b.val.val + a.val.val) % 3; rw [Nat.add_comm]))
  neg_add_cancel a := GF3.ext (Fin.ext (by
    change ((3 - a.val.val) % 3 + a.val.val) % 3 = 0
    have := a.val.isLt; omega))
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := GF3.ext (Fin.ext (by
    change ((a.val.val * b.val.val) % 3 * c.val.val) % 3 =
      (a.val.val * ((b.val.val * c.val.val) % 3)) % 3
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]))
  one_mul a := GF3.ext (Fin.ext (by
    change (1 * a.val.val) % 3 = a.val.val; rw [Nat.one_mul, Nat.mod_eq_of_lt a.val.isLt]))
  mul_one a := GF3.ext (Fin.ext (by
    change (a.val.val * 1) % 3 = a.val.val; rw [Nat.mul_one, Nat.mod_eq_of_lt a.val.isLt]))
  zero_mul a := GF3.ext (Fin.ext (by change (0 * a.val.val) % 3 = 0; simp))
  mul_zero a := GF3.ext (Fin.ext (by change (a.val.val * 0) % 3 = 0; simp))
  left_distrib a b c := GF3.ext (Fin.ext (by
    change (a.val.val * ((b.val.val + c.val.val) % 3)) % 3 =
      ((a.val.val * b.val.val) % 3 + (a.val.val * c.val.val) % 3) % 3
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]))
  right_distrib a b c := GF3.ext (Fin.ext (by
    change (((a.val.val + b.val.val) % 3) * c.val.val) % 3 =
      ((a.val.val * c.val.val) % 3 + (b.val.val * c.val.val) % 3) % 3
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]))
  mul_comm a b := GF3.ext (Fin.ext (by
    change (a.val.val * b.val.val) % 3 = (b.val.val * a.val.val) % 3; rw [Nat.mul_comm]))
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := GF3.ext (Fin.ext (by
    change (a.val.val * a.val.val) % 3 = 1
    have h0 : a.val.val ≠ 0 := fun h => ha (GF3.ext (Fin.ext h))
    have hlt := a.val.isLt
    have hcases : a.val.val = 1 ∨ a.val.val = 2 := by omega
    rcases hcases with h | h <;> rw [h]))
  nnqsmul := _
  qsmul := _

private def gf5Inv (a : GF5) : GF5 :=
  match a.val.val with
  | 0 => ⟨0⟩
  | 1 => ⟨1⟩
  | 2 => ⟨3⟩
  | 3 => ⟨2⟩
  | _ => ⟨4⟩

instance : Zero GF5 := ⟨⟨0⟩⟩
instance : One GF5 := ⟨⟨1⟩⟩
instance : Add GF5 := ⟨fun a b => ⟨⟨(a.val.val + b.val.val) % 5, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Neg GF5 := ⟨fun a => ⟨⟨(5 - a.val.val) % 5, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Mul GF5 := ⟨fun a b => ⟨⟨(a.val.val * b.val.val) % 5, Nat.mod_lt _ (by omega)⟩⟩⟩
instance : Inv GF5 := ⟨gf5Inv⟩

instance : Field GF5 where
  add_assoc a b c := GF5.ext (Fin.ext (by
    change ((a.val.val + b.val.val) % 5 + c.val.val) % 5 =
      (a.val.val + (b.val.val + c.val.val) % 5) % 5
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]))
  zero_add a := GF5.ext (Fin.ext (by
    change (0 + a.val.val) % 5 = a.val.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.val.isLt]))
  add_zero a := GF5.ext (Fin.ext (by
    change (a.val.val + 0) % 5 = a.val.val; rw [Nat.add_zero, Nat.mod_eq_of_lt a.val.isLt]))
  add_comm a b := GF5.ext (Fin.ext (by
    change (a.val.val + b.val.val) % 5 = (b.val.val + a.val.val) % 5; rw [Nat.add_comm]))
  neg_add_cancel a := GF5.ext (Fin.ext (by
    change ((5 - a.val.val) % 5 + a.val.val) % 5 = 0
    have := a.val.isLt; omega))
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := GF5.ext (Fin.ext (by
    change ((a.val.val * b.val.val) % 5 * c.val.val) % 5 =
      (a.val.val * ((b.val.val * c.val.val) % 5)) % 5
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]))
  one_mul a := GF5.ext (Fin.ext (by
    change (1 * a.val.val) % 5 = a.val.val; rw [Nat.one_mul, Nat.mod_eq_of_lt a.val.isLt]))
  mul_one a := GF5.ext (Fin.ext (by
    change (a.val.val * 1) % 5 = a.val.val; rw [Nat.mul_one, Nat.mod_eq_of_lt a.val.isLt]))
  zero_mul a := GF5.ext (Fin.ext (by change (0 * a.val.val) % 5 = 0; simp))
  mul_zero a := GF5.ext (Fin.ext (by change (a.val.val * 0) % 5 = 0; simp))
  left_distrib a b c := GF5.ext (Fin.ext (by
    change (a.val.val * ((b.val.val + c.val.val) % 5)) % 5 =
      ((a.val.val * b.val.val) % 5 + (a.val.val * c.val.val) % 5) % 5
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]))
  right_distrib a b c := GF5.ext (Fin.ext (by
    change (((a.val.val + b.val.val) % 5) * c.val.val) % 5 =
      ((a.val.val * c.val.val) % 5 + (b.val.val * c.val.val) % 5) % 5
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]))
  mul_comm a b := GF5.ext (Fin.ext (by
    change (a.val.val * b.val.val) % 5 = (b.val.val * a.val.val) % 5; rw [Nat.mul_comm]))
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := GF5.ext (Fin.ext (by
    change (a.val.val * (gf5Inv a).val.val) % 5 = 1
    rcases a with ⟨⟨v, hv⟩⟩
    have h0 : v ≠ 0 := fun h => ha (GF5.ext (Fin.ext h))
    have hcases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [gf5Inv]))
  nnqsmul := _
  qsmul := _

/-- Every element of a field of cardinality `2` equals `0` or `1`, and `1 + 1 = 0`. -/
theorem card_two_field_structure {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 2) :
    (∀ x : F, x = 0 ∨ x = 1) ∧ (1 : F) + 1 = 0 := by
  classical
  have huniv : ({(0 : F), 1} : Finset F) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair zero_ne_one, hF]
  have hmem : ∀ x : F, x = 0 ∨ x = 1 := fun x => by
    have : x ∈ ({(0 : F), 1} : Finset F) := huniv.symm ▸ Finset.mem_univ x
    simpa using this
  refine ⟨hmem, ?_⟩
  rcases hmem (1 + 1) with h0 | h1
  · exact h0
  · exfalso; have h2 : (1 : F) + 1 = 1 + 0 := by rw [add_zero]; exact h1
    exact one_ne_zero (add_left_cancel h2)

/-- Every element of a field of cardinality `3` lies in `{0, 1, -1}`, with `1 + 1 = -1` and
`1 + 1 ≠ 0`. -/
theorem card_three_field_structure {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 3) :
    (∀ x : F, x = 0 ∨ x = 1 ∨ x = -1) ∧ (1 : F) + 1 = -1 ∧ (1 : F) + 1 ≠ 0 := by
  classical
  have h2ne0 : (1 : F) + 1 ≠ 0 := by
    intro h2
    have hcard_lt : ({(0 : F), 1} : Finset F).card < (Finset.univ : Finset F).card := by
      rw [Finset.card_pair zero_ne_one, Finset.card_univ, hF]; omega
    obtain ⟨x, _, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    have h4 : ({(0 : F), 1, x, x + 1} : Finset F).card = 4 := by
      have hx1_0 : x + 1 ≠ 0 := fun h => hxnot.2 (add_right_cancel (b := (1 : F)) (h.trans h2.symm))
      have hx1_1 : x + 1 ≠ 1 := fun h =>
        hxnot.1 (add_right_cancel (b := (1 : F)) (by rw [zero_add]; exact h))
      have hx1_x : x + 1 ≠ x := fun h =>
        one_ne_zero (add_left_cancel (a := x) (by rw [add_zero]; exact h))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hx1_x.symm]
      · simp [Ne.symm hxnot.2, hx1_1.symm]
      · simp [zero_ne_one, Ne.symm hxnot.1, hx1_0.symm]
    have hle := Finset.card_le_univ ({(0 : F), 1, x, x + 1} : Finset F)
    rw [h4, hF] at hle; omega
  have hneg1_ne0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hneg1_ne1 : (-1 : F) ≠ 1 := fun h => h2ne0 (by
    calc (1 : F) + 1 = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1)
  have huniv : ({(0 : F), 1, -1} : Finset F) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_pair hneg1_ne1.symm, hF]
    simp [zero_ne_one, hneg1_ne0.symm]
  have hmem : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := fun x => by
    have : x ∈ ({(0 : F), 1, -1} : Finset F) := huniv.symm ▸ Finset.mem_univ x
    simpa using this
  refine ⟨hmem, ?_, h2ne0⟩
  rcases hmem (1 + 1) with h0 | h1 | hneg
  · exact absurd h0 h2ne0
  · exact absurd (add_left_cancel (a := (1 : F)) (by rw [add_zero]; exact h1)) one_ne_zero
  · exact hneg

/-! ## Section 2: General Section 7 Tight Family (`∀ ℓ ≥ 1, ∀ b ≥ 1`, `n = (ℓ + 1) * b`) -/

private theorem finProdFinEquiv_div_mod {a b : Nat} (p : Fin (a * b)) :
    finProdFinEquiv (p.divNat, p.modNat) = p :=
  finProdFinEquiv.apply_symm_apply p

private theorem finProdFinEquiv_divNat {a b : Nat} (t : Fin a) (j : Fin b) :
    (finProdFinEquiv (t, j)).divNat = t :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (t, j))

private theorem finProdFinEquiv_modNat {a b : Nat} (t : Fin a) (j : Fin b) :
    (finProdFinEquiv (t, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (t, j))

private theorem finrank_iSup_finset_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} [DecidableEq ι] (s : Finset ι) (U : ι → Submodule F V) :
    Module.finrank F (⨆ i ∈ s, U i : Submodule F V) ≤ ∑ i ∈ s, Module.finrank F (U i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ t, U i)
      omega

private theorem rank_lt_of_det_eq_zero {F : Type*} [Field F] {k : Nat}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (hdet : M.det = 0) :
    M.rank ≤ k := by
  by_contra hgt; push Not at hgt
  have htop : M.rank = k + 1 := le_antisymm (rank_le_n M) hgt
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrn
    have hrk : Module.finrank F (LinearMap.range M.mulVecLin) = k + 1 := htop
    have hker0 : Module.finrank F (LinearMap.ker M.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  have hlin_cols : LinearIndependent F Mᵀ.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker M.mulVecLin := by
      change M *ᵥ c = 0
      funext i
      have hpt := congrFun hc i
      simpa [Matrix.mulVec, dotProduct, Matrix.row, mul_comm] using hpt
    rw [hker] at hmem
    exact fun i => congrFun hmem i
  have hunit : IsUnit Mᵀ := Matrix.linearIndependent_rows_iff_isUnit.mp hlin_cols
  have hdet_u : IsUnit M.det := by
    rw [← Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det Mᵀ).mp hunit
  exact hdet_u.ne_zero hdet

/-- Single-entry matrix unit `E_{p, q}` with `1` at `(p, q)` and `0` elsewhere. -/
def matUnit (F : Type*) [Zero F] [One F] {n : Nat} (p q : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun r c => if r = p ∧ c = q then 1 else 0

/-- Section 7 tight generator family `tightGen F ℓ b` of `(ℓ + 1) * b + ℓ * b` single-entry matrix
units on `n = (ℓ + 1) * b` coordinates: diagonal units `E_{(t, j), (t, j)}` and superdiagonal
units `E_{(t, j), (t + 1, j)}`. -/
def tightGen (F : Type*) [Zero F] [One F] (ℓ b : Nat) :
    MatrixSpace F ((ℓ + 1) * b + ℓ * b) ((ℓ + 1) * b) :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl d =>
        let tj := finProdFinEquiv.symm d
        matUnit F (finProdFinEquiv tj) (finProdFinEquiv tj)
    | Sum.inr u =>
        let tj := finProdFinEquiv.symm u
        matUnit F (finProdFinEquiv (tj.1.castSucc, tj.2)) (finProdFinEquiv (tj.1.succ, tj.2))

/-- Section 7 stuck matrix `tightStuck F ℓ b`: the sum of all `ℓ * b` superdiagonal units
`E_{(t, j), (t + 1, j)}`, having exact rank `ℓ * b`. -/
def tightStuck (F : Type*) [Zero F] [One F] (ℓ b : Nat) :
    Matrix (Fin ((ℓ + 1) * b)) (Fin ((ℓ + 1) * b)) F :=
  Matrix.of fun p q =>
    if (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).2 ∧
        (finProdFinEquiv.symm p).1.val + 1 = (finProdFinEquiv.symm q).1.val then 1 else 0

/-- `tightStuck F ℓ b` lies in the linear span of `tightGen F ℓ b`. -/
theorem tightStuck_inMatrixSpan (F : Type*) [Field F] (ℓ b : Nat) :
    InMatrixSpan (tightGen F ℓ b) (tightStuck F ℓ b) := by
  let c : Fin ((ℓ + 1) * b + ℓ * b) → F := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  refine ⟨c, ?_⟩
  ext p q
  rw [Matrix.sum_apply, Fintype.sum_equiv finSumFinEquiv.symm _ (fun s =>
      (match s with | Sum.inl _ => (0 : F) | Sum.inr _ => 1) *
        (match s with
          | Sum.inl d =>
              let tj := finProdFinEquiv.symm d
              matUnit F (finProdFinEquiv tj) (finProdFinEquiv tj)
          | Sum.inr u =>
              let tj := finProdFinEquiv.symm u
              matUnit F (finProdFinEquiv (tj.1.castSucc, tj.2))
                (finProdFinEquiv (tj.1.succ, tj.2))) p q) (fun i => by simp [c, tightGen])]
  rw [Fintype.sum_sum_type]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun tj : Fin ℓ × Fin b =>
      matUnit F (finProdFinEquiv (tj.1.castSucc, tj.2))
        (finProdFinEquiv (tj.1.succ, tj.2)) p q) (fun _ => rfl)]
  rcases hpeq : finProdFinEquiv.symm p with ⟨tp, jp⟩
  rcases hqeq : finProdFinEquiv.symm q with ⟨tq, jq⟩
  have hp : p = finProdFinEquiv (tp, jp) := by rw [← hpeq, Equiv.apply_symm_apply]
  have hq : q = finProdFinEquiv (tq, jq) := by rw [← hqeq, Equiv.apply_symm_apply]
  simp only [tightStuck, Matrix.of_apply, hpeq, hqeq]
  by_cases hcond : jp = jq ∧ tp.val + 1 = tq.val
  · rcases hcond with ⟨rfl, hsucc⟩
    have htp : tp.val < ℓ := by have := tq.isLt; omega
    let t₀ : Fin ℓ := ⟨tp.val, htp⟩
    rw [Finset.sum_eq_single (t₀, jp)]
    · have h1 : (t₀.castSucc, jp) = (tp, jp) := Prod.ext (Fin.ext rfl) rfl
      have h2 : (t₀.succ, jp) = (tq, jp) := Prod.ext (Fin.ext hsucc) rfl
      simp [matUnit, hp, hq, h1, h2, hsucc]
    · intro tj _ hne
      simp only [matUnit, Matrix.of_apply, hp, hq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      split_ifs with h
      · exfalso; apply hne
        rcases h with ⟨⟨h1, h2⟩, _⟩
        exact Prod.ext (Fin.ext (by simpa [t₀] using congrArg Fin.val h1.symm)) h2.symm
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hcond, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun tj _ => ?_
    simp only [matUnit, Matrix.of_apply, hp, hq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs with h
    · exfalso; apply hcond
      rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨h2.trans h4.symm, ?_⟩
      have hv1 := congrArg Fin.val h1
      have hv3 := congrArg Fin.val h3
      simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv3
      omega
    · rfl

/-- `tightGen F ℓ b` contains the identity matrix, hence has full commutative rank `(ℓ + 1) * b`. -/
theorem tightSpace_commRank (F : Type*) [Field F] (ℓ b : Nat) :
    commRank (tightGen F ℓ b) = (ℓ + 1) * b := by
  apply le_antisymm (commRank_le_n _)
  have hone : InMatrixSpan (tightGen F ℓ b) (1 : Matrix (Fin ((ℓ + 1) * b)) (Fin ((ℓ + 1) * b)) F) := by
    let c : Fin ((ℓ + 1) * b + ℓ * b) → F := fun idx =>
      match finSumFinEquiv.symm idx with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
    refine ⟨c, ?_⟩
    ext p q
    rw [Matrix.sum_apply, Fintype.sum_equiv finSumFinEquiv.symm _ (fun s =>
        (match s with | Sum.inl _ => (1 : F) | Sum.inr _ => 0) *
          (match s with
            | Sum.inl d =>
                let tj := finProdFinEquiv.symm d
                matUnit F (finProdFinEquiv tj) (finProdFinEquiv tj)
            | Sum.inr u =>
                let tj := finProdFinEquiv.symm u
                matUnit F (finProdFinEquiv (tj.1.castSucc, tj.2))
                  (finProdFinEquiv (tj.1.succ, tj.2))) p q) (fun i => by simp [c, tightGen])]
    rw [Fintype.sum_sum_type]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, one_mul, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q <;> simp [matUnit, Matrix.one_apply, hpq, eq_comm]
    · intro x _ hxp
      simp only [matUnit, Matrix.of_apply]
      split_ifs with h
      · exact absurd h.1.symm hxp
      · rfl
    · intro h; exact absurd (Finset.mem_univ p) h
  have hrk : (1 : Matrix (Fin ((ℓ + 1) * b)) (Fin ((ℓ + 1) * b)) F).rank = (ℓ + 1) * b := by
    rw [Matrix.rank_of_det_ne_zero (by simp), Fintype.card_fin]
  have hle := rank_le_commRank hone
  omega

-- Action of `tightStuck F ℓ b` on a vector: shifts each coordinate `(t + 1, j)` down to `(t, j)`.
private theorem tightStuck_mulVec_apply {F : Type*} [Field F] {ℓ b : Nat}
    (v : Fin ((ℓ + 1) * b) → F) (t : Fin (ℓ + 1)) (j : Fin b) :
    (tightStuck F ℓ b *ᵥ v) (finProdFinEquiv (t, j)) =
      if ht : t.val < ℓ then v (finProdFinEquiv (⟨t.val + 1, by omega⟩, j)) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv finProdFinEquiv.symm _
    (fun tj : Fin (ℓ + 1) × Fin b =>
      tightStuck F ℓ b (finProdFinEquiv (t, j)) (finProdFinEquiv tj) * v (finProdFinEquiv tj))
    (fun q => by simp [finProdFinEquiv_div_mod])]
  by_cases ht : t.val < ℓ
  · simp only [ht, ↓reduceDIte]
    let t1 : Fin (ℓ + 1) := ⟨t.val + 1, by omega⟩
    rw [Finset.sum_eq_single (t1, j)]
    · rw [tightStuck, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [t1]
    · intro tj _ hne
      simp only [tightStuck, Matrix.of_apply, Equiv.symm_apply_apply]
      split_ifs with h
      · exfalso; apply hne
        exact Prod.ext (Fin.ext (by simp [t1, h.2])) h.1.symm
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ht, ↓reduceDIte]
    refine Finset.sum_eq_zero fun tj _ => ?_
    simp only [tightStuck, Matrix.of_apply, Equiv.symm_apply_apply]
    split_ifs with h
    · exfalso; have := tj.1.isLt; omega
    · simp

-- Prefix subspace `W_k = { v | ∀ t j, k ≤ t → v (t, j) = 0 }`.
private def tightPrefix (F : Type*) [Field F] (ℓ b k : Nat) :
    Submodule F (Fin ((ℓ + 1) * b) → F) where
  carrier := {v | ∀ (t : Fin (ℓ + 1)) (j : Fin b), k ≤ t.val → v (finProdFinEquiv (t, j)) = 0}
  add_mem' ha hb t j ht := by simp [ha t j ht, hb t j ht]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha t j ht := by simp [ha t j ht]

private theorem tightStuck_range_eq_prefix (F : Type*) [Field F] (ℓ b : Nat) :
    LinearMap.range (tightStuck F ℓ b).mulVecLin = tightPrefix F ℓ b ℓ := by
  ext w
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, rfl⟩ t j ht
    rw [tightStuck_mulVec_apply]
    have hnot : ¬ t.val < ℓ := by omega
    simp [hnot]
  · intro hw
    let v : Fin ((ℓ + 1) * b) → F := fun q =>
      let tj := finProdFinEquiv.symm q
      if hpos : 0 < tj.1.val then w (finProdFinEquiv (⟨tj.1.val - 1, by omega⟩, tj.2)) else 0
    refine ⟨v, ?_⟩
    funext p
    rcases hp : finProdFinEquiv.symm p with ⟨t, j⟩
    have hp' : p = finProdFinEquiv (t, j) := by rw [← hp, Equiv.apply_symm_apply]
    rw [hp', tightStuck_mulVec_apply]
    by_cases ht : t.val < ℓ
    · simp only [ht, ↓reduceDIte, v, Equiv.symm_apply_apply]
      have hpos : 0 < t.val + 1 := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel]
    · simp only [ht, ↓reduceDIte]
      have hge : ℓ ≤ t.val := by omega
      exact (hw t j hge).symm

/-- `tightStuck F ℓ b` has exact rank `ℓ * b`. -/
theorem tightStuck_rank (F : Type*) [Field F] (ℓ b : Nat) :
    (tightStuck F ℓ b).rank = ℓ * b := by
  have hrk : (tightStuck F ℓ b).rank =
      Module.finrank F (LinearMap.range (tightStuck F ℓ b).mulVecLin) := rfl
  rw [hrk, tightStuck_range_eq_prefix]
  let f : Fin (ℓ * b) → Fin ((ℓ + 1) * b) → F := fun idx =>
    let tj := finProdFinEquiv.symm idx
    Pi.single (finProdFinEquiv (tj.1.castSucc, tj.2)) 1
  have hsp : Submodule.span F (Set.range f) = tightPrefix F ℓ b ℓ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩ t j ht
      simp only [f, Pi.single_apply]
      split_ifs with h
      · have h1 := congrArg (fun p => (finProdFinEquiv.symm p).1.val) h
        simp only [Equiv.symm_apply_apply, Fin.val_castSucc] at h1
        have := (finProdFinEquiv.symm idx).1.isLt
        omega
      · rfl
    · intro w hw
      have hdecomp : w = ∑ idx : Fin (ℓ * b),
          w (finProdFinEquiv ((finProdFinEquiv.symm idx).1.castSucc,
            (finProdFinEquiv.symm idx).2)) • f idx := by
        funext p
        rcases hp : finProdFinEquiv.symm p with ⟨t, j⟩
        have hp' : p = finProdFinEquiv (t, j) := by rw [← hp, Equiv.apply_symm_apply]
        rw [hp', Finset.sum_apply]
        by_cases ht : t.val < ℓ
        · let idx₀ : Fin (ℓ * b) := finProdFinEquiv (⟨t.val, ht⟩, j)
          rw [Finset.sum_eq_single idx₀]
          · have hsym : finProdFinEquiv.symm idx₀ = (⟨t.val, ht⟩, j) :=
              finProdFinEquiv.symm_apply_apply _
            have hcast : (⟨t.val, ht⟩ : Fin ℓ).castSucc = t := Fin.ext rfl
            simp only [Pi.smul_apply, smul_eq_mul, f, hsym, hcast, Pi.single_eq_same, mul_one]
          · intro idx _ hne
            simp only [Pi.smul_apply, smul_eq_mul, f, Pi.single_apply]
            split_ifs with h
            · exfalso; apply hne
              have h1 := congrArg finProdFinEquiv.symm h
              simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at h1
              apply finProdFinEquiv.symm.injective
              exact Prod.ext (Fin.ext (by simpa [idx₀] using congrArg Fin.val h1.1.symm))
                (by simpa [idx₀] using h1.2.symm)
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hw t j (by omega)]
          symm
          refine Finset.sum_eq_zero fun idx _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, f, Pi.single_apply]
          split_ifs with h
          · exfalso
            have h1 := congrArg (fun q => (finProdFinEquiv.symm q).1.val) h
            simp only [Equiv.symm_apply_apply, Fin.val_castSucc] at h1
            have := (finProdFinEquiv.symm idx).1.isLt
            omega
          · simp
      rw [hdecomp]
      exact Submodule.sum_mem (Submodule.span F (Set.range f)) fun idx _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  have hind : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    let tj := finProdFinEquiv.symm idx
    have hpt := congrFun hc (finProdFinEquiv (tj.1.castSucc, tj.2))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    rw [Finset.sum_eq_single idx] at hpt
    · simpa [f, tj] using hpt
    · intro k _ hki
      simp only [f, Pi.single_apply]
      split_ifs with h
      · exfalso; apply hki
        have h1 := congrArg finProdFinEquiv.symm h
        simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at h1
        apply finProdFinEquiv.symm.injective
        exact Prod.ext (Fin.ext (by simpa [tj] using congrArg Fin.val h1.1.symm)) h1.2.symm
      · simp
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [← hsp, finrank_span_eq_card hind, Fintype.card_fin]

private theorem tightPrefix_eq_wongSeq (F : Type*) [Field F] (ℓ b : Nat) :
    ∀ k ≤ ℓ + 1, blaserWongSeq (tightGen F ℓ b) (tightStuck F ℓ b) k = tightPrefix F ℓ b k
  | 0, _ => by
      ext v
      simp only [blaserWongSeq_zero, Submodule.mem_bot]
      constructor
      · intro hv t j _; simp [hv]
      · intro hv; funext p
        have := hv (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (Nat.zero_le _)
        simpa [finProdFinEquiv_div_mod] using this
  | k + 1, hk => by
      have hih := tightPrefix_eq_wongSeq F ℓ b k (by omega)
      rw [blaserWongSeq, hih]
      have hpre : (tightPrefix F ℓ b k).comap (tightStuck F ℓ b).mulVecLin =
          tightPrefix F ℓ b (k + 1) := by
        ext v
        simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
        constructor
        · intro hv t j ht
          have ht1 : t.val - 1 < ℓ := by have := t.isLt; omega
          have hcall := hv ⟨t.val - 1, by omega⟩ j (by dsimp only; omega)
          rw [tightStuck_mulVec_apply] at hcall
          simp only [ht1, ↓reduceDIte] at hcall
          have heq : (⟨(⟨t.val - 1, by omega⟩ : Fin (ℓ + 1)).val + 1, by dsimp only; omega⟩ :
              Fin (ℓ + 1)) = t := Fin.ext (by dsimp only; omega)
          rwa [heq] at hcall
        · intro hv t j ht
          rw [tightStuck_mulVec_apply]
          by_cases htl : t.val < ℓ
          · simp only [htl, ↓reduceDIte]
            exact hv ⟨t.val + 1, by omega⟩ j (by dsimp only; omega)
          · simp [htl]
      rw [hpre]
      apply le_antisymm
      · refine iSup_le fun idx => ?_
        rintro _ ⟨v, hv, rfl⟩ t j ht
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        cases hsum : finSumFinEquiv.symm idx with
        | inl d =>
            simp only [tightGen, hsum, matUnit, Matrix.of_apply]
            refine Finset.sum_eq_zero fun q _ => ?_
            split_ifs with h
            · have hv0 : v q = 0 := by
                have := hv t j ht
                rw [h.2, ← h.1]; exact this
              simp [hv0]
            · simp
        | inr u =>
            simp only [tightGen, hsum, matUnit, Matrix.of_apply]
            refine Finset.sum_eq_zero fun q _ => ?_
            split_ifs with h
            · let tj := finProdFinEquiv.symm u
              have htq : (finProdFinEquiv.symm q).1.val = t.val + 1 := by
                have h1 := congrArg (fun p => (finProdFinEquiv.symm p).1.val) h.1
                have h2 := congrArg (fun p => (finProdFinEquiv.symm p).1.val) h.2
                simp only [Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ] at h1 h2
                omega
              have hv0 : v q = 0 := by
                have := hv (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 (by omega)
                simpa [finProdFinEquiv_div_mod] using this
              simp [hv0]
            · simp
      · intro v hv
        have hdecomp : v = ∑ p : Fin ((ℓ + 1) * b),
            tightGen F ℓ b (finSumFinEquiv (Sum.inl p)) *ᵥ (Pi.single p (v p)) := by
          funext r
          rw [Finset.sum_apply, Finset.sum_eq_single r]
          · simp [tightGen, matUnit, Matrix.mulVec, dotProduct, finProdFinEquiv_div_mod]
          · intro p _ hpr
            simp [tightGen, matUnit, Matrix.mulVec, dotProduct, finProdFinEquiv_div_mod, hpr.symm]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hdecomp]
        refine Submodule.sum_mem _ fun p _ => ?_
        have hp_mem : Pi.single p (v p) ∈ tightPrefix F ℓ b (k + 1) := by
          intro t j ht
          by_cases hpeq : finProdFinEquiv (t, j) = p
          · subst hpeq; simp [hv t j ht]
          · simp [hpeq]
        exact Submodule.mem_iSup_of_mem (finSumFinEquiv (Sum.inl p))
          ⟨Pi.single p (v p), hp_mem, rfl⟩

/-- Exact Wong index of `tightStuck F ℓ b` in `tightGen F ℓ b` is `ℓ` (for `1 ≤ ℓ`, `1 ≤ b`). -/
theorem tightStuck_wongIndex (F : Type*) [Field F] {ℓ b : Nat} (hb : 1 ≤ b) :
    wongIndex (tightGen F ℓ b) (tightStuck F ℓ b) = ℓ := by
  have hle_n : ℓ ≤ (ℓ + 1) * b := by nlinarith
  have h1 : ℓ ≤ wongIndex (tightGen F ℓ b) (tightStuck F ℓ b) := by
    rw [← blaserWongSeq_le_range_iff_le_wongIndex _ _ hle_n,
      tightPrefix_eq_wongSeq F ℓ b ℓ (Nat.le_succ ℓ), tightStuck_range_eq_prefix]
  have hlt : wongIndex (tightGen F ℓ b) (tightStuck F ℓ b) < ℓ + 1 := by
    by_contra hge; push Not at hge
    have hle_n1 : ℓ + 1 ≤ (ℓ + 1) * b := by nlinarith
    have hsub := (blaserWongSeq_le_range_iff_le_wongIndex _ _ hle_n1).mpr hge
    rw [tightPrefix_eq_wongSeq F ℓ b (ℓ + 1) le_rfl, tightStuck_range_eq_prefix] at hsub
    let p₀ : Fin ((ℓ + 1) * b) := finProdFinEquiv (⟨ℓ, Nat.lt_succ_self ℓ⟩, ⟨0, hb⟩)
    have hmem : Pi.single p₀ (1 : F) ∈ tightPrefix F ℓ b (ℓ + 1) := by
      intro t j ht; exfalso; have := t.isLt; omega
    have hzero := hsub hmem ⟨ℓ, Nat.lt_succ_self ℓ⟩ ⟨0, hb⟩ le_rfl
    simp [p₀] at hzero
  omega

/-- **Section 7 Lower Bound (`tightStuck_no_ell_subset_improves_rank`):**
For every `ℓ ≥ 1`, `b ≥ 1`, any subset `I` of at most `ℓ` generators from `tightGen F ℓ b`, and
any coefficients `c`, adding `∑ i ∈ I, c i • tightGen F ℓ b i` to `tightStuck F ℓ b` cannot exceed
rank `ℓ * b`. -/
theorem tightStuck_no_ell_subset_improves_rank (F : Type*) [Field F] {ℓ b : Nat}
    (I : Finset (Fin ((ℓ + 1) * b + ℓ * b))) (hI : I.card ≤ ℓ)
    (c : Fin ((ℓ + 1) * b + ℓ * b) → F) :
    (tightStuck F ℓ b + ∑ i ∈ I, c i • tightGen F ℓ b i).rank ≤ ℓ * b := by
  classical
  let M := tightStuck F ℓ b + ∑ i ∈ I, c i • tightGen F ℓ b i
  let blockJ : Fin b → Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F :=
    fun j t₁ t₂ => M (finProdFinEquiv (t₁, j)) (finProdFinEquiv (t₂, j))
  -- 1. `M` is block-diagonal across `j : Fin b`.
  have hblock_zero : ∀ (t₁ t₂ : Fin (ℓ + 1)) (j₁ j₂ : Fin b), j₁ ≠ j₂ →
      M (finProdFinEquiv (t₁, j₁)) (finProdFinEquiv (t₂, j₂)) = 0 := by
    intro t₁ t₂ j₁ j₂ hjne
    simp only [M, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hst : tightStuck F ℓ b (finProdFinEquiv (t₁, j₁)) (finProdFinEquiv (t₂, j₂)) = 0 := by
      simp [tightStuck, finProdFinEquiv_modNat, hjne]
    rw [hst, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    cases hs : finSumFinEquiv.symm i with
    | inl d =>
        simp only [tightGen, hs, matUnit, Matrix.of_apply]
        split_ifs with h
        · exfalso
          have h1 := congrArg (fun p => (finProdFinEquiv.symm p).2) h.1
          have h2 := congrArg (fun p => (finProdFinEquiv.symm p).2) h.2
          simp only [Equiv.symm_apply_apply] at h1 h2
          exact hjne (h1.trans h2.symm)
        · simp
    | inr u =>
        simp only [tightGen, hs, matUnit, Matrix.of_apply]
        split_ifs with h
        · exfalso
          have h1 := congrArg (fun p => (finProdFinEquiv.symm p).2) h.1
          have h2 := congrArg (fun p => (finProdFinEquiv.symm p).2) h.2
          simp only [Equiv.symm_apply_apply] at h1 h2
          exact hjne (h1.trans h2.symm)
        · simp
  -- 2. Every block `blockJ j` is upper triangular with at least one zero diagonal entry.
  have hblock_rank : ∀ j : Fin b, (blockJ j).rank ≤ ℓ := by
    intro j
    have htri : (blockJ j).BlockTriangular id := by
      intro t₁ t₂ hlt
      simp only [blockJ, M, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hst : tightStuck F ℓ b (finProdFinEquiv (t₁, j)) (finProdFinEquiv (t₂, j)) = 0 := by
        simp only [tightStuck, Matrix.of_apply, Equiv.symm_apply_apply]
        split_ifs with h
        · exfalso; have : t₂.val < t₁.val := hlt; omega
        · rfl
      rw [hst, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      cases hs : finSumFinEquiv.symm i with
      | inl d =>
          simp only [tightGen, hs, matUnit, Matrix.of_apply]
          split_ifs with h
          · exfalso
            have h1 := congrArg (fun p => (finProdFinEquiv.symm p).1) h.1
            have h2 := congrArg (fun p => (finProdFinEquiv.symm p).1) h.2
            simp only [Equiv.symm_apply_apply] at h1 h2
            have : t₁ = t₂ := h1.trans h2.symm
            subst this; exact lt_irrefl _ hlt
          · simp
      | inr u =>
          simp only [tightGen, hs, matUnit, Matrix.of_apply]
          split_ifs with h
          · exfalso
            have h1 := congrArg (fun p => (finProdFinEquiv.symm p).1.val) h.1
            have h2 := congrArg (fun p => (finProdFinEquiv.symm p).1.val) h.2
            simp only [Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ] at h1 h2
            have : t₂.val < t₁.val := hlt
            omega
          · simp
    let diagIdx : Fin (ℓ + 1) → Fin ((ℓ + 1) * b + ℓ * b) :=
      fun t => finSumFinEquiv (Sum.inl (finProdFinEquiv (t, j)))
    have hinj : Function.Injective diagIdx := fun a c hac => by
      have h1 := finSumFinEquiv.injective hac
      have h2 := finProdFinEquiv.injective (Sum.inl.inj h1)
      exact (Prod.mk.inj h2).1
    have hex_miss : ∃ t₀ : Fin (ℓ + 1), diagIdx t₀ ∉ I := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image diagIdx ⊆ I := by
        intro x hx; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hall t
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨t₀, ht₀⟩ := hex_miss
    have hdiag0 : blockJ j t₀ t₀ = 0 := by
      simp only [blockJ, M, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hst : tightStuck F ℓ b (finProdFinEquiv (t₀, j)) (finProdFinEquiv (t₀, j)) = 0 := by
        simp [tightStuck]
      rw [hst, zero_add]
      refine Finset.sum_eq_zero fun i hi => ?_
      cases hs : finSumFinEquiv.symm i with
      | inl d =>
          simp only [tightGen, hs, matUnit, Matrix.of_apply]
          split_ifs with h
          · exfalso; apply ht₀
            have hd : d = finProdFinEquiv (t₀, j) := by
              have h1 := congrArg finProdFinEquiv.symm h.1
              simp only [Equiv.symm_apply_apply] at h1
              exact finProdFinEquiv.symm.injective (by simpa using h1.symm)
            have hi_eq : i = diagIdx t₀ := by
              apply finSumFinEquiv.symm.injective
              simp [hs, hd, diagIdx]
            exact hi_eq ▸ hi
          · simp
      | inr u =>
          simp only [tightGen, hs, matUnit, Matrix.of_apply]
          split_ifs with h
          · exfalso
            have h1 := congrArg (fun p => (finProdFinEquiv.symm p).1.val) h.1
            have h2 := congrArg (fun p => (finProdFinEquiv.symm p).1.val) h.2
            simp only [Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ] at h1 h2
            omega
          · simp
    have hdet0 : (blockJ j).det = 0 := by
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) hdiag0
    exact rank_lt_of_det_eq_zero (blockJ j) hdet0
  -- 3. Sum block ranks via block-diagonal range decomposition.
  let embedJ (j : Fin b) : (Fin (ℓ + 1) → F) →ₗ[F] (Fin ((ℓ + 1) * b) → F) :=
    { toFun := fun u p => if p.modNat = j then u p.divNat else 0
      map_add' := fun u w => by funext p; by_cases h : p.modNat = j <;> simp [h]
      map_smul' := fun a u => by funext p; by_cases h : p.modNat = j <;> simp [h] }
  have hrange_le : LinearMap.range M.mulVecLin ≤
      ⨆ j : Fin b, Submodule.map (embedJ j) (LinearMap.range (blockJ j).mulVecLin) := by
    rintro _ ⟨v, rfl⟩
    have hdecomp : M *ᵥ v = ∑ j : Fin b, embedJ j (blockJ j *ᵥ fun t => v (finProdFinEquiv (t, j))) := by
      funext p
      rcases hp : finProdFinEquiv.symm p with ⟨t₁, j₁⟩
      have hp' : p = finProdFinEquiv (t₁, j₁) := by rw [← hp, Equiv.apply_symm_apply]
      rw [hp', Finset.sum_apply, Finset.sum_eq_single j₁]
      · simp only [embedJ, LinearMap.coe_mk, AddHom.coe_mk, finProdFinEquiv_modNat,
          finProdFinEquiv_divNat, ↓reduceIte, Matrix.mulVec, dotProduct, blockJ]
        rw [Fintype.sum_equiv finProdFinEquiv.symm _
          (fun tj : Fin (ℓ + 1) × Fin b =>
            M (finProdFinEquiv (t₁, j₁)) (finProdFinEquiv tj) * v (finProdFinEquiv tj))
          (fun q => by simp [finProdFinEquiv_div_mod])]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [Finset.sum_eq_single j₁]
        · intro j₂ _ hjne; rw [hblock_zero t₁ t₂ j₁ j₂ hjne.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j₂ _ hjne
        simp [embedJ, finProdFinEquiv_modNat, hjne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    change M *ᵥ v ∈ _
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact Submodule.mem_map_of_mem ⟨fun t => v (finProdFinEquiv (t, j)), rfl⟩
  have hrk : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
  rw [hrk]
  have h1 := Submodule.finrank_mono hrange_le
  have h2 : Module.finrank F (⨆ j : Fin b,
      Submodule.map (embedJ j) (LinearMap.range (blockJ j).mulVecLin) :
        Submodule F (Fin ((ℓ + 1) * b) → F)) ≤
      ∑ j : Fin b, Module.finrank F
        (Submodule.map (embedJ j) (LinearMap.range (blockJ j).mulVecLin)) := by
    have hrew : (⨆ j : Fin b, Submodule.map (embedJ j) (LinearMap.range (blockJ j).mulVecLin)) =
        ⨆ j ∈ (Finset.univ : Finset (Fin b)),
          Submodule.map (embedJ j) (LinearMap.range (blockJ j).mulVecLin) := by simp
    rw [hrew]
    exact finrank_iSup_finset_le Finset.univ _
  have h3 : ∑ j : Fin b, Module.finrank F
        (Submodule.map (embedJ j) (LinearMap.range (blockJ j).mulVecLin)) ≤
      ∑ _j : Fin b, ℓ := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hmap := Submodule.finrank_map_le (embedJ j) (LinearMap.range (blockJ j).mulVecLin)
    have hbj := hblock_rank j
    have hrkj : (blockJ j).rank = Module.finrank F (LinearMap.range (blockJ j).mulVecLin) := rfl
    omega
  calc Module.finrank F (LinearMap.range M.mulVecLin)
      ≤ ∑ _j : Fin b, ℓ := h1.trans (h2.trans h3)
    _ = ℓ * b := by simp [mul_comm]

/-- Section 7 instantiation `ℓ = 1` (`1/2`-approximation tightness): `2 * rank(A) = commRank(B)`,
exact Wong index `1`, and no single generator update improves rank. -/
theorem tightExample_ell1_ratio_half (F : Type*) [Field F] {b : Nat} (hb : 1 ≤ b) :
    2 * (tightStuck F 1 b).rank = commRank (tightGen F 1 b) ∧
    wongIndex (tightGen F 1 b) (tightStuck F 1 b) = 1 ∧
    ∀ (I : Finset (Fin ((1 + 1) * b + 1 * b))), I.card ≤ 1 →
      ∀ (c : Fin ((1 + 1) * b + 1 * b) → F),
        (tightStuck F 1 b + ∑ i ∈ I, c i • tightGen F 1 b i).rank ≤ (tightStuck F 1 b).rank := by
  refine ⟨by rw [tightStuck_rank, tightSpace_commRank]; ring, tightStuck_wongIndex F hb,
    fun I hI c => by rw [tightStuck_rank]; exact tightStuck_no_ell_subset_improves_rank F I hI c⟩

/-- Section 7 instantiation `ℓ = 2` (`2/3`-approximation tightness): `3 * rank(A) = 2 * commRank(B)`,
exact Wong index `2`, and no `2`-subset generator update improves rank. -/
theorem tightExample_ell2_ratio_two_thirds (F : Type*) [Field F] {b : Nat} (hb : 1 ≤ b) :
    3 * (tightStuck F 2 b).rank = 2 * commRank (tightGen F 2 b) ∧
    wongIndex (tightGen F 2 b) (tightStuck F 2 b) = 2 ∧
    ∀ (I : Finset (Fin ((2 + 1) * b + 2 * b))), I.card ≤ 2 →
      ∀ (c : Fin ((2 + 1) * b + 2 * b) → F),
        (tightStuck F 2 b + ∑ i ∈ I, c i • tightGen F 2 b i).rank ≤ (tightStuck F 2 b).rank := by
  refine ⟨by rw [tightStuck_rank, tightSpace_commRank]; ring, tightStuck_wongIndex F hb,
    fun I hI c => by rw [tightStuck_rank]; exact tightStuck_no_ell_subset_improves_rank F I hI c⟩

/-- Section 7 instantiation `ℓ = 3` (`3/4`-approximation tightness): `4 * rank(A) = 3 * commRank(B)`,
exact Wong index `3`, and no `3`-subset generator update improves rank. -/
theorem tightExample_ell3_ratio_three_fourths (F : Type*) [Field F] {b : Nat} (hb : 1 ≤ b) :
    4 * (tightStuck F 3 b).rank = 3 * commRank (tightGen F 3 b) ∧
    wongIndex (tightGen F 3 b) (tightStuck F 3 b) = 3 ∧
    ∀ (I : Finset (Fin ((3 + 1) * b + 3 * b))), I.card ≤ 3 →
      ∀ (c : Fin ((3 + 1) * b + 3 * b) → F),
        (tightStuck F 3 b + ∑ i ∈ I, c i • tightGen F 3 b i).rank ≤ (tightStuck F 3 b).rank := by
  refine ⟨by rw [tightStuck_rank, tightSpace_commRank]; ring, tightStuck_wongIndex F hb,
    fun I hI c => by rw [tightStuck_rank]; exact tightStuck_no_ell_subset_improves_rank F I hI c⟩

/-! ## Section 3: Sharp Small-Field Counterexamples (`|F| = 2` and `|F| = 3`) -/

private theorem rank_eq_card_nonzero_diag {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (d : Fin n → F) :
    (Matrix.diagonal d).rank = (Finset.univ.filter fun i : Fin n => d i ≠ 0).card := by
  have hrk : (Matrix.diagonal d).rank =
      Module.finrank F (LinearMap.range (Matrix.diagonal d).mulVecLin) := rfl
  rw [hrk]
  let S := Finset.univ.filter fun i : Fin n => d i ≠ 0
  let f : S → Fin n → F := fun i => Pi.single i.1 (1 : F)
  have hsp : Submodule.span F (Set.range f) = LinearMap.range (Matrix.diagonal d).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i.1 (d i.1)⁻¹, ?_⟩
      funext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.single_apply, f]
      by_cases hij : j = i.1
      · subst hij; simp [mul_inv_cancel₀ (Finset.mem_filter.mp i.2).2]
      · simp [hij]
    · rintro _ ⟨v, rfl⟩
      have hdecomp : Matrix.diagonal d *ᵥ v = ∑ i : S, (d i.1 * v i.1) • f i := by
        funext j
        rw [Matrix.mulVec_diagonal, Finset.sum_apply]
        by_cases hj : d j = 0
        · rw [hj, zero_mul]
          symm; refine Finset.sum_eq_zero fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, f, Pi.single_apply]
          split_ifs with h
          · exact absurd (h ▸ hj) (Finset.mem_filter.mp i.2).2
          · simp
        · let jS : S := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          rw [Finset.sum_eq_single jS]
          · simp [f, jS]
          · intro i _ hne
            simp only [Pi.smul_apply, smul_eq_mul, f, Pi.single_apply]
            split_ifs with h
            · exact absurd (Subtype.ext h.symm) hne
            · simp
          · intro h; exact absurd (Finset.mem_univ jS) h
      change Matrix.diagonal d *ᵥ v ∈ _
      rw [hdecomp]
      exact Submodule.sum_mem (Submodule.span F (Set.range f)) fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hind : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpt := congrFun hc i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    rw [Finset.sum_eq_single i] at hpt
    · simpa [f] using hpt
    · intro k _ hki
      simp only [f, Pi.single_apply]
      split_ifs with h
      · exact absurd (Subtype.ext h.symm) hki
      · simp
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← hsp, finrank_span_eq_card hind, Fintype.card_coe]

/-- **Sharp `|F| = 2`, `n = 2` Affine-Pencil Counterexample:**
Over every field `F` of cardinality `2`, `A = ![![1, 0], ![0, 0]]` and `B = ![![0, 1], ![1, 1]]`
satisfy `A.rank = 1`, `B.rank = 2`, `wongIndex (pairSpace A B) A = 0 < 2`, yet EVERY affine shift
`A + c • B` (`c ∈ F`) has rank `1 = A.rank`. -/
theorem f2_n2_affine_pencil_counterexample {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) :
    let A : Matrix (Fin 2) (Fin 2) F := ![![1, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) F := ![![0, 1], ![1, 1]]
    A.rank = 1 ∧ B.rank = 2 ∧ wongIndex (pairSpace A B) A = 0 ∧
    ∀ c : F, (A + c • B).rank = 1 := by
  obtain ⟨hmem, h11⟩ := card_two_field_structure hF
  let A : Matrix (Fin 2) (Fin 2) F := ![![1, 0], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) F := ![![0, 1], ![1, 1]]
  have hA_diag : A = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal]
  have hArank : A.rank = 1 := by
    classical
    rw [hA_diag, rank_eq_card_nonzero_diag]
    have hfilt : (Finset.univ.filter fun i : Fin 2 => (![(1 : F), 0] i) ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_singleton]
  have hBrank : B.rank = 2 := by
    have hdet : B.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [B]
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hw0 : wongIndex (pairSpace A B) A = 0 := by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos; push Not at hpos
    have hsub := (blaserWongSeq_le_range_iff_le_wongIndex (pairSpace A B) A (by omega)).mpr hpos
    rw [blaserWongSeq_one] at hsub
    have he1_ker : Pi.single (1 : Fin 2) (1 : F) ∈ LinearMap.ker A.mulVecLin := by
      change A *ᵥ Pi.single 1 1 = 0
      funext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    have hBe1 : B *ᵥ Pi.single (1 : Fin 2) (1 : F) ∈ imageSubspace (pairSpace A B) (LinearMap.ker A.mulVecLin) :=
      Submodule.mem_iSup_of_mem 1 ⟨Pi.single 1 1, he1_ker, rfl⟩
    obtain ⟨v, hv⟩ := hsub hBe1
    have hpt := congrFun hv 1
    change (A *ᵥ v) 1 = (B *ᵥ Pi.single 1 1) 1 at hpt
    simp [A, B, Matrix.mulVec, dotProduct] at hpt
  have hall : ∀ c : F, (A + c • B).rank = 1 := by
    intro c
    rcases hmem c with rfl | rfl
    · simpa using hArank
    · have hM_det : (A + (1 : F) • B).det = 0 := by
        rw [one_smul, Matrix.det_fin_two, Matrix.add_apply, Matrix.add_apply,
          Matrix.add_apply, Matrix.add_apply]
        simp [A, B]
      have hle : (A + (1 : F) • B).rank ≤ 1 := rank_lt_of_det_eq_zero _ hM_det
      have hge : 1 ≤ (A + (1 : F) • B).rank := by
        have hsub : ((A + (1 : F) • B).submatrix (fun _ : Fin 1 => (0 : Fin 2))
            (fun _ : Fin 1 => (0 : Fin 2))).det ≠ 0 := by
          rw [one_smul, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.add_apply]
          simp [A, B]
        have hrk := Matrix.rank_of_det_ne_zero hsub
        rw [Fintype.card_fin] at hrk
        exact hrk ▸ Matrix.rank_submatrix_le _ _ _
      omega
  exact ⟨hArank, hBrank, hw0, hall⟩

/-- **Sharp `|F| = 2`, `n = 3` Full `Fact 14` & `commRank < symbolicRank` Counterexample:**
Over every field `F` of cardinality `2`, `B₀ = diag(1, 0, 1)` and `B₁ = diag(0, 1, 1)` satisfy:
1. `commRank (pairSpace B₀ B₁) = 2 < 3 = (symbolicMatrixFrac (pairSpace B₀ B₁)).rank`,
2. `B₀` attains maximum rank across the ENTIRE linear span `InMatrixSpan (pairSpace B₀ B₁)`, yet
3. `wongIndex (pairSpace B₀ B₁) B₀ = 0 < 3`. -/
theorem f2_n3_fact14_and_commRank_lt_symbolicRank {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) :
    let B₀ : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, 0, 1]
    let B₁ : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![0, 1, 1]
    let sp := pairSpace B₀ B₁
    B₀.rank = 2 ∧
    commRank sp = 2 ∧
    (symbolicMatrixFrac sp).rank = 3 ∧
    (∀ M, InMatrixSpan sp M → M.rank ≤ B₀.rank) ∧
    wongIndex sp B₀ = 0 := by
  obtain ⟨hmem, h11⟩ := card_two_field_structure hF
  let B₀ : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, 0, 1]
  let B₁ : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![0, 1, 1]
  let sp := pairSpace B₀ B₁
  have hB0_rank : B₀.rank = 2 := by
    classical
    rw [rank_eq_card_nonzero_diag]
    have hfilt : (Finset.univ.filter fun i : Fin 3 => (![(1 : F), 0, 1] i) ≠ 0) = {0, 2} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_pair (by decide)]
  have hall_le : ∀ M, InMatrixSpan sp M → M.rank ≤ 2 := by
    rintro M ⟨c, rfl⟩
    have hdet0 : (∑ i : Fin 2, c i • sp i).det = 0 := by
      have hdiag : ∑ i : Fin 2, c i • sp i =
          Matrix.diagonal ![c 0, c 1, c 0 + c 1] := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [sp, pairSpace, B₀, B₁, Fin.sum_univ_two, Matrix.diagonal]
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
      rcases hmem (c 0) with h0 | h0 <;> rcases hmem (c 1) with h1 | h1 <;>
        simp [h0, h1, h11]
    exact rank_lt_of_det_eq_zero _ hdet0
  have hcomm : commRank sp = 2 := by
    apply le_antisymm
    · rw [commRank_le_iff]; exact hall_le
    · have hle := rank_le_commRank (B := sp) (inMatrixSpan_pairSpace_left B₀ B₁)
      omega
  have hsym : (symbolicMatrixFrac sp).rank = 3 := by
    have hdet_poly : (symbolicMatrixPoly sp).det ≠ 0 := by
      have hdiag : symbolicMatrixPoly sp = Matrix.diagonal
          ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) F),
            MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1] := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [symbolicMatrixPoly, sp, pairSpace, B₀, B₁, Fin.sum_univ_two, Matrix.diagonal]
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
      have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ≠ 0 := fun h =>
        one_ne_zero (α := F) (by simpa using congrArg (MvPolynomial.eval ![(1 : F), 0]) h)
      have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ≠ 0 := fun h =>
        one_ne_zero (α := F) (by simpa using congrArg (MvPolynomial.eval ![(0 : F), 1]) h)
      have hX01 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ≠ 0 := fun h =>
        one_ne_zero (α := F) (by simpa using congrArg (MvPolynomial.eval ![(1 : F), 0]) h)
      exact mul_ne_zero (mul_ne_zero hX0 hX1) hX01
    have hdet_K : (symbolicMatrixFrac sp).det ≠ 0 := by
      dsimp only [symbolicMatrixFrac]
      rw [det_map_eq]
      intro h0
      exact hdet_poly (IsFractionRing.injective (MvPolynomial (Fin 2) F)
        (FractionRing (MvPolynomial (Fin 2) F)) (by rw [h0, map_zero]))
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_K
  have hw0 : wongIndex sp B₀ = 0 := by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos; push Not at hpos
    have hsub := (blaserWongSeq_le_range_iff_le_wongIndex sp B₀ (by omega)).mpr hpos
    rw [blaserWongSeq_one] at hsub
    have he1_ker : Pi.single (1 : Fin 3) (1 : F) ∈ LinearMap.ker B₀.mulVecLin := by
      change B₀ *ᵥ Pi.single 1 1 = 0
      funext i; fin_cases i <;> simp [B₀, Matrix.mulVec_diagonal]
    have hB1e1 : B₁ *ᵥ Pi.single (1 : Fin 3) (1 : F) ∈ imageSubspace sp (LinearMap.ker B₀.mulVecLin) :=
      Submodule.mem_iSup_of_mem 1 ⟨Pi.single 1 1, he1_ker, rfl⟩
    obtain ⟨v, hv⟩ := hsub hB1e1
    have hpt := congrFun hv 1
    simp [B₀, B₁, Matrix.mulVec_diagonal] at hpt
  exact ⟨hB0_rank, hcomm, hsym, fun M hM => hB0_rank.symm ▸ hall_le M hM, hw0⟩

/-- **Sharp `|F| = 3`, `n = 3` Affine-Pencil Counterexample:**
Over every field `F` of cardinality `3`, `A = diag(1, 1, 0)` and `B = diag(1, -1, -1)` satisfy
`A.rank = 2`, `B.rank = 3`, `wongIndex (pairSpace A B) A = 0 < 3`, yet EVERY affine shift
`A + c • B` (`c ∈ F`) has rank `2 = A.rank`. -/
theorem f3_n3_affine_pencil_counterexample {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 3) :
    let A : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, 1, 0]
    let B : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, -1, -1]
    A.rank = 2 ∧ B.rank = 3 ∧ wongIndex (pairSpace A B) A = 0 ∧
    ∀ c : F, (A + c • B).rank = 2 := by
  obtain ⟨hmem, h11, h2ne0⟩ := card_three_field_structure hF
  let A : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, 1, 0]
  let B : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, -1, -1]
  have hArank : A.rank = 2 := by
    classical
    rw [rank_eq_card_nonzero_diag]
    have hfilt : (Finset.univ.filter fun i : Fin 3 => (![(1 : F), 1, 0] i) ≠ 0) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_pair (by decide)]
  have hBrank : B.rank = 3 := by
    have hdet : B.det ≠ 0 := by simp [B, Matrix.det_diagonal, Fin.prod_univ_three]
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hw0 : wongIndex (pairSpace A B) A = 0 := by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos; push Not at hpos
    have hsub := (blaserWongSeq_le_range_iff_le_wongIndex (pairSpace A B) A (by omega)).mpr hpos
    rw [blaserWongSeq_one] at hsub
    have he2_ker : Pi.single (2 : Fin 3) (1 : F) ∈ LinearMap.ker A.mulVecLin := by
      change A *ᵥ Pi.single 2 1 = 0
      funext i; fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
    have hBe2 : B *ᵥ Pi.single (2 : Fin 3) (1 : F) ∈ imageSubspace (pairSpace A B) (LinearMap.ker A.mulVecLin) :=
      Submodule.mem_iSup_of_mem 1 ⟨Pi.single 2 1, he2_ker, rfl⟩
    obtain ⟨v, hv⟩ := hsub hBe2
    have hpt := congrFun hv 2
    simp [A, B, Matrix.mulVec_diagonal] at hpt
  have hall : ∀ c : F, (A + c • B).rank = 2 := by
    intro c
    classical
    have hdiag : A + c • B = Matrix.diagonal ![1 + c, 1 - c, -c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.diagonal, sub_eq_add_neg]
    rw [hdiag, rank_eq_card_nonzero_diag]
    rcases hmem c with rfl | rfl | rfl
    · have hfilt : (Finset.univ.filter fun i : Fin 3 => (![(1 : F) + 0, 1 - 0, -0] i) ≠ 0) = {0, 1} := by
        ext i; fin_cases i <;> simp
      rw [hfilt, Finset.card_pair (by decide)]
    · have hfilt : (Finset.univ.filter fun i : Fin 3 => (![(1 : F) + 1, 1 - 1, -1] i) ≠ 0) = {0, 2} := by
        ext i; fin_cases i <;> simp [h2ne0]
      rw [hfilt, Finset.card_pair (by decide)]
    · have hfilt : (Finset.univ.filter fun i : Fin 3 =>
          (![(1 : F) + (-1), 1 - (-1), -(-1)] i) ≠ 0) = {1, 2} := by
        ext i; fin_cases i <;> simp [sub_neg_eq_add, h2ne0]
      rw [hfilt, Finset.card_pair (by decide)]
  exact ⟨hArank, hBrank, hw0, hall⟩

/-- **Sharp `|F| = 3`, `n = 4` Full `Fact 14` & `commRank < symbolicRank` Counterexample:**
Over every field `F` of cardinality `3`, `B₀ = diag(1, 0, 1, 1)` and `B₁ = diag(0, 1, 1, -1)` satisfy:
1. `commRank (pairSpace B₀ B₁) = 3 < 4 = (symbolicMatrixFrac (pairSpace B₀ B₁)).rank`,
2. `B₀` attains maximum rank across the ENTIRE linear span `InMatrixSpan (pairSpace B₀ B₁)`, yet
3. `wongIndex (pairSpace B₀ B₁) B₀ = 0 < 4`. -/
theorem f3_n4_fact14_and_commRank_lt_symbolicRank {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 3) :
    let B₀ : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal ![1, 0, 1, 1]
    let B₁ : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal ![0, 1, 1, -1]
    let sp := pairSpace B₀ B₁
    B₀.rank = 3 ∧
    commRank sp = 3 ∧
    (symbolicMatrixFrac sp).rank = 4 ∧
    (∀ M, InMatrixSpan sp M → M.rank ≤ B₀.rank) ∧
    wongIndex sp B₀ = 0 := by
  obtain ⟨hmem, h11, h2ne0⟩ := card_three_field_structure hF
  let B₀ : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal ![1, 0, 1, 1]
  let B₁ : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal ![0, 1, 1, -1]
  let sp := pairSpace B₀ B₁
  have hB0_rank : B₀.rank = 3 := by
    classical
    rw [rank_eq_card_nonzero_diag]
    have hfilt : (Finset.univ.filter fun i : Fin 4 => (![(1 : F), 0, 1, 1] i) ≠ 0) = {0, 2, 3} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hall_le : ∀ M, InMatrixSpan sp M → M.rank ≤ 3 := by
    rintro M ⟨c, rfl⟩
    have hdet0 : (∑ i : Fin 2, c i • sp i).det = 0 := by
      have hdiag : ∑ i : Fin 2, c i • sp i =
          Matrix.diagonal ![c 0, c 1, c 0 + c 1, c 0 - c 1] := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [sp, pairSpace, B₀, B₁, Fin.sum_univ_two, Matrix.diagonal, sub_eq_add_neg]
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
      rcases hmem (c 0) with h0 | h0 | h0 <;> rcases hmem (c 1) with h1 | h1 | h1 <;>
        simp [h0, h1, h11]
    exact rank_lt_of_det_eq_zero _ hdet0
  have hcomm : commRank sp = 3 := by
    apply le_antisymm
    · rw [commRank_le_iff]; exact hall_le
    · have hle := rank_le_commRank (B := sp) (inMatrixSpan_pairSpace_left B₀ B₁)
      omega
  have hsym : (symbolicMatrixFrac sp).rank = 4 := by
    have hdet_poly : (symbolicMatrixPoly sp).det ≠ 0 := by
      have hdiag : symbolicMatrixPoly sp = Matrix.diagonal
          ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) F),
            MvPolynomial.X 1,
            MvPolynomial.X 0 + MvPolynomial.X 1,
            MvPolynomial.X 0 - MvPolynomial.X 1] := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [symbolicMatrixPoly, sp, pairSpace, B₀, B₁, Fin.sum_univ_two, Matrix.diagonal,
            sub_eq_add_neg]
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
      have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ≠ 0 := fun h =>
        one_ne_zero (α := F) (by simpa using congrArg (MvPolynomial.eval ![(1 : F), 0]) h)
      have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ≠ 0 := fun h =>
        one_ne_zero (α := F) (by simpa using congrArg (MvPolynomial.eval ![(0 : F), 1]) h)
      have hX01 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ≠ 0 := fun h =>
        one_ne_zero (α := F) (by simpa using congrArg (MvPolynomial.eval ![(1 : F), 0]) h)
      have hX01m : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ≠ 0 := fun h =>
        one_ne_zero (α := F) (by simpa using congrArg (MvPolynomial.eval ![(1 : F), 0]) h)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hX0 hX1) hX01) hX01m
    have hdet_K : (symbolicMatrixFrac sp).det ≠ 0 := by
      dsimp only [symbolicMatrixFrac]
      rw [det_map_eq]
      intro h0
      exact hdet_poly (IsFractionRing.injective (MvPolynomial (Fin 2) F)
        (FractionRing (MvPolynomial (Fin 2) F)) (by rw [h0, map_zero]))
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_K
  have hw0 : wongIndex sp B₀ = 0 := by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos; push Not at hpos
    have hsub := (blaserWongSeq_le_range_iff_le_wongIndex sp B₀ (by omega)).mpr hpos
    rw [blaserWongSeq_one] at hsub
    have he1_ker : Pi.single (1 : Fin 4) (1 : F) ∈ LinearMap.ker B₀.mulVecLin := by
      change B₀ *ᵥ Pi.single 1 1 = 0
      funext i; fin_cases i <;> simp [B₀, Matrix.mulVec_diagonal]
    have hB1e1 : B₁ *ᵥ Pi.single (1 : Fin 4) (1 : F) ∈ imageSubspace sp (LinearMap.ker B₀.mulVecLin) :=
      Submodule.mem_iSup_of_mem 1 ⟨Pi.single 1 1, he1_ker, rfl⟩
    obtain ⟨v, hv⟩ := hsub hB1e1
    have hpt := congrFun hv 1
    simp [B₀, B₁, Matrix.mulVec_diagonal] at hpt
  exact ⟨hB0_rank, hcomm, hsym, fun M hM => hB0_rank.symm ▸ hall_le M hM, hw0⟩

/-- Concrete `GF2` instantiation of both `|F| = 2` sharpness counterexamples (`n = 2` and `n = 3`). -/
theorem gf2_sharpness_instantiation :
    (let A : Matrix (Fin 2) (Fin 2) GF2 := ![![1, 0], ![0, 0]]
     let B : Matrix (Fin 2) (Fin 2) GF2 := ![![0, 1], ![1, 1]]
     A.rank = 1 ∧ B.rank = 2 ∧ wongIndex (pairSpace A B) A = 0 ∧ ∀ c : GF2, (A + c • B).rank = 1) ∧
    (let B₀ : Matrix (Fin 3) (Fin 3) GF2 := Matrix.diagonal ![1, 0, 1]
     let B₁ : Matrix (Fin 3) (Fin 3) GF2 := Matrix.diagonal ![0, 1, 1]
     commRank (pairSpace B₀ B₁) = 2 ∧ (symbolicMatrixFrac (pairSpace B₀ B₁)).rank = 3 ∧
       wongIndex (pairSpace B₀ B₁) B₀ = 0) := by
  have h1 := f2_n2_affine_pencil_counterexample card_GF2
  have h2 := f2_n3_fact14_and_commRank_lt_symbolicRank card_GF2
  exact ⟨h1, h2.2.1, h2.2.2.1, h2.2.2.2.2⟩

/-- Concrete `GF3` instantiation of both `|F| = 3` sharpness counterexamples (`n = 3` and `n = 4`). -/
theorem gf3_sharpness_instantiation :
    (let A : Matrix (Fin 3) (Fin 3) GF3 := Matrix.diagonal ![1, 1, 0]
     let B : Matrix (Fin 3) (Fin 3) GF3 := Matrix.diagonal ![1, -1, -1]
     A.rank = 2 ∧ B.rank = 3 ∧ wongIndex (pairSpace A B) A = 0 ∧ ∀ c : GF3, (A + c • B).rank = 2) ∧
    (let B₀ : Matrix (Fin 4) (Fin 4) GF3 := Matrix.diagonal ![1, 0, 1, 1]
     let B₁ : Matrix (Fin 4) (Fin 4) GF3 := Matrix.diagonal ![0, 1, 1, -1]
     commRank (pairSpace B₀ B₁) = 3 ∧ (symbolicMatrixFrac (pairSpace B₀ B₁)).rank = 4 ∧
       wongIndex (pairSpace B₀ B₁) B₀ = 0) := by
  have h1 := f3_n3_affine_pencil_counterexample card_GF3
  have h2 := f3_n4_fact14_and_commRank_lt_symbolicRank card_GF3
  exact ⟨h1, h2.2.1, h2.2.2.1, h2.2.2.2.2⟩

/-! ## Section 4: Kernel-Checked Boundary and Converse Witnesses -/

/-- **Zero-Wong-Index Boundary Witness:**
For `A = 0` and `B = 1` on `Fin 2`, `wongIndex (pairSpace A B) A = 0`, `commRank = 2`, and the
division-free `Lemma 19` inequality `w * commRank ≤ (w + 1) * A.rank` holds unconditionally. -/
theorem witness_wongIndex_zero_lemma19 (F : Type*) [Field F] :
    let A : Matrix (Fin 2) (Fin 2) F := 0
    let B : Matrix (Fin 2) (Fin 2) F := 1
    let sp := pairSpace A B
    wongIndex sp A = 0 ∧ commRank sp = 2 ∧
    wongIndex sp A * commRank sp ≤ (wongIndex sp A + 1) * A.rank := by
  let A : Matrix (Fin 2) (Fin 2) F := 0
  let B : Matrix (Fin 2) (Fin 2) F := 1
  let sp := pairSpace A B
  have hw0 : wongIndex sp A = 0 := by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos; push Not at hpos
    have hsub := (blaserWongSeq_le_range_iff_le_wongIndex sp A (by omega)).mpr hpos
    rw [blaserWongSeq_one] at hsub
    have he0_ker : Pi.single (0 : Fin 2) (1 : F) ∈ LinearMap.ker A.mulVecLin := by
      simp [A]
    have h1e0 : B *ᵥ Pi.single (0 : Fin 2) (1 : F) ∈ imageSubspace sp (LinearMap.ker A.mulVecLin) :=
      Submodule.mem_iSup_of_mem 1 ⟨Pi.single 0 1, he0_ker, rfl⟩
    obtain ⟨v, hv⟩ := hsub h1e0
    have hpt := congrFun hv 0
    simp [A, B] at hpt
  have hcomm : commRank sp = 2 := by
    apply le_antisymm (commRank_le_n sp)
    have hrk : B.rank = 2 := by
      rw [Matrix.rank_of_det_ne_zero (A := B) (by simp [B]), Fintype.card_fin]
    have hle := rank_le_commRank (B := sp) (inMatrixSpan_pairSpace_right A B)
    omega
  exact ⟨hw0, hcomm, by rw [hw0, zero_mul]; exact Nat.zero_le _⟩

/-- **Small-Generator Guard Witness (`m < ℓ`):**
With `n = 2`, `m = 1` (`B₀ = 1` over `GF5`), `S = [1, 2, 3]` (`0 ∉ S`!), and `p = 1, q = 3`
(`ptasSubsetSize 1 3 = 2 > m = 1`):
1. Unguarded `chooseSubsets 2 (List.finRange 1) = []` (returning rank `0 < 2`), whereas
2. Repaired `greedyPTAS B S 1 3` clamps `ℓ_eff = min m' ℓ = 1` and achieves full rank `2`. -/
theorem witness_small_m_lt_ell_repaired_ptas :
    let B : MatrixSpace GF5 1 2 := fun _ => 1
    let S : List GF5 := [⟨1⟩, ⟨2⟩, ⟨3⟩]
    ptasSubsetSize 1 3 = 2 ∧
    chooseSubsets 2 (List.finRange 1) = [] ∧
    commRank B = 2 ∧
    (greedyPTAS B S 1 3).rank = 2 := by
  dsimp only
  let B : MatrixSpace GF5 1 2 := fun _ => 1
  let S : List GF5 := [⟨1⟩, ⟨2⟩, ⟨3⟩]
  have hcomm : commRank B = 2 := by
    apply le_antisymm (commRank_le_n B)
    have hmem : InMatrixSpan B (1 : Matrix (Fin 2) (Fin 2) GF5) := ⟨fun _ => 1, by simp [B]⟩
    have hrk : (1 : Matrix (Fin 2) (Fin 2) GF5).rank = 2 := by
      rw [Matrix.rank_of_det_ne_zero (by simp), Fintype.card_fin]
    have hle := rank_le_commRank hmem
    omega
  have hnd : S.Nodup := by decide
  have hptas : 3 * commRank B ≤ 3 * (greedyPTAS B S 1 3).rank + 1 * commRank B :=
    (theorem21_ptas_correct (p := 1) (q := 3) le_rfl B S hnd (by simp [S])).2
  rw [hcomm] at hptas
  have hle : (greedyPTAS B S 1 3).rank ≤ 2 := rank_le_n _
  have hEq : (greedyPTAS B S 1 3).rank = 2 := by omega
  exact ⟨rfl, rfl, hcomm, hEq⟩

/-- **Large-Generator Basis Extraction Witness (`m > n²`):**
With `n = 2` and `m = 5 > n² = 4` generators over `GF5`, `extractBasis B` shrinks generator count
to `m' ≤ 4`, preserves `commRank B = 2`, outputs linearly independent generators, and yields the
`O(n^{3ℓ + 4})` search bound. -/
theorem witness_large_m_gt_nsq_extractBasis (ℓ : Nat) :
    let B : MatrixSpace GF5 5 2 := fun i =>
      match i.val with
      | 0 => 1
      | 1 => 1
      | 2 => Matrix.diagonal ![1, 0]
      | 3 => Matrix.diagonal ![0, 1]
      | _ => 0
    let ex := extractBasis B
    ex.1 ≤ 4 ∧
    commRank ex.2 = 2 ∧
    LinearIndependent GF5 ex.2 ∧
    alg2SearchOps ex.1 2 ℓ (fun k => k ^ 3) ≤ 3 ^ (3 * ℓ + 4) := by
  let B : MatrixSpace GF5 5 2 := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => Matrix.diagonal ![1, 0]
    | 3 => Matrix.diagonal ![0, 1]
    | _ => 0
  obtain ⟨hle, _, hcomm_eq, hind⟩ := extractBasis_spec B
  have hcommB : commRank B = 2 := by
    apply le_antisymm (commRank_le_n B)
    have hmem : InMatrixSpan B (1 : Matrix (Fin 2) (Fin 2) GF5) :=
      ⟨Pi.single (0 : Fin 5) 1, by simp [B]⟩
    have hrk : (1 : Matrix (Fin 2) (Fin 2) GF5).rank = 2 := by
      rw [Matrix.rank_of_det_ne_zero (by simp), Fintype.card_fin]
    have hle := rank_le_commRank hmem
    omega
  have hops := (theorem21_complexity_bounds (extractBasis B).1 2 ℓ (fun k => k ^ 3)).2 hle
  exact ⟨hle, hcomm_eq.trans hcommB, hind, hops⟩

/-- **Necessity of `A ∈ InMatrixSpan B` in `Lemma 11`:**
Over every field `F`, for `A = ![![1, 0], ![0, 0]]`, `B = ![ ![![0, 1], ![1, 0]] ]`
(`A ∉ InMatrixSpan B`), and pseudo-inverse `A' = 1`:
`blaserWongSeq B A 2 = ⊤` (dimension `2`), whereas
`iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 2` has dimension `1`, so they are unequal. -/
theorem witness_lemma11_requires_A_mem_B (F : Type*) [Field F] :
    let A : Matrix (Fin 2) (Fin 2) F := ![![1, 0], ![0, 0]]
    let B : MatrixSpace F 1 2 := fun _ => ![![0, 1], ![1, 0]]
    ¬ InMatrixSpan B A ∧
    IsPseudoInverse A (1 : Matrix (Fin 2) (Fin 2) F) ∧
    Module.finrank F (blaserWongSeq B A 2) = 2 ∧
    Module.finrank F (iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 2) = 1 ∧
    blaserWongSeq B A 2 ≠ iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 2 := by
  let A : Matrix (Fin 2) (Fin 2) F := ![![1, 0], ![0, 0]]
  let J : Matrix (Fin 2) (Fin 2) F := ![![0, 1], ![1, 0]]
  let B : MatrixSpace F 1 2 := fun _ => J
  have hnot : ¬ InMatrixSpan B A := by
    rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    rw [Matrix.sum_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.smul_apply,
      smul_eq_mul] at h00
    simp [A, B, J] at h00
  have hpseud : IsPseudoInverse A (1 : Matrix (Fin 2) (Fin 2) F) := by
    refine ⟨by show IsUnit (1 : Matrix (Fin 2) (Fin 2) F).det; simp, ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [Matrix.one_mulVec]
    change A *ᵥ (A *ᵥ v) = A *ᵥ v
    rw [Matrix.mulVec_mulVec]
    have hAA : A * A = A := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hAA]
  have hker : LinearMap.ker A.mulVecLin = Submodule.span F {Pi.single (1 : Fin 2) (1 : F)} := by
    ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have h0 : v 0 = 0 := by have := congrFun hv 0; simpa [A, Matrix.mulVec, dotProduct] using this
      refine ⟨v 1, ?_⟩
      funext i; fin_cases i <;> simp [h0]
    · rintro ⟨a, rfl⟩
      funext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
  have hW1 : blaserWongSeq B A 1 = Submodule.span F {Pi.single (0 : Fin 2) (1 : F)} := by
    rw [blaserWongSeq_one, hker]
    ext v
    simp only [imageSubspace, iSup_unique, Submodule.mem_map, Submodule.mem_span_singleton,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, ?_⟩
      funext i; fin_cases i <;> simp [B, J, Matrix.mulVec, dotProduct]
    · rintro ⟨a, rfl⟩
      refine ⟨a • Pi.single (1 : Fin 2) (1 : F), ⟨a, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [B, J, Matrix.mulVec, dotProduct]
  have hW2_top : blaserWongSeq B A 2 = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [blaserWongSeq, hW1]
    have hpre : (Submodule.span F {Pi.single (0 : Fin 2) (1 : F)}).comap A.mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro w _
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      refine ⟨w 0, ?_⟩
      funext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    rw [hpre]
    refine Submodule.mem_iSup_of_mem (0 : Fin 1) ⟨J *ᵥ v, trivial, ?_⟩
    have hJJ : J * J = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [J]
    simp [B, Matrix.mulVec_mulVec, hJJ]
  have hiter2 : iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 2 =
      Submodule.span F {Pi.single (1 : Fin 2) (1 : F)} := by
    have h1 : iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 1 =
        Submodule.span F {Pi.single (0 : Fin 2) (1 : F)} := by
      simpa [iterImageSubspace, blaserWongSeq_one] using hW1
    have hmap1 : Submodule.map (1 : Matrix (Fin 2) (Fin 2) F).mulVecLin
        (Submodule.span F {Pi.single (0 : Fin 2) (1 : F)}) =
        Submodule.span F {Pi.single (0 : Fin 2) (1 : F)} := by
      ext x; simp
    rw [iterImageSubspace, h1, hmap1]
    ext v
    simp only [imageSubspace, iSup_unique, Submodule.mem_map, Submodule.mem_span_singleton,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, ?_⟩
      funext i; fin_cases i <;> simp [B, J, Matrix.mulVec, dotProduct]
    · rintro ⟨a, rfl⟩
      refine ⟨a • Pi.single (0 : Fin 2) (1 : F), ⟨a, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [B, J, Matrix.mulVec, dotProduct]
  have hdim1 : Module.finrank F (blaserWongSeq B A 2) = 2 := by
    rw [hW2_top, finrank_top]
    simp
  have hdim2 : Module.finrank F (iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 2) = 1 := by
    rw [hiter2, finrank_span_singleton (by intro h; have := congrFun h 1; simp at this)]
  refine ⟨hnot, hpseud, hdim1, hdim2, fun h => by rw [h, hdim2] at hdim1; omega⟩

/-- The `3`-dimensional space of `3 × 3` skew-symmetric matrices (`E₀₁ - E₁₀`, `E₀₂ - E₂₀`,
`E₁₂ - E₂₁`) over a ring `F`. -/
def skewSpace3 (F : Type*) [Ring F] : MatrixSpace F 3 3 := fun k i j =>
  match k.val, i.val, j.val with
  | 0, 0, 1 => 1
  | 0, 1, 0 => -1
  | 1, 0, 2 => 1
  | 1, 2, 0 => -1
  | 2, 1, 2 => 1
  | 2, 2, 1 => -1
  | _, _, _ => 0

/-- **Three-Generator `Fact 14` Converse Counterexample (`m = 3`, Arbitrary Field `F`):**
For the `3`-dimensional space `B = skewSpace3 F` of `3 × 3` skew-symmetric matrices (`E₀₁ - E₁₀`,
`E₀₂ - E₂₀`, `E₁₂ - E₂₁`), `A = B 0` attains `commRank B = 2` (maximum rank across `B`), yet
`wongIndex B A = 1 < 3` (even over fields with `|F| > 3`, such as `GF5`). -/
theorem witness_fact14_converse_fails_three_generators (F : Type*) [Field F] :
    let B := skewSpace3 F
    let A := B 0
    A.rank = 2 ∧
    commRank B = 2 ∧
    (∀ M, InMatrixSpan B M → M.rank ≤ A.rank) ∧
    wongIndex B A = 1 := by
  let B := skewSpace3 F
  let A := B 0
  have hall_le : ∀ M, InMatrixSpan B M → M.rank ≤ 2 := by
    rintro M ⟨c, rfl⟩
    let M3 : Matrix (Fin 3) (Fin 3) F := fun i j =>
      match i.val, j.val with
      | 0, 1 => c 0
      | 0, 2 => c 1
      | 1, 0 => -c 0
      | 1, 2 => c 2
      | 2, 0 => -c 1
      | 2, 1 => -c 2
      | _, _ => 0
    have hmat : ∑ i : Fin 3, c i • B i = M3 := by
      ext i j
      rw [Matrix.sum_apply, Fin.sum_univ_three]
      simp only [Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [B, skewSpace3, M3]
    have hdet0 : (∑ i : Fin 3, c i • B i).det = 0 := by
      rw [hmat, Matrix.det_fin_three]
      simp only [M3, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    exact rank_lt_of_det_eq_zero _ hdet0
  have hArank : A.rank = 2 := by
    apply le_antisymm (hall_le A ⟨Pi.single 0 1, by simp [A]⟩)
    have hsub : (A.submatrix (fun i : Fin 2 => i.castSucc) (fun j : Fin 2 => j.castSucc)).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [A, B, skewSpace3]
    have hrk := Matrix.rank_of_det_ne_zero hsub
    rw [Fintype.card_fin] at hrk
    exact hrk ▸ Matrix.rank_submatrix_le _ _ _
  have hcomm : commRank B = 2 := by
    apply le_antisymm
    · rw [commRank_le_iff]; exact hall_le
    · exact hArank ▸ rank_le_commRank ⟨Pi.single 0 1, by simp [A]⟩
  have hrangeA : (LinearMap.range A.mulVecLin : Set (Fin 3 → F)) = {v : Fin 3 → F | v 2 = 0} := by
    ext v; simp only [SetLike.mem_coe, LinearMap.mem_range, Matrix.mulVecLin_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩; simp [A, B, skewSpace3, Matrix.mulVec, dotProduct]
    · intro hv2
      refine ⟨![-v 1, v 0, 0], ?_⟩
      funext i; fin_cases i <;>
        simp [A, B, skewSpace3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv2]
  have hkerA : LinearMap.ker A.mulVecLin = Submodule.span F {Pi.single (2 : Fin 3) (1 : F)} := by
    ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have h0 : v 1 = 0 := by
        have := congrFun hv 0
        simpa [A, B, skewSpace3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      have h1 : v 0 = 0 := by
        have := congrFun hv 1
        simpa [A, B, skewSpace3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      refine ⟨v 2, ?_⟩
      funext i; fin_cases i <;> simp [h0, h1]
    · rintro ⟨a, rfl⟩
      funext i; fin_cases i <;>
        simp [A, B, skewSpace3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hW1 : blaserWongSeq B A 1 = LinearMap.range A.mulVecLin := by
    rw [blaserWongSeq_one, hkerA]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨a, rfl⟩
      rw [← SetLike.mem_coe, hrangeA]
      change (B i *ᵥ (a • Pi.single 2 1)) 2 = 0
      fin_cases i <;> simp [B, skewSpace3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro v hv
      have hv2 : v 2 = 0 := by
        have : v ∈ (LinearMap.range A.mulVecLin : Set (Fin 3 → F)) := hv
        rwa [hrangeA] at this
      have hdecomp : v = B 1 *ᵥ (v 0 • Pi.single (2 : Fin 3) (1 : F)) +
          B 2 *ᵥ (v 1 • Pi.single (2 : Fin 3) (1 : F)) := by
        funext i; fin_cases i <;>
          simp [B, skewSpace3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv2]
      rw [hdecomp]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_iSup_of_mem 1
          ⟨v 0 • Pi.single 2 1, Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩, rfl⟩
      · exact Submodule.mem_iSup_of_mem 2
          ⟨v 1 • Pi.single 2 1, Submodule.mem_span_singleton.mpr ⟨v 1, rfl⟩, rfl⟩
  have hw1 : wongIndex B A = 1 := by
    have hge1 : 1 ≤ wongIndex B A := by
      rw [← blaserWongSeq_le_range_iff_le_wongIndex B A (by omega), hW1]
    have hlt2 : wongIndex B A < 2 := by
      by_contra hge2; push Not at hge2
      have hsub := (blaserWongSeq_le_range_iff_le_wongIndex B A (by omega)).mpr hge2
      rw [blaserWongSeq, hW1] at hsub
      have hpre : (LinearMap.range A.mulVecLin).comap A.mulVecLin = ⊤ := by
        rw [eq_top_iff]; intro x _; exact ⟨x, rfl⟩
      rw [hpre] at hsub
      have hmem : B 1 *ᵥ Pi.single (0 : Fin 3) (1 : F) ∈ imageSubspace B ⊤ :=
        Submodule.mem_iSup_of_mem 1 ⟨Pi.single 0 1, trivial, rfl⟩
      have hin : B 1 *ᵥ Pi.single (0 : Fin 3) (1 : F) ∈ (LinearMap.range A.mulVecLin : Set (Fin 3 → F)) :=
        hsub hmem
      rw [hrangeA] at hin
      simp [B, skewSpace3] at hin
    omega
  exact ⟨hArank, hcomm, fun M hM => hArank.symm ▸ hall_le M hM, hw1⟩

/-- Concrete `GF5` instantiation (`|F| = 5 > 3`) of the `Lemma 11` (`A ∉ B`) and `Fact 14`
(`m = 3` skew-symmetric) counterexamples. -/
theorem gf5_converse_witnesses :
    Fintype.card GF5 = 5 ∧
    (let A : Matrix (Fin 2) (Fin 2) GF5 := ![![1, 0], ![0, 0]]
     let B : MatrixSpace GF5 1 2 := fun _ => ![![0, 1], ![1, 0]]
     blaserWongSeq B A 2 ≠ iterImageSubspace B 1 (LinearMap.ker A.mulVecLin) 2) ∧
    (let B := skewSpace3 GF5
     commRank B = 2 ∧ (B 0).rank = 2 ∧ wongIndex B (B 0) = 1) := by
  have h1 := witness_lemma11_requires_A_mem_B GF5
  have h2 := witness_fact14_converse_fails_three_generators GF5
  exact ⟨card_GF5, h1.2.2.2.2, h2.2.1, h2.1, h2.2.2.2⟩

end PNP.BlaserJP17TightExamplesAndFact14Theorem

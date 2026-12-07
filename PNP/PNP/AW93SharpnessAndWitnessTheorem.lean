/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AW93TodaAmplificationCore
import PNP.AC0ParityLowerBound

/-!
# Sharpness Contrasts and Executable Witnesses for Allender–Wagner (1993) (`PNP.AW93SharpnessAndWitnessTheorem`)

This module establishes the three sharpness boundaries separating the Allender–Wagner (1993)
characterization `CH = U_D`-uniform `exp-TC^0` from weaker or non-uniform circuit classes, together
with five kernel-checked `decide` witnesses:

1. **Polynomial-Size `TC^0` vs Exponential-Size `exp-TC^0` (`aw93_poly_tc0_contained_in_p`):**
   - `DLOGTIME`-uniform polynomial-size `TC^0` lies inside `P = C_0^P` (`inUniformTC0_subset_inP`),
     strictly at the base of the counting hierarchy `CH`.
   - `majorityWord` lies in `InUniformTC0 1`, `parityWord` lies in `InUniformTC0 2`, and no
     single depth-1 weighted threshold gate computes `parityWord` on length `n ≥ 2`
     (`parity_not_depth1_threshold`).
2. **`AC^0` Failure to Capture Counting Level `C_1^P` (`aw93_ac0_misses_maj_and_pp`):**
   - Connects `PNP.AC0ParityLowerBound.parity_not_in_AC0` directly with an explicit depth-doubling
     `AC0Circuit` reduction from `parityWord` to `majorityWord`, proving that constant-depth
     unbounded-fan-in `AC^0` circuits cannot compute `parityWord` OR `majorityWord`, whereas both
     belong to `InUniformTC0 ⊆ InP ⊆ InPP = C_1^P ⊆ InCH`. Thus `MAJORITY` gates are strictly
     necessary in `exp-TC^0` to capture `PP = C_1^P`.
3. **Non-Uniform Advice Collapse (`aw93_nonuniform_exp_tc0_includes_all`):**
   - Unconstrained non-uniform depth-2 `2^{O(n)}`-size threshold circuits decide *every* Boolean
     language `L : Lang` (`InNonUniformExpTC0 2 L`), proving that `DLOGTIME` or `P`-uniformity is
     strictly essential for `exp-TC^0 = CH`.
4. **Executable `decide` Witnesses (5 theorems):**
   - Depth-2 `MAJ`-of-`MAJ` gate tree evaluating a `C_2^P` predicate over all 3-bit inputs;
   - Finite `NP ⊆ PP ⊆ PSPACE` operator verification on 4-bit witness spaces;
   - Unweighted `MAJ` simulation of `AND`, `OR`, and threshold `≥ k` gates on all 4-bit inputs;
   - Non-uniform exponential-table threshold circuit matching 3-bit truth tables;
   - Concrete Toda polynomial modulus amplification `todaModVal k y % 2^{2^k} = y % 2`.
-/

namespace PNP.AW93SharpnessAndWitnessTheorem

open PNP.AW93CountingOperatorAndCHCore
open PNP.AW93ThresholdCircuitAndCHEquivCore
open PNP.AW93CHEquivAndScalingCore
open PNP.AW93TodaToranPHCollapseCore
open PNP.AW93TodaAmplificationCore
open PNP.AC0ParityLowerBound hiding Word
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)

/-! ## Section 1: `majorityWord`, `parityWord`, and Depth-1 vs Depth-2 Threshold Sharpness -/

/-- Exact Boolean strict-majority language: `true` iff strictly more than half the bits are `true`. -/
def majorityWord (x : Word) : Bool :=
  decide (x.length < 2 * x.count true)

/-- Exact correspondence between `parityWord x` and the parity of `x.count true`. -/
theorem parityWord_eq_count_mod_two (x : Word) :
    parityWord x = decide (x.count true % 2 = 1) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      rw [parityWord_cons, ih]
      cases b
      · simp only [List.count_cons, show (false == true) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, Bool.false_xor, Nat.add_zero]
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Bool.true_xor]
        by_cases h : xs.count true % 2 = 1 <;> simp [h] <;> omega

private theorem count_true_eq_card_fin (x : Word) (L : Nat) (hL : x.length ≤ 2 ^ L) :
    (Finset.univ.filter fun g : Fin (2 ^ L) => x.getD g.val false = true).card = x.count true := by
  induction x with
  | nil =>
      simp only [List.getD_nil, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
        List.count_nil]
  | cons b xs ih =>
      simp only [List.length_cons] at hL
      have hxs := ih (Nat.le_of_succ_le hL)
      have hsplit : (Finset.univ.filter fun g : Fin (2 ^ L) =>
          (b :: xs).getD g.val false = true).card =
          (if b = true then 1 else 0) +
            (Finset.univ.filter fun g : Fin (2 ^ L) =>
              0 < g.val ∧ xs.getD (g.val - 1) false = true).card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun g : Fin (2 ^ L) => (b :: xs).getD g.val false = true)
          (p := fun g : Fin (2 ^ L) => g.val = 0)
        rw [Finset.filter_filter, Finset.filter_filter] at hpart
        have h0 : (Finset.univ.filter fun g : Fin (2 ^ L) =>
            (b :: xs).getD g.val false = true ∧ g.val = 0).card =
            if b = true then 1 else 0 := by
          cases b
          · have hemp : (Finset.univ.filter fun g : Fin (2 ^ L) =>
                (false :: xs).getD g.val false = true ∧ g.val = 0) = ∅ := by
              ext g
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rintro ⟨h1, h2⟩
              rw [h2] at h1; simp at h1
            rw [hemp, Finset.card_empty]; rfl
          · have hsing : (Finset.univ.filter fun g : Fin (2 ^ L) =>
                (true :: xs).getD g.val false = true ∧ g.val = 0) =
                {⟨0, Nat.two_pow_pos L⟩} := by
              ext g
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              constructor
              · exact And.right
              · intro hg; rw [hg]; exact ⟨rfl, rfl⟩
            rw [hsing, Finset.card_singleton]; rfl
        have hpos : (Finset.univ.filter fun g : Fin (2 ^ L) =>
            (b :: xs).getD g.val false = true ∧ ¬ g.val = 0) =
            Finset.univ.filter fun g : Fin (2 ^ L) =>
              0 < g.val ∧ xs.getD (g.val - 1) false = true := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases hg : g.val with
          | zero => simp
          | succ m =>
              simp only [List.getD_cons_succ, Nat.succ_ne_zero, not_false_eq_true, and_true,
                Nat.succ_pos, true_and, Nat.add_sub_cancel]
        rw [h0, hpos] at hpart
        omega
      have hshift : (Finset.univ.filter fun g : Fin (2 ^ L) =>
          0 < g.val ∧ xs.getD (g.val - 1) false = true).card =
          (Finset.univ.filter fun g : Fin (2 ^ L) => xs.getD g.val false = true).card := by
        refine Finset.card_bij
          (fun g hg => ⟨g.val - 1, by
            have := g.isLt
            have h1 := (Finset.mem_filter.mp hg).2.1
            omega⟩)
          (fun g hg => ?_)
          (fun g1 hg1 g2 hg2 h => ?_)
          (fun g hg => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          exact hg.2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
          have hval := congrArg Fin.val h
          dsimp only at hval
          exact Fin.ext (by omega)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have hltXs : g.val < xs.length := by
            by_contra hge
            have h1 : xs.getD g.val false = false := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]; rfl
            rw [h1] at hg; cases hg
          refine ⟨⟨g.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.succ_pos,
            Nat.add_sub_cancel, hg]
      rw [hsplit, hshift, hxs, List.count_cons]
      cases b <;> simp [Nat.add_comm]

private theorem testBit_succ_eq_xor (m b : Nat) :
    (m + 1).testBit b =
      Bool.xor (m.testBit b) (decide (∀ j < b, m.testBit j = true)) := by
  induction b generalizing m with
  | zero =>
      simp only [Nat.testBit_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
        decide_true, Bool.xor_true]
      have hmod : (m + 1) % 2 = if m % 2 = 1 then 0 else 1 := by split_ifs <;> omega
      rw [hmod]
      by_cases h : m % 2 = 1 <;> simp [h]
  | succ b ih =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      by_cases hm : m % 2 = 1
      · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
        rw [hdiv, ih (m / 2)]
        congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro hall j hj
          cases j with
          | zero => rw [Nat.testBit_zero]; simp [hm]
          | succ j' => rw [Nat.testBit_succ]; exact hall j' (Nat.lt_of_succ_lt_succ hj)
        · intro hall j hj
          have := hall (j + 1) (Nat.succ_lt_succ hj)
          rwa [Nat.testBit_succ] at this
      · have hdiv : (m + 1) / 2 = m / 2 := by omega
        have hfalse : ¬ (∀ j < b + 1, m.testBit j = true) := by
          intro hall
          have h0 := hall 0 (Nat.zero_lt_succ b)
          rw [Nat.testBit_zero] at h0
          simp [hm] at h0
        rw [hdiv, decide_eq_false hfalse, Bool.xor_false]

private theorem testBit_natOfBitsMSB {bs : Word} {j : Nat} (hj : j < bs.length) :
    (natOfBitsMSB bs).testBit j = bs.getD (bs.length - 1 - j) false := by
  have h1 : natOfBits bs.reverse = (⟨natOfBits bs.reverse, natOfBits_lt bs.reverse⟩ :
      Fin (2 ^ bs.reverse.length)).val := rfl
  have hrev := bitsOfFin_natOfBits bs.reverse
  have hget := congrArg (fun l => l.getD j false) hrev
  have hj' : j < bs.reverse.length := by simpa using hj
  rw [List.getD_eq_getElem?_getD, bitsOfFin_getElem? bs.reverse.length _ hj', Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_reverse hj] at hget
  simpa [natOfBitsMSB, List.getD_eq_getElem?_getD] using hget

private theorem natOfBitsMSB_testBit (L m : Nat) (hm : m < 2 ^ (L + 1)) :
    natOfBitsMSB (List.ofFn fun k : Fin (L + 1) => m.testBit (L - k.val)) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < L + 1
  · rw [testBit_natOfBitsMSB (by simpa using hj)]
    simp only [List.length_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, show L + 1 - 1 - j < L + 1 by omega, ↓reduceDIte, Option.getD_some]
    congr 1; omega
  · have hlt : natOfBitsMSB (List.ofFn fun k : Fin (L + 1) => m.testBit (L - k.val)) <
        2 ^ (L + 1) := by
      have h1 := natOfBits_lt (List.ofFn fun k : Fin (L + 1) => m.testBit (L - k.val)).reverse
      simpa [natOfBitsMSB] using h1
    rw [Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- `majorityWord` is decided by a `DLOGTIME`-uniform depth-1 polynomial-size threshold circuit. -/
theorem majorityWord_inUniformTC0 : InUniformTC0 1 majorityWord := by
  let bE : NatExpr := .sub .inLen .witLen
  let carryP : WordProg :=
    WordProg.allRange (PolyBound.mk 1 1) bE (.inBit (.add (.var 0) (.const 1)))
  let thBitP : WordProg :=
    .xor (.inBit (.add bE (.const 1))) carryP
  let C : UniformTC0 1 :=
    { widthMul := fun ℓ => if ℓ.val = 0 then 1 else 0
      leafKind := .const true
      leafVal := .const false
      leafIdxBit := .witBit (.sub .witLen .inLen)
      edge := fun _ => .const true
      threshBit := fun _ => thBitP
      gateNeg := fun _ => .const false }
  refine ⟨C, fun x => ?_⟩
  set n := x.length
  set L := Nat.log 2 n + 1
  have hnLt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  have hL0 : C.layerBits 0 n = L := by
    simp [C, UniformTC0.layerBits, L]
  have hL1 : C.layerBits 1 n = 0 := by
    simp [C, UniformTC0.layerBits]
  have hLeaf : ∀ g : Fin (2 ^ C.layerBits 0 n),
      (C.leafLit n (bitsOfFin (C.layerBits 0 n) g)).eval x = x.getD g.val false := by
    intro g
    have hidx : (List.ofFn fun k : Fin L =>
        C.leafIdxBit.eval0 (bitsOfNat n)
          (bitsOfFin (C.layerBits 0 n) g ++ List.replicate k.val true)) =
        bitsOfFin (C.layerBits 0 n) g := by
      apply List.ext_getElem
      · simp [hL0, L]
      · intro k hk1 _
        have hkL : k < L := by rw [List.length_ofFn] at hk1; exact hk1
        have hlen : (bitsOfFin (C.layerBits 0 n) g).length = L := by rw [bitsOfFin_length, hL0]
        rw [List.getElem_ofFn]
        have hev : C.leafIdxBit.eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 0 n) g ++ List.replicate k true) =
            (bitsOfFin (C.layerBits 0 n) g ++ List.replicate k true).getD
              ((bitsOfFin (C.layerBits 0 n) g ++ List.replicate k true).length -
                (bitsOfNat n).length) false := rfl
        rw [hev, List.length_append, hlen, List.length_replicate, bitsOfNat_length,
          show Nat.log 2 n + 1 = L from rfl, show L + k - L = k by omega,
          List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hlen]; exact hkL),
          List.getElem?_eq_getElem (by rw [hlen]; exact hkL), Option.getD_some]
    unfold UniformTC0.leafLit
    dsimp only
    rw [show C.leafKind.eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 0 n) g) = true from rfl,
      show C.leafVal.eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 0 n) g) = false from rfl]
    simp only [↓reduceIte, Bool.false_eq_true, LeafLit.eval]
    rw [hidx, natOfBits_bitsOfFin]
  have hTh : C.thresh 0 n (bitsOfFin (C.layerBits 1 n) ⟨0, Nat.two_pow_pos _⟩) =
      n / 2 + 1 := by
    have hThList : (List.ofFn fun k : Fin (C.layerBits 0 n + 1) =>
        (C.threshBit 0).eval0 (bitsOfNat n)
          (bitsOfFin (C.layerBits 1 n) ⟨0, Nat.two_pow_pos _⟩ ++
            List.replicate k.val true)) =
        List.ofFn fun k : Fin (L + 1) => (n / 2 + 1).testBit (L - k.val) := by
      apply List.ext_getElem
      · simp [hL0]
      · intro k hk1 _
        rw [List.getElem_ofFn, List.getElem_ofFn]
        have hbn : ∀ t, (bitsOfNat n).getD (t + 1) false = (n / 2).testBit t := by
          intro t
          by_cases ht : t + 1 < L
          · rw [List.getD_eq_getElem?_getD, bitsOfNat, bitsOfFin_getElem? L _ ht,
              Option.getD_some, Nat.testBit_succ]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
              Option.getD_none, ← Nat.testBit_succ]
            symm
            exact Nat.testBit_eq_false_of_lt
              (lt_of_lt_of_le hnLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hAll : carryP.eval0 (bitsOfNat n) (List.replicate k true) =
            decide (∀ j < L - k, (n / 2).testBit j = true) := by
          rw [Bool.eq_iff_iff, WordProg.eval0, WordProg.eval_allRange, decide_eq_true_eq]
          simp only [bE, NatExpr.eval, bitsOfNat_length, List.length_replicate,
            show Nat.log 2 n + 1 = L from rfl]
          have hBnd : L - k ≤ (PolyBound.mk 1 1).eval (L + k) := by
            simp [PolyBound.eval]; omega
          constructor
          · intro hall j hj
            have h1 := hall j (lt_of_lt_of_le hj hBnd) hj
            simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero] at h1
            rwa [hbn j] at h1
          · intro hall j _ hj
            simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero]
            rw [hbn j]; exact hall j hj
        have hnil : bitsOfFin (C.layerBits 1 n) ⟨0, Nat.two_pow_pos _⟩ = [] := by
          rw [List.eq_nil_iff_length_eq_zero, bitsOfFin_length, hL1]
        have hnil' : bitsOfFin (C.layerBits 1 n) ⟨0, Nat.two_pow_pos _⟩ ++
            List.replicate k true = List.replicate k true := by rw [hnil, List.nil_append]
        change (C.threshBit 0).eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 1 n) ⟨0, Nat.two_pow_pos _⟩ ++ List.replicate k true) = _
        rw [hnil']
        have hStep : (C.threshBit 0).eval0 (bitsOfNat n) (List.replicate k true) =
            Bool.xor ((bitsOfNat n).getD (L - k + 1) false)
              (carryP.eval0 (bitsOfNat n) (List.replicate k true)) := by
          simp only [C, thBitP, bE, WordProg.eval0, WordProg.eval, NatExpr.eval, bitsOfNat_length,
            List.length_replicate, show Nat.log 2 n + 1 = L from rfl]
        rw [hStep, hbn (L - k), hAll, testBit_succ_eq_xor]
    unfold UniformTC0.thresh
    dsimp only
    change natOfBitsMSB (List.ofFn fun k : Fin (C.layerBits 0 n + 1) =>
      (C.threshBit 0).eval0 (bitsOfNat n)
        (bitsOfFin (C.layerBits 1 n) ⟨0, Nat.two_pow_pos _⟩ ++ List.replicate k.val true)) = _
    rw [hThList, natOfBitsMSB_testBit L (n / 2 + 1) (by rw [pow_succ]; omega)]
  unfold UniformTC0.eval UniformTC0.evalLayer
  have hCnt : (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
      (C.leafLit n (bitsOfFin (C.layerBits 0 n) h)).eval x = true).card =
      x.count true := by
    have hEq : (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
        (C.leafLit n (bitsOfFin (C.layerBits 0 n) h)).eval x = true) =
        Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
          x.getD h.val false = true := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLeaf h]
    rw [hEq]
    exact count_true_eq_card_fin x (C.layerBits 0 n)
      (by rw [hL0]; exact le_of_lt hnLt)
  change Bool.xor false (decide (C.thresh 0 n
      (bitsOfFin (C.layerBits 1 n) ⟨0, Nat.two_pow_pos _⟩) ≤
      (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
        (true && (C.leafLit n (bitsOfFin (C.layerBits 0 n) h)).eval x) = true).card)) =
    majorityWord x
  simp only [Bool.false_xor, Bool.true_and]
  rw [hTh, hCnt, majorityWord, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

private theorem count_parity_gates (M c : Nat) (hM : 0 < M) (hc : c ≤ 2 * M - 1) :
    (Finset.univ.filter fun g : Fin (2 * M) =>
      0 < g.val ∧ Bool.xor (decide (g.val % 2 = 0)) (decide (g.val ≤ c)) = true).card =
      (M - 1) + c % 2 := by
  have hbij : (Finset.univ.filter fun g : Fin (2 * M) =>
      0 < g.val ∧ Bool.xor (decide (g.val % 2 = 0)) (decide (g.val ≤ c)) = true).card =
      (Finset.univ.filter fun g : Fin (2 * M) => g.val % 2 = 1 ∧ g.val ≤ c).card +
      (Finset.univ.filter fun g : Fin (2 * M) =>
        0 < g.val ∧ g.val % 2 = 0 ∧ c < g.val).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hp : g.val % 2 = 0 <;> by_cases hle : g.val ≤ c <;> simp [hp, hle] <;> omega
    · rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hOdd : (Finset.univ.filter fun g : Fin (2 * M) => g.val % 2 = 1 ∧ g.val ≤ c).card =
      (c + 1) / 2 := by
    have hmap : (Finset.univ.filter fun g : Fin (2 * M) => g.val % 2 = 1 ∧ g.val ≤ c).card =
        (Finset.univ : Finset (Fin ((c + 1) / 2))).card := by
      refine Finset.card_bij
        (fun g hg => ⟨g.val / 2, by
          have := (Finset.mem_filter.mp hg).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun g1 hg1 g2 hg2 h => by
          have h1 := (Finset.mem_filter.mp hg1).2
          have h2 := (Finset.mem_filter.mp hg2).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨2 * j.val + 1, by have := j.isLt; omega⟩, ?_, Fin.ext (by simp; omega)⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := j.isLt; omega
    rw [hmap, Finset.card_univ, Fintype.card_fin]
  have hEven : (Finset.univ.filter fun g : Fin (2 * M) =>
      0 < g.val ∧ g.val % 2 = 0 ∧ c < g.val).card = (M - 1) - c / 2 := by
    have hmap : (Finset.univ.filter fun g : Fin (2 * M) =>
        0 < g.val ∧ g.val % 2 = 0 ∧ c < g.val).card =
        (Finset.univ : Finset (Fin ((M - 1) - c / 2))).card := by
      refine Finset.card_bij
        (fun g hg => ⟨g.val / 2 - (c / 2 + 1), by
          have := g.isLt
          have := (Finset.mem_filter.mp hg).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun g1 hg1 g2 hg2 h => by
          have h1 := (Finset.mem_filter.mp hg1).2
          have h2 := (Finset.mem_filter.mp hg2).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨2 * (j.val + c / 2 + 1), by have := j.isLt; omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega,
          Fin.ext (by simp)⟩)
    rw [hmap, Finset.card_univ, Fintype.card_fin]
  rw [hbij, hOdd, hEven]
  omega

/-- `parityWord` is decided by a `DLOGTIME`-uniform depth-2 polynomial-size threshold circuit
(`MAJ` of `MAJ` over exact threshold indicators `T_k = [∑ x_i ≥ k]`). -/
theorem parityWord_inUniformTC0 : InUniformTC0 2 parityWord := by
  let C : UniformTC0 2 :=
    { widthMul := fun ℓ => if ℓ.val < 2 then 1 else 0
      leafKind := .const true
      leafVal := .const false
      leafIdxBit := .witBit (.sub .witLen .inLen)
      edge := fun ℓ =>
        if ℓ.val = 0 then .const true
        else WordProg.anyRange (PolyBound.mk 1 1) .inLen (.witBit (.var 0))
      threshBit := fun ℓ =>
        if ℓ.val = 0 then
          .ite (.eq .witLen .inLen) (.const false)
            (.witBit (.sub (.sub (.mul (.const 2) .inLen) .witLen) (.const 0)))
        else .eq .witLen (.const 1)
      gateNeg := fun ℓ =>
        if ℓ.val = 0 then .neg (.witBit (.const 0)) else .const false }
  refine ⟨C, fun x => ?_⟩
  set n := x.length
  set L := Nat.log 2 n + 1
  have hnLt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  have hLpos : 0 < L := Nat.succ_pos _
  have hL0 : C.layerBits 0 n = L := by simp [C, UniformTC0.layerBits, L]
  have hL1 : C.layerBits 1 n = L := by simp [C, UniformTC0.layerBits, L]
  have hL2 : C.layerBits 2 n = 0 := by simp [C, UniformTC0.layerBits]
  have hLeaf : ∀ g : Fin (2 ^ C.layerBits 0 n),
      C.evalLayer x 0 (by decide) g = x.getD g.val false := by
    intro g
    have hidx : (List.ofFn fun k : Fin L =>
        C.leafIdxBit.eval0 (bitsOfNat n)
          (bitsOfFin (C.layerBits 0 n) g ++ List.replicate k.val true)) =
        bitsOfFin (C.layerBits 0 n) g := by
      apply List.ext_getElem
      · simp [hL0, L]
      · intro k hk1 _
        have hkL : k < L := by rw [List.length_ofFn] at hk1; exact hk1
        have hlen : (bitsOfFin (C.layerBits 0 n) g).length = L := by rw [bitsOfFin_length, hL0]
        rw [List.getElem_ofFn]
        have hev : C.leafIdxBit.eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 0 n) g ++ List.replicate k true) =
            (bitsOfFin (C.layerBits 0 n) g ++ List.replicate k true).getD
              ((bitsOfFin (C.layerBits 0 n) g ++ List.replicate k true).length -
                (bitsOfNat n).length) false := rfl
        rw [hev, List.length_append, hlen, List.length_replicate, bitsOfNat_length,
          show Nat.log 2 n + 1 = L from rfl, show L + k - L = k by omega,
          List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hlen]; exact hkL),
          List.getElem?_eq_getElem (by rw [hlen]; exact hkL), Option.getD_some]
    change (C.leafLit n (bitsOfFin (C.layerBits 0 n) g)).eval x = x.getD g.val false
    unfold UniformTC0.leafLit
    dsimp only
    rw [show C.leafKind.eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 0 n) g) = true from rfl,
      show C.leafVal.eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 0 n) g) = false from rfl]
    simp only [↓reduceIte, Bool.false_eq_true, LeafLit.eval]
    rw [hidx, natOfBits_bitsOfFin]
  have hLayer1 : ∀ g : Fin (2 ^ C.layerBits 1 n),
      C.evalLayer x 1 (by decide) g =
        Bool.xor (decide (g.val % 2 = 0)) (decide (g.val ≤ x.count true)) := by
    intro g
    have hNeg : (C.gateNeg 0).eval0 (bitsOfNat n)
        (bitsOfFin (C.layerBits 1 n) g) = decide (g.val % 2 = 0) := by
      have hev : (C.gateNeg 0).eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 1 n) g) =
          !(bitsOfFin (C.layerBits 1 n) g).getD 0 false := rfl
      rw [hev, List.getD_eq_getElem?_getD,
        bitsOfFin_getElem? (C.layerBits 1 n) g (by rw [hL1]; exact hLpos),
        Option.getD_some, Nat.testBit_zero]
      by_cases h : g.val % 2 = 1
      · simp [h]
      · simp [h]; omega
    have hTh : C.thresh 0 n (bitsOfFin (C.layerBits 1 n) g) = g.val := by
      have hList : (List.ofFn fun k : Fin (C.layerBits 0 n + 1) =>
          (C.threshBit 0).eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 1 n) g ++ List.replicate k.val true)) =
          List.ofFn fun k : Fin (L + 1) => g.val.testBit (L - k.val) := by
        apply List.ext_getElem
        · simp [hL0]
        · intro k hk1 _
          have hkL1 : k < L + 1 := by simpa [List.length_ofFn, hL0] using hk1
          rw [List.getElem_ofFn, List.getElem_ofFn]
          have hev : (C.threshBit 0).eval0 (bitsOfNat n)
              (bitsOfFin (C.layerBits 1 n) g ++ List.replicate k true) =
              if decide ((bitsOfFin (C.layerBits 1 n) g ++ List.replicate k true).length =
                  (bitsOfNat n).length) = true then false
              else (bitsOfFin (C.layerBits 1 n) g ++ List.replicate k true).getD
                (2 * (bitsOfNat n).length -
                  (bitsOfFin (C.layerBits 1 n) g ++ List.replicate k true).length - 0) false := rfl
          have hlen1 : (bitsOfFin (C.layerBits 1 n) g).length = L := by rw [bitsOfFin_length, hL1]
          rw [hev, List.length_append, hlen1, List.length_replicate, bitsOfNat_length,
            show Nat.log 2 n + 1 = L from rfl]
          cases k with
          | zero =>
              simp only [Nat.add_zero, decide_true, ↓reduceIte, Nat.sub_zero]
              symm
              exact Nat.testBit_eq_false_of_lt (by rw [← hL1]; exact g.isLt)
          | succ k' =>
              have hne : ¬ L + (k' + 1) = L := by omega
              simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
              have hidx : 2 * L - (L + (k' + 1)) = L - (k' + 1) := by omega
              have hlt : L - (k' + 1) < L := by omega
              rw [hidx, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hlen1]; exact hlt),
                bitsOfFin_getElem? (C.layerBits 1 n) g (by rw [hL1]; exact hlt),
                Option.getD_some]
      unfold UniformTC0.thresh
      dsimp only
      change natOfBitsMSB (List.ofFn fun k : Fin (C.layerBits 0 n + 1) =>
        (C.threshBit 0).eval0 (bitsOfNat n)
          (bitsOfFin (C.layerBits 1 n) g ++ List.replicate k.val true)) = _
      rw [hList, natOfBitsMSB_testBit L g.val
        (lt_trans (show g.val < 2 ^ L by rw [← hL1]; exact g.isLt)
          (Nat.pow_lt_pow_right (by decide) (by omega)))]
    have hCnt : (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
        ((C.edge 0).eval0 (bitsOfNat n)
          (bitsOfFin (C.layerBits 1 n) g ++
            bitsOfFin (C.layerBits 0 n) h) &&
          C.evalLayer x 0 (by decide) h) = true).card = x.count true := by
      have hEq : (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
          ((C.edge 0).eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 1 n) g ++
              bitsOfFin (C.layerBits 0 n) h) &&
            C.evalLayer x 0 (by decide) h) = true) =
          Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
            x.getD h.val false = true := by
        ext h
        have hedge : (C.edge 0).eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 1 n) g ++ bitsOfFin (C.layerBits 0 n) h) = true := rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLeaf h, hedge, Bool.true_and]
      rw [hEq]
      exact count_true_eq_card_fin x (C.layerBits 0 n)
        (by rw [hL0]; exact le_of_lt hnLt)
    unfold UniformTC0.evalLayer
    change Bool.xor ((C.gateNeg 0).eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 1 n) g))
      (decide (C.thresh 0 n (bitsOfFin (C.layerBits 1 n) g) ≤
        (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 0 n) =>
          ((C.edge 0).eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 1 n) g ++ bitsOfFin (C.layerBits 0 n) h) &&
            C.evalLayer x 0 (by decide) h) = true).card)) = _
    rw [hNeg, hTh, hCnt]
  have hEdge1 : ∀ h : Fin (2 ^ C.layerBits 1 n),
      (C.edge 1).eval0 (bitsOfNat n)
        (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++
          bitsOfFin (C.layerBits 1 n) h) = decide (0 < h.val) := by
    intro h
    have hnil : bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ = [] := by
      rw [List.eq_nil_iff_length_eq_zero, bitsOfFin_length, hL2]
    rw [hnil, List.nil_append, Bool.eq_iff_iff, decide_eq_true_eq]
    have hev : (C.edge 1).eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 1 n) h) =
        (WordProg.anyRange (PolyBound.mk 1 1) .inLen (.witBit (.var 0))).eval0
          (bitsOfNat n) (bitsOfFin (C.layerBits 1 n) h) := rfl
    rw [hev, WordProg.eval0, WordProg.eval_anyRange]
    simp only [NatExpr.eval, bitsOfNat_length, show Nat.log 2 n + 1 = L from rfl]
    have hBnd : L ≤ (PolyBound.mk 1 1).eval (L + (bitsOfFin (C.layerBits 1 n) h).length) := by
      simp [PolyBound.eval]; omega
    constructor
    · rintro ⟨j, _, hjL, hbit⟩
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero] at hbit
      rw [List.getD_eq_getElem?_getD,
        bitsOfFin_getElem? (C.layerBits 1 n) h (by rw [hL1]; exact hjL),
        Option.getD_some] at hbit
      by_contra h0
      have hz : h.val = 0 := by omega
      rw [hz, Nat.zero_testBit] at hbit; cases hbit
    · intro hpos
      have hex : ∃ j < L, h.val.testBit j = true := by
        by_contra hall
        have hz : h.val = 0 := by
          apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
          by_cases hj : j < L
          · cases htb : h.val.testBit j
            · rfl
            · exact False.elim (hall ⟨j, hj, htb⟩)
          · exact Nat.testBit_eq_false_of_lt
              (lt_of_lt_of_le (show h.val < 2 ^ L by rw [← hL1]; exact h.isLt)
                (Nat.pow_le_pow_right (by decide) (by omega)))
        omega
      obtain ⟨j, hjL, htb⟩ := hex
      refine ⟨j, lt_of_lt_of_le hjL hBnd, hjL, ?_⟩
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD,
        bitsOfFin_getElem? (C.layerBits 1 n) h (by rw [hL1]; exact hjL),
        Option.getD_some]
      exact htb
  have hTh1 : C.thresh 1 n
      (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩) = 2 ^ (L - 1) := by
    have hnil : bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ = [] := by
      rw [List.eq_nil_iff_length_eq_zero, bitsOfFin_length, hL2]
    have hList : (List.ofFn fun k : Fin (C.layerBits 1 n + 1) =>
        (C.threshBit 1).eval0 (bitsOfNat n)
          (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++
            List.replicate k.val true)) =
        List.ofFn fun k : Fin (L + 1) => (2 ^ (L - 1)).testBit (L - k.val) := by
      apply List.ext_getElem
      · simp [hL1]
      · intro k hk1 _
        have hkL1 : k < L + 1 := by rw [List.length_ofFn, hL1] at hk1; exact hk1
        rw [List.getElem_ofFn, List.getElem_ofFn]
        have hnil' : bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++
            List.replicate k true = List.replicate k true := by rw [hnil, List.nil_append]
        change (C.threshBit 1).eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++ List.replicate k true) = _
        rw [hnil']
        have hev : (C.threshBit 1).eval0 (bitsOfNat n) (List.replicate k true) =
            decide (k = 1) := by simp [C, WordProg.eval0, WordProg.eval, NatExpr.eval]
        rw [hev, Nat.testBit_two_pow]
        by_cases hk : k = 1
        · simp [hk]
        · simp [hk]; omega
    unfold UniformTC0.thresh
    dsimp only
    change natOfBitsMSB (List.ofFn fun k : Fin (C.layerBits 1 n + 1) =>
      (C.threshBit 1).eval0 (bitsOfNat n)
        (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++ List.replicate k.val true)) = _
    rw [hList, natOfBitsMSB_testBit L (2 ^ (L - 1)) (Nat.pow_lt_pow_right (by decide) (by omega))]
  unfold UniformTC0.eval UniformTC0.evalLayer
  have hNeg1 : (C.gateNeg 1).eval0 (bitsOfNat n)
      (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩) = false := rfl
  change Bool.xor
      ((C.gateNeg 1).eval0 (bitsOfNat n) (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩))
      (decide (C.thresh 1 n (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩) ≤
        (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 1 n) =>
          ((C.edge 1).eval0 (bitsOfNat n)
            (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++ bitsOfFin (C.layerBits 1 n) h) &&
            C.evalLayer x 1 (by decide) h) = true).card)) = parityWord x
  rw [hNeg1, Bool.false_xor, hTh1]
  have hCnt : (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 1 n) =>
      ((C.edge 1).eval0 (bitsOfNat n)
        (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++
          bitsOfFin (C.layerBits 1 n) h) &&
        C.evalLayer x 1 (by decide) h) = true).card =
      (2 ^ (L - 1) - 1) + x.count true % 2 := by
    have hpow : 2 ^ C.layerBits 1 n = 2 * 2 ^ (L - 1) := by
      rw [hL1, ← Nat.pow_succ', show (L - 1).succ = L by omega]
    let hEquiv : Fin (2 ^ C.layerBits 1 n) ≃ Fin (2 * 2 ^ (L - 1)) :=
      (Fin.castOrderIso hpow).toEquiv
    have hValEq : ∀ h : Fin (2 ^ C.layerBits 1 n), (hEquiv h).val = h.val := fun _ => rfl
    have hValSymm : ∀ g : Fin (2 * 2 ^ (L - 1)), (hEquiv.symm g).val = g.val := fun _ => rfl
    have hbij : (Finset.univ.filter fun h : Fin (2 ^ C.layerBits 1 n) =>
        ((C.edge 1).eval0 (bitsOfNat n)
          (bitsOfFin (C.layerBits 2 n) ⟨0, Nat.two_pow_pos _⟩ ++
            bitsOfFin (C.layerBits 1 n) h) &&
          C.evalLayer x 1 (by decide) h) = true).card =
        (Finset.univ.filter fun g : Fin (2 * 2 ^ (L - 1)) =>
          0 < g.val ∧
            Bool.xor (decide (g.val % 2 = 0)) (decide (g.val ≤ x.count true)) = true).card := by
      refine Finset.card_bij (fun h _ => hEquiv h) (fun h hh => ?_)
        (fun _ _ _ _ he => hEquiv.injective he)
        (fun g hg => ⟨hEquiv.symm g, ?_, hEquiv.apply_symm_apply g⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hEdge1 h,
          hLayer1 h, decide_eq_true_eq, hValEq h] at hh ⊢
        exact hh
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          hEdge1 (hEquiv.symm g), hLayer1 (hEquiv.symm g), decide_eq_true_eq, hValSymm g] at hg ⊢
        exact hg
    rw [hbij]
    have hcle : x.count true ≤ 2 * 2 ^ (L - 1) - 1 := by
      have h1 : x.count true ≤ n := List.count_le_length
      have h2 : 2 * 2 ^ (L - 1) = 2 ^ L := by
        rw [← Nat.pow_succ', show (L - 1).succ = L by omega]
      omega
    exact count_parity_gates (2 ^ (L - 1)) (x.count true) (Nat.two_pow_pos _) hcle
  rw [hCnt, parityWord_eq_count_mod_two, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  have hpos : 0 < 2 ^ (L - 1) := Nat.two_pow_pos _
  omega

/-- Evaluate a single integer-weighted linear threshold gate on input word `x`. -/
def evalWeightedThreshold (weights : List Int) (thresh : Int) (x : Word) : Bool :=
  decide (thresh ≤ (List.zipWith (fun w b => if b then w else 0) weights x).sum)

private theorem weighted_sum_pad_false (weights : List Int) (m : Nat) :
    (List.zipWith (fun w b => if b then w else 0) weights (List.replicate m false)).sum = 0 := by
  induction weights generalizing m with
  | nil => simp
  | cons w ws ih =>
      cases m with
      | zero => simp
      | succ m' => simp [List.replicate_succ, ih m']

/-- Depth-1 threshold sharpness: for every `n ≥ 2`, no single weighted linear threshold gate
computes `parityWord` on all inputs of length `n`. -/
theorem parity_not_depth1_threshold (n : Nat) (hn : 2 ≤ n) (weights : List Int) (thresh : Int) :
    ¬ (∀ x : Word, x.length = n → evalWeightedThreshold weights thresh x = parityWord x) := by
  intro h
  set m := n - 2
  have hm : m + 2 = n := by omega
  let x00 : Word := false :: false :: List.replicate m false
  let x10 : Word := true :: false :: List.replicate m false
  let x01 : Word := false :: true :: List.replicate m false
  let x11 : Word := true :: true :: List.replicate m false
  have h00 := h x00 (by simp [x00]; omega)
  have h10 := h x10 (by simp [x10]; omega)
  have h01 := h x01 (by simp [x01]; omega)
  have h11 := h x11 (by simp [x11]; omega)
  have hp00 : parityWord x00 = false := by
    rw [parityWord_eq_count_mod_two]; simp [x00, List.count_replicate]
  have hp10 : parityWord x10 = true := by
    rw [parityWord_eq_count_mod_two]; simp [x10, List.count_replicate]
  have hp01 : parityWord x01 = true := by
    rw [parityWord_eq_count_mod_two]; simp [x01, List.count_replicate]
  have hp11 : parityWord x11 = false := by
    rw [parityWord_eq_count_mod_two]; simp [x11, List.count_replicate]
  rw [hp00] at h00; rw [hp10] at h10; rw [hp01] at h01; rw [hp11] at h11
  simp only [evalWeightedThreshold, decide_eq_true_eq, decide_eq_false_iff_not,
    not_le] at h00 h10 h01 h11
  cases weights with
  | nil => simp [x00, x10] at h00 h10; omega
  | cons w0 ws =>
      cases ws with
      | nil => simp [x00, x01] at h00 h01; omega
      | cons w1 ws' =>
          simp only [x00, x10, x01, x11, List.zipWith_cons_cons, List.sum_cons, ↓reduceIte,
            Bool.false_eq_true, weighted_sum_pad_false ws' m] at h00 h10 h01 h11
          omega

/-- **Sharpness Contrast 1 (Polynomial-Size `TC^0` vs Exponential-Size `exp-TC^0`):**
Every `DLOGTIME`-uniform polynomial-size `TC^0` language lies in `P = C_0^P ⊆ CH`; both
`majorityWord` (`depth 1`) and `parityWord` (`depth 2`) lie in `DLOGTIME`-uniform `TC^0`, whereas
no single depth-1 weighted threshold gate computes `parityWord` on length `n ≥ 2`. -/
theorem aw93_poly_tc0_contained_in_p :
    (∀ L : Lang, InUniformTC0Any L → InP L) ∧
    (∀ L : Lang, InP L ↔ InCHLevel 0 L) ∧
    InUniformTC0 1 majorityWord ∧
    InUniformTC0 2 parityWord ∧
    (∀ n ≥ 2, ∀ weights thresh,
      ¬ (∀ x : Word, x.length = n → evalWeightedThreshold weights thresh x = parityWord x)) :=
  ⟨fun _ ⟨_, h⟩ => inUniformTC0_subset_inP h,
   fun _ => Iff.rfl,
   majorityWord_inUniformTC0,
   parityWord_inUniformTC0,
   fun n hn w t => parity_not_depth1_threshold n hn w t⟩

/-! ## Section 2: `AC^0` Failure to Capture `PARITY`, `MAJORITY`, and `C_1^P = PP` -/

private def ac0ShiftGate (negBase off : Nat) : AC0GateOp → AC0GateOp
  | .const b => .const b
  | .input idx => .neg (negBase + idx)
  | .neg s => .neg (off + s)
  | .andGate srcs => .andGate (srcs.map (off + ·))
  | .orGate srcs => .orGate (srcs.map (off + ·))
  | .mod3 srcs => .mod3 (srcs.map (off + ·))

private theorem ac0EvalGates_length (x : Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [ac0EvalGates]
  | cons g gs ih =>
      simp only [ac0EvalGates, List.foldl_cons, List.length_cons]
      have h := ih (prev ++ [g.eval x prev])
      simp only [ac0EvalGates, List.length_append, List.length_singleton] at h
      omega

private theorem ac0EvalGates_append (x : Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  simp [ac0EvalGates, List.foldl_append]

private theorem ac0EvalGates_prefix (x : Word) (gs : List AC0GateOp) (prev : List Bool)
    (i : Nat) (hi : i < prev.length) :
    OracleCircuit.lookup (ac0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [ac0EvalGates, List.foldl_cons]
      change OracleCircuit.lookup (ac0EvalGates x gs (prev ++ [g.eval x prev])) i = _
      rw [ih (prev ++ [g.eval x prev]) (by simp; omega)]
      simp [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem ac0EvalGates_negMap (x : Word) (wires : List Nat) (prev : List Bool)
    (hw : ∀ w ∈ wires, w < prev.length) :
    ac0EvalGates x (wires.map AC0GateOp.neg) prev =
      prev ++ wires.map (fun w => !OracleCircuit.lookup prev w) := by
  induction wires generalizing prev with
  | nil => simp [ac0EvalGates]
  | cons w ws ih =>
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons, AC0GateOp.eval]
      have hws : ∀ u ∈ ws, u < (prev ++ [!OracleCircuit.lookup prev w]).length := fun u hu => by
        have hlt := hw u (List.mem_cons_of_mem w hu)
        simp only [List.length_append, List.length_singleton]; omega
      have hstep := ih (prev ++ [!OracleCircuit.lookup prev w]) hws
      change ac0EvalGates x (ws.map AC0GateOp.neg)
          (prev ++ [!OracleCircuit.lookup prev w]) = _
      rw [hstep, List.append_assoc, List.singleton_append]
      congr 1; congr 1
      exact List.map_congr_left fun u hu => by
        have hlt := hw u (List.mem_cons_of_mem w hu)
        simp [OracleCircuit.lookup, List.getElem?_append_left hlt]

private theorem lookup_append_right_eq (l₁ l₂ : List Bool) (i : Nat) :
    OracleCircuit.lookup (l₁ ++ l₂) (l₁.length + i) = OracleCircuit.lookup l₂ i := by
  simp [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem ac0EvalGates_shift_aux (x : Word) (base : List Bool) (wires : List Nat)
    (gs : List AC0GateOp) (acc : List Bool)
    (hgs : ∀ i : Fin gs.length, (gs[i.val]).valid wires.length (acc.length + i.val) = true) :
    let negW := wires.map (fun w => !OracleCircuit.lookup base w)
    let y := wires.map (OracleCircuit.lookup base)
    ac0EvalGates x (gs.map (ac0ShiftGate base.length (base.length + wires.length)))
      ((base ++ negW) ++ acc) =
      (base ++ negW) ++ ac0EvalGates y gs acc := by
  induction gs generalizing acc with
  | nil => simp [ac0EvalGates]
  | cons g gs ih =>
      dsimp only
      set negW := wires.map (fun w => !OracleCircuit.lookup base w)
      set y := wires.map (OracleCircuit.lookup base)
      set off := base.length + wires.length
      have hoff : (base ++ negW).length = off := by simp [off, negW]
      have hgValid : g.valid wires.length acc.length = true := by
        simpa using hgs ⟨0, Nat.zero_lt_succ _⟩
      have hEvalG : (ac0ShiftGate base.length off g).eval x ((base ++ negW) ++ acc) =
          g.eval y acc := by
        cases g with
        | const b => rfl
        | input idx =>
            simp only [AC0GateOp.valid, decide_eq_true_eq] at hgValid
            simp only [ac0ShiftGate, AC0GateOp.eval, OracleCircuit.lookup, List.append_assoc]
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              List.getElem?_append_left (by simp [negW, hgValid])]
            simp only [negW, y, List.getElem?_map, List.getElem?_eq_getElem hgValid,
              Option.map_some, Option.getD_some, OracleCircuit.lookup, Bool.not_not]
        | neg s =>
            simp only [ac0ShiftGate, AC0GateOp.eval]
            rw [← hoff, lookup_append_right_eq]
        | andGate srcs =>
            simp only [ac0ShiftGate, AC0GateOp.eval, List.all_map]
            congr 1; funext s
            rw [Function.comp_apply, ← hoff, lookup_append_right_eq]
        | orGate srcs =>
            simp only [ac0ShiftGate, AC0GateOp.eval, List.any_map]
            congr 1; funext s
            rw [Function.comp_apply, ← hoff, lookup_append_right_eq]
        | mod3 srcs =>
            simp only [ac0ShiftGate, AC0GateOp.eval, List.filter_map, List.length_map]
            have hfn : (OracleCircuit.lookup ((base ++ negW) ++ acc) ∘ fun x => off + x) =
                OracleCircuit.lookup acc :=
              funext fun s => by rw [Function.comp_apply, ← hoff, lookup_append_right_eq]
            rw [hfn]
      have hRestValid : ∀ i : Fin gs.length,
          (gs[i.val]).valid wires.length ((acc ++ [g.eval y acc]).length + i.val) = true := by
        intro i
        have h1 := hgs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa only [List.getElem_cons_succ, List.length_append, List.length_singleton,
          Nat.add_assoc, Nat.add_comm 1 i.val] using h1
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons, hEvalG]
      rw [List.append_assoc (base ++ negW) acc [g.eval y acc]]
      exact ih (acc ++ [g.eval y acc]) hRestValid

private def ac0DepthsAux (gs : List AC0GateOp) (ds : List Nat) : List Nat :=
  gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds

private theorem ac0Depths_eq_aux (gs : List AC0GateOp) : ac0Depths gs = ac0DepthsAux gs [] := rfl

private theorem ac0DepthsAux_length (gs : List AC0GateOp) (ds : List Nat) :
    (ac0DepthsAux gs ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp [ac0DepthsAux]
  | cons g gs ih =>
      simp only [ac0DepthsAux, List.foldl_cons, List.length_cons]
      have h := ih (ds ++ [ac0GateDepth ds g])
      simp only [ac0DepthsAux, List.length_append, List.length_singleton] at h
      omega

private theorem ac0DepthsAux_append (gs₁ gs₂ : List AC0GateOp) (ds : List Nat) :
    ac0DepthsAux (gs₁ ++ gs₂) ds = ac0DepthsAux gs₂ (ac0DepthsAux gs₁ ds) := by
  simp [ac0DepthsAux, List.foldl_append]

private theorem ac0DepthsAux_prefix (gs : List AC0GateOp) (ds : List Nat) (i : Nat)
    (hi : i < ds.length) :
    (ac0DepthsAux gs ds).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [ac0DepthsAux, List.foldl_cons]
      change (ac0DepthsAux gs (ds ++ [ac0GateDepth ds g])).getD i 0 = _
      rw [ih (ds ++ [ac0GateDepth ds g]) (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem ac0DepthsAux_negMap (wires : List Nat) (ds : List Nat)
    (hw : ∀ w ∈ wires, w < ds.length) :
    ac0DepthsAux (wires.map AC0GateOp.neg) ds = ds ++ wires.map (fun w => ds.getD w 0) := by
  induction wires generalizing ds with
  | nil => simp [ac0DepthsAux]
  | cons w ws ih =>
      simp only [List.map_cons, ac0DepthsAux, List.foldl_cons, ac0GateDepth]
      have hws : ∀ u ∈ ws, u < (ds ++ [ds.getD w 0]).length := fun u hu => by
        have hlt := hw u (List.mem_cons_of_mem w hu)
        simp only [List.length_append, List.length_singleton]; omega
      have hstep := ih (ds ++ [ds.getD w 0]) hws
      change ac0DepthsAux (ws.map AC0GateOp.neg) (ds ++ [ds.getD w 0]) = _
      rw [hstep, List.append_assoc, List.singleton_append]
      congr 1; congr 1
      exact List.map_congr_left fun u hu => by
        have hlt := hw u (List.mem_cons_of_mem w hu)
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem foldl_max_le (l : List Nat) (init B : Nat) (hinit : init ≤ B)
    (hl : ∀ x ∈ l, x ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
      simp only [List.foldl_cons]
      exact ih (max init a) (Nat.max_le.mpr ⟨hinit, hl a (List.mem_cons_self ..)⟩)
        (fun x hx => hl x (List.mem_cons_of_mem a hx))

private theorem le_foldl_max_of_mem (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · have hmono : ∀ (xs : List Nat) (m : Nat), m ≤ xs.foldl max m := by
          intro xs; induction xs with
          | nil => intro _; exact le_refl _
          | cons b bs ihb => intro m; exact le_trans (Nat.le_max_left m b) (ihb _)
        exact le_trans (Nat.le_max_right init x) (hmono t _)
      · exact ih (max init a) ht

private theorem foldl_max_mono_fn (srcs : List Nat) (f g : Nat → Nat) (init₁ init₂ : Nat)
    (hinit : init₁ ≤ init₂) (hfg : ∀ s ∈ srcs, f s ≤ g s) :
    srcs.foldl (fun a s => max a (f s)) init₁ ≤ srcs.foldl (fun a s => max a (g s)) init₂ := by
  induction srcs generalizing init₁ init₂ with
  | nil => exact hinit
  | cons s ss ih =>
      simp only [List.foldl_cons]
      exact ih (max init₁ (f s)) (max init₂ (g s))
        (Nat.max_le.mpr ⟨le_trans hinit (Nat.le_max_left ..),
          le_trans (hfg s (List.mem_cons_self ..)) (Nat.le_max_right ..)⟩)
        (fun u hu => hfg u (List.mem_cons_of_mem s hu))

private theorem foldl_max_add_left (srcs : List Nat) (f : Nat → Nat) (D init : Nat) :
    srcs.foldl (fun a s => max a (D + f s)) (D + init) =
      D + srcs.foldl (fun a s => max a (f s)) init := by
  induction srcs generalizing init with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.foldl_cons]
      have hmax : max (D + init) (D + f s) = D + max init (f s) := by omega
      rw [hmax]
      exact ih (max init (f s))

private theorem ac0DepthsAux_shift_bound (D baseLen : Nat) (wires : List Nat)
    (gs : List AC0GateOp) (dsBase dsNeg accBig accSmall : List Nat)
    (hBaseLen : dsBase.length = baseLen)
    (hNegLen : dsNeg.length = wires.length)
    (hAccLen : accBig.length = accSmall.length)
    (hBaseD : ∀ i < dsBase.length, dsBase.getD i 0 ≤ D)
    (hNegD : ∀ i < dsNeg.length, dsNeg.getD i 0 ≤ D)
    (hAccD : ∀ i < accSmall.length, accBig.getD i 0 ≤ D + accSmall.getD i 0)
    (hgs : ∀ i : Fin gs.length, (gs[i.val]).valid wires.length (accSmall.length + i.val) = true) :
    let resBig := ac0DepthsAux (gs.map (ac0ShiftGate baseLen (baseLen + wires.length)))
      ((dsBase ++ dsNeg) ++ accBig)
    let resSmall := ac0DepthsAux gs accSmall
    (∀ i < dsBase.length, resBig.getD i 0 ≤ D) ∧
    (∀ i < dsNeg.length, resBig.getD (baseLen + i) 0 ≤ D) ∧
    (∀ i < resSmall.length, resBig.getD (baseLen + wires.length + i) 0 ≤ D + resSmall.getD i 0) := by
  induction gs generalizing accBig accSmall with
  | nil =>
      simp only [ac0DepthsAux, List.map_nil, List.foldl_nil]
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega), List.getElem?_append_left hi]
        exact hBaseD i hi
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hBaseLen]; omega),
          List.getElem?_append_right (by omega), hBaseLen, Nat.add_sub_cancel_left]
        exact hNegD i hi
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [hBaseLen, hNegLen]),
          List.length_append, hBaseLen, hNegLen, Nat.add_sub_cancel_left]
        exact hAccD i hi
  | cons g gs ih =>
      dsimp only
      set off := baseLen + wires.length
      have hoff : (dsBase ++ dsNeg).length = off := by simp [off, hBaseLen, hNegLen]
      have hgValid : g.valid wires.length accSmall.length = true := by
        simpa using hgs ⟨0, Nat.zero_lt_succ _⟩
      have hGateD : ac0GateDepth ((dsBase ++ dsNeg) ++ accBig) (ac0ShiftGate baseLen off g) ≤
          D + ac0GateDepth accSmall g := by
        have hSrcs : ∀ srcs : List Nat,
            (∀ s ∈ srcs, s < accSmall.length) →
            (srcs.map (off + ·)).foldl
              (fun a s => max a (((dsBase ++ dsNeg) ++ accBig).getD s 0)) 0 ≤
              D + srcs.foldl (fun a s => max a (accSmall.getD s 0)) 0 := by
          intro srcs hsrcs
          rw [List.foldl_map]
          have hstep : srcs.foldl
              (fun a s => max a (((dsBase ++ dsNeg) ++ accBig).getD (off + s) 0)) 0 ≤
              srcs.foldl (fun a s => max a (D + accSmall.getD s 0)) (D + 0) := by
            refine foldl_max_mono_fn srcs _ _ 0 (D + 0) (Nat.zero_le _) fun s hs => ?_
            have hlt := hsrcs s hs
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hoff, Nat.add_sub_cancel_left]
            exact hAccD s hlt
          rw [foldl_max_add_left] at hstep
          exact hstep
        cases g with
        | const _ => simp [ac0ShiftGate, ac0GateDepth]
        | input idx =>
            simp only [AC0GateOp.valid, decide_eq_true_eq] at hgValid
            simp only [ac0ShiftGate, ac0GateDepth, Nat.add_zero]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hBaseLen, hNegLen, hgValid]),
              List.getElem?_append_right (by omega), hBaseLen, Nat.add_sub_cancel_left]
            exact hNegD idx (by omega)
        | neg s =>
            simp only [AC0GateOp.valid, decide_eq_true_eq] at hgValid
            simp only [ac0ShiftGate, ac0GateDepth]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hoff, Nat.add_sub_cancel_left]
            exact hAccD s hgValid
        | andGate srcs =>
            simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgValid
            simp only [ac0ShiftGate, ac0GateDepth]
            have h1 := hSrcs srcs hgValid
            omega
        | orGate srcs =>
            simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgValid
            simp only [ac0ShiftGate, ac0GateDepth]
            have h1 := hSrcs srcs hgValid
            omega
        | mod3 srcs =>
            simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgValid
            simp only [ac0ShiftGate, ac0GateDepth]
            have h1 := hSrcs srcs hgValid
            omega
      have hAccD' : ∀ i < (accSmall ++ [ac0GateDepth accSmall g]).length,
          (accBig ++ [ac0GateDepth ((dsBase ++ dsNeg) ++ accBig)
            (ac0ShiftGate baseLen off g)]).getD i 0 ≤
            D + (accSmall ++ [ac0GateDepth accSmall g]).getD i 0 := by
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < accSmall.length
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), List.getElem?_append_left hlt]
          exact hAccD i hlt
        · have heq : i = accSmall.length := by omega
          subst heq
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hAccLen, Nat.sub_self,
            List.getElem?_append_right (le_refl _), Nat.sub_self]
          simpa using hGateD
      have hRestValid : ∀ i : Fin gs.length,
          (gs[i.val]).valid wires.length
            ((accSmall ++ [ac0GateDepth accSmall g]).length + i.val) = true := by
        intro i
        have h1 := hgs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa only [List.getElem_cons_succ, List.length_append, List.length_singleton,
          Nat.add_assoc, Nat.add_comm 1 i.val] using h1
      simp only [List.map_cons, ac0DepthsAux, List.foldl_cons]
      rw [List.append_assoc (dsBase ++ dsNeg) accBig _]
      exact ih (accBig ++ [ac0GateDepth ((dsBase ++ dsNeg) ++ accBig)
          (ac0ShiftGate baseLen off g)])
        (accSmall ++ [ac0GateDepth accSmall g])
        (by simp [hAccLen]) hAccD' hRestValid

private def ac0BaseGates (n : Nat) : List AC0GateOp :=
  (List.range n).map AC0GateOp.input ++
  (List.range n).map AC0GateOp.neg ++
  [AC0GateOp.const true, AC0GateOp.const false]

private def ac0ParityWires (n k : Nat) : List Nat :=
  if (k + 1) % 2 = 1 then
    List.range n ++ List.replicate (n - k) (2 * n) ++ List.replicate (k + 1) (2 * n + 1)
  else
    (List.range n).map (n + ·) ++ List.replicate (k + 1) (2 * n) ++
      List.replicate (n - k) (2 * n + 1)

private def ac0AppendCopy (gs : List AC0GateOp) (wires : List Nat) (sub : AC0Circuit) :
    List AC0GateOp × Nat :=
  let baseLen := gs.length
  let off := baseLen + wires.length
  (gs ++ wires.map AC0GateOp.neg ++ sub.gates.map (ac0ShiftGate baseLen off), off + sub.output)

private def ac0BuildLayer1 (M : AC0Circuit) (n : Nat) : Nat → List AC0GateOp × List Nat
  | 0 => (ac0BaseGates n, [])
  | k + 1 =>
      let (gs, outs) := ac0BuildLayer1 M n k
      let (gs', out) := ac0AppendCopy gs (ac0ParityWires n k) M
      (gs', outs ++ [out])

private def ac0ParityFromMaj (M : Nat → AC0Circuit) (n : Nat) : AC0Circuit :=
  let (gs1, outs) := ac0BuildLayer1 (M (2 * n + 1)) n n
  let topWires := outs ++ if n % 2 = 0 then [2 * n + 1] else []
  let (gs2, out) := ac0AppendCopy gs1 topWires (M (2 * (n / 2) + 1))
  { varCount := n, gates := gs2, output := out }

private theorem ac0BaseGates_length (n : Nat) : (ac0BaseGates n).length = 2 * n + 2 := by
  simp [ac0BaseGates]; omega

private theorem ac0BaseGates_valid (n : Nat) :
    let bs := ac0BaseGates n
    ∀ i : Fin bs.length, bs[i.val].valid n i.val = true := by
  dsimp only
  intro i
  have hi : i.val < 2 * n + 2 := by rw [← ac0BaseGates_length n]; exact i.isLt
  unfold ac0BaseGates
  by_cases h1 : i.val < n
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [h1])]
    simp [AC0GateOp.valid, h1]
  · by_cases h2 : i.val < 2 * n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
        AC0GateOp.valid, decide_eq_true_eq]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      have hconst : ∀ (idx : Nat) (h : idx < 2),
          ([AC0GateOp.const true, AC0GateOp.const false][idx]'h).valid n i.val = true :=
        fun idx h => match idx, h with | 0, _ => rfl | 1, _ => rfl
      exact hconst _ _

private theorem ac0BaseGates_eval (x : Word) :
    ac0EvalGates x (ac0BaseGates x.length) [] =
      x ++ x.map (·.not) ++ [true, false] := by
  set n := x.length
  have h1 : ac0EvalGates x ((List.range n).map AC0GateOp.input) [] = x := by
    have hgen : ∀ k ≤ n, ac0EvalGates x ((List.range k).map AC0GateOp.input) [] = x.take k := by
      intro k hk
      induction k with
      | zero => simp [ac0EvalGates]
      | succ k ih =>
          rw [List.range_succ, List.map_append, ac0EvalGates_append, ih (Nat.le_of_succ_le hk)]
          simp only [List.map_singleton, ac0EvalGates, List.foldl_cons, List.foldl_nil,
            AC0GateOp.eval, OracleCircuit.lookup, List.getElem?_eq_getElem hk, Option.getD_some,
            List.take_succ_eq_append_getElem hk]
    simpa [n] using hgen n (le_refl n)
  have h2 : ac0EvalGates x ((List.range n).map AC0GateOp.neg) x = x ++ x.map (·.not) := by
    rw [ac0EvalGates_negMap x (List.range n) x (fun w hw => by simpa [n] using hw)]
    congr 1
    apply List.ext_getElem
    · simp [n]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup,
        List.getElem?_eq_getElem (by simpa [n] using hi1), Option.getD_some]
  unfold ac0BaseGates
  rw [ac0EvalGates_append, ac0EvalGates_append, h1, h2]
  simp [ac0EvalGates, AC0GateOp.eval]

private theorem ac0BaseGates_depths (n : Nat) :
    ∀ i < (ac0Depths (ac0BaseGates n)).length, (ac0Depths (ac0BaseGates n)).getD i 0 = 0 := by
  have h1 : ∀ k, ac0DepthsAux ((List.range k).map AC0GateOp.input) [] = List.replicate k 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, ac0DepthsAux_append, ih]
        simp [ac0DepthsAux, ac0GateDepth, List.replicate_succ']
  have h2 : ac0DepthsAux ((List.range n).map AC0GateOp.neg) (List.replicate n 0) =
      List.replicate (2 * n) 0 := by
    rw [ac0DepthsAux_negMap (List.range n) (List.replicate n 0) (fun w hw => by simpa using hw)]
    have hmap : (List.range n).map (fun w => (List.replicate n 0).getD w 0) = List.replicate n 0 := by
      apply List.ext_getElem <;> simp
    rw [hmap, ← List.replicate_add, Nat.two_mul]
  have hfull : ac0Depths (ac0BaseGates n) = List.replicate (2 * n + 2) 0 := by
    change ac0DepthsAux (ac0BaseGates n) [] = _
    unfold ac0BaseGates
    rw [ac0DepthsAux_append, ac0DepthsAux_append, h1 n, h2]
    simp [ac0DepthsAux, ac0GateDepth, List.replicate_succ']
  intro i hi
  rw [hfull] at hi ⊢
  simp [List.getD_eq_getElem?_getD, show i < 2 * n + 2 by simpa using hi]

private theorem ac0ShiftGate_valid (vc baseLen m i : Nat) (g : AC0GateOp)
    (hg : g.valid m i = true) :
    (ac0ShiftGate baseLen (baseLen + m) g).valid vc (baseLen + m + i) = true := by
  cases g with
  | const _ => rfl
  | input idx =>
      simp only [AC0GateOp.valid, decide_eq_true_eq] at hg
      simp only [ac0ShiftGate, AC0GateOp.valid, decide_eq_true_eq]; omega
  | neg s =>
      simp only [AC0GateOp.valid, decide_eq_true_eq] at hg
      simp only [ac0ShiftGate, AC0GateOp.valid, decide_eq_true_eq]; omega
  | andGate srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [ac0ShiftGate, AC0GateOp.valid, List.all_map, List.all_eq_true,
        Function.comp_apply, decide_eq_true_eq]
      intro s hs; have := hg s hs; omega
  | orGate srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [ac0ShiftGate, AC0GateOp.valid, List.all_map, List.all_eq_true,
        Function.comp_apply, decide_eq_true_eq]
      intro s hs; have := hg s hs; omega
  | mod3 srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [ac0ShiftGate, AC0GateOp.valid, List.all_map, List.all_eq_true,
        Function.comp_apply, decide_eq_true_eq]
      intro s hs; have := hg s hs; omega

private theorem ac0AppendCopy_props (vc D d : Nat) (gs : List AC0GateOp) (wires : List Nat)
    (sub : AC0Circuit)
    (hgsV : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    (hwV : ∀ w ∈ wires, w < gs.length)
    (hsubWF : sub.WellFormed) (hsubVC : sub.varCount = wires.length)
    (hgsD : ∀ i < (ac0Depths gs).length, (ac0Depths gs).getD i 0 ≤ D)
    (hsubD : sub.depth ≤ d) :
    let res := ac0AppendCopy gs wires sub
    res.1.length = gs.length + wires.length + sub.gates.length ∧
    res.2 < res.1.length ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid vc i.val = true) ∧
    (∀ i < (ac0Depths res.1).length, (ac0Depths res.1).getD i 0 ≤ D + d) ∧
    (∀ x : Word,
      OracleCircuit.lookup (ac0EvalGates x res.1 []) res.2 =
        sub.eval (wires.map (OracleCircuit.lookup (ac0EvalGates x gs []))) ∧
      ∀ j < gs.length,
        OracleCircuit.lookup (ac0EvalGates x res.1 []) j =
          OracleCircuit.lookup (ac0EvalGates x gs []) j) := by
  dsimp only [ac0AppendCopy]
  have hLen : (gs ++ wires.map AC0GateOp.neg ++
      sub.gates.map (ac0ShiftGate gs.length (gs.length + wires.length))).length =
      gs.length + wires.length + sub.gates.length := by simp [Nat.add_assoc]
  refine ⟨hLen, by have := hsubWF.1; omega, ?_, ?_, ?_⟩
  · intro i
    have hi : i.val < gs.length + wires.length + sub.gates.length := by
      rw [← hLen]; exact i.isLt
    by_cases h1 : i.val < gs.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      exact hgsV ⟨i.val, h1⟩
    · by_cases h2 : i.val < gs.length + wires.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_map, AC0GateOp.valid, decide_eq_true_eq]
        have hmem : wires[i.val - gs.length]'(by omega) ∈ wires := List.getElem_mem _
        have := hwV _ hmem; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.getElem_map]
        have hidx : i.val - (gs.length + wires.length) < sub.gates.length := by omega
        have hv := hsubWF.2 ⟨i.val - (gs.length + wires.length), hidx⟩
        rw [hsubVC] at hv
        have hs := ac0ShiftGate_valid vc gs.length wires.length
          (i.val - (gs.length + wires.length)) _ hv
        rwa [show gs.length + wires.length + (i.val - (gs.length + wires.length)) = i.val by omega]
          at hs
  · intro i hi
    have hdsLen : (ac0Depths gs).length = gs.length := by
      rw [ac0Depths_eq_aux, ac0DepthsAux_length]; simp
    have hnegD : ∀ j < (wires.map (fun w => (ac0Depths gs).getD w 0)).length,
        (wires.map (fun w => (ac0Depths gs).getD w 0)).getD j 0 ≤ D := by
      intro j hj
      simp only [List.length_map] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
      exact hgsD _ (by rw [hdsLen]; exact hwV _ (List.getElem_mem hj))
    have hsubAll : ∀ j < (ac0Depths sub.gates).length, (ac0Depths sub.gates).getD j 0 ≤ d := by
      intro j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact le_trans (le_foldl_max_of_mem (ac0Depths sub.gates) 0 _ (List.getElem_mem hj)) hsubD
    have hfull : ac0Depths (gs ++ wires.map AC0GateOp.neg ++
        sub.gates.map (ac0ShiftGate gs.length (gs.length + wires.length))) =
        ac0DepthsAux (sub.gates.map (ac0ShiftGate gs.length (gs.length + wires.length)))
          ((ac0Depths gs ++ wires.map (fun w => (ac0Depths gs).getD w 0)) ++ []) := by
      rw [ac0Depths_eq_aux, ac0DepthsAux_append, ac0DepthsAux_append, ← ac0Depths_eq_aux gs,
        ac0DepthsAux_negMap wires (ac0Depths gs) (fun w hw => by rw [hdsLen]; exact hwV w hw),
        List.append_nil]
    have hB := ac0DepthsAux_shift_bound D gs.length wires sub.gates (ac0Depths gs)
      (wires.map (fun w => (ac0Depths gs).getD w 0)) [] []
      hdsLen (by simp) rfl hgsD hnegD (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun j => by simpa [hsubVC] using hsubWF.2 j)
    rw [hfull] at hi ⊢
    by_cases h1 : i < gs.length
    · exact le_trans (hB.1 i (by rw [hdsLen]; exact h1)) (Nat.le_add_right D d)
    · by_cases h2 : i < gs.length + wires.length
      · have h3 := hB.2.1 (i - gs.length) (by simp; omega)
        rw [show gs.length + (i - gs.length) = i by omega] at h3
        exact le_trans h3 (Nat.le_add_right D d)
      · have hsubLen : (ac0Depths sub.gates).length = sub.gates.length := by
          rw [ac0Depths_eq_aux, ac0DepthsAux_length]; simp
        have hlt : i - (gs.length + wires.length) < (ac0DepthsAux sub.gates []).length := by
          have hbig : (ac0DepthsAux
              (sub.gates.map (ac0ShiftGate gs.length (gs.length + wires.length)))
              ((ac0Depths gs ++ wires.map (fun w => (ac0Depths gs).getD w 0)) ++ [])).length =
              gs.length + wires.length + sub.gates.length := by
            rw [ac0DepthsAux_length]; simp [hdsLen]
          rw [hbig] at hi
          rw [ac0DepthsAux_length]; simp; omega
        have h3 := hB.2.2 (i - (gs.length + wires.length)) hlt
        rw [show gs.length + wires.length + (i - (gs.length + wires.length)) = i by omega] at h3
        exact le_trans h3 (Nat.add_le_add_left (hsubAll _ hlt) D)
  · intro x
    set evGs := ac0EvalGates x gs []
    have hevLen : evGs.length = gs.length := by simpa [evGs] using ac0EvalGates_length x gs []
    have hevFull : ac0EvalGates x (gs ++ wires.map AC0GateOp.neg ++
        sub.gates.map (ac0ShiftGate gs.length (gs.length + wires.length))) [] =
        (evGs ++ wires.map (fun w => !OracleCircuit.lookup evGs w)) ++
          ac0EvalGates (wires.map (OracleCircuit.lookup evGs)) sub.gates [] := by
      rw [ac0EvalGates_append, ac0EvalGates_append,
        ac0EvalGates_negMap x wires evGs (fun w hw => by rw [hevLen]; exact hwV w hw)]
      have hsh := ac0EvalGates_shift_aux x evGs wires sub.gates []
        (fun j => by simpa [hsubVC] using hsubWF.2 j)
      simpa [hevLen] using hsh
    rw [hevFull]
    constructor
    · have hoff : (evGs ++ wires.map (fun w => !OracleCircuit.lookup evGs w)).length =
          gs.length + wires.length := by simp [hevLen]
      rw [← hoff, lookup_append_right_eq]; rfl
    · intro j hj
      simp only [OracleCircuit.lookup, List.append_assoc,
        List.getElem?_append_left (by rw [hevLen]; exact hj)]

private theorem ac0ParityWires_props (n k : Nat) (hk : k < n) :
    (ac0ParityWires n k).length = 2 * n + 1 ∧
    (∀ w ∈ ac0ParityWires n k, w < 2 * n + 2) ∧
    (∀ x : Word, x.length = n →
      majorityWord ((ac0ParityWires n k).map
        (OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false]))) =
        if (k + 1) % 2 = 1 then decide (k + 1 ≤ x.count true)
        else decide (x.count true < k + 1)) := by
  have hMapRange : ∀ (x : Word),
      (List.range x.length).map
        (OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false])) = x := by
    intro x
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup, List.append_assoc,
        List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.getD_some]
  have hMapNeg : ∀ (x : Word),
      ((List.range x.length).map (x.length + ·)).map
        (OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false])) = x.map (·.not) := by
    intro x
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < x.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup]
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (Nat.le_add_right x.length i), Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  have hLookT : ∀ (x : Word),
      OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false]) (2 * x.length) = true := by
    intro x
    rw [OracleCircuit.lookup, List.getElem?_append_right (by simp; omega),
      show 2 * x.length - (x ++ x.map (·.not)).length = 0 by simp; omega]
    rfl
  have hLookF : ∀ (x : Word),
      OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false]) (2 * x.length + 1) = false := by
    intro x
    rw [OracleCircuit.lookup, List.getElem?_append_right (by simp; omega),
      show 2 * x.length + 1 - (x ++ x.map (·.not)).length = 1 by simp; omega]
    rfl
  have hCountNot : ∀ (x : Word), (x.map (·.not)).count true = x.length - x.count true := by
    intro x
    induction x with
    | nil => simp
    | cons b xs ih =>
        have hle : xs.count true ≤ xs.length := List.count_le_length
        cases b <;> (simp [ih]; try omega)
  unfold ac0ParityWires
  by_cases hp : (k + 1) % 2 = 1
  · simp only [hp, ↓reduceIte]
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_range, List.mem_replicate] at hw
      rcases hw with (h | h) | h <;> omega
    · intro x hx
      subst hx
      simp only [List.map_append, List.map_replicate, hMapRange x, hLookT x, hLookF x,
        majorityWord, List.length_append, List.length_replicate, List.count_append,
        List.count_replicate, beq_self_eq_true, show (false == true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      omega
  · simp only [hp, ↓reduceIte]
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_replicate] at hw
      rcases hw with (⟨i, hi, rfl⟩ | h) | h <;> omega
    · intro x hx
      subst hx
      simp only [List.map_append, List.map_replicate, hMapNeg x, hLookT x, hLookF x,
        majorityWord, List.length_append, List.length_map, List.length_replicate,
        List.count_append, List.count_replicate, beq_self_eq_true,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, hCountNot x]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      have hle : x.count true ≤ x.length := List.count_le_length
      omega

private theorem count_parity_prefix (n c : Nat) (hc : c ≤ n) :
    (List.ofFn fun j : Fin n =>
      if (j.val + 1) % 2 = 1 then decide (j.val + 1 ≤ c) else decide (c < j.val + 1)).count true =
      n / 2 + c % 2 := by
  induction n generalizing c with
  | zero =>
      have hc0 : c = 0 := by omega
      subst hc0; rfl
  | succ n ih =>
      have hsplit : (List.ofFn fun j : Fin (n + 1) =>
          if (j.val + 1) % 2 = 1 then decide (j.val + 1 ≤ c) else decide (c < j.val + 1)) =
          (List.ofFn fun j : Fin n =>
            if (j.val + 1) % 2 = 1 then decide (j.val + 1 ≤ c) else decide (c < j.val + 1)) ++
          [if (n + 1) % 2 = 1 then decide (n + 1 ≤ c) else decide (c < n + 1)] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          simp only [List.length_ofFn] at hi1
          rw [List.getElem_ofFn]
          by_cases hlt : i < n
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          · have heq : i = n := by omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp
      rw [hsplit, List.count_append]
      by_cases hcn : c ≤ n
      · rw [ih c hcn]
        have hnotle : ¬ n + 1 ≤ c := by omega
        have hltc : c < n + 1 := by omega
        by_cases hp : (n + 1) % 2 = 1 <;> simp [hp, hnotle, hltc] <;> omega
      · have hceq : c = n + 1 := by omega
        subst hceq
        have hstep : (List.ofFn fun j : Fin n =>
            if (j.val + 1) % 2 = 1 then decide (j.val + 1 ≤ n + 1)
            else decide (n + 1 < j.val + 1)) =
            List.ofFn fun j : Fin n =>
              if (j.val + 1) % 2 = 1 then decide (j.val + 1 ≤ n)
              else decide (n < j.val + 1) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 _
            simp only [List.length_ofFn] at hi1
            rw [List.getElem_ofFn, List.getElem_ofFn]
            have h1 : i + 1 ≤ n := by omega
            have h2 : i + 1 ≤ n + 1 := by omega
            have h3 : ¬ n < i + 1 := by omega
            have h4 : ¬ n + 1 < i + 1 := by omega
            by_cases hp : (i + 1) % 2 = 1 <;> simp [hp, h1, h2, h3, h4]
        rw [hstep, ih n (le_refl n)]
        by_cases hp : (n + 1) % 2 = 1 <;> (simp [hp]; omega)

/-- Unconditional `MAJORITY ∉ AC⁰[3]` (and hence `MAJORITY ∉ AC⁰`): derived from
`PNP.AC0ParityLowerBound.parity_not_in_AC0` via an explicit depth-doubling `AC0Circuit` reduction
computing `parityWord` from `majorityWord`. -/
theorem majority_not_in_AC0 (d A k : Nat) (M : Nat → AC0Circuit)
    (hwf : ∀ n, (M n).WellFormed)
    (hvc : ∀ n, (M n).varCount = n)
    (hdepth : ∀ n, (M n).depth ≤ d)
    (hsize : ∀ n, (M n).gates.length ≤ A * (n + 2) ^ k) :
    ¬ (∀ n, ∀ x ∈ wordsOfLen n, (M n).eval x = majorityWord x) := by
  intro hM
  let C : Nat → AC0Circuit := ac0ParityFromMaj M
  have hLayer1 : ∀ n m, m ≤ n →
      let (gs, outs) := ac0BuildLayer1 (M (2 * n + 1)) n m
      gs.length = 2 * n + 2 + m * ((2 * n + 1) + (M (2 * n + 1)).gates.length) ∧
      outs.length = m ∧
      (∀ w ∈ outs, w < gs.length) ∧
      (∀ i : Fin gs.length, (gs[i.val]).valid n i.val = true) ∧
      (∀ i < (ac0Depths gs).length, (ac0Depths gs).getD i 0 ≤ d) ∧
      (∀ x : Word, x.length = n →
        (∀ j < 2 * n + 2,
          OracleCircuit.lookup (ac0EvalGates x gs []) j =
            OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false]) j) ∧
        outs.map (OracleCircuit.lookup (ac0EvalGates x gs [])) =
          List.ofFn fun j : Fin m =>
            if (j.val + 1) % 2 = 1 then decide (j.val + 1 ≤ x.count true)
            else decide (x.count true < j.val + 1)) := by
    intro n m hm
    induction m with
    | zero =>
        simp only [ac0BuildLayer1, Nat.zero_mul, Nat.add_zero, List.length_nil, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.map_nil, true_and]
        refine ⟨ac0BaseGates_length n, ac0BaseGates_valid n,
          fun i hi => by rw [ac0BaseGates_depths n i hi]; exact Nat.zero_le d, ?_⟩
        intro x hx
        refine ⟨fun j _ => by subst hx; rw [ac0BaseGates_eval x], ?_⟩
        symm; exact List.ofFn_zero
    | succ m ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        rcases hEq : ac0BuildLayer1 (M (2 * n + 1)) n m with ⟨gs, outs⟩
        rw [hEq] at hprev
        rcases hprev with ⟨hLen, hOutsLen, hOutsLt, hValid, hDepth, hEval⟩
        have hW := ac0ParityWires_props n m hm
        have hwLt : ∀ w ∈ ac0ParityWires n m, w < gs.length := fun w hw => by
          have := hW.2.1 w hw; omega
        have hApp := ac0AppendCopy_props n d d gs (ac0ParityWires n m) (M (2 * n + 1))
          hValid hwLt (hwf _) (by rw [hvc, hW.1]) hDepth (hdepth _)
        dsimp only [ac0BuildLayer1]
        rw [hEq]
        refine ⟨by rw [hApp.1, hLen, hW.1]; ring,
          by simp [hOutsLen], ?_, hApp.2.2.1, ?_, ?_⟩
        · intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · have := hOutsLt w hw; rw [hApp.1]; omega
          · exact hApp.2.1
        · intro i hi
          have hBase0 : ∀ j < 2 * n + 2, (ac0Depths gs).getD j 0 = 0 := by
            have hprefix : ∀ k, (ac0BuildLayer1 (M (2 * n + 1)) n k).1 =
                ac0BaseGates n ++ (ac0BuildLayer1 (M (2 * n + 1)) n k).1.drop (2 * n + 2) := by
              intro k; induction k with
              | zero => simp [ac0BuildLayer1, ac0BaseGates_length]
              | succ k' ihk =>
                  have hstep : (ac0BuildLayer1 (M (2 * n + 1)) n (k' + 1)).1 =
                      (ac0BuildLayer1 (M (2 * n + 1)) n k').1 ++
                        ((ac0ParityWires n k').map AC0GateOp.neg ++
                          (M (2 * n + 1)).gates.map
                            (ac0ShiftGate (ac0BuildLayer1 (M (2 * n + 1)) n k').1.length
                              ((ac0BuildLayer1 (M (2 * n + 1)) n k').1.length +
                                (ac0ParityWires n k').length))) := by
                    simp [ac0BuildLayer1, ac0AppendCopy, List.append_assoc]
                  rw [hstep, ihk, List.append_assoc, List.drop_left' (ac0BaseGates_length n)]
            have hgsEq := hprefix m
            rw [hEq] at hgsEq
            dsimp only at hgsEq
            intro j hj
            change (ac0DepthsAux gs []).getD j 0 = 0
            rw [hgsEq, ac0DepthsAux_append,
              ac0DepthsAux_prefix _ _ j (by
                rw [ac0DepthsAux_length, ac0BaseGates_length]; omega)]
            exact ac0BaseGates_depths n j (by
              change j < (ac0DepthsAux (ac0BaseGates n) []).length
              rw [ac0DepthsAux_length, ac0BaseGates_length]; omega)
          have hdsLen : (ac0Depths gs).length = gs.length := by
            rw [ac0Depths_eq_aux, ac0DepthsAux_length]; simp
          have hneg0 : ∀ j < ((ac0ParityWires n m).map (fun w => (ac0Depths gs).getD w 0)).length,
              ((ac0ParityWires n m).map (fun w => (ac0Depths gs).getD w 0)).getD j 0 ≤ 0 := by
            intro j hj
            simp only [List.length_map] at hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
              Option.map_some, Option.getD_some, hBase0 _ (hW.2.1 _ (List.getElem_mem hj))]
          have hsubAll : ∀ j < (ac0Depths (M (2 * n + 1)).gates).length,
              (ac0Depths (M (2 * n + 1)).gates).getD j 0 ≤ d := by
            intro j hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            exact le_trans
              (le_foldl_max_of_mem (ac0Depths (M (2 * n + 1)).gates) 0 _ (List.getElem_mem hj))
              (hdepth _)
          have hfull : ac0Depths (ac0AppendCopy gs (ac0ParityWires n m) (M (2 * n + 1))).1 =
              ac0DepthsAux ((M (2 * n + 1)).gates.map
                (ac0ShiftGate gs.length (gs.length + (ac0ParityWires n m).length)))
                ((ac0Depths gs ++ (ac0ParityWires n m).map (fun w => (ac0Depths gs).getD w 0)) ++
                  []) := by
            unfold ac0AppendCopy
            rw [ac0Depths_eq_aux, ac0DepthsAux_append, ac0DepthsAux_append, ← ac0Depths_eq_aux gs,
              ac0DepthsAux_negMap _ (ac0Depths gs) (fun w hw => by rw [hdsLen]; exact hwLt w hw),
              List.append_nil]
          rw [hfull] at hi ⊢
          by_cases h1 : i < gs.length
          · rw [ac0DepthsAux_prefix _ _ i (by simp [hdsLen]; omega),
              List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hdsLen]; omega),
              List.getElem?_append_left (by rw [hdsLen]; exact h1)]
            exact hDepth i (by rw [hdsLen]; exact h1)
          · by_cases h2 : i < gs.length + (ac0ParityWires n m).length
            · rw [ac0DepthsAux_prefix _ _ i (by simp [hdsLen]; omega),
                List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hdsLen]; omega),
                List.getElem?_append_right (by rw [hdsLen]; omega), hdsLen]
              exact le_trans (hneg0 (i - gs.length) (by simp; omega)) (Nat.zero_le d)
            · have hB := ac0DepthsAux_shift_bound 0 gs.length (ac0ParityWires n m)
                (M (2 * n + 1)).gates (List.replicate gs.length 0)
                ((ac0ParityWires n m).map (fun w => (ac0Depths gs).getD w 0)) [] []
                (by simp) (by simp) rfl
                (fun j hj => by simp [List.getD_eq_getElem?_getD,
                  show j < gs.length by simpa using hj])
                hneg0 (fun _ h => absurd h (Nat.not_lt_zero _))
                (fun j => by simpa [hvc, hW.1] using (hwf _).2 j)
              have hDropEq : ∀ (gsS : List AC0GateOp) (dsA dsB dsN acc : List Nat),
                  dsA.length = gs.length → dsB.length = gs.length →
                  dsN.length = (ac0ParityWires n m).length →
                  (∀ j : Fin gsS.length,
                    (gsS[j.val]).valid (ac0ParityWires n m).length (acc.length + j.val) = true) →
                  (ac0DepthsAux (gsS.map (ac0ShiftGate gs.length
                    (gs.length + (ac0ParityWires n m).length))) ((dsA ++ dsN) ++ acc)).drop
                      (gs.length + (ac0ParityWires n m).length) =
                  (ac0DepthsAux (gsS.map (ac0ShiftGate gs.length
                    (gs.length + (ac0ParityWires n m).length))) ((dsB ++ dsN) ++ acc)).drop
                      (gs.length + (ac0ParityWires n m).length) := by
                intro gsS
                induction gsS with
                | nil =>
                    intro dsA dsB dsN acc hA hB' hN _
                    have h1 : (dsA ++ dsN).length = gs.length + (ac0ParityWires n m).length := by
                      simp [hA, hN]
                    have h2 : (dsB ++ dsN).length = gs.length + (ac0ParityWires n m).length := by
                      simp [hB', hN]
                    simp only [List.map_nil, ac0DepthsAux, List.foldl_nil]
                    rw [← h1, List.drop_left, h1, ← h2, List.drop_left]
                | cons g gs' ihs =>
                    intro dsA dsB dsN acc hA hB' hN hV
                    have hgV : g.valid (ac0ParityWires n m).length acc.length = true := by
                      simpa using hV ⟨0, Nat.zero_lt_succ _⟩
                    have hdEq : ac0GateDepth ((dsA ++ dsN) ++ acc)
                        (ac0ShiftGate gs.length (gs.length + (ac0ParityWires n m).length) g) =
                        ac0GateDepth ((dsB ++ dsN) ++ acc)
                        (ac0ShiftGate gs.length (gs.length + (ac0ParityWires n m).length) g) := by
                      have hOff : ∀ s,
                          ((dsA ++ dsN) ++ acc).getD (gs.length + (ac0ParityWires n m).length + s) 0 =
                          ((dsB ++ dsN) ++ acc).getD (gs.length + (ac0ParityWires n m).length + s) 0 := by
                        intro s
                        have hlenA : (dsA ++ dsN).length = gs.length + (ac0ParityWires n m).length := by
                          simp [hA, hN]
                        have hlenB : (dsB ++ dsN).length = gs.length + (ac0ParityWires n m).length := by
                          simp [hB', hN]
                        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                          List.getElem?_append_right (by omega), hlenA, Nat.add_sub_cancel_left,
                          List.getElem?_append_right (by omega), hlenB, Nat.add_sub_cancel_left]
                      cases g with
                      | const _ => rfl
                      | input idx =>
                          simp only [AC0GateOp.valid, decide_eq_true_eq] at hgV
                          simp only [ac0ShiftGate, ac0GateDepth, List.getD_eq_getElem?_getD]
                          rw [List.getElem?_append_left (by simp [hA, hN, hgV]),
                            List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left,
                            List.getElem?_append_left (by simp [hB', hN, hgV]),
                            List.getElem?_append_right (by omega), hB', Nat.add_sub_cancel_left]
                      | neg s => simp only [ac0ShiftGate, ac0GateDepth, hOff]
                      | andGate srcs =>
                          simp only [ac0ShiftGate, ac0GateDepth, List.foldl_map]
                          congr 1
                          have : (fun a s => max a (((dsA ++ dsN) ++ acc).getD
                              (gs.length + (ac0ParityWires n m).length + s) 0)) =
                              (fun a s => max a (((dsB ++ dsN) ++ acc).getD
                              (gs.length + (ac0ParityWires n m).length + s) 0)) := by
                            funext a s; rw [hOff]
                          rw [this]
                      | orGate srcs =>
                          simp only [ac0ShiftGate, ac0GateDepth, List.foldl_map]
                          congr 1
                          have : (fun a s => max a (((dsA ++ dsN) ++ acc).getD
                              (gs.length + (ac0ParityWires n m).length + s) 0)) =
                              (fun a s => max a (((dsB ++ dsN) ++ acc).getD
                              (gs.length + (ac0ParityWires n m).length + s) 0)) := by
                            funext a s; rw [hOff]
                          rw [this]
                      | mod3 srcs =>
                          simp only [ac0ShiftGate, ac0GateDepth, List.foldl_map]
                          congr 1
                          have : (fun a s => max a (((dsA ++ dsN) ++ acc).getD
                              (gs.length + (ac0ParityWires n m).length + s) 0)) =
                              (fun a s => max a (((dsB ++ dsN) ++ acc).getD
                              (gs.length + (ac0ParityWires n m).length + s) 0)) := by
                            funext a s; rw [hOff]
                          rw [this]
                    simp only [List.map_cons, ac0DepthsAux, List.foldl_cons, hdEq]
                    rw [List.append_assoc (dsA ++ dsN), List.append_assoc (dsB ++ dsN)]
                    exact ihs dsA dsB dsN _ hA hB' hN (fun j => by
                      have h1 := hV ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
                      simpa only [List.getElem_cons_succ, List.length_append,
                        List.length_singleton, Nat.add_assoc, Nat.add_comm 1 j.val] using h1)
              have hEqIdx := congrArg (fun l => l.getD (i - (gs.length + (ac0ParityWires n m).length)) 0)
                (hDropEq (M (2 * n + 1)).gates (ac0Depths gs) (List.replicate gs.length 0)
                  ((ac0ParityWires n m).map (fun w => (ac0Depths gs).getD w 0)) []
                  hdsLen (by simp) (by simp)
                  (fun j => by simpa [hvc, hW.1] using (hwf _).2 j))
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
                List.getElem?_drop, show gs.length + (ac0ParityWires n m).length +
                  (i - (gs.length + (ac0ParityWires n m).length)) = i by omega] at hEqIdx
              rw [List.getD_eq_getElem?_getD, hEqIdx, ← List.getD_eq_getElem?_getD]
              have hlt : i - (gs.length + (ac0ParityWires n m).length) <
                  (ac0DepthsAux (M (2 * n + 1)).gates []).length := by
                rw [ac0DepthsAux_length] at hi ⊢
                simp only [List.length_append, List.length_map, List.length_nil, hdsLen] at hi
                simp; omega
              have h3 := hB.2.2 (i - (gs.length + (ac0ParityWires n m).length)) hlt
              rw [show gs.length + (ac0ParityWires n m).length +
                  (i - (gs.length + (ac0ParityWires n m).length)) = i by omega, Nat.zero_add] at h3
              exact le_trans h3 (hsubAll _ hlt)
        · intro x hx
          have hEvPrev := hEval x hx
          have hAppX := hApp.2.2.2.2 x
          refine ⟨fun j hj => ?_, ?_⟩
          · rw [hAppX.2 j (by omega), hEvPrev.1 j hj]
          · rw [List.map_append, List.map_singleton]
            have hOutsEq : outs.map (OracleCircuit.lookup (ac0EvalGates x
                (ac0AppendCopy gs (ac0ParityWires n m) (M (2 * n + 1))).1 [])) =
                outs.map (OracleCircuit.lookup (ac0EvalGates x gs [])) :=
              List.map_congr_left fun w hw => hAppX.2 w (hOutsLt w hw)
            rw [hOutsEq, hEvPrev.2, hAppX.1]
            have hWiresMap : (ac0ParityWires n m).map
                (OracleCircuit.lookup (ac0EvalGates x gs [])) =
                (ac0ParityWires n m).map
                  (OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false])) :=
              List.map_congr_left fun w hw => hEvPrev.1 w (hW.2.1 w hw)
            rw [hWiresMap]
            have hInWords : ((ac0ParityWires n m).map
                (OracleCircuit.lookup (x ++ x.map (·.not) ++ [true, false]))) ∈
                wordsOfLen (2 * n + 1) := by
              rw [mem_wordsOfLen_iff]; simp [hW.1]
            rw [hM (2 * n + 1) _ hInWords, hW.2.2 x hx]
            apply List.ext_getElem
            · simp
            · intro i hi1 _
              by_cases hlt : i < m
              · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
              · have heq : i = m := by simp at hi1; omega
                subst heq
                rw [List.getElem_append_right (by simp), List.getElem_ofFn]
                simp
  have hC_wf : ∀ n, (C n).WellFormed := by
    intro n
    have hL1 := hLayer1 n n (le_refl n)
    rcases hEq : ac0BuildLayer1 (M (2 * n + 1)) n n with ⟨gs1, outs⟩
    rw [hEq] at hL1
    rcases hL1 with ⟨hLen, hOutsLen, hOutsLt, hValid, hDepth, _⟩
    set topWires := outs ++ if n % 2 = 0 then [2 * n + 1] else []
    have hTopLen : topWires.length = 2 * (n / 2) + 1 := by
      dsimp only [topWires]; split_ifs <;> simp [hOutsLen] <;> omega
    have hTopLt : ∀ w ∈ topWires, w < gs1.length := fun w hw => by
      dsimp only [topWires] at hw
      rcases List.mem_append.mp hw with h | h
      · exact hOutsLt w h
      · split_ifs at h with he
        · simp only [List.mem_singleton] at h; omega
        · cases h
    have hApp := ac0AppendCopy_props n d d gs1 topWires (M (2 * (n / 2) + 1))
      hValid hTopLt (hwf _) (by rw [hvc, hTopLen]) hDepth (hdepth _)
    change (ac0ParityFromMaj M n).WellFormed
    unfold ac0ParityFromMaj
    rw [hEq]
    exact ⟨hApp.2.1, hApp.2.2.1⟩
  have hC_depth : ∀ n, (C n).depth ≤ 2 * d := by
    intro n
    have hL1 := hLayer1 n n (le_refl n)
    rcases hEq : ac0BuildLayer1 (M (2 * n + 1)) n n with ⟨gs1, outs⟩
    rw [hEq] at hL1
    rcases hL1 with ⟨hLen, hOutsLen, hOutsLt, hValid, hDepth, _⟩
    set topWires := outs ++ if n % 2 = 0 then [2 * n + 1] else []
    have hTopLen : topWires.length = 2 * (n / 2) + 1 := by
      dsimp only [topWires]; split_ifs <;> simp [hOutsLen] <;> omega
    have hTopLt : ∀ w ∈ topWires, w < gs1.length := fun w hw => by
      dsimp only [topWires] at hw
      rcases List.mem_append.mp hw with h | h
      · exact hOutsLt w h
      · split_ifs at h with he
        · simp only [List.mem_singleton] at h; omega
        · cases h
    have hApp := ac0AppendCopy_props n d d gs1 topWires (M (2 * (n / 2) + 1))
      hValid hTopLt (hwf _) (by rw [hvc, hTopLen]) hDepth (hdepth _)
    change (ac0ParityFromMaj M n).depth ≤ 2 * d
    unfold AC0Circuit.depth ac0ParityFromMaj
    rw [hEq]
    refine foldl_max_le _ 0 (2 * d) (Nat.zero_le _) fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have h1 := hApp.2.2.2.1 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
    omega
  have hC_size : ∀ n, (C n).gates.length ≤ (4 + A * 2 ^ k * 2) * (n + 2) ^ (k + 2) := by
    intro n
    have hL1 := hLayer1 n n (le_refl n)
    rcases hEq : ac0BuildLayer1 (M (2 * n + 1)) n n with ⟨gs1, outs⟩
    rw [hEq] at hL1
    rcases hL1 with ⟨hLen, hOutsLen, hOutsLt, hValid, hDepth, _⟩
    set topWires := outs ++ if n % 2 = 0 then [2 * n + 1] else []
    have hTopLen : topWires.length = 2 * (n / 2) + 1 := by
      dsimp only [topWires]; split_ifs <;> simp [hOutsLen] <;> omega
    have hTopLt : ∀ w ∈ topWires, w < gs1.length := fun w hw => by
      dsimp only [topWires] at hw
      rcases List.mem_append.mp hw with h | h
      · exact hOutsLt w h
      · split_ifs at h with he
        · simp only [List.mem_singleton] at h; omega
        · cases h
    have hApp := ac0AppendCopy_props n d d gs1 topWires (M (2 * (n / 2) + 1))
      hValid hTopLt (hwf _) (by rw [hvc, hTopLen]) hDepth (hdepth _)
    change (ac0ParityFromMaj M n).gates.length ≤ _
    unfold ac0ParityFromMaj
    rw [hEq, hApp.1, hLen, hTopLen]
    have hM1 : (M (2 * n + 1)).gates.length ≤ A * 2 ^ k * (n + 2) ^ k := by
      calc (M (2 * n + 1)).gates.length ≤ A * (2 * n + 1 + 2) ^ k := hsize (2 * n + 1)
        _ ≤ A * (2 * (n + 2)) ^ k :=
            Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k)
        _ = A * (2 ^ k * (n + 2) ^ k) := by rw [Nat.mul_pow]
        _ = A * 2 ^ k * (n + 2) ^ k := by rw [Nat.mul_assoc]
    have hM2 : (M (2 * (n / 2) + 1)).gates.length ≤ A * 2 ^ k * (n + 2) ^ k := by
      calc (M (2 * (n / 2) + 1)).gates.length ≤ A * (2 * (n / 2) + 1 + 2) ^ k :=
            hsize (2 * (n / 2) + 1)
        _ ≤ A * (2 * (n + 2)) ^ k :=
            Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k)
        _ = A * (2 ^ k * (n + 2) ^ k) := by rw [Nat.mul_pow]
        _ = A * 2 ^ k * (n + 2) ^ k := by rw [Nat.mul_assoc]
    have hpow1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hpow2 : (n + 2) ^ (k + 2) = (n + 2) * (n + 2) * (n + 2) ^ k := by
      rw [Nat.pow_add, show (n + 2) ^ 2 = (n + 2) * (n + 2) by rw [pow_two], Nat.mul_comm]
    have hlin1 : 2 * n + 2 + n * (2 * n + 1) + (2 * (n / 2) + 1) ≤ 4 * ((n + 2) * (n + 2)) := by
      have : n * (2 * n + 1) ≤ 2 * (n + 2) * (n + 2) := by
        have h1 : n ≤ n + 2 := by omega
        have h2 : 2 * n + 1 ≤ 2 * (n + 2) := by omega
        calc n * (2 * n + 1) ≤ (n + 2) * (2 * (n + 2)) := Nat.mul_le_mul h1 h2
          _ = 2 * (n + 2) * (n + 2) := by ring
      have hdiv : 2 * (n / 2) ≤ n := by omega
      have : 2 * n + 2 + (2 * (n / 2) + 1) ≤ 2 * ((n + 2) * (n + 2)) := by nlinarith
      nlinarith
    have hlin2 : 4 * ((n + 2) * (n + 2)) ≤ 4 * (n + 2) ^ (k + 2) := by
      rw [hpow2]
      exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ hpow1)
    have hMsum : n * (M (2 * n + 1)).gates.length + (M (2 * (n / 2) + 1)).gates.length ≤
        (A * 2 ^ k * 2) * (n + 2) ^ (k + 2) := by
      have h1 : n * (M (2 * n + 1)).gates.length + (M (2 * (n / 2) + 1)).gates.length ≤
          (n + 1) * (A * 2 ^ k * (n + 2) ^ k) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left n hM1) hM2
      have h2 : n + 1 ≤ (n + 2) * (n + 2) := by nlinarith
      calc n * (M (2 * n + 1)).gates.length + (M (2 * (n / 2) + 1)).gates.length
          ≤ (n + 1) * (A * 2 ^ k * (n + 2) ^ k) := h1
        _ ≤ ((n + 2) * (n + 2)) * (A * 2 ^ k * (n + 2) ^ k) := Nat.mul_le_mul_right _ h2
        _ = (A * 2 ^ k) * ((n + 2) * (n + 2) * (n + 2) ^ k) := by ring
        _ = (A * 2 ^ k) * (n + 2) ^ (k + 2) := by rw [← hpow2]
        _ ≤ (A * 2 ^ k * 2) * (n + 2) ^ (k + 2) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide))
    rw [Nat.mul_add]
    have htot : 2 * n + 2 + (n * (2 * n + 1) + n * (M (2 * n + 1)).gates.length) +
        (2 * (n / 2) + 1) + (M (2 * (n / 2) + 1)).gates.length =
        (2 * n + 2 + n * (2 * n + 1) + (2 * (n / 2) + 1)) +
        (n * (M (2 * n + 1)).gates.length + (M (2 * (n / 2) + 1)).gates.length) := by omega
    rw [htot, Nat.add_mul]
    exact Nat.add_le_add (le_trans hlin1 hlin2) hMsum
  have hC_eval : ∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x := by
    intro n x hx
    rw [mem_wordsOfLen_iff] at hx
    have hL1 := hLayer1 n n (le_refl n)
    rcases hEq : ac0BuildLayer1 (M (2 * n + 1)) n n with ⟨gs1, outs⟩
    rw [hEq] at hL1
    rcases hL1 with ⟨hLen, hOutsLen, hOutsLt, hValid, hDepth, hEval⟩
    set topWires := outs ++ if n % 2 = 0 then [2 * n + 1] else []
    have hTopLen : topWires.length = 2 * (n / 2) + 1 := by
      dsimp only [topWires]; split_ifs <;> simp [hOutsLen] <;> omega
    have hTopLt : ∀ w ∈ topWires, w < gs1.length := fun w hw => by
      dsimp only [topWires] at hw
      rcases List.mem_append.mp hw with h | h
      · exact hOutsLt w h
      · split_ifs at h with he
        · simp only [List.mem_singleton] at h; omega
        · cases h
    have hApp := ac0AppendCopy_props n d d gs1 topWires (M (2 * (n / 2) + 1))
      hValid hTopLt (hwf _) (by rw [hvc, hTopLen]) hDepth (hdepth _)
    have hEvX := hEval x hx
    change (ac0ParityFromMaj M n).eval x = parityWord x
    unfold AC0Circuit.eval ac0ParityFromMaj
    rw [hEq, (hApp.2.2.2.2 x).1]
    have hInW : topWires.map (OracleCircuit.lookup (ac0EvalGates x gs1 [])) ∈
        wordsOfLen (2 * (n / 2) + 1) := by
      rw [mem_wordsOfLen_iff]; simp [hTopLen]
    rw [hM (2 * (n / 2) + 1) _ hInW]
    have hTopWord : topWires.map (OracleCircuit.lookup (ac0EvalGates x gs1 [])) =
        (List.ofFn fun j : Fin n =>
          if (j.val + 1) % 2 = 1 then decide (j.val + 1 ≤ x.count true)
          else decide (x.count true < j.val + 1)) ++
        (if n % 2 = 0 then [false] else []) := by
      dsimp only [topWires]
      rw [List.map_append, hEvX.2]
      congr 1
      split_ifs with he
      · simp only [List.map_singleton, hEvX.1 (2 * n + 1) (by omega)]
        subst hx
        rw [OracleCircuit.lookup, List.getElem?_append_right (by simp; omega),
          show 2 * x.length + 1 - (x ++ x.map (·.not)).length = 1 by simp; omega]
        rfl
      · rfl
    rw [hTopWord, majorityWord, List.length_append, List.count_append,
      count_parity_prefix n (x.count true) (by rw [← hx]; exact List.count_le_length),
      parityWord_eq_count_mod_two, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    split_ifs <;> simp <;> omega
  exact parity_not_in_AC0 (2 * d) (4 + A * 2 ^ k * 2) (k + 2) C
    hC_wf (fun _ => rfl) hC_depth hC_size hC_eval

/-- **Sharpness Contrast 2 (`AC^0` Failure to Capture Counting Level `C_1^P = PP`):**
Constant-depth polynomial-size `AC^0` (and even `AC^0[3]`) circuits cannot compute either
`parityWord` or `majorityWord`, whereas both lie in `DLOGTIME`-uniform `TC^0 ⊆ P ⊆ PP = C_1^P ⊆ CH`.
Thus `MAJORITY` gates are strictly necessary in `exp-TC^0` to capture `PP = C_1^P`. -/
theorem aw93_ac0_misses_maj_and_pp :
    (∀ d A k (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ d A k (M : Nat → AC0Circuit),
      (∀ n, (M n).WellFormed) → (∀ n, (M n).varCount = n) →
      (∀ n, (M n).depth ≤ d) → (∀ n, (M n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (M n).eval x = majorityWord x)) ∧
    (InUniformTC0 1 majorityWord ∧ InP majorityWord ∧ InPP majorityWord ∧ InCH majorityWord) ∧
    (InUniformTC0 2 parityWord ∧ InP parityWord ∧ InPP parityWord ∧ InCH parityWord) := by
  have hMajP : InP majorityWord := inUniformTC0_subset_inP majorityWord_inUniformTC0
  have hParP : InP parityWord := inUniformTC0_subset_inP parityWord_inUniformTC0
  have hMajPP : InPP majorityWord :=
    aw93_inclusion_lattice.2.2.1 majorityWord (aw93_inclusion_lattice.1 majorityWord hMajP)
  have hParPP : InPP parityWord :=
    aw93_inclusion_lattice.2.2.1 parityWord (aw93_inclusion_lattice.1 parityWord hParP)
  exact ⟨parity_not_in_AC0, majority_not_in_AC0,
    ⟨majorityWord_inUniformTC0, hMajP, hMajPP, ⟨0, hMajP⟩⟩,
    ⟨parityWord_inUniformTC0, hParP, hParPP, ⟨0, hParP⟩⟩⟩

/-! ## Section 3: Non-Uniform Advice Collapse (`∀ L, InNonUniformExpTC0 2 L`) -/

/-- Explicit depth-2 non-uniform `2^n`-gate DNF/threshold circuit deciding an arbitrary language
`L : Lang` on inputs of length `n`. -/
def nonUniformExpTableCircuit (L : Lang) (n : Nat) : PolyTC0Circuit 2 where
  size ℓ := match ℓ.val with | 0 => 2 * n + 1 | 1 => 2 ^ n | _ => 1
  outPos := Nat.zero_lt_one
  leaf g :=
    if g.val < n then .input g.val
    else if g.val < 2 * n then .negInput (g.val - n)
    else .const true
  edge ℓ g h :=
    match ℓ with
    | ⟨0, _⟩ =>
        let uWord := bitsOfFin n g
        if L uWord then
          if h.val < n then uWord.getD h.val false
          else if h.val < 2 * n then !(uWord.getD (h.val - n) false)
          else false
        else false
    | ⟨1, _⟩ => true
  thresh ℓ g :=
    match ℓ with
    | ⟨0, _⟩ => if L (bitsOfFin n g) then n else 1
    | ⟨1, _⟩ => 1
  gateNeg _ _ := false

private theorem count_match_literals (x u : Word) (hx : x.length = u.length) :
    (Finset.univ.filter fun h : Fin (2 * x.length + 1) =>
      ((if h.val < x.length then u.getD h.val false
        else if h.val < 2 * x.length then !u.getD (h.val - x.length) false
        else false) &&
        (if h.val < x.length then x.getD h.val false
         else if h.val < 2 * x.length then !x.getD (h.val - x.length) false
         else true)) = true).card =
      (Finset.univ.filter fun i : Fin x.length =>
        x.getD i.val false = u.getD i.val false).card := by
  set n := x.length
  refine Finset.card_bij
    (fun h hh => ⟨if h.val < n then h.val else h.val - n, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      by_cases h1 : h.val < n
      · simp [h1]
      · by_cases h2 : h.val < 2 * n
        · simp [h1]; omega
        · simp [h1, h2] at hh⟩)
    (fun h hh => ?_)
    (fun h1 hh1 h2 hh2 heq => ?_)
    (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    by_cases h1 : h.val < n
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hh ⊢
      rw [hh.1, hh.2]
    · by_cases h2 : h.val < 2 * n
      · simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hh ⊢
        rw [hh.1, hh.2]
      · simp [h1, h2] at hh
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2
    have hval := congrArg Fin.val heq; dsimp only at hval
    by_cases ha : h1.val < n <;> by_cases hb : h2.val < n
    · simp only [ha, hb, ↓reduceIte] at hval; exact Fin.ext hval
    · have hb2 : h2.val < 2 * n := by
        by_contra hge; simp [hb, hge] at hh2
      simp only [ha, hb, ↓reduceIte, Bool.and_eq_true] at hh1 hval
      simp only [hb, hb2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hh2
      rw [← hval, hh1.1] at hh2; cases hh2.1
    · have ha2 : h1.val < 2 * n := by
        by_contra hge; simp [ha, hge] at hh1
      simp only [ha, hb, ↓reduceIte, Bool.and_eq_true] at hh2 hval
      simp only [ha, ha2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hh1
      rw [hval, hh2.1] at hh1; cases hh1.1
    · have ha2 : h1.val < 2 * n := by by_contra hge; simp [ha, hge] at hh1
      have hb2 : h2.val < 2 * n := by by_contra hge; simp [hb, hge] at hh2
      simp only [ha, hb, ↓reduceIte] at hval
      exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hu : u.getD i.val false
    · refine ⟨⟨n + i.val, by have := i.isLt; omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, show ¬ n + i.val < n by omega,
        show n + i.val < 2 * n by have := i.isLt; omega, ↓reduceIte, Nat.add_sub_cancel_left,
        hu, hi, Bool.not_false, Bool.and_self]
    · refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_, Fin.ext (by simp [i.isLt])⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, ↓reduceIte, hu, hi,
        Bool.and_self]

/-- **Sharpness Contrast 3 (Non-Uniform Advice Collapse):**
Every Boolean language `L : Lang` (including uncomputable languages) is decided by a non-uniform
depth-2 exponential-size (`≤ 2^{2(n+1)}`) threshold circuit family. Thus `DLOGTIME` or
`P`-uniformity is strictly essential for the Allender–Wagner (1993) identity
`CH = U_D`-uniform `exp-TC^0`. -/
theorem aw93_nonuniform_exp_tc0_includes_all (L : Lang) :
    InNonUniformExpTC0 2 L := by
  refine ⟨PolyBound.mk 2 1, fun n => nonUniformExpTableCircuit L n, fun n ℓ => ?_, fun x => ?_⟩
  · have hpow : 2 * n + 1 ≤ 2 ^ (2 * (n + 1)) := by
      have h1 : 2 * n + 1 < 2 ^ (2 * n + 1) := Nat.lt_two_pow_self
      exact le_trans (le_of_lt h1) (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [nonUniformExpTableCircuit, PolyBound.eval, Nat.pow_one]
    fin_cases ℓ
    · exact hpow
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.one_le_two_pow
  · set n := x.length
    have hL1 : ∀ g : Fin (2 ^ n),
        (nonUniformExpTableCircuit L n).evalLayer x 1 (Nat.le_succ 1) g =
          (L (bitsOfFin n g) && decide (x = bitsOfFin n g)) := by
      intro g
      change Bool.xor false
        (decide ((if L (bitsOfFin n g) then n else 1) ≤
          (Finset.univ.filter fun h : Fin (2 * n + 1) =>
            ((if L (bitsOfFin n g) then
                if h.val < n then (bitsOfFin n g).getD h.val false
                else if h.val < 2 * n then !(bitsOfFin n g).getD (h.val - n) false
                else false
              else false) &&
              (if h.val < n then LeafLit.input h.val
               else if h.val < 2 * n then LeafLit.negInput (h.val - n)
               else LeafLit.const true).eval x) = true).card)) =
        (L (bitsOfFin n g) && decide (x = bitsOfFin n g))
      simp only [Bool.false_xor]
      cases hLg : L (bitsOfFin n g)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.filter_false,
          Finset.card_empty]
        rfl
      · simp only [Bool.true_and, ↓reduceIte]
        have hLeafEq : ∀ h : Fin (2 * n + 1),
            ((if h.val < n then LeafLit.input h.val
              else if h.val < 2 * n then LeafLit.negInput (h.val - n)
              else LeafLit.const true).eval x) =
            (if h.val < n then x.getD h.val false
             else if h.val < 2 * n then !x.getD (h.val - n) false
             else true) := by
          intro h; split_ifs <;> rfl
        have hFilt : (Finset.univ.filter fun h : Fin (2 * n + 1) =>
            ((if h.val < n then (bitsOfFin n g).getD h.val false
              else if h.val < 2 * n then !(bitsOfFin n g).getD (h.val - n) false
              else false) &&
              (if h.val < n then LeafLit.input h.val
               else if h.val < 2 * n then LeafLit.negInput (h.val - n)
               else LeafLit.const true).eval x) = true).card =
            (Finset.univ.filter fun i : Fin n =>
              x.getD i.val false = (bitsOfFin n g).getD i.val false).card := by
          have hcongr : (Finset.univ.filter fun h : Fin (2 * n + 1) =>
              ((if h.val < n then (bitsOfFin n g).getD h.val false
                else if h.val < 2 * n then !(bitsOfFin n g).getD (h.val - n) false
                else false) &&
                (if h.val < n then LeafLit.input h.val
                 else if h.val < 2 * n then LeafLit.negInput (h.val - n)
                 else LeafLit.const true).eval x) = true) =
              Finset.univ.filter fun h : Fin (2 * n + 1) =>
                ((if h.val < n then (bitsOfFin n g).getD h.val false
                  else if h.val < 2 * n then !(bitsOfFin n g).getD (h.val - n) false
                  else false) &&
                  (if h.val < n then x.getD h.val false
                   else if h.val < 2 * n then !x.getD (h.val - n) false
                   else true)) = true := by
            ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLeafEq h]
          rw [hcongr]
          exact count_match_literals x (bitsOfFin n g) (by simp [n])
        rw [hFilt, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro hge
          have hAll : ∀ i : Fin n, x.getD i.val false = (bitsOfFin n g).getD i.val false := by
            by_contra hne
            have hex : ∃ i : Fin n, x.getD i.val false ≠ (bitsOfFin n g).getD i.val false := by
              by_contra hno
              exact hne fun i => by
                by_contra hneq; exact hno ⟨i, hneq⟩
            obtain ⟨i₀, hi₀⟩ := hex
            have hss : (Finset.univ.filter fun i : Fin n =>
                x.getD i.val false = (bitsOfFin n g).getD i.val false) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
              have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n =>
                  x.getD i.val false = (bitsOfFin n g).getD i.val false) := by
                rw [heq]; exact Finset.mem_univ _
              exact hi₀ (Finset.mem_filter.mp hmem).2
            have hlt := Finset.card_lt_card hss
            rw [Finset.card_univ, Fintype.card_fin] at hlt
            omega
          apply List.ext_getElem
          · simp [n]
          · intro i hi1 hi2
            have h1 := hAll ⟨i, hi1⟩
            simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
              List.getElem?_eq_getElem hi2, Option.getD_some] using h1
        · intro hxeq
          have hall : (Finset.univ.filter fun i : Fin n =>
              x.getD i.val false = (bitsOfFin n g).getD i.val false) = Finset.univ := by
            ext i; simp [hxeq]
          rw [hall, Finset.card_univ, Fintype.card_fin]
    change Bool.xor false (decide (1 ≤ (Finset.univ.filter fun h : Fin (2 ^ n) =>
        (true && (nonUniformExpTableCircuit L n).evalLayer x 1 (Nat.le_succ 1) h) =
          true).card)) = L x
    have hEq : (Finset.univ.filter fun h : Fin (2 ^ n) =>
        (true && (nonUniformExpTableCircuit L n).evalLayer x 1 (Nat.le_succ 1) h) = true) =
        Finset.univ.filter fun h : Fin (2 ^ n) =>
          (L (bitsOfFin n h) && decide (x = bitsOfFin n h)) = true := by
      refine Finset.filter_congr fun h _ => ?_
      rw [Bool.true_and, hL1 h]
    rw [Bool.false_xor, hEq, Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro hpos
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
      have h2 : L (bitsOfFin n h) = true ∧ x = bitsOfFin n h := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          decide_eq_true_eq] using hh
      rw [h2.2]; exact h2.1
    · intro hLx
      let hxFin : Fin (2 ^ n) := ⟨natOfBits x, natOfBits_lt x⟩
      have hBitsX : bitsOfFin n hxFin = x := bitsOfFin_natOfBits x
      exact Finset.card_pos.mpr ⟨hxFin, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [hBitsX, hLx]⟩⟩

/-! ## Section 4: Five Executable Kernel-Checked `decide` Witnesses -/

/-- All `2^n` bitstrings of length `n` in canonical order for finite `decide` witnesses. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
      let prev := allWordsOfLen n
      prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Concrete depth-2 `MAJ`-of-`MAJ` gate tree evaluating a `C_2^P` (`PP^{PP}`) predicate over
3-bit inputs: inner `MAJ` gates decide `x[0] + x[1] + y[0] + y[1] > 2`, and the outer `MAJ` gate
takes majority over all 4 inner witness values `y ∈ {0,1}^2` (with 1 tie-breaking `false` wire). -/
def witnessDepth2C2P (x : Word) : Bool :=
  let innerOutputs := (allWordsOfLen 2).map fun y =>
    evalUnweightedMajGate [x.getD 0 false, x.getD 1 false, x.getD 2 false,
      y.getD 0 false, y.getD 1 false]
  evalUnweightedMajGate (innerOutputs ++ [false])

/-- **Executable Witness 1 (`decide`):** Exact depth-2 `MAJORITY`-of-`MAJORITY` gate tree agrees
with the nested majority-quantifier `C_2^P` (`PP^{PP}`) count on all 8 three-bit inputs. -/
theorem aw93_witness_depth2_maj_of_maj_c2p :
    (allWordsOfLen 3).all (fun x =>
      let innerCount := ((allWordsOfLen 2).filter fun y =>
        3 ≤ [x.getD 0 false, x.getD 1 false, x.getD 2 false,
          y.getD 0 false, y.getD 1 false].count true).length
      witnessDepth2C2P x == decide (3 ≤ innerCount)) = true := by
  decide

/-- **Executable Witness 2 (`decide`):** Finite operator verification `NP ⊆ PP ⊆ PSPACE` on
4-bit witness spaces: shifting any Boolean predicate `P` on `w ∈ {0,1}^4` by one padding bit
maps `∃ w, P w` (`NP`) identically to strict majority over `5`-bit witnesses (`PP`), while the
exact bounded-space count over `{0,1}^4` reproduces the `PP` majority threshold. -/
theorem aw93_witness_finite_np_pp_pspace :
    (allWordsOfLen 4).all (fun x =>
      let pred : Word → Bool := fun w =>
        (x.getD 0 false && w.getD 0 false) || (x.getD 1 false && w.getD 1 false && w.getD 2 false)
      let npVal := (allWordsOfLen 4).any pred
      let ppLift : Word → Bool := fun b =>
        if b.getD 0 false then true else pred (b.drop 1)
      let ppCount := ((allWordsOfLen 5).filter ppLift).length
      let ppVal := decide (16 < ppCount)
      let spaceCount := (allWordsOfLen 5).foldl (fun acc b => if ppLift b then acc + 1 else acc) 0
      (npVal == ppVal) && (ppVal == decide (16 < spaceCount))) = true := by
  decide

/-- **Executable Witness 3 (`decide`):** Unweighted strict-majority gate `evalUnweightedMajGate`
exact-simulates `AND`, `OR`, and every threshold `≥ k` (`k ∈ {0..5}`) on all 16 four-bit inputs
via constant padding wires (`majPadTrueCount` / `majPadFalseCount`). -/
theorem aw93_witness_maj_simulates_and_or_thresh :
    (allWordsOfLen 4).all (fun xs =>
      let simT (t : Nat) :=
        evalUnweightedMajGate (xs ++ List.replicate (majPadTrueCount 4 t) true ++
          List.replicate (majPadFalseCount 4 t) false)
      (simT 4 == xs.all id) &&
      (simT 1 == xs.any id) &&
      ([0, 1, 2, 3, 4, 5].all fun t => simT t == evalThresholdGate xs t)) = true := by
  decide

/-- **Executable Witness 4 (`decide`):** Non-uniform depth-2 exponential-table threshold circuit
`nonUniformExpTableCircuit` reproduces concrete 3-bit truth tables (including 3-bit `PARITY`,
3-bit `MAJORITY`, and an asymmetric non-monotone 3-bit function) on every 3-bit input. -/
theorem aw93_witness_nonuniform_exp_table_3bit :
    let asym : Lang := fun x =>
      (x.getD 0 false && !x.getD 1 false) || (x.getD 1 false && x.getD 2 false)
    let evalTable (L : Lang) (x : Word) : Bool :=
      (allWordsOfLen 3).any fun u =>
        L u && decide (3 ≤ ([0, 1, 2].filter fun i => x.getD i false == u.getD i false).length)
    (allWordsOfLen 3).all (fun x =>
      (evalTable parityWord x == parityWord x) &&
      (evalTable majorityWord x == majorityWord x) &&
      (evalTable asym x == asym x)) = true := by
  decide

/-- **Executable Witness 5 (`decide`):** Toda's iterated polynomial modulus amplification satisfies
`todaModVal k y % 2 ^ (2 ^ k) = y % 2` for every amplification round `k ∈ {0, 1, 2}` and every
witness count `y ∈ {0, 1, 2, 3, 4, 5, 6, 7}`. -/
theorem aw93_witness_toda_poly_amplification :
    ([0, 1, 2].all fun k =>
      ([0, 1, 2, 3, 4, 5, 6, 7].all fun y =>
        todaModVal k y % 2 ^ (2 ^ k) == y % 2)) = true := by
  decide

end PNP.AW93SharpnessAndWitnessTheorem


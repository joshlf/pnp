/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FriggstadGao15TreeUnsplittableFlowLPCore
import PNP.FriggstadGao15PrimalDualAndRankLP

/-!
# `Rank-LP` Lower Bound, Star Gap, Pure-`Rat` `LS_+^2`, & Leaf Attachment (`Friggstad & Gao 2015`)

Formalizes Section 4, Appendix B (`Lemma 8`), Appendix C (`Lemma 21` & `Lemma 9`), and Section 2.1
leaf-attachment preprocessing of Zachary Friggstad and Zhihan Gao, *"On Linear Programming
Relaxations for Unsplittable Flow in Trees"* (*APPROX/RANDOM 2015*, LIPIcs Vol. 40, pp. 265-283,
`doi:10.4230/LIPIcs.APPROX-RANDOM.2015.265`), using strictly zero-Mathlib Lean 4 core `Rat`:

1. **`T^h` Super-Constant `Compact-LP` & `Rank-LP` Lower Bound (`Section 1`):**
   - Complete `2^(h-1)`-ary rooted tree family `thInst h` (`h ≥ 2`) with `≤ 2^(h*h)` vertices.
   - **Lemma 17 (`lemma17_Th_compactLP_feasible`):** `x_i = 1/2` is `Compact-LP`-feasible with
     value `h / 2` (every pair of tasks is pair-feasible, making blocking constraints vacuous).
   - **Lemma 18 (`lemma18_Th_opt_le_two`):** Every feasible integer solution has weight `≤ 2`.
   - **Theorem 6 (`theorem6_rankLP_superconstant_gap`):** `Compact-LP` integrality gap `≥ h / 4`
     and `Rank-LP` integrality gap `≥ h / 36 = Ω(sqrt(log2 n))` via `Theorem 5`.
2. **`Lemma 8` Star Lower Bound (`Section 2`):**
   - `C(k + 1, 2)`-leaf star family proving `Compact-LP` integrality gap `≥ k / 2` (`starInstPaper`)
     and tightened `(k + 1) / 2` (`starInstFull`) for intersecting unit-weight `k-TreePacking`.
3. **Pure-`Rat` Lovász-Schrijver SDP `LS_+^2` Inclusion & `LS_+^1` Separation (`Section 3`):**
   - Pure-`Rat` `InHomogCone`, `IsRatPSD`, `InLS`, `InLSPlus`, `InLSPlus2`.
   - **Lemma 21 (`lemma21_lsPlus_ls_clique_ineq`, `lemma21_lsPlus2_clique_ineq`):** Every
     `x ∈ LS_+(LS(Nat-LP))` (hence `LS_+^2(Nat-LP)`) satisfies all pairwise-infeasible clique
     inequalities `∑_{i ∈ S} x_i ≤ 1`.
   - **Lemma 9 (`lemma9_lsPlus2_integrality_gap`, `lemma9_lsPlus2_ufp_gap`):**
     `LS_+^2(Nat-LP) ⊆ Compact-LP` and inherited integrality-gap upper bounds (`Theorems 4, 5, 7, 20`).
   - **Strict `LS_+^1` Counterexample (`ls1_strict_counterexample`):** 3-task single-edge instance
     separating `LS_+^1(Nat-LP)` from `Compact-LP` and `LS_+^2(Nat-LP)` via a rational SoS certificate.
4. **Section 2.1 Leaf-Attachment Preprocessing (`Section 4`):**
   - Single-step leaf attachment `attachOneLeaf`, full LP/integer equivalence `attachOneLeaf_equiv`,
     and non-leaf load-discontinuity witness `nonLeafLoadInst_witness`.
-/

set_option autoImplicit false

namespace PNP.FriggstadGao15RankLPLowerBoundAndLSPlus

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

open PNP.FriggstadGao15TreeUnsplittableFlowLPCore
open PNP.FriggstadGao15PrimalDualAndRankLP

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

private theorem rat_one_cast : ((1 : Nat) : Rat) = 1 := rfl
private theorem rat_two_cast : ((2 : Nat) : Rat) = 2 := rfl

private theorem rat_nat_add (a b : Nat) : (a : Rat) + (b : Rat) = ((a + b : Nat) : Rat) :=
  (Rat.natCast_add a b).symm

private theorem rat_nat_mul (a b : Nat) : (a : Rat) * (b : Rat) = ((a * b : Nat) : Rat) :=
  (Rat.natCast_mul a b).symm

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  have h0 : -(0 : Rat) = 0 := by decide
  rw [Rat.sub_eq_add_neg, h0, Rat.add_zero]

private theorem pathTree_isAnc_bool (m : Nat) (u v : Fin (m + 1)) :
    (pathTree m).isAnc u v = decide (u.val ≤ v.val) :=
  Bool.eq_iff_iff.mpr ((pathTree_isAnc u v).trans (Iff.of_eq decide_eq_true_eq.symm))

private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  simpa [Rat.one_mul] using Rat.mul_inv_cancel (1 : Rat) (by decide)

private theorem rat_div_one (a : Rat) : a / 1 = a := by
  rw [Rat.div_def, rat_inv_one, Rat.mul_one]

private theorem rat_half_add_half : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
  rw [Rat.div_def, ← Rat.add_mul, rat_one_add_one, Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero]

private theorem rat_sub_nonneg_iff {a b : Rat} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h; have h1 := (Rat.add_le_add_right (c := b)).mpr h
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-b) b,
      Rat.add_neg_cancel, Rat.add_zero] at h1
  · intro h; have h1 := (Rat.add_le_add_right (c := -b)).mpr h
    rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_neg_mul (a b : Rat) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← Rat.add_mul, Rat.add_comm (-a) a, Rat.add_neg_cancel, Rat.zero_mul]
  calc (-a) * b = (-a) * b + (a * b + -(a * b)) := by rw [Rat.add_neg_cancel, Rat.add_zero]
    _ = ((-a) * b + a * b) + -(a * b) := by rw [Rat.add_assoc]
    _ = -(a * b) := by rw [h, Rat.zero_add]

private theorem rat_mul_neg (a b : Rat) : a * (-b) = -(a * b) := by
  rw [Rat.mul_comm, rat_neg_mul, Rat.mul_comm]

private theorem rat_neg_neg (a : Rat) : -(-a) = a := by
  calc -(-a) = -(-a) + (-a + a) := by rw [Rat.add_comm (-a) a, Rat.add_neg_cancel, Rat.add_zero]
    _ = (-(-a) + -a) + a := by rw [Rat.add_assoc]
    _ = a := by rw [Rat.add_comm (-(-a)) (-a), Rat.add_neg_cancel, Rat.zero_add]

private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      have h1 := (Rat.add_le_add_right (c := -a)).mpr (Rat.le_of_lt (Rat.not_le.mp h))
      rwa [Rat.add_neg_cancel, Rat.zero_add] at h1
    have heq : (-a) * (-a) = a * a := by rw [rat_neg_mul, rat_mul_neg, rat_neg_neg]
    rw [← heq]; exact Rat.mul_nonneg hneg hneg

private theorem rat_add_sw (u v w : Rat) : u + (v + w) = v + (u + w) := by
  rw [← Rat.add_assoc, Rat.add_comm u v, Rat.add_assoc]

/-! ## Section 1: `T^h` Construction, `Lemma 17`, `Lemma 18`, & `Theorem 6` -/

/-- Branching factor `B(h) = 2^(h - 1)` of the `T^h` bad-instance family (`Section 4`). -/
def thBranch (h : Nat) : Nat := 2 ^ (h - 1)

/-- Cumulative count `1 + B + ... + B^(d - 1)` of non-root vertices in depths `0 .. d - 1`. -/
def thPrefix (B : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => thPrefix B d + B ^ d

/-- Total number of edges (and tasks) in `T^h`. -/
def thEdges (h : Nat) : Nat := thPrefix (thBranch h) h

/-- Depth `0 .. h - 1` of edge/non-root index `e` in a `B`-ary heap-indexed tree. -/
def thDepth (B : Nat) (e : Nat) : Nat :=
  if he : e = 0 then 0
  else if hB : 0 < B then
    have : (e - 1) / B < e := Nat.lt_of_le_of_lt (Nat.div_le_self (e - 1) B) (by omega)
    1 + thDepth B ((e - 1) / B)
  else 0
termination_by e

private theorem thBranch_ge_two {h : Nat} (hh : 2 ≤ h) : 2 ≤ thBranch h := by
  simpa [thBranch] using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ h - 1)

private theorem thPrefix_succ_eq (B d : Nat) : thPrefix B (d + 1) = 1 + B * thPrefix B d := by
  induction d with
  | zero => simp [thPrefix]
  | succ d ih =>
      simp only [thPrefix] at ih ⊢
      rw [ih, Nat.pow_succ, Nat.mul_comm (B ^ d) B, Nat.add_assoc, ← Nat.mul_add, ih]

private theorem thPrefix_geom {B : Nat} (hB : 1 ≤ B) (d : Nat) :
    (B - 1) * thPrefix B d + 1 = B ^ d := by
  induction d with
  | zero => simp [thPrefix]
  | succ d ih =>
      simp only [thPrefix, Nat.mul_add, Nat.pow_succ]
      have h1 : (B - 1) * B ^ d + B ^ d = B ^ d * B := by
        calc (B - 1) * B ^ d + B ^ d = (B - 1) * B ^ d + 1 * B ^ d := by rw [Nat.one_mul]
          _ = (B - 1 + 1) * B ^ d := by rw [Nat.add_mul]
          _ = B * B ^ d := by rw [Nat.sub_add_cancel hB]
          _ = B ^ d * B := Nat.mul_comm _ _
      omega

private theorem thPrefix_mono {B a b : Nat} (hab : a ≤ b) : thPrefix B a ≤ thPrefix B b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact Nat.le_refl _
  | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (by simp [thPrefix])

/-- **Vertex Count Bound (`Section 4`):** `T^h` has at most `2^(h * h)` vertices (`h ≥ sqrt(log2 n)`). -/
theorem thEdges_succ_le {h : Nat} (hh : 2 ≤ h) : thEdges h + 1 ≤ 2 ^ (h * h) := by
  have hB : 2 ≤ thBranch h := thBranch_ge_two hh
  have hgeom := thPrefix_geom (B := thBranch h) (by omega) h
  have hmul : thEdges h ≤ (thBranch h - 1) * thEdges h := by
    simpa [Nat.one_mul] using Nat.mul_le_mul_right (thEdges h) (by omega : 1 ≤ thBranch h - 1)
  have hle1 : thEdges h + 1 ≤ (thBranch h) ^ h := by unfold thEdges at hmul ⊢; omega
  have hpow : (thBranch h) ^ h = 2 ^ ((h - 1) * h) := by unfold thBranch; rw [← Nat.pow_mul]
  rw [hpow] at hle1
  exact Nat.le_trans hle1 (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right h (by omega)))

private theorem thDepth_eq_iff {B : Nat} (hB : 0 < B) (d e : Nat) :
    thDepth B e = d ↔ thPrefix B d ≤ e ∧ e < thPrefix B (d + 1) := by
  induction d generalizing e with
  | zero =>
      rw [thDepth.eq_def]
      by_cases he : e = 0
      · subst he; simp [thPrefix]
      · simp only [he, ↓reduceDIte, hB, thPrefix, Nat.pow_zero]; omega
  | succ d ih =>
      rw [thDepth.eq_def, thPrefix_succ_eq B d, thPrefix_succ_eq B (d + 1)]
      by_cases he : e = 0
      · subst he; simp
      · simp only [he, ↓reduceDIte, hB]
        have hstep : 1 + thDepth B ((e - 1) / B) = d + 1 ↔ thDepth B ((e - 1) / B) = d := by omega
        rw [hstep, ih ((e - 1) / B), Nat.le_div_iff_mul_le hB, Nat.div_lt_iff_lt_mul hB,
          Nat.mul_comm (thPrefix B d), Nat.mul_comm (thPrefix B (d + 1))]
        omega

private theorem thDepth_lt {B h e : Nat} (hB : 0 < B) (he : e < thPrefix B h) : thDepth B e < h := by
  have hhi := ((thDepth_eq_iff hB (thDepth B e) e).mp rfl).1
  by_cases hlt : thDepth B e < h
  · exact hlt
  · have := thPrefix_mono (B := B) (a := h) (b := thDepth B e) (by omega); omega

private theorem thDepth_parent {B e : Nat} (hB : 0 < B) (he : 0 < e) :
    thDepth B ((e - 1) / B) + 1 = thDepth B e := by
  rw [thDepth.eq_def (e := e)]
  have hne : e ≠ 0 := by omega
  simp only [hne, ↓reduceDIte, hB]; omega

private theorem thDepth_child {B e j : Nat} (hj : j < B) :
    thDepth B (B * e + 1 + j) = thDepth B e + 1 := by
  have hB : 0 < B := by omega
  rw [← thDepth_parent hB (by omega : 0 < B * e + 1 + j)]
  have hdiv : (B * e + 1 + j - 1) / B = e := by
    have heq : B * e + 1 + j - 1 = j + e * B := by rw [Nat.mul_comm B e]; omega
    rw [heq, Nat.add_mul_div_right j e hB, Nat.div_eq_of_lt hj, Nat.zero_add]
  rw [hdiv]

/-- Rooted tree `T^h`: root `0` connected to `v_1 = 1`, followed by a complete `2^(h - 1)`-ary
tree of height `h - 1` in `B`-ary heap order. -/
def thTree (h : Nat) : RootedTree (thEdges h) where
  parent e :=
    if he : e.val = 0 then 0
    else ⟨(e.val - 1) / thBranch h + 1, by
      have := Nat.div_le_self (e.val - 1) (thBranch h); have := e.isLt; omega⟩
  parent_lt e := by
    by_cases he : e.val = 0
    · simp [he]
    · simp only [he, ↓reduceDIte]; have := Nat.div_le_self (e.val - 1) (thBranch h); omega

private theorem thTree_isAnc_one {h : Nat} (i : Fin (thEdges h)) :
    (thTree h).isAnc ⟨1, by have := i.isLt; omega⟩ i.succ = true := by
  have haux : ∀ n : Nat, ∀ i : Fin (thEdges h), i.val = n →
      (thTree h).isAnc ⟨1, by have := i.isLt; omega⟩ i.succ = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro i hi
        by_cases h0 : i.val = 0
        · have heq : i.succ = ⟨1, by have := i.isLt; omega⟩ := Fin.ext (by simp [h0])
          rw [heq]; exact (thTree h).isAnc_refl _
        · have hne : (⟨1, by have := i.isLt; omega⟩ : Fin (thEdges h + 1)) ≠ i.succ := fun eq => by
            have := congrArg Fin.val eq; simp at this; omega
          rw [(thTree h).isAnc_ne_pos hne (Nat.succ_pos i.val)]
          have hidx : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (thEdges h)) = i := Fin.ext (by simp)
          rw [hidx]
          let p : Fin (thEdges h) := ⟨(i.val - 1) / thBranch h, by
            have := Nat.div_le_self (i.val - 1) (thBranch h); have := i.isLt; omega⟩
          have hpar : (thTree h).parent i = p.succ := Fin.ext (by simp [thTree, h0, p])
          rw [hpar]
          have hlt : p.val < n := by
            have := Nat.div_le_self (i.val - 1) (thBranch h); dsimp only [p]; omega
          exact ih p.val hlt p rfl
  exact haux i.val i rfl

private theorem thTree_isAnc_depth_le {h : Nat} (hh : 2 ≤ h) {e i : Fin (thEdges h)}
    (hanc : (thTree h).isAnc e.succ i.succ = true) :
    thDepth (thBranch h) e.val ≤ thDepth (thBranch h) i.val ∧
    (i ≠ e → thDepth (thBranch h) e.val + 1 ≤ thDepth (thBranch h) i.val) := by
  have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
  have haux : ∀ n : Nat, ∀ i : Fin (thEdges h), i.val = n → (thTree h).isAnc e.succ i.succ = true →
      thDepth (thBranch h) e.val ≤ thDepth (thBranch h) i.val ∧
      (i ≠ e → thDepth (thBranch h) e.val + 1 ≤ thDepth (thBranch h) i.val) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro i hi hanc
        by_cases hie : i = e
        · subst hie; exact ⟨Nat.le_refl _, fun hne => absurd rfl hne⟩
        · have hne : e.succ ≠ i.succ := fun h' => hie (Fin.ext (Nat.succ.inj (congrArg Fin.val h')).symm)
          have hi0 : 0 < i.val := by
            have hle := (thTree h).isAnc_le hanc
            have : i.val ≠ e.val := fun h' => hie (Fin.ext h')
            simp only [Fin.val_succ] at hle; omega
          rw [(thTree h).isAnc_ne_pos hne (Nat.succ_pos i.val)] at hanc
          have hidx : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (thEdges h)) = i := Fin.ext (by simp)
          rw [hidx] at hanc
          let p : Fin (thEdges h) := ⟨(i.val - 1) / thBranch h, by
            have := Nat.div_le_self (i.val - 1) (thBranch h); have := i.isLt; omega⟩
          have hpar : (thTree h).parent i = p.succ := Fin.ext (by simp [thTree, Nat.ne_of_gt hi0, p])
          rw [hpar] at hanc
          have hlt : p.val < n := by
            have := Nat.div_le_self (i.val - 1) (thBranch h); dsimp only [p]; omega
          have hih := (ih p.val hlt p rfl hanc).1
          have hdp : thDepth (thBranch h) p.val + 1 = thDepth (thBranch h) i.val := thDepth_parent hB hi0
          exact ⟨by omega, fun _ => by omega⟩
  exact haux i.val i rfl hanc

private def thChild {h : Nat} (hh : 2 ≤ h) (e : Fin (thEdges h))
    (hd : thDepth (thBranch h) e.val + 1 < h) (j : Fin (thBranch h)) : Fin (thEdges h) :=
  ⟨thBranch h * e.val + 1 + j.val, by
    have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
    have hlt := ((thDepth_eq_iff hB (thDepth (thBranch h) e.val) e.val).mp rfl).2
    have hmul : thBranch h * e.val + 1 + j.val < thPrefix (thBranch h) (thDepth (thBranch h) e.val + 2) := by
      rw [thPrefix_succ_eq (thBranch h) (thDepth (thBranch h) e.val + 1)]
      have h1 : thBranch h * (e.val + 1) ≤ thBranch h * thPrefix (thBranch h) (thDepth (thBranch h) e.val + 1) :=
        Nat.mul_le_mul_left (thBranch h) (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1; have := j.isLt; omega
    exact Nat.lt_of_lt_of_le hmul (thPrefix_mono (by omega))⟩

private theorem thChild_parent {h : Nat} (hh : 2 ≤ h) (e : Fin (thEdges h))
    (hd : thDepth (thBranch h) e.val + 1 < h) (j : Fin (thBranch h)) :
    (thTree h).parent (thChild hh e hd j) = e.succ := by
  have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
  have hdiv : (thBranch h * e.val + 1 + j.val - 1) / thBranch h = e.val := by
    have heq : thBranch h * e.val + 1 + j.val - 1 = j.val + e.val * thBranch h := by
      rw [Nat.mul_comm (thBranch h) e.val]; omega
    rw [heq, Nat.add_mul_div_right j.val e.val hB, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hne : thBranch h * e.val + 1 + j.val ≠ 0 := by omega
  apply Fin.ext; simp only [thTree, Fin.val_succ, thChild, hne, ↓reduceDIte, hdiv]

private theorem thChild_exists_of_strict_anc {h : Nat} (hh : 2 ≤ h) {e i : Fin (thEdges h)}
    (hd : thDepth (thBranch h) e.val + 1 < h)
    (hanc : (thTree h).isAnc e.succ i.succ = true) (hne : i ≠ e) :
    ∃ j : Fin (thBranch h), (thTree h).isAnc (thChild hh e hd j).succ i.succ = true := by
  have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
  have haux : ∀ n : Nat, ∀ i : Fin (thEdges h), i.val = n →
      (thTree h).isAnc e.succ i.succ = true → i ≠ e →
      ∃ j : Fin (thBranch h), (thTree h).isAnc (thChild hh e hd j).succ i.succ = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro i hi hanc hne
        have hi0 : 0 < i.val := by
          have hle := (thTree h).isAnc_le hanc
          have : i.val ≠ e.val := fun h' => hne (Fin.ext h')
          simp only [Fin.val_succ] at hle; omega
        let p : Fin (thEdges h) := ⟨(i.val - 1) / thBranch h, by
          have := Nat.div_le_self (i.val - 1) (thBranch h); have := i.isLt; omega⟩
        have hpar : (thTree h).parent i = p.succ := Fin.ext (by simp [thTree, Nat.ne_of_gt hi0, p])
        by_cases hpe : p = e
        · refine ⟨⟨(i.val - 1) % thBranch h, Nat.mod_lt _ hB⟩, ?_⟩
          have hieq : thChild hh e hd ⟨(i.val - 1) % thBranch h, Nat.mod_lt _ hB⟩ = i := by
            apply Fin.ext; dsimp only [thChild]
            have hdiv : e.val = (i.val - 1) / thBranch h := (congrArg Fin.val hpe).symm
            have hdm := Nat.div_add_mod (i.val - 1) (thBranch h)
            rw [hdiv]; omega
          rw [hieq]; exact (thTree h).isAnc_refl _
        · have hne_s : e.succ ≠ i.succ := fun h' => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h')).symm)
          rw [(thTree h).isAnc_ne_pos hne_s (Nat.succ_pos i.val)] at hanc
          have hidx : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (thEdges h)) = i := Fin.ext (by simp)
          rw [hidx, hpar] at hanc
          have hlt : p.val < n := by
            have := Nat.div_le_self (i.val - 1) (thBranch h); dsimp only [p]; omega
          obtain ⟨j, hj⟩ := ih p.val hlt p rfl hanc hpe
          exact ⟨j, (thTree h).isAnc_trans hj (hpar ▸ (thTree h).isAnc_parent i)⟩
  exact haux i.val i rfl hanc hne

private theorem thChild_disjoint {h : Nat} (hh : 2 ≤ h) {e : Fin (thEdges h)}
    (hd : thDepth (thBranch h) e.val + 1 < h) {j₁ j₂ : Fin (thBranch h)} (hne : j₁ ≠ j₂)
    (i : Fin (thEdges h)) :
    ¬ ((thTree h).isAnc (thChild hh e hd j₁).succ i.succ = true ∧
       (thTree h).isAnc (thChild hh e hd j₂).succ i.succ = true) := by
  rintro ⟨h1, h2⟩
  have hcn : thChild hh e hd j₁ ≠ thChild hh e hd j₂ := fun eq => by
    have := congrArg Fin.val eq; dsimp only [thChild] at this; exact hne (Fin.ext (by omega))
  have hd1 : thDepth (thBranch h) (thChild hh e hd j₁).val = thDepth (thBranch h) e.val + 1 :=
    thDepth_child j₁.isLt
  have hd2 : thDepth (thBranch h) (thChild hh e hd j₂).val = thDepth (thBranch h) e.val + 1 :=
    thDepth_child j₂.isLt
  rcases (thTree h).isAnc_total_of_common h1 h2 with hc | hc
  · have := (thTree_isAnc_depth_le hh hc).2 (Ne.symm hcn); omega
  · have := (thTree_isAnc_depth_le hh hc).2 hcn; omega

/-- The bad `UFP-tree` instance `T^h` (`Section 4`): for each non-root vertex `v` at depth `d`
(paper level `k = d + 1`), edge capacity is `2^(h*(h-d))`, task `v` routes from `v` to root `0`
with demand `2^(h*(h-d)) - 2^(h*(h-1-d))` and weight `1 / B^d`. -/
def thInst (h : Nat) : UFPTreeInst where
  m := thEdges h
  n := thEdges h
  tree := thTree h
  cap e := ((2 ^ (h * (h - thDepth (thBranch h) e.val)) : Nat) : Rat)
  cap_nonneg _ := Rat.natCast_nonneg
  s i := i.succ
  t _ := 0
  demand i :=
    ((2 ^ (h * (h - thDepth (thBranch h) i.val)) -
      2 ^ (h * (h - 1 - thDepth (thBranch h) i.val)) : Nat) : Rat)
  demand_nonneg _ := Rat.natCast_nonneg
  weight i := (1 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) i.val) : Nat) : Rat)
  weight_nonneg _ := rat_div_nonneg (by decide) Rat.natCast_nonneg

/-- On `thInst h`, task `i` spans edge `e` iff `e.succ` is an ancestor of `i.succ`. -/
theorem thInst_span (h : Nat) (i e : Fin (thEdges h)) :
    (thInst h).toTreePacking.span i e = (thTree h).isAnc e.succ i.succ := by
  have hsp := (thInst h).toTreePacking_span i e
  change (thInst h).toTreePacking.span i e = (thTree h).edgeInPath i.succ 0 e at hsp
  rw [hsp]; exact (thTree h).edgeInPath_zero i.succ e

/-- Every task of `thInst h` spans the root `0`. -/
theorem thInst_intersecting (h : Nat) : (thInst h).toTreePacking.IsIntersectingAt 0 := fun _ =>
  (thTree h).vertInSubtree_of_mem
    (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every singleton task of `thInst h` fits on every edge it spans. -/
theorem thInst_singletonFeasible {h : Nat} (hh : 2 ≤ h) :
    (thInst h).toTreePacking.IsSingletonFeasible := fun i e hsp => by
  change (thInst h).toTreePacking.span i e = true at hsp
  rw [thInst_span h i e] at hsp
  have hd := (thTree_isAnc_depth_le hh hsp).1
  apply Rat.natCast_le_natCast.mpr
  exact Nat.le_trans (Nat.sub_le _ _)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left h (Nat.sub_le_sub_left hd h)))

/-- Every pair of distinct tasks in `thInst h` is pair-feasible (`Lemma 17` blocking vacuity). -/
theorem thInst_pairFeasible {h : Nat} (hh : 2 ≤ h) {i j : Fin (thEdges h)} (hne : i ≠ j) :
    (thInst h).toTreePacking.PairFeasible i j := fun e hsi hsj => by
  change (thInst h).toTreePacking.span i e = true at hsi
  change (thInst h).toTreePacking.span j e = true at hsj
  rw [thInst_span h i e] at hsi; rw [thInst_span h j e] at hsj
  have hdi := thTree_isAnc_depth_le hh hsi; have hdj := thTree_isAnc_depth_le hh hsj
  have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
  have hde_lt : thDepth (thBranch h) e.val < h := thDepth_lt hB e.isLt
  have hdem_le : ∀ t : Fin (thEdges h), thDepth (thBranch h) e.val + 1 ≤ thDepth (thBranch h) t.val →
      2 ^ (h * (h - thDepth (thBranch h) t.val)) - 2 ^ (h * (h - 1 - thDepth (thBranch h) t.val)) ≤
      2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) := fun t hdt =>
    Nat.le_trans (Nat.sub_le _ _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left h (by omega)))
  have h2le : 2 * 2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) ≤
      2 ^ (h * (h - thDepth (thBranch h) e.val)) := by
    rw [Nat.mul_comm 2, ← Nat.pow_succ]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : h - thDepth (thBranch h) e.val = (h - 1 - thDepth (thBranch h) e.val) + 1 := by omega
    rw [this, Nat.mul_add, Nat.mul_one]; omega
  have hdem_self : ∀ t : Fin (thEdges h), thDepth (thBranch h) e.val ≤ thDepth (thBranch h) t.val →
      2 ^ (h * (h - thDepth (thBranch h) t.val)) - 2 ^ (h * (h - 1 - thDepth (thBranch h) t.val)) ≤
      2 ^ (h * (h - thDepth (thBranch h) e.val)) - 2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) := fun t hdt => by
    by_cases hgt : thDepth (thBranch h) e.val + 1 ≤ thDepth (thBranch h) t.val
    · have := hdem_le t hgt; omega
    · have heq : thDepth (thBranch h) t.val = thDepth (thBranch h) e.val := by omega
      rw [heq]; exact Nat.le_refl _
  show ((_ : Nat) : Rat) + ((_ : Nat) : Rat) ≤ ((_ : Nat) : Rat)
  rw [← Rat.natCast_add]; apply Rat.natCast_le_natCast.mpr
  by_cases hie : i = e
  · have h1 := hdem_self i hdi.1; have h2 := hdem_le j (hdj.2 fun h' => hne (hie.trans h'.symm)); omega
  · have h1 := hdem_le i (hdi.2 hie); have h2 := hdem_self j hdj.1; omega

private theorem countP_finRange_interval (N a b : Nat) (hab : a ≤ b) (hbN : b ≤ N) :
    (List.finRange N).countP (fun i => decide (a ≤ i.val ∧ i.val < b)) = b - a := by
  induction N generalizing b with
  | zero =>
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; rfl
  | succ N ih =>
      rw [List.finRange_succ_last, List.countP_append, List.countP_map]
      simp only [List.countP_cons, List.countP_nil, Fin.val_last]
      have hcongr : ∀ c, (List.finRange N).countP
          ((fun i : Fin (N + 1) => decide (a ≤ i.val ∧ i.val < c)) ∘ Fin.castSucc) =
          (List.finRange N).countP (fun i => decide (a ≤ i.val ∧ i.val < min c N)) := fun c => by
        clear ih hab hbN
        induction List.finRange N with
        | nil => rfl
        | cons x xs ihx =>
            simp only [List.countP_cons, Function.comp_apply, Fin.val_castSucc]
            have hx : decide (a ≤ x.val ∧ x.val < c) = decide (a ≤ x.val ∧ x.val < min c N) := by
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
              have := x.isLt; by_cases h : c ≤ N
              · rw [Nat.min_eq_left h]
              · rw [Nat.min_eq_right (by omega)]; omega
            simp only [hx, ihx]
      by_cases hb : b ≤ N
      · have hnot : ¬ (a ≤ N ∧ N < b) := by omega
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hcongr b, Nat.min_eq_left hb]; exact ih b hab hb
      · have hbeq : b = N + 1 := by omega
        subst hbeq
        by_cases ha : a ≤ N
        · have hyes : decide (a ≤ N ∧ N < N + 1) = true := decide_eq_true (by omega)
          simp only [hyes, ↓reduceIte, Nat.zero_add]
          rw [hcongr (N + 1), Nat.min_eq_right (by omega), ih N ha (Nat.le_refl N)]; omega
        · have haeq : a = N + 1 := by omega
          subst haeq
          have hnot : ¬ (N + 1 ≤ N ∧ N < N + 1) := by omega
          simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_self]
          have hz : ∀ l : List (Fin N),
              l.countP ((fun i : Fin (N + 1) => decide (N + 1 ≤ i.val ∧ i.val < N + 1)) ∘ Fin.castSucc) = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ihx =>
                have hf : decide (N + 1 ≤ x.castSucc.val ∧ x.castSucc.val < N + 1) = false :=
                  decide_eq_false (by simp only [Fin.val_castSucc]; have := x.isLt; omega)
                simp only [List.countP_cons, Function.comp_apply, hf, Bool.false_eq_true, ↓reduceIte,
                  Nat.add_zero, ihx]
          exact hz _

private theorem thInst_weight_sum_prefix {h : Nat} (hh : 2 ≤ h) (d : Nat) (hd : d ≤ h) :
    ratListSum (List.finRange (thEdges h))
      (fun i => if i.val < thPrefix (thBranch h) d then (thInst h).weight i else 0) = (d : Rat) := by
  have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
  induction d with
  | zero => exact ratListSum_eq_zero_of_forall fun _ _ => by simp [thPrefix]
  | succ d ih =>
      have hmono := thPrefix_mono (B := thBranch h) (Nat.le_succ d)
      have hsplit : ratListSum (List.finRange (thEdges h))
          (fun i => if i.val < thPrefix (thBranch h) (d + 1) then (thInst h).weight i else 0) =
          ratListSum (List.finRange (thEdges h))
            (fun i => if i.val < thPrefix (thBranch h) d then (thInst h).weight i else 0) +
          ratListSum (List.finRange (thEdges h))
            (fun i => if thPrefix (thBranch h) d ≤ i.val ∧ i.val < thPrefix (thBranch h) (d + 1)
              then (thInst h).weight i else 0) := by
        rw [← ratListSum_add]; refine ratListSum_congr fun i _ => ?_
        by_cases h1 : i.val < thPrefix (thBranch h) d
        · have h2 : i.val < thPrefix (thBranch h) (d + 1) := Nat.lt_of_lt_of_le h1 hmono
          have h3 : ¬ (thPrefix (thBranch h) d ≤ i.val) := by omega
          simp only [h1, h2, h3, false_and, ↓reduceIte, Rat.add_zero]
        · by_cases h2 : i.val < thPrefix (thBranch h) (d + 1)
          · have h3 : thPrefix (thBranch h) d ≤ i.val := by omega
            simp only [h1, h2, h3, and_self, ↓reduceIte, Rat.zero_add]
          · simp only [h1, h2, and_false, ↓reduceIte, Rat.add_zero]
      rw [hsplit, ih (by omega)]
      have hlayer : ratListSum (List.finRange (thEdges h))
          (fun i => if thPrefix (thBranch h) d ≤ i.val ∧ i.val < thPrefix (thBranch h) (d + 1)
            then (thInst h).weight i else 0) = 1 := by
        have hconst : ratListSum (List.finRange (thEdges h))
            (fun i => if thPrefix (thBranch h) d ≤ i.val ∧ i.val < thPrefix (thBranch h) (d + 1)
              then (thInst h).weight i else 0) =
            ratListSum (List.finRange (thEdges h))
              (fun i => (if decide (thPrefix (thBranch h) d ≤ i.val ∧
                  i.val < thPrefix (thBranch h) (d + 1)) then (1 : Rat) else 0) *
                ((1 : Rat) / (((thBranch h) ^ d : Nat) : Rat))) :=
          ratListSum_congr fun i _ => by
            by_cases hc : thPrefix (thBranch h) d ≤ i.val ∧ i.val < thPrefix (thBranch h) (d + 1)
            · have hdep := (thDepth_eq_iff hB d i.val).mpr hc
              simp only [hc.1, hc.2, and_self, decide_true, ↓reduceIte, Rat.one_mul]
              dsimp only [thInst]; rw [hdep]
            · have hd0 : decide (thPrefix (thBranch h) d ≤ i.val ∧ i.val < thPrefix (thBranch h) (d + 1)) = false :=
                decide_eq_false hc
              split
              · next h => exact absurd h hc
              · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Rat.zero_mul]
        rw [hconst, ← ratListSum_mul_right, ratListSum_countP,
          countP_finRange_interval (thEdges h) (thPrefix (thBranch h) d) (thPrefix (thBranch h) (d + 1))
            hmono (thPrefix_mono hd)]
        have hdiff : thPrefix (thBranch h) (d + 1) - thPrefix (thBranch h) d = (thBranch h) ^ d := by
          simp [thPrefix]
        rw [hdiff, Rat.div_def, Rat.one_mul]
        exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos hB)))
      rw [hlayer, Rat.natCast_add, rat_one_cast]

private theorem thInst_subSum_children {h : Nat} (hh : 2 ≤ h) (e : Fin (thEdges h))
    (hd : thDepth (thBranch h) e.val + 1 < h) (f : Fin (thEdges h) → Rat) :
    ratListSum (List.finRange (thEdges h))
      (fun i => if (thTree h).isAnc e.succ i.succ then f i else 0) =
    f e + ratListSum (List.finRange (thBranch h))
      (fun j => ratListSum (List.finRange (thEdges h))
        (fun i => if (thTree h).isAnc (thChild hh e hd j).succ i.succ then f i else 0)) := by
  rw [ratListSum_split_mem (List.nodup_finRange (thEdges h)) _ (List.mem_finRange e)]
  simp only [(thTree h).isAnc_refl, ↓reduceIte]
  congr 1; rw [ratListSum_swap]
  refine ratListSum_congr fun i _ => ?_
  by_cases hie : i = e
  · subst hie; simp only [↓reduceIte]; symm
    refine ratListSum_eq_zero_of_forall fun j _ => ?_
    have hf : (thTree h).isAnc (thChild hh i hd j).succ i.succ = false := by
      cases hc : (thTree h).isAnc (thChild hh i hd j).succ i.succ
      · rfl
      · have h1 := (thTree_isAnc_depth_le hh hc).1
        have h2 : thDepth (thBranch h) (thChild hh i hd j).val = thDepth (thBranch h) i.val + 1 :=
          thDepth_child j.isLt
        omega
    simp [hf]
  · simp only [hie, ↓reduceIte]
    cases hanc : (thTree h).isAnc e.succ i.succ
    · symm; refine ratListSum_eq_zero_of_forall fun j _ => ?_
      have hf : (thTree h).isAnc (thChild hh e hd j).succ i.succ = false := by
        cases hc : (thTree h).isAnc (thChild hh e hd j).succ i.succ
        · rfl
        · have htr := (thTree h).isAnc_trans
            ((thChild_parent hh e hd j) ▸ (thTree h).isAnc_parent (thChild hh e hd j)) hc
          rw [htr] at hanc; cases hanc
      simp [hf]
    · obtain ⟨j₀, hj₀⟩ := thChild_exists_of_strict_anc hh hd hanc hie
      symm; rw [ratListSum_eq_single (List.nodup_finRange (thBranch h)) (List.mem_finRange j₀)]
      · simp [hj₀]
      · intro j _ hjne
        have hf : (thTree h).isAnc (thChild hh e hd j).succ i.succ = false := by
          cases hc : (thTree h).isAnc (thChild hh e hd j).succ i.succ
          · rfl
          · exact absurd ⟨hc, hj₀⟩ (thChild_disjoint hh hd hjne i)
        simp [hf]

/-- **Lemma 17 (`Section 4`):** On `T^h` (`h ≥ 2`), `x_i = 1 / 2` is `Compact-LP`-feasible with
objective value `h / 2`. -/
theorem lemma17_Th_compactLP_feasible {h : Nat} (hh : 2 ≤ h) :
    CompactLPFeasible (thInst h).toTreePacking (fun _ => 1 / 2) ∧
    (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) = (h : Rat) / 2 := by
  have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
  have hcap : ∀ rem : Nat, ∀ e : Fin (thEdges h), h - 1 - thDepth (thBranch h) e.val = rem →
      ratListSum (List.finRange (thEdges h))
        (fun i => if (thTree h).isAnc e.succ i.succ then (thInst h).demand i * (1 / 2) else 0) ≤
      (thInst h).cap e := by
    intro rem
    induction rem with
    | zero =>
        intro e hrem
        have hde : thDepth (thBranch h) e.val = h - 1 := by have := thDepth_lt hB e.isLt; omega
        rw [ratListSum_eq_single (List.nodup_finRange (thEdges h)) (List.mem_finRange e)]
        · simp only [(thTree h).isAnc_refl, ↓reduceIte]
          have h1 : (thInst h).demand e ≤ (thInst h).cap e :=
            thInst_singletonFeasible hh e e (by rw [thInst_span]; exact (thTree h).isAnc_refl _)
          exact Rat.le_trans (by simpa [Rat.mul_one] using
            Rat.mul_le_mul_of_nonneg_left rat_half_le_one ((thInst h).demand_nonneg e)) h1
        · intro i _ hne
          have hf : (thTree h).isAnc e.succ i.succ = false := by
            cases hc : (thTree h).isAnc e.succ i.succ
            · rfl
            · have := (thTree_isAnc_depth_le hh hc).2 hne; have := thDepth_lt hB i.isLt; omega
          simp [hf]
    | succ rem ih =>
        intro e hrem
        have hd : thDepth (thBranch h) e.val + 1 < h := by have := thDepth_lt hB e.isLt; omega
        rw [thInst_subSum_children hh e hd]
        have hch_le : ratListSum (List.finRange (thBranch h))
            (fun j => ratListSum (List.finRange (thEdges h))
              (fun i => if (thTree h).isAnc (thChild hh e hd j).succ i.succ then
                (thInst h).demand i * (1 / 2) else 0)) ≤
            ((thBranch h : Nat) : Rat) *
              ((2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) : Nat) : Rat) := by
          have h1 := ratListSum_le_ratListSum (l := List.finRange (thBranch h))
            (g := fun _ => ((2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) : Nat) : Rat))
            fun j _ => by
              have hdj : thDepth (thBranch h) (thChild hh e hd j).val =
                  thDepth (thBranch h) e.val + 1 := thDepth_child j.isLt
              have hcap_j : (thInst h).cap (thChild hh e hd j) =
                  ((2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) : Nat) : Rat) := by
                dsimp only [thInst]; rw [hdj]; congr 3; omega
              rw [← hcap_j]; exact ih (thChild hh e hd j) (by omega)
          rwa [ratListSum_const, List.length_finRange] at h1
        have hhalf_cap : ((thBranch h : Nat) : Rat) *
            ((2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) : Nat) : Rat) = (thInst h).cap e * (1 / 2) := by
          have hmul2 : ((thBranch h : Nat) : Rat) *
              ((2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) : Nat) : Rat) * 2 = (thInst h).cap e := by
            have hde_lt : thDepth (thBranch h) e.val + 1 < h := hd
            change ((2 ^ (h - 1) : Nat) : Rat) *
              ((2 ^ (h * (h - 1 - thDepth (thBranch h) e.val)) : Nat) : Rat) * 2 =
              ((2 ^ (h * (h - thDepth (thBranch h) e.val)) : Nat) : Rat)
            rw [← rat_two_cast, ← Rat.natCast_mul, ← Rat.natCast_mul]
            apply congrArg Nat.cast; rw [← Nat.pow_add, ← Nat.pow_succ]; apply congrArg (2 ^ ·)
            have : h - thDepth (thBranch h) e.val = (h - 1 - thDepth (thBranch h) e.val) + 1 := by omega
            rw [this, Nat.mul_add, Nat.mul_one]; omega
          rw [← hmul2, Rat.div_def, Rat.one_mul, Rat.mul_assoc,
            Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one]
        have hde_le : (thInst h).demand e * (1 / 2) ≤ (thInst h).cap e * (1 / 2) :=
          Rat.mul_le_mul_of_nonneg_right
            (thInst_singletonFeasible hh e e (by rw [thInst_span]; exact (thTree h).isAnc_refl _))
            rat_zero_le_half
        rw [hhalf_cap] at hch_le
        have htot := rat_add_le_add hde_le hch_le
        rwa [← Rat.mul_add, rat_half_add_half, Rat.mul_one] at htot
  refine ⟨⟨⟨fun _ => rat_zero_le_half, fun _ => rat_half_le_one, fun e => ?_⟩,
    fun i v a hv ha => ?_⟩, ?_⟩
  · let e' : Fin (thEdges h) := e
    change ratListSum (List.finRange (thEdges h))
      (fun i : Fin (thEdges h) => if (thInst h).toTreePacking.span i e' then (thInst h).demand i * (1 / 2) else 0) ≤
      (thInst h).cap e'
    have hcongr : ratListSum (List.finRange (thEdges h))
        (fun i : Fin (thEdges h) => if (thInst h).toTreePacking.span i e' then (thInst h).demand i * (1 / 2) else 0) =
        ratListSum (List.finRange (thEdges h))
          (fun i : Fin (thEdges h) => if (thTree h).isAnc e'.succ i.succ then (thInst h).demand i * (1 / 2) else 0) :=
      ratListSum_congr fun i _ => by rw [thInst_span h i e']
    rw [hcongr]; exact hcap _ e' rfl
  · have hblk : ∀ j : Fin (thEdges h), j ≠ i → (thInst h).toTreePacking.inBlockingSet i v a j = false :=
      fun j hne => by
        cases hb : (thInst h).toTreePacking.inBlockingSet i v a j
        · rfl
        · exact absurd (thInst_pairFeasible hh hne)
            ((thInst h).toTreePacking.lemma3_blockingSet_pairwise_infeasible hv ha j i hb
              (by simp [TreePackingInst.inBlockingSet]) hne)
    change ratListSum (List.finRange (thEdges h))
      (fun j => if (thInst h).toTreePacking.inBlockingSet i v a j then (1 : Rat) / 2 else 0) ≤ 1
    rw [ratListSum_eq_single (List.nodup_finRange (thEdges h)) (List.mem_finRange i)]
    · simp only [TreePackingInst.inBlockingSet, decide_true, Bool.true_or, ↓reduceIte]
      exact rat_half_le_one
    · intro j _ hne; simp [hblk j hne]
  · let w : Fin (thEdges h) → Rat := fun i => (1 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) i.val) : Nat) : Rat)
    change ratListSum (List.finRange (thEdges h)) (fun i => w i * (1 / 2)) = (h : Rat) / 2
    rw [← ratListSum_mul_right]
    have hsum := thInst_weight_sum_prefix hh h (Nat.le_refl h)
    have hcongr : ratListSum (List.finRange (thEdges h))
        (fun i => if i.val < thPrefix (thBranch h) h then (thInst h).weight i else 0) =
        ratListSum (List.finRange (thEdges h)) w :=
      ratListSum_congr fun i _ => by
        have hlt : i.val < thPrefix (thBranch h) h := i.isLt
        simp only [hlt, ↓reduceIte]; rfl
    rw [hcongr] at hsum; rw [hsum, Rat.div_def, Rat.div_def, Rat.one_mul]

/-- **Lemma 18 (`Section 4`):** Every feasible integer solution `S` on `T^h` (`h ≥ 2`) has weight
at most `2`, hence `optIntWeight ≤ 2`. -/
theorem lemma18_Th_opt_le_two {h : Nat} (hh : 2 ≤ h) :
    (∀ S, (thInst h).toTreePacking.FeasibleSubset S → (thInst h).toTreePacking.totalWeight S ≤ 2) ∧
    (thInst h).toTreePacking.optIntWeight ≤ 2 := by
  have hB : 0 < thBranch h := by have := thBranch_ge_two hh; omega
  have hdens : ∀ i : Fin (thEdges h),
      (thInst h).weight i ≤ (thInst h).demand i / ((2 ^ (h * (h - 1)) : Nat) : Rat) := fun i => by
    have hdi : thDepth (thBranch h) i.val < h := thDepth_lt hB i.isLt
    let d := thDepth (thBranch h) i.val
    rw [rat_le_div_iff (Rat.natCast_pos.mpr (Nat.two_pow_pos _))]
    change ((1 : Rat) / (((thBranch h) ^ d : Nat) : Rat)) * ((2 ^ (h * (h - 1)) : Nat) : Rat) ≤
      ((2 ^ (h * (h - d)) - 2 ^ (h * (h - 1 - d)) : Nat) : Rat)
    rw [Rat.div_def, Rat.one_mul, Rat.mul_comm, ← Rat.div_def,
      rat_div_le_iff (Rat.natCast_pos.mpr (Nat.pow_pos hB)), ← Rat.natCast_mul]
    apply Rat.natCast_le_natCast.mpr
    have hBpow : (thBranch h) ^ d = 2 ^ ((h - 1) * d) := by unfold thBranch; rw [← Nat.pow_mul]
    have hfact : 2 ^ (h * (h - d)) - 2 ^ (h * (h - 1 - d)) = 2 ^ (h * (h - 1 - d)) * (2 ^ h - 1) := by
      have hexp : h * (h - d) = h * (h - 1 - d) + h := by
        have : h - d = (h - 1 - d) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      rw [hexp, Nat.pow_add, Nat.mul_sub_left_distrib (2 ^ (h * (h - 1 - d))) (2 ^ h) 1, Nat.mul_one]
    rw [hBpow, hfact, Nat.mul_right_comm, ← Nat.pow_add]
    have hexp2 : h * (h - 1 - d) + (h - 1) * d + d = h * (h - 1) := by
      have h1 : (h - 1) * d + d = h * d := by
        calc (h - 1) * d + d = (h - 1) * d + 1 * d := by rw [Nat.one_mul]
          _ = (h - 1 + 1) * d := by rw [Nat.add_mul]
          _ = h * d := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : h * (h - 1 - d) + h * d = h * (h - 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    have hpow2 : 2 ^ d ≤ 2 ^ h - 1 := by
      have h1 : 2 ^ d ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ h = 2 ^ (h - 1) * 2 := by
        have : h = (h - 1) + 1 := by omega
        conv => lhs; rw [this]; rw [Nat.pow_succ]
      have := Nat.two_pow_pos (h - 1); omega
    calc 2 ^ (h * (h - 1))
        = 2 ^ (h * (h - 1 - d) + (h - 1) * d) * 2 ^ d := by rw [← Nat.pow_add, hexp2]
      _ ≤ 2 ^ (h * (h - 1 - d) + (h - 1) * d) * (2 ^ h - 1) := Nat.mul_le_mul_left _ hpow2
  have hsub : ∀ S : Fin (thEdges h) → Bool, (thInst h).toTreePacking.FeasibleSubset S →
      ∀ rem : Nat, ∀ v : Fin (thEdges h), h - 1 - thDepth (thBranch h) v.val = rem →
      ratListSum (List.finRange (thEdges h))
        (fun i => if (thTree h).isAnc v.succ i.succ then (if S i then (thInst h).weight i else 0) else 0) ≤
      (2 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val) : Nat) : Rat) := by
    intro S hS rem
    induction rem with
    | zero =>
        intro v hrem
        have hdv : thDepth (thBranch h) v.val = h - 1 := by have := thDepth_lt hB v.isLt; omega
        rw [ratListSum_eq_single (List.nodup_finRange (thEdges h)) (List.mem_finRange v)]
        · simp only [(thTree h).isAnc_refl, ↓reduceIte]
          cases S v
          · exact rat_div_nonneg (by decide) Rat.natCast_nonneg
          · exact Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2)
              (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos hB))))
        · intro i _ hne
          have hf : (thTree h).isAnc v.succ i.succ = false := by
            cases hc : (thTree h).isAnc v.succ i.succ
            · rfl
            · have := (thTree_isAnc_depth_le hh hc).2 hne; have := thDepth_lt hB i.isLt; omega
          simp [hf]
    | succ rem ih =>
        intro v hrem
        have hdv : thDepth (thBranch h) v.val + 1 < h := by have := thDepth_lt hB v.isLt; omega
        cases hSv : S v
        · rw [thInst_subSum_children hh v hdv]; simp only [hSv, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
          have hch := ratListSum_le_ratListSum (l := List.finRange (thBranch h))
            (g := fun _ => (2 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val + 1) : Nat) : Rat))
            fun j _ => by
              have hdj : thDepth (thBranch h) (thChild hh v hdv j).val =
                  thDepth (thBranch h) v.val + 1 := thDepth_child j.isLt
              simpa [hdj] using ih (thChild hh v hdv j) (by omega)
          rw [ratListSum_const, List.length_finRange] at hch
          have heq : ((thBranch h : Nat) : Rat) *
              ((2 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val + 1) : Nat) : Rat)) =
              (2 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val) : Nat) : Rat) := by
            have hBne := Rat.ne_of_gt (Rat.natCast_pos.mpr hB)
            rw [Nat.pow_succ, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
              ← Rat.mul_assoc, Rat.mul_comm ((thBranch h : Nat) : Rat) 2, Rat.mul_assoc,
              ← Rat.mul_assoc ((thBranch h : Nat) : Rat), Rat.mul_inv_cancel _ hBne, Rat.one_mul]
          rwa [heq] at hch
        · rw [ratListSum_split_mem (List.nodup_finRange (thEdges h)) _ (List.mem_finRange v)]
          simp only [(thTree h).isAnc_refl, hSv, ↓reduceIte]
          have hrem_dem : ratListSum (List.finRange (thEdges h))
              (fun i => if i = v then 0 else if (thTree h).isAnc v.succ i.succ then
                (if S i then (thInst h).demand i else 0) else 0) ≤
              ((2 ^ (h * (h - 1 - thDepth (thBranch h) v.val)) : Nat) : Rat) := by
            have hcapv : ratListSum (List.finRange (thEdges h))
                (fun i => if S i && (thInst h).toTreePacking.span i v then (thInst h).demand i else 0) ≤
                (thInst h).cap v := hS v
            rw [ratListSum_split_mem (List.nodup_finRange (thEdges h)) _ (List.mem_finRange v)] at hcapv
            simp only [hSv, thInst_span, (thTree h).isAnc_refl, Bool.and_self, ↓reduceIte] at hcapv
            have hcongr : ratListSum (List.finRange (thEdges h))
                (fun i => if i = v then 0 else if (thTree h).isAnc v.succ i.succ then
                  (if S i then (thInst h).demand i else 0) else 0) =
                ratListSum (List.finRange (thEdges h))
                  (fun i => if i = v then 0 else if S i && (thTree h).isAnc v.succ i.succ then
                    (thInst h).demand i else 0) :=
              ratListSum_congr fun i _ => by
                by_cases hiv : i = v
                · simp [hiv]
                · simp only [hiv, ↓reduceIte]; cases (thTree h).isAnc v.succ i.succ <;> cases S i <;> rfl
            rw [hcongr]
            have hdiff : (thInst h).demand v + ((2 ^ (h * (h - 1 - thDepth (thBranch h) v.val)) : Nat) : Rat) =
                (thInst h).cap v := by
              dsimp only [thInst]; rw [← Rat.natCast_add]; apply congrArg Nat.cast
              exact Nat.sub_add_cancel
                (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left h (by omega)))
            rw [← hdiff] at hcapv
            have h2 := (Rat.add_le_add_left (c := -(thInst h).demand v)).mpr hcapv
            rwa [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm (-(thInst h).demand v),
              Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add] at h2
          have hrem_wt : ratListSum (List.finRange (thEdges h))
              (fun i => if i = v then 0 else if (thTree h).isAnc v.succ i.succ then
                (if S i then (thInst h).weight i else 0) else 0) ≤
              (1 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val) : Nat) : Rat) := by
            have h1 : ratListSum (List.finRange (thEdges h))
                (fun i => if i = v then 0 else if (thTree h).isAnc v.succ i.succ then
                  (if S i then (thInst h).weight i else 0) else 0) ≤
                ratListSum (List.finRange (thEdges h))
                  (fun i => (if i = v then 0 else if (thTree h).isAnc v.succ i.succ then
                    (if S i then (thInst h).demand i else 0) else 0) / ((2 ^ (h * (h - 1)) : Nat) : Rat)) :=
              ratListSum_le_ratListSum fun i _ => by
                by_cases hiv : i = v
                · simp [hiv, Rat.div_def]
                · simp only [hiv, ↓reduceIte]
                  cases (thTree h).isAnc v.succ i.succ
                  · simp [Rat.div_def]
                  · cases S i
                    · simp [Rat.div_def]
                    · exact hdens i
            have h2 : ratListSum (List.finRange (thEdges h))
                (fun i => (if i = v then 0 else if (thTree h).isAnc v.succ i.succ then
                  (if S i then (thInst h).demand i else 0) else 0) / ((2 ^ (h * (h - 1)) : Nat) : Rat)) =
                ratListSum (List.finRange (thEdges h))
                  (fun i => if i = v then 0 else if (thTree h).isAnc v.succ i.succ then
                    (if S i then (thInst h).demand i else 0) else 0) / ((2 ^ (h * (h - 1)) : Nat) : Rat) := by
              simp only [Rat.div_def]; rw [ratListSum_mul_right]
            rw [h2] at h1
            have h3 := Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hrem_dem
              (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.two_pow_pos _)))))
            refine Rat.le_trans h3 ?_
            change ((2 ^ (h * (h - 1 - thDepth (thBranch h) v.val)) : Nat) : Rat) /
                ((2 ^ (h * (h - 1)) : Nat) : Rat) ≤
              (1 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val) : Nat) : Rat)
            rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.two_pow_pos _)), Rat.div_def, Rat.one_mul,
              Rat.mul_comm, ← Rat.div_def, rat_le_div_iff (Rat.natCast_pos.mpr (Nat.pow_pos hB)),
              ← Rat.natCast_mul]
            apply Rat.natCast_le_natCast.mpr
            have hBpow : (thBranch h) ^ (thDepth (thBranch h) v.val) =
                2 ^ ((h - 1) * thDepth (thBranch h) v.val) := by unfold thBranch; rw [← Nat.pow_mul]
            rw [hBpow, ← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega)
            have hle1 := Nat.mul_le_mul_right (thDepth (thBranch h) v.val) (by omega : h - 1 ≤ h)
            have hadd : h * (h - 1 - thDepth (thBranch h) v.val) + h * thDepth (thBranch h) v.val =
                h * (h - 1) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega
          have htot := rat_add_le_add (Rat.le_refl (a := (thInst h).weight v)) hrem_wt
          have hwv : (thInst h).weight v +
              (1 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val) : Nat) : Rat) =
              (2 : Rat) / (((thBranch h) ^ (thDepth (thBranch h) v.val) : Nat) : Rat) := by
            dsimp only [thInst]; simp only [Rat.div_def]; rw [← Rat.add_mul, rat_one_add_one]
          rwa [hwv] at htot
  have hall : ∀ S, (thInst h).toTreePacking.FeasibleSubset S →
      (thInst h).toTreePacking.totalWeight S ≤ 2 := fun S hS => by
    have hpos : 0 < thEdges h := by
      have h1 : thPrefix (thBranch h) 1 = 1 := by simp [thPrefix]
      have := thPrefix_mono (B := thBranch h) (a := 1) (b := h) (by omega); unfold thEdges; omega
    let v0 : Fin (thEdges h) := ⟨0, hpos⟩
    have h0 := hsub S hS (h - 1 - thDepth (thBranch h) v0.val) v0 rfl
    have hd0 : thDepth (thBranch h) v0.val = 0 := by simp [thDepth, v0]
    have heq : ratListSum (List.finRange (thEdges h))
        (fun i => if (thTree h).isAnc v0.succ i.succ then (if S i then (thInst h).weight i else 0) else 0) =
        (thInst h).toTreePacking.totalWeight S :=
      ratListSum_congr fun i _ => by
        have hv0s : v0.succ = ⟨1, by have := i.isLt; omega⟩ := Fin.ext rfl
        rw [hv0s, thTree_isAnc_one i]; rfl
    rw [heq, hd0, Nat.pow_zero, rat_one_cast, rat_div_one] at h0; exact h0
  exact ⟨hall, (thInst h).toTreePacking.optIntWeight_le_of_forall (by decide) hall⟩

/-- **Theorem 6 (`Section 4`):** On `T^h` (`h ≥ 2`), `m + 1 ≤ 2^(h * h)`, `x = 1/2` gives a
`Compact-LP` integrality gap `≥ h / 4`, and `x = 1/18` gives a `Rank-LP` integrality gap
`≥ h / 36 = Ω(sqrt(log2 n))`. -/
theorem theorem6_rankLP_superconstant_gap {h : Nat} (hh : 2 ≤ h) :
    (thInst h).m + 1 ≤ 2 ^ (h * h) ∧
    (thInst h).toTreePacking.IsIntersectingAt 0 ∧
    CompactLPFeasible (thInst h).toTreePacking (fun _ => 1 / 2) ∧
    (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) = (h : Rat) / 2 ∧
    RankLPFeasible (thInst h).toTreePacking (fun _ => (1 / 2 : Rat) / 9) ∧
    (thInst h).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) = (h : Rat) / 18 ∧
    (thInst h).toTreePacking.optIntWeight ≤ 2 ∧
    ((h : Rat) / 4) * (thInst h).toTreePacking.optIntWeight ≤
      (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) ∧
    ((h : Rat) / 36) * (thInst h).toTreePacking.optIntWeight ≤
      (thInst h).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) := by
  obtain ⟨hcmp, hobj_half⟩ := lemma17_Th_compactLP_feasible hh
  have hopt := (lemma18_Th_opt_le_two hh).2
  have hrnk := theorem5_ufp_compactLP_to_rankLP (thInst h) (thInst_singletonFeasible hh) hcmp
  have hobj_18 : (thInst h).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) = (h : Rat) / 18 := by
    have hdiv : (thInst h).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) =
        (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) / 9 := by
      unfold TreePackingInst.lpObj; simp only [Rat.div_def]; rw [ratListSum_mul_right]
      exact ratListSum_congr fun i _ => by rw [← Rat.mul_assoc]
    rw [hdiv, hobj_half, Rat.div_def, Rat.div_def, Rat.div_def, Rat.mul_assoc, ← Rat.inv_mul_rev]
    have h18 : (9 : Rat) * 2 = 18 := rat_nat_mul 9 2
    rw [h18]
  have hinv_mul : ∀ (a b : Nat), (0 < a) → (0 < b) → ((a * b : Nat) : Rat)⁻¹ * (a : Rat) = (b : Rat)⁻¹ := by
    intro a b ha hb
    have hne : (a : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr ha)
    rw [Rat.natCast_mul, Rat.inv_mul_rev, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
  have hgap_cmp : ((h : Rat) / 4) * (thInst h).toTreePacking.optIntWeight ≤
      (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) := by
    rw [hobj_half]
    have hmul := Rat.mul_le_mul_of_nonneg_left hopt
      (rat_div_nonneg (Rat.natCast_nonneg (a := h)) (by decide : (0 : Rat) ≤ 4))
    have h4 : ((h : Rat) / 4) * 2 = (h : Rat) / 2 := by
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
      have h24 : (4 : Rat)⁻¹ * 2 = (2 : Rat)⁻¹ := hinv_mul 2 2 (by decide) (by decide)
      rw [h24]
    rwa [h4] at hmul
  have hgap_rnk : ((h : Rat) / 36) * (thInst h).toTreePacking.optIntWeight ≤
      (thInst h).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) := by
    rw [hobj_18]
    have hmul := Rat.mul_le_mul_of_nonneg_left hopt
      (rat_div_nonneg (Rat.natCast_nonneg (a := h)) (by decide : (0 : Rat) ≤ 36))
    have h36 : ((h : Rat) / 36) * 2 = (h : Rat) / 18 := by
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
      have h236 : (36 : Rat)⁻¹ * 2 = (18 : Rat)⁻¹ := hinv_mul 2 18 (by decide) (by decide)
      rw [h236]
    rwa [h36] at hmul
  exact ⟨thEdges_succ_le hh, thInst_intersecting h, hcmp, hobj_half, hrnk, hobj_18,
    hopt, hgap_cmp, hgap_rnk⟩

/-! ## Section 2: `Lemma 8` Star Lower Bound (`k / 2` & Tightened `(k + 1) / 2`) -/

/-- Ordered pairs `(a, b)` with `a < b` in `Fin N`, indexing the `C(N, 2)` leaves of the star. -/
def starPairs (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun a =>
    ((List.finRange N).filter (fun b => decide (a.val < b.val))).map fun b => (a, b)

/-- Membership characterization for `starPairs N`. -/
theorem mem_starPairs {N : Nat} {a b : Fin N} : (a, b) ∈ starPairs N ↔ a.val < b.val := by
  unfold starPairs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, hlt, h1, h2⟩ => by subst h1; subst h2; exact hlt,
    fun hlt => ⟨a, b, hlt, rfl, rfl⟩⟩

private theorem list_findIdx_spec {α : Type} (p : α → Bool) (l : List α) :
    ∀ h : l.findIdx p < l.length, p (l[l.findIdx p]'h) = true := by
  induction l with
  | nil => intro h; simp at h
  | cons a l ih =>
      cases hp : p a
      · intro h; simp only [List.findIdx_cons, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih (Nat.lt_of_succ_lt_succ h)
      · intro h; simp [List.findIdx_cons, hp]

private theorem starPairs_length_pos {k : Nat} (hk : 2 ≤ k) : 0 < (starPairs (k + 1)).length := by
  have hmem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ starPairs (k + 1) := mem_starPairs.mpr (by simp)
  cases h : starPairs (k + 1) with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp

private def starEdgeIdx (k : Nat) (hk : 2 ≤ k) (a b : Fin (k + 1)) :
    Fin (starPairs (k + 1)).length :=
  let target := if a.val < b.val then (a, b) else (b, a)
  let idx := (starPairs (k + 1)).findIdx (· == target)
  if h : idx < (starPairs (k + 1)).length then ⟨idx, h⟩ else ⟨0, starPairs_length_pos hk⟩

private theorem starEdgeIdx_get {k : Nat} (hk : 2 ≤ k) {a b : Fin (k + 1)} (hne : a ≠ b) :
    (starPairs (k + 1))[starEdgeIdx k hk a b] = if a.val < b.val then (a, b) else (b, a) := by
  let target := if a.val < b.val then (a, b) else (b, a)
  have ht_mem : target ∈ starPairs (k + 1) := by
    by_cases hlt : a.val < b.val
    · simp only [target, hlt, ↓reduceIte]; exact mem_starPairs.mpr hlt
    · have hgt : b.val < a.val := by have : a.val ≠ b.val := fun eq => hne (Fin.ext eq); omega
      simp only [target, hlt, ↓reduceIte]; exact mem_starPairs.mpr hgt
  have hlt_idx : (starPairs (k + 1)).findIdx (· == target) < (starPairs (k + 1)).length :=
    List.findIdx_lt_length_of_exists ⟨target, ht_mem, by simp⟩
  have hget := list_findIdx_spec (· == target) (starPairs (k + 1)) hlt_idx
  have hval : (starEdgeIdx k hk a b).val = (starPairs (k + 1)).findIdx (· == target) := by
    change (if h : (starPairs (k + 1)).findIdx (· == target) < (starPairs (k + 1)).length then
      (⟨(starPairs (k + 1)).findIdx (· == target), h⟩ : Fin (starPairs (k + 1)).length)
      else (⟨0, starPairs_length_pos hk⟩ : Fin (starPairs (k + 1)).length)).val = _
    simp only [hlt_idx, ↓reduceDIte]
  simp only [Fin.getElem_fin, hval]; exact eq_of_beq hget

/-- Star rooted tree on `m + 1` vertices: root `0` connected to every leaf `e.succ`. -/
def starTree (m : Nat) : RootedTree m where
  parent _ := 0
  parent_lt e := Nat.succ_pos e.val

/-- Ancestor characterization on `starTree m`: a leaf `e.succ` is an ancestor only of itself. -/
theorem starTree_isAnc_succ {m : Nat} (e : Fin m) (v : Fin (m + 1)) :
    (starTree m).isAnc e.succ v = decide (v = e.succ) := by
  by_cases h : v = e.succ
  · subst h; simp [(starTree m).isAnc_refl]
  · simp only [h, decide_false]
    have h0 : (starTree m).isAnc e.succ 0 = false := by
      cases hc : (starTree m).isAnc e.succ 0
      · rfl
      · exact absurd (congrArg Fin.val (((starTree m).isAnc_zero_right e.succ).mp hc)) (Nat.succ_ne_zero e.val)
    by_cases hv0 : v = 0
    · subst hv0; exact h0
    · have hpos : 0 < v.val := by have : v.val ≠ 0 := fun z => hv0 (Fin.ext z); omega
      rw [(starTree m).isAnc_ne_pos (Ne.symm h) hpos]; exact h0

/-- Leaf terminal list of length `k` for vertex `a : Fin (k + 1)` in the `C(k + 1, 2)`-leaf star. -/
def starTaskTerminals (k : Nat) (hk : 2 ≤ k) (a : Fin (k + 1)) :
    List (Fin ((starPairs (k + 1)).length + 1)) :=
  ((List.finRange (k + 1)).filter (· != a)).map fun b => (starEdgeIdx k hk a b).succ

private theorem starTaskTerminals_length (k : Nat) (hk : 2 ≤ k) (a : Fin (k + 1)) :
    (starTaskTerminals k hk a).length = k := by
  unfold starTaskTerminals; rw [List.length_map]
  have h1 : ((List.finRange (k + 1)).filter (· != a)).length =
      maskCard (fun b : Fin (k + 1) => b != a) := by
    unfold maskCard; rw [List.countP_eq_length_filter]
  have h2 : ((maskCard (fun b : Fin (k + 1) => b != a) : Nat) : Rat) +
      ((maskCard (fun b : Fin (k + 1) => decide (b = a)) : Nat) : Rat) = ((k + 1 : Nat) : Rat) := by
    rw [maskCard_ratCast, maskCard_ratCast, ← ratListSum_add]
    have hcongr : ratListSum (List.finRange (k + 1))
        (fun b => (if b != a then (1 : Rat) else 0) + (if decide (b = a) then (1 : Rat) else 0)) =
        ratListSum (List.finRange (k + 1)) (fun _ => (1 : Rat)) :=
      ratListSum_congr fun b _ => by
        by_cases hb : b = a
        · simp [hb, Rat.zero_add]
        · simp [hb, Rat.add_zero]
    rw [hcongr, ratListSum_const, List.length_finRange, Rat.mul_one]
  rw [maskCard_singleton a, ← Rat.natCast_add] at h2
  have hnat := Rat.natCast_inj.mp h2; omega

/-- Parametric `k-TreePacking` star family (`Lemma 8`, `k ≥ 2`, `n ≤ k + 1` tasks):
`n = k` reproduces the paper's `k / 2` bound; `n = k + 1` tightens it to `(k + 1) / 2`. -/
abbrev starInstGen (k n : Nat) (hk : 2 ≤ k) (hn : n ≤ k + 1) : TreePackingInst where
  m := (starPairs (k + 1)).length
  n := n
  k := k
  tree := starTree (starPairs (k + 1)).length
  cap _ := 1
  cap_nonneg _ := by decide
  terminals i := starTaskTerminals k hk ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  terminals_nonempty i := fun hnil => by
    have := congrArg List.length hnil; rw [starTaskTerminals_length] at this; simp at this; omega
  terminals_le_k i := by rw [starTaskTerminals_length]; exact Nat.le_refl k
  demand _ := 1
  demand_nonneg _ := by decide
  weight _ := 1
  weight_nonneg _ := by decide

/-- Paper `Lemma 8` star instance with `k` tasks (`gap ≥ k / 2`). -/
def starInstPaper (k : Nat) (hk : 2 ≤ k) : TreePackingInst :=
  starInstGen k k hk (Nat.le_succ k)

/-- Tightened `Lemma 8` star instance with `k + 1` tasks (`gap ≥ (k + 1) / 2`). -/
def starInstFull (k : Nat) (hk : 2 ≤ k) : TreePackingInst :=
  starInstGen k (k + 1) hk (Nat.le_refl _)

private theorem starPairs_get_inj {N : Nat} {e₁ e₂ : Fin (starPairs N).length}
    (h : (starPairs N)[e₁] = (starPairs N)[e₂]) : e₁ = e₂ := by
  have hnd : (starPairs N).Nodup := by
    have hflat : ∀ {α β : Type} {l : List α} {f : α → List β}, l.Nodup → (∀ x ∈ l, (f x).Nodup) →
        (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) → (l.flatMap f).Nodup := by
      intro α β l f hnd hf hdisj
      induction l with
      | nil => simp
      | cons a l ih =>
          rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hf a List.mem_cons_self, ih hnd.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
            (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)), ?_⟩
          intro z hza z' hz' heq; subst heq
          rcases List.mem_flatMap.mp hz' with ⟨b, hb, hzb⟩
          exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) (fun eq => hnd.1 (eq ▸ hb)) z hza hzb
    refine hflat (List.nodup_finRange N) (fun a _ =>
        list_nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) ((List.nodup_finRange N).filter _))
      (fun a _ b _ hne z hza hzb => by
        rcases List.mem_map.mp hza with ⟨_, _, rfl⟩; rcases List.mem_map.mp hzb with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm)
  have hgen : ∀ {α : Type} {xs : List α}, xs.Nodup → ∀ {i j : Fin xs.length}, xs[i] = xs[j] → i = j := by
    intro α xs hnd; induction xs with
    | nil => intro i; exact Fin.elim0 i
    | cons x xs ih =>
        rw [List.nodup_cons] at hnd; intro i j hij
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
                simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
                  List.getElem_cons_zero, List.getElem_cons_succ] at hij
                exact absurd (hij ▸ List.getElem_mem j'.isLt) hnd.1
        | succ i' => cases j using Fin.cases with
            | zero =>
                simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
                  List.getElem_cons_zero, List.getElem_cons_succ] at hij
                exact absurd (hij.symm ▸ List.getElem_mem i'.isLt) hnd.1
            | succ j' => exact congrArg Fin.succ (ih hnd.2 hij)
  exact hgen hnd h

private theorem starInstGen_mem_term (k n : Nat) (hk : 2 ≤ k) (hn : n ≤ k + 1)
    (i : Fin n) (a : Fin ((starPairs (k + 1)).length + 1)) :
    a ∈ (starInstGen k n hk hn).terminals i ↔
    ∃ e : Fin (starPairs (k + 1)).length,
      a = e.succ ∧ ((starPairs (k + 1))[e].1.val = i.val ∨ (starPairs (k + 1))[e].2.val = i.val) := by
  let fi : Fin (k + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  change a ∈ starTaskTerminals k hk fi ↔ _
  unfold starTaskTerminals
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hne : b ≠ fi := by simp at hb; exact hb
    refine ⟨starEdgeIdx k hk fi b, rfl, ?_⟩
    rw [starEdgeIdx_get hk (Ne.symm hne)]
    by_cases hlt : fi.val < b.val <;> simp [hlt, fi]
  · rintro ⟨e, rfl, hmem⟩
    have hlt : (starPairs (k + 1))[e].1.val < (starPairs (k + 1))[e].2.val :=
      mem_starPairs.mp (List.getElem_mem e.isLt)
    rcases hmem with h1 | h2
    · have h1' : (starPairs (k + 1))[e].1 = fi := Fin.ext h1
      have hne : (starPairs (k + 1))[e].2 ≠ fi := fun eq => by rw [h1', eq] at hlt; omega
      refine ⟨(starPairs (k + 1))[e].2, by simp only [bne_iff_ne, ne_eq]; exact hne,
        congrArg Fin.succ (starPairs_get_inj ?_)⟩
      have hlt' : fi.val < (starPairs (k + 1))[e].2.val := by rw [← h1']; exact hlt
      rw [starEdgeIdx_get hk (Ne.symm hne)]; simp only [hlt', ↓reduceIte]; exact Prod.ext h1'.symm rfl
    · have h2' : (starPairs (k + 1))[e].2 = fi := Fin.ext h2
      have hne : (starPairs (k + 1))[e].1 ≠ fi := fun eq => by rw [h2', eq] at hlt; omega
      refine ⟨(starPairs (k + 1))[e].1, by simp only [bne_iff_ne, ne_eq]; exact hne,
        congrArg Fin.succ (starPairs_get_inj ?_)⟩
      have hnot : ¬ (fi.val < (starPairs (k + 1))[e].1.val) := by rw [← h2']; omega
      rw [starEdgeIdx_get hk (Ne.symm hne)]; simp only [hnot, ↓reduceIte]; exact Prod.ext rfl h2'.symm

private theorem starInstGen_span_iff (k n : Nat) (hk : 2 ≤ k) (hn : n ≤ k + 1)
    (i : Fin n) (e : Fin (starPairs (k + 1)).length) :
    (starInstGen k n hk hn).span i e = true ↔
    (starPairs (k + 1))[e].1.val = i.val ∨ (starPairs (k + 1))[e].2.val = i.val := by
  let L := starPairs (k + 1)
  change (starTree L.length).edgeInSubtree ((starInstGen k n hk hn).terminals i) e = true ↔ _
  unfold RootedTree.edgeInSubtree
  rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨a, ha, hanc⟩, _⟩
    rw [starTree_isAnc_succ] at hanc; have hae := of_decide_eq_true hanc; subst hae
    obtain ⟨e', he', hmem⟩ := (starInstGen_mem_term k n hk hn i e.succ).mp ha
    exact (Fin.ext (Nat.succ.inj (congrArg Fin.val he'.symm))) ▸ hmem
  · intro hmem
    have ha : e.succ ∈ (starInstGen k n hk hn).terminals i :=
      (starInstGen_mem_term k n hk hn i e.succ).mpr ⟨e, rfl, hmem⟩
    let fi : Fin (k + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
    let other : Fin (k + 1) := if L[e].1 = fi then L[e].2 else L[e].1
    have hthird : ∃ c : Fin (k + 1), c ≠ fi ∧ c ≠ other := by
      have hnat : ∃ c : Nat, c < 3 ∧ c ≠ fi.val ∧ c ≠ other.val := by
        by_cases h0 : 0 ≠ fi.val ∧ 0 ≠ other.val
        · exact ⟨0, by omega, h0⟩
        · by_cases h1 : 1 ≠ fi.val ∧ 1 ≠ other.val
          · exact ⟨1, by omega, h1⟩
          · exact ⟨2, by omega, by omega, by omega⟩
      rcases hnat with ⟨c, hlt, h1, h2⟩
      exact ⟨⟨c, by omega⟩, fun eq => h1 (congrArg Fin.val eq), fun eq => h2 (congrArg Fin.val eq)⟩
    rcases hthird with ⟨c, hcfi, hcoth⟩
    let ec := starEdgeIdx k hk fi c
    have hec_ne : ec.succ ≠ e.succ := fun eq => by
      have heq : ec = e := Fin.ext (Nat.succ.inj (congrArg Fin.val eq))
      have hg := starEdgeIdx_get hk (Ne.symm hcfi)
      have hval : (starPairs (k + 1))[ec] = L[e] := by simp only [Fin.getElem_fin, congrArg Fin.val heq, L]
      rw [hval] at hg
      by_cases h1 : L[e].1 = fi
      · have h2 : other = L[e].2 := by dsimp only [other]; simp only [h1, ↓reduceIte]
        by_cases hlt : fi.val < c.val
        · simp only [hlt, ↓reduceIte] at hg; exact hcoth (by rw [h2]; exact (congrArg Prod.snd hg).symm)
        · simp only [hlt, ↓reduceIte] at hg
          have := congrArg Prod.fst hg; rw [h1] at this; exact hcfi this.symm
      · have h2 : L[e].2 = fi := by
          rcases hmem with h | h
          · exact absurd (Fin.ext h) h1
          · exact Fin.ext h
        have h3 : other = L[e].1 := by dsimp only [other]; simp only [h1, ↓reduceIte]
        by_cases hlt : fi.val < c.val
        · simp only [hlt, ↓reduceIte] at hg
          have := congrArg Prod.snd hg; rw [h2] at this; exact hcfi this.symm
        · simp only [hlt, ↓reduceIte] at hg; exact hcoth (by rw [h3]; exact (congrArg Prod.fst hg).symm)
    have hcb : ec.succ ∈ (starInstGen k n hk hn).terminals i := by
      change ec.succ ∈ starTaskTerminals k hk fi
      exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, by simp [hcfi]⟩, rfl⟩
    exact ⟨⟨e.succ, ha, (starTree L.length).isAnc_refl _⟩,
      ⟨ec.succ, hcb, by rw [starTree_isAnc_succ]; simp [hec_ne]⟩⟩

private theorem ratListSum_two_half_le_one (n a b : Nat) (P : Fin n → Bool)
    (hP : ∀ j, P j = true → a = j.val ∨ b = j.val) :
    ratListSum (List.finRange n) (fun j => if P j then (1 : Rat) / 2 else 0) ≤ 1 := by
  let Q : Fin n → Bool := fun j => decide (a = j.val) || decide (b = j.val)
  have hle1 := ratListSum_gate_le (l := List.finRange n) (p := P) (q := Q)
    (fun j _ hj => by simp only [Q, Bool.or_eq_true, decide_eq_true_eq]; exact hP j hj)
    (fun _ _ => rat_zero_le_half)
  have hle2 : ratListSum (List.finRange n) (fun j => if Q j then (1 : Rat) / 2 else 0) ≤
      ratListSum (List.finRange n) (fun j => if decide (a = j.val) then (1 : Rat) / 2 else 0) +
      ratListSum (List.finRange n) (fun j => if decide (b = j.val) then (1 : Rat) / 2 else 0) := by
    rw [← ratListSum_add]; refine ratListSum_le_ratListSum fun j _ => ?_
    dsimp only [Q]
    by_cases h1 : a = j.val <;> by_cases h2 : b = j.val
    · simp only [h1, h2, decide_true, Bool.true_or, ↓reduceIte]
      simpa [Rat.add_zero] using (Rat.add_le_add_left (c := (1 : Rat) / 2)).mpr rat_zero_le_half
    · simp only [h1, h2, decide_true, decide_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
        Rat.add_zero]; exact Rat.le_refl
    · simp only [h1, h2, decide_true, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Rat.zero_add]; exact Rat.le_refl
    · simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
      exact Rat.le_refl
  have hsingle : ∀ m0 : Nat,
      ratListSum (List.finRange n) (fun j => if decide (m0 = j.val) then (1 : Rat) / 2 else 0) ≤
        (1 : Rat) / 2 := fun m0 => by
    by_cases hm : m0 < n
    · rw [ratListSum_eq_single (List.nodup_finRange n) (List.mem_finRange ⟨m0, hm⟩)]
      · simp only [decide_true, ↓reduceIte]; exact Rat.le_refl
      · intro j _ hne; have : m0 ≠ j.val := fun eq => hne (Fin.ext eq.symm); simp [this]
    · have hz : ratListSum (List.finRange n)
          (fun j => if decide (m0 = j.val) then (1 : Rat) / 2 else 0) = 0 :=
        ratListSum_eq_zero_of_forall fun j _ => by
          have hne : m0 ≠ j.val := by omega
          simp [hne]
      rw [hz]; exact rat_zero_le_half
  have hle3 := rat_add_le_add (hsingle a) (hsingle b)
  rw [rat_half_add_half] at hle3
  exact Rat.le_trans hle1 (Rat.le_trans hle2 hle3)

/-- **Generalized `Lemma 8` (`Appendix B`):** For `2 ≤ k` and `n ≤ k + 1`, `starInstGen k n` is
intersecting, unit-weight, and singleton-feasible, with `x_i = 1/2` feasible for `Compact-LP` of
objective `n / 2`, while `optIntWeight ≤ 1`. -/
theorem lemma8_star_gap_gen (k n : Nat) (hk : 2 ≤ k) (hn : n ≤ k + 1) :
    (starInstGen k n hk hn).IsIntersectingAt 0 ∧
    (starInstGen k n hk hn).IsUnitWeight ∧
    (starInstGen k n hk hn).IsSingletonFeasible ∧
    CompactLPFeasible (starInstGen k n hk hn) (fun _ => 1 / 2) ∧
    (starInstGen k n hk hn).lpObj (fun _ => 1 / 2) = (n : Rat) / 2 ∧
    (starInstGen k n hk hn).optIntWeight ≤ 1 := by
  let L := starPairs (k + 1)
  have hmem_term := starInstGen_mem_term k n hk hn
  have hspan_iff := starInstGen_span_iff k n hk hn
  have hsum_two : ∀ (e : Fin L.length) (P : Fin n → Bool),
      (∀ j, P j = true → L[e].1.val = j.val ∨ L[e].2.val = j.val) →
      ratListSum (List.finRange n) (fun j => if P j then (1 : Rat) / 2 else 0) ≤ 1 :=
    fun e P hP => ratListSum_two_half_le_one n L[e].1.val L[e].2.val P hP
  have hint : (starInstGen k n hk hn).IsIntersectingAt 0 := fun i => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ((starInstGen k n hk hn).terminals_nonempty i)
    obtain ⟨e, rfl, hmem⟩ := (hmem_term i a).mp ha
    change (starTree L.length).vertInSubtree ((starInstGen k n hk hn).terminals i) 0 = true
    unfold RootedTree.vertInSubtree; rw [Bool.or_eq_true]; right
    have hsp : (starTree L.length).edgeInSubtree ((starInstGen k n hk hn).terminals i) e = true :=
      (hspan_iff i e).mpr hmem
    exact List.any_eq_true.mpr ⟨e, List.mem_finRange e, by rw [hsp]; simp [starTree]⟩
  have hcomp : CompactLPFeasible (starInstGen k n hk hn) (fun _ => 1 / 2) := by
    refine ⟨⟨fun _ => rat_zero_le_half, fun _ => rat_half_le_one, fun e => ?_⟩,
      fun i v a hv ha => ?_⟩
    · have heq : ratListSum (List.finRange n)
          (fun i => if (starInstGen k n hk hn).span i e then (1 : Rat) * (1 / 2) else 0) =
          ratListSum (List.finRange n) (fun i => if (starInstGen k n hk hn).span i e then (1 : Rat) / 2 else 0) :=
        ratListSum_congr fun i _ => by cases (starInstGen k n hk hn).span i e <;> simp [Rat.one_mul]
      change ratListSum (List.finRange n)
        (fun i => if (starInstGen k n hk hn).span i e then (1 : Rat) * (1 / 2) else 0) ≤ 1
      rw [heq]; exact hsum_two e (fun i => (starInstGen k n hk hn).span i e) fun j hj => (hspan_iff j e).mp hj
    · by_cases hv0 : v = 0
      · subst hv0
        obtain ⟨e₀, rfl, hme₀⟩ := (hmem_term i a).mp ha
        refine hsum_two e₀ ((starInstGen k n hk hn).inBlockingSet i 0 e₀.succ) fun j hj => ?_
        by_cases hji : j = i
        · subst hji; exact hme₀
        · unfold TreePackingInst.inBlockingSet at hj
          simp only [hji, decide_false, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
            List.mem_finRange, true_and] at hj
          rcases hj.2 with ⟨e, ⟨hep, hsp⟩, _⟩
          change (starTree L.length).edgeInPath e₀.succ 0 e = true at hep
          rw [(starTree L.length).edgeInPath_zero, starTree_isAnc_succ] at hep
          have heq : e = e₀ := Fin.ext (Nat.succ.inj (congrArg Fin.val (of_decide_eq_true hep).symm))
          rw [heq] at hsp; exact (hspan_iff j e₀).mp hsp
      · have hvpos : 0 < v.val := by have : v.val ≠ 0 := fun z => hv0 (Fin.ext z); omega
        have hvlt : v.val < L.length + 1 := v.isLt
        let e₀ : Fin L.length := ⟨v.val - 1, by omega⟩
        have hve : v = e₀.succ := Fin.ext (by simp [e₀]; omega)
        have hsp_of_v : ∀ j : Fin n, (starInstGen k n hk hn).spansVert j e₀.succ = true →
            L[e₀].1.val = j.val ∨ L[e₀].2.val = j.val := fun j hjv => by
          change (starTree L.length).vertInSubtree ((starInstGen k n hk hn).terminals j) e₀.succ = true at hjv
          unfold RootedTree.vertInSubtree at hjv
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hjv
          rcases hjv with ⟨w, hw, hweq⟩ | ⟨e, hsp, hinc⟩
          · obtain ⟨e', he', hmem⟩ := (hmem_term j w).mp hw
            have heeq : e' = e₀ := Fin.ext (by
              have hval := congrArg Fin.val (he'.symm.trans (eq_of_beq hweq))
              simp only [Fin.val_succ] at hval; omega)
            exact heeq ▸ hmem
          · rcases hinc with hp | hc
            · exfalso; change ((0 : Fin (L.length + 1)) == e₀.succ) = true at hp
              have := congrArg Fin.val (eq_of_beq hp); simp at this
            · have heeq : e = e₀ := Fin.ext (by
                have hval := congrArg Fin.val (eq_of_beq hc); simp only [Fin.val_succ] at hval; omega)
              exact (hspan_iff j e₀).mp (heeq ▸ hsp)
        refine hsum_two e₀ ((starInstGen k n hk hn).inBlockingSet i v a) fun j hj => ?_
        by_cases hji : j = i
        · subst hji; exact hsp_of_v j (hve ▸ hv)
        · unfold TreePackingInst.inBlockingSet at hj
          simp only [hji, decide_false, Bool.false_or, Bool.and_eq_true] at hj
          exact hsp_of_v j (hve ▸ hj.1.1)
  have hobj : (starInstGen k n hk hn).lpObj (fun _ => 1 / 2) = (n : Rat) / 2 := by
    rw [(starInstGen k n hk hn).lpObj_unit (fun _ => rfl), ratListSum_const, List.length_finRange]
    change (n : Rat) * (1 / 2) = (n : Rat) / 2; rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  have hopt : (starInstGen k n hk hn).optIntWeight ≤ 1 := by
    have hclique : (starInstGen k n hk hn).PairwiseInfeasibleClique (fun _ => true) := fun i j _ _ hne hpair => by
      let fi : Fin (k + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
      let fj : Fin (k + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩
      have hfne : fi ≠ fj := fun eq => by
        have hval : fi.val = fj.val := congrArg Fin.val eq
        exact hne (Fin.ext hval)
      let e := starEdgeIdx k hk fi fj
      have hg := starEdgeIdx_get hk hfne; change L[e] = _ at hg
      have h1 : (starInstGen k n hk hn).span i e = true :=
        (hspan_iff i e).mpr (by rw [hg]; by_cases hlt : fi.val < fj.val <;> simp [hlt, fi])
      have h2 : (starInstGen k n hk hn).span j e = true :=
        (hspan_iff j e).mpr (by rw [hg]; by_cases hlt : fi.val < fj.val <;> simp [hlt, fj])
      have hle := hpair e h1 h2; change (1 : Rat) + 1 ≤ 1 at hle
      rw [rat_one_add_one] at hle; exact absurd (Rat.natCast_le_natCast.mp hle) (by decide)
    refine (starInstGen k n hk hn).optIntWeight_le_of_forall (by decide) fun M hM => ?_
    rw [(starInstGen k n hk hn).totalWeight_unit (fun _ => rfl)]
    exact Rat.natCast_le_natCast.mpr (Nat.le_trans
      ((starInstGen k n hk hn).le_rank_of_feasible (fun _ _ => rfl) hM)
      ((starInstGen k n hk hn).rank_le_one_of_clique hclique))
  exact ⟨hint, fun _ => rfl, fun _ _ _ => Rat.le_refl, hcomp, hobj, hopt⟩

/-- **Lemma 8 (`Appendix B`, paper `k / 2` bound):** For every `k ≥ 2`, `starInstPaper k` has
`Compact-LP` objective `k / 2` and `optIntWeight ≤ 1`. -/
theorem lemma8_star_paper_gap (k : Nat) (hk : 2 ≤ k) :
    (starInstPaper k hk).IsIntersectingAt 0 ∧ (starInstPaper k hk).IsUnitWeight ∧
    (starInstPaper k hk).IsSingletonFeasible ∧ CompactLPFeasible (starInstPaper k hk) (fun _ => 1 / 2) ∧
    (starInstPaper k hk).lpObj (fun _ => 1 / 2) = (k : Rat) / 2 ∧ (starInstPaper k hk).optIntWeight ≤ 1 :=
  lemma8_star_gap_gen k k hk (Nat.le_succ k)

/-- **Tightened Lemma 8 (`(k + 1) / 2` bound):** Adding the `(k + 1)`-st subtree to the
`C(k + 1, 2)`-leaf star preserves `Compact-LP` feasibility of `x_i = 1/2` and strengthens the gap
to `(k + 1) / 2`. -/
theorem lemma8_star_full_gap (k : Nat) (hk : 2 ≤ k) :
    (starInstFull k hk).IsIntersectingAt 0 ∧ (starInstFull k hk).IsUnitWeight ∧
    (starInstFull k hk).IsSingletonFeasible ∧ CompactLPFeasible (starInstFull k hk) (fun _ => 1 / 2) ∧
    (starInstFull k hk).lpObj (fun _ => 1 / 2) = ((k + 1 : Nat) : Rat) / 2 ∧
    (starInstFull k hk).optIntWeight ≤ 1 :=
  lemma8_star_gap_gen k (k + 1) hk (Nat.le_refl _)

/-! ## Section 3: Pure-`Rat` `IsRatPSD`, `LS_+^2`, `Lemma 21`, `Lemma 9`, & `LS_+^1` Separation -/

/-- Homogenization cone `cone(K)` of a polytope `K ⊆ [0, 1]^n` over pure `Rat`. -/
def InHomogCone {n : Nat} (K : (Fin n → Rat) → Prop) (v : Fin (n + 1) → Rat) : Prop :=
  0 ≤ v 0 ∧ (v 0 = 0 → ∀ i : Fin n, v i.succ = 0) ∧ (0 < v 0 → K (fun i => v i.succ / v 0))

/-- Rational quadratic form `z^T Y z` over `Fin d`. -/
def ratQuadForm {d : Nat} (Y : Fin d → Fin d → Rat) (z : Fin d → Rat) : Rat :=
  ratListSum (List.finRange d) fun i => ratListSum (List.finRange d) fun j => z i * Y i j * z j

/-- Pure-`Rat` positive semidefiniteness: symmetric `Y` with `z^T Y z ≥ 0` for all `z : Fin d → Rat`. -/
def IsRatPSD {d : Nat} (Y : Fin d → Fin d → Rat) : Prop :=
  (∀ i j, Y i j = Y j i) ∧ ∀ z : Fin d → Rat, 0 ≤ ratQuadForm Y z

/-- Lovász-Schrijver protection matrix `Y ∈ Q^{(n+1)×(n+1)}` lifting `x` over `K`. -/
structure IsLSProtectionMatrix {n : Nat} (K : (Fin n → Rat) → Prop) (x : Fin n → Rat)
    (Y : Fin (n + 1) → Fin (n + 1) → Rat) : Prop where
  -- Symmetry `Y_{a, b} = Y_{b, a}`.
  symm : ∀ a b, Y a b = Y b a
  -- Normalization `Y_{0, 0} = 1`.
  zero_zero : Y 0 0 = 1
  -- First row equals `(1, x)`.
  first_row : ∀ i : Fin n, Y 0 i.succ = x i
  -- Diagonal equals `(1, x)`.
  diag : ∀ i : Fin n, Y i.succ i.succ = x i
  -- Positive column `Y e_{j+1} ∈ cone(K)`.
  col_mem : ∀ j : Fin n, InHomogCone K (fun a => Y a j.succ)
  -- Complement column `Y (e_0 - e_{j+1}) ∈ cone(K)`.
  comp_mem : ∀ j : Fin n, InHomogCone K (fun a => Y a 0 - Y a j.succ)

/-- One round of the Lovász-Schrijver linear lift-and-project operator `LS(K)`. -/
def InLS {n : Nat} (K : (Fin n → Rat) → Prop) (x : Fin n → Rat) : Prop :=
  ∃ Y, IsLSProtectionMatrix K x Y

/-- One round of the Lovász-Schrijver SDP lift-and-project operator `LS_+(K)`. -/
def InLSPlus {n : Nat} (K : (Fin n → Rat) → Prop) (x : Fin n → Rat) : Prop :=
  ∃ Y, IsLSProtectionMatrix K x Y ∧ IsRatPSD Y

/-- Two rounds of the Lovász-Schrijver SDP operator `LS_+^2(K) = LS_+(LS_+(K))`. -/
def InLSPlus2 {n : Nat} (K : (Fin n → Rat) → Prop) (x : Fin n → Rat) : Prop :=
  InLSPlus (InLSPlus K) x

private theorem isLSProtectionMatrix_mono {n : Nat} {K₁ K₂ : (Fin n → Rat) → Prop}
    (himp : ∀ x, K₁ x → K₂ x) {x : Fin n → Rat} {Y : Fin (n + 1) → Fin (n + 1) → Rat}
    (hY : IsLSProtectionMatrix K₁ x Y) : IsLSProtectionMatrix K₂ x Y where
  symm := hY.symm; zero_zero := hY.zero_zero; first_row := hY.first_row; diag := hY.diag
  col_mem j := ⟨(hY.col_mem j).1, (hY.col_mem j).2.1, fun hp => himp _ ((hY.col_mem j).2.2 hp)⟩
  comp_mem j := ⟨(hY.comp_mem j).1, (hY.comp_mem j).2.1, fun hp => himp _ ((hY.comp_mem j).2.2 hp)⟩

/-- Monotonicity of `LS` and `LS_+`: `LS_+^2(K) ⊆ LS_+(LS(K))`. -/
theorem inLSPlus2_to_lsPlus_ls {n : Nat} {K : (Fin n → Rat) → Prop} {x : Fin n → Rat}
    (hx : InLSPlus2 K x) : InLSPlus (InLS K) x := by
  rcases hx with ⟨Y, hY, hPSD⟩
  exact ⟨Y, isLSProtectionMatrix_mono (fun _ ⟨Y', hY', _⟩ => ⟨Y', hY'⟩) hY, hPSD⟩

/-- Every `x ∈ LS(Nat-LP)` is already `Nat-LP`-feasible (`Nat-LP` convexity). -/
theorem inLS_natLP_subset (I : TreePackingInst) {x : Fin I.n → Rat}
    (hx : InLS (NatLPFeasible I) x) : NatLPFeasible I x := by
  rcases hx with ⟨Y, hY⟩
  by_cases hn : I.n = 0
  · exact ⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega),
      fun e => by
        rw [ratListSum_eq_zero_of_forall fun i _ => absurd i.isLt (by omega)]; exact I.cap_nonneg e⟩
  · let j0 : Fin I.n := ⟨0, by omega⟩
    have hcol := hY.col_mem j0; have hcomp := hY.comp_mem j0
    have hlam0 : 0 ≤ x j0 := by simpa [hY.first_row j0] using hcol.1
    have hlam1 : 0 ≤ 1 - x j0 := by simpa [hY.zero_zero, hY.first_row j0] using hcomp.1
    have hsum_row : ∀ i : Fin I.n, Y i.succ j0.succ + (Y i.succ 0 - Y i.succ j0.succ) = x i := fun i => by
      rw [Rat.sub_eq_add_neg, Rat.add_comm (Y i.succ 0), ← Rat.add_assoc, Rat.add_neg_cancel,
        Rat.zero_add, hY.symm, hY.first_row i]
    by_cases h0 : x j0 = 0
    · have hv0 : Y 0 j0.succ = 0 := by rw [hY.first_row j0, h0]
      have hz : ∀ i : Fin I.n, Y i.succ j0.succ = 0 := hcol.2.1 hv0
      have h1 : Y 0 0 - Y 0 j0.succ = 1 := by rw [hY.zero_zero, hv0, rat_sub_zero]
      have hk : NatLPFeasible I (fun i => (Y i.succ 0 - Y i.succ j0.succ) / (Y 0 0 - Y 0 j0.succ)) :=
        hcomp.2.2 (by dsimp only; rw [h1]; exact Rat.natCast_pos.mpr (by decide))
      have heq : (fun i : Fin I.n => (Y i.succ 0 - Y i.succ j0.succ) / (Y 0 0 - Y 0 j0.succ)) = x := by
        funext i; rw [h1, rat_div_one, ← hsum_row i, hz i, Rat.zero_add]
      rwa [heq] at hk
    · by_cases h1 : 1 - x j0 = 0
      · have hw0 : Y 0 0 - Y 0 j0.succ = 0 := by rw [hY.zero_zero, hY.first_row j0, h1]
        have hz : ∀ i : Fin I.n, Y i.succ 0 - Y i.succ j0.succ = 0 := hcomp.2.1 hw0
        have hxj : x j0 = 1 := by
          have := congrArg (· + x j0) h1
          rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-x j0),
            Rat.add_neg_cancel, Rat.add_zero] at this; exact this.symm
        have hk : NatLPFeasible I (fun i => Y i.succ j0.succ / Y 0 j0.succ) :=
          hcol.2.2 (by dsimp only; rw [hY.first_row j0, hxj]; exact Rat.natCast_pos.mpr (by decide))
        have heq : (fun i : Fin I.n => Y i.succ j0.succ / Y 0 j0.succ) = x := by
          funext i; rw [hY.first_row j0, hxj, rat_div_one, ← hsum_row i, hz i, Rat.add_zero]
        rwa [heq] at hk
      · let x1 : Fin I.n → Rat := fun i => Y i.succ j0.succ / Y 0 j0.succ
        let x2 : Fin I.n → Rat := fun i => (Y i.succ 0 - Y i.succ j0.succ) / (Y 0 0 - Y 0 j0.succ)
        have hx1 : NatLPFeasible I x1 :=
          hcol.2.2 (by dsimp only; rw [hY.first_row j0]; exact Rat.lt_of_le_of_ne hlam0 (Ne.symm h0))
        have hx2 : NatLPFeasible I x2 :=
          hcomp.2.2 (by dsimp only; rw [hY.zero_zero, hY.first_row j0]; exact Rat.lt_of_le_of_ne hlam1 (Ne.symm h1))
        have hcomb : ∀ i : Fin I.n, x i = x j0 * x1 i + (1 - x j0) * x2 i := fun i => by
          dsimp only [x1, x2]; rw [hY.zero_zero, hY.first_row j0, Rat.mul_comm (x j0),
            Rat.div_mul_cancel h0, Rat.mul_comm (1 - x j0), Rat.div_mul_cancel h1]
          exact (hsum_row i).symm
        have hsum1 : x j0 + (1 - x j0) = 1 := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm (1 : Rat), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        refine ⟨fun i => ?_, fun i => ?_, fun e => ?_⟩
        · rw [hcomb i]
          simpa [Rat.add_zero] using
            rat_add_le_add (Rat.mul_nonneg hlam0 (hx1.x_nonneg i)) (Rat.mul_nonneg hlam1 (hx2.x_nonneg i))
        · rw [hcomb i]
          have hle := rat_add_le_add
            (by simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hx1.x_le_one i) hlam0)
            (by simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hx2.x_le_one i) hlam1)
          rwa [hsum1] at hle
        have hsplit : ratListSum (List.finRange I.n) (fun i => if I.span i e then I.demand i * x i else 0) =
            x j0 * ratListSum (List.finRange I.n) (fun i => if I.span i e then I.demand i * x1 i else 0) +
            (1 - x j0) * ratListSum (List.finRange I.n) (fun i => if I.span i e then I.demand i * x2 i else 0) := by
          rw [ratListSum_mul_left, ratListSum_mul_left, ← ratListSum_add]
          refine ratListSum_congr fun i _ => ?_
          cases I.span i e
          · simp [Rat.add_zero]
          · simp only [↓reduceIte, hcomb i, Rat.mul_add]
            congr 1 <;> (rw [← Rat.mul_assoc, Rat.mul_comm (I.demand i), Rat.mul_assoc])
        rw [hsplit]
        have hle := rat_add_le_add (Rat.mul_le_mul_of_nonneg_left (hx1.cap_le e) hlam0)
          (Rat.mul_le_mul_of_nonneg_left (hx2.cap_le e) hlam1)
        rwa [← Rat.add_mul, hsum1, Rat.one_mul] at hle

/-- **Lemma 21 (`Appendix C`, sharp form `LS_+(LS(Nat-LP))`):** Every `x ∈ LS_+(LS(Nat-LP))`
satisfies `∑_{i ∈ S} x_i ≤ 1` for every pairwise infeasible clique `S`. -/
theorem lemma21_lsPlus_ls_clique_ineq (I : TreePackingInst) {x : Fin I.n → Rat}
    (hx : InLSPlus (InLS (NatLPFeasible I)) x) {S : Fin I.n → Bool}
    (hclique : I.PairwiseInfeasibleClique S) :
    ratListSum (List.finRange I.n) (fun i => if S i then x i else 0) ≤ 1 := by
  rcases hx with ⟨Y, hY, hPSD⟩
  have hzero_off : ∀ i j : Fin I.n, i ≠ j → ¬ I.PairFeasible i j → Y i.succ j.succ = 0 := by
    intro i j hne hinfeas
    by_cases h0 : Y i.succ j.succ = 0
    · exact h0
    · exfalso
      have hcol_i := hY.col_mem i
      have hY0i_ne : Y 0 i.succ ≠ 0 := fun hz => h0 (by rw [hY.symm]; exact hcol_i.2.1 hz j)
      let x' : Fin I.n → Rat := fun t => Y t.succ i.succ / Y 0 i.succ
      have hx' : InLS (NatLPFeasible I) x' := hcol_i.2.2 (Rat.lt_of_le_of_ne hcol_i.1 (Ne.symm hY0i_ne))
      have hx'_nat : NatLPFeasible I x' := inLS_natLP_subset I hx'
      have hx'i : x' i = 1 := by
        dsimp only [x']; rw [hY.diag i, hY.first_row i, Rat.div_def]
        exact Rat.mul_inv_cancel _ (by rwa [← hY.first_row i])
      have hx'j_ne : x' j ≠ 0 := fun hz => by
        dsimp only [x'] at hz; have := congrArg (· * Y 0 i.succ) hz
        rw [Rat.div_mul_cancel hY0i_ne, Rat.zero_mul, hY.symm] at this; exact h0 this
      have hx'j_pos : 0 < x' j := Rat.lt_of_le_of_ne (hx'_nat.x_nonneg j) (Ne.symm hx'j_ne)
      rcases hx' with ⟨Y', hY'⟩
      have hcomp0 : Y' 0 0 - Y' 0 i.succ = 0 := by rw [hY'.zero_zero, hY'.first_row i, hx'i, Rat.sub_self]
      have hY'ji : Y' j.succ i.succ = x' j := by
        have hsub0 : Y' j.succ 0 - Y' j.succ i.succ = 0 := (hY'.comp_mem i).2.1 hcomp0 j
        have h1 := congrArg (· + Y' j.succ i.succ) hsub0
        rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-Y' j.succ i.succ),
          Rat.add_neg_cancel, Rat.add_zero, hY'.symm, hY'.first_row j] at h1
        exact h1.symm
      let x'' : Fin I.n → Rat := fun t => Y' t.succ j.succ / Y' 0 j.succ
      have hx'' : NatLPFeasible I x'' :=
        (hY'.col_mem j).2.2 (by dsimp only; rw [hY'.first_row j]; exact hx'j_pos)
      have hx''i : x'' i = 1 := by
        dsimp only [x'']; rw [hY'.symm i.succ j.succ, hY'ji, hY'.first_row j, Rat.div_def]
        exact Rat.mul_inv_cancel _ hx'j_ne
      have hx''j : x'' j = 1 := by
        dsimp only [x'']; rw [hY'.diag j, hY'.first_row j, Rat.div_def]
        exact Rat.mul_inv_cancel _ hx'j_ne
      apply hinfeas; intro e hsi hsj
      have hle := pair_le_ratListSum (List.nodup_finRange I.n)
        (f := fun t => if I.span t e then I.demand t * x'' t else 0)
        (fun t _ => by cases I.span t e; exact Rat.le_refl; exact Rat.mul_nonneg (I.demand_nonneg t) (hx''.x_nonneg t))
        (List.mem_finRange i) (List.mem_finRange j) hne
      simp only [hsi, hsj, hx''i, hx''j, ↓reduceIte, Rat.mul_one] at hle
      exact Rat.le_trans hle (hx''.cap_le e)
  let z : Fin (I.n + 1) → Rat := Fin.cases 1 (fun i => if S i then -1 else 0)
  let sumS : Rat := ratListSum (List.finRange I.n) (fun i => if S i then x i else 0)
  have hrow0 : ratListSum (List.finRange (I.n + 1)) (fun b => z 0 * Y 0 b * z b) = 1 - sumS := by
    rw [List.finRange_succ, ratListSum_cons, ratListSum_map]
    have h00 : z 0 * Y 0 0 * z 0 = 1 := by simp [z, hY.zero_zero]
    have hrest : ratListSum (List.finRange I.n) (fun j => z 0 * Y 0 j.succ * z j.succ) = -sumS := by
      rw [← ratListSum_neg]; refine ratListSum_congr fun j _ => ?_
      dsimp only [z]; simp only [Fin.cases_zero, Fin.cases_succ, Rat.one_mul, hY.first_row j]
      cases S j
      · simp
      · simp only [↓reduceIte, rat_mul_neg, Rat.mul_one]
    rw [h00, hrest, Rat.sub_eq_add_neg]
  have hrows : ratListSum (List.finRange I.n)
      (fun i => ratListSum (List.finRange (I.n + 1)) (fun b => z i.succ * Y i.succ b * z b)) = 0 := by
    refine ratListSum_eq_zero_of_forall fun i _ => ?_
    rw [List.finRange_succ, ratListSum_cons, ratListSum_map]
    cases hSi : S i
    · have hz0 : z i.succ = 0 := by simp [z, hSi]
      rw [hz0, Rat.zero_mul, Rat.zero_mul, Rat.zero_add]
      exact ratListSum_eq_zero_of_forall fun j _ => by rw [Rat.zero_mul, Rat.zero_mul]
    · have hzi : z i.succ = -1 := by simp [z, hSi]
      have hcol0 : z i.succ * Y i.succ 0 * z 0 = -x i := by
        rw [hzi, hY.symm, hY.first_row i]; dsimp only [z]
        rw [Fin.cases_zero, Rat.mul_one, rat_neg_mul, Rat.one_mul]
      have htail : ratListSum (List.finRange I.n) (fun j => z i.succ * Y i.succ j.succ * z j.succ) = x i := by
        rw [ratListSum_eq_single (List.nodup_finRange I.n) (List.mem_finRange i)]
        · rw [hzi, hY.diag i, rat_neg_mul, Rat.one_mul, rat_mul_neg, Rat.mul_one, rat_neg_neg]
        · intro j _ hne
          cases hSj : S j
          · have hzj : z j.succ = 0 := by simp [z, hSj]
            rw [hzj, Rat.mul_zero]
          · rw [hzero_off i j (Ne.symm hne) (hclique i j hSi hSj (Ne.symm hne)), Rat.mul_zero, Rat.zero_mul]
      rw [hcol0, htail, Rat.add_comm (-x i) (x i), Rat.add_neg_cancel]
  have hquad : ratQuadForm Y z = 1 - sumS := by
    let F : Fin (I.n + 1) → Rat := fun a => ratListSum (List.finRange (I.n + 1)) (fun b => z a * Y a b * z b)
    change ratListSum (List.finRange (I.n + 1)) F = 1 - sumS
    rw [List.finRange_succ, ratListSum_cons, ratListSum_map]
    change (ratListSum (List.finRange (I.n + 1)) fun b => z 0 * Y 0 b * z b) +
      ratListSum (List.finRange I.n) (fun i => ratListSum (List.finRange (I.n + 1))
        (fun b => z i.succ * Y i.succ b * z b)) = 1 - sumS
    rw [hrow0, hrows, Rat.add_zero]
  exact rat_sub_nonneg_iff.mp (hquad ▸ hPSD.2 z)

/-- **Lemma 21 (`Appendix C`, `LS_+^2`):** Every `x ∈ LS_+^2(Nat-LP)` satisfies all pairwise
infeasible clique inequalities `∑_{i ∈ S} x_i ≤ 1`. -/
theorem lemma21_lsPlus2_clique_ineq (I : TreePackingInst) {x : Fin I.n → Rat}
    (hx : InLSPlus2 (NatLPFeasible I) x) {S : Fin I.n → Bool}
    (hclique : I.PairwiseInfeasibleClique S) :
    ratListSum (List.finRange I.n) (fun i => if S i then x i else 0) ≤ 1 :=
  lemma21_lsPlus_ls_clique_ineq I (inLSPlus2_to_lsPlus_ls hx) hclique

/-- **Polytopal Inclusion (`LS_+^2(Nat-LP) ⊆ Compact-LP`):** Two rounds of Lovász-Schrijver SDP
dominate `Compact-LP`. -/
theorem lsPlus2_subset_compactLP (I : TreePackingInst) {x : Fin I.n → Rat}
    (hx : InLSPlus2 (NatLPFeasible I) x) : CompactLPFeasible I x where
  toNatLPFeasible :=
    let ⟨Y, hY, _⟩ := inLSPlus2_to_lsPlus_ls hx
    inLS_natLP_subset I ⟨Y, isLSProtectionMatrix_mono (fun _ h => inLS_natLP_subset I h) hY⟩
  blocking_le _ _ _ hv ha :=
    lemma21_lsPlus2_clique_ineq I hx (I.lemma3_blockingSet_pairwise_infeasible hv ha)

/-- **Lemma 9 (`Section 1` & `Appendix C`):** Any `x ∈ LS_+^2(Nat-LP)` lies in `Compact-LP`,
scales into `Rank-LP` by `1 / (4k + 1)`, and satisfies the full `Compact-LP` integrality-gap upper
bounds for `k-TreePacking`. -/
theorem lemma9_lsPlus2_integrality_gap (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {x : Fin I.n → Rat} (hx : InLSPlus2 (NatLPFeasible I) x) :
    CompactLPFeasible I x ∧
    RankLPFeasible I (fun i => x i / ((4 * I.k + 1 : Nat) : Rat)) ∧
    I.lpObj x ≤ ((4 * ceilLog2 (2 * I.n) * (4 * I.k + 1) *
      min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat) * I.optIntWeight :=
  let hcmp := lsPlus2_subset_compactLP I hx
  ⟨hcmp, theorem5_compactLP_to_rankLP I hsf hcmp, theorem20_kTreePacking_general I hsf hcmp⟩

/-- `UFP-tree` specialization of **Lemma 9**: `x ∈ LS_+^2(Nat-LP)` satisfies `x / 9 ∈ Rank-LP`
and `lpObj x ≤ 36 * ceilLog2(2n) * min(phiLog2 m, phiLog2(4n)) * optIntWeight`. -/
theorem lemma9_lsPlus2_ufp_gap (U : UFPTreeInst) (hsf : U.toTreePacking.IsSingletonFeasible)
    {x : Fin U.n → Rat} (hx : InLSPlus2 (NatLPFeasible U.toTreePacking) x) :
    CompactLPFeasible U.toTreePacking x ∧
    RankLPFeasible U.toTreePacking (fun i => x i / 9) ∧
    U.toTreePacking.lpObj x ≤ ((36 * ceilLog2 (2 * U.n) *
      min (phiLog2 U.m) (phiLog2 (4 * U.n)) : Nat) : Rat) * U.toTreePacking.optIntWeight :=
  let hcmp := lsPlus2_subset_compactLP U.toTreePacking hx
  ⟨hcmp, theorem5_ufp_compactLP_to_rankLP U hsf hcmp, theorem4_ufp_general U hsf hcmp⟩

/-- Strict `LS_+^1` counterexample instance: 3 tasks on a single edge of capacity `5`, each of
demand `3` and weight `1` (exact integer scaling of `c = 1, d = 3/5`). -/
def ls1CounterInst : UFPTreeInst where
  m := 1; n := 3; tree := pathTree 1
  cap _ := 5; cap_nonneg _ := by decide
  s _ := 0; t _ := 1
  demand _ := 3; demand_nonneg _ := by decide
  weight _ := 1; weight_nonneg _ := by decide

/-- Rational PSD protection matrix witnessing `(1/2, 1/2, 1/2) ∈ LS_+^1(Nat-LP)` on
`ls1CounterInst`: `Y_{0,0} = 1`, `Y_{0,i} = Y_{i,0} = Y_{i,i} = 1/2`, `Y_{i,j} = 1/6` (`i ≠ j`). -/
def ls1CounterY (a b : Fin 4) : Rat :=
  if a = 0 ∧ b = 0 then 1
  else if a = 0 ∨ b = 0 ∨ a = b then 1 / 2
  else 1 / 6

private theorem ls1CounterY_psd : IsRatPSD ls1CounterY := by
  refine ⟨fun a b => by
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
      | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl,
    fun z => ?_⟩
  let a := z 0; let b := z 1; let c := z 2; let d := z 3
  let s := b + c + d; let q := b * b + c * c + d * d
  have h16_add : (1 / 6 : Rat) + 1 / 6 = 1 / 3 := by
    rw [Rat.div_def, ← Rat.add_mul, rat_one_add_one]
    have h6 : (6 : Rat) = 2 * 3 := (rat_nat_mul 2 3).symm
    rw [h6, Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_comm (2 : Rat) (3 : Rat)⁻¹,
      Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one, Rat.div_def, Rat.one_mul]
  have h16_13 : (1 / 6 : Rat) + 1 / 3 = 1 / 2 := by
    rw [← h16_add, ← Rat.add_assoc, Rat.div_def, ← Rat.add_mul, ← Rat.add_mul]
    have h3 : (1 : Rat) + 1 + 1 = 3 := by rw [rat_one_add_one]; exact rat_nat_add 2 1
    have h6 : (6 : Rat) = 3 * 2 := (rat_nat_mul 3 2).symm
    rw [h3, h6, Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_comm (3 : Rat) (2 : Rat)⁻¹,
      Rat.mul_assoc, Rat.mul_inv_cancel (3 : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))),
      Rat.mul_one, Rat.div_def, Rat.one_mul]
  have hsq2 : ∀ u v : Rat, (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := fun u v => by
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm v u, Rat.add_assoc (u * u),
      ← Rat.add_assoc (u * v)]
    have h2 : u * v + u * v = 2 * (u * v) := by
      calc u * v + u * v = 1 * (u * v) + 1 * (u * v) := by rw [Rat.one_mul]
        _ = (1 + 1) * (u * v) := by rw [Rat.add_mul]
        _ = 2 * (u * v) := by rw [rat_one_add_one]
    rw [h2, Rat.add_comm (2 * (u * v)) (v * v), ← Rat.add_assoc]
  have hsub2 : ∀ u v : Rat, (u - v) * (u - v) = (u * u + v * v) + -(2 * (u * v)) := fun u v => by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_mul_neg, rat_neg_mul,
      rat_neg_mul, rat_mul_neg, rat_neg_neg, Rat.mul_comm v u, Rat.add_assoc (u * u),
      ← Rat.add_assoc (-(u * v))]
    have h2 : -(u * v) + -(u * v) = -(2 * (u * v)) := by
      rw [← Rat.neg_add]; congr 1
      calc u * v + u * v = 1 * (u * v) + 1 * (u * v) := by rw [Rat.one_mul]
        _ = (1 + 1) * (u * v) := by rw [Rat.add_mul]
        _ = 2 * (u * v) := by rw [rat_one_add_one]
    rw [h2, Rat.add_comm (-(2 * (u * v))) (v * v), ← Rat.add_assoc]
  have hss_id : s * s = q + (2 * (b * c) + 2 * (c * d) + 2 * (d * b)) := by
    dsimp only [s, q]
    rw [hsq2 (b + c) d, hsq2 b c, Rat.add_mul b c d, Rat.mul_add 2 (b * d), Rat.mul_comm b d]
    simp only [Rat.add_assoc]; congr 1; congr 1
    rw [rat_add_sw (2 * (b * c)) (d * d)]; congr 1; congr 1
    rw [Rat.add_comm (2 * (d * b)) (2 * (c * d))]
  have hquad_eq : ratQuadForm ls1CounterY z = a * a + a * s + (1 / 6) * (s * s) + (1 / 3) * q := by
    unfold ratQuadForm
    have h4 : List.finRange 4 = [0, 1, 2, 3] := rfl
    rw [h4]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero]
    change (a * 1 * a + (a * (1 / 2) * b + (a * (1 / 2) * c + a * (1 / 2) * d))) +
      ((b * (1 / 2) * a + (b * (1 / 2) * b + (b * (1 / 6) * c + b * (1 / 6) * d))) +
       ((c * (1 / 2) * a + (c * (1 / 6) * b + (c * (1 / 2) * c + c * (1 / 6) * d))) +
        (d * (1 / 2) * a + (d * (1 / 6) * b + (d * (1 / 6) * c + d * (1 / 2) * d))))) = _
    have h12 : ∀ u v : Rat, u * (1 / 2) * v + v * (1 / 2) * u = u * v := fun u v => by
      rw [Rat.mul_comm u (1 / 2), Rat.mul_assoc (1 / 2), Rat.mul_comm v (1 / 2),
        Rat.mul_assoc (1 / 2), Rat.mul_comm v u, ← Rat.add_mul, rat_half_add_half, Rat.one_mul]
    have h16 : ∀ u v : Rat, u * (1 / 6) * v + v * (1 / 6) * u = (1 / 3) * (u * v) := fun u v => by
      rw [Rat.mul_comm u (1 / 6), Rat.mul_assoc (1 / 6), Rat.mul_comm v (1 / 6),
        Rat.mul_assoc (1 / 6), Rat.mul_comm v u, ← Rat.add_mul, h16_add]
    have hss : (1 / 6) * (s * s) = (1 / 6) * q + (1 / 3) * (b * c + c * d + d * b) := by
      have h1 : s * s = q + 2 * (b * c + c * d + d * b) := by
        rw [hss_id, Rat.mul_add 2 (b * c + c * d), Rat.mul_add 2 (b * c)]
      rw [h1, Rat.mul_add]; congr 1; rw [← Rat.mul_assoc]
      have h26 : (1 / 6 : Rat) * 2 = 1 / 3 := by
        rw [← rat_one_add_one, Rat.mul_add, Rat.mul_one, h16_add]
      rw [h26]
    have hcomb_q : (1 / 6) * (s * s) + (1 / 3) * q = (1 / 2) * q + (1 / 3) * (b * c + c * d + d * b) := by
      rw [hss, Rat.add_assoc ((1 / 6) * q), Rat.add_comm ((1 / 3) * (b * c + c * d + d * b)),
        ← Rat.add_assoc ((1 / 6) * q), ← Rat.add_mul (1 / 6) (1 / 3) q, h16_13]
    rw [Rat.add_assoc (a * a + a * s), hcomb_q]
    have hcr : a * s = (a * (1 / 2) * b + b * (1 / 2) * a) +
        ((a * (1 / 2) * c + c * (1 / 2) * a) + (a * (1 / 2) * d + d * (1 / 2) * a)) := by
      rw [h12 a b, h12 a c, h12 a d]; simp only [s, Rat.mul_add, Rat.add_assoc]
    have hsq_half : ∀ u : Rat, (1 / 2) * (u * u) = u * (1 / 2) * u := fun u => by
      rw [← Rat.mul_assoc, Rat.mul_comm (1 / 2) u]
    have hqq : (1 / 2) * q = b * (1 / 2) * b + (c * (1 / 2) * c + d * (1 / 2) * d) := by
      simp only [q, Rat.mul_add, Rat.add_assoc, hsq_half]
    have hpp : (1 / 3) * (b * c + c * d + d * b) =
        (b * (1 / 6) * c + c * (1 / 6) * b) +
        ((c * (1 / 6) * d + d * (1 / 6) * c) + (d * (1 / 6) * b + b * (1 / 6) * d)) := by
      rw [h16 b c, h16 c d, h16 d b]; simp only [Rat.mul_add, Rat.add_assoc]
    rw [Rat.mul_one, hcr, hqq, hpp]; ac_rfl
  have hsq_a : 0 ≤ a * a + a * s + (1 / 4) * (s * s) := by
    have heq : (a + s / 2) * (a + s / 2) = a * a + a * s + (1 / 4) * (s * s) := by
      rw [Rat.add_mul, Rat.mul_add, Rat.mul_add]
      have hm : a * (s / 2) + s / 2 * a = a * s := by
        rw [Rat.div_def, Rat.mul_comm (s * (2 : Rat)⁻¹) a, ← Rat.mul_assoc,
          ← Rat.mul_add, ← Rat.one_mul (2 : Rat)⁻¹, ← Rat.add_mul, rat_one_add_one,
          Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one]
      have ht : s / 2 * (s / 2) = (1 / 4) * (s * s) := by
        simp only [Rat.div_def, Rat.one_mul]
        rw [Rat.mul_assoc s (2 : Rat)⁻¹, Rat.mul_comm (2 : Rat)⁻¹ (s * (2 : Rat)⁻¹),
          Rat.mul_assoc s (2 : Rat)⁻¹, ← Rat.mul_assoc s s, Rat.mul_comm (s * s)]
        congr 1; rw [← Rat.inv_mul_rev]; congr 1; exact rat_nat_mul 2 2
      rw [Rat.add_assoc (a * a), ← Rat.add_assoc (a * (s / 2)), hm, ht, Rat.add_assoc]
    rw [← heq]; exact rat_sq_nonneg _
  have hcs3 : s * s ≤ 3 * q := by
    have hnn : 0 ≤ (b - c) * (b - c) + (c - d) * (c - d) + (d - b) * (d - b) := by
      have h1 := rat_add_le_add (rat_sq_nonneg (b - c)) (rat_sq_nonneg (c - d))
      rw [Rat.add_zero] at h1; simpa [Rat.add_zero] using rat_add_le_add h1 (rat_sq_nonneg (d - b))
    have hdiff : (b - c) * (b - c) + (c - d) * (c - d) + (d - b) * (d - b) + s * s = 3 * q := by
      rw [hsub2 b c, hsub2 c d, hsub2 d b, hss_id]
      have hcancel : ∀ x1 y1 x2 y2 x3 y3 z0 : Rat,
          (x1 + -y1) + (x2 + -y2) + (x3 + -y3) + (z0 + (y1 + y2 + y3)) = x1 + x2 + x3 + z0 := by
        intro x1 y1 x2 y2 x3 y3 z0
        have hc : ∀ u : Rat, -u + u = 0 := fun u => by rw [Rat.add_comm, Rat.add_neg_cancel]
        have hstep : ∀ A B u : Rat, (A + -u) + (B + u) = A + B := fun A B u => by
          rw [Rat.add_assoc A (-u), Rat.add_comm B u, ← Rat.add_assoc (-u) u, hc u, Rat.zero_add]
        have h1 : (x3 + -y3) + (z0 + (y1 + y2 + y3)) = x3 + (z0 + (y1 + y2)) := by
          rw [← Rat.add_assoc z0 (y1 + y2) y3, hstep x3 (z0 + (y1 + y2)) y3]
        have h2 : (x2 + -y2) + (x3 + (z0 + (y1 + y2))) = x2 + (x3 + (z0 + y1)) := by
          rw [← Rat.add_assoc z0 y1 y2, ← Rat.add_assoc x3 (z0 + y1) y2, hstep x2 (x3 + (z0 + y1)) y2]
        have h3 : (x1 + -y1) + (x2 + (x3 + (z0 + y1))) = x1 + (x2 + (x3 + z0)) := by
          rw [← Rat.add_assoc x3 z0 y1, ← Rat.add_assoc x2 (x3 + z0) y1, hstep x1 (x2 + (x3 + z0)) y1]
        rw [Rat.add_assoc ((x1 + -y1) + (x2 + -y2)), h1, Rat.add_assoc (x1 + -y1), h2, h3]
        ac_rfl
      rw [hcancel]
      have h3 : (3 : Rat) = 1 + 1 + 1 := by rw [rat_one_add_one]; exact (rat_nat_add 2 1).symm
      rw [h3, Rat.add_mul, Rat.add_mul, Rat.one_mul]; dsimp only [q]; ac_rfl
    have h1 := (Rat.add_le_add_right (c := s * s)).mpr hnn
    rwa [Rat.zero_add, hdiff] at h1
  have hq_nn : 0 ≤ q := by
    have h1 := rat_add_le_add (rat_sq_nonneg b) (rat_sq_nonneg c)
    rw [Rat.add_zero] at h1; simpa [Rat.add_zero] using rat_add_le_add h1 (rat_sq_nonneg d)
  have htail_le : (1 / 4) * (s * s) ≤ (1 / 6) * (s * s) + (1 / 3) * q := by
    have h1 : (1 / 12) * (s * s) ≤ (1 / 3) * q := by
      have hm := Rat.mul_le_mul_of_nonneg_left hcs3 (rat_div_nonneg (by decide) (by decide) : (0 : Rat) ≤ 1 / 12)
      have h312 : (1 / 12 : Rat) * (3 * q) = (1 / 4) * q := by
        rw [← Rat.mul_assoc]; congr 1
        rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul]
        have h12 : (12 : Rat) = 3 * 4 := (rat_nat_mul 3 4).symm
        rw [h12, Rat.inv_mul_rev, Rat.mul_assoc,
          Rat.inv_mul_cancel (3 : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))), Rat.mul_one]
      have h43 : (1 / 4 : Rat) * q ≤ (1 / 3) * q :=
        Rat.mul_le_mul_of_nonneg_right (by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
          exact rat_inv_le_inv (Rat.natCast_pos.mpr (by decide)) (Rat.natCast_le_natCast.mpr (by decide))) hq_nn
      exact Rat.le_trans hm (h312 ▸ h43)
    have h16_112 : (1 / 6 : Rat) + 1 / 12 = 1 / 4 := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      have h6 : (6 : Rat)⁻¹ = 2 * (12 : Rat)⁻¹ := by
        have h12 : (12 : Rat) = 2 * 6 := (rat_nat_mul 2 6).symm
        rw [h12, Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_comm (2 : Rat) (6 : Rat)⁻¹,
          Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one]
      rw [h6]
      have h21 : (2 : Rat) + 1 = 3 := rat_nat_add 2 1
      have h34 : (12 : Rat) = 3 * 4 := (rat_nat_mul 3 4).symm
      calc 2 * (12 : Rat)⁻¹ + (12 : Rat)⁻¹ = 2 * (12 : Rat)⁻¹ + 1 * (12 : Rat)⁻¹ := by rw [Rat.one_mul]
        _ = (2 + 1) * (12 : Rat)⁻¹ := by rw [Rat.add_mul]
        _ = 3 * (3 * 4 : Rat)⁻¹ := by rw [h21, h34]
        _ = 1 / 4 := by
          rw [Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_comm (3 : Rat) (4 : Rat)⁻¹, Rat.mul_assoc,
            Rat.mul_inv_cancel (3 : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))),
            Rat.mul_one, Rat.div_def, Rat.one_mul]
    have h2 := (Rat.add_le_add_left (c := (1 / 6) * (s * s))).mpr h1
    rwa [← Rat.add_mul, h16_112] at h2
  rw [hquad_eq, Rat.add_assoc (a * a + a * s)]
  exact Rat.le_trans hsq_a ((Rat.add_le_add_left (c := a * a + a * s)).mpr htail_le)

/-- **Strict `LS_+^1` vs `LS_+^2` Separation:** On `ls1CounterInst`, `x = (1/2, 1/2, 1/2)` lies in
`LS_+^1(Nat-LP)` yet violates `Compact-LP` (and therefore `LS_+^2(Nat-LP)`), proving 2 rounds are
strictly necessary for `Lemma 21`. -/
theorem ls1_strict_counterexample :
    InLSPlus (NatLPFeasible ls1CounterInst.toTreePacking) (fun _ => 1 / 2) ∧
    ¬ CompactLPFeasible ls1CounterInst.toTreePacking (fun _ => 1 / 2) ∧
    ¬ InLSPlus2 (NatLPFeasible ls1CounterInst.toTreePacking) (fun _ => 1 / 2) := by
  have h12_pos : (0 : Rat) < 1 / 2 := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr rat_two_pos
  have h12_div : ((1 : Rat) / 2) / (1 / 2) = 1 :=
    by rw [Rat.div_def]; exact Rat.mul_inv_cancel _ (Rat.ne_of_gt h12_pos)
  have h16_div : ((1 : Rat) / 6) / (1 / 2) = 1 / 3 := by
    have h6 : (6 : Rat) = 2 * 3 := (rat_nat_mul 2 3).symm
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_inv, h6,
      Rat.inv_mul_rev, Rat.mul_assoc, Rat.inv_mul_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one,
      Rat.div_def, Rat.one_mul]
  have hsub_12 : (1 : Rat) - 1 / 2 = 1 / 2 := by
    have := congrArg (· + -((1 : Rat) / 2)) rat_half_add_half
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at this
    exact this.symm
  have hsub_16 : ((1 : Rat) / 2 - 1 / 6) / (1 / 2) = 2 / 3 := by
    have h1 : (1 : Rat) / 2 - 1 / 6 = 1 / 3 := by
      have h16 : (1 : Rat) / 6 + 1 / 3 = 1 / 2 := by
        have h6 : (6 : Rat) = 3 * 2 := (rat_nat_mul 3 2).symm
        have h3 : (1 : Rat) + 2 = 3 := rat_nat_add 1 2
        have h13 : (1 : Rat) / 3 = 2 / 6 := by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, h6, Rat.inv_mul_rev, Rat.mul_comm (2 : Rat),
            Rat.mul_comm (2 : Rat)⁻¹ (3 : Rat)⁻¹, Rat.mul_assoc,
            Rat.inv_mul_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one]
        rw [h13, Rat.div_def, Rat.div_def, ← Rat.add_mul, h3, h6, Rat.inv_mul_rev, ← Rat.mul_assoc,
          Rat.mul_comm (3 : Rat) (2 : Rat)⁻¹, Rat.mul_assoc,
          Rat.mul_inv_cancel (3 : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))),
          Rat.mul_one, Rat.div_def, Rat.one_mul]
      have := congrArg (· + -((1 : Rat) / 6)) h16
      rw [Rat.add_comm ((1 : Rat) / 6), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
        ← Rat.sub_eq_add_neg] at this
      exact this.symm
    rw [h1, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_inv, Rat.mul_comm,
      Rat.div_def]
  have h3_13 : (3 : Rat) * (1 / 3) = 1 := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.mul_inv_cancel (3 : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide)))
  have h3_23 : (3 : Rat) * (2 / 3) = 2 := by
    rw [Rat.div_def, Rat.mul_comm (2 : Rat), ← Rat.mul_assoc,
      Rat.mul_inv_cancel (3 : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))), Rat.one_mul]
  have h0_div : ∀ a : Rat, (0 : Rat) / a = 0 := fun a => by rw [Rat.div_def, Rat.zero_mul]
  have hspan : ∀ i : Fin 3, ls1CounterInst.toTreePacking.span i ⟨0, by decide⟩ = true := fun i => by
    have hsp := ls1CounterInst.toTreePacking_span i ⟨0, by decide⟩
    change ls1CounterInst.toTreePacking.span i ⟨0, by decide⟩ = (pathTree 1).edgeInPath 0 1 ⟨0, by decide⟩ at hsp
    rw [hsp]; unfold RootedTree.edgeInPath; rw [pathTree_isAnc_bool, pathTree_isAnc_bool]; decide
  have h3_fin : List.finRange 3 = [0, 1, 2] := rfl
  have h3_pos : (0 : Rat) < 3 := by change (0 : Rat) < ((3 : Nat) : Rat); exact Rat.natCast_pos.mpr (by decide)
  have h13_le1 : (1 : Rat) / 3 ≤ 1 := by
    rw [rat_div_le_iff h3_pos, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (by decide)
  have h23_le1 : (2 : Rat) / 3 ≤ 1 := by
    rw [rat_div_le_iff h3_pos, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (by decide)
  have h311 : (3 : Rat) + (1 + 1) ≤ 5 := by
    change ((3 : Nat) : Rat) + (((1 : Nat) : Rat) + ((1 : Nat) : Rat)) ≤ ((5 : Nat) : Rat)
    rw [← Rat.natCast_add, ← Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr (by decide)
  have h22 : (2 : Rat) + 2 ≤ 5 := by
    change ((2 : Nat) : Rat) + ((2 : Nat) : Rat) ≤ ((5 : Nat) : Rat)
    rw [← Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr (by decide)
  have hpm : IsLSProtectionMatrix (NatLPFeasible ls1CounterInst.toTreePacking) (fun _ => 1 / 2) ls1CounterY := by
    refine ⟨ls1CounterY_psd.1, rfl,
      fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl,
      fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl,
      fun j => ?_, fun j => ?_⟩
    · have h0 : ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ = 1 / 2 :=
        match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      refine ⟨by change 0 ≤ ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ; rw [h0]; exact rat_zero_le_half,
        fun hz => absurd (by change ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ = 0 at hz; rwa [h0] at hz)
          (Rat.ne_of_gt h12_pos), fun _ => ?_⟩
      refine ⟨fun i => ?_, fun i => ?_, fun e => ?_⟩
      · match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
            change 0 ≤ ((1 : Rat) / 2) / (1 / 2); rw [h12_div]; exact Rat.natCast_nonneg
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
            change 0 ≤ ((1 : Rat) / 6) / (1 / 2); rw [h16_div]
            exact rat_div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
      · match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
            change ((1 : Rat) / 2) / (1 / 2) ≤ 1; rw [h12_div]; exact Rat.le_refl
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
            change ((1 : Rat) / 6) / (1 / 2) ≤ 1; rw [h16_div]; exact h13_le1
      · match e with
        | ⟨0, _⟩ =>
            change ratListSum (List.finRange 3) (fun i =>
              if ls1CounterInst.toTreePacking.span i ⟨0, by decide⟩ then
                (3 : Rat) * (ls1CounterY i.succ j.succ / ls1CounterY 0 j.succ) else 0) ≤ 5
            rw [h3_fin]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, hspan, ↓reduceIte]
            match j with
            | ⟨0, _⟩ =>
                change 3 * (((1 : Rat) / 2) / (1 / 2)) + (3 * (((1 : Rat) / 6) / (1 / 2)) +
                  3 * (((1 : Rat) / 6) / (1 / 2))) ≤ 5
                rw [h12_div, h16_div, Rat.mul_one, h3_13]; exact h311
            | ⟨1, _⟩ =>
                change 3 * (((1 : Rat) / 6) / (1 / 2)) + (3 * (((1 : Rat) / 2) / (1 / 2)) +
                  3 * (((1 : Rat) / 6) / (1 / 2))) ≤ 5
                rw [h12_div, h16_div, Rat.mul_one, h3_13]
                have : (1 : Rat) + (3 + 1) = 3 + (1 + 1) := by ac_rfl
                rwa [this]
            | ⟨2, _⟩ =>
                change 3 * (((1 : Rat) / 6) / (1 / 2)) + (3 * (((1 : Rat) / 6) / (1 / 2)) +
                  3 * (((1 : Rat) / 2) / (1 / 2))) ≤ 5
                rw [h12_div, h16_div, Rat.mul_one, h3_13]
                have : (1 : Rat) + (1 + 3) = 3 + (1 + 1) := by ac_rfl
                rwa [this]
    · have h0 : ls1CounterY 0 0 - ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ = 1 / 2 := by
        have hj : ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ = 1 / 2 :=
          match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
        change (1 : Rat) - ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ = 1 / 2; rw [hj, hsub_12]
      refine ⟨by change 0 ≤ ls1CounterY 0 0 - ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ
                 rw [h0]; exact rat_zero_le_half,
        fun hz => absurd
          (by change ls1CounterY 0 0 - ls1CounterY 0 (⟨j.val, j.isLt⟩ : Fin 3).succ = 0 at hz; rwa [h0] at hz)
          (Rat.ne_of_gt h12_pos), fun _ => ?_⟩
      refine ⟨fun i => ?_, fun i => ?_, fun e => ?_⟩
      · match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
            change 0 ≤ ((1 : Rat) / 2 - 1 / 2) / (1 - 1 / 2)
            rw [Rat.sub_self, h0_div]; exact Rat.le_refl
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
            change 0 ≤ ((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2); rw [hsub_12, hsub_16]
            exact rat_div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
      · match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
            change ((1 : Rat) / 2 - 1 / 2) / (1 - 1 / 2) ≤ 1
            rw [Rat.sub_self, h0_div]; exact Rat.natCast_le_natCast.mpr (by decide)
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
            change ((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2) ≤ 1; rw [hsub_12, hsub_16]; exact h23_le1
      · match e with
        | ⟨0, _⟩ =>
            change ratListSum (List.finRange 3) (fun i =>
              if ls1CounterInst.toTreePacking.span i ⟨0, by decide⟩ then
                (3 : Rat) * ((ls1CounterY i.succ 0 - ls1CounterY i.succ j.succ) /
                  (ls1CounterY 0 0 - ls1CounterY 0 j.succ)) else 0) ≤ 5
            rw [h3_fin]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, hspan, ↓reduceIte]
            match j with
            | ⟨0, _⟩ =>
                change 3 * (((1 : Rat) / 2 - 1 / 2) / (1 - 1 / 2)) +
                  (3 * (((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2)) +
                   3 * (((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2))) ≤ 5
                rw [Rat.sub_self, h0_div, Rat.mul_zero, Rat.zero_add, hsub_12, hsub_16, h3_23]; exact h22
            | ⟨1, _⟩ =>
                change 3 * (((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2)) +
                  (3 * (((1 : Rat) / 2 - 1 / 2) / (1 - 1 / 2)) +
                   3 * (((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2))) ≤ 5
                rw [Rat.sub_self, h0_div, Rat.mul_zero, Rat.zero_add, hsub_12, hsub_16, h3_23]; exact h22
            | ⟨2, _⟩ =>
                change 3 * (((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2)) +
                  (3 * (((1 : Rat) / 2 - 1 / 6) / (1 - 1 / 2)) +
                   3 * (((1 : Rat) / 2 - 1 / 2) / (1 - 1 / 2))) ≤ 5
                rw [Rat.sub_self, h0_div, Rat.mul_zero, Rat.add_zero, hsub_12, hsub_16, h3_23]; exact h22
  have hnot_cmp : ¬ CompactLPFeasible ls1CounterInst.toTreePacking (fun _ => 1 / 2) := fun hcmp => by
    have hv : ls1CounterInst.toTreePacking.spansVert ⟨0, by decide⟩ ⟨0, by decide⟩ = true :=
      (pathTree 1).vertInSubtree_of_mem List.mem_cons_self
    have ha : (⟨1, by decide⟩ : Fin 2) ∈ ls1CounterInst.toTreePacking.terminals ⟨0, by decide⟩ :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have hle := hcmp.blocking_le ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ hv ha
    have hblk : ∀ j : Fin 3,
        ls1CounterInst.toTreePacking.inBlockingSet ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ j = true := fun j => by
      change (decide (j = ⟨0, by decide⟩) ||
        (ls1CounterInst.toTreePacking.spansVert j ⟨0, by decide⟩ && decide ((3 : Rat) ≤ 3) &&
          (List.finRange 1).any (fun e => (pathTree 1).edgeInPath ⟨1, by decide⟩ ⟨0, by decide⟩ e &&
            ls1CounterInst.toTreePacking.span j e && decide ((5 : Rat) < 3 + 3)))) = true
      rw [Bool.or_eq_true]; right
      rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true]
      have h56 : (5 : Rat) < 3 + 3 := by
        change ((5 : Nat) : Rat) < ((3 : Nat) : Rat) + ((3 : Nat) : Rat)
        rw [← Rat.natCast_add]
        exact Rat.not_le.mp fun h => absurd (Rat.natCast_le_natCast.mp h) (by decide)
      have hep : (pathTree 1).edgeInPath ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by
        unfold RootedTree.edgeInPath; rw [pathTree_isAnc_bool, pathTree_isAnc_bool]; decide
      refine ⟨⟨(pathTree 1).vertInSubtree_of_mem List.mem_cons_self, decide_eq_true Rat.le_refl⟩,
        ⟨⟨0, by decide⟩, List.mem_finRange _, by
          rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨hep, hspan j⟩, decide_eq_true h56⟩⟩⟩
    change ratListSum (List.finRange 3) (fun j =>
      if ls1CounterInst.toTreePacking.inBlockingSet ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ j
      then (1 : Rat) / 2 else 0) ≤ 1 at hle
    rw [h3_fin] at hle
    simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, hblk, ↓reduceIte] at hle
    rw [← Rat.add_assoc, rat_half_add_half] at hle
    have hlt : (1 : Rat) < 1 + (1 : Rat) / 2 := by
      simpa [Rat.add_zero] using (Rat.add_lt_add_left (c := (1 : Rat))).mpr h12_pos
    exact Rat.not_le.mpr hlt hle
  exact ⟨⟨ls1CounterY, hpm, ls1CounterY_psd⟩, hnot_cmp,
    fun h2 => hnot_cmp (lsPlus2_subset_compactLP ls1CounterInst.toTreePacking h2)⟩

/-! ## Section 4: Section 2.1 Leaf-Attachment Preprocessing & Non-Leaf Witness -/

/-- Leaf-terminal property (`Section 2.1`): every task spanning at least one edge has all its
terminals being leaves (no child edges) in `I.tree`. -/
def HasLeafTerminals (I : TreePackingInst) : Prop :=
  ∀ i : Fin I.n, (∃ e : Fin I.m, I.span i e = true) →
    ∀ a ∈ I.terminals i, ∀ e : Fin I.m, I.tree.parent e ≠ a

/-- Replace slot `p` of list `l` with `x`, mapping all other entries by `f`. -/
def listReplaceAt {α β : Type} (f : α → β) (x : β) : List α → Nat → List β
  | [], _ => []
  | _ :: tl, 0 => x :: tl.map f
  | a :: tl, p + 1 => f a :: listReplaceAt f x tl p

private theorem listReplaceAt_length {α β : Type} (f : α → β) (x : β) (l : List α) (p : Nat) :
    (listReplaceAt f x l p).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons a tl ih => cases p <;> simp [listReplaceAt, ih]

private theorem listReplaceAt_getElem_eq {α β : Type} (f : α → β) (x : β) {l : List α} {p : Nat}
    (hp : p < l.length) :
    (listReplaceAt f x l p)[p]'(by rw [listReplaceAt_length]; exact hp) = x := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a tl ih => cases p with | zero => rfl | succ p => exact ih (by simp at hp; omega)

private theorem listReplaceAt_getElem_ne {α β : Type} (f : α → β) (x : β) {l : List α} {p q : Nat}
    (hq : q < l.length) (hne : q ≠ p) :
    (listReplaceAt f x l p)[q]'(by rw [listReplaceAt_length]; exact hq) = f (l[q]'hq) := by
  induction l generalizing p q with
  | nil => simp at hq
  | cons a tl ih =>
      cases p with
      | zero => cases q with | zero => exact absurd rfl hne | succ q => simp [listReplaceAt]
      | succ p => cases q with | zero => rfl | succ q => exact ih (by simp at hq; omega) (by omega)

/-- Single-step Section 2.1 leaf attachment: appends one fresh leaf `Fin.last (I.m + 1)` as a child
of `(I.terminals i₀)[p₀]` with edge capacity `I.demand i₀`. -/
abbrev attachOneLeaf (I : TreePackingInst) (i₀ : Fin I.n)
    (p₀ : Fin (I.terminals i₀).length) : TreePackingInst where
  m := I.m + 1; n := I.n; k := I.k
  tree := {
    parent := fun e =>
      if h : e.val < I.m then (I.tree.parent ⟨e.val, h⟩).castSucc
      else ((I.terminals i₀)[p₀.val]'p₀.isLt).castSucc
    parent_lt := fun e => by
      by_cases h : e.val < I.m
      · simp only [h, ↓reduceDIte, Fin.val_castSucc]; exact I.tree.parent_lt ⟨e.val, h⟩
      · simp only [h, ↓reduceDIte, Fin.val_castSucc]; have := ((I.terminals i₀)[p₀.val]'p₀.isLt).isLt; omega
  }
  cap e := if h : e.val < I.m then I.cap ⟨e.val, h⟩ else I.demand i₀
  cap_nonneg e := by
    by_cases h : e.val < I.m <;> simp only [h, ↓reduceDIte]
    · exact I.cap_nonneg _
    · exact I.demand_nonneg _
  terminals i :=
    if i = i₀ then listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals i) p₀.val
    else (I.terminals i).map Fin.castSucc
  terminals_nonempty i := by
    by_cases h : i = i₀
    · simp only [h, ↓reduceIte]; intro hnil
      have := congrArg List.length hnil; rw [listReplaceAt_length] at this
      exact I.terminals_nonempty i₀ (List.eq_nil_of_length_eq_zero this)
    · simp only [h, ↓reduceIte, ne_eq, List.map_eq_nil_iff]; exact I.terminals_nonempty i
  terminals_le_k i := by
    by_cases h : i = i₀
    · simp only [h, ↓reduceIte, listReplaceAt_length]; exact I.terminals_le_k i₀
    · simp only [h, ↓reduceIte, List.length_map]; exact I.terminals_le_k i
  demand := I.demand; demand_nonneg := I.demand_nonneg
  weight := I.weight; weight_nonneg := I.weight_nonneg

private theorem attachOneLeaf_isAnc_old (I : TreePackingInst) (i₀ : Fin I.n)
    (p₀ : Fin (I.terminals i₀).length) (u v : Fin (I.m + 1)) :
    (attachOneLeaf I i₀ p₀).tree.isAnc u.castSucc v.castSucc = I.tree.isAnc u v := by
  have haux : ∀ n : Nat, ∀ v : Fin (I.m + 1), v.val = n →
      (attachOneLeaf I i₀ p₀).tree.isAnc u.castSucc v.castSucc = I.tree.isAnc u v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro v hv
        by_cases huv : u = v
        · subst huv; rw [I.tree.isAnc_refl]; exact (attachOneLeaf I i₀ p₀).tree.isAnc_refl _
        · have huv' : u.castSucc ≠ v.castSucc := fun h => huv (Fin.ext (by simpa using congrArg Fin.val h))
          by_cases hpos : 0 < v.val
          · rw [(attachOneLeaf I i₀ p₀).tree.isAnc_ne_pos huv' (by simpa using hpos),
              I.tree.isAnc_ne_pos huv hpos]
            have hlt : v.val - 1 < I.m := by have := v.isLt; omega
            have hpar : (attachOneLeaf I i₀ p₀).tree.parent ⟨v.castSucc.val - 1, by
                change v.castSucc.val - 1 < I.m + 1; simp only [Fin.val_castSucc]; have := v.isLt; omega⟩ =
                (I.tree.parent ⟨v.val - 1, hlt⟩).castSucc := by
              apply Fin.ext; simp [attachOneLeaf, hlt]
            rw [hpar]
            have hltp := I.tree.parent_lt ⟨v.val - 1, hlt⟩
            dsimp only at hltp
            exact ih (I.tree.parent ⟨v.val - 1, hlt⟩).val (by omega) _ rfl
          · have hv0 : v = 0 := Fin.ext (by change v.val = 0; omega)
            subst hv0
            have hf1 : (attachOneLeaf I i₀ p₀).tree.isAnc u.castSucc (0 : Fin (I.m + 1)).castSucc = false := by
              cases h : (attachOneLeaf I i₀ p₀).tree.isAnc u.castSucc (0 : Fin (I.m + 1)).castSucc
              · rfl
              · exact absurd (((attachOneLeaf I i₀ p₀).tree.isAnc_zero_right u.castSucc).mp h) huv'
            have hf2 : I.tree.isAnc u 0 = false := by
              cases h : I.tree.isAnc u 0
              · rfl
              · exact absurd ((I.tree.isAnc_zero_right u).mp h) huv
            rw [hf1, hf2]
  exact haux v.val v rfl

private theorem attachOneLeaf_isAnc_last_right (I : TreePackingInst) (i₀ : Fin I.n)
    (p₀ : Fin (I.terminals i₀).length) (u : Fin (I.m + 1)) :
    (attachOneLeaf I i₀ p₀).tree.isAnc u.castSucc (Fin.last (I.m + 1)) =
      I.tree.isAnc u ((I.terminals i₀)[p₀.val]'p₀.isLt) := by
  have hne : u.castSucc ≠ Fin.last (I.m + 1) := fun h => by
    have := congrArg Fin.val h; simp at this; have := u.isLt; omega
  rw [(attachOneLeaf I i₀ p₀).tree.isAnc_ne_pos hne (by simp)]
  have hnotlt : ¬ (I.m < I.m) := by omega
  have hpar : (attachOneLeaf I i₀ p₀).tree.parent ⟨(Fin.last (I.m + 1)).val - 1, by
      change (Fin.last (I.m + 1)).val - 1 < I.m + 1; simp⟩ =
      ((I.terminals i₀)[p₀.val]'p₀.isLt).castSucc := by
    apply Fin.ext; simp [attachOneLeaf, hnotlt]
  rw [hpar, attachOneLeaf_isAnc_old]

private theorem attachOneLeaf_isAnc_last_left (I : TreePackingInst) (i₀ : Fin I.n)
    (p₀ : Fin (I.terminals i₀).length) (w : Fin (I.m + 2)) :
    (attachOneLeaf I i₀ p₀).tree.isAnc (Fin.last (I.m + 1)) w =
      decide (w = Fin.last (I.m + 1)) := by
  by_cases hweq : w = Fin.last (I.m + 1)
  · subst hweq; simp only [decide_true]; exact (attachOneLeaf I i₀ p₀).tree.isAnc_refl _
  · simp only [hweq, decide_false]
    cases h : (attachOneLeaf I i₀ p₀).tree.isAnc (Fin.last (I.m + 1)) w
    · rfl
    · have hle := (attachOneLeaf I i₀ p₀).tree.isAnc_le h
      have hne : w.val ≠ I.m + 1 := fun heq => hweq (Fin.ext heq)
      have := w.isLt; simp at hle; omega

private theorem attachOneLeaf_span_old (I : TreePackingInst) (i₀ : Fin I.n)
    (p₀ : Fin (I.terminals i₀).length) (i : Fin I.n) (e : Fin I.m) :
    (attachOneLeaf I i₀ p₀).span i e.castSucc = I.span i e := by
  have hsucc : (e.castSucc : Fin (I.m + 1)).succ = e.succ.castSucc := Fin.ext rfl
  have haux : ∀ (f : Bool → Bool),
      ((attachOneLeaf I i₀ p₀).terminals i).any
        (fun a => f ((attachOneLeaf I i₀ p₀).tree.isAnc e.succ.castSucc a)) =
      (I.terminals i).any (fun a => f (I.tree.isAnc e.succ a)) := by
    intro f; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]
      constructor
      · rintro ⟨a, ha, hfa⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha; rw [listReplaceAt_length] at hq
        by_cases hqp : q = p₀.val
        · subst hqp; rw [listReplaceAt_getElem_eq _ _ p₀.isLt, attachOneLeaf_isAnc_last_right] at hfa
          exact ⟨(I.terminals i)[p₀.val]'p₀.isLt, List.getElem_mem p₀.isLt, hfa⟩
        · rw [listReplaceAt_getElem_ne _ _ hq hqp, attachOneLeaf_isAnc_old] at hfa
          exact ⟨(I.terminals i)[q]'hq, List.getElem_mem hq, hfa⟩
      · rintro ⟨a, ha, hfa⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
        refine ⟨(listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals i) p₀.val)[q]'(by
          rw [listReplaceAt_length]; exact hq), List.getElem_mem _, ?_⟩
        by_cases hqp : q = p₀.val
        · subst hqp; rw [listReplaceAt_getElem_eq _ _ p₀.isLt, attachOneLeaf_isAnc_last_right]; exact hfa
        · rw [listReplaceAt_getElem_ne _ _ hq hqp, attachOneLeaf_isAnc_old]; exact hfa
    · simp only [hi, ↓reduceIte, List.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hfa⟩; rw [attachOneLeaf_isAnc_old] at hfa; exact ⟨a, ha, hfa⟩
      · rintro ⟨a, ha, hfa⟩; exact ⟨a.castSucc, ⟨a, ha, rfl⟩, by rw [attachOneLeaf_isAnc_old]; exact hfa⟩
  change (((attachOneLeaf I i₀ p₀).terminals i).any
        (fun a => id ((attachOneLeaf I i₀ p₀).tree.isAnc e.castSucc.succ a)) &&
      ((attachOneLeaf I i₀ p₀).terminals i).any
        (fun a => Bool.not ((attachOneLeaf I i₀ p₀).tree.isAnc e.castSucc.succ a))) = _
  rw [hsucc, haux id, haux Bool.not]; rfl

private theorem attachOneLeaf_span_last (I : TreePackingInst) (i₀ : Fin I.n)
    (hge : 2 ≤ (I.terminals i₀).length) (p₀ : Fin (I.terminals i₀).length) (j : Fin I.n) :
    (attachOneLeaf I i₀ p₀).span j (Fin.last I.m) = decide (j = i₀) := by
  have hcast_ne : ∀ u : Fin (I.m + 1), u.castSucc ≠ Fin.last (I.m + 1) := fun u h => by
    have := congrArg Fin.val h; simp at this; have := u.isLt; omega
  have hsucc : (Fin.last I.m).succ = Fin.last (I.m + 1) := Fin.ext rfl
  change (((attachOneLeaf I i₀ p₀).terminals j).any
        (fun a => (attachOneLeaf I i₀ p₀).tree.isAnc (Fin.last I.m).succ a) &&
      ((attachOneLeaf I i₀ p₀).terminals j).any
        (fun b => !((attachOneLeaf I i₀ p₀).tree.isAnc (Fin.last I.m).succ b))) = decide (j = i₀)
  rw [hsucc]
  by_cases hj : j = i₀
  · subst hj; simp only [decide_true]; rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
    simp only [↓reduceIte]
    have hq_ex : ∃ q : Nat, q < (I.terminals j).length ∧ q ≠ p₀.val :=
      if hp0 : p₀.val = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, by omega⟩
    rcases hq_ex with ⟨q, hq, hqp⟩
    refine ⟨⟨Fin.last (I.m + 1), ?_, by rw [attachOneLeaf_isAnc_last_left]; simp⟩,
            ⟨((I.terminals j)[q]'hq).castSucc, ?_, by rw [attachOneLeaf_isAnc_last_left]; simp [hcast_ne]⟩⟩
    · have hm1 : (listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals j) p₀.val)[p₀.val]'(by
          rw [listReplaceAt_length]; exact p₀.isLt) ∈
          listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals j) p₀.val := List.getElem_mem _
      rw [listReplaceAt_getElem_eq _ _ p₀.isLt] at hm1; exact hm1
    · have hm2 : (listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals j) p₀.val)[q]'(by
          rw [listReplaceAt_length]; exact hq) ∈
          listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals j) p₀.val := List.getElem_mem _
      rw [listReplaceAt_getElem_ne _ _ hq hqp] at hm2; exact hm2
  · simp only [hj, decide_false, ↓reduceIte]
    have hf : ((I.terminals j).map Fin.castSucc).any
        (fun a => (attachOneLeaf I i₀ p₀).tree.isAnc (Fin.last (I.m + 1)) a) = false := by
      rw [List.any_map]
      cases h : (I.terminals j).any
          ((fun a => (attachOneLeaf I i₀ p₀).tree.isAnc (Fin.last (I.m + 1)) a) ∘ Fin.castSucc)
      · rfl
      · rcases List.any_eq_true.mp h with ⟨u, _, hu⟩
        dsimp only [Function.comp] at hu; rw [attachOneLeaf_isAnc_last_left] at hu
        exact absurd (of_decide_eq_true hu) (hcast_ne u)
    exact Bool.and_eq_false_iff.mpr (Or.inl hf)

private theorem attachOneLeaf_spansVert_old (I : TreePackingInst) (i₀ : Fin I.n)
    (hge : 2 ≤ (I.terminals i₀).length) (p₀ : Fin (I.terminals i₀).length)
    (i : Fin I.n) (v : Fin (I.m + 1)) :
    (attachOneLeaf I i₀ p₀).spansVert i v.castSucc = I.spansVert i v := by
  apply Bool.eq_iff_iff.mpr
  change (((attachOneLeaf I i₀ p₀).terminals i).any (fun a => a == v.castSucc) ||
      (List.finRange (I.m + 1)).any (fun e => (attachOneLeaf I i₀ p₀).span i e &&
        (((attachOneLeaf I i₀ p₀).tree.parent e == v.castSucc) || (e.succ == v.castSucc)))) = true ↔
      ((I.terminals i).any (fun a => a == v) ||
      (List.finRange I.m).any (fun e => I.span i e && ((I.tree.parent e == v) || (e.succ == v)))) = true
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro (⟨a, ha, haeq⟩ | ⟨e, hsp, hinc⟩)
    · have hv_mem : v.castSucc ∈ (attachOneLeaf I i₀ p₀).terminals i := by rwa [← eq_of_beq haeq]
      left
      by_cases hi : i = i₀
      · subst hi; dsimp only [attachOneLeaf] at hv_mem; simp only [↓reduceIte] at hv_mem
        obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hv_mem; rw [listReplaceAt_length] at hq
        by_cases hqp : q = p₀.val
        · exfalso; subst hqp; rw [listReplaceAt_getElem_eq _ _ p₀.isLt] at hqeq
          have := congrArg Fin.val hqeq; simp at this; have := v.isLt; omega
        · rw [listReplaceAt_getElem_ne _ _ hq hqp] at hqeq
          have hvq : (I.terminals i)[q]'hq = v := Fin.ext (by simpa using congrArg Fin.val hqeq)
          exact ⟨(I.terminals i)[q]'hq, List.getElem_mem hq, beq_iff_eq.mpr hvq⟩
      · have hmap : v.castSucc ∈ (I.terminals i).map Fin.castSucc := by
          dsimp only [attachOneLeaf] at hv_mem; simp only [hi, ↓reduceIte] at hv_mem; exact hv_mem
        rcases List.mem_map.mp hmap with ⟨u, hu, hueq⟩
        exact ⟨u, hu, beq_iff_eq.mpr (Fin.ext (by simpa using congrArg Fin.val hueq))⟩
    · by_cases hlt : e.val < I.m
      · right; let eOld : Fin I.m := ⟨e.val, hlt⟩
        have heq : e = eOld.castSucc := Fin.ext rfl
        rw [heq, attachOneLeaf_span_old] at hsp; refine ⟨eOld, hsp, ?_⟩
        rcases hinc with hp | hc
        · left; simp only [hlt, ↓reduceDIte] at hp
          exact beq_iff_eq.mpr (Fin.ext (by simpa [eOld] using congrArg Fin.val (eq_of_beq hp)))
        · right; exact beq_iff_eq.mpr (Fin.ext (by
            have := congrArg Fin.val (eq_of_beq hc); simpa [eOld] using this))
      · left; have he_last : e = Fin.last I.m := Fin.ext (by have := e.isLt; simp; omega)
        rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ i] at hsp
        have hi : i = i₀ := of_decide_eq_true hsp; subst hi
        rcases hinc with hp | hc
        · simp only [hlt, ↓reduceDIte] at hp
          exact ⟨(I.terminals i)[p₀.val]'p₀.isLt, List.getElem_mem p₀.isLt,
            beq_iff_eq.mpr (Fin.ext (by simpa using congrArg Fin.val (eq_of_beq hp)))⟩
        · exfalso; have := congrArg Fin.val (eq_of_beq hc)
          rw [he_last] at this; simp at this; have := v.isLt; omega
  · rintro (⟨a, ha, haeq⟩ | ⟨eOld, hsp, hinc⟩)
    · have hav : a = v := eq_of_beq haeq; subst hav
      by_cases hi : i = i₀
      · subst hi; obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp ha
        by_cases hqp : q = p₀.val
        · right
          refine ⟨Fin.last I.m, by rw [attachOneLeaf_span_last I i hge p₀ i]; simp, Or.inl ?_⟩
          simp [← hqp, hqeq]
        · left; refine ⟨a.castSucc, ?_, by simp⟩
          simp only [↓reduceIte]
          rw [← hqeq, ← listReplaceAt_getElem_ne Fin.castSucc (Fin.last (I.m + 1)) hq hqp]
          exact List.getElem_mem _
      · left; refine ⟨a.castSucc, ?_, by simp⟩
        simp only [hi, ↓reduceIte]
        exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · right; refine ⟨eOld.castSucc, by rw [attachOneLeaf_span_old]; exact hsp, ?_⟩
      rcases hinc with hp | hc
      · left; simp [eOld.isLt, eq_of_beq hp]
      · right; rw [← eq_of_beq hc]; simp

/-- **Section 2.1 Single-Step Leaf-Attachment Equivalence:** Attaching a fresh leaf of capacity
`d_{i₀}` to any terminal of a task `i₀` with `≥ 2` terminals preserves integer feasibility,
singleton feasibility, intersection at any vertex `r`, unit weights, `Compact-LP` feasibility, and
makes the attached terminal a genuine leaf. -/
theorem attachOneLeaf_equiv (I : TreePackingInst) (i₀ : Fin I.n)
    (hge : 2 ≤ (I.terminals i₀).length) (p₀ : Fin (I.terminals i₀).length) :
    (∀ S, (attachOneLeaf I i₀ p₀).FeasibleSubset S ↔ I.FeasibleSubset S) ∧
    (I.IsSingletonFeasible → (attachOneLeaf I i₀ p₀).IsSingletonFeasible) ∧
    (∀ r, I.IsIntersectingAt r → (attachOneLeaf I i₀ p₀).IsIntersectingAt r.castSucc) ∧
    (I.IsUnitWeight → (attachOneLeaf I i₀ p₀).IsUnitWeight) ∧
    (∀ x, CompactLPFeasible I x → CompactLPFeasible (attachOneLeaf I i₀ p₀) x) ∧
    (∀ e : Fin (I.m + 1), (attachOneLeaf I i₀ p₀).tree.parent e ≠ Fin.last (I.m + 1)) := by
  refine ⟨fun S => ?_, fun hsing => ?_, fun r hint i => ?_, fun hu => hu, fun x hx => ?_, fun e heq => ?_⟩
  · constructor
    · intro hS e
      have hle := hS e.castSucc
      have hload : (attachOneLeaf I i₀ p₀).subsetLoad S e.castSucc = I.subsetLoad S e :=
        ratListSum_congr fun i _ => by rw [attachOneLeaf_span_old]
      have hcap : (attachOneLeaf I i₀ p₀).cap e.castSucc = I.cap e := by simp [e.isLt]
      rwa [hload, hcap] at hle
    · intro hS e
      have he_lt : e.val < I.m + 1 := e.isLt
      by_cases hlt : e.val < I.m
      · let eOld : Fin I.m := ⟨e.val, hlt⟩
        have heq : e = eOld.castSucc := Fin.ext rfl
        have hload : (attachOneLeaf I i₀ p₀).subsetLoad S e = I.subsetLoad S eOld := by
          rw [heq]; exact ratListSum_congr fun i _ => by rw [attachOneLeaf_span_old]
        have hcap : (attachOneLeaf I i₀ p₀).cap e = I.cap eOld := by simp [hlt, eOld]
        rw [hload, hcap]; exact hS eOld
      · have he_last : e = Fin.last I.m := Fin.ext (by simp; omega)
        have hcap : (attachOneLeaf I i₀ p₀).cap e = I.demand i₀ := by simp [hlt]
        have hload : (attachOneLeaf I i₀ p₀).subsetLoad S e = if S i₀ then I.demand i₀ else 0 := by
          change ratListSum (List.finRange I.n) (fun j => if S j && (attachOneLeaf I i₀ p₀).span j e then
            I.demand j else 0) = _
          rw [ratListSum_eq_single (List.nodup_finRange I.n) (List.mem_finRange i₀)]
          · rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ i₀]; simp
          · intro j _ hne; rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ j]; simp [hne]
        rw [hload, hcap]; cases S i₀ <;> simp [I.demand_nonneg i₀]
  · intro i e hspan
    have he_lt : e.val < I.m + 1 := e.isLt
    by_cases hlt : e.val < I.m
    · let eOld : Fin I.m := ⟨e.val, hlt⟩
      have heq : e = eOld.castSucc := Fin.ext rfl
      rw [heq, attachOneLeaf_span_old] at hspan
      have hcap : (attachOneLeaf I i₀ p₀).cap e = I.cap eOld := by simp [hlt, eOld]
      rw [hcap]; exact hsing i eOld hspan
    · have he_last : e = Fin.last I.m := Fin.ext (by simp; omega)
      rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ i] at hspan
      have hi : i = i₀ := of_decide_eq_true hspan
      have hcap : (attachOneLeaf I i₀ p₀).cap e = I.demand i := by simp [hlt, hi]
      rw [hcap]; exact Rat.le_refl
  · rw [attachOneLeaf_spansVert_old I i₀ hge p₀ i r]; exact hint i
  · refine ⟨⟨hx.x_nonneg, hx.x_le_one, fun e => ?_⟩, fun i v a hv ha => ?_⟩
    · have he_lt : e.val < I.m + 1 := e.isLt
      by_cases hlt : e.val < I.m
      · let eOld : Fin I.m := ⟨e.val, hlt⟩
        have heq : e = eOld.castSucc := Fin.ext rfl
        have hcap : (attachOneLeaf I i₀ p₀).cap e = I.cap eOld := by simp [hlt, eOld]
        rw [hcap, heq]
        have hsum : ratListSum (List.finRange I.n)
            (fun i => if (attachOneLeaf I i₀ p₀).span i eOld.castSucc then I.demand i * x i else 0) =
            ratListSum (List.finRange I.n) (fun i => if I.span i eOld then I.demand i * x i else 0) :=
          ratListSum_congr fun i _ => by rw [attachOneLeaf_span_old]
        exact hsum ▸ hx.cap_le eOld
      · have he_last : e = Fin.last I.m := Fin.ext (by simp; omega)
        have hcap : (attachOneLeaf I i₀ p₀).cap e = I.demand i₀ := by simp [hlt]
        have hsum : ratListSum (List.finRange I.n)
            (fun i => if (attachOneLeaf I i₀ p₀).span i e then I.demand i * x i else 0) =
            I.demand i₀ * x i₀ := by
          rw [ratListSum_eq_single (List.nodup_finRange I.n) (List.mem_finRange i₀)]
          · rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ i₀]; simp
          · intro j _ hne; rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ j]; simp [hne]
        change ratListSum (List.finRange I.n)
          (fun i => if (attachOneLeaf I i₀ p₀).span i e then I.demand i * x i else 0) ≤
          (attachOneLeaf I i₀ p₀).cap e
        rw [hsum, hcap]
        simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hx.x_le_one i₀) (I.demand_nonneg i₀)
    · have hv_lt : v.val < I.m + 2 := v.isLt
      have ha_lt0 : a.val < I.m + 2 := a.isLt
      by_cases hv_old : v.val < I.m + 1
      · let vOld : Fin (I.m + 1) := ⟨v.val, hv_old⟩
        have hv_eq : v = vOld.castSucc := Fin.ext rfl
        have hvOld : I.spansVert i vOld = true := by
          rw [← attachOneLeaf_spansVert_old I i₀ hge p₀ i vOld, ← hv_eq]; exact hv
        have haOld_ex : ∃ aOld ∈ I.terminals i,
            ∀ eOld : Fin I.m, (attachOneLeaf I i₀ p₀).tree.edgeInPath a v eOld.castSucc =
              I.tree.edgeInPath aOld vOld eOld := by
          by_cases ha_last : a = Fin.last (I.m + 1)
          · have hi_eq : i = i₀ := by
              by_cases h : i = i₀
              · exact h
              · exfalso
                have hmap : Fin.last (I.m + 1) ∈ (I.terminals i).map Fin.castSucc := by
                  rw [ha_last] at ha; simp only [h, ↓reduceIte] at ha; exact ha
                rcases List.mem_map.mp hmap with ⟨u, _, hueq⟩
                have := congrArg Fin.val hueq; simp at this; have := u.isLt; omega
            refine ⟨(I.terminals i₀)[p₀.val]'p₀.isLt,
              (congrArg I.terminals hi_eq).symm ▸ List.getElem_mem p₀.isLt, fun eOld => ?_⟩
            unfold RootedTree.edgeInPath
            have hsucc : (eOld.castSucc : Fin (I.m + 1)).succ = eOld.succ.castSucc := Fin.ext rfl
            rw [hsucc, hv_eq, ha_last, attachOneLeaf_isAnc_last_right, attachOneLeaf_isAnc_old]
          · have ha_lt : a.val < I.m + 1 := by
              have hne : a.val ≠ I.m + 1 := fun h => ha_last (Fin.ext h); omega
            let aOld : Fin (I.m + 1) := ⟨a.val, ha_lt⟩
            have ha_eq : a = aOld.castSucc := Fin.ext rfl
            have ha_mem : aOld ∈ I.terminals i := by
              by_cases hi : i = i₀
              · have hti : (attachOneLeaf I i₀ p₀).terminals i =
                    listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals i₀) p₀.val := by
                  simp only [hi, ↓reduceIte]
                have ha' : a ∈ listReplaceAt Fin.castSucc (Fin.last (I.m + 1)) (I.terminals i₀) p₀.val :=
                  hti ▸ ha
                obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp ha'; rw [listReplaceAt_length] at hq
                by_cases hqp : q = p₀.val
                · exfalso; subst hqp; rw [listReplaceAt_getElem_eq _ _ p₀.isLt] at hqeq
                  exact ha_last hqeq.symm
                · rw [listReplaceAt_getElem_ne _ _ hq hqp] at hqeq
                  have heq_a : aOld = (I.terminals i₀)[q]'hq := Fin.ext (by
                    have := congrArg Fin.val hqeq; simpa [aOld] using this.symm)
                  rw [heq_a, hi]; exact List.getElem_mem hq
              · have hmap : a ∈ (I.terminals i).map Fin.castSucc := by
                  simp only [hi, ↓reduceIte] at ha; exact ha
                rcases List.mem_map.mp hmap with ⟨u, hu, hueq⟩
                have : aOld = u := Fin.ext (by have := congrArg Fin.val hueq; simpa [aOld] using this.symm)
                rwa [this]
            refine ⟨aOld, ha_mem, fun eOld => ?_⟩
            unfold RootedTree.edgeInPath
            have hsucc : (eOld.castSucc : Fin (I.m + 1)).succ = eOld.succ.castSucc := Fin.ext rfl
            rw [hsucc, hv_eq, ha_eq, attachOneLeaf_isAnc_old, attachOneLeaf_isAnc_old]
        obtain ⟨aOld, haOld, hpath_old⟩ := haOld_ex
        refine Rat.le_trans ?_ (hx.blocking_le i vOld aOld hvOld haOld)
        refine ratListSum_gate_le (fun j _ hj => ?_) (fun j _ => hx.x_nonneg j)
        unfold TreePackingInst.inBlockingSet at hj ⊢
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, decide_false, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
            List.mem_finRange, true_and] at hj ⊢
          rcases hj with ⟨⟨hsv, hd⟩, ⟨e, ⟨hep, hsp⟩, hlt⟩⟩
          have hsv_old : I.spansVert j vOld = true := by
            rw [← attachOneLeaf_spansVert_old I i₀ hge p₀ j vOld, ← hv_eq]; exact hsv
          refine ⟨⟨hsv_old, hd⟩, ?_⟩
          have he_lt : e.val < I.m + 1 := e.isLt
          by_cases he_old : e.val < I.m
          · let eOld : Fin I.m := ⟨e.val, he_old⟩
            have heq_e : e = eOld.castSucc := Fin.ext rfl
            rw [heq_e, hpath_old] at hep; rw [heq_e, attachOneLeaf_span_old] at hsp
            simp only [he_old, ↓reduceDIte] at hlt
            exact ⟨eOld, ⟨hep, hsp⟩, hlt⟩
          · exfalso
            have he_last : e = Fin.last I.m := Fin.ext (by simp; omega)
            rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ j] at hsp
            have hj_eq : j = i₀ := of_decide_eq_true hsp
            unfold RootedTree.edgeInPath at hep
            have hsucc : e.succ = Fin.last (I.m + 1) := by rw [he_last]; exact Fin.ext rfl
            rw [hsucc, attachOneLeaf_isAnc_last_left, attachOneLeaf_isAnc_last_left] at hep
            have hv_ne : v ≠ Fin.last (I.m + 1) := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp only [hv_ne, decide_false] at hep
            have ha_last : a = Fin.last (I.m + 1) := by
              cases h : decide (a = Fin.last (I.m + 1))
              · simp [h] at hep
              · exact of_decide_eq_true h
            have hi_eq : i = i₀ := by
              by_cases h : i = i₀
              · exact h
              · exfalso
                have hmap : a ∈ (I.terminals i).map Fin.castSucc := by
                  simp only [h, ↓reduceIte] at ha; exact ha
                rcases List.mem_map.mp hmap with ⟨u, _, hueq⟩; rw [ha_last] at hueq
                have := congrArg Fin.val hueq; simp at this; have := u.isLt; omega
            exact hji (hj_eq.trans hi_eq.symm)
      · have hv_last : v = Fin.last (I.m + 1) := Fin.ext (by simp; omega)
        have hv_only : ∀ t : Fin I.n, (attachOneLeaf I i₀ p₀).spansVert t (Fin.last (I.m + 1)) = true →
            t = i₀ := by
          intro t htv
          change (((attachOneLeaf I i₀ p₀).terminals t).any (fun w => w == Fin.last (I.m + 1)) ||
            (List.finRange (I.m + 1)).any (fun e => (attachOneLeaf I i₀ p₀).span t e &&
              (((attachOneLeaf I i₀ p₀).tree.parent e == Fin.last (I.m + 1)) ||
               (e.succ == Fin.last (I.m + 1))))) = true at htv
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true] at htv
          rcases htv with ⟨w, hw, hweq⟩ | ⟨e, hsp, hinc⟩
          · have hm : Fin.last (I.m + 1) ∈ (attachOneLeaf I i₀ p₀).terminals t := by rwa [← eq_of_beq hweq]
            by_cases h : t = i₀
            · exact h
            · exfalso
              have hmap : Fin.last (I.m + 1) ∈ (I.terminals t).map Fin.castSucc := by
                simp only [h, ↓reduceIte] at hm; exact hm
              rcases List.mem_map.mp hmap with ⟨u, _, hueq⟩
              have := congrArg Fin.val hueq; simp at this; have := u.isLt; omega
          · rcases hinc with hp | hc
            · exfalso
              have hpar_le : ((attachOneLeaf I i₀ p₀).tree.parent e).val ≤ I.m := by
                dsimp only; split
                · simp only [Fin.val_castSucc]; exact Nat.le_of_lt_succ (I.tree.parent _).isLt
                · simp only [Fin.val_castSucc]
                  exact Nat.le_of_lt_succ ((I.terminals i₀)[p₀.val]'p₀.isLt).isLt
              have hval : ((attachOneLeaf I i₀ p₀).tree.parent e).val = I.m + 1 := by
                simpa using congrArg Fin.val (eq_of_beq hp)
              omega
            · have he_last : e = Fin.last I.m := Fin.ext (by
                have hval := congrArg Fin.val (eq_of_beq hc); simp at hval; simp only [Fin.val_last]; omega)
              rw [he_last, attachOneLeaf_span_last I i₀ hge p₀ t] at hsp
              exact of_decide_eq_true hsp
        have hi_eq : i = i₀ := hv_only i (hv_last ▸ hv)
        have hsum : ratListSum (List.finRange I.n)
            (fun j => if (attachOneLeaf I i₀ p₀).inBlockingSet i v a j then x j else 0) = x i := by
          rw [ratListSum_eq_single (List.nodup_finRange I.n) (List.mem_finRange i)]
          · simp [TreePackingInst.inBlockingSet]
          · intro j _ hne
            have hf : (attachOneLeaf I i₀ p₀).inBlockingSet i v a j = false := by
              cases hb : (attachOneLeaf I i₀ p₀).inBlockingSet i v a j
              · rfl
              · unfold TreePackingInst.inBlockingSet at hb
                simp only [hne, decide_false, Bool.false_or, Bool.and_eq_true] at hb
                exact absurd ((hv_only j (hv_last ▸ hb.1.1)).trans hi_eq.symm) hne
            simp [hf]
        change ratListSum (List.finRange I.n)
          (fun j => if (attachOneLeaf I i₀ p₀).inBlockingSet i v a j then x j else 0) ≤ 1
        rw [hsum]; exact hx.x_le_one i
  · have hpar_le : ((attachOneLeaf I i₀ p₀).tree.parent e).val ≤ I.m := by
      dsimp only; split
      · simp only [Fin.val_castSucc]; exact Nat.le_of_lt_succ (I.tree.parent _).isLt
      · simp only [Fin.val_castSucc]
        exact Nat.le_of_lt_succ ((I.terminals i₀)[p₀.val]'p₀.isLt).isLt
    have hval : ((attachOneLeaf I i₀ p₀).tree.parent e).val = I.m + 1 := by
      simpa using congrArg Fin.val heq
    omega

/-- Non-leaf counterexample instance: `pathTree 2` (`0 — 1 — 2`), capacity `2`, task `0` ending at
internal degree-2 vertex `1` and task `1` spanning `0 — 2`, each of demand `1` and weight `1`. -/
def nonLeafLoadInst : UFPTreeInst where
  m := 2; n := 2; tree := pathTree 2
  cap _ := 2; cap_nonneg _ := by decide
  s _ := 0
  t i := if i.val = 0 then 1 else 2
  demand _ := 1; demand_nonneg _ := by decide
  weight _ := 1; weight_nonneg _ := by decide

/-- **Non-Leaf Load-Discontinuity Witness:** Without Section 2.1 leaf attachment, `nonLeafLoadInst`
fails `HasLeafTerminals` and its feasible solution `S = {0, 1}` has unequal loads `2 ≠ 1` across
the two edges incident to degree-2 vertex `1`, whereas `attachOneLeaf` preserves feasibility and
turns task `0`'s attached terminal into a genuine leaf. -/
theorem nonLeafLoadInst_witness :
    let S : Fin 2 → Bool := fun _ => true
    ¬ HasLeafTerminals nonLeafLoadInst.toTreePacking ∧
    nonLeafLoadInst.toTreePacking.FeasibleSubset S ∧
    nonLeafLoadInst.toTreePacking.subsetLoad S ⟨0, by decide⟩ = 2 ∧
    nonLeafLoadInst.toTreePacking.subsetLoad S ⟨1, by decide⟩ = 1 ∧
    nonLeafLoadInst.toTreePacking.subsetLoad S ⟨0, by decide⟩ ≠
      nonLeafLoadInst.toTreePacking.subsetLoad S ⟨1, by decide⟩ ∧
    (attachOneLeaf nonLeafLoadInst.toTreePacking ⟨0, by decide⟩ ⟨1, by decide⟩).FeasibleSubset S := by
  intro S
  have hsp : ∀ (i : Fin nonLeafLoadInst.toTreePacking.n) (e : Fin nonLeafLoadInst.toTreePacking.m),
      nonLeafLoadInst.toTreePacking.span i e = decide (e.val = 0 ∨ i.val = 1) := by
    intro i e
    have h := nonLeafLoadInst.toTreePacking_span i e
    change nonLeafLoadInst.toTreePacking.span i e =
      (pathTree 2).edgeInPath 0 (if i.val = 0 then 1 else 2) e at h
    rw [h]; unfold RootedTree.edgeInPath; rw [pathTree_isAnc_bool, pathTree_isAnc_bool]
    match i, e with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  have h2_fin : List.finRange nonLeafLoadInst.toTreePacking.n = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
  have hload0 : nonLeafLoadInst.toTreePacking.subsetLoad S ⟨0, by decide⟩ = 2 := by
    unfold TreePackingInst.subsetLoad
    rw [h2_fin]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, hsp]
    exact rat_one_add_one
  have hload1 : nonLeafLoadInst.toTreePacking.subsetLoad S ⟨1, by decide⟩ = 1 := by
    unfold TreePackingInst.subsetLoad
    rw [h2_fin]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, hsp]
    change (0 : Rat) + 1 = 1; exact Rat.zero_add 1
  have hnotleaf : ¬ HasLeafTerminals nonLeafLoadInst.toTreePacking := fun hleaf => by
    have hmem : (⟨1, by decide⟩ : Fin 3) ∈ nonLeafLoadInst.toTreePacking.terminals ⟨0, by decide⟩ := by
      change (1 : Fin 3) ∈ [0, 1]; simp
    exact hleaf ⟨0, by decide⟩ ⟨⟨0, by decide⟩, hsp ⟨0, by decide⟩ ⟨0, by decide⟩⟩
      ⟨1, by decide⟩ hmem ⟨1, by decide⟩ rfl
  have hfeas : nonLeafLoadInst.toTreePacking.FeasibleSubset S := fun e =>
    match e with
    | ⟨0, _⟩ => by
        change nonLeafLoadInst.toTreePacking.subsetLoad S ⟨0, by decide⟩ ≤ 2
        rw [hload0]; exact Rat.le_refl
    | ⟨1, _⟩ => by
        change nonLeafLoadInst.toTreePacking.subsetLoad S ⟨1, by decide⟩ ≤ 2
        rw [hload1]; exact Rat.natCast_le_natCast.mpr (by decide)
  have hne : (2 : Rat) ≠ 1 := by decide
  have heq := (attachOneLeaf_equiv nonLeafLoadInst.toTreePacking ⟨0, by decide⟩ (by decide)
    ⟨1, by decide⟩).1 S
  exact ⟨hnotleaf, hfeas, hload0, hload1, by rw [hload0, hload1]; exact hne, heq.mpr hfeas⟩

end PNP.FriggstadGao15RankLPLowerBoundAndLSPlus

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BCS13SymmetricChainCore

/-!
# Bi-Lipschitz Bijection Between the Boolean Cube and the Hamming Ball (BCS13)

This module formalizes the core combinatorial bijection and stretch theorems from
Benjamini, Cohen, and Shinkar, *Bi-Lipschitz Bijection between the Boolean Cube and the Hamming
Ball* (`https://arxiv.org/abs/1310.2017`, FOCS '14, `doi:10.1109/focs.2014.17`;
*Israel J. Math.*, `doi:10.1007/s11856-016-1302-0`):

1. **Section 1 (Hamming Ball `B_n`, `ψ`, `ψ⁻¹`, and `Claim 2.2`):**
   Defines the upper Hamming ball `B_n = {z ∈ {0,1}^{n+1} : |z| > (n+1)/2}` (`inHammingBall`,
   `HammingBallFin`), Equations (3) and (4) (`bcsPsiList`, `bcsPsiInvList`), and proves for all
   even `n` that `ψ : {0,1}ⁿ → B_n` is a bijection (`claim2_2_bcsPsi_bijective`).
2. **Section 2 (`Claim 2.3` Partial-Marking Locality & Reduction):**
   Proves that flipping one coordinate `i` reduces both `dtkMark` and the output Hamming distances
   for `ψ`, `ψ⁻¹`, and `φ` to the reduced string `0^a 1^b {0,1} 0^c 1^d` formed by the unmarked
   bits to the left and right of `i` (`bcsPsi_dist_partial_reduction`,
   `bcsPsiInv_dist_partial_reduction`, `bcsPhi_dist_partial_reduction`).
3. **Section 3 (`Claim 2.4` and Repaired `Claim 2.5`):**
   Proves `maxStretch(ψ) ≤ 4` and the tight repaired inverse bound `maxStretch(ψ⁻¹) ≤ 5` valid
   for both `z_{n+1} ∈ {false, true}` under the exact membership condition `b + d + 2*z_{n+1} > a + c + 1`
   and all `a ≥ 0` (including `a = 0`), together with boundary refutation and `dist = 5` witnesses.
4. **Section 4 (`Theorem 1`, `Corollary 1.2`, `Corollary 1.3`, and Scoped `Theorem 2`):**
   Assembles the `(4, 5)`-bi-Lipschitz theorem, `(1/20, 20)`-transitivity on `B_n`, and the strictly
   scoped `maxStretch(φ) ≤ 3` theorem for `φ` (omitting `avgStretch(φ⁻¹) = 2 + o(1)` while providing
   `n = 4` tightness and `n = 6` inverse counterexamples).
-/

set_option autoImplicit false

namespace PNP.BCS13BiLipschitzCubeBallTheorem

open PNP.BCS13SymmetricChainCore

/-! ## Section 1: Hamming Ball `B_n`, `bcsPsiList` (Eq 3), `bcsPsiInvList` (Eq 4), & `Claim 2.2` -/

/-- Upper Hamming ball membership `z ∈ B_n ⊆ {0,1}^{n+1}` requiring length `n + 1` and weight
at least `n / 2 + 1` (for even `n`, equivalently `hammingWeight z > (n + 1) / 2`). -/
def inHammingBall (n : Nat) (z : List Bool) : Prop :=
  z.length = n + 1 ∧ n / 2 + 1 ≤ hammingWeight z

/-- Decidable Boolean check matching `inHammingBall n z`. -/
def inHammingBallBool (n : Nat) (z : List Bool) : Bool :=
  decide (z.length = n + 1) && decide (n / 2 + 1 ≤ hammingWeight z)

/-- `inHammingBallBool n z = true ↔ inHammingBall n z`. -/
theorem inHammingBallBool_eq_true_iff (n : Nat) (z : List Bool) :
    inHammingBallBool n z = true ↔ inHammingBall n z := by
  simp [inHammingBallBool, inHammingBall]

/-- `Fin`-indexed Hamming ball `B_n = {z ∈ {0,1}^{n+1} : |z| ≥ n / 2 + 1}`. -/
def HammingBallFin (n : Nat) : Type :=
  { z : Fin (n + 1) → Bool // n / 2 + 1 ≤ hammingWeightFin z }

/-- `List.count` on a replicated Boolean list. -/
@[simp] theorem list_count_replicate_bool (n : Nat) (b c : Bool) :
    (List.replicate n b).count c = if b = c then n else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.count_cons, ih]
      by_cases hbc : b = c
      · simp [hbc]
      · have hne : (b == c) = false := beq_false_of_ne hbc
        simp [hbc, hne]

/-- Unmarked zeros plus unmarked ones equals `unmarkedCount s`. -/
theorem countUnmarked_add (s : List MarkedBit) :
    countUnmarked s false + countUnmarked s true = unmarkedCount s := by
  have hxb := bool_count_true_add_false (unmarkedBits s)
  have hul : (unmarkedBits s).length = unmarkedCount s := by simp [unmarkedBits, unmarkedCount]
  dsimp [countUnmarked]
  omega

/-- Exact sorted form of `unmarkedBits (dtkMark x)` using `countUnmarked`. -/
theorem unmarkedBits_dtkMark_eq (x : List Bool) :
    unmarkedBits (dtkMark x) =
      List.replicate (countUnmarked (dtkMark x) false) false ++
        List.replicate (countUnmarked (dtkMark x) true) true := by
  obtain ⟨a, b, h⟩ := dtkTerminal_unmarkedBits_sorted (dtkMark_reach_and_terminal x).2
  have ha : countUnmarked (dtkMark x) false = a := by
    dsimp [countUnmarked]; rw [h, List.count_append]; simp
  have hb : countUnmarked (dtkMark x) true = b := by
    dsimp [countUnmarked]; rw [h, List.count_append]; simp
  rw [ha, hb, h]

/-- `countUnmarked` after replacing unmarked bits with `0^a ++ 1^b`. -/
theorem countUnmarked_replaceUnmarked_sorted (s : List MarkedBit) (a b : Nat)
    (hab : a + b = unmarkedCount s) :
    countUnmarked (replaceUnmarked s (List.replicate a false ++ List.replicate b true)) false = a ∧
    countUnmarked (replaceUnmarked s (List.replicate a false ++ List.replicate b true)) true = b := by
  have hlen : (List.replicate a false ++ List.replicate b true).length = unmarkedCount s := by
    simp [hab]
  have hub := unmarkedBits_replaceUnmarked s _ hlen
  dsimp [countUnmarked]; rw [hub, List.count_append]
  simp

/-- Hamming weight of `markedBits (replaceUnmarked s u)` splits into marked `1`s plus `hammingWeight u`. -/
theorem hammingWeight_replaceUnmarked (s : List MarkedBit) (u : List Bool)
    (hu : u.length = unmarkedCount s) :
    hammingWeight (markedBits (replaceUnmarked s u)) =
      (s.filter (fun m => m.marked && m.bit)).length + hammingWeight u := by
  induction s generalizing u with
  | nil =>
      have hu0 : u = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using hu)
      subst hu0; rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          have ih' := ih u (by simpa [hm] using hu)
          simp only [replaceUnmarked, hm, ↓reduceIte, markedBits, List.map_cons,
            hammingWeight, List.count_cons, List.filter_cons, Bool.true_and] at ih' ⊢
          cases m.bit <;> simp at ih' ⊢ <;> omega
      | false =>
          cases u with
          | nil => simp [hm] at hu
          | cons b bs =>
              have ih' := ih bs (by simp [hm] at hu; omega)
              simp only [replaceUnmarked, hm, Bool.false_eq_true, ↓reduceIte, markedBits, List.map_cons,
                hammingWeight, List.count_cons, List.filter_cons, Bool.false_and] at ih' ⊢
              cases b <;> simp at ih' ⊢ <;> omega

/-- Hamming weight of `x` equals marked `1`s in `dtkMark x` plus `countUnmarked (dtkMark x) true`. -/
theorem hammingWeight_dtkMark_eq (x : List Bool) :
    hammingWeight x =
      ((dtkMark x).filter (fun m => m.marked && m.bit)).length + countUnmarked (dtkMark x) true := by
  have hx : x = markedBits (replaceUnmarked (dtkMark x) (unmarkedBits (dtkMark x))) := by
    rw [replaceUnmarked_unmarkedBits, markedBits_dtkMark]
  conv_lhs => rw [hx]
  rw [hammingWeight_replaceUnmarked (dtkMark x) (unmarkedBits (dtkMark x)) (by simp [unmarkedBits, unmarkedCount])]
  have hwt_u : hammingWeight (unmarkedBits (dtkMark x)) = countUnmarked (dtkMark x) true := by
    rw [unmarkedBits_dtkMark_eq x]
    dsimp [hammingWeight]; rw [List.count_append]; simp
  rw [hwt_u]

/-- Hamming weight of `0^a ++ 1^b` equals `b`. -/
@[simp] theorem hammingWeight_zero_one (a b : Nat) :
    hammingWeight (List.replicate a false ++ List.replicate b true) = b := by
  dsimp [hammingWeight]; rw [List.count_append]; simp

/-- Prefix slice `(0^a ++ 1^b).take k` has closed form `0^(min a k) ++ 1^(min b (k - min a k))`. -/
theorem replicate_take_zero_one (a b k : Nat) :
    (List.replicate a false ++ List.replicate b true).take k =
      List.replicate (min a k) false ++ List.replicate (min b (k - min a k)) true := by
  rw [List.take_append]
  simp only [List.take_replicate, List.length_replicate]
  congr 1 <;> [rw [Nat.min_comm]; (congr 1; omega)]

/-- Suffix slice `(0^a ++ 1^b).drop k` has closed form `0^(a - k) ++ 1^(b - (k - a))`. -/
theorem replicate_drop_zero_one (a b k : Nat) :
    (List.replicate a false ++ List.replicate b true).drop k =
      List.replicate (a - k) false ++ List.replicate (b - (k - a)) true := by
  rw [List.drop_append]
  simp only [List.drop_replicate, List.length_replicate]

/-- Hamming distance of two same-length `{0,1}`-threshold blocks `0^{p₁} 1^{q₁}` and `0^{p₂} 1^{q₂}`
is `|p₁ - p₂|`. -/
theorem hammingDist_zero_one_blocks (p₁ q₁ p₂ q₂ : Nat) (h : p₁ + q₁ = p₂ + q₂) :
    hammingDist (List.replicate p₁ false ++ List.replicate q₁ true)
                (List.replicate p₂ false ++ List.replicate q₂ true) =
      if p₁ ≤ p₂ then p₂ - p₁ else p₁ - p₂ := by
  have hle : ∀ a b c d : Nat, a ≤ c → a + b = c + d →
      hammingDist (List.replicate a false ++ List.replicate b true)
                  (List.replicate c false ++ List.replicate d true) = c - a := by
    intro a b c d hac hsum
    have hca : List.replicate c false = List.replicate a false ++ List.replicate (c - a) false := by
      rw [← List.replicate_add]; congr 1; omega
    have hbd : List.replicate b true = List.replicate (c - a) true ++ List.replicate d true := by
      rw [← List.replicate_add]; congr 1; omega
    have hL : List.replicate a false ++ List.replicate b true =
        (List.replicate a false ++ List.replicate (c - a) true) ++ List.replicate d true := by
      rw [hbd, List.append_assoc]
    have hR : List.replicate c false ++ List.replicate d true =
        (List.replicate a false ++ List.replicate (c - a) false) ++ List.replicate d true := by
      rw [hca]
    rw [hL, hR, hammingDist_append (by simp), hammingDist_append (by simp)]
    rw [hammingDist_self, hammingDist_self, hammingDist_replicate_ne _ (by decide)]
    omega
  rcases Nat.le_total p₁ p₂ with h12 | h21
  · simp [h12, hle p₁ q₁ p₂ q₂ h12 h]
  · by_cases heq : p₁ = p₂
    · subst heq; simp [hle p₁ q₁ p₁ q₂ (Nat.le_refl _) h]
    · have hno : ¬ (p₁ ≤ p₂) := by omega
      simp only [hno, ↓reduceIte]
      rw [hammingDist_symm]
      exact hle p₂ q₂ p₁ q₁ h21 h.symm

/-- `hammingDist (replicate n b) (replicate n b) = 0`. -/
@[simp] theorem hammingDist_replicate_self (n : Nat) (b : Bool) :
    hammingDist (List.replicate n b) (List.replicate n b) = 0 :=
  hammingDist_self _

/-- `hammingDist (replicate n true) (replicate n false) = n`. -/
theorem hammingDist_replicate_true_false (n : Nat) :
    hammingDist (List.replicate n true) (List.replicate n false) = n :=
  hammingDist_replicate_ne n (by decide)

/-- `hammingDist (replicate n false) (replicate n true) = n`. -/
theorem hammingDist_replicate_false_true (n : Nat) :
    hammingDist (List.replicate n false) (List.replicate n true) = n :=
  hammingDist_replicate_ne n (by decide)

/-- Equation (3) bijection `ψ : {0,1}ⁿ → B_n` on bit lists (`List Bool`). -/
def bcsPsiList (x : List Bool) : List Bool :=
  let t := dtkMark x
  let a := countUnmarked t false
  let b := countUnmarked t true
  markedBits (replaceUnmarked t (List.replicate (a / 2) false ++ List.replicate (a - a / 2 + b) true)) ++
    [decide (a % 2 = 0)]

/-- Length of `bcsPsiList x` is `x.length + 1`. -/
@[simp] theorem bcsPsiList_length (x : List Bool) :
    (bcsPsiList x).length = x.length + 1 := by
  simp [bcsPsiList, markedBits, dtkMark_length]

/-- `bcsPsiList x` always belongs to the upper Hamming ball `inHammingBall x.length`. -/
theorem bcsPsiList_inHammingBall (x : List Bool) :
    inHammingBall x.length (bcsPsiList x) := by
  refine ⟨bcsPsiList_length x, ?_⟩
  have hab : countUnmarked (dtkMark x) false + countUnmarked (dtkMark x) true =
      unmarkedCount (dtkMark x) := countUnmarked_add (dtkMark x)
  have hrep : (List.replicate (countUnmarked (dtkMark x) false / 2) false ++
      List.replicate (countUnmarked (dtkMark x) false - countUnmarked (dtkMark x) false / 2 +
        countUnmarked (dtkMark x) true) true).length = unmarkedCount (dtkMark x) := by
    simp; omega
  have hw : hammingWeight (bcsPsiList x) =
      ((dtkMark x).filter (fun m => m.marked && m.bit)).length +
        (countUnmarked (dtkMark x) false - countUnmarked (dtkMark x) false / 2 +
          countUnmarked (dtkMark x) true) +
        (if countUnmarked (dtkMark x) false % 2 = 0 then 1 else 0) := by
    dsimp [bcsPsiList]
    rw [hammingWeight_append, hammingWeight_replaceUnmarked (dtkMark x) _ hrep, hammingWeight_zero_one]
    by_cases hpar : countUnmarked (dtkMark x) false % 2 = 0
    · simp [hpar, hammingWeight]
    · simp [hpar, hammingWeight]
  have hbal := balancedMarked_dtkMark x
  dsimp [BalancedMarked] at hbal
  rw [dtkMark_length x] at hbal
  rw [hw]
  rcases Nat.mod_two_eq_zero_or_one (countUnmarked (dtkMark x) false) with h0 | h1
  · simp [h0]; omega
  · simp [h1]; omega

/-- Body helper for `bcsPsiInvList` evaluated on `dropLast` and `getLast`. -/
def bcsPsiInvBody (y : List Bool) (zLast : Bool) : List Bool :=
  let t := dtkMark y
  let a' := countUnmarked t false
  let b' := countUnmarked t true
  let d := if zLast then 0 else 1
  let a := 2 * a' + d
  let b := b' - (a' + d)
  markedBits (replaceUnmarked t (List.replicate a false ++ List.replicate b true))

/-- Length of `bcsPsiInvBody y zLast` equals `y.length`. -/
@[simp] theorem bcsPsiInvBody_length (y : List Bool) (zLast : Bool) :
    (bcsPsiInvBody y zLast).length = y.length := by
  simp [bcsPsiInvBody, markedBits, dtkMark_length]

/-- Equation (4) inverse `ψ⁻¹ : B_n → {0,1}ⁿ` on bit lists (`List Bool`). -/
def bcsPsiInvList (z : List Bool) : List Bool :=
  if h : z = [] then []
  else bcsPsiInvBody z.dropLast (z.getLast h)

/-- Length of `bcsPsiInvList z` is `z.length - 1`. -/
@[simp] theorem bcsPsiInvList_length (z : List Bool) :
    (bcsPsiInvList z).length = z.length - 1 := by
  dsimp [bcsPsiInvList]
  split_ifs with h
  · subst h; rfl
  · simp [List.length_dropLast]

/-- `bcsPsiInvList` evaluates cleanly on appended `y ++ [zLast]`. -/
theorem bcsPsiInvList_append_singleton (y : List Bool) (zLast : Bool) :
    bcsPsiInvList (y ++ [zLast]) = bcsPsiInvBody y zLast := by
  have hne : y ++ [zLast] ≠ [] := by simp
  dsimp [bcsPsiInvList]
  simp [hne]

/-- Left-inverse identity `bcsPsiInvList (bcsPsiList x) = x` for all `x : List Bool`. -/
theorem bcsPsiInv_psi (x : List Bool) : bcsPsiInvList (bcsPsiList x) = x := by
  let a := countUnmarked (dtkMark x) false
  let b := countUnmarked (dtkMark x) true
  have hab : a + b = unmarkedCount (dtkMark x) := countUnmarked_add (dtkMark x)
  let u := List.replicate (a / 2) false ++ List.replicate (a - a / 2 + b) true
  let y := markedBits (replaceUnmarked (dtkMark x) u)
  let zLast := decide (a % 2 = 0)
  have hpsi : bcsPsiList x = y ++ [zLast] := rfl
  rw [hpsi, bcsPsiInvList_append_singleton]
  dsimp [bcsPsiInvBody]
  have hulen : (a / 2) + (a - a / 2 + b) = unmarkedCount (dtkMark x) := by dsimp [a, b]; omega
  have hdtk : dtkMark y = replaceUnmarked (dtkMark x) u :=
    dtkMark_replaceUnmarked_sorted x (a / 2) (a - a / 2 + b) hulen
  have hcnt := countUnmarked_replaceUnmarked_sorted (dtkMark x) (a / 2) (a - a / 2 + b) hulen
  have ha' : countUnmarked (dtkMark y) false = a / 2 := by rw [hdtk]; exact hcnt.1
  have hb' : countUnmarked (dtkMark y) true = a - a / 2 + b := by rw [hdtk]; exact hcnt.2
  have hd : (if zLast then 0 else 1) = a % 2 := by
    dsimp [zLast]; rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [hm]
  have h2a : 2 * countUnmarked (dtkMark y) false + (if zLast then 0 else 1) = a := by
    rw [ha', hd]; omega
  have h2b : countUnmarked (dtkMark y) true -
      (countUnmarked (dtkMark y) false + (if zLast then 0 else 1)) = b := by
    rw [ha', hb', hd]; omega
  rw [h2a, h2b, hdtk]
  have hrep1 : u.length = unmarkedCount (dtkMark x) := by simp [u, hulen]
  have hrep2 : (List.replicate a false ++ List.replicate b true).length = unmarkedCount (dtkMark x) := by
    simp [hab]
  rw [replaceUnmarked_replaceUnmarked (dtkMark x) u _ hrep1 hrep2]
  have hua : List.replicate a false ++ List.replicate b true = unmarkedBits (dtkMark x) :=
    (unmarkedBits_dtkMark_eq x).symm
  rw [hua, replaceUnmarked_unmarkedBits, markedBits_dtkMark]

/-- Right-inverse identity `bcsPsiList (bcsPsiInvList z) = z` for even `n` and `z ∈ B_n`. -/
theorem bcsPsi_psiInv {n : Nat} (hn : Even n) {z : List Bool} (hz : inHammingBall n z) :
    bcsPsiList (bcsPsiInvList z) = z := by
  rcases hz with ⟨hlen, hwt⟩
  have hne : z ≠ [] := by intro h; simp [h] at hlen
  let y := z.dropLast
  obtain ⟨zL, hzL⟩ : ∃ b, z.getLast hne = b := ⟨_, rfl⟩
  have hy_len : y.length = n := by simp [y, hlen]
  have hz_eq : z = y ++ [zL] := by rw [← hzL]; exact (List.dropLast_concat_getLast hne).symm
  have hab' : countUnmarked (dtkMark y) false + countUnmarked (dtkMark y) true =
      unmarkedCount (dtkMark y) := countUnmarked_add (dtkMark y)
  have hbal := balancedMarked_dtkMark y
  dsimp [BalancedMarked] at hbal
  rw [dtkMark_length y, hy_len] at hbal
  have hy_wt : hammingWeight z =
      ((dtkMark y).filter (fun m => m.marked && m.bit)).length +
        countUnmarked (dtkMark y) true + (if zL then 1 else 0) := by
    conv_lhs => rw [hz_eq]
    rw [hammingWeight_append, hammingWeight_dtkMark_eq y]
    cases zL <;> simp [hammingWeight]
  have h2bal : 2 * ((dtkMark y).filter (fun m => m.marked && m.bit)).length +
      countUnmarked (dtkMark y) false + countUnmarked (dtkMark y) true = n := by
    omega
  obtain ⟨m, hm⟩ := hn
  have hle_b' : countUnmarked (dtkMark y) false + (if zL then 0 else 1) ≤
      countUnmarked (dtkMark y) true := by
    have hwt2 : m + 1 ≤ hammingWeight z := by
      have : n / 2 = m := by omega
      simpa [this] using hwt
    rw [hy_wt] at hwt2
    cases zL <;> simp at hwt2 ⊢ <;> omega
  let d := if zL then 0 else 1
  let a := 2 * countUnmarked (dtkMark y) false + d
  let b := countUnmarked (dtkMark y) true - (countUnmarked (dtkMark y) false + d)
  have hab : a + b = unmarkedCount (dtkMark y) := by dsimp [a, b, d]; omega
  let x := markedBits (replaceUnmarked (dtkMark y) (List.replicate a false ++ List.replicate b true))
  have hinv : bcsPsiInvList z = x := by
    conv_lhs => rw [hz_eq]
    rw [bcsPsiInvList_append_singleton]; rfl
  have hdtk : dtkMark x = replaceUnmarked (dtkMark y) (List.replicate a false ++ List.replicate b true) :=
    dtkMark_replaceUnmarked_sorted y a b hab
  have hcnt := countUnmarked_replaceUnmarked_sorted (dtkMark y) a b hab
  have ha_x : countUnmarked (dtkMark x) false = a := by rw [hdtk]; exact hcnt.1
  have hb_x : countUnmarked (dtkMark x) true = b := by rw [hdtk]; exact hcnt.2
  have ha_div : a / 2 = countUnmarked (dtkMark y) false := by
    dsimp [a, d]
    cases zL with
    | false => simp; omega
    | true => simp
  have hba_x : a - a / 2 + b = countUnmarked (dtkMark y) true := by
    dsimp [a, b, d] at hle_b' ⊢; cases zL <;> simp at hle_b' ⊢ <;> omega
  have hlast_x : decide (a % 2 = 0) = zL := by
    dsimp [a, d]; cases zL <;> simp
  rw [hinv]
  dsimp only [bcsPsiList]
  rw [ha_x, hb_x, hba_x, ha_div, hlast_x, hdtk]
  have hlen1 : (List.replicate a false ++ List.replicate b true).length = unmarkedCount (dtkMark y) := by
    simp [hab]
  have hlen2 : (List.replicate (countUnmarked (dtkMark y) false) false ++
      List.replicate (countUnmarked (dtkMark y) true) true).length = unmarkedCount (dtkMark y) := by
    simp [hab']
  rw [replaceUnmarked_replaceUnmarked (dtkMark y) _ _ hlen1 hlen2, ← unmarkedBits_dtkMark_eq y]
  rw [replaceUnmarked_unmarkedBits, markedBits_dtkMark]
  exact hz_eq.symm

/-- Conversion from `Fin n → Bool` to `List Bool` has length `n`. -/
@[simp] theorem list_ofFn_length {n : Nat} (u : Fin n → Bool) :
    (List.ofFn u).length = n :=
  List.length_ofFn

/-- `bcsPsiFin n : (Fin n → Bool) → HammingBallFin n` lifts `bcsPsiList` cleanly to `Fin`-vectors. -/
def bcsPsiFin (n : Nat) (x : Fin n → Bool) : HammingBallFin n :=
  let out := bcsPsiList (List.ofFn x)
  have hout : out.length = n + 1 := by simp [out]
  ⟨fun i => out[i.1]'(by omega), by
    have hin := bcsPsiList_inHammingBall (List.ofFn x)
    rw [list_ofFn_length] at hin
    have hof : List.ofFn (fun i : Fin (n + 1) => out[i.1]'(by omega)) = out := by
      apply List.ext_getElem (by simp [hout])
      intro k hk1 hk2
      rw [List.getElem_ofFn]
    rw [← hammingWeight_ofFn, hof]
    exact hin.2⟩

/-- `bcsPsiInvFin n hn : HammingBallFin n → (Fin n → Bool)` lifts `bcsPsiInvList` cleanly for even `n`. -/
def bcsPsiInvFin (n : Nat) (_hn : Even n) (z : HammingBallFin n) : Fin n → Bool :=
  let out := bcsPsiInvList (List.ofFn z.1)
  have hout : out.length = n := by simp [out]
  fun i => out[i.1]'(by omega)

/-- **Claim 2.2 (`claim2_2_bcsPsi_bijective`):**
For every even `n : Nat`, `bcsPsiFin n : (Fin n → Bool) → HammingBallFin n` is a bijection with
explicit two-sided inverse `bcsPsiInvFin n hn`. -/
theorem claim2_2_bcsPsi_bijective {n : Nat} (hn : Even n) :
    Function.Bijective (bcsPsiFin n) := by
  refine ⟨fun x₁ x₂ hx => ?_, fun z => ?_⟩
  · have hlist : bcsPsiList (List.ofFn x₁) = bcsPsiList (List.ofFn x₂) := by
      have h1 := congrArg (fun w : HammingBallFin n => List.ofFn w.1) hx
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      have hk' : k < n + 1 := by simp at hk1; omega
      have hg := congrArg (fun l : List Bool => l[k]?) h1
      have hk_w1 : k < (List.ofFn (bcsPsiFin n x₁).1).length := by simp [hk']
      have hk_w2 : k < (List.ofFn (bcsPsiFin n x₂).1).length := by simp [hk']
      rw [List.getElem?_eq_getElem hk_w1, List.getElem?_eq_getElem hk_w2] at hg
      rw [List.getElem_ofFn, List.getElem_ofFn] at hg
      exact Option.some.inj hg
    have hinv := congrArg bcsPsiInvList hlist
    rw [bcsPsiInv_psi, bcsPsiInv_psi] at hinv
    funext i
    have hg := congrArg (fun l : List Bool => l[i.1]?) hinv
    have hk_x1 : i.1 < (List.ofFn x₁).length := by simp [i.2]
    have hk_x2 : i.1 < (List.ofFn x₂).length := by simp [i.2]
    rw [List.getElem?_eq_getElem hk_x1, List.getElem?_eq_getElem hk_x2,
      List.getElem_ofFn, List.getElem_ofFn] at hg
    exact Option.some.inj hg
  · refine ⟨bcsPsiInvFin n hn z, ?_⟩
    apply Subtype.ext
    funext i
    have hin : inHammingBall n (List.ofFn z.1) := by
      refine ⟨by simp, ?_⟩
      rw [hammingWeight_ofFn]; exact z.2
    have hof : List.ofFn (bcsPsiInvFin n hn z) = bcsPsiInvList (List.ofFn z.1) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      rw [List.getElem_ofFn]
      rfl
    have hpsi := bcsPsi_psiInv hn hin
    have hfull := congrArg (fun l : List Bool => l[i.1]?) ((congrArg bcsPsiList hof).trans hpsi)
    have h1 : i.1 < (bcsPsiList (List.ofFn (bcsPsiInvFin n hn z))).length := by simp [i.2]
    have h2 : i.1 < (List.ofFn z.1).length := by simp [i.2]
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_ofFn] at hfull
    exact Option.some.inj hfull

/-! ## Section 2: `Claim 2.3` Partial-Marking Locality & Reduction -/

/-- Replaces each unmarked position of `s` by the corresponding `MarkedBit` from `u` in order,
preserving `.marked` status on already-marked positions of `s` and adopting `u`'s `.marked`
flags on the previously unmarked positions. -/
def replaceUnmarkedMarked : List MarkedBit → List MarkedBit → List MarkedBit
  | [], _ => []
  | m :: ms, u =>
      if m.marked then m :: replaceUnmarkedMarked ms u
      else match u with
        | [] => m :: replaceUnmarkedMarked ms []
        | mb :: rest => mb :: replaceUnmarkedMarked ms rest

/-- `replaceUnmarkedMarked` preserves list length. -/
@[simp] theorem replaceUnmarkedMarked_length (s u : List MarkedBit) :
    (replaceUnmarkedMarked s u).length = s.length := by
  induction s generalizing u with
  | nil => rfl
  | cons m ms ih => dsimp only [replaceUnmarkedMarked]; split_ifs <;> [simp [ih]; cases u <;> simp [ih]]

/-- `replaceUnmarkedMarked s (initMarked w) = replaceUnmarked s w`. -/
theorem replaceUnmarkedMarked_initMarked (s : List MarkedBit) (w : List Bool) :
    replaceUnmarkedMarked s (initMarked w) = replaceUnmarked s w := by
  induction s generalizing w with
  | nil => rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          simp only [replaceUnmarkedMarked, replaceUnmarked, hm, ↓reduceIte]
          rw [ih w]
      | false =>
          cases w with
          | nil =>
              simp only [replaceUnmarkedMarked, replaceUnmarked, hm, initMarked, List.map_nil,
                Bool.false_eq_true, ↓reduceIte]
              exact congrArg _ (ih [])
          | cons b bs =>
              simp only [replaceUnmarkedMarked, replaceUnmarked, hm, initMarked, List.map_cons,
                Bool.false_eq_true, ↓reduceIte]
              exact congrArg _ (ih bs)

/-- `replaceUnmarked` after `replaceUnmarkedMarked` overwrites only the unmarked positions of `t`. -/
theorem replaceUnmarked_replaceUnmarkedMarked (s t : List MarkedBit) (v : List Bool)
    (ht : t.length = unmarkedCount s) :
    replaceUnmarked (replaceUnmarkedMarked s t) v =
      replaceUnmarkedMarked s (replaceUnmarked t v) := by
  induction s generalizing t v with
  | nil =>
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using ht)
      subst ht0; rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          simp only [replaceUnmarkedMarked, replaceUnmarked, hm, ↓reduceIte]
          rw [ih t v (by simpa [hm] using ht)]
      | false =>
          cases t with
          | nil => simp [hm] at ht
          | cons mb rest =>
              have hrest : rest.length = unmarkedCount ms := by simp [hm] at ht; omega
              simp only [replaceUnmarkedMarked, replaceUnmarked, hm, Bool.false_eq_true, ↓reduceIte]
              cases hmb : mb.marked with
              | true =>
                  simp only [↓reduceIte]
                  rw [ih rest v hrest]
              | false =>
                  cases v with
                  | nil =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [ih rest [] hrest]
                  | cons b bs =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [ih rest bs hrest]

/-- `unmarkedCount` of `replaceUnmarkedMarked s t` equals `unmarkedCount t` when `t.length = unmarkedCount s`. -/
theorem unmarkedCount_replaceUnmarkedMarked (s t : List MarkedBit) (ht : t.length = unmarkedCount s) :
    unmarkedCount (replaceUnmarkedMarked s t) = unmarkedCount t := by
  induction s generalizing t with
  | nil =>
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using ht)
      subst ht0; rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          have ih' := ih t (by simpa [hm] using ht)
          simpa [replaceUnmarkedMarked, hm, unmarkedCount] using ih'
      | false =>
          cases t with
          | nil => simp [hm] at ht
          | cons mb rest =>
              have ih' := ih rest (by simp [hm] at ht; omega)
              simp only [replaceUnmarkedMarked, hm, Bool.false_eq_true, ↓reduceIte,
                unmarkedCount, List.filter_cons] at ih' ⊢
              cases hmb : mb.marked <;> simp [ih']

/-- `unmarkedBits` of `replaceUnmarkedMarked s t` equals `unmarkedBits t` when `t.length = unmarkedCount s`. -/
theorem unmarkedBits_replaceUnmarkedMarked (s t : List MarkedBit) (ht : t.length = unmarkedCount s) :
    unmarkedBits (replaceUnmarkedMarked s t) = unmarkedBits t := by
  induction s generalizing t with
  | nil =>
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using ht)
      subst ht0; rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          have ih' := ih t (by simpa [hm] using ht)
          simpa [replaceUnmarkedMarked, hm, unmarkedBits] using ih'
      | false =>
          cases t with
          | nil => simp [hm] at ht
          | cons mb rest =>
              have ih' := ih rest (by simp [hm] at ht; omega)
              simp only [replaceUnmarkedMarked, hm, Bool.false_eq_true, ↓reduceIte,
                unmarkedBits, List.filter_cons] at ih' ⊢
              cases hmb : mb.marked <;> simp [ih']

/-- Lifting `countUnmarked` through `replaceUnmarkedMarked s t`. -/
theorem countUnmarked_replaceUnmarkedMarked (s t : List MarkedBit)
    (ht : t.length = unmarkedCount s) (b : Bool) :
    countUnmarked (replaceUnmarkedMarked s t) b = countUnmarked t b := by
  dsimp [countUnmarked]; rw [unmarkedBits_replaceUnmarkedMarked s t ht]

/-- Helper lifting an interior unmarked index `j` from `u` into `replaceUnmarkedMarked s u`
along with all preceding positions staying marked. -/
theorem lift_markOneAt_replaceUnmarkedMarked (s u : List MarkedBit) (j : Nat)
    (hu : u.length = unmarkedCount s) (hj : j < u.length)
    (hprev : ∀ k (hk : k < j), (u[k]'(by omega)).marked = true) :
    ∃ pj : Nat, ∃ hpj : pj < (replaceUnmarkedMarked s u).length,
      GetElem.getElem (replaceUnmarkedMarked s u) pj hpj = u[j] ∧
      (∀ q (hq : q < (replaceUnmarkedMarked s u).length), q < pj →
        (GetElem.getElem (replaceUnmarkedMarked s u) q hq).marked = true) ∧
      markOneAt (replaceUnmarkedMarked s u) pj = replaceUnmarkedMarked s (markOneAt u j) := by
  induction s generalizing u j with
  | nil =>
      have hu0 : u.length = 0 := by simpa [unmarkedCount] using hu
      rw [hu0] at hj; exact False.elim (Nat.not_lt_zero j hj)
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          obtain ⟨pj, hpj, heq, hall, hmk⟩ := ih u j (by simpa [hm] using hu) hj hprev
          refine ⟨pj + 1, by simp [replaceUnmarkedMarked, hm]; simpa using hpj, ?_, ?_, ?_⟩
          · simpa [replaceUnmarkedMarked, hm] using heq
          · intro q hq hqp
            cases q with
            | zero => simp [replaceUnmarkedMarked, hm]
            | succ q' =>
                have hq' : q' < (replaceUnmarkedMarked ms u).length := by
                  simpa [replaceUnmarkedMarked, hm] using hq
                simpa [replaceUnmarkedMarked, hm] using hall q' hq' (by omega)
          · simp [replaceUnmarkedMarked, hm, markOneAt, hmk]
      | false =>
          cases u with
          | nil => simp [hm] at hu
          | cons mb rest =>
              have hrest : rest.length = unmarkedCount ms := by simp [hm] at hu; omega
              cases j with
              | zero =>
                  refine ⟨0, by simp [replaceUnmarkedMarked, hm], by simp [replaceUnmarkedMarked, hm],
                    fun q _ hqp => False.elim (Nat.not_lt_zero q hqp), ?_⟩
                  simp [replaceUnmarkedMarked, hm, markOneAt]
              | succ j' =>
                  have hmb : mb.marked = true := by simpa using hprev 0 (by omega)
                  have hj' : j' < rest.length := by simpa using hj
                  have hprev' : ∀ k (hk : k < j'), (rest[k]'(by omega)).marked = true :=
                    fun k hk => by simpa using hprev (k + 1) (by omega)
                  obtain ⟨pj, hpj, heq, hall, hmk⟩ := ih rest j' hrest hj' hprev'
                  refine ⟨pj + 1, by simp [replaceUnmarkedMarked, hm]; simpa using hpj, ?_, ?_, ?_⟩
                  · simpa [replaceUnmarkedMarked, hm] using heq
                  · intro q hq hqp
                    cases q with
                    | zero => simpa [replaceUnmarkedMarked, hm] using hmb
                    | succ q' =>
                        have hq' : q' < (replaceUnmarkedMarked ms rest).length := by
                          simpa [replaceUnmarkedMarked, hm] using hq
                        simpa [replaceUnmarkedMarked, hm] using hall q' hq' (by omega)
                  · simp [replaceUnmarkedMarked, hm, markOneAt, hmk]

/-- Every `DTKStep u₁ u₂` lifts through `replaceUnmarkedMarked s` when `u₁.length = unmarkedCount s`. -/
theorem dtkStep_replaceUnmarkedMarked (s u₁ u₂ : List MarkedBit)
    (hu : u₁.length = unmarkedCount s) (hst : DTKStep u₁ u₂) :
    DTKStep (replaceUnmarkedMarked s u₁) (replaceUnmarkedMarked s u₂) := by
  rcases hst with ⟨i, j, hval, rfl⟩
  induction s generalizing u₁ i j with
  | nil =>
      have hi : i < u₁.length := hval.2.1
      have hu0 : u₁.length = 0 := by simpa [unmarkedCount] using hu
      rw [hu0] at hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons m ms ih =>
      rcases hval with ⟨hij, hi, hj, hui, huj, hmid⟩
      cases hm : m.marked with
      | true =>
          have hsub := ih u₁ (by simpa [hm] using hu) i j ⟨hij, hi, hj, hui, huj, hmid⟩
          simpa [replaceUnmarkedMarked, hm] using dtkStep_append_mid [m] [] hsub
      | false =>
          cases u₁ with
          | nil => simp at hi
          | cons mb rest =>
              have hrest : rest.length = unmarkedCount ms := by simp [hm] at hu; omega
              cases i with
              | zero =>
                  cases j with
                  | zero => omega
                  | succ j' =>
                      have hmb : mb = ⟨true, false⟩ := by simpa using hui
                      have hrest_j : rest[j']'(by simpa using hj) = ⟨false, false⟩ := by
                        simpa using huj
                      have hj' : j' < rest.length := by simp at hj; omega
                      have hprev : ∀ k (hk : k < j'), (rest[k]'(by omega)).marked = true :=
                        fun k hk => by
                          have h1 : k + 1 < (mb :: rest).length := by simp; omega
                          have hkm := hmid (k + 1) h1 (by omega) (by omega)
                          simpa using hkm
                      obtain ⟨pj, hpj, heq, hall, hmk⟩ :=
                        lift_markOneAt_replaceUnmarkedMarked ms rest j' hrest hj' hprev
                      have hval' : ValidDTKPair (mb :: replaceUnmarkedMarked ms rest) 0 (pj + 1) := by
                        refine ⟨by omega, by simp, by simp; simpa using hpj, ?_, ?_, ?_⟩
                        · simp [hmb]
                        · simpa [heq] using hrest_j
                        · intro k hk hk0 hkp
                          cases k with
                          | zero => omega
                          | succ k' => simpa using hall k' (by simp at hk; omega) (by omega)
                      refine ⟨0, pj + 1, ?_, ?_⟩
                      · simpa [replaceUnmarkedMarked, hm] using hval'
                      · simp [replaceUnmarkedMarked, hm, markPairAt, markOneAt, hmk]
              | succ i' =>
                  cases j with
                  | zero => omega
                  | succ j' =>
                      have hi' : i' < rest.length := by simp at hi; omega
                      have hj' : j' < rest.length := by simp at hj; omega
                      have hmid' : ∀ k (hk : k < rest.length), i' < k → k < j' → (rest[k]'hk).marked = true :=
                        fun k hk h1 h2 => by
                          have hk1 : k + 1 < (mb :: rest).length := by simp; omega
                          have hkm := hmid (k + 1) hk1 (by omega) (by omega)
                          simpa using hkm
                      have hsub := ih rest hrest i' j'
                        ⟨by omega, hi', hj', by simpa using hui, by simpa using huj, hmid'⟩
                      have hmk_pair : markPairAt (mb :: rest) (i' + 1) (j' + 1) =
                          mb :: markPairAt rest i' j' := rfl
                      rw [hmk_pair]
                      simpa [replaceUnmarkedMarked, hm] using dtkStep_append_mid [mb] [] hsub

/-- Every `DTKReach u₁ u₂` lifts through `replaceUnmarkedMarked s`. -/
theorem dtkReach_replaceUnmarkedMarked (s : List MarkedBit) :
    ∀ {u₁ u₂ : List MarkedBit}, u₁.length = unmarkedCount s → DTKReach u₁ u₂ →
      DTKReach (replaceUnmarkedMarked s u₁) (replaceUnmarkedMarked s u₂) := by
  intro u₁ u₂ hu hr
  induction hr with
  | refl => exact .refl _
  | @step a b c hst _ ih =>
      have hb : b.length = unmarkedCount s := (dtkStep_bits_and_length hst).2.trans hu
      exact .step (dtkStep_replaceUnmarkedMarked s a b hu hst) (ih hb)

/-- Lifting `DTKTerminal t` through `replaceUnmarkedMarked s t`. -/
theorem dtkTerminal_replaceUnmarkedMarked (s t : List MarkedBit)
    (ht : t.length = unmarkedCount s) (hterm : DTKTerminal t) :
    DTKTerminal (replaceUnmarkedMarked s t) := by
  have hno_u : ∀ i j (hi : i < (unmarkedBits t).length) (hj : j < (unmarkedBits t).length),
      i < j → GetElem.getElem (unmarkedBits t) i hi = true →
        GetElem.getElem (unmarkedBits t) j hj = false → False := by
    intro i j hi hj hij h1 h0
    obtain ⟨p, q, hpq⟩ := dtkTerminal_unmarkedBits_sorted hterm
    have g1 := congrArg (fun l : List Bool => l[i]?) hpq
    have g0 := congrArg (fun l : List Bool => l[j]?) hpq
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [← hpq]; exact hi), h1] at g1
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by rw [← hpq]; exact hj), h0] at g0
    have e1 := (Option.some.inj g1).symm
    have e0 := (Option.some.inj g0).symm
    have hi' : i < (List.replicate p false ++ List.replicate q true).length := by rw [← hpq]; exact hi
    have hj' : j < (List.replicate p false ++ List.replicate q true).length := by rw [← hpq]; exact hj
    rcases Nat.lt_or_ge i p with hip | hip
    · rw [List.getElem_append_left (by simp [hip])] at e1; simp at e1
    · rw [List.getElem_append_right (by simp; omega)] at e0; simp at e0
  intro i j ⟨hij, hi, hj, hsi, hsj, _⟩
  apply no_10_unmarked_of_unmarkedBits (replaceUnmarkedMarked s t) (fun a b ha hb hab ha1 hb0 => by
    have hub := unmarkedBits_replaceUnmarkedMarked s t ht
    have ha_t : a < (unmarkedBits t).length := by rw [← hub]; exact ha
    have hb_t : b < (unmarkedBits t).length := by rw [← hub]; exact hb
    have ga := congrArg (fun l : List Bool => l[a]?) hub
    have gb := congrArg (fun l : List Bool => l[b]?) hub
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem ha_t, ha1] at ga
    rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb_t, hb0] at gb
    exact hno_u a b ha_t hb_t hab (Option.some.inj ga).symm (Option.some.inj gb).symm) i j hi hj hij hsi hsj

/-- Canonical lifting of `dtkMark` into `replaceUnmarked s w`. -/
theorem dtkFinish_replaceUnmarked (s : List MarkedBit) (w : List Bool) (hw : w.length = unmarkedCount s) :
    dtkFinish (replaceUnmarked s w) = replaceUnmarkedMarked s (dtkMark w) := by
  have hr : DTKReach (replaceUnmarked s w) (replaceUnmarkedMarked s (dtkMark w)) := by
    rw [← replaceUnmarkedMarked_initMarked s w]
    exact dtkReach_replaceUnmarkedMarked s (by simpa using hw) (dtkMark_reach_and_terminal w).1
  have ht : DTKTerminal (replaceUnmarkedMarked s (dtkMark w)) :=
    dtkTerminal_replaceUnmarkedMarked s (dtkMark w) (by simpa [dtkMark_length] using hw)
      (dtkMark_reach_and_terminal w).2
  exact (dtkReach_eq_dtkFinish hr ht).symm

/-- `hammingDist` on `markedBits (replaceUnmarkedMarked s t₁)` vs `replaceUnmarkedMarked s t₂`
depends only on the `t₁, t₂` parts because marked positions of `s` remain identical. -/
theorem hammingDist_markedBits_replaceUnmarkedMarked (s t₁ t₂ : List MarkedBit)
    (h1 : t₁.length = unmarkedCount s) (h2 : t₂.length = unmarkedCount s) :
    hammingDist (markedBits (replaceUnmarkedMarked s t₁))
                (markedBits (replaceUnmarkedMarked s t₂)) =
      hammingDist (markedBits t₁) (markedBits t₂) := by
  induction s generalizing t₁ t₂ with
  | nil =>
      have ht1 : t₁ = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using h1)
      have ht2 : t₂ = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using h2)
      subst ht1 ht2; rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          simp only [replaceUnmarkedMarked, hm, ↓reduceIte, markedBits, List.map_cons, hammingDist, ↓reduceIte]
          simpa [markedBits] using ih t₁ t₂ (by simpa [hm] using h1) (by simpa [hm] using h2)
      | false =>
          cases t₁ with
          | nil => simp [hm] at h1
          | cons b₁ r₁ => cases t₂ with
            | nil => simp [hm] at h2
            | cons b₂ r₂ =>
                simp only [replaceUnmarkedMarked, hm, Bool.false_eq_true, ↓reduceIte, markedBits,
                  List.map_cons, hammingDist]
                congr 1
                exact ih r₁ r₂ (by simp [hm] at h1; omega) (by simp [hm] at h2; omega)

/-- `unmarkedCount` distributes over list append. -/
@[simp] theorem unmarkedCount_append (s₁ s₂ : List MarkedBit) :
    unmarkedCount (s₁ ++ s₂) = unmarkedCount s₁ + unmarkedCount s₂ := by
  simp [unmarkedCount]

/-- Reduced string `0^a 1^b ++ [bit] ++ 0^c 1^d` associated to `pref ++ [bit] ++ suff`. -/
def reducedFlipWord (pref suff : List Bool) (bit : Bool) : List Bool :=
  let a := countUnmarked (dtkMark pref) false
  let b := countUnmarked (dtkMark pref) true
  let c := countUnmarked (dtkMark suff) false
  let d := countUnmarked (dtkMark suff) true
  List.replicate a false ++ List.replicate b true ++ [bit] ++
    List.replicate c false ++ List.replicate d true

/-- Length of `reducedFlipWord pref suff bit` matches the unmarked count of prefix + bit + suffix. -/
theorem reducedFlipWord_length (pref suff : List Bool) (bit : Bool) :
    (reducedFlipWord pref suff bit).length =
      unmarkedCount (dtkMark pref ++ [⟨false, false⟩] ++ dtkMark suff) := by
  have hcp := countUnmarked_add (dtkMark pref)
  have hcs := countUnmarked_add (dtkMark suff)
  simp [reducedFlipWord]; omega

/-- Marking `pref ++ [bit] ++ suff` lifts `dtkMark (reducedFlipWord pref suff bit)` into
the shared partial marking `s₀ = dtkMark pref ++ [⟨false, false⟩] ++ dtkMark suff`. -/
theorem dtkMark_flip_eq_lift (pref suff : List Bool) (bit : Bool) :
    let s₀ := dtkMark pref ++ [⟨false, false⟩] ++ dtkMark suff
    dtkMark (pref ++ [bit] ++ suff) =
      replaceUnmarkedMarked s₀ (dtkMark (reducedFlipWord pref suff bit)) := by
  intro s₀
  have hsplit : ∀ s₁ s₂ : List MarkedBit, ∀ u₁ u₂ : List Bool,
      u₁.length = unmarkedCount s₁ →
      replaceUnmarked (s₁ ++ s₂) (u₁ ++ u₂) = replaceUnmarked s₁ u₁ ++ replaceUnmarked s₂ u₂ := by
    intro s₁ s₂ u₁ u₂ hu₁
    induction s₁ generalizing u₁ with
    | nil =>
        have h0 : u₁ = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using hu₁)
        subst h0; rfl
    | cons m ms ih =>
        cases hm : m.marked with
        | true => simp [replaceUnmarked, hm, ih u₁ (by simpa [hm] using hu₁)]
        | false =>
            cases u₁ with
            | nil => simp [hm] at hu₁
            | cons c cs => simp [replaceUnmarked, hm, ih cs (by simp [hm] at hu₁; omega)]
  have hp : List.replicate (countUnmarked (dtkMark pref) false) false ++
      List.replicate (countUnmarked (dtkMark pref) true) true = unmarkedBits (dtkMark pref) :=
    (unmarkedBits_dtkMark_eq pref).symm
  have hs : List.replicate (countUnmarked (dtkMark suff) false) false ++
      List.replicate (countUnmarked (dtkMark suff) true) true = unmarkedBits (dtkMark suff) :=
    (unmarkedBits_dtkMark_eq suff).symm
  have hred : reducedFlipWord pref suff bit =
      unmarkedBits (dtkMark pref) ++ ([bit] ++ unmarkedBits (dtkMark suff)) := by
    dsimp [reducedFlipWord]
    calc (List.replicate (countUnmarked (dtkMark pref) false) false ++
            List.replicate (countUnmarked (dtkMark pref) true) true) ++ [bit] ++
            List.replicate (countUnmarked (dtkMark suff) false) false ++
            List.replicate (countUnmarked (dtkMark suff) true) true
        = (unmarkedBits (dtkMark pref) ++ [bit]) ++
            (List.replicate (countUnmarked (dtkMark suff) false) false ++
              List.replicate (countUnmarked (dtkMark suff) true) true) := by
          rw [hp, List.append_assoc]
      _ = unmarkedBits (dtkMark pref) ++ ([bit] ++ unmarkedBits (dtkMark suff)) := by
          rw [hs, List.append_assoc]
  have hmid : replaceUnmarked s₀ (reducedFlipWord pref suff bit) =
      dtkMark pref ++ [⟨bit, false⟩] ++ dtkMark suff := by
    have hs0 : s₀ = dtkMark pref ++ ([⟨false, false⟩] ++ dtkMark suff) := by
      simp [s₀, List.append_assoc]
    rw [hs0, hred]
    rw [hsplit (dtkMark pref) _ (unmarkedBits (dtkMark pref)) _
      (by simp [unmarkedBits, unmarkedCount])]
    rw [hsplit [MarkedBit.mk false false] (dtkMark suff) [bit] (unmarkedBits (dtkMark suff))
      (by simp [unmarkedCount])]
    rw [replaceUnmarked_unmarkedBits, replaceUnmarked_unmarkedBits]
    simp [replaceUnmarked, List.append_assoc]
  rw [dtkMark_three_stage pref suff bit, ← hmid]
  exact dtkFinish_replaceUnmarked s₀ (reducedFlipWord pref suff bit)
    (reducedFlipWord_length pref suff bit)

/-- Any output construction replacing the unmarked positions of `dtkMark x` by `uFun a b` and
appending `tailFun a b` reduces single-coordinate Hamming distance directly to
`reducedFlipWord pref suff false` vs `reducedFlipWord pref suff true`. -/
theorem hammingDist_unmarked_rule_flip (pref suff : List Bool)
    (uFun : Nat → Nat → List Bool) (tailFun : Nat → Nat → List Bool) :
    let eval := fun x =>
      markedBits (replaceUnmarked (dtkMark x)
        (uFun (countUnmarked (dtkMark x) false) (countUnmarked (dtkMark x) true))) ++
        tailFun (countUnmarked (dtkMark x) false) (countUnmarked (dtkMark x) true)
    hammingDist (eval (pref ++ [false] ++ suff)) (eval (pref ++ [true] ++ suff)) =
      hammingDist (eval (reducedFlipWord pref suff false))
                  (eval (reducedFlipWord pref suff true)) := by
  intro eval
  let s₀ := dtkMark pref ++ [⟨false, false⟩] ++ dtkMark suff
  let w0 := reducedFlipWord pref suff false
  let w1 := reducedFlipWord pref suff true
  have hw0 : w0.length = unmarkedCount s₀ := reducedFlipWord_length pref suff false
  have hw1 : w1.length = unmarkedCount s₀ := reducedFlipWord_length pref suff true
  have htw0 : (dtkMark w0).length = unmarkedCount s₀ := by simpa [dtkMark_length] using hw0
  have htw1 : (dtkMark w1).length = unmarkedCount s₀ := by simpa [dtkMark_length] using hw1
  have hm0 : dtkMark (pref ++ [false] ++ suff) = replaceUnmarkedMarked s₀ (dtkMark w0) :=
    dtkMark_flip_eq_lift pref suff false
  have hm1 : dtkMark (pref ++ [true] ++ suff) = replaceUnmarkedMarked s₀ (dtkMark w1) :=
    dtkMark_flip_eq_lift pref suff true
  have ha0 : countUnmarked (dtkMark (pref ++ [false] ++ suff)) false =
      countUnmarked (dtkMark w0) false := by
    rw [hm0]; exact countUnmarked_replaceUnmarkedMarked s₀ (dtkMark w0) htw0 false
  have hb0 : countUnmarked (dtkMark (pref ++ [false] ++ suff)) true =
      countUnmarked (dtkMark w0) true := by
    rw [hm0]; exact countUnmarked_replaceUnmarkedMarked s₀ (dtkMark w0) htw0 true
  have ha1 : countUnmarked (dtkMark (pref ++ [true] ++ suff)) false =
      countUnmarked (dtkMark w1) false := by
    rw [hm1]; exact countUnmarked_replaceUnmarkedMarked s₀ (dtkMark w1) htw1 false
  have hb1 : countUnmarked (dtkMark (pref ++ [true] ++ suff)) true =
      countUnmarked (dtkMark w1) true := by
    rw [hm1]; exact countUnmarked_replaceUnmarkedMarked s₀ (dtkMark w1) htw1 true
  let rep0 := replaceUnmarked (dtkMark w0)
    (uFun (countUnmarked (dtkMark w0) false) (countUnmarked (dtkMark w0) true))
  let rep1 := replaceUnmarked (dtkMark w1)
    (uFun (countUnmarked (dtkMark w1) false) (countUnmarked (dtkMark w1) true))
  have hbody0 : replaceUnmarked (dtkMark (pref ++ [false] ++ suff))
      (uFun (countUnmarked (dtkMark (pref ++ [false] ++ suff)) false)
            (countUnmarked (dtkMark (pref ++ [false] ++ suff)) true)) =
      replaceUnmarkedMarked s₀ rep0 := by
    rw [ha0, hb0, hm0]; exact replaceUnmarked_replaceUnmarkedMarked s₀ (dtkMark w0) _ htw0
  have hbody1 : replaceUnmarked (dtkMark (pref ++ [true] ++ suff))
      (uFun (countUnmarked (dtkMark (pref ++ [true] ++ suff)) false)
            (countUnmarked (dtkMark (pref ++ [true] ++ suff)) true)) =
      replaceUnmarkedMarked s₀ rep1 := by
    rw [ha1, hb1, hm1]; exact replaceUnmarked_replaceUnmarkedMarked s₀ (dtkMark w1) _ htw1
  have hlen_eq : (markedBits (replaceUnmarkedMarked s₀ rep0)).length =
      (markedBits (replaceUnmarkedMarked s₀ rep1)).length := by
    simp [markedBits]
  have hlen_w : (markedBits rep0).length = (markedBits rep1).length := by
    simp [rep0, rep1, markedBits, htw0, htw1]
  dsimp only [eval]
  rw [hbody0, hbody1, ha0, hb0, ha1, hb1]
  rw [hammingDist_append hlen_eq, hammingDist_append hlen_w]
  rw [hammingDist_markedBits_replaceUnmarkedMarked s₀ rep0 rep1
    (by simpa [rep0] using htw0) (by simpa [rep1] using htw1)]

/-- Every marked position of `dtkMark pref` (and shifted marked position of `dtkMark suff`) retains
its exact input bit unchanged under `bcsPsiList (pref ++ [bit] ++ suff)`. -/
theorem bcsPsiList_marked_unchanged (pref suff : List Bool) (bit : Bool) (k : Nat)
    (hk : k < (dtkMark pref ++ [MarkedBit.mk false false] ++ dtkMark suff).length)
    (hmk : (GetElem.getElem (dtkMark pref ++ [MarkedBit.mk false false] ++ dtkMark suff)
      k hk).marked = true) :
    GetElem.getElem (bcsPsiList (pref ++ [bit] ++ suff)) k
      (by simp [dtkMark_length] at hk ⊢; omega) =
      GetElem.getElem (pref ++ [bit] ++ suff) k
        (by simp [dtkMark_length] at hk ⊢; omega) := by
  let s₀ := dtkMark pref ++ [MarkedBit.mk false false] ++ dtkMark suff
  let w := reducedFlipWord pref suff bit
  have hm := dtkMark_flip_eq_lift pref suff bit
  have hb_pref : k < (dtkMark (pref ++ [bit] ++ suff)).length := by
    simp [dtkMark_length] at hk ⊢; omega
  let u := List.replicate (countUnmarked (dtkMark (pref ++ [bit] ++ suff)) false / 2) false ++
    List.replicate (countUnmarked (dtkMark (pref ++ [bit] ++ suff)) false -
      countUnmarked (dtkMark (pref ++ [bit] ++ suff)) false / 2 +
      countUnmarked (dtkMark (pref ++ [bit] ++ suff)) true) true
  have hmk_dtk : (GetElem.getElem (dtkMark (pref ++ [bit] ++ suff)) k hb_pref).marked = true := by
    have hs₀_idx : ∀ s t : List MarkedBit, ∀ j (hj : j < s.length) (_hmj : (s[j]).marked = true),
        GetElem.getElem (replaceUnmarkedMarked s t) j (by simpa using hj) = s[j] := by
      intro s t j hj hmj
      induction s generalizing t j with
      | nil => simp at hj
      | cons m ms ih =>
          cases j with
          | zero =>
              have hm0 : m.marked = true := by simpa using hmj
              simp [replaceUnmarkedMarked, hm0]
          | succ j' =>
              cases hmm : m.marked with
              | true =>
                  simp only [replaceUnmarkedMarked, hmm, ↓reduceIte, List.getElem_cons_succ]
                  exact ih t j' (by simpa using hj) (by simpa using hmj)
              | false =>
                  cases t with
                  | nil =>
                      simp only [replaceUnmarkedMarked, hmm, Bool.false_eq_true, ↓reduceIte,
                        List.getElem_cons_succ]
                      exact ih [] j' (by simpa using hj) (by simpa using hmj)
                  | cons _ rs =>
                      simp only [replaceUnmarkedMarked, hmm, Bool.false_eq_true, ↓reduceIte,
                        List.getElem_cons_succ]
                      exact ih rs j' (by simpa using hj) (by simpa using hmj)
    have heq := hs₀_idx s₀ (dtkMark w) k hk hmk
    have hdtk_eq : GetElem.getElem (dtkMark (pref ++ [bit] ++ suff)) k hb_pref =
        GetElem.getElem (replaceUnmarkedMarked s₀ (dtkMark w)) k (by simpa [s₀] using hk) := by
      congr 1
    rw [hdtk_eq, heq]; exact hmk
  have hget_psi := congrArg (fun l : List Bool => l[k]?)
    (show bcsPsiList (pref ++ [bit] ++ suff) =
      markedBits (replaceUnmarked (dtkMark (pref ++ [bit] ++ suff)) u) ++
        [decide (countUnmarked (dtkMark (pref ++ [bit] ++ suff)) false % 2 = 0)] from rfl)
  have hlen_m : k < (markedBits (replaceUnmarked (dtkMark (pref ++ [bit] ++ suff)) u)).length := by
    simpa [markedBits, replaceUnmarked_length] using hb_pref
  have hlen_psi : k < (bcsPsiList (pref ++ [bit] ++ suff)).length := by
    simp [dtkMark_length] at hk ⊢; omega
  rw [List.getElem?_eq_getElem hlen_psi, List.getElem?_append_left hlen_m,
    List.getElem?_eq_getElem hlen_m] at hget_psi
  have hlhs := Option.some.inj hget_psi
  have hrp := (replaceUnmarked_getElem_spec (dtkMark (pref ++ [bit] ++ suff)) u k hb_pref).2 hmk_dtk
  have hmb := congrArg (fun l : List Bool => l[k]?) (markedBits_dtkMark (pref ++ [bit] ++ suff))
  have hlen_mb : k < (markedBits (dtkMark (pref ++ [bit] ++ suff))).length := by
    simpa [markedBits] using hb_pref
  have hlen_in : k < (pref ++ [bit] ++ suff).length := by
    simpa [dtkMark_length] using hb_pref
  rw [List.getElem?_eq_getElem hlen_mb, List.getElem?_eq_getElem hlen_in] at hmb
  rw [hlhs]
  simp only [markedBits, List.getElem_map]
  rw [hrp]
  simpa [markedBits] using Option.some.inj hmb

/-- **Claim 2.3 (Part 1, `ψ`):**
`hammingDist (bcsPsiList (pref ++ [false] ++ suff)) (bcsPsiList (pref ++ [true] ++ suff))` equals
`hammingDist (bcsPsiList (reducedFlipWord pref suff false)) (bcsPsiList (reducedFlipWord pref suff true))`. -/
theorem bcsPsi_dist_partial_reduction (pref suff : List Bool) :
    hammingDist (bcsPsiList (pref ++ [false] ++ suff)) (bcsPsiList (pref ++ [true] ++ suff)) =
      hammingDist (bcsPsiList (reducedFlipWord pref suff false))
                  (bcsPsiList (reducedFlipWord pref suff true)) :=
  hammingDist_unmarked_rule_flip pref suff
    (fun a b => List.replicate (a / 2) false ++ List.replicate (a - a / 2 + b) true)
    (fun a _ => [decide (a % 2 = 0)])

/-- **Claim 2.3 (Part 2, `ψ⁻¹` on shared last bit `zLast`):**
`hammingDist (bcsPsiInvList ((pref ++ [false] ++ suff) ++ [zLast]))
  (bcsPsiInvList ((pref ++ [true] ++ suff) ++ [zLast]))` reduces identically to
`reducedFlipWord pref suff`. -/
theorem bcsPsiInv_dist_partial_reduction (pref suff : List Bool) (zLast : Bool) :
    hammingDist (bcsPsiInvList ((pref ++ [false] ++ suff) ++ [zLast]))
                (bcsPsiInvList ((pref ++ [true] ++ suff) ++ [zLast])) =
      hammingDist (bcsPsiInvList (reducedFlipWord pref suff false ++ [zLast]))
                  (bcsPsiInvList (reducedFlipWord pref suff true ++ [zLast])) := by
  simp only [bcsPsiInvList_append_singleton, bcsPsiInvBody]
  simpa using hammingDist_unmarked_rule_flip pref suff
    (fun a' b' => List.replicate (2 * a' + (if zLast then 0 else 1)) false ++
      List.replicate (b' - (a' + (if zLast then 0 else 1))) true)
    (fun _ _ => [])

/-- Theorem 2's bijection `φ : {0,1}ⁿ → B_n` on bit lists: flips the position along its DTK chain
when `j ≤ n/2` (`b ≤ a`) and keeps `x` fixed otherwise, appending `decide (b ≤ a)`. -/
def bcsPhiList (x : List Bool) : List Bool :=
  let t := dtkMark x
  let a := countUnmarked t false
  let b := countUnmarked t true
  if b ≤ a then
    markedBits (replaceUnmarked t (List.replicate b false ++ List.replicate a true)) ++ [true]
  else
    x ++ [false]

/-- Inverse `φ⁻¹ : B_n → {0,1}ⁿ` of `bcsPhiList`. -/
def bcsPhiInvList (z : List Bool) : List Bool :=
  if h : z = [] then []
  else
    let y := z.dropLast
    if z.getLast h then
      let t := dtkMark y
      let a' := countUnmarked t false
      let b' := countUnmarked t true
      markedBits (replaceUnmarked t (List.replicate b' false ++ List.replicate a' true))
    else
      y

/-- Length of `bcsPhiList x` is `x.length + 1`. -/
@[simp] theorem bcsPhiList_length (x : List Bool) :
    (bcsPhiList x).length = x.length + 1 := by
  dsimp [bcsPhiList]; split_ifs <;> simp [markedBits, dtkMark_length]

/-- **Claim 2.3 (Part 3, `φ`):**
`hammingDist (bcsPhiList (pref ++ [false] ++ suff)) (bcsPhiList (pref ++ [true] ++ suff))` reduces
identically to `reducedFlipWord pref suff`. -/
theorem bcsPhi_dist_partial_reduction (pref suff : List Bool) :
    hammingDist (bcsPhiList (pref ++ [false] ++ suff)) (bcsPhiList (pref ++ [true] ++ suff)) =
      hammingDist (bcsPhiList (reducedFlipWord pref suff false))
                  (bcsPhiList (reducedFlipWord pref suff true)) := by
  have heq : ∀ x, bcsPhiList x =
      markedBits (replaceUnmarked (dtkMark x)
        (if countUnmarked (dtkMark x) true ≤ countUnmarked (dtkMark x) false
         then List.replicate (countUnmarked (dtkMark x) true) false ++
                List.replicate (countUnmarked (dtkMark x) false) true
         else List.replicate (countUnmarked (dtkMark x) false) false ++
                List.replicate (countUnmarked (dtkMark x) true) true)) ++
        [decide (countUnmarked (dtkMark x) true ≤ countUnmarked (dtkMark x) false)] := by
    intro x; dsimp [bcsPhiList]; split_ifs with h
    · simp [h]
    · simp only [h, decide_false, List.append_cancel_right_eq]
      rw [← unmarkedBits_dtkMark_eq x, replaceUnmarked_unmarkedBits, markedBits_dtkMark]
  rw [heq, heq, heq, heq]
  exact hammingDist_unmarked_rule_flip pref suff
    (fun a b => if b ≤ a then List.replicate b false ++ List.replicate a true
                else List.replicate a false ++ List.replicate b true)
    (fun a b => [decide (b ≤ a)])

/-- Flipping only the final coordinate `(y ++ [true]) ↔ (y ++ [false])` inside `B_n` produces
exact Hamming distance `1` under `bcsPsiInvList`. -/
theorem bcsPsiInvList_flip_last {n : Nat} (hn : Even n) (y : List Bool)
    (h1 : inHammingBall n (y ++ [true])) (h2 : inHammingBall n (y ++ [false])) :
    hammingDist (bcsPsiInvList (y ++ [true])) (bcsPsiInvList (y ++ [false])) = 1 := by
  rw [bcsPsiInvList_append_singleton, bcsPsiInvList_append_singleton]
  dsimp only [bcsPsiInvBody]
  simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
  have hy_len : y.length = n := by have := h1.1; simp at this; exact this
  have hbal := balancedMarked_dtkMark y
  dsimp [BalancedMarked] at hbal
  rw [dtkMark_length y, hy_len] at hbal
  have hwt2 : n / 2 + 1 ≤ hammingWeight (y ++ [false]) := h2.2
  rw [hammingWeight_append, hammingWeight_dtkMark_eq y] at hwt2
  obtain ⟨m, hm⟩ := hn
  have hab' : countUnmarked (dtkMark y) false + countUnmarked (dtkMark y) true =
      unmarkedCount (dtkMark y) := countUnmarked_add (dtkMark y)
  have hwf : hammingWeight [false] = 0 := rfl
  rw [hwf, Nat.add_zero] at hwt2
  have hdiv : n / 2 = m := by omega
  rw [hdiv] at hwt2
  have hle : countUnmarked (dtkMark y) false + 1 ≤ countUnmarked (dtkMark y) true := by omega
  have hlen1 : (List.replicate (2 * countUnmarked (dtkMark y) false) false ++
      List.replicate (countUnmarked (dtkMark y) true - countUnmarked (dtkMark y) false) true).length =
      unmarkedCount (dtkMark y) := by simp; omega
  have hlen2 : (List.replicate (2 * countUnmarked (dtkMark y) false + 1) false ++
      List.replicate (countUnmarked (dtkMark y) true - (countUnmarked (dtkMark y) false + 1)) true).length =
      unmarkedCount (dtkMark y) := by simp; omega
  have hsplit_r : ∀ s : List MarkedBit, ∀ u₁ u₂ : List Bool,
      u₁.length = unmarkedCount s → u₂.length = unmarkedCount s →
      hammingDist (markedBits (replaceUnmarked s u₁)) (markedBits (replaceUnmarked s u₂)) =
        hammingDist u₁ u₂ := by
    intro s u₁ u₂ hu₁ hu₂
    induction s generalizing u₁ u₂ with
    | nil =>
        have h01 : u₁ = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using hu₁)
        have h02 : u₂ = [] := List.length_eq_zero_iff.mp (by simpa [unmarkedCount] using hu₂)
        subst h01 h02; rfl
    | cons m ms ih =>
        cases hm : m.marked with
        | true =>
            simp only [replaceUnmarked, hm, ↓reduceIte, markedBits, List.map_cons, hammingDist, ↓reduceIte]
            simpa [markedBits] using ih u₁ u₂ (by simpa [hm] using hu₁) (by simpa [hm] using hu₂)
        | false =>
            cases u₁ with
            | nil => simp [hm] at hu₁
            | cons b₁ t₁ => cases u₂ with
              | nil => simp [hm] at hu₂
              | cons b₂ t₂ =>
                  simp only [replaceUnmarked, hm, Bool.false_eq_true, ↓reduceIte, markedBits,
                    List.map_cons, hammingDist]
                  congr 1
                  exact ih t₁ t₂ (by simp [hm] at hu₁; omega) (by simp [hm] at hu₂; omega)
  rw [hsplit_r (dtkMark y) _ _ hlen1 hlen2]
  rw [hammingDist_zero_one_blocks (2 * countUnmarked (dtkMark y) false)
    (countUnmarked (dtkMark y) true - countUnmarked (dtkMark y) false)
    (2 * countUnmarked (dtkMark y) false + 1)
    (countUnmarked (dtkMark y) true - (countUnmarked (dtkMark y) false + 1)) (by omega)]
  simp

/-! ## Section 3: Normal Forms, `Claim 2.4`, & Repaired `Claim 2.5` -/

/-- Replacing unmarked positions across `s₁ ++ s₂` splits cleanly at `unmarkedCount s₁`. -/
theorem replaceUnmarked_append (s₁ s₂ : List MarkedBit) (u : List Bool)
    (hu₁ : unmarkedCount s₁ ≤ u.length) :
    replaceUnmarked (s₁ ++ s₂) u =
      replaceUnmarked s₁ (u.take (unmarkedCount s₁)) ++
      replaceUnmarked s₂ (u.drop (unmarkedCount s₁)) := by
  induction s₁ generalizing u with
  | nil => rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true =>
          have ih' := ih u (by simpa [hm] using hu₁)
          simp only [List.cons_append, replaceUnmarked, hm, ↓reduceIte, unmarkedCount_cons_true _ hm]
          exact congrArg _ ih'
      | false =>
          cases u with
          | nil => simp [hm] at hu₁
          | cons b bs =>
              have ih' := ih bs (by simp [hm] at hu₁; omega)
              simp only [List.cons_append, replaceUnmarked, hm, Bool.false_eq_true, ↓reduceIte,
                unmarkedCount_cons_false _ hm, List.take_succ_cons, List.drop_succ_cons]
              exact congrArg _ ih'

/-- Extracting `markedBits` after replacing all-unmarked `replicate k ⟨b, false⟩` with `u` yields `u`. -/
theorem markedBits_replaceUnmarked_unmarked (k : Nat) (b : Bool) (u : List Bool) (hu : u.length = k) :
    markedBits (replaceUnmarked (List.replicate k (MarkedBit.mk b false)) u) = u := by
  induction k generalizing u with
  | zero => simp at hu; subst hu; rfl
  | succ k' ih =>
      cases u with
      | nil => simp at hu
      | cons c cs =>
          simp only [List.replicate_succ, replaceUnmarked, Bool.false_eq_true, ↓reduceIte,
            markedBits, List.map_cons]
          exact congrArg _ (ih cs (by simp at hu; omega))

/-- `unmarkedCount` of a uniform marked list is `0`. -/
@[simp] theorem unmarkedCount_replicate_marked (k : Nat) (b : Bool) :
    unmarkedCount (List.replicate k (MarkedBit.mk b true)) = 0 := by
  simp [unmarkedCount]

/-- `unmarkedCount` of a uniform unmarked list is `k`. -/
@[simp] theorem unmarkedCount_replicate_unmarked (k : Nat) (b : Bool) :
    unmarkedCount (List.replicate k (MarkedBit.mk b false)) = k := by
  simp [unmarkedCount]

/-- Extracting `markedBits` after `replaceUnmarked` on an all-marked Dyck block `1^p ++ 0^p`
keeps the block unchanged. -/
theorem markedBits_replaceUnmarked_dyck_block (p : Nat) (u : List Bool) :
    markedBits (replaceUnmarked
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) u) =
      List.replicate p true ++ List.replicate p false := by
  have hrep_true : ∀ m : Nat, ∀ v : List Bool, ∀ bit : Bool,
      replaceUnmarked (List.replicate m (MarkedBit.mk bit true)) v =
        List.replicate m (MarkedBit.mk bit true) := by
    intro m v bit; induction m with
    | zero => rfl
    | succ m' ih => simp [List.replicate_succ, replaceUnmarked, ih]
  rw [replaceUnmarked_append _ _ u (by simp), unmarkedCount_replicate_marked,
    List.take_zero, List.drop_zero, hrep_true, hrep_true]
  simp [markedBits, List.map_replicate]

/-- Generalized DTK normal form for `0^a ++ (1^p ++ 0^p) ++ 0^r ++ 1^d`. -/
theorem dtkMark_zero_block_zero_one (a p r d : Nat) :
    dtkMark (List.replicate a false ++ (List.replicate p true ++ List.replicate p false) ++
        List.replicate r false ++ List.replicate d true) =
      List.replicate a (MarkedBit.mk false false) ++
        (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
        List.replicate r (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false) := by
  let t := List.replicate a (MarkedBit.mk false false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
      List.replicate r (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false)
  have hreach : DTKReach (initMarked (List.replicate a false ++
      (List.replicate p true ++ List.replicate p false) ++
      List.replicate r false ++ List.replicate d true)) t := by
    have hinit : initMarked (List.replicate a false ++ (List.replicate p true ++ List.replicate p false) ++
        List.replicate r false ++ List.replicate d true) =
        List.replicate a (MarkedBit.mk false false) ++
        initMarked (List.replicate p true ++ List.replicate p false) ++
        (List.replicate r (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false)) := by
      simp only [initMarked, List.map_append, List.map_replicate, List.append_assoc]
    rw [hinit]
    have hsub := dtkReach_append_mid (List.replicate a (MarkedBit.mk false false))
      (List.replicate r (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false))
      (dtkReach_mark_block p)
    simpa [t, List.append_assoc] using hsub
  have hterm : DTKTerminal t := fun i j ⟨hij, hi, hj, hsi, hsj, _⟩ => by
    rcases Nat.lt_or_ge j (a + (p + p) + r) with hj_rd | hj_d
    · rcases Nat.lt_or_ge j (a + (p + p)) with hj_p | hj_r
      · rcases Nat.lt_or_ge j a with hj_a | hj_mid
        · have : GetElem.getElem t i hi = MarkedBit.mk false false := by
            dsimp only [t]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]; simp
          rw [this] at hsi; cases hsi
        · have : (GetElem.getElem t j hj).marked = true := by
            dsimp only [t]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; exact hj_mid)]
            rcases Nat.lt_or_ge (j - a) p with hlt | hge <;>
              [rw [List.getElem_append_left (by simp; exact hlt)];
                rw [List.getElem_append_right (by simp; omega)]] <;> simp
          rw [hsj] at this; cases this
      · have : GetElem.getElem t j hj = MarkedBit.mk false false := by
          dsimp only [t]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; exact hj_r)]; simp
        rw [this] at hsj
        rcases Nat.lt_or_ge i (a + (p + p)) with hi_p | hi_r
        · rcases Nat.lt_or_ge i a with hi_a | hi_mid
          · have hti : GetElem.getElem t i hi = MarkedBit.mk false false := by
              dsimp only [t]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]; simp
            rw [hti] at hsi; cases hsi
          · have hmi : (GetElem.getElem t i hi).marked = true := by
              dsimp only [t]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; exact hi_mid)]
              rcases Nat.lt_or_ge (i - a) p with hlt | hge <;>
                [rw [List.getElem_append_left (by simp; exact hlt)];
                  rw [List.getElem_append_right (by simp; omega)]] <;> simp
            rw [hsi] at hmi; cases hmi
        · have hti : GetElem.getElem t i hi = MarkedBit.mk false false := by
            dsimp only [t]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; exact hi_r)]; simp
          rw [hti] at hsi; cases hsi
    · have : GetElem.getElem t j hj = MarkedBit.mk true false := by
        dsimp only [t]; rw [List.getElem_append_right (by simp; omega)]; simp
      rw [this] at hsj; cases hsj
  exact (dtkMark_eq_of_terminal hreach hterm).symm

/-- Generalized DTK normal form for `0^a ++ 1^r ++ (1^p ++ 0^p) ++ 1^d`. -/
theorem dtkMark_zero_one_block_one (a r p d : Nat) :
    dtkMark (List.replicate a false ++ List.replicate r true ++
        (List.replicate p true ++ List.replicate p false) ++ List.replicate d true) =
      List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false) ++
        (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
        List.replicate d (MarkedBit.mk true false) := by
  let t := List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
      List.replicate d (MarkedBit.mk true false)
  have hreach : DTKReach (initMarked (List.replicate a false ++ List.replicate r true ++
      (List.replicate p true ++ List.replicate p false) ++ List.replicate d true)) t := by
    have hinit : initMarked (List.replicate a false ++ List.replicate r true ++
        (List.replicate p true ++ List.replicate p false) ++ List.replicate d true) =
        (List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false)) ++
        initMarked (List.replicate p true ++ List.replicate p false) ++
        List.replicate d (MarkedBit.mk true false) := by
      simp only [initMarked, List.map_append, List.map_replicate, List.append_assoc]
    rw [hinit]
    have hsub := dtkReach_append_mid
      (List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false))
      (List.replicate d (MarkedBit.mk true false)) (dtkReach_mark_block p)
    simpa [t, List.append_assoc] using hsub
  have hterm : DTKTerminal t := fun i j ⟨hij, hi, hj, hsi, hsj, _⟩ => by
    rcases Nat.lt_or_ge j (a + r + (p + p)) with hj_p | hj_d
    · rcases Nat.lt_or_ge j (a + r) with hj_ar | hj_mid
      · rcases Nat.lt_or_ge j a with hj_a | hj_r
        · have hti0 : GetElem.getElem t i hi = MarkedBit.mk false false := by
            dsimp only [t]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]; simp
          rw [hti0] at hsi; cases hsi
        · have htj : GetElem.getElem t j hj = MarkedBit.mk true false := by
            dsimp only [t]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; exact hj_r)]; simp
          rw [htj] at hsj; cases hsj
      · have : (GetElem.getElem t j hj).marked = true := by
          dsimp only [t]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; exact hj_mid)]
          rcases Nat.lt_or_ge (j - (a + r)) p with hlt | hge <;>
            [rw [List.getElem_append_left (by simp; exact hlt)];
              rw [List.getElem_append_right (by simp; omega)]] <;> simp
        rw [hsj] at this; cases this
    · have : GetElem.getElem t j hj = MarkedBit.mk true false := by
        dsimp only [t]; rw [List.getElem_append_right (by simp; omega)]; simp
      rw [this] at hsj; cases hsj
  exact (dtkMark_eq_of_terminal hreach hterm).symm

/-- Evaluates `markedBits (replaceUnmarked s u)` for `dtkMark_zero_block_zero_one`. -/
theorem markedBits_replaceUnmarked_zbzo (a p r d : Nat) (u : List Bool) (hu : u.length = a + r + d) :
    markedBits (replaceUnmarked
      (List.replicate a (MarkedBit.mk false false) ++
        (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
        List.replicate r (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false)) u) =
      u.take a ++ (List.replicate p true ++ List.replicate p false) ++
        (u.drop a).take r ++ u.drop (a + r) := by
  have h1 := replaceUnmarked_append
    (List.replicate a (MarkedBit.mk false false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
      List.replicate r (MarkedBit.mk false false))
    (List.replicate d (MarkedBit.mk true false)) u
    (by simp only [unmarkedCount_append, unmarkedCount_replicate_unmarked,
      unmarkedCount_replicate_marked, hu]; omega)
  have hunm1 : unmarkedCount (List.replicate a (MarkedBit.mk false false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
      List.replicate r (MarkedBit.mk false false)) = a + r := by
    simp
  rw [h1, hunm1]
  have h2 := replaceUnmarked_append
    (List.replicate a (MarkedBit.mk false false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)))
    (List.replicate r (MarkedBit.mk false false)) (u.take (a + r))
    (by simp only [unmarkedCount_append, unmarkedCount_replicate_unmarked,
      unmarkedCount_replicate_marked, List.length_take, hu]; omega)
  have hunm2 : unmarkedCount (List.replicate a (MarkedBit.mk false false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true))) = a := by
    simp
  rw [h2, hunm2]
  have h3 := replaceUnmarked_append
    (List.replicate a (MarkedBit.mk false false))
    (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true))
    ((u.take (a + r)).take a)
    (by simp only [unmarkedCount_replicate_unmarked, List.length_take, hu]; omega)
  rw [h3, unmarkedCount_replicate_unmarked]
  have htake_min : ((u.take (a + r)).take a).take a = u.take a := by
    rw [List.take_take, List.take_take]; simp
  simp only [markedBits_append]
  rw [htake_min]
  rw [markedBits_replaceUnmarked_unmarked a false (u.take a) (by simp only [List.length_take, hu]; omega)]
  rw [markedBits_replaceUnmarked_dyck_block p _]
  rw [List.drop_take, show a + r - a = r by omega]
  rw [markedBits_replaceUnmarked_unmarked r false ((u.drop a).take r)
    (by simp only [List.length_take, List.length_drop, hu]; omega)]
  rw [markedBits_replaceUnmarked_unmarked d true (u.drop (a + r))
    (by simp only [List.length_drop, hu]; omega)]

/-- Evaluates `markedBits (replaceUnmarked s u)` for `dtkMark_zero_one_block_one`. -/
theorem markedBits_replaceUnmarked_zobo (a r p d : Nat) (u : List Bool) (hu : u.length = a + r + d) :
    markedBits (replaceUnmarked
      (List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false) ++
        (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
        List.replicate d (MarkedBit.mk true false)) u) =
      u.take a ++ (u.drop a).take r ++
        (List.replicate p true ++ List.replicate p false) ++ u.drop (a + r) := by
  have h1 := replaceUnmarked_append
    (List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)))
    (List.replicate d (MarkedBit.mk true false)) u
    (by simp only [unmarkedCount_append, unmarkedCount_replicate_unmarked,
      unmarkedCount_replicate_marked, hu]; omega)
  have hunm1 : unmarkedCount (List.replicate a (MarkedBit.mk false false) ++
      List.replicate r (MarkedBit.mk true false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true))) = a + r := by
    simp
  rw [h1, hunm1]
  have h2 := replaceUnmarked_append
    (List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false))
    (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true))
    (u.take (a + r))
    (by simp only [unmarkedCount_append, unmarkedCount_replicate_unmarked,
      List.length_take, hu]; omega)
  have hunm2 : unmarkedCount (List.replicate a (MarkedBit.mk false false) ++
      List.replicate r (MarkedBit.mk true false)) = a + r := by
    simp
  rw [h2, hunm2]
  have h3 := replaceUnmarked_append
    (List.replicate a (MarkedBit.mk false false)) (List.replicate r (MarkedBit.mk true false))
    ((u.take (a + r)).take (a + r))
    (by simp only [unmarkedCount_replicate_unmarked, List.length_take, hu]; omega)
  rw [h3, unmarkedCount_replicate_unmarked]
  simp only [markedBits_append]
  have htake_a : (((u.take (a + r)).take (a + r)).take a) = u.take a := by
    rw [List.take_take, List.take_take]; simp
  have hdrop_a : (((u.take (a + r)).take (a + r)).drop a) = (u.drop a).take r := by
    rw [List.take_take, Nat.min_self, List.drop_take, show a + r - a = r by omega]
  rw [htake_a, hdrop_a]
  rw [markedBits_replaceUnmarked_unmarked a false (u.take a)
    (by simp only [List.length_take, hu]; omega)]
  rw [markedBits_replaceUnmarked_unmarked r true ((u.drop a).take r)
    (by simp only [List.length_take, List.length_drop, hu]; omega)]
  rw [markedBits_replaceUnmarked_dyck_block p _]
  rw [markedBits_replaceUnmarked_unmarked d true (u.drop (a + r))
    (by simp only [List.length_drop, hu]; omega)]

/-- Unmarked `(0, 1)` counts for `dtkMark_zero_block_zero_one`. -/
theorem countUnmarked_zbzo (a p r d : Nat) :
    let t := List.replicate a (MarkedBit.mk false false) ++
        (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
        List.replicate r (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false)
    countUnmarked t false = a + r ∧ countUnmarked t true = d := by
  intro t
  have hfa : (List.replicate a (MarkedBit.mk false false)).filter (fun m => !m.marked) =
      List.replicate a (MarkedBit.mk false false) := by simp
  have hft : (List.replicate p (MarkedBit.mk true true)).filter (fun m => !m.marked) = [] := by simp
  have hff : (List.replicate p (MarkedBit.mk false true)).filter (fun m => !m.marked) = [] := by simp
  have hfr : (List.replicate r (MarkedBit.mk false false)).filter (fun m => !m.marked) =
      List.replicate r (MarkedBit.mk false false) := by simp
  have hfd : (List.replicate d (MarkedBit.mk true false)).filter (fun m => !m.marked) =
      List.replicate d (MarkedBit.mk true false) := by simp
  have hub : unmarkedBits t = List.replicate (a + r) false ++ List.replicate d true := by
    dsimp [t, unmarkedBits]
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      hfa, hft, hff, hfr, hfd]
    simp only [List.append_nil, List.map_append, List.map_replicate]
    rw [← List.replicate_add]
  dsimp [countUnmarked]; rw [hub, List.count_append]; simp

/-- Unmarked `(0, 1)` counts for `dtkMark_zero_one_block_one`. -/
theorem countUnmarked_zobo (a r p d : Nat) :
    let t := List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false) ++
        (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
        List.replicate d (MarkedBit.mk true false)
    countUnmarked t false = a ∧ countUnmarked t true = r + d := by
  intro t
  have hfa : (List.replicate a (MarkedBit.mk false false)).filter (fun m => !m.marked) =
      List.replicate a (MarkedBit.mk false false) := by simp
  have hfr : (List.replicate r (MarkedBit.mk true false)).filter (fun m => !m.marked) =
      List.replicate r (MarkedBit.mk true false) := by simp
  have hft : (List.replicate p (MarkedBit.mk true true)).filter (fun m => !m.marked) = [] := by simp
  have hff : (List.replicate p (MarkedBit.mk false true)).filter (fun m => !m.marked) = [] := by simp
  have hfd : (List.replicate d (MarkedBit.mk true false)).filter (fun m => !m.marked) =
      List.replicate d (MarkedBit.mk true false) := by simp
  have hub : unmarkedBits t = List.replicate a false ++ List.replicate (r + d) true := by
    dsimp [t, unmarkedBits]
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      hfa, hfr, hft, hff, hfd]
    simp only [List.append_nil, List.map_append, List.map_replicate, List.append_assoc]
    rw [← List.replicate_add]
  dsimp [countUnmarked]; rw [hub, List.count_append]; simp

/-- Left-cons decomposition of `List.replicate (n + 1) b`. -/
theorem rep_succ_left (b : Bool) (n : Nat) :
    List.replicate (n + 1) b = [b] ++ List.replicate n b := rfl

/-- Right-append decomposition of `List.replicate (n + 1) b`. -/
theorem rep_succ_right (b : Bool) (n : Nat) :
    List.replicate (n + 1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ k ih =>
      calc List.replicate (k + 2) b = b :: List.replicate (k + 1) b := rfl
        _ = b :: (List.replicate k b ++ [b]) := by rw [ih]
        _ = List.replicate (k + 1) b ++ [b] := rfl

/-- Middle-gadget bound (`b < c`): `hammingDist ((1^b ++ 0^b) ++ [u₁, u₂]) (1^(b+1) ++ 0^(b+1))`. -/
theorem hammingDist_gadget_lt (b : Nat) (u₁ u₂ : Bool) :
    hammingDist ((List.replicate b true ++ List.replicate b false) ++ [u₁, u₂])
                (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ≤
      1 + (if u₁ then 1 else 0) + (if u₂ then 1 else 0) := by
  cases b with
  | zero =>
      cases u₁ <;> cases u₂ <;> decide
  | succ b' =>
      have hL : (List.replicate (b' + 1) true ++ List.replicate (b' + 1) false) ++ [u₁, u₂] =
          List.replicate (b' + 1) true ++ ([false] ++ (List.replicate b' false ++ [u₁, u₂])) := by
        rw [rep_succ_left false b']
        simp only [List.append_assoc]
      have hR : List.replicate (b' + 2) true ++ List.replicate (b' + 2) false =
          List.replicate (b' + 1) true ++ ([true] ++ (List.replicate b' false ++ [false, false])) := by
        rw [rep_succ_right true (b' + 1), rep_succ_right false (b' + 1), rep_succ_right false b']
        simp only [List.append_assoc]; rfl
      rw [hL, hR]
      rw [hammingDist_append (by simp), hammingDist_self, Nat.zero_add]
      rw [hammingDist_append (by rfl), hammingDist_append (by simp), hammingDist_self]
      have h1 : hammingDist [false] [true] = 1 := rfl
      have h2 : hammingDist [u₁, u₂] [false, false] =
          (if u₁ then 1 else 0) + (if u₂ then 1 else 0) := by cases u₁ <;> cases u₂ <;> rfl
      rw [h1, h2]; omega

/-- Tighter gadget identity (`b < c`, `u₁ = u₂ = false`): exact distance `1`. -/
theorem hammingDist_gadget_lt_zeros (b : Nat) :
    hammingDist ((List.replicate b true ++ List.replicate b false) ++ [false, false])
                (List.replicate (b + 1) true ++ List.replicate (b + 1) false) = 1 := by
  cases b with
  | zero => decide
  | succ b' =>
      have hL : (List.replicate (b' + 1) true ++ List.replicate (b' + 1) false) ++ [false, false] =
          List.replicate (b' + 1) true ++ ([false] ++ List.replicate (b' + 2) false) := by
        rw [rep_succ_left false b', List.append_assoc, List.append_assoc]
        congr 2
        rw [rep_succ_right false (b' + 1), rep_succ_right false b', List.append_assoc]; rfl
      have hR : List.replicate (b' + 2) true ++ List.replicate (b' + 2) false =
          List.replicate (b' + 1) true ++ ([true] ++ List.replicate (b' + 2) false) := by
        rw [rep_succ_right true (b' + 1), List.append_assoc]
      rw [hL, hR]
      rw [hammingDist_append (by simp), hammingDist_self, Nat.zero_add]
      rw [hammingDist_append (by rfl), hammingDist_self]
      rfl

/-- Middle-gadget bound (`b = c`): `hammingDist ((1^b ++ 0^b) ++ [uMid]) ([vMid] ++ (1^b ++ 0^b))`. -/
theorem hammingDist_gadget_eq (b : Nat) (uMid vMid : Bool) :
    hammingDist ((List.replicate b true ++ List.replicate b false) ++ [uMid])
                ([vMid] ++ (List.replicate b true ++ List.replicate b false)) ≤
      (if vMid then 0 else 1) + 1 + (if uMid then 1 else 0) := by
  cases b with
  | zero =>
      cases uMid <;> cases vMid <;> decide
  | succ b' =>
      have hL : (List.replicate (b' + 1) true ++ List.replicate (b' + 1) false) ++ [uMid] =
          [true] ++ (List.replicate b' true ++ ([false] ++ (List.replicate b' false ++ [uMid]))) := by
        rw [rep_succ_left true b', rep_succ_left false b']
        simp only [List.append_assoc]
      have hR : [vMid] ++ (List.replicate (b' + 1) true ++ List.replicate (b' + 1) false) =
          [vMid] ++ (List.replicate b' true ++ ([true] ++ (List.replicate b' false ++ [false]))) := by
        rw [rep_succ_right true b', rep_succ_right false b']
        simp only [List.append_assoc]
      rw [hL, hR]
      rw [hammingDist_append (by rfl), hammingDist_append (by simp), hammingDist_self]
      rw [hammingDist_append (by rfl), hammingDist_append (by simp), hammingDist_self]
      have h0 : hammingDist [true] [vMid] = if vMid then 0 else 1 := by cases vMid <;> rfl
      have hm : hammingDist [false] [true] = 1 := rfl
      have h2 : hammingDist [uMid] [false] = if uMid then 1 else 0 := by cases uMid <;> rfl
      rw [h0, hm, h2]; omega

/-- Middle-gadget bound (`c < b`): `hammingDist (1^(c+1) ++ 0^(c+1)) ([v₁, v₂] ++ (1^c ++ 0^c))`. -/
theorem hammingDist_gadget_gt (c : Nat) (v₁ v₂ : Bool) :
    hammingDist (List.replicate (c + 1) true ++ List.replicate (c + 1) false)
                ([v₁, v₂] ++ (List.replicate c true ++ List.replicate c false)) ≤
      (if v₁ then 0 else 1) + (if v₂ then 0 else 1) + 1 := by
  cases c with
  | zero =>
      cases v₁ <;> cases v₂ <;> decide
  | succ c' =>
      have hL : List.replicate (c' + 2) true ++ List.replicate (c' + 2) false =
          [true, true] ++ (List.replicate c' true ++ ([false] ++ List.replicate (c' + 1) false)) := by
        rw [rep_succ_left true (c' + 1), rep_succ_left true c', rep_succ_left false (c' + 1)]
        simp only [List.cons_append, List.nil_append]
      have hR : [v₁, v₂] ++ (List.replicate (c' + 1) true ++ List.replicate (c' + 1) false) =
          [v₁, v₂] ++ (List.replicate c' true ++ ([true] ++ List.replicate (c' + 1) false)) := by
        rw [rep_succ_right true c']; simp only [List.append_assoc]
      rw [hL, hR]
      rw [hammingDist_append (by rfl), hammingDist_append (by simp), hammingDist_self]
      rw [hammingDist_append (by rfl), hammingDist_self]
      have h0 : hammingDist [true, true] [v₁, v₂] =
          (if v₁ then 0 else 1) + (if v₂ then 0 else 1) := by cases v₁ <;> cases v₂ <;> rfl
      have hm : hammingDist [false] [true] = 1 := rfl
      rw [h0, hm]

/-- Tighter gadget identity (`c < b`, `v₁ = v₂ = true`): exact distance `1`. -/
theorem hammingDist_gadget_gt_ones (c : Nat) :
    hammingDist (List.replicate (c + 1) true ++ List.replicate (c + 1) false)
                ([true, true] ++ (List.replicate c true ++ List.replicate c false)) = 1 := by
  cases c with
  | zero => decide
  | succ c' =>
      have hL : List.replicate (c' + 2) true ++ List.replicate (c' + 2) false =
          List.replicate (c' + 2) true ++ ([false] ++ List.replicate (c' + 1) false) := by
        rw [rep_succ_left false (c' + 1)]
      have hR : [true, true] ++ (List.replicate (c' + 1) true ++ List.replicate (c' + 1) false) =
          List.replicate (c' + 2) true ++ ([true] ++ List.replicate (c' + 1) false) := by
        rw [rep_succ_right true c', rep_succ_left true (c' + 1), rep_succ_left true c']
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hL, hR]
      rw [hammingDist_append (by simp), hammingDist_self, Nat.zero_add]
      rw [hammingDist_append (by rfl), hammingDist_self]
      rfl

/-- Canonical reduced word `0^a 1^b ++ [bit] ++ 0^c 1^d`. -/
def pivotWord (a b : Nat) (bit : Bool) (c d : Nat) : List Bool :=
  List.replicate a false ++ List.replicate b true ++ [bit] ++
    List.replicate c false ++ List.replicate d true

/-- Length of `pivotWord a b bit c d` equals `a + b + 1 + c + d`. -/
@[simp] theorem pivotWord_length (a b : Nat) (bit : Bool) (c d : Nat) :
    (pivotWord a b bit c d).length = a + b + 1 + c + d := by
  simp [pivotWord]; omega

/-- Two-element slice `(0^p ++ 1^q).drop k |>.take 2` as an explicit 2-bit list `[b₁, b₂]`
whenever `k + 2 ≤ p + q`. -/
theorem replicate_drop_take_two (p q k : Nat) (hk : k + 2 ≤ p + q) :
    ((List.replicate p false ++ List.replicate q true).drop k).take 2 =
      [decide (p ≤ k), decide (p ≤ k + 1)] := by
  rw [replicate_drop_zero_one, replicate_take_zero_one]
  rcases Nat.lt_or_ge k p with hkp | hpk
  · by_cases h1 : k + 1 < p
    · have : p - k ≥ 2 := by omega
      have ha1 : decide (p ≤ k) = false := decide_eq_false (by omega)
      have ha2 : decide (p ≤ k + 1) = false := decide_eq_false (by omega)
      rw [ha1, ha2, show min (p - k) 2 = 2 by omega, show min (q - (k - p)) (2 - 2) = 0 by omega]
      rfl
    · have hkp_eq : k + 1 = p := by omega
      have hq1 : q ≥ 1 := by omega
      have ha1 : decide (p ≤ k) = false := decide_eq_false (by omega)
      have ha2 : decide (p ≤ k + 1) = true := decide_eq_true (by omega)
      rw [ha1, ha2, show min (p - k) 2 = 1 by omega, show k - p = 0 by omega,
        show min (q - 0) (2 - 1) = 1 by omega]
      rfl
  · have ha1 : decide (p ≤ k) = true := decide_eq_true hpk
    have ha2 : decide (p ≤ k + 1) = true := decide_eq_true (by omega)
    rw [ha1, ha2, show p - k = 0 by omega, show min 0 2 = 0 by rfl,
      show min (q - (k - p)) (2 - 0) = 2 by omega]
    rfl

/-- Single-element slice `(0^p ++ 1^q).drop k |>.take 1` whenever `k + 1 ≤ p + q`. -/
theorem replicate_drop_take_one (p q k : Nat) (hk : k + 1 ≤ p + q) :
    ((List.replicate p false ++ List.replicate q true).drop k).take 1 =
      [decide (p ≤ k)] := by
  rw [replicate_drop_zero_one, replicate_take_zero_one]
  rcases Nat.lt_or_ge k p with hkp | hpk
  · have ha : decide (p ≤ k) = false := decide_eq_false (by omega)
    rw [ha, show min (p - k) 1 = 1 by omega, show min (q - (k - p)) (1 - 1) = 0 by omega]
    rfl
  · have ha : decide (p ≤ k) = true := decide_eq_true hpk
    rw [ha, show p - k = 0 by omega, show min 0 1 = 0 by rfl,
      show min (q - (k - p)) (1 - 0) = 1 by omega]
    rfl

/-- **Pivot-word DTK normal form (Case `b < c`, `c = b + 1 + r`):**
returns the canonical marked configurations and unmarked `(0, 1)` counts for `false` and `true`. -/
theorem pivotWord_dtkMark_lt (a b r d : Nat) :
    dtkMark (pivotWord a b false (b + 1 + r) d) =
      List.replicate a (MarkedBit.mk false false) ++
        (List.replicate b (MarkedBit.mk true true) ++ List.replicate b (MarkedBit.mk false true)) ++
        List.replicate (r + 2) (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false) ∧
    dtkMark (pivotWord a b true (b + 1 + r) d) =
      List.replicate a (MarkedBit.mk false false) ++
        (List.replicate (b + 1) (MarkedBit.mk true true) ++
          List.replicate (b + 1) (MarkedBit.mk false true)) ++
        List.replicate r (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false) := by
  constructor
  · have hw0 : pivotWord a b false (b + 1 + r) d =
        List.replicate a false ++ (List.replicate b true ++ List.replicate b false) ++
          List.replicate (r + 2) false ++ List.replicate d true := by
      dsimp [pivotWord]
      have h0 : [false] ++ List.replicate (b + 1 + r) false =
          List.replicate b false ++ List.replicate (r + 2) false := by
        rw [← rep_succ_left false (b + 1 + r), ← List.replicate_add]
        congr 1; omega
      calc List.replicate a false ++ List.replicate b true ++ [false] ++
            List.replicate (b + 1 + r) false ++ List.replicate d true
          = List.replicate a false ++ List.replicate b true ++
              ([false] ++ List.replicate (b + 1 + r) false) ++ List.replicate d true := by
            simp only [List.append_assoc]
        _ = List.replicate a false ++ List.replicate b true ++
              (List.replicate b false ++ List.replicate (r + 2) false) ++ List.replicate d true := by
            rw [h0]
        _ = List.replicate a false ++ (List.replicate b true ++ List.replicate b false) ++
              List.replicate (r + 2) false ++ List.replicate d true := by
            simp only [List.append_assoc]
    rw [hw0]; exact dtkMark_zero_block_zero_one a b (r + 2) d
  · have hw1 : pivotWord a b true (b + 1 + r) d =
        List.replicate a false ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
          List.replicate r false ++ List.replicate d true := by
      dsimp [pivotWord]
      have h1 : List.replicate b true ++ [true] = List.replicate (b + 1) true :=
        (rep_succ_right true b).symm
      have h0 : List.replicate (b + 1 + r) false =
          List.replicate (b + 1) false ++ List.replicate r false := by
        rw [List.replicate_add]
      calc List.replicate a false ++ List.replicate b true ++ [true] ++
            List.replicate (b + 1 + r) false ++ List.replicate d true
          = List.replicate a false ++ (List.replicate b true ++ [true]) ++
              List.replicate (b + 1 + r) false ++ List.replicate d true := by
            simp only [List.append_assoc]
        _ = List.replicate a false ++ List.replicate (b + 1) true ++
              (List.replicate (b + 1) false ++ List.replicate r false) ++ List.replicate d true := by
            rw [h1, h0]
        _ = List.replicate a false ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
              List.replicate r false ++ List.replicate d true := by
            simp only [List.append_assoc]
    rw [hw1]; exact dtkMark_zero_block_zero_one a (b + 1) r d

/-- **Pivot-word DTK normal form (Case `b = c`):**
canonical marked configurations for `pivotWord a b false b d` and `pivotWord a b true b d`. -/
theorem pivotWord_dtkMark_eq (a b d : Nat) :
    dtkMark (pivotWord a b false b d) =
      List.replicate a (MarkedBit.mk false false) ++
        (List.replicate b (MarkedBit.mk true true) ++ List.replicate b (MarkedBit.mk false true)) ++
        List.replicate 1 (MarkedBit.mk false false) ++ List.replicate d (MarkedBit.mk true false) ∧
    dtkMark (pivotWord a b true b d) =
      List.replicate a (MarkedBit.mk false false) ++ List.replicate 1 (MarkedBit.mk true false) ++
        (List.replicate b (MarkedBit.mk true true) ++ List.replicate b (MarkedBit.mk false true)) ++
        List.replicate d (MarkedBit.mk true false) := by
  constructor
  · have hw0 : pivotWord a b false b d =
        List.replicate a false ++ (List.replicate b true ++ List.replicate b false) ++
          List.replicate 1 false ++ List.replicate d true := by
      dsimp [pivotWord]
      have hmid : [false] ++ List.replicate b false = List.replicate b false ++ List.replicate 1 false := by
        rw [← rep_succ_left false b, rep_succ_right false b]; rfl
      calc List.replicate a false ++ List.replicate b true ++ [false] ++
            List.replicate b false ++ List.replicate d true
          = List.replicate a false ++ List.replicate b true ++
              ([false] ++ List.replicate b false) ++ List.replicate d true := by
            simp only [List.append_assoc]
        _ = List.replicate a false ++ List.replicate b true ++
              (List.replicate b false ++ List.replicate 1 false) ++ List.replicate d true := by
            rw [hmid]
        _ = List.replicate a false ++ (List.replicate b true ++ List.replicate b false) ++
              List.replicate 1 false ++ List.replicate d true := by
            simp only [List.append_assoc]
    rw [hw0]; exact dtkMark_zero_block_zero_one a b 1 d
  · have hw1 : pivotWord a b true b d =
        List.replicate a false ++ List.replicate 1 true ++
          (List.replicate b true ++ List.replicate b false) ++ List.replicate d true := by
      dsimp [pivotWord]
      have hmid : List.replicate b true ++ [true] = List.replicate 1 true ++ List.replicate b true := by
        rw [← rep_succ_right true b, rep_succ_left true b]; rfl
      calc List.replicate a false ++ List.replicate b true ++ [true] ++
            List.replicate b false ++ List.replicate d true
          = List.replicate a false ++ (List.replicate b true ++ [true]) ++
              List.replicate b false ++ List.replicate d true := by
            simp only [List.append_assoc]
        _ = List.replicate a false ++ (List.replicate 1 true ++ List.replicate b true) ++
              List.replicate b false ++ List.replicate d true := by
            rw [hmid]
        _ = List.replicate a false ++ List.replicate 1 true ++
              (List.replicate b true ++ List.replicate b false) ++ List.replicate d true := by
            simp only [List.append_assoc]
    rw [hw1]; exact dtkMark_zero_one_block_one a 1 b d

/-- **Pivot-word DTK normal form (Case `c < b`, `b = c + 1 + r`):**
canonical marked configurations for `false` and `true`. -/
theorem pivotWord_dtkMark_gt (a c r d : Nat) :
    dtkMark (pivotWord a (c + 1 + r) false c d) =
      List.replicate a (MarkedBit.mk false false) ++ List.replicate r (MarkedBit.mk true false) ++
        (List.replicate (c + 1) (MarkedBit.mk true true) ++
          List.replicate (c + 1) (MarkedBit.mk false true)) ++ List.replicate d (MarkedBit.mk true false) ∧
    dtkMark (pivotWord a (c + 1 + r) true c d) =
      List.replicate a (MarkedBit.mk false false) ++ List.replicate (r + 2) (MarkedBit.mk true false) ++
        (List.replicate c (MarkedBit.mk true true) ++ List.replicate c (MarkedBit.mk false true)) ++
        List.replicate d (MarkedBit.mk true false) := by
  constructor
  · have hw0 : pivotWord a (c + 1 + r) false c d =
        List.replicate a false ++ List.replicate r true ++
          (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ List.replicate d true := by
      dsimp [pivotWord]
      have h1 : List.replicate (c + 1 + r) true =
          List.replicate r true ++ List.replicate (c + 1) true := by
        rw [Nat.add_comm (c + 1) r, List.replicate_add]
      have h0 : [false] ++ List.replicate c false = List.replicate (c + 1) false := rfl
      calc List.replicate a false ++ List.replicate (c + 1 + r) true ++ [false] ++
            List.replicate c false ++ List.replicate d true
          = List.replicate a false ++ (List.replicate r true ++ List.replicate (c + 1) true) ++
              ([false] ++ List.replicate c false) ++ List.replicate d true := by
            rw [h1]; simp only [List.append_assoc]
        _ = List.replicate a false ++ List.replicate r true ++
              (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ List.replicate d true := by
            rw [h0]; simp only [List.append_assoc]
    rw [hw0]; exact dtkMark_zero_one_block_one a r (c + 1) d
  · have hw1 : pivotWord a (c + 1 + r) true c d =
        List.replicate a false ++ List.replicate (r + 2) true ++
          (List.replicate c true ++ List.replicate c false) ++ List.replicate d true := by
      dsimp [pivotWord]
      have h1 : List.replicate (c + 1 + r) true ++ [true] =
          List.replicate (r + 2) true ++ List.replicate c true := by
        rw [← rep_succ_right true (c + 1 + r), show c + 1 + r + 1 = r + 2 + c by omega,
          List.replicate_add]
      calc List.replicate a false ++ List.replicate (c + 1 + r) true ++ [true] ++
            List.replicate c false ++ List.replicate d true
          = List.replicate a false ++ (List.replicate (c + 1 + r) true ++ [true]) ++
              List.replicate c false ++ List.replicate d true := by
            simp only [List.append_assoc]
        _ = List.replicate a false ++ List.replicate (r + 2) true ++
              (List.replicate c true ++ List.replicate c false) ++ List.replicate d true := by
            rw [h1]; simp only [List.append_assoc]
    rw [hw1]; exact dtkMark_zero_one_block_one a (r + 2) c d

/-- Exact Hamming distance on prefix `k` of `0^P ++ 1^Q` words. -/
theorem hammingDist_zero_one_take_diff (P₀ Q₀ P₁ Q₁ k : Nat)
    (hk₀ : k ≤ P₀ + Q₀) (hk₁ : k ≤ P₁ + Q₁) :
    hammingDist ((List.replicate P₀ false ++ List.replicate Q₀ true).take k)
                ((List.replicate P₁ false ++ List.replicate Q₁ true).take k) =
      if min P₀ k ≤ min P₁ k then min P₁ k - min P₀ k else min P₀ k - min P₁ k := by
  rw [replicate_take_zero_one, replicate_take_zero_one]
  exact hammingDist_zero_one_blocks (min P₀ k) (min Q₀ (k - min P₀ k))
    (min P₁ k) (min Q₁ (k - min P₁ k)) (by omega)

/-- Exact Hamming distance on slice `(drop m).take k` of `0^P ++ 1^Q` words. -/
theorem hammingDist_zero_one_drop_take_diff (P₀ Q₀ P₁ Q₁ m₀ m₁ k : Nat)
    (hk₀ : m₀ + k ≤ P₀ + Q₀) (hk₁ : m₁ + k ≤ P₁ + Q₁) :
    hammingDist (((List.replicate P₀ false ++ List.replicate Q₀ true).drop m₀).take k)
                (((List.replicate P₁ false ++ List.replicate Q₁ true).drop m₁).take k) =
      if min (P₀ - m₀) k ≤ min (P₁ - m₁) k then
        min (P₁ - m₁) k - min (P₀ - m₀) k
      else min (P₀ - m₀) k - min (P₁ - m₁) k := by
  rw [replicate_drop_zero_one, replicate_drop_zero_one,
    replicate_take_zero_one, replicate_take_zero_one]
  exact hammingDist_zero_one_blocks
    (min (P₀ - m₀) k) (min (Q₀ - (m₀ - P₀)) (k - min (P₀ - m₀) k))
    (min (P₁ - m₁) k) (min (Q₁ - (m₁ - P₁)) (k - min (P₁ - m₁) k)) (by omega)

/-- Exact Hamming distance on suffix `drop m` of `0^P ++ 1^Q` words of equal tail length. -/
theorem hammingDist_zero_one_drop_diff (P₀ Q₀ P₁ Q₁ m₀ m₁ : Nat)
    (heq : P₀ + Q₀ - m₀ = P₁ + Q₁ - m₁) :
    hammingDist ((List.replicate P₀ false ++ List.replicate Q₀ true).drop m₀)
                ((List.replicate P₁ false ++ List.replicate Q₁ true).drop m₁) =
      if P₀ - m₀ ≤ P₁ - m₁ then (P₁ - m₁) - (P₀ - m₀) else (P₀ - m₀) - (P₁ - m₁) := by
  rw [replicate_drop_zero_one, replicate_drop_zero_one]
  exact hammingDist_zero_one_blocks (P₀ - m₀) (Q₀ - (m₀ - P₀)) (P₁ - m₁) (Q₁ - (m₁ - P₁))
    (by omega)

/-- Opaque Case-1 (`b < c`) `hammingDist ≤ 4` kernel for `bcsPsiList`. -/
theorem bcsPsi_adj_lt (a b r d P₀ Q₀ P₁ Q₁ : Nat)
    (hP_rel : P₀ = P₁ + 1) (hP0_le : P₀ ≤ a + r + 2) (hP1_le : P₁ ≤ a + r)
    (hQ0 : Q₀ = a + (r + 2) - P₀ + d) (hQ1 : Q₁ = a + r - P₁ + d)
    (hpar : (a + (r + 2)) % 2 = (a + r) % 2) :
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    hammingDist
      ((u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
        (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2))) ++ [decide ((a + (r + 2)) % 2 = 0)])
      ((u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
        (u₁.drop a).take r ++ u₁.drop (a + r)) ++ [decide ((a + r) % 2 = 0)]) ≤ 4 := by
  intro u₀ u₁
  have hu0_len : u₀.length = a + (r + 2) + d := by simp [u₀, hQ0]; omega
  have hu1_len : u₁.length = a + r + d := by simp [u₁, hQ1]; omega
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega), hpar]
  rw [hammingDist_self, Nat.add_zero]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  have hd_a : hammingDist (u₀.take a) (u₁.take a) =
      if min P₀ a ≤ min P₁ a then min P₁ a - min P₀ a else min P₀ a - min P₁ a := by
    dsimp [u₀, u₁]
    exact hammingDist_zero_one_take_diff P₀ Q₀ P₁ Q₁ a (by omega) (by omega)
  have hd_mid : hammingDist ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2)
      (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ≤
      1 + (if P₀ ≤ a then 1 else 0) + (if P₀ ≤ a + 1 then 1 else 0) := by
    dsimp [u₀]
    rw [replicate_drop_take_two P₀ Q₀ a (by omega)]
    have hg := hammingDist_gadget_lt b (decide (P₀ ≤ a)) (decide (P₀ ≤ a + 1))
    simpa only [decide_eq_true_eq] using hg
  have hd_r : hammingDist ((u₀.drop (a + 2)).take r) ((u₁.drop a).take r) ≤
      if P₁ ≤ a then 0 else 1 := by
    dsimp [u₀, u₁]
    rw [hammingDist_zero_one_drop_take_diff P₀ Q₀ P₁ Q₁ (a + 2) a r (by omega) (by omega)]
    have hsub : P₀ - (a + 2) = P₁ - (a + 1) := by omega
    rw [hsub]
    by_cases hpa : P₁ ≤ a
    · have h0 : P₁ - (a + 1) = 0 := by omega
      have h1 : P₁ - a = 0 := by omega
      simp [hpa, h0, h1]
    · have hle : P₁ - (a + 1) ≤ P₁ - a := by omega
      have hm : min (P₁ - (a + 1)) r ≤ min (P₁ - a) r := by omega
      simp only [hpa, ↓reduceIte, hm]
      omega
  have hd_d : hammingDist (u₀.drop (a + (r + 2))) (u₁.drop (a + r)) = 0 := by
    dsimp [u₀, u₁]
    rw [hammingDist_zero_one_drop_diff P₀ Q₀ P₁ Q₁ (a + (r + 2)) (a + r) (by omega)]
    have h0 : P₀ - (a + (r + 2)) = 0 := by omega
    have h1 : P₁ - (a + r) = 0 := by omega
    simp [h0, h1]
  have hda_val : (if min P₀ a ≤ min P₁ a then min P₁ a - min P₀ a else min P₀ a - min P₁ a) =
      if P₁ < a then 1 else 0 := by split_ifs <;> omega
  rw [hd_a, hd_d, hda_val]
  rcases Nat.lt_trichotomy P₁ a with hlt | heq | hgt
  · have hP0_a : P₀ ≤ a := by omega
    have hP0_a1 : P₀ ≤ a + 1 := by omega
    have hPa : P₁ ≤ a := by omega
    simp only [hP0_a, hP0_a1, hPa, hlt, ↓reduceIte] at hd_mid hd_r ⊢; omega
  · subst heq
    have hnP0_a : ¬ (P₀ ≤ P₁) := by omega
    have hP0_a1 : P₀ ≤ P₁ + 1 := by omega
    have hnlt : ¬ (P₁ < P₁) := by omega
    simp only [hnP0_a, hP0_a1, le_refl, hnlt, ↓reduceIte] at hd_mid hd_r ⊢; omega
  · have hnP0_a : ¬ (P₀ ≤ a) := by omega
    have hnP0_a1 : ¬ (P₀ ≤ a + 1) := by omega
    have hnPa : ¬ (P₁ ≤ a) := by omega
    have hnlt : ¬ (P₁ < a) := by omega
    simp only [hnP0_a, hnP0_a1, hnPa, hnlt, ↓reduceIte] at hd_mid hd_r ⊢; omega

/-- Opaque Case-2 (`b = c`) `hammingDist ≤ 4` kernel for `bcsPsiList`. -/
theorem bcsPsi_adj_eq (a b d P₀ Q₀ P₁ Q₁ : Nat)
    (hP_diff : P₀ ≤ P₁ + 1 ∧ P₁ ≤ P₀) (hP1_le : P₁ ≤ a) (hP0_le : P₀ ≤ a + 1)
    (hQ0 : Q₀ = a + 1 - P₀ + d) (hQ1 : Q₁ = a - P₁ + (1 + d)) :
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    hammingDist
      ((u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
        u₀.drop (a + 1)) ++ [decide ((a + 1) % 2 = 0)])
      ((u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
        u₁.drop (a + 1)) ++ [decide (a % 2 = 0)]) ≤ 4 := by
  intro u₀ u₁
  have hu0_len : u₀.length = a + 1 + d := by simp [u₀, hQ0]; omega
  have hu1_len : u₁.length = a + (1 + d) := by simp [u₁, hQ1]; omega
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  have hd_a : hammingDist (u₀.take a) (u₁.take a) =
      if min P₀ a ≤ min P₁ a then min P₁ a - min P₀ a else min P₀ a - min P₁ a := by
    dsimp [u₀, u₁]
    exact hammingDist_zero_one_take_diff P₀ Q₀ P₁ Q₁ a (by omega) (by omega)
  have hv1 : (u₁.drop a).take 1 = [true] := by
    dsimp [u₁]; rw [replicate_drop_take_one P₁ Q₁ a (by omega)]
    simp [decide_eq_true hP1_le]
  have hd_mid : hammingDist ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1)
      ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ≤
      1 + (if P₀ ≤ a then 1 else 0) := by
    dsimp [u₀] at *; rw [hv1, replicate_drop_take_one P₀ Q₀ a (by omega)]
    have hg := hammingDist_gadget_eq b (decide (P₀ ≤ a)) true
    have hbd : (if true = true then 0 else 1) + 1 + (if decide (P₀ ≤ a) = true then 1 else 0) =
        1 + (if P₀ ≤ a then 1 else 0) := by by_cases h : P₀ ≤ a <;> simp [h]
    exact hg.trans_eq hbd
  have hd_d : hammingDist (u₀.drop (a + 1)) (u₁.drop (a + 1)) = 0 := by
    dsimp [u₀, u₁]
    rw [hammingDist_zero_one_drop_diff P₀ Q₀ P₁ Q₁ (a + 1) (a + 1) (by omega)]
    have h0 : P₀ - (a + 1) = 0 := by omega
    have h1 : P₁ - (a + 1) = 0 := by omega
    simp [h0, h1]
  have hd_last : hammingDist [decide ((a + 1) % 2 = 0)] [decide (a % 2 = 0)] ≤ 1 := by
    cases decide ((a + 1) % 2 = 0) <;> cases decide (a % 2 = 0) <;> decide
  have hda_le : (if min P₀ a ≤ min P₁ a then min P₁ a - min P₀ a else min P₀ a - min P₁ a) ≤
      if P₀ ≤ a then 1 else 0 := by split_ifs <;> omega
  rw [hd_a, hd_d]
  by_cases hP0a : P₀ ≤ a
  · simp only [hP0a, ↓reduceIte] at hd_mid hda_le; omega
  · simp only [hP0a, ↓reduceIte] at hd_mid hda_le; omega

/-- **Claim 2.4 on reduced pivot words:**
`hammingDist (bcsPsiList (pivotWord a b false c d)) (bcsPsiList (pivotWord a b true c d)) ≤ 4`. -/
theorem bcsPsiList_pivotWord_adj_le_four (a b c d : Nat) :
    hammingDist (bcsPsiList (pivotWord a b false c d))
                (bcsPsiList (pivotWord a b true c d)) ≤ 4 := by
  rcases Nat.lt_trichotomy b c with hbc | rfl | hcb
  · let r := c - b - 1
    have hc_eq : c = b + 1 + r := by omega
    rw [hc_eq]
    obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_lt a b r d
    have hcu0 := countUnmarked_zbzo a b (r + 2) d
    have hcu1 := countUnmarked_zbzo a (b + 1) r d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    let P₀ := (a + (r + 2)) / 2
    let Q₀ := (a + (r + 2)) - P₀ + d
    let P₁ := (a + r) / 2
    let Q₁ := (a + r) - P₁ + d
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    have hb0 : bcsPsiList (pivotWord a b false (b + 1 + r) d) =
        (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
          (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2))) ++
          [decide ((a + (r + 2)) % 2 = 0)] := by
      dsimp [bcsPsiList]; rw [hcu0.1, hcu0.2, hdtk0]
      rw [markedBits_replaceUnmarked_zbzo a b (r + 2) d u₀ (by simp [u₀, P₀, Q₀]; omega)]
      have htak : (u₀.drop a).take (r + 2) = (u₀.drop a).take 2 ++ (u₀.drop (a + 2)).take r := by
        rw [Nat.add_comm r 2, List.take_add, List.drop_drop]
      rw [htak]; simp only [List.append_assoc]
    have hb1 : bcsPsiList (pivotWord a b true (b + 1 + r) d) =
        (u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
          (u₁.drop a).take r ++ u₁.drop (a + r)) ++
          [decide ((a + r) % 2 = 0)] := by
      dsimp [bcsPsiList]; rw [hcu1.1, hcu1.2, hdtk1]
      rw [markedBits_replaceUnmarked_zbzo a (b + 1) r d u₁ (by simp [u₁, P₁, Q₁]; omega)]
    rw [hb0, hb1]
    exact bcsPsi_adj_lt a b r d P₀ Q₀ P₁ Q₁
      (by dsimp [P₀, P₁]; omega) (by dsimp [P₀]; omega) (by dsimp [P₁]; omega)
      rfl rfl (by omega)
  · obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_eq a b d
    have hcu0 := countUnmarked_zbzo a b 1 d
    have hcu1 := countUnmarked_zobo a 1 b d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    let P₀ := (a + 1) / 2
    let Q₀ := (a + 1) - P₀ + d
    let P₁ := a / 2
    let Q₁ := a - P₁ + (1 + d)
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    have hb0 : bcsPsiList (pivotWord a b false b d) =
        (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
          u₀.drop (a + 1)) ++ [decide ((a + 1) % 2 = 0)] := by
      dsimp [bcsPsiList]; rw [hcu0.1, hcu0.2, hdtk0]
      rw [markedBits_replaceUnmarked_zbzo a b 1 d u₀ (by simp [u₀, P₀, Q₀]; omega)]
      simp only [List.append_assoc]
    have hb1 : bcsPsiList (pivotWord a b true b d) =
        (u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
          u₁.drop (a + 1)) ++ [decide (a % 2 = 0)] := by
      dsimp [bcsPsiList]; rw [hcu1.1, hcu1.2, hdtk1]
      rw [markedBits_replaceUnmarked_zobo a 1 b d u₁ (by simp [u₁, P₁, Q₁]; omega)]
      simp only [List.append_assoc]
    rw [hb0, hb1]
    exact bcsPsi_adj_eq a b d P₀ Q₀ P₁ Q₁
      (by dsimp [P₀, P₁]; omega) (by dsimp [P₁]; omega) (by dsimp [P₀]; omega) rfl rfl
  · let r := b - c - 1
    have hb_eq : b = c + 1 + r := by omega
    rw [hb_eq]
    obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_gt a c r d
    have hcu0 := countUnmarked_zobo a r (c + 1) d
    have hcu1 := countUnmarked_zobo a (r + 2) c d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    let P := a / 2
    let Q₀ := a - P + (r + d)
    let Q₁ := a - P + (r + 2 + d)
    let u₀ := List.replicate P false ++ List.replicate Q₀ true
    let u₁ := List.replicate P false ++ List.replicate Q₁ true
    have hb0 : bcsPsiList (pivotWord a (c + 1 + r) false c d) =
        (u₀.take a ++ (u₀.drop a).take r ++
          (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ u₀.drop (a + r)) ++
          [decide (a % 2 = 0)] := by
      dsimp [bcsPsiList]; rw [hcu0.1, hcu0.2, hdtk0]
      exact congrArg (· ++ [decide (a % 2 = 0)])
        (markedBits_replaceUnmarked_zobo a r (c + 1) d u₀ (by simp [u₀, P, Q₀]; omega))
    have hb1 : bcsPsiList (pivotWord a (c + 1 + r) true c d) =
        (u₁.take a ++ (u₁.drop a).take r ++
          ([true, true] ++ (List.replicate c true ++ List.replicate c false)) ++
          u₁.drop (a + r + 2)) ++ [decide (a % 2 = 0)] := by
      dsimp [bcsPsiList]; rw [hcu1.1, hcu1.2, hdtk1]
      rw [markedBits_replaceUnmarked_zobo a (r + 2) c d u₁ (by simp [u₁, P, Q₁]; omega)]
      have htak : (u₁.drop a).take (r + 2) = (u₁.drop a).take r ++ (u₁.drop (a + r)).take 2 := by
        rw [List.take_add, List.drop_drop]
      have hP : P ≤ a := by dsimp [P]; omega
      have h2t : (u₁.drop (a + r)).take 2 = [true, true] := by
        dsimp [u₁]; rw [replicate_drop_take_two P Q₁ (a + r) (by simp [P, Q₁]; omega)]
        simp [decide_eq_true (by omega : P ≤ a + r), decide_eq_true (by omega : P ≤ a + r + 1)]
      rw [htak, h2t, show a + (r + 2) = a + r + 2 by omega]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hb0, hb1]
    have hP : P ≤ a := by dsimp [P]; omega
    have hu0_take : u₀.take a = u₁.take a := by
      dsimp [u₀, u₁]; rw [replicate_take_zero_one, replicate_take_zero_one]
      have hm1 : min P a = P := Nat.min_eq_left hP
      have hm2 : min Q₀ (a - P) = a - P := Nat.min_eq_right (by dsimp [Q₀]; omega)
      have hm3 : min Q₁ (a - P) = a - P := Nat.min_eq_right (by dsimp [Q₁]; omega)
      rw [hm1, hm2, hm3]
    have hu0_r : (u₀.drop a).take r = List.replicate r true := by
      dsimp [u₀]; rw [replicate_drop_zero_one, replicate_take_zero_one]
      rw [show P - a = 0 by omega, show Q₀ - (a - P) = r + d by dsimp [Q₀]; omega]
      have hmz : min 0 r = 0 := Nat.zero_min r
      rw [hmz, Nat.sub_zero, Nat.min_eq_right (Nat.le_add_right r d)]
      rfl
    have hu1_r : (u₁.drop a).take r = List.replicate r true := by
      dsimp [u₁]; rw [replicate_drop_zero_one, replicate_take_zero_one]
      rw [show P - a = 0 by omega, show Q₁ - (a - P) = r + 2 + d by dsimp [Q₁]; omega]
      have hmz : min 0 r = 0 := Nat.zero_min r
      rw [hmz, Nat.sub_zero, Nat.min_eq_right (by omega : r ≤ r + 2 + d)]
      rfl
    have hu0_d : u₀.drop (a + r) = List.replicate d true := by
      dsimp [u₀]; rw [replicate_drop_zero_one]
      rw [show P - (a + r) = 0 by omega, show Q₀ - (a + r - P) = d by dsimp [Q₀]; omega]; rfl
    have hu1_d : u₁.drop (a + r + 2) = List.replicate d true := by
      dsimp [u₁]; rw [replicate_drop_zero_one]
      rw [show P - (a + r + 2) = 0 by omega, show Q₁ - (a + r + 2 - P) = d by dsimp [Q₁]; omega]; rfl
    rw [hu0_take, hu0_r, hu1_r, hu0_d, hu1_d]
    rw [hammingDist_append (by simp [u₁]; omega)]
    rw [hammingDist_self, Nat.add_zero]
    rw [hammingDist_append (by simp; omega), hammingDist_self, Nat.add_zero]
    rw [hammingDist_append (by simp), hammingDist_self, Nat.zero_add,
      hammingDist_gadget_gt_ones c]
    omega

/-- **Claim 2.4 (`claim2_4_bcsPsi_adj_le_four`):**
Flipping any single coordinate preserves `hammingDist ≤ 4` under `bcsPsiList`. -/
theorem claim2_4_bcsPsi_adj_le_four (pref suff : List Bool) :
    hammingDist (bcsPsiList (pref ++ [false] ++ suff)) (bcsPsiList (pref ++ [true] ++ suff)) ≤ 4 := by
  rw [bcsPsi_dist_partial_reduction]
  exact bcsPsiList_pivotWord_adj_le_four _ _ _ _

/-- Helper: any two equal-length lists with positive `hammingDist` admit a single-bit flip decreasing
distance to target by `1`. -/
theorem exists_flip_decreasing_hammingDist :
    ∀ x x' : List Bool, x.length = x'.length → 0 < hammingDist x x' →
      ∃ pref suff : List Bool, ∃ b : Bool,
        x = pref ++ [b] ++ suff ∧ hammingDist (pref ++ [!b] ++ suff) x' + 1 = hammingDist x x'
  | [], [], _, hpos => by simp [hammingDist] at hpos
  | a :: xs, b :: xs', hlen, hpos => by
      by_cases hab : a = b
      · subst hab
        have hpos' : 0 < hammingDist xs xs' := by simpa [hammingDist] using hpos
        obtain ⟨pref, suff, c, hxs, hd⟩ :=
          exists_flip_decreasing_hammingDist xs xs' (by simpa using hlen) hpos'
        refine ⟨a :: pref, suff, c, by simp [hxs], ?_⟩
        simpa [hammingDist] using hd
      · refine ⟨[], xs, a, rfl, ?_⟩
        have hnb : (!a) = b := by cases a <;> cases b <;> simp_all
        simp only [List.nil_append, List.cons_append, hammingDist]
        rw [← hnb]; cases a <;> simp <;> omega

/-- General single-step to `K`-Lipschitz lifting lemma for any function on `List Bool`. -/
theorem lipschitz_of_single_flip (f : List Bool → List Bool) (K : Nat)
    (hadj : ∀ pref suff : List Bool,
      hammingDist (f (pref ++ [false] ++ suff)) (f (pref ++ [true] ++ suff)) ≤ K) :
    ∀ x x' : List Bool, x.length = x'.length → hammingDist (f x) (f x') ≤ K * hammingDist x x' := by
  intro x x' hlen
  suffices h : ∀ d : Nat, ∀ u v : List Bool, u.length = v.length → hammingDist u v = d →
      hammingDist (f u) (f v) ≤ K * d from h (hammingDist x x') x x' hlen rfl
  intro d
  induction d with
  | zero =>
      intro u v hu hv0
      have huv : u = v := (hammingDist_eq_zero_iff hu).mp hv0
      subst huv; simp [hammingDist_self]
  | succ d' ih =>
      intro u v hu hdv
      obtain ⟨pref, suff, b, hu_eq, hd_dec⟩ :=
        exists_flip_decreasing_hammingDist u v hu (by omega)
      let y := pref ++ [!b] ++ suff
      have hy_len : y.length = v.length := by rw [← hu]; simp [y, hu_eq]
      have hstep : hammingDist (f u) (f y) ≤ K := by
        rw [hu_eq]
        cases b with
        | false => exact hadj pref suff
        | true => rw [hammingDist_symm]; exact hadj pref suff
      have hd_y : hammingDist y v = d' := by dsimp [y]; omega
      have htail := ih y v hy_len hd_y
      have htri := hammingDist_triangle (f u) (f y) (f v)
      calc hammingDist (f u) (f v) ≤ hammingDist (f u) (f y) + hammingDist (f y) (f v) := htri
        _ ≤ K + K * d' := Nat.add_le_add hstep htail
        _ = K * (d' + 1) := by ring

/-- **Claim 2.4 Lipschitz Bound:** `hammingDist (bcsPsiList x) (bcsPsiList x') ≤ 4 * hammingDist x x'`. -/
theorem claim2_4_bcsPsi_lipschitz (x x' : List Bool) (hlen : x.length = x'.length) :
    hammingDist (bcsPsiList x) (bcsPsiList x') ≤ 4 * hammingDist x x' :=
  lipschitz_of_single_flip bcsPsiList 4 claim2_4_bcsPsi_adj_le_four x x' hlen

/-- Tightness witness for `Claim 2.4`: at `n = 4`, `[0, 1, 0, 0]` and `[0, 1, 1, 0]` achieve
`hammingDist (bcsPsiList x) (bcsPsiList x') = 4`. -/
theorem claim2_4_witness_dist_four :
    let x := [false, true, false, false]
    let x' := [false, true, true, false]
    hammingDist x x' = 1 ∧ hammingDist (bcsPsiList x) (bcsPsiList x') = 4 := by
  decide

/-- Algebraic characterization of `inHammingBall` on `pivotWord a b false c d ++ [zLast]` when
`n = a + b + 1 + c + d` is even: exact threshold `a + c + 1 < b + d + 2 * (if zLast then 1 else 0)`
valid for both `zLast = true` and `zLast = false`. -/
theorem claim2_5_reduced_ball_iff (a b c d : Nat) (zLast : Bool)
    (heven : Even (a + b + 1 + c + d)) :
    inHammingBall (a + b + 1 + c + d) (pivotWord a b false c d ++ [zLast]) ↔
      a + c + 1 < b + d + 2 * (if zLast then 1 else 0) := by
  obtain ⟨m, hm⟩ := heven
  have hwt : hammingWeight (pivotWord a b false c d ++ [zLast]) =
      b + d + (if zLast then 1 else 0) := by
    dsimp [pivotWord, hammingWeight]
    rw [List.count_append, List.count_append, List.count_append, List.count_append]
    cases zLast <;> simp
  have hlen : (pivotWord a b false c d ++ [zLast]).length = a + b + 1 + c + d + 1 := by
    simp [pivotWord]; omega
  dsimp [inHammingBall]
  rw [hlen, hwt]
  constructor
  · rintro ⟨_, hge⟩; omega
  · intro hlt; exact ⟨rfl, by omega⟩

/-- Repaired **Claim 2.5** boundary refutation witness: at `(a, b, c, d, zLast) = (0, 0, 0, 1, false)`
the weaker inequality `b + d ≥ a + c` holds (`1 ≥ 0`), yet `[false, true, false]` has weight `1`
and lies strictly outside `inHammingBall 2`. -/
theorem claim2_5_boundary_refutation :
    let z := pivotWord 0 0 false 0 1 ++ [false]
    (0 + 1 ≥ 0 + 0) ∧ ¬ (0 + 1 + 2 * 0 > 0 + 0 + 1) ∧ ¬ inHammingBall 2 z := by
  refine ⟨by omega, by omega, ?_⟩
  intro ⟨_, hwt⟩
  have hz : hammingWeight (pivotWord 0 0 false 0 1 ++ [false]) = 1 := by decide
  rw [hz] at hwt; omega

/-- Tightness witness for repaired **Claim 2.5**: at `n = 8`, parameters `(1, 2, 1, 3, false)` give
`z = [0,1,1,0,0,1,1,1,0]` and `z' = [0,1,1,1,0,1,1,1,0]` inside `B_8` with `hammingDist z z' = 1`
and `hammingDist (bcsPsiInvList z) (bcsPsiInvList z') = 5`. -/
theorem claim2_5_witness_dist_five :
    let z := pivotWord 1 2 false 1 3 ++ [false]
    let z' := pivotWord 1 2 true 1 3 ++ [false]
    inHammingBall 8 z ∧ inHammingBall 8 z' ∧
      hammingDist z z' = 1 ∧ hammingDist (bcsPsiInvList z) (bcsPsiInvList z') = 5 := by
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩

/-- Clean `a = 0, b = c = 1, d = 1, zLast = true` witness (`n = 4`, `dist = 2 ≤ 5`)
handling the `a = 0` boundary uniformly without invalid `0^{a-1}` expressions. -/
theorem claim2_5_a_zero_witness :
    let z := pivotWord 0 1 false 1 1 ++ [true]
    let z' := pivotWord 0 1 true 1 1 ++ [true]
    inHammingBall 4 z ∧ inHammingBall 4 z' ∧
      hammingDist z z' = 1 ∧ hammingDist (bcsPsiInvList z) (bcsPsiInvList z') = 2 := by
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩

/-- Opaque Case-1 (`b < c`) `hammingDist ≤ 5` kernel for `bcsPsiInvList`. -/
theorem bcsPsiInv_adj_lt (a b r d P₀ Q₀ P₁ Q₁ : Nat)
    (hP_rel : P₀ = P₁ + 4) (hP1_min : 2 * a + 2 * r ≤ P₁)
    (hQ0 : Q₀ = d - (P₀ - (a + r + 2))) (hQ1 : Q₁ = d - (P₁ - (a + r)))
    (hQ0_le : P₀ ≤ a + (r + 2) + d)
    (hdiff : P₀ - (a + (r + 2)) = P₁ - (a + r) + 2) :
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    hammingDist
      (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
        (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2)))
      (u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
        (u₁.drop a).take r ++ u₁.drop (a + r)) ≤ 5 := by
  intro u₀ u₁
  have ha0 : a ≤ P₀ := by omega
  have ha1 : a ≤ P₁ := by omega
  have ha_eq : u₀.take a = List.replicate a false ∧ u₁.take a = List.replicate a false := by
    dsimp [u₀, u₁]; rw [replicate_take_zero_one, replicate_take_zero_one]
    simp [Nat.min_eq_right ha0, Nat.min_eq_right ha1]
  have hu0_2 : (u₀.drop a).take 2 = [false, false] := by
    dsimp [u₀]; rw [replicate_drop_take_two P₀ Q₀ a (by omega)]
    simp [decide_eq_false (by omega : ¬ (P₀ ≤ a)), decide_eq_false (by omega : ¬ (P₀ ≤ a + 1))]
  have hr_eq : (u₀.drop (a + 2)).take r = List.replicate r false ∧
      (u₁.drop a).take r = List.replicate r false := by
    dsimp [u₀, u₁]; rw [replicate_drop_zero_one, replicate_drop_zero_one,
      replicate_take_zero_one, replicate_take_zero_one]
    simp [Nat.min_eq_right (by omega : r ≤ P₀ - (a + 2)),
      Nat.min_eq_right (by omega : r ≤ P₁ - a)]
  have hd_d : hammingDist (u₀.drop (a + (r + 2))) (u₁.drop (a + r)) = 2 := by
    dsimp [u₀, u₁]
    rw [hammingDist_zero_one_drop_diff P₀ Q₀ P₁ Q₁ (a + (r + 2)) (a + r) (by omega)]
    rw [hdiff]; simp
  rw [ha_eq.1, ha_eq.2, hu0_2, hr_eq.1, hr_eq.2]
  rw [hammingDist_append (by simp; omega)]
  rw [hammingDist_append (by simp; omega)]
  rw [hammingDist_append (by simp)]
  rw [hammingDist_self, Nat.zero_add, hammingDist_gadget_lt_zeros b, hammingDist_self, Nat.add_zero,
    hd_d]
  omega

/-- Opaque Case-2 (`b = c`) `hammingDist ≤ 5` kernel for `bcsPsiInvList`. -/
theorem bcsPsiInv_adj_eq (a b d dz P₀ Q₀ P₁ Q₁ : Nat)
    (hP₀ : P₀ = 2 * (a + 1) + dz) (hP₁ : P₁ = 2 * a + dz)
    (hQ₀ : Q₀ = d - (a + 1 + dz)) (hQ₁ : Q₁ = 1 + d - (a + dz))
    (hd_ge : a + dz + 1 ≤ d) :
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    hammingDist
      (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
        u₀.drop (a + 1))
      (u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
        u₁.drop (a + 1)) ≤ 5 := by
  intro u₀ u₁
  have ha_eq : u₀.take a = List.replicate a false ∧ u₁.take a = List.replicate a false := by
    dsimp [u₀, u₁]; rw [replicate_take_zero_one, replicate_take_zero_one]
    simp [Nat.min_eq_right (by omega : a ≤ P₀), Nat.min_eq_right (by omega : a ≤ P₁)]
  have hu0_1 : (u₀.drop a).take 1 = [false] := by
    dsimp [u₀]; rw [replicate_drop_take_one P₀ Q₀ a (by omega)]
    simp [decide_eq_false (by omega : ¬ (P₀ ≤ a))]
  have hv1 : (u₁.drop a).take 1 = [decide (P₁ ≤ a)] := by
    dsimp [u₁]; rw [replicate_drop_take_one P₁ Q₁ a (by omega)]
  have hd_d : hammingDist (u₀.drop (a + 1)) (u₁.drop (a + 1)) =
      (P₀ - (a + 1)) - (P₁ - (a + 1)) := by
    dsimp [u₀, u₁]
    rw [hammingDist_zero_one_drop_diff P₀ Q₀ P₁ Q₁ (a + 1) (a + 1) (by omega)]
    split_ifs <;> omega
  rw [ha_eq.1, ha_eq.2, hu0_1, hv1]
  rw [hammingDist_append (by simp; omega)]
  rw [hammingDist_append (by simp), hammingDist_self, Nat.zero_add, hd_d]
  have hmid := hammingDist_gadget_eq b false (decide (P₁ ≤ a))
  rcases Nat.eq_zero_or_pos (a + dz) with haz | hap
  · have hdec : decide (P₁ ≤ a) = true := decide_eq_true (by omega)
    rw [hdec] at hmid ⊢
    have hmid' := hmid.trans (by decide : (if true = true then 0 else 1) + 1 + (if false = true then 1 else 0) ≤ 1)
    omega
  · have hdec : decide (P₁ ≤ a) = false := decide_eq_false (by omega)
    rw [hdec] at hmid ⊢
    have hmid' := hmid.trans (by decide : (if false = true then 0 else 1) + 1 + (if false = true then 1 else 0) ≤ 2)
    omega

/-- Opaque Case-3 (`c < b`) `hammingDist ≤ 5` kernel for `bcsPsiInvList`. -/
theorem bcsPsiInv_adj_gt (a c r d P Q₀ Q₁ : Nat)
    (ha_le : a ≤ P) (hQ₀ : P + Q₀ = a + r + d) (hQ₁ : P + Q₁ = a + (r + 2) + d) :
    let u₀ := List.replicate P false ++ List.replicate Q₀ true
    let u₁ := List.replicate P false ++ List.replicate Q₁ true
    hammingDist
      (u₀.take a ++ (u₀.drop a).take r ++
        (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ u₀.drop (a + r))
      (u₁.take a ++ (u₁.drop a).take r ++
        ((u₁.drop (a + r)).take 2 ++ (List.replicate c true ++ List.replicate c false)) ++
        u₁.drop (a + r + 2)) ≤ 5 := by
  intro u₀ u₁
  have ha_eq : u₀.take a = List.replicate a false ∧ u₁.take a = List.replicate a false := by
    dsimp [u₀, u₁]; rw [replicate_take_zero_one, replicate_take_zero_one]
    simp [Nat.min_eq_right ha_le]
  have hr_eq : (u₀.drop a).take r = (u₁.drop a).take r := by
    dsimp [u₀, u₁]; rw [replicate_drop_zero_one, replicate_drop_zero_one,
      replicate_take_zero_one, replicate_take_zero_one]
    have hm1 : min (Q₀ - (a - P)) (r - min (P - a) r) = r - min (P - a) r := by omega
    have hm2 : min (Q₁ - (a - P)) (r - min (P - a) r) = r - min (P - a) r := by omega
    rw [hm1, hm2]
  have hv12 : (u₁.drop (a + r)).take 2 = [decide (P ≤ a + r), decide (P ≤ a + r + 1)] := by
    dsimp [u₁]; rw [replicate_drop_take_two P Q₁ (a + r) (by omega)]
  have hmid := hammingDist_gadget_gt c (decide (P ≤ a + r)) (decide (P ≤ a + r + 1))
  have hmid_le : (if decide (P ≤ a + r) = true then 0 else 1) +
      (if decide (P ≤ a + r + 1) = true then 0 else 1) + 1 ≤ 3 := by
    split_ifs <;> omega
  have hd_d : hammingDist (u₀.drop (a + r)) (u₁.drop (a + r + 2)) ≤ 2 := by
    dsimp [u₀, u₁]
    rw [hammingDist_zero_one_drop_diff P Q₀ P Q₁ (a + r) (a + r + 2) (by omega)]
    split_ifs <;> omega
  rw [ha_eq.1, ha_eq.2, hr_eq, hv12]
  rw [hammingDist_append (by simp; omega)]
  rw [hammingDist_append (by simp)]
  rw [hammingDist_append (by simp)]
  rw [hammingDist_self, hammingDist_self]; simp only [Nat.zero_add]
  omega

/-- **Claim 2.5 on reduced pivot words (repaired for both `zLast ∈ {false, true}` and `a ≥ 0`):**
When `pivotWord a b false c d ++ [zLast] ∈ B_n` for even `n = a + b + 1 + c + d`,
`hammingDist (bcsPsiInvList (pivotWord a b false c d ++ [zLast]))
  (bcsPsiInvList (pivotWord a b true c d ++ [zLast])) ≤ 5`. -/
theorem bcsPsiInvList_pivotWord_adj_le_five (a b c d : Nat) (zLast : Bool)
    (heven : Even (a + b + 1 + c + d))
    (hball : inHammingBall (a + b + 1 + c + d) (pivotWord a b false c d ++ [zLast])) :
    hammingDist (bcsPsiInvList (pivotWord a b false c d ++ [zLast]))
                (bcsPsiInvList (pivotWord a b true c d ++ [zLast])) ≤ 5 := by
  have hcond : a + c + 1 < b + d + 2 * (if zLast then 1 else 0) :=
    (claim2_5_reduced_ball_iff a b c d zLast heven).mp hball
  obtain ⟨m, hm⟩ := heven
  let dz := if zLast then 0 else 1
  rw [bcsPsiInvList_append_singleton, bcsPsiInvList_append_singleton]
  dsimp only [bcsPsiInvBody]
  rcases Nat.lt_trichotomy b c with hbc | rfl | hcb
  · let r := c - b - 1
    have hc_eq : c = b + 1 + r := by omega
    rw [hc_eq]
    obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_lt a b r d
    have hcu0 := countUnmarked_zbzo a b (r + 2) d
    have hcu1 := countUnmarked_zbzo a (b + 1) r d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    let P₀ := 2 * (a + (r + 2)) + dz
    let Q₀ := d - (a + (r + 2) + dz)
    let P₁ := 2 * (a + r) + dz
    let Q₁ := d - (a + r + dz)
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    have hd_ge : a + (r + 2) + dz ≤ d := by
      cases zLast <;> (dsimp [dz]; simp at hcond; omega)
    have hb0 : markedBits (replaceUnmarked (dtkMark (pivotWord a b false (b + 1 + r) d))
        (List.replicate (2 * countUnmarked (dtkMark (pivotWord a b false (b + 1 + r) d)) false +
          (if zLast then 0 else 1)) false ++
         List.replicate (countUnmarked (dtkMark (pivotWord a b false (b + 1 + r) d)) true -
          (countUnmarked (dtkMark (pivotWord a b false (b + 1 + r) d)) false +
            (if zLast then 0 else 1))) true)) =
        u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
          (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2)) := by
      rw [hcu0.1, hcu0.2, hdtk0]
      change markedBits (replaceUnmarked _ u₀) = _
      rw [markedBits_replaceUnmarked_zbzo a b (r + 2) d u₀ (by simp [u₀, P₀, Q₀]; omega)]
      have htak : (u₀.drop a).take (r + 2) = (u₀.drop a).take 2 ++ (u₀.drop (a + 2)).take r := by
        rw [Nat.add_comm r 2, List.take_add, List.drop_drop]
      rw [htak]; simp only [List.append_assoc]
    have hb1 : markedBits (replaceUnmarked (dtkMark (pivotWord a b true (b + 1 + r) d))
        (List.replicate (2 * countUnmarked (dtkMark (pivotWord a b true (b + 1 + r) d)) false +
          (if zLast then 0 else 1)) false ++
         List.replicate (countUnmarked (dtkMark (pivotWord a b true (b + 1 + r) d)) true -
          (countUnmarked (dtkMark (pivotWord a b true (b + 1 + r) d)) false +
            (if zLast then 0 else 1))) true)) =
        u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
          (u₁.drop a).take r ++ u₁.drop (a + r) := by
      rw [hcu1.1, hcu1.2, hdtk1]
      change markedBits (replaceUnmarked _ u₁) = _
      rw [markedBits_replaceUnmarked_zbzo a (b + 1) r d u₁ (by simp [u₁, P₁, Q₁]; omega)]
    rw [hb0, hb1]
    exact bcsPsiInv_adj_lt a b r d P₀ Q₀ P₁ Q₁ (by dsimp [P₀, P₁]; omega)
      (by dsimp [P₁]; omega) (by dsimp [P₀, Q₀]; omega) (by dsimp [P₁, Q₁]; omega)
      (by dsimp [P₀]; omega) (by dsimp [P₀, P₁]; omega)
  · obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_eq a b d
    have hcu0 := countUnmarked_zbzo a b 1 d
    have hcu1 := countUnmarked_zobo a 1 b d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    let P₀ := 2 * (a + 1) + dz
    let Q₀ := d - (a + 1 + dz)
    let P₁ := 2 * a + dz
    let Q₁ := 1 + d - (a + dz)
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    have hd_ge : a + dz + 1 ≤ d := by
      cases zLast <;> (dsimp [dz]; simp at hcond; omega)
    have hb0 : markedBits (replaceUnmarked (dtkMark (pivotWord a b false b d))
        (List.replicate (2 * countUnmarked (dtkMark (pivotWord a b false b d)) false +
          (if zLast then 0 else 1)) false ++
         List.replicate (countUnmarked (dtkMark (pivotWord a b false b d)) true -
          (countUnmarked (dtkMark (pivotWord a b false b d)) false +
            (if zLast then 0 else 1))) true)) =
        u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
          u₀.drop (a + 1) := by
      rw [hcu0.1, hcu0.2, hdtk0]
      change markedBits (replaceUnmarked _ u₀) = _
      rw [markedBits_replaceUnmarked_zbzo a b 1 d u₀ (by simp [u₀, P₀, Q₀]; omega)]
      simp only [List.append_assoc]
    have hb1 : markedBits (replaceUnmarked (dtkMark (pivotWord a b true b d))
        (List.replicate (2 * countUnmarked (dtkMark (pivotWord a b true b d)) false +
          (if zLast then 0 else 1)) false ++
         List.replicate (countUnmarked (dtkMark (pivotWord a b true b d)) true -
          (countUnmarked (dtkMark (pivotWord a b true b d)) false +
            (if zLast then 0 else 1))) true)) =
        u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
          u₁.drop (a + 1) := by
      rw [hcu1.1, hcu1.2, hdtk1]
      change markedBits (replaceUnmarked _ u₁) = _
      rw [markedBits_replaceUnmarked_zobo a 1 b d u₁ (by simp [u₁, P₁, Q₁]; omega)]
      simp only [List.append_assoc]
    rw [hb0, hb1]
    exact bcsPsiInv_adj_eq a b d dz P₀ Q₀ P₁ Q₁ rfl rfl rfl rfl hd_ge
  · let r := b - c - 1
    have hb_eq : b = c + 1 + r := by omega
    rw [hb_eq]
    obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_gt a c r d
    have hcu0 := countUnmarked_zobo a r (c + 1) d
    have hcu1 := countUnmarked_zobo a (r + 2) c d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    let P := 2 * a + dz
    let Q₀ := r + d - (a + dz)
    let Q₁ := r + 2 + d - (a + dz)
    let u₀ := List.replicate P false ++ List.replicate Q₀ true
    let u₁ := List.replicate P false ++ List.replicate Q₁ true
    have hle_rd : a + dz ≤ r + d := by
      cases zLast <;> (dsimp [dz]; simp at hcond; omega)
    have hb0 : markedBits (replaceUnmarked (dtkMark (pivotWord a (c + 1 + r) false c d))
        (List.replicate (2 * countUnmarked (dtkMark (pivotWord a (c + 1 + r) false c d)) false +
          (if zLast then 0 else 1)) false ++
         List.replicate (countUnmarked (dtkMark (pivotWord a (c + 1 + r) false c d)) true -
          (countUnmarked (dtkMark (pivotWord a (c + 1 + r) false c d)) false +
            (if zLast then 0 else 1))) true)) =
        u₀.take a ++ (u₀.drop a).take r ++
          (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ u₀.drop (a + r) := by
      rw [hcu0.1, hcu0.2, hdtk0]
      change markedBits (replaceUnmarked _ u₀) = _
      rw [markedBits_replaceUnmarked_zobo a r (c + 1) d u₀ (by simp [u₀, P, Q₀]; omega)]
    have hb1 : markedBits (replaceUnmarked (dtkMark (pivotWord a (c + 1 + r) true c d))
        (List.replicate (2 * countUnmarked (dtkMark (pivotWord a (c + 1 + r) true c d)) false +
          (if zLast then 0 else 1)) false ++
         List.replicate (countUnmarked (dtkMark (pivotWord a (c + 1 + r) true c d)) true -
          (countUnmarked (dtkMark (pivotWord a (c + 1 + r) true c d)) false +
            (if zLast then 0 else 1))) true)) =
        u₁.take a ++ (u₁.drop a).take r ++
          ((u₁.drop (a + r)).take 2 ++ (List.replicate c true ++ List.replicate c false)) ++
          u₁.drop (a + r + 2) := by
      rw [hcu1.1, hcu1.2, hdtk1]
      change markedBits (replaceUnmarked _ u₁) = _
      rw [markedBits_replaceUnmarked_zobo a (r + 2) c d u₁ (by simp [u₁, P, Q₁]; omega)]
      have htak : (u₁.drop a).take (r + 2) = (u₁.drop a).take r ++ (u₁.drop (a + r)).take 2 := by
        rw [List.take_add, List.drop_drop]
      rw [htak, show a + (r + 2) = a + r + 2 by omega]
      simp only [List.append_assoc]
    rw [hb0, hb1]
    exact bcsPsiInv_adj_gt a c r d P Q₀ Q₁ (by dsimp [P]; omega)
      (by dsimp [P, Q₀]; omega) (by dsimp [P, Q₁]; omega)

/-- **Claim 2.5 (Repaired single-coordinate bound for `ψ⁻¹`):**
Whenever `z = (pref ++ [false] ++ suff) ++ [zLast]` and `z' = (pref ++ [true] ++ suff) ++ [zLast]`
both lie in `B_n` (for even `n = pref.length + 1 + suff.length`), their inverse images have
`hammingDist (bcsPsiInvList z) (bcsPsiInvList z') ≤ 5`, valid for both `zLast ∈ {false, true}`
and all `a ≥ 0`. -/
theorem claim2_5_bcsPsiInv_adj_le_five (pref suff : List Bool) (zLast : Bool)
    (heven : Even (pref.length + 1 + suff.length))
    (hball : inHammingBall (pref.length + 1 + suff.length) ((pref ++ [false] ++ suff) ++ [zLast])) :
    hammingDist (bcsPsiInvList ((pref ++ [false] ++ suff) ++ [zLast]))
                (bcsPsiInvList ((pref ++ [true] ++ suff) ++ [zLast])) ≤ 5 := by
  rw [bcsPsiInv_dist_partial_reduction]
  let a := countUnmarked (dtkMark pref) false
  let b := countUnmarked (dtkMark pref) true
  let c := countUnmarked (dtkMark suff) false
  let d := countUnmarked (dtkMark suff) true
  have hbal_p := balancedMarked_dtkMark pref
  have hbal_s := balancedMarked_dtkMark suff
  dsimp [BalancedMarked] at hbal_p hbal_s
  rw [dtkMark_length] at hbal_p hbal_s
  have hcp := countUnmarked_add (dtkMark pref)
  have hcs := countUnmarked_add (dtkMark suff)
  let mp := ((dtkMark pref).filter (fun m => m.marked && m.bit)).length
  let ms := ((dtkMark suff).filter (fun m => m.marked && m.bit)).length
  have hev_red : Even (a + b + 1 + c + d) := by
    obtain ⟨m, hm⟩ := heven
    refine ⟨m - mp - ms, ?_⟩
    dsimp [a, b, c, d, mp, ms] at hbal_p hbal_s hcp hcs ⊢
    omega
  have hball_red : inHammingBall (a + b + 1 + c + d) (pivotWord a b false c d ++ [zLast]) := by
    rw [claim2_5_reduced_ball_iff a b c d zLast hev_red]
    obtain ⟨_, hwt⟩ := hball
    rw [hammingWeight_append, hammingWeight_append, hammingWeight_append] at hwt
    have hwp := hammingWeight_dtkMark_eq pref
    have hws := hammingWeight_dtkMark_eq suff
    have hwf : hammingWeight [false] = 0 := rfl
    have hwz : hammingWeight [zLast] = if zLast then 1 else 0 := by cases zLast <;> rfl
    obtain ⟨m, hm⟩ := heven
    have hdiv : (pref.length + 1 + suff.length) / 2 = m := by omega
    rw [hdiv, hwp, hws, hwf, hwz] at hwt
    dsimp [a, b, c, d, mp, ms] at hbal_p hbal_s hcp hcs ⊢
    omega
  exact bcsPsiInvList_pivotWord_adj_le_five a b c d zLast hev_red hball_red

/-- Coordinatewise Boolean order `x ≤ y` on equal-length bitlists. -/
def listLeBool (x y : List Bool) : Prop :=
  ∀ k (h1 : k < x.length) (h2 : k < y.length), x[k] = true → y[k] = true

/-- Decomposing `listLeBool` on a cons pair `(a :: xs) ≤ (b :: ys)`. -/
theorem listLeBool_cons {a b : Bool} {xs ys : List Bool}
    (h : listLeBool (a :: xs) (b :: ys)) :
    (a = true → b = true) ∧ listLeBool xs ys :=
  ⟨fun ha => h 0 (by simp) (by simp) (by simpa using ha),
   fun k h1 h2 hk => h (k + 1) (by simpa using h1) (by simpa using h2) (by simpa using hk)⟩

/-- Reconstructing `listLeBool` on a cons pair `(a :: xs) ≤ (b :: ys)`. -/
theorem listLeBool_of_cons {a b : Bool} {xs ys : List Bool}
    (h0 : a = true → b = true) (h1 : listLeBool xs ys) :
    listLeBool (a :: xs) (b :: ys)
  | 0, _, _, hk => h0 (by simpa using hk)
  | k + 1, hk1, hk2, hk =>
      h1 k (by simpa using hk1) (by simpa using hk2) (by simpa using hk)

/-- Helper: flipping a `true` coordinate where `u[p.length] = true` increases `hammingDist` by `1`. -/
theorem hammingDist_flip_true_increases : ∀ p s u : List Bool,
    (p ++ [true] ++ s).length = u.length →
    listLeBool (p ++ [true] ++ s) u →
    hammingDist (p ++ [false] ++ s) u = hammingDist (p ++ [true] ++ s) u + 1
  | [], s, u, hlen, hle => by
      cases u with
      | nil => simp at hlen
      | cons y ys =>
          have hy : y = true := (listLeBool_cons hle).1 rfl
          subst hy; simp [hammingDist]; omega
  | a :: ps, s, u, hlen, hle => by
      cases u with
      | nil => simp at hlen
      | cons y ys =>
          have hle' := (listLeBool_cons hle).2
          have ih := hammingDist_flip_true_increases ps s ys (by simpa using hlen) hle'
          simp only [List.cons_append, hammingDist]
          omega

/-- Helper: when flipping `p ++ [false] ++ s` to `p ++ [true] ++ s` decreases `hammingDist` to `u`,
the resulting word remains coordinatewise `≤ u`. -/
theorem flip_false_le_of_dist_dec : ∀ p s u : List Bool,
    (p ++ [false] ++ s).length = u.length →
    listLeBool (p ++ [false] ++ s) u →
    hammingDist (p ++ [true] ++ s) u + 1 = hammingDist (p ++ [false] ++ s) u →
    listLeBool (p ++ [true] ++ s) u
  | [], s, u, hlen, hle, hdec => by
      cases u with
      | nil => simp at hlen
      | cons y ys =>
          have hy : y = true := by
            cases y
            · simp [hammingDist] at hdec; omega
            · rfl
          exact listLeBool_of_cons (fun _ => hy) (listLeBool_cons hle).2
  | a :: ps, s, u, hlen, hle, hdec => by
      cases u with
      | nil => simp at hlen
      | cons y ys =>
          have hc := listLeBool_cons hle
          have hdec' : hammingDist (ps ++ [true] ++ s) ys + 1 = hammingDist (ps ++ [false] ++ s) ys := by
            simp only [List.cons_append, hammingDist] at hdec
            omega
          exact listLeBool_of_cons hc.1
            (flip_false_le_of_dist_dec ps s ys (by simpa using hlen) hc.2 hdec')

/-- Helper: coordinatewise `≤` walk staying inside `inHammingBall n` establishes `5`-Lipschitzness. -/
theorem bcsPsiInv_lipschitz_of_le {n : Nat} (hn : Even n) :
    ∀ d : Nat, ∀ z z' : List Bool, inHammingBall n z → z.length = z'.length →
      listLeBool z z' → hammingDist z z' = d →
      hammingDist (bcsPsiInvList z) (bcsPsiInvList z') ≤ 5 * d
  | 0, z, z', _, hlen, _, hd => by
      have heq : z = z' := (hammingDist_eq_zero_iff hlen).mp hd
      subst heq; simp [hammingDist_self]
  | d' + 1, z, z', hbz, hlen, hle, hd => by
      obtain ⟨pref, suff, b, hz_eq, hd_dec⟩ :=
        exists_flip_decreasing_hammingDist z z' hlen (by omega)
      have hb_false : b = false := by
        cases b with
        | false => rfl
        | true =>
            exfalso
            have hz_true : z = pref ++ [true] ++ suff := hz_eq
            have hinc := hammingDist_flip_true_increases pref suff z'
              (by rw [← hz_true]; exact hlen) (by rw [← hz_true]; exact hle)
            rw [← hz_true] at hinc
            simp only [Bool.not_true] at hd_dec
            omega
      subst hb_false
      let w := pref ++ [true] ++ suff
      have hbw : inHammingBall n w := by
        refine ⟨by rw [← hbz.1, hz_eq]; simp [w], ?_⟩
        have hw_w : hammingWeight w = hammingWeight z + 1 := by
          rw [hz_eq]; dsimp [w, hammingWeight]
          rw [List.count_append, List.count_append, List.count_append, List.count_append]
          simp; omega
        rw [hw_w]; have := hbz.2; omega
      have hstep : hammingDist (bcsPsiInvList z) (bcsPsiInvList w) ≤ 5 := by
        cases suff with
        | nil =>
            have hzw : z = pref ++ [false] := by rw [hz_eq]; simp
            have hww : w = pref ++ [true] := by simp [w]
            rw [hzw, hww, hammingDist_symm]
            have hinv1 := bcsPsiInvList_flip_last hn pref (by simpa [hww] using hbw)
              (by simpa [hzw] using hbz)
            omega
        | cons s₀ ss =>
            have hne : s₀ :: ss ≠ [] := by simp
            let suff' := (s₀ :: ss).dropLast
            let zL := (s₀ :: ss).getLast hne
            have hs_eq : s₀ :: ss = suff' ++ [zL] := (List.dropLast_concat_getLast hne).symm
            have hzw : z = (pref ++ [false] ++ suff') ++ [zL] := by
              rw [hz_eq, hs_eq]; simp [List.append_assoc]
            have hww : w = (pref ++ [true] ++ suff') ++ [zL] := by
              dsimp [w]; rw [hs_eq]; simp [List.append_assoc]
            have hn_eq : pref.length + 1 + suff'.length = n := by
              have hz_l := hbz.1
              rw [hzw] at hz_l; simp at hz_l; omega
            rw [hzw, hww]
            exact claim2_5_bcsPsiInv_adj_le_five pref suff' zL (hn_eq ▸ hn) (hn_eq ▸ (hzw ▸ hbz))
      have hw_le : listLeBool w z' :=
        flip_false_le_of_dist_dec pref suff z' (by rw [← hz_eq]; exact hlen)
          (by rw [← hz_eq]; exact hle) (by simpa [hz_eq] using hd_dec)
      have hlen_w : w.length = z'.length := by rw [← hlen, hz_eq]; simp [w]
      have hd_w : hammingDist w z' = d' := by dsimp [w]; simp only [Bool.not_false] at hd_dec; omega
      have htail := bcsPsiInv_lipschitz_of_le hn d' w z' hbw hlen_w hw_le hd_w
      have htri := hammingDist_triangle (bcsPsiInvList z) (bcsPsiInvList w) (bcsPsiInvList z')
      omega

/-- **Claim 2.5 (Global `5`-Lipschitz bound on `B_n`):**
For every even `n` and `z, z' ∈ B_n`, `hammingDist (bcsPsiInvList z) (bcsPsiInvList z') ≤ 5 * hammingDist z z'`. -/
theorem claim2_5_bcsPsiInv_lipschitz {n : Nat} (hn : Even n) {z z' : List Bool}
    (hz : inHammingBall n z) (hz' : inHammingBall n z') :
    hammingDist (bcsPsiInvList z) (bcsPsiInvList z') ≤ 5 * hammingDist z z' := by
  let zOr := List.zipWith (· || ·) z z'
  have hlen_or : zOr.length = n + 1 := by simp [zOr, hz.1, hz'.1]
  have hz_le : listLeBool z zOr := by
    intro k h1 h2 hk; simp [zOr, List.getElem_zipWith, hk]
  have hz'_le : listLeBool z' zOr := by
    intro k h1 h2 hk; simp [zOr, List.getElem_zipWith, hk]
  have hsplit_dist : ∀ u v : List Bool, u.length = v.length →
      hammingDist u (List.zipWith (· || ·) u v) + hammingDist v (List.zipWith (· || ·) u v) =
        hammingDist u v := by
    intro u v huv; induction u generalizing v with
    | nil => have hv : v = [] := List.length_eq_zero_iff.mp (by simpa using huv.symm); subst hv; rfl
    | cons a as ih => cases v with
      | nil => simp at huv
      | cons b bs =>
          have ih' := ih bs (by simpa using huv)
          cases a <;> cases b <;> simp [hammingDist] at ih' ⊢ <;> omega
  have h1 := bcsPsiInv_lipschitz_of_le hn (hammingDist z zOr) z zOr hz (by rw [hz.1, hlen_or])
    hz_le rfl
  have h2 := bcsPsiInv_lipschitz_of_le hn (hammingDist z' zOr) z' zOr hz' (by rw [hz'.1, hlen_or])
    hz'_le rfl
  have htri := hammingDist_triangle (bcsPsiInvList z) (bcsPsiInvList zOr) (bcsPsiInvList z')
  rw [hammingDist_symm (bcsPsiInvList zOr) (bcsPsiInvList z')] at htri
  have hs := hsplit_dist z z' (hz.1.trans hz'.1.symm)
  change hammingDist z zOr + hammingDist z' zOr = hammingDist z z' at hs
  omega

/-! ## Section 4: `Theorem 1`, `Corollary 1.2–1.3`, and Scoped `Theorem 2` (`φ`) -/

/-- `hammingDist (l.map u) (l.map v)` equals the mismatch count on `l`. -/
theorem hammingDist_map_eq_countP {α : Type} (l : List α) (u v : α → Bool) :
    hammingDist (l.map u) (l.map v) = l.countP (fun i => decide (u i != v i)) := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.map_cons, hammingDist, ih, List.countP_cons]
      cases u a <;> cases v a <;> simp <;> omega

/-- `hammingDist (List.ofFn u) (List.ofFn v)` equals `hammingDistFin u v`. -/
theorem hammingDist_ofFn {n : Nat} (u v : Fin n → Bool) :
    hammingDist (List.ofFn u) (List.ofFn v) = hammingDistFin u v := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact hammingDist_map_eq_countP (List.finRange n) u v

/-- `List.ofFn (bcsPsiFin n x).1` equals `bcsPsiList (List.ofFn x)`. -/
theorem bcsPsiFin_ofFn {n : Nat} (x : Fin n → Bool) :
    List.ofFn (bcsPsiFin n x).1 = bcsPsiList (List.ofFn x) := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  rw [List.getElem_ofFn]; rfl

/-- `List.ofFn (bcsPsiInvFin n hn z)` equals `bcsPsiInvList (List.ofFn z.1)`. -/
theorem bcsPsiInvFin_ofFn {n : Nat} (hn : Even n) (z : HammingBallFin n) :
    List.ofFn (bcsPsiInvFin n hn z) = bcsPsiInvList (List.ofFn z.1) := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  rw [List.getElem_ofFn]; rfl

/-- **Theorem 1 (`theorem1_bcsPsi_biLipschitz`):**
For every even `n : Nat`, `bcsPsiFin n : (Fin n → Bool) → HammingBallFin n` is a bijection
satisfying `hammingDistFin (ψ x) (ψ x') ≤ 4 * hammingDistFin x x'` and
`hammingDistFin x x' ≤ 5 * hammingDistFin (ψ x) (ψ x')`. -/
theorem theorem1_bcsPsi_biLipschitz {n : Nat} (hn : Even n) :
    Function.Bijective (bcsPsiFin n) ∧
    (∀ x x' : Fin n → Bool,
      hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1 ≤ 4 * hammingDistFin x x') ∧
    (∀ x x' : Fin n → Bool,
      hammingDistFin x x' ≤ 5 * hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1) := by
  refine ⟨claim2_2_bcsPsi_bijective hn, ?_, ?_⟩
  · intro x x'
    rw [← hammingDist_ofFn, bcsPsiFin_ofFn, bcsPsiFin_ofFn, ← hammingDist_ofFn x x']
    exact claim2_4_bcsPsi_lipschitz (List.ofFn x) (List.ofFn x') (by simp)
  · intro x x'
    have hinv_x : bcsPsiInvList (bcsPsiList (List.ofFn x)) = List.ofFn x := bcsPsiInv_psi _
    have hinv_x' : bcsPsiInvList (bcsPsiList (List.ofFn x')) = List.ofFn x' := bcsPsiInv_psi _
    have hxB : inHammingBall n (bcsPsiList (List.ofFn x)) := by
      simpa using bcsPsiList_inHammingBall (List.ofFn x)
    have hx'B : inHammingBall n (bcsPsiList (List.ofFn x')) := by
      simpa using bcsPsiList_inHammingBall (List.ofFn x')
    rw [← hammingDist_ofFn x x', ← hammingDist_ofFn, bcsPsiFin_ofFn, bcsPsiFin_ofFn]
    conv_lhs => rw [← hinv_x, ← hinv_x']
    exact claim2_5_bcsPsiInv_lipschitz hn hxB hx'B

/-- **Corollary 1.2 (Distortion bounds over `ℚ`):**
For even `n` and distinct `x ≠ x'` in `{0,1}ⁿ`, the distance ratio lies in `[1/5, 4]`. -/
theorem corollary1_2_bcsPsi_ratio {n : Nat} (hn : Even n) (x x' : Fin n → Bool) (hne : x ≠ x') :
    0 < hammingDistFin x x' ∧
    0 < hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1 ∧
    (1 / 5 : Rat) ≤ (hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1 : Rat) /
      (hammingDistFin x x' : Rat) ∧
    (hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1 : Rat) /
      (hammingDistFin x x' : Rat) ≤ 4 := by
  obtain ⟨_, h4, h5⟩ := theorem1_bcsPsi_biLipschitz hn
  have hxpos : 0 < hammingDistFin x x' := by
    by_contra h0
    have hz : hammingDist (List.ofFn x) (List.ofFn x') = 0 := by
      rw [hammingDist_ofFn]; omega
    have heq := (hammingDist_eq_zero_iff (by simp)).mp hz
    apply hne; funext i
    have hg := congrArg (fun l : List Bool => l[i.1]?) heq
    have h1 : i.1 < (List.ofFn x).length := by simp [i.2]
    have h2 : i.1 < (List.ofFn x').length := by simp [i.2]
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      List.getElem_ofFn, List.getElem_ofFn] at hg
    exact Option.some.inj hg
  have h5' := h5 x x'
  have h4' := h4 x x'
  have hypos : 0 < hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1 := by omega
  have hxQ : (0 : Rat) < (hammingDistFin x x' : Rat) := Nat.cast_pos.mpr hxpos
  have h5Q : (hammingDistFin x x' : Rat) ≤
      5 * (hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1 : Rat) := by
    exact_mod_cast h5'
  have h4Q : (hammingDistFin (bcsPsiFin n x).1 (bcsPsiFin n x').1 : Rat) ≤
      4 * (hammingDistFin x x' : Rat) := by
    exact_mod_cast h4'
  refine ⟨hxpos, hypos, ?_, ?_⟩
  · rw [le_div_iff₀ hxQ]; linarith
  · rw [div_le_iff₀ hxQ]; linarith

/-- Coordinatewise XOR of two bitlists (`List.zipWith xor`). -/
def xorList (x y : List Bool) : List Bool := List.zipWith xor x y

/-- `xorList` has length `min x.length y.length`. -/
@[simp] theorem xorList_length (x y : List Bool) :
    (xorList x y).length = min x.length y.length := by
  simp [xorList]

/-- Associativity of `xorList`. -/
theorem xorList_assoc (x y z : List Bool) :
    xorList (xorList x y) z = xorList x (xorList y z) := by
  induction x generalizing y z with
  | nil => simp [xorList]
  | cons a xs ih => cases y with
    | nil => simp [xorList]
    | cons b ys => cases z with
      | nil => simp [xorList]
      | cons c zs =>
          simp only [xorList, List.zipWith_cons_cons, Bool.xor_assoc]
          exact congrArg _ (ih ys zs)

/-- `xorList x y` cancels `y` when applied twice on equal-length bitlists. -/
theorem xorList_cancel_right {x y : List Bool} (h : x.length = y.length) :
    xorList (xorList x y) y = x := by
  induction x generalizing y with
  | nil => have hy : y = [] := List.length_eq_zero_iff.mp h.symm; simp [hy, xorList]
  | cons a xs ih => cases y with
    | nil => simp at h
    | cons b ys =>
        simp only [xorList, List.zipWith_cons_cons] at ih ⊢
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, ih (by simpa using h)]

/-- `xorList x (xorList x y) = y` when `x.length = y.length`. -/
theorem xorList_cancel_left {x y : List Bool} (h : x.length = y.length) :
    xorList x (xorList x y) = y := by
  induction x generalizing y with
  | nil => have hy : y = [] := List.length_eq_zero_iff.mp h.symm; simp [hy, xorList]
  | cons a xs ih => cases y with
    | nil => simp at h
    | cons b ys =>
        simp only [xorList, List.zipWith_cons_cons] at ih ⊢
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, ih (by simpa using h)]

/-- `xorList` with itself yields `false` replicated; `(z ⊕ c) ⊕ c` preserves Hamming distance. -/
theorem hammingDist_xorList_right {u v c : List Bool}
    (hu : u.length = c.length) (hv : v.length = c.length) :
    hammingDist (xorList u c) (xorList v c) = hammingDist u v := by
  induction u generalizing v c with
  | nil =>
      have hc : c = [] := List.length_eq_zero_iff.mp hu.symm
      have hv0 : v = [] := List.length_eq_zero_iff.mp (by rw [hv, hc]; rfl)
      subst hc hv0; rfl
  | cons a us ih => cases v with
    | nil => simp at hu hv; omega
    | cons b vs => cases c with
      | nil => simp at hu
      | cons d cs =>
          simp only [xorList, List.zipWith_cons_cons, hammingDist]
          have hbit : (if xor a d = xor b d then 0 else 1) = (if a = b then 0 else 1) := by
            cases a <;> cases b <;> cases d <;> rfl
          rw [hbit]
          exact congrArg _ (ih (by simpa using hu) (by simpa using hv))

/-- `(1/20, 20)`-bi-Lipschitz transitivity involution on `B_n` swapping `x ↔ y`:
`f(z) = ψ(ψ⁻¹(z) ⊕ (ψ⁻¹(x) ⊕ ψ⁻¹(y)))`. -/
def bcsBallTransitivityMap (x y z : List Bool) : List Bool :=
  bcsPsiList (xorList (bcsPsiInvList z) (xorList (bcsPsiInvList x) (bcsPsiInvList y)))

/-- `bcsBallTransitivityMap x y z` stays inside `inHammingBall n` when `x, y, z ∈ B_n`. -/
theorem bcsBallTransitivityMap_inHammingBall {n : Nat} {x y z : List Bool}
    (hx : inHammingBall n x) (hy : inHammingBall n y) (hz : inHammingBall n z) :
    inHammingBall n (bcsBallTransitivityMap x y z) := by
  have hlen : (xorList (bcsPsiInvList z) (xorList (bcsPsiInvList x) (bcsPsiInvList y))).length = n := by
    simp [hx.1, hy.1, hz.1]
  unfold bcsBallTransitivityMap
  simpa [hlen] using bcsPsiList_inHammingBall
    (xorList (bcsPsiInvList z) (xorList (bcsPsiInvList x) (bcsPsiInvList y)))

/-- **Corollary 1.3 (`corollary1_3_ball_transitive`):**
For every even `n` and `x, y ∈ B_n`, `f = bcsBallTransitivityMap x y` is an involution on `B_n`
satisfying `f(x) = y`, `f(y) = x`, and `(1/20, 20)`-bi-Lipschitz bounds for all `z, w ∈ B_n`. -/
theorem corollary1_3_ball_transitive {n : Nat} (hn : Even n) {x y : List Bool}
    (hx : inHammingBall n x) (hy : inHammingBall n y) :
    (∀ z, inHammingBall n z → inHammingBall n (bcsBallTransitivityMap x y z)) ∧
    (∀ z, inHammingBall n z → bcsBallTransitivityMap x y (bcsBallTransitivityMap x y z) = z) ∧
    bcsBallTransitivityMap x y x = y ∧
    bcsBallTransitivityMap x y y = x ∧
    (∀ z w, inHammingBall n z → inHammingBall n w →
      hammingDist (bcsBallTransitivityMap x y z) (bcsBallTransitivityMap x y w) ≤ 20 * hammingDist z w ∧
      hammingDist z w ≤ 20 * hammingDist (bcsBallTransitivityMap x y z) (bcsBallTransitivityMap x y w)) := by
  let c := xorList (bcsPsiInvList x) (bcsPsiInvList y)
  have hc_len : c.length = n := by simp [c, hx.1, hy.1]
  have hinv : ∀ z, inHammingBall n z →
      bcsBallTransitivityMap x y (bcsBallTransitivityMap x y z) = z := by
    intro z hz
    dsimp [bcsBallTransitivityMap]
    change bcsPsiList (xorList (bcsPsiInvList (bcsPsiList (xorList (bcsPsiInvList z) c))) c) = z
    rw [bcsPsiInv_psi]
    have hz_len : (bcsPsiInvList z).length = c.length := by simp [hc_len, hz.1]
    rw [xorList_cancel_right hz_len, bcsPsi_psiInv hn hz]
  have hxy : bcsBallTransitivityMap x y x = y := by
    dsimp [bcsBallTransitivityMap]
    have hlen : (bcsPsiInvList x).length = (bcsPsiInvList y).length := by simp [hx.1, hy.1]
    rw [xorList_cancel_left hlen, bcsPsi_psiInv hn hy]
  have hyx : bcsBallTransitivityMap x y y = x := by
    dsimp [bcsBallTransitivityMap]
    have hxy_len : (bcsPsiInvList x).length = (bcsPsiInvList y).length := by simp [hx.1, hy.1]
    have hcomm : ∀ u v : List Bool, xorList u v = xorList v u := by
      intro u v; induction u generalizing v with
      | nil => cases v <;> rfl
      | cons a us ih => cases v with
        | nil => rfl
        | cons b vs => simp only [xorList, List.zipWith_cons_cons, Bool.xor_comm]; exact congrArg _ (ih vs)
    rw [hcomm (bcsPsiInvList x) (bcsPsiInvList y), xorList_cancel_left hxy_len.symm,
      bcsPsi_psiInv hn hx]
  have hlip : ∀ z w, inHammingBall n z → inHammingBall n w →
      hammingDist (bcsBallTransitivityMap x y z) (bcsBallTransitivityMap x y w) ≤ 20 * hammingDist z w := by
    intro z w hz hw
    dsimp [bcsBallTransitivityMap]
    have hlen1 : (xorList (bcsPsiInvList z) c).length = (xorList (bcsPsiInvList w) c).length := by
      simp [hc_len, hz.1, hw.1]
    have h4 := claim2_4_bcsPsi_lipschitz (xorList (bcsPsiInvList z) c) (xorList (bcsPsiInvList w) c) hlen1
    have hxor := hammingDist_xorList_right (u := bcsPsiInvList z) (v := bcsPsiInvList w) (c := c)
      (by simp [hc_len, hz.1]) (by simp [hc_len, hw.1])
    have h5 := claim2_5_bcsPsiInv_lipschitz hn hz hw
    change hammingDist (bcsPsiList (xorList (bcsPsiInvList z) c))
        (bcsPsiList (xorList (bcsPsiInvList w) c)) ≤ 20 * hammingDist z w
    omega
  refine ⟨fun z hz => bcsBallTransitivityMap_inHammingBall hx hy hz, hinv, hxy, hyx, fun z w hz hw => ?_⟩
  refine ⟨hlip z w hz hw, ?_⟩
  have hback := hlip (bcsBallTransitivityMap x y z) (bcsBallTransitivityMap x y w)
    (bcsBallTransitivityMap_inHammingBall hx hy hz) (bcsBallTransitivityMap_inHammingBall hx hy hw)
  rwa [hinv z hz, hinv w hw] at hback

/-- `bcsPhiList x` belongs to `inHammingBall n` whenever `Even n` and `x.length = n`. -/
theorem bcsPhiList_inHammingBall {n : Nat} (hn : Even n) {x : List Bool} (hx : x.length = n) :
    inHammingBall n (bcsPhiList x) := by
  refine ⟨by simp [hx], ?_⟩
  let a := countUnmarked (dtkMark x) false
  let b := countUnmarked (dtkMark x) true
  have hab : a + b = unmarkedCount (dtkMark x) := countUnmarked_add (dtkMark x)
  have hbal := balancedMarked_dtkMark x
  dsimp [BalancedMarked] at hbal
  rw [dtkMark_length x, hx] at hbal
  obtain ⟨m, hm⟩ := hn
  dsimp only [bcsPhiList]
  split_ifs with hba
  · have hrep : (List.replicate b false ++ List.replicate a true).length = unmarkedCount (dtkMark x) := by
      simp; omega
    rw [hammingWeight_append, hammingWeight_replaceUnmarked (dtkMark x) _ hrep, hammingWeight_zero_one]
    have ht : hammingWeight [true] = 1 := rfl
    rw [ht]
    dsimp [a, b] at hba hbal ⊢; omega
  · rw [hammingWeight_append, hammingWeight_dtkMark_eq x]
    have hf : hammingWeight [false] = 0 := rfl
    rw [hf]
    dsimp [a, b] at hba hbal ⊢; omega

/-- Left-inverse identity `bcsPhiInvList (bcsPhiList x) = x` for every `x : List Bool`. -/
theorem bcsPhiInv_phi (x : List Bool) : bcsPhiInvList (bcsPhiList x) = x := by
  let a := countUnmarked (dtkMark x) false
  let b := countUnmarked (dtkMark x) true
  have hab : a + b = unmarkedCount (dtkMark x) := countUnmarked_add (dtkMark x)
  dsimp only [bcsPhiList]
  split_ifs with hba
  · let y := markedBits (replaceUnmarked (dtkMark x) (List.replicate b false ++ List.replicate a true))
    have hne : y ++ [true] ≠ [] := by simp
    change bcsPhiInvList (y ++ [true]) = x
    dsimp only [bcsPhiInvList]
    simp only [hne, ↓reduceDIte, List.dropLast_concat, List.getLast_concat, ↓reduceIte]
    have hdtk : dtkMark y = replaceUnmarked (dtkMark x) (List.replicate b false ++ List.replicate a true) :=
      dtkMark_replaceUnmarked_sorted x b a (by omega)
    have hcnt := countUnmarked_replaceUnmarked_sorted (dtkMark x) b a (by omega)
    rw [hdtk, hcnt.1, hcnt.2]
    have hlen1 : (List.replicate b false ++ List.replicate a true).length = unmarkedCount (dtkMark x) := by
      simp; omega
    have hlen2 : (List.replicate a false ++ List.replicate b true).length = unmarkedCount (dtkMark x) := by
      simp [hab]
    rw [replaceUnmarked_replaceUnmarked (dtkMark x) _ _ hlen1 hlen2,
      ← unmarkedBits_dtkMark_eq x, replaceUnmarked_unmarkedBits, markedBits_dtkMark]
  · have hne : x ++ [false] ≠ [] := by simp
    dsimp only [bcsPhiInvList]
    simp [hne]

/-- Right-inverse identity `bcsPhiList (bcsPhiInvList z) = z` for even `n` and `z ∈ B_n`. -/
theorem bcsPhi_phiInv {n : Nat} (hn : Even n) {z : List Bool} (hz : inHammingBall n z) :
    bcsPhiList (bcsPhiInvList z) = z := by
  rcases hz with ⟨hlen, hwt⟩
  have hne : z ≠ [] := by intro h; simp [h] at hlen
  let y := z.dropLast
  obtain ⟨zL, hzL⟩ : ∃ b, z.getLast hne = b := ⟨_, rfl⟩
  have hy_len : y.length = n := by simp [y, hlen]
  have hz_eq : z = y ++ [zL] := by rw [← hzL]; exact (List.dropLast_concat_getLast hne).symm
  have hab' : countUnmarked (dtkMark y) false + countUnmarked (dtkMark y) true =
      unmarkedCount (dtkMark y) := countUnmarked_add (dtkMark y)
  have hbal := balancedMarked_dtkMark y
  dsimp [BalancedMarked] at hbal
  rw [dtkMark_length y, hy_len] at hbal
  have hy_wt : hammingWeight z =
      ((dtkMark y).filter (fun m => m.marked && m.bit)).length +
        countUnmarked (dtkMark y) true + (if zL then 1 else 0) := by
    conv_lhs => rw [hz_eq]
    rw [hammingWeight_append, hammingWeight_dtkMark_eq y]
    cases zL <;> simp [hammingWeight]
  obtain ⟨m, hm⟩ := hn
  have hdiv : n / 2 = m := by omega
  rw [hdiv] at hwt
  cases zL with
  | true =>
      have hle : countUnmarked (dtkMark y) false ≤ countUnmarked (dtkMark y) true := by
        simp only [↓reduceIte] at hy_wt; omega
      let x := markedBits (replaceUnmarked (dtkMark y)
        (List.replicate (countUnmarked (dtkMark y) true) false ++
          List.replicate (countUnmarked (dtkMark y) false) true))
      have hinv : bcsPhiInvList z = x := by
        conv_lhs => rw [hz_eq]
        dsimp only [bcsPhiInvList]
        simp [x]
      have hdtk : dtkMark x = replaceUnmarked (dtkMark y)
          (List.replicate (countUnmarked (dtkMark y) true) false ++
            List.replicate (countUnmarked (dtkMark y) false) true) :=
        dtkMark_replaceUnmarked_sorted y _ _ (by omega)
      have hcnt := countUnmarked_replaceUnmarked_sorted (dtkMark y)
        (countUnmarked (dtkMark y) true) (countUnmarked (dtkMark y) false) (by omega)
      rw [hinv]
      dsimp only [bcsPhiList]
      rw [hdtk, hcnt.1, hcnt.2]
      simp only [hle, ↓reduceIte]
      have hlen1 : (List.replicate (countUnmarked (dtkMark y) true) false ++
          List.replicate (countUnmarked (dtkMark y) false) true).length = unmarkedCount (dtkMark y) := by
        simp; omega
      have hlen2 : (List.replicate (countUnmarked (dtkMark y) false) false ++
          List.replicate (countUnmarked (dtkMark y) true) true).length = unmarkedCount (dtkMark y) := by
        simp [hab']
      rw [replaceUnmarked_replaceUnmarked (dtkMark y) _ _ hlen1 hlen2,
        ← unmarkedBits_dtkMark_eq y, replaceUnmarked_unmarkedBits, markedBits_dtkMark]
      exact hz_eq.symm
  | false =>
      have hgt : ¬ (countUnmarked (dtkMark y) true ≤ countUnmarked (dtkMark y) false) := by
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hy_wt; omega
      have hinv : bcsPhiInvList z = y := by
        conv_lhs => rw [hz_eq]
        dsimp only [bcsPhiInvList]
        simp [y]
      rw [hinv]
      dsimp only [bcsPhiList]
      simp [hgt, hz_eq]

/-- `bcsPhiFin n hn : (Fin n → Bool) → HammingBallFin n` lifts `bcsPhiList` for even `n`. -/
def bcsPhiFin (n : Nat) (hn : Even n) (x : Fin n → Bool) : HammingBallFin n :=
  let out := bcsPhiList (List.ofFn x)
  have hout : out.length = n + 1 := by simp [out]
  ⟨fun i => out[i.1]'(by omega), by
    have hin := bcsPhiList_inHammingBall hn (List.length_ofFn (f := x))
    have hof : List.ofFn (fun i : Fin (n + 1) => out[i.1]'(by omega)) = out := by
      apply List.ext_getElem (by simp [hout])
      intro k hk1 hk2
      rw [List.getElem_ofFn]
    rw [← hammingWeight_ofFn, hof]
    exact hin.2⟩

/-- Length of `bcsPhiInvList z` for nonempty `z` is `z.length - 1`. -/
@[simp] theorem bcsPhiInvList_length (z : List Bool) (hne : z ≠ []) :
    (bcsPhiInvList z).length = z.length - 1 := by
  dsimp only [bcsPhiInvList]
  simp only [hne, ↓reduceDIte]
  split_ifs <;> simp [markedBits, dtkMark_length, List.length_dropLast]

/-- `bcsPhiInvFin n : HammingBallFin n → (Fin n → Bool)` lifts `bcsPhiInvList`. -/
def bcsPhiInvFin (n : Nat) (z : HammingBallFin n) : Fin n → Bool :=
  let out := bcsPhiInvList (List.ofFn z.1)
  have hout : out.length = n := by
    have hne : List.ofFn z.1 ≠ [] := by intro h; have := congrArg List.length h; simp at this
    simp [out]
  fun i => out[i.1]'(by omega)

/-- Branch lemma: `bcsPhiList x` when `countUnmarked (dtkMark x) true ≤ countUnmarked (dtkMark x) false`. -/
theorem bcsPhiList_of_le (x : List Bool)
    (h : countUnmarked (dtkMark x) true ≤ countUnmarked (dtkMark x) false) :
    bcsPhiList x =
      markedBits (replaceUnmarked (dtkMark x)
        (List.replicate (countUnmarked (dtkMark x) true) false ++
          List.replicate (countUnmarked (dtkMark x) false) true)) ++ [true] := by
  dsimp only [bcsPhiList]; split_ifs; rfl

/-- Branch lemma: `bcsPhiList x` when `¬ (countUnmarked (dtkMark x) true ≤ countUnmarked (dtkMark x) false)`. -/
theorem bcsPhiList_of_gt (x : List Bool)
    (h : ¬ (countUnmarked (dtkMark x) true ≤ countUnmarked (dtkMark x) false)) :
    bcsPhiList x = x ++ [false] := by
  dsimp only [bcsPhiList]; split_ifs; rfl

/-- Tail slice merging lemma: `(u.drop m).take r ++ u.drop (m + r) = u.drop m`. -/
theorem drop_take_append_drop {α : Type} (u : List α) (m r : Nat) :
    (u.drop m).take r ++ u.drop (m + r) = u.drop m := by
  have hdd : u.drop (m + r) = (u.drop m).drop r := by rw [List.drop_drop, Nat.add_comm]
  rw [hdd, List.take_append_drop]

/-- Helper (`b < c`): `hammingDist (bcsPhiList _) (bcsPhiList _) ≤ 3` when both stay flipped (`d ≤ a + r`). -/
theorem bcsPhi_adj_lt_tt (a b r d : Nat) (_hd : d ≤ a + r) :
    let u₀ := List.replicate d false ++ List.replicate (a + (r + 2)) true
    let u₁ := List.replicate d false ++ List.replicate (a + r) true
    hammingDist
      ((u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
        (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2))) ++ [true])
      ((u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
        (u₁.drop a).take r ++ u₁.drop (a + r)) ++ [true]) ≤ 3 := by
  intro u₀ u₁
  rw [List.append_assoc _ ((u₀.drop (a + 2)).take r), show a + (r + 2) = (a + 2) + r by omega,
    drop_take_append_drop u₀ (a + 2) r,
    List.append_assoc _ ((u₁.drop a).take r), drop_take_append_drop u₁ a r]
  have hu0_len : u₀.length = a + r + 2 + d := by simp [u₀]; omega
  have hu1_len : u₁.length = a + r + d := by simp [u₁]; omega
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [show hammingDist [true] [true] = 0 by rfl, Nat.add_zero]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  have hda : hammingDist (u₀.take a) (u₁.take a) = 0 := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_take_diff d (a + (r + 2)) d (a + r) a
      (by omega) (by omega)]; simp
  have hd_tail : hammingDist (u₀.drop (a + 2)) (u₁.drop a) = (d - a) - (d - (a + 2)) := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_drop_diff d (a + (r + 2)) d (a + r) (a + 2) a
      (by omega)]
    split_ifs <;> omega
  have hmid : hammingDist ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2)
      (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ≤
      1 + (if d ≤ a then 1 else 0) + (if d ≤ a + 1 then 1 else 0) := by
    dsimp [u₀]; rw [replicate_drop_take_two d (a + (r + 2)) a (by omega)]
    simpa only [decide_eq_true_eq] using hammingDist_gadget_lt b (decide (d ≤ a)) (decide (d ≤ a + 1))
  rw [hda, hd_tail, Nat.zero_add]
  rcases Nat.lt_or_ge a d with hgt | hda_le
  · have hno : ¬ (d ≤ a) := by omega
    by_cases hda1 : d ≤ a + 1
    · have hm' : 1 + (if d ≤ a then 1 else 0) + (if d ≤ a + 1 then 1 else 0) ≤ 2 := by
        split_ifs; omega
      omega
    · have hm' : 1 + (if d ≤ a then 1 else 0) + (if d ≤ a + 1 then 1 else 0) ≤ 1 := by
        split_ifs; omega
      omega
  · have hm' : 1 + (if d ≤ a then 1 else 0) + (if d ≤ a + 1 then 1 else 0) ≤ 3 := by
      split_ifs <;> omega
    omega

/-- Helper (`b < c`): `hammingDist ≤ 3` at crossover `a + r + 1 ≤ d ≤ a + (r + 2)`. -/
theorem bcsPhi_adj_lt_tf (a b r d : Nat) (hlo : a + r + 1 ≤ d) (hhi : d ≤ a + (r + 2)) :
    let u₀ := List.replicate d false ++ List.replicate (a + (r + 2)) true
    let u₁ := List.replicate (a + r) false ++ List.replicate d true
    hammingDist
      ((u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
        (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2))) ++ [true])
      ((u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
        (u₁.drop a).take r ++ u₁.drop (a + r)) ++ [false]) ≤ 3 := by
  intro u₀ u₁
  rw [List.append_assoc _ ((u₀.drop (a + 2)).take r), show a + (r + 2) = (a + 2) + r by omega,
    drop_take_append_drop u₀ (a + 2) r,
    List.append_assoc _ ((u₁.drop a).take r), drop_take_append_drop u₁ a r]
  have hu0_len : u₀.length = d + (a + r + 2) := by simp [u₀]; omega
  have hu1_len : u₁.length = a + r + d := by simp [u₁]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [show hammingDist [true] [false] = 1 by rfl]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  have hda : hammingDist (u₀.take a) (u₁.take a) = 0 := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_take_diff d (a + (r + 2)) (a + r) d a (by omega) (by omega)]
    simp [Nat.min_eq_right (by omega : a ≤ d)]
  have hmid : hammingDist ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2)
      (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ≤
      1 + (if d ≤ a then 1 else 0) + (if d ≤ a + 1 then 1 else 0) := by
    dsimp [u₀]; rw [replicate_drop_take_two d (a + (r + 2)) a (by omega)]
    simpa only [decide_eq_true_eq] using hammingDist_gadget_lt b (decide (d ≤ a)) (decide (d ≤ a + 1))
  have hd_tail : hammingDist (u₀.drop (a + 2)) (u₁.drop a) ≤ if d ≤ a + 1 then 0 else 1 := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_drop_diff d (a + (r + 2)) (a + r) d (a + 2) a (by omega)]
    split_ifs <;> omega
  rw [hda, Nat.zero_add]
  by_cases hda1 : d ≤ a + 1
  · have hb' : 1 + (if d ≤ a then 1 else 0) + (if d ≤ a + 1 then 1 else 0) ≤ 2 := by
      split_ifs <;> omega
    have ht' : (if d ≤ a + 1 then 0 else 1) = 0 := by simp [hda1]
    omega
  · have hb' : 1 + (if d ≤ a then 1 else 0) + (if d ≤ a + 1 then 1 else 0) = 1 := by
      split_ifs <;> omega
    have ht' : (if d ≤ a + 1 then 0 else 1) = 1 := by simp [hda1]
    omega

/-- Helper (`b = c`): `hammingDist ≤ 3` when both flip (`1 + d ≤ a`). -/
theorem bcsPhi_adj_eq_tt (a b d : Nat) (hd : 1 + d ≤ a) :
    let u₀ := List.replicate d false ++ List.replicate (a + 1) true
    let u₁ := List.replicate (1 + d) false ++ List.replicate a true
    hammingDist
      ((u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
        u₀.drop (a + 1)) ++ [true])
      ((u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
        u₁.drop (a + 1)) ++ [true]) ≤ 3 := by
  intro u₀ u₁
  have hu0_len : u₀.length = d + (a + 1) := by simp [u₀]
  have hu1_len : u₁.length = 1 + d + a := by simp [u₁]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [show hammingDist [true] [true] = 0 by rfl, Nat.add_zero]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  have hda : hammingDist (u₀.take a) (u₁.take a) = 1 := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_take_diff d (a + 1) (1 + d) a a (by omega) (by omega)]
    simp [Nat.min_eq_left (by omega : d ≤ a), Nat.min_eq_left hd]
  have hu0_1 : (u₀.drop a).take 1 = [true] := by
    dsimp [u₀]; rw [replicate_drop_take_one d (a + 1) a (by omega)]
    simp [decide_eq_true (by omega : d ≤ a)]
  have hu1_1 : (u₁.drop a).take 1 = [true] := by
    dsimp [u₁]; rw [replicate_drop_take_one (1 + d) a a (by omega)]
    simp [decide_eq_true (by omega : 1 + d ≤ a)]
  have hdd : hammingDist (u₀.drop (a + 1)) (u₁.drop (a + 1)) = 0 := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_drop_diff d (a + 1) (1 + d) a (a + 1) (a + 1) (by omega)]
    have h0 : d - (a + 1) = 0 := by omega
    have h1 : 1 + d - (a + 1) = 0 := by omega
    simp [h0, h1]
  have hmid := (hammingDist_gadget_eq b true true).trans
    (by decide : (if true = true then 0 else 1) + 1 + (if true = true then 1 else 0) ≤ 2)
  rw [hda, hu0_1, hu1_1, hdd]
  omega

/-- Helper (`b = c`): `hammingDist ≤ 3` at crossover `a ≤ d ≤ a + 1`. -/
theorem bcsPhi_adj_eq_tf (a b d : Nat) (hlo : a ≤ d) (hhi : d ≤ a + 1) :
    let u₀ := List.replicate d false ++ List.replicate (a + 1) true
    let u₁ := List.replicate a false ++ List.replicate (1 + d) true
    hammingDist
      ((u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
        u₀.drop (a + 1)) ++ [true])
      ((u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
        u₁.drop (a + 1)) ++ [false]) ≤ 3 := by
  intro u₀ u₁
  have hu0_len : u₀.length = d + (a + 1) := by simp [u₀]
  have hu1_len : u₁.length = a + (1 + d) := by simp [u₁]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [show hammingDist [true] [false] = 1 by rfl]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  rw [hammingDist_append (by simp [hu0_len, hu1_len]; omega)]
  have hda : hammingDist (u₀.take a) (u₁.take a) = 0 := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_take_diff d (a + 1) a (1 + d) a (by omega) (by omega)]
    simp [Nat.min_eq_right hlo]
  have hu1_1 : (u₁.drop a).take 1 = [true] := by
    dsimp [u₁]; rw [replicate_drop_take_one a (1 + d) a (by omega)]; simp
  have hdd : hammingDist (u₀.drop (a + 1)) (u₁.drop (a + 1)) = 0 := by
    dsimp [u₀, u₁]; rw [hammingDist_zero_one_drop_diff d (a + 1) a (1 + d) (a + 1) (a + 1) (by omega)]
    have h0 : d - (a + 1) = 0 := by omega
    have h1 : a - (a + 1) = 0 := by omega
    simp [h0, h1]
  have hu0_1 : (u₀.drop a).take 1 = [decide (d ≤ a)] := by
    dsimp [u₀]; rw [replicate_drop_take_one d (a + 1) a (by omega)]
  have hmid := hammingDist_gadget_eq b (decide (d ≤ a)) true
  rw [hda, hu1_1, hdd, hu0_1]
  by_cases hda_eq : d ≤ a
  · have hd_t : decide (d ≤ a) = true := decide_eq_true hda_eq
    rw [hd_t] at hmid ⊢
    have h2 := hmid.trans
      (by decide : (if true = true then 0 else 1) + 1 + (if true = true then 1 else 0) ≤ 2)
    omega
  · have hd_f : decide (d ≤ a) = false := decide_eq_false hda_eq
    rw [hd_f] at hmid ⊢
    have h1 := hmid.trans
      (by decide : (if true = true then 0 else 1) + 1 + (if false = true then 1 else 0) ≤ 1)
    omega

/-- Core `c < b` distance computation for `bcsPhiList` when `r + d ≤ a`. -/
theorem bcsPhi_adj_gt_core (a c r d P₀ Q₀ P₁ Q₁ : Nat)
    (hP0 : P₀ ≤ a) (hP1 : P₁ ≤ a) (hQ0 : P₀ + Q₀ = a + (r + d)) (hQ1 : P₁ + Q₁ = a + (r + 2 + d)) :
    let u₀ := List.replicate P₀ false ++ List.replicate Q₀ true
    let u₁ := List.replicate P₁ false ++ List.replicate Q₁ true
    hammingDist
      (u₀.take a ++ (u₀.drop a).take r ++
        (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ u₀.drop (a + r))
      (u₁.take a ++ (u₁.drop a).take r ++
        ((u₁.drop (a + r)).take 2 ++ (List.replicate c true ++ List.replicate c false)) ++
        u₁.drop (a + r + 2)) =
      (if P₀ ≤ P₁ then P₁ - P₀ else P₀ - P₁) + 1 := by
  intro u₀ u₁
  have hlen0 : u₀.length = a + (r + d) := by simp [u₀, hQ0]
  have hlen1 : u₁.length = a + (r + 2 + d) := by simp [u₁, hQ1]
  have hr0 : (u₀.drop a).take r = List.replicate r true := by
    dsimp [u₀]; rw [replicate_drop_zero_one, replicate_take_zero_one]
    rw [show P₀ - a = 0 by omega, show Q₀ - (a - P₀) = r + d by omega]
    have hm : min 0 r = 0 := Nat.zero_min r
    rw [hm, Nat.sub_zero, Nat.min_eq_right (Nat.le_add_right r d)]; rfl
  have hd0 : u₀.drop (a + r) = List.replicate d true := by
    dsimp [u₀]; rw [replicate_drop_zero_one]
    rw [show P₀ - (a + r) = 0 by omega, show Q₀ - (a + r - P₀) = d by omega]; rfl
  have hr1 : (u₁.drop a).take r = List.replicate r true := by
    dsimp [u₁]; rw [replicate_drop_zero_one, replicate_take_zero_one]
    rw [show P₁ - a = 0 by omega, show Q₁ - (a - P₁) = r + 2 + d by omega]
    have hm : min 0 r = 0 := Nat.zero_min r
    rw [hm, Nat.sub_zero, Nat.min_eq_right (by omega : r ≤ r + 2 + d)]; rfl
  have h2 : (u₁.drop (a + r)).take 2 = [true, true] := by
    dsimp [u₁]; rw [replicate_drop_take_two P₁ Q₁ (a + r) (by omega)]
    simp [decide_eq_true (by omega : P₁ ≤ a + r), decide_eq_true (by omega : P₁ ≤ a + r + 1)]
  have hd1 : u₁.drop (a + r + 2) = List.replicate d true := by
    dsimp [u₁]; rw [replicate_drop_zero_one]
    rw [show P₁ - (a + r + 2) = 0 by omega, show Q₁ - (a + r + 2 - P₁) = d by omega]; rfl
  rw [hr0, hd0, hr1, h2, hd1]
  rw [hammingDist_append (by simp [hlen0, hlen1]; omega)]
  rw [hammingDist_append (by simp [hlen0, hlen1])]
  rw [hammingDist_append (by simp [hlen0, hlen1])]
  rw [hammingDist_self, hammingDist_self, Nat.add_zero, Nat.add_zero, hammingDist_gadget_gt_ones c]
  dsimp [u₀, u₁]; rw [hammingDist_zero_one_take_diff P₀ Q₀ P₁ Q₁ a (by omega) (by omega)]
  simp [Nat.min_eq_left hP0, Nat.min_eq_left hP1]

/-- Exact single-bit Hamming distance between adjacent `pivotWord` inputs. -/
theorem hammingDist_pivotWord_adj (a b c d : Nat) :
    hammingDist (pivotWord a b false c d) (pivotWord a b true c d) = 1 := by
  dsimp [pivotWord]
  rw [hammingDist_append (by simp), hammingDist_self, Nat.add_zero]
  rw [hammingDist_append (by simp), hammingDist_self, Nat.add_zero]
  rw [hammingDist_append (by simp), hammingDist_self, Nat.zero_add]; rfl

/-- **Theorem 2 single-flip bound on reduced pivot words:**
`hammingDist (bcsPhiList (pivotWord a b false c d)) (bcsPhiList (pivotWord a b true c d)) ≤ 3`. -/
theorem bcsPhiList_pivotWord_adj_le_three (a b c d : Nat) :
    hammingDist (bcsPhiList (pivotWord a b false c d))
                (bcsPhiList (pivotWord a b true c d)) ≤ 3 := by
  rcases Nat.lt_trichotomy b c with hbc | rfl | hcb
  · let r := c - b - 1; have hc_eq : c = b + 1 + r := by omega
    rw [hc_eq]
    obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_lt a b r d
    have hcu0 := countUnmarked_zbzo a b (r + 2) d; have hcu1 := countUnmarked_zbzo a (b + 1) r d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    rcases Nat.lt_or_ge (a + r) d with hgt1 | hd1
    · by_cases hd0 : d ≤ a + (r + 2)
      · have hgt1' : ¬ (d ≤ a + r) := by omega
        let u₀ := List.replicate d false ++ List.replicate (a + (r + 2)) true
        let u₁ := List.replicate (a + r) false ++ List.replicate d true
        have hb0 : bcsPhiList (pivotWord a b false (b + 1 + r) d) =
            (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
              (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2))) ++ [true] := by
          rw [bcsPhiList_of_le _ (by rw [hcu0.1, hcu0.2]; exact hd0), hcu0.1, hcu0.2, hdtk0]
          rw [markedBits_replaceUnmarked_zbzo a b (r + 2) d u₀ (by simp [u₀]; omega)]
          rw [show (u₀.drop a).take (r + 2) = (u₀.drop a).take 2 ++ (u₀.drop (a + 2)).take r by
            rw [Nat.add_comm r 2, List.take_add, List.drop_drop]]
          simp only [List.append_assoc]
        have hx1 : pivotWord a b true (b + 1 + r) d =
            u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
              (u₁.drop a).take r ++ u₁.drop (a + r) := by
          have hs := congrArg markedBits
            (replaceUnmarked_unmarkedBits (dtkMark (pivotWord a b true (b + 1 + r) d)))
          rw [markedBits_dtkMark] at hs
          rw [← hs, unmarkedBits_dtkMark_eq, hcu1.1, hcu1.2, hdtk1]
          exact markedBits_replaceUnmarked_zbzo a (b + 1) r d u₁ (by simp [u₁])
        have hb1 : bcsPhiList (pivotWord a b true (b + 1 + r) d) =
            (u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
              (u₁.drop a).take r ++ u₁.drop (a + r)) ++ [false] := by
          rw [bcsPhiList_of_gt _ (by rw [hcu1.1, hcu1.2]; exact hgt1'), hx1]
        rw [hb0, hb1]; exact bcsPhi_adj_lt_tf a b r d hgt1 hd0
      · have hgt1' : ¬ (d ≤ a + r) := by omega
        rw [bcsPhiList_of_gt _ (by rw [hcu0.1, hcu0.2]; exact hd0),
          bcsPhiList_of_gt _ (by rw [hcu1.1, hcu1.2]; exact hgt1'),
          hammingDist_append (by simp), show hammingDist [false] [false] = 0 by rfl,
          Nat.add_zero, hammingDist_pivotWord_adj]; decide
    · have hd0 : d ≤ a + (r + 2) := by omega
      let u₀ := List.replicate d false ++ List.replicate (a + (r + 2)) true
      let u₁ := List.replicate d false ++ List.replicate (a + r) true
      have hb0 : bcsPhiList (pivotWord a b false (b + 1 + r) d) =
          (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 2) ++
            (u₀.drop (a + 2)).take r ++ u₀.drop (a + (r + 2))) ++ [true] := by
        rw [bcsPhiList_of_le _ (by rw [hcu0.1, hcu0.2]; exact hd0), hcu0.1, hcu0.2, hdtk0]
        rw [markedBits_replaceUnmarked_zbzo a b (r + 2) d u₀ (by simp [u₀]; omega)]
        rw [show (u₀.drop a).take (r + 2) = (u₀.drop a).take 2 ++ (u₀.drop (a + 2)).take r by
          rw [Nat.add_comm r 2, List.take_add, List.drop_drop]]
        simp only [List.append_assoc]
      have hb1 : bcsPhiList (pivotWord a b true (b + 1 + r) d) =
          (u₁.take a ++ (List.replicate (b + 1) true ++ List.replicate (b + 1) false) ++
            (u₁.drop a).take r ++ u₁.drop (a + r)) ++ [true] := by
        rw [bcsPhiList_of_le _ (by rw [hcu1.1, hcu1.2]; exact hd1), hcu1.1, hcu1.2, hdtk1]
        exact congrArg (· ++ [true]) (markedBits_replaceUnmarked_zbzo a (b + 1) r d u₁ (by simp [u₁]; omega))
      rw [hb0, hb1]; exact bcsPhi_adj_lt_tt a b r d hd1
  · obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_eq a b d
    have hcu0 := countUnmarked_zbzo a b 1 d; have hcu1 := countUnmarked_zobo a 1 b d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    by_cases hd1 : 1 + d ≤ a
    · have hd0 : d ≤ a + 1 := by omega
      let u₀ := List.replicate d false ++ List.replicate (a + 1) true
      let u₁ := List.replicate (1 + d) false ++ List.replicate a true
      have hb0 : bcsPhiList (pivotWord a b false b d) =
          (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
            u₀.drop (a + 1)) ++ [true] := by
        rw [bcsPhiList_of_le _ (by rw [hcu0.1, hcu0.2]; exact hd0), hcu0.1, hcu0.2, hdtk0]
        rw [markedBits_replaceUnmarked_zbzo a b 1 d u₀ (by simp [u₀]; omega)]; simp only [List.append_assoc]
      have hb1 : bcsPhiList (pivotWord a b true b d) =
          (u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
            u₁.drop (a + 1)) ++ [true] := by
        rw [bcsPhiList_of_le _ (by rw [hcu1.1, hcu1.2]; exact hd1), hcu1.1, hcu1.2, hdtk1]
        rw [markedBits_replaceUnmarked_zobo a 1 b d u₁ (by simp [u₁]; omega)]; simp only [List.append_assoc]
      rw [hb0, hb1]; exact bcsPhi_adj_eq_tt a b d hd1
    · by_cases hd0 : d ≤ a + 1
      · let u₀ := List.replicate d false ++ List.replicate (a + 1) true
        let u₁ := List.replicate a false ++ List.replicate (1 + d) true
        have hb0 : bcsPhiList (pivotWord a b false b d) =
            (u₀.take a ++ ((List.replicate b true ++ List.replicate b false) ++ (u₀.drop a).take 1) ++
              u₀.drop (a + 1)) ++ [true] := by
          rw [bcsPhiList_of_le _ (by rw [hcu0.1, hcu0.2]; exact hd0), hcu0.1, hcu0.2, hdtk0]
          rw [markedBits_replaceUnmarked_zbzo a b 1 d u₀ (by simp [u₀]; omega)]; simp only [List.append_assoc]
        have hx1 : pivotWord a b true b d =
            u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
              u₁.drop (a + 1) := by
          have hs := congrArg markedBits (replaceUnmarked_unmarkedBits (dtkMark (pivotWord a b true b d)))
          rw [markedBits_dtkMark] at hs
          rw [← hs, unmarkedBits_dtkMark_eq, hcu1.1, hcu1.2, hdtk1]
          rw [markedBits_replaceUnmarked_zobo a 1 b d u₁ (by simp [u₁]; omega)]
          simp only [List.append_assoc]
        have hb1 : bcsPhiList (pivotWord a b true b d) =
            (u₁.take a ++ ((u₁.drop a).take 1 ++ (List.replicate b true ++ List.replicate b false)) ++
              u₁.drop (a + 1)) ++ [false] := by
          rw [bcsPhiList_of_gt _ (by rw [hcu1.1, hcu1.2]; exact hd1), hx1]
        rw [hb0, hb1]; exact bcsPhi_adj_eq_tf a b d (by omega) hd0
      · rw [bcsPhiList_of_gt _ (by rw [hcu0.1, hcu0.2]; exact hd0),
          bcsPhiList_of_gt _ (by rw [hcu1.1, hcu1.2]; exact hd1),
          hammingDist_append (by simp), show hammingDist [false] [false] = 0 by rfl,
          Nat.add_zero, hammingDist_pivotWord_adj]; decide
  · let r := b - c - 1; have hb_eq : b = c + 1 + r := by omega
    rw [hb_eq]
    obtain ⟨hdtk0, hdtk1⟩ := pivotWord_dtkMark_gt a c r d
    have hcu0 := countUnmarked_zobo a r (c + 1) d; have hcu1 := countUnmarked_zobo a (r + 2) c d
    rw [← hdtk0] at hcu0; rw [← hdtk1] at hcu1
    by_cases hd1 : r + 2 + d ≤ a
    · have hd0 : r + d ≤ a := by omega
      let u₀ := List.replicate (r + d) false ++ List.replicate a true
      let u₁ := List.replicate (r + 2 + d) false ++ List.replicate a true
      have hb0 : bcsPhiList (pivotWord a (c + 1 + r) false c d) =
          (u₀.take a ++ (u₀.drop a).take r ++
            (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ u₀.drop (a + r)) ++ [true] := by
        rw [bcsPhiList_of_le _ (by rw [hcu0.1, hcu0.2]; exact hd0), hcu0.1, hcu0.2, hdtk0]
        exact congrArg (· ++ [true]) (markedBits_replaceUnmarked_zobo a r (c + 1) d u₀ (by simp [u₀]; omega))
      have hb1 : bcsPhiList (pivotWord a (c + 1 + r) true c d) =
          (u₁.take a ++ (u₁.drop a).take r ++
            ((u₁.drop (a + r)).take 2 ++ (List.replicate c true ++ List.replicate c false)) ++
            u₁.drop (a + r + 2)) ++ [true] := by
        rw [bcsPhiList_of_le _ (by rw [hcu1.1, hcu1.2]; exact hd1), hcu1.1, hcu1.2, hdtk1]
        rw [markedBits_replaceUnmarked_zobo a (r + 2) c d u₁ (by simp [u₁]; omega)]
        rw [show (u₁.drop a).take (r + 2) = (u₁.drop a).take r ++ (u₁.drop (a + r)).take 2 by
          rw [List.take_add, List.drop_drop]]
        rw [show a + (r + 2) = a + r + 2 by omega]; simp only [List.append_assoc]
      rw [hb0, hb1, hammingDist_append (by simp [u₀, u₁]; omega),
        show hammingDist [true] [true] = 0 by rfl, Nat.add_zero,
        bcsPhi_adj_gt_core a c r d (r + d) a (r + 2 + d) a hd0 hd1 (by omega) (by omega)]
      split_ifs <;> omega
    · by_cases hd0 : r + d ≤ a
      · let u₀ := List.replicate (r + d) false ++ List.replicate a true
        let u₁ := List.replicate a false ++ List.replicate (r + 2 + d) true
        have hb0 : bcsPhiList (pivotWord a (c + 1 + r) false c d) =
            (u₀.take a ++ (u₀.drop a).take r ++
              (List.replicate (c + 1) true ++ List.replicate (c + 1) false) ++ u₀.drop (a + r)) ++ [true] := by
          rw [bcsPhiList_of_le _ (by rw [hcu0.1, hcu0.2]; exact hd0), hcu0.1, hcu0.2, hdtk0]
          exact congrArg (· ++ [true]) (markedBits_replaceUnmarked_zobo a r (c + 1) d u₀ (by simp [u₀]; omega))
        have hx1 : pivotWord a (c + 1 + r) true c d =
            u₁.take a ++ (u₁.drop a).take r ++
              ((u₁.drop (a + r)).take 2 ++ (List.replicate c true ++ List.replicate c false)) ++
              u₁.drop (a + r + 2) := by
          have hs := congrArg markedBits
            (replaceUnmarked_unmarkedBits (dtkMark (pivotWord a (c + 1 + r) true c d)))
          rw [markedBits_dtkMark] at hs
          rw [← hs, unmarkedBits_dtkMark_eq, hcu1.1, hcu1.2, hdtk1]
          rw [markedBits_replaceUnmarked_zobo a (r + 2) c d u₁ (by simp [u₁]; omega)]
          rw [show (u₁.drop a).take (r + 2) = (u₁.drop a).take r ++ (u₁.drop (a + r)).take 2 by
            rw [List.take_add, List.drop_drop]]
          rw [show a + (r + 2) = a + r + 2 by omega]; simp only [List.append_assoc]
        have hb1 : bcsPhiList (pivotWord a (c + 1 + r) true c d) =
            (u₁.take a ++ (u₁.drop a).take r ++
              ((u₁.drop (a + r)).take 2 ++ (List.replicate c true ++ List.replicate c false)) ++
              u₁.drop (a + r + 2)) ++ [false] := by
          rw [bcsPhiList_of_gt _ (by rw [hcu1.1, hcu1.2]; exact hd1), hx1]
        rw [hb0, hb1, hammingDist_append (by simp [u₀, u₁]; omega), show hammingDist [true] [false] = 1 by rfl,
          bcsPhi_adj_gt_core a c r d (r + d) a a (r + 2 + d) hd0 (le_refl a) (by omega) (by omega)]
        split_ifs; omega
      · rw [bcsPhiList_of_gt _ (by rw [hcu0.1, hcu0.2]; exact hd0),
          bcsPhiList_of_gt _ (by rw [hcu1.1, hcu1.2]; exact hd1),
          hammingDist_append (by simp), show hammingDist [false] [false] = 0 by rfl,
          Nat.add_zero, hammingDist_pivotWord_adj]; decide

/-- Flipping any single coordinate preserves `hammingDist ≤ 3` under `bcsPhiList`. -/
theorem claim_bcsPhi_adj_le_three (pref suff : List Bool) :
    hammingDist (bcsPhiList (pref ++ [false] ++ suff)) (bcsPhiList (pref ++ [true] ++ suff)) ≤ 3 := by
  rw [bcsPhi_dist_partial_reduction]
  exact bcsPhiList_pivotWord_adj_le_three _ _ _ _

/-- **Global `3`-Lipschitz bound for `bcsPhiList`:**
`hammingDist (bcsPhiList x) (bcsPhiList x') ≤ 3 * hammingDist x x'`. -/
theorem theorem2_bcsPhi_lipschitz (x x' : List Bool) (hlen : x.length = x'.length) :
    hammingDist (bcsPhiList x) (bcsPhiList x') ≤ 3 * hammingDist x x' :=
  lipschitz_of_single_flip bcsPhiList 3 claim_bcsPhi_adj_le_three x x' hlen

/-- **Theorem 2 (Strictly Scoped: Bijection & `maxStretch(φ) ≤ 3`):**
For every even `n : Nat`, `bcsPhiFin n hn : (Fin n → Bool) → HammingBallFin n` is a bijection
satisfying `hammingDistFin (φ x) (φ x') ≤ 3 * hammingDistFin x x'`. -/
theorem theorem2_bcsPhi_bijective {n : Nat} (hn : Even n) :
    Function.Bijective (bcsPhiFin n hn) ∧
    (∀ x x' : Fin n → Bool,
      hammingDistFin (bcsPhiFin n hn x).1 (bcsPhiFin n hn x').1 ≤ 3 * hammingDistFin x x') := by
  have hphi_ofFn : ∀ x : Fin n → Bool, List.ofFn (bcsPhiFin n hn x).1 = bcsPhiList (List.ofFn x) := by
    intro x; apply List.ext_getElem (by simp); intro k hk1 hk2; rw [List.getElem_ofFn]; rfl
  refine ⟨⟨fun x₁ x₂ hx => ?_, fun z => ?_⟩, fun x x' => ?_⟩
  · have hlist : bcsPhiList (List.ofFn x₁) = bcsPhiList (List.ofFn x₂) := by
      have h1 := congrArg (fun w : HammingBallFin n => List.ofFn w.1) hx
      rw [hphi_ofFn, hphi_ofFn] at h1; exact h1
    have hinv := congrArg bcsPhiInvList hlist
    rw [bcsPhiInv_phi, bcsPhiInv_phi] at hinv
    funext i
    have hg := congrArg (fun l : List Bool => l[i.1]?) hinv
    have h1 : i.1 < (List.ofFn x₁).length := by simp [i.2]
    have h2 : i.1 < (List.ofFn x₂).length := by simp [i.2]
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      List.getElem_ofFn, List.getElem_ofFn] at hg
    exact Option.some.inj hg
  · refine ⟨bcsPhiInvFin n z, ?_⟩
    apply Subtype.ext; funext i
    have hin : inHammingBall n (List.ofFn z.1) := by
      refine ⟨by simp, ?_⟩; rw [hammingWeight_ofFn]; exact z.2
    have hof : List.ofFn (bcsPhiInvFin n z) = bcsPhiInvList (List.ofFn z.1) := by
      apply List.ext_getElem (by simp [bcsPhiInvFin])
      intro k hk1 hk2; rw [List.getElem_ofFn]; rfl
    have hphi := bcsPhi_phiInv hn hin
    have hfull := congrArg (fun l : List Bool => l[i.1]?)
      ((hphi_ofFn _).trans ((congrArg bcsPhiList hof).trans hphi))
    have h1 : i.1 < (List.ofFn (bcsPhiFin n hn (bcsPhiInvFin n z)).1).length := by simp [i.2]
    have h2 : i.1 < (List.ofFn z.1).length := by simp [i.2]
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      List.getElem_ofFn, List.getElem_ofFn] at hfull
    exact Option.some.inj hfull
  · rw [← hammingDist_ofFn, hphi_ofFn, hphi_ofFn, ← hammingDist_ofFn x x']
    exact theorem2_bcsPhi_lipschitz (List.ofFn x) (List.ofFn x') (by simp)

/-- Tightness witness for `Theorem 2` (`maxStretch(φ) = 3`): at `n = 4`, `[false, false, false, true]`
and `[true, false, false, true]` have distance `1` and `bcsPhiList`-distance `3`. -/
theorem theorem2_bcsPhi_maxStretch_witness_n4 :
    let x := [false, false, false, true]
    let x' := [true, false, false, true]
    hammingDist x x' = 1 ∧ hammingDist (bcsPhiList x) (bcsPhiList x') = 3 := by
  decide

/-- Counterexample showing `φ⁻¹` is NOT `5`-Lipschitz (`maxStretch(φ⁻¹) ≥ n` on `B_n`):
at `n = 6`, adjacent words `z = [true, true, true, true, true, true, false]` and
`z' = [true, true, true, true, true, true, true]` in `B_6` map to distance `6`. -/
theorem theorem2_bcsPhiInv_counterexample_n6 :
    let z := [true, true, true, true, true, true, false]
    let z' := [true, true, true, true, true, true, true]
    inHammingBall 6 z ∧ inHammingBall 6 z' ∧
      hammingDist z z' = 1 ∧ hammingDist (bcsPhiInvList z) (bcsPhiInvList z') = 6 := by
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩

end PNP.BCS13BiLipschitzCubeBallTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP17DepthTwoRandomizedBoundsCore

/-!
# KP17 Depth-2 Tight Lower Bound, Odd-`n` Standard-Gate Obstruction, and Depth-3 Upper Bound

This module formalizes **Section 4.1 (`Theorem 10`, `Lemma 11`, `Theorem 12`)** of Alexander S.
Kulikov and Vladimir V. Podolskii, *"Computing Majority by Constant Depth Majority Circuits with
Low Fan-in Gates"* (*34th STACS*, 2017, LIPIcs Vol. 66, pp. 49:1–49:14,
`doi:10.4230/LIPIcs.STACS.2017.49`; full proofs in ECCC `TR16-158`; *TOCS* 2019,
`doi:10.1007/s00224-018-9900-3`):

1. **Tight `Ω(n^{2/3})` Randomized Depth-2 Lower Bound (`Section 1`, `Theorem 10`, `[KP17-E7]`):**
   - Inline Parseval + Cauchy–Schwarz proof (`monotone_totalInfluence_le`) of O'Donnell's monotone
     total-influence bound `I(f) ≤ √l` on `Assign l`, without any external Fourier dependency.
   - `theorem10_majDepth2_min_max_lb` & `theorem10_majDepth2_rand_lb`: Every deterministic
     `MajDepth2 n k` circuit with `k < (1 / 1000) * n^{2/3}` errs on more than `1 / 10` of
     `mintermFinset n ∪ maxtermFinset n`, and hence every randomized `MajDepth2 n k` circuit
     achieving worst-case error `≤ 1 / 10` satisfies `k ≥ (1 / 1000) * n^{2/3}`.
2. **Exact `k = n - 2` Standard-Majority Obstruction (`Section 2`, `Lemma 11`):**
   - `lemma11_odd_no_std_maj2`: For every odd `n = 2 * l + 1` (`1 ≤ l`), no `MajDepth2 n (n - 2)`
     circuit whose gates are all standard unweighted majorities over `n - 2` distinct variables
     computes `majN n` everywhere, proved via connected-component Euler excess `p(C) = |E_C| - |C|`
     and greedy BFS prefixes (`exists_zero_set_edges_lt`).
3. **Deterministic `O(n^{2/3})` Depth-3 Upper Bound (`Section 3`, `Theorem 12`, `[KP17-E1]`):**
   - `detDepth3Circuit`: Three-layer unweighted `MajDepth3 n k` construction (`k ≤ 8 * n^{2/3}` for
     all `1 ≤ n`) sorting `b ≈ n^{1/3}` padded blocks on Layer 1, evaluating `2 * b` column
     threshold windows `[Q_col - b + 1 .. Q_col + b]` (`[KP17-E1]`) on Layer 2, and taking an
     unweighted top majority on Layer 3, proving zero errors on all `2^n` inputs via monotonicity.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KP17DepthThreeRandomAndUBCore

open PNP.IK10MomentMethodChernoffCore
open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17HypergeometricBoundsCore
open PNP.KP17DepthTwoMajorityBoundsCore
open PNP.KP17DepthTwoRandomizedBoundsCore

/-! ## Section 1: Theorem 10 (Randomized `Ω(n^{2/3})` Depth-2 Majority Lower Bound) -/

section Theorem10

/-- Sign map `{false, true} → {-1, +1}` used in the Boolean Fourier proof of `[15, Thm 2.33]`. -/
private def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

private theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> simp [boolSign]

private theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

/-- Coordinate-`i` sensitivity set of a Boolean function `f : Assign l → Bool`. -/
def sensFinset {l : Nat} (f : Assign l → Bool) (i : Fin l) : Finset (Assign l) :=
  Finset.univ.filter fun x : Assign l => f x ≠ f (flipCoord x i)

private theorem card_sensFinset_eq_fourier {l : Nat} (f : Assign l → Bool)
    (hf : ∀ {x y : Assign l}, leAssign x y → f x = true → f y = true) (i : Fin l) :
    ((sensFinset f i).card : ℝ) = ∑ x : Assign l, boolSign (f x) * boolSign (x i) := by
  let g : Assign l → ℝ := fun x => boolSign (f x) * boolSign (x i)
  let e : Equiv.Perm (Assign l) :=
    { toFun := fun x => flipCoord x i
      invFun := fun x => flipCoord x i
      left_inv := fun x => flipCoord_flipCoord x i
      right_inv := fun x => flipCoord_flipCoord x i }
  have hflip_sum : ∑ x : Assign l, g (flipCoord x i) = ∑ x : Assign l, g x :=
    Equiv.sum_comp e g
  have hpair : ∑ x : Assign l, (g x + g (flipCoord x i)) = 2 * ∑ x : Assign l, g x := by
    rw [Finset.sum_add_distrib, hflip_sum, two_mul]
  have hpt : ∀ x : Assign l,
      g x + g (flipCoord x i) = if x ∈ sensFinset f i then (2 : ℝ) else 0 := by
    intro x
    have hfi : (flipCoord x i) i = !(x i) := flipCoord_self x i
    have hsign_i : boolSign ((flipCoord x i) i) = -boolSign (x i) := by
      rw [hfi, boolSign_not]
    have hexp : g x + g (flipCoord x i) =
        (boolSign (f x) - boolSign (f (flipCoord x i))) * boolSign (x i) := by
      dsimp only [g]
      rw [hsign_i]
      ring
    rw [hexp]
    by_cases hxi : x i = true
    · have hle : leAssign (flipCoord x i) x := by
        intro j hj
        by_cases hji : j = i
        · subst hji; exact hxi
        · rwa [flipCoord_ne x hji] at hj
      have hfx : f (flipCoord x i) = true → f x = true := hf hle
      cases h1 : f x <;> cases h2 : f (flipCoord x i)
      · simp [sensFinset, h1, h2]
      · exact absurd (hfx h2) (by simp [h1])
      · simp [sensFinset, h1, h2, hxi, boolSign]; norm_num
      · simp [sensFinset, h1, h2]
    · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      have hle : leAssign x (flipCoord x i) := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp [flipCoord_self, hxf]
        · rw [flipCoord_ne x hji]; exact hj
      have hfx : f x = true → f (flipCoord x i) = true := hf hle
      cases h1 : f x <;> cases h2 : f (flipCoord x i)
      · simp [sensFinset, h1, h2]
      · simp [sensFinset, h1, h2, hxf, boolSign]; norm_num
      · exact absurd (hfx h1) (by simp [h2])
      · simp [sensFinset, h1, h2]
  have hrhs : ∑ x : Assign l, (if x ∈ sensFinset f i then (2 : ℝ) else 0) =
      2 * ((sensFinset f i).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      nsmul_eq_mul, mul_comm]
  have heq : 2 * ∑ x : Assign l, g x = 2 * ((sensFinset f i).card : ℝ) := by
    calc 2 * ∑ x : Assign l, g x = ∑ x : Assign l, (g x + g (flipCoord x i)) := hpair.symm
      _ = ∑ x : Assign l, (if x ∈ sensFinset f i then (2 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = 2 * ((sensFinset f i).card : ℝ) := hrhs
  linarith only [heq]

private theorem sum_boolSign_ortho {l : Nat} (i j : Fin l) :
    (∑ x : Assign l, boolSign (x i) * boolSign (x j)) =
      if i = j then (2 : ℝ) ^ l else 0 := by
  by_cases hij : i = j
  · subst hij
    have hcard : (Fintype.card (Assign l) : ℝ) = (2 : ℝ) ^ l := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
    have hpt : ∀ x : Assign l, boolSign (x i) * boolSign (x i) = (1 : ℝ) := by
      intro x; rw [← sq]; exact boolSign_sq (x i)
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hcard]
  · simp only [hij, ↓reduceIte]
    let e : Equiv.Perm (Assign l) :=
      { toFun := fun x => flipCoord x i
        invFun := fun x => flipCoord x i
        left_inv := fun x => flipCoord_flipCoord x i
        right_inv := fun x => flipCoord_flipCoord x i }
    let h : Assign l → ℝ := fun x => boolSign (x i) * boolSign (x j)
    have hflip_sum : ∑ x : Assign l, h (flipCoord x i) = ∑ x : Assign l, h x :=
      Equiv.sum_comp e h
    have hneg : ∀ x : Assign l, h (flipCoord x i) = -h x := by
      intro x
      dsimp only [h]
      rw [flipCoord_self, flipCoord_ne x (Ne.symm hij), boolSign_not]
      ring
    have heq : ∑ x : Assign l, h x = -∑ x : Assign l, h x := by
      calc ∑ x : Assign l, h x = ∑ x : Assign l, h (flipCoord x i) := hflip_sum.symm
        _ = ∑ x : Assign l, (-h x) := Finset.sum_congr rfl fun x _ => hneg x
        _ = -∑ x : Assign l, h x := Finset.sum_neg_distrib (f := h)
    linarith only [heq]

/-- **Inline Parseval + Cauchy–Schwarz (`[15, Thm 2.33]`):** For any monotone Boolean function
`f : Assign l → Bool`, total boundary sensitivity satisfies `∑ i, |(sensFinset f i)| ≤ 2^l * √l`. -/
theorem monotone_totalInfluence_le {l : Nat} (f : Assign l → Bool)
    (hf : ∀ {x y : Assign l}, leAssign x y → f x = true → f y = true) :
    (∑ i : Fin l, ((sensFinset f i).card : ℝ)) ≤ (2 : ℝ) ^ l * Real.sqrt (l : ℝ) := by
  by_cases hl0 : l = 0
  · subst hl0; simp
  · have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0)
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    let c : Fin l → ℝ := fun i => ((sensFinset f i).card : ℝ) / (2 : ℝ) ^ l
    have hc_eq : ∀ i : Fin l,
        (∑ x : Assign l, boolSign (f x) * boolSign (x i)) = c i * (2 : ℝ) ^ l := by
      intro i
      rw [← card_sensFinset_eq_fourier f hf i]
      dsimp only [c]
      field_simp [h2l_pos.ne']
    have hcard : (Fintype.card (Assign l) : ℝ) = (2 : ℝ) ^ l := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
    have hnonneg :
        0 ≤ ∑ x : Assign l, (boolSign (f x) - ∑ i : Fin l, c i * boolSign (x i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp_pt : ∀ x : Assign l,
        (boolSign (f x) - ∑ i : Fin l, c i * boolSign (x i)) ^ 2 =
          1 - 2 * ∑ i : Fin l, c i * (boolSign (f x) * boolSign (x i)) +
            ∑ i : Fin l, ∑ j : Fin l, c i * c j * (boolSign (x i) * boolSign (x j)) := by
      intro x
      rw [sub_sq, boolSign_sq]
      have hsq : (∑ i : Fin l, c i * boolSign (x i)) ^ 2 =
          ∑ i : Fin l, ∑ j : Fin l, c i * c j * (boolSign (x i) * boolSign (x j)) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hmid : 2 * boolSign (f x) * ∑ i : Fin l, c i * boolSign (x i) =
          2 * ∑ i : Fin l, c i * (boolSign (f x) * boolSign (x i)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, hmid]
    have hexp :
        ∑ x : Assign l, (boolSign (f x) - ∑ i : Fin l, c i * boolSign (x i)) ^ 2 =
          (2 : ℝ) ^ l * (1 - ∑ i : Fin l, c i ^ 2) := by
      rw [Finset.sum_congr rfl fun x _ => hexp_pt x]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ _x : Assign l, (1 : ℝ)) = (2 : ℝ) ^ l := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      have h2 : (∑ x : Assign l, 2 * ∑ i : Fin l, c i * (boolSign (f x) * boolSign (x i))) =
          2 * (2 : ℝ) ^ l * ∑ i : Fin l, c i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hin : (∑ i : Fin l, ∑ x : Assign l, c i * (boolSign (f x) * boolSign (x i))) =
            (2 : ℝ) ^ l * ∑ i : Fin l, c i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, hc_eq i]
          ring
        rw [hin]; ring
      have h3 : (∑ x : Assign l,
          ∑ i : Fin l, ∑ j : Fin l, c i * c j * (boolSign (x i) * boolSign (x j))) =
          (2 : ℝ) ^ l * ∑ i : Fin l, c i ^ 2 := by
        rw [Finset.sum_comm]
        have hin : (∑ i : Fin l, ∑ x : Assign l,
            ∑ j : Fin l, c i * c j * (boolSign (x i) * boolSign (x j))) =
            ∑ i : Fin l, (2 : ℝ) ^ l * c i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          have hinj : ∀ j : Fin l,
              (∑ x : Assign l, c i * c j * (boolSign (x i) * boolSign (x j))) =
                if i = j then (2 : ℝ) ^ l * c i ^ 2 else 0 := by
            intro j
            rw [← Finset.mul_sum, sum_boolSign_ortho i j]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]; ring
            · simp only [hij, ↓reduceIte, mul_zero]
          rw [Finset.sum_congr rfl fun j _ => hinj j]
          simp [Finset.sum_ite_eq]
        rw [hin, ← Finset.mul_sum]
      rw [h1, h2, h3]
      ring
    have hbessel : ∑ i : Fin l, c i ^ 2 ≤ 1 := by
      have hge : 0 ≤ (2 : ℝ) ^ l * (1 - ∑ i : Fin l, c i ^ 2) := by
        rw [← hexp]; exact hnonneg
      have h1sub : 0 ≤ 1 - ∑ i : Fin l, c i ^ 2 :=
        nonneg_of_mul_nonneg_right hge h2l_pos
      linarith only [h1sub]
    let S : ℝ := ∑ i : Fin l, c i
    have hcs_nonneg : 0 ≤ ∑ i : Fin l, ((l : ℝ) * c i - S) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs_eq : ∑ i : Fin l, ((l : ℝ) * c i - S) ^ 2 =
        (l : ℝ) ^ 2 * ∑ i : Fin l, c i ^ 2 - (l : ℝ) * S ^ 2 := by
      have hpt : ∀ i : Fin l, ((l : ℝ) * c i - S) ^ 2 =
          (l : ℝ) ^ 2 * c i ^ 2 - 2 * (l : ℝ) * S * c i + S ^ 2 := by
        intro i; ring
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change (l : ℝ) ^ 2 * ∑ i : Fin l, c i ^ 2 - 2 * (l : ℝ) * S * S + (l : ℝ) * S ^ 2 = _
      ring
    have hS_sq : S ^ 2 ≤ (l : ℝ) := by
      have h1 : (l : ℝ) * S ^ 2 ≤ (l : ℝ) ^ 2 * ∑ i : Fin l, c i ^ 2 := by
        rw [hcs_eq] at hcs_nonneg; linarith only [hcs_nonneg]
      have h2 : (l : ℝ) ^ 2 * ∑ i : Fin l, c i ^ 2 ≤ (l : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
      have h3 : (l : ℝ) * S ^ 2 ≤ (l : ℝ) * (l : ℝ) := by
        linarith only [h1, h2]
      exact le_of_mul_le_mul_left h3 hl_pos
    have hS_le : S ≤ Real.sqrt (l : ℝ) := Real.le_sqrt_of_sq_le hS_sq
    have hsum_eq : (∑ i : Fin l, ((sensFinset f i).card : ℝ)) = (2 : ℝ) ^ l * S := by
      dsimp only [S, c]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [h2l_pos.ne']
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hS_le h2l_pos.le

private theorem choose_le_central (m w : Nat) :
    Nat.choose m w ≤ Nat.choose m (m / 2) := by
  by_cases hwm : w ≤ m
  · have hinc : ∀ j : Nat, j < m / 2 → Nat.choose m j ≤ Nat.choose m (j + 1) := by
      intro j hj
      have hs := Nat.choose_succ_right_eq m j
      have hm_ge : j + 1 ≤ m - j := by omega
      have hmul : Nat.choose m j * (j + 1) ≤ Nat.choose m (j + 1) * (j + 1) := by
        nlinarith only [hs, hm_ge]
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
    have hinc_chain : ∀ b : Nat, b ≤ m / 2 → ∀ a : Nat, a ≤ b →
        Nat.choose m a ≤ Nat.choose m b := by
      intro b hb
      induction b with
      | zero =>
          intro a ha
          have ha0 : a = 0 := by omega
          subst ha0; exact le_rfl
      | succ b ih =>
          intro a ha
          by_cases hab : a ≤ b
          · exact le_trans (ih (by omega) a hab) (hinc b (by omega))
          · have hab' : a = b + 1 := by omega
            subst hab'; exact le_rfl
    by_cases hhalf : w ≤ m / 2
    · exact hinc_chain (m / 2) le_rfl w hhalf
    · rw [← Nat.choose_symm hwm]
      exact hinc_chain (m / 2) le_rfl (m - w) (by omega)
  · have hz : Nat.choose m w = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]; exact Nat.zero_le _

private theorem minterm_card_le_two_maxterm {n : Nat} (hn : 1 ≤ n) :
    (maxtermFinset n).card ≤ (mintermFinset n).card ∧
      (mintermFinset n).card ≤ 2 * (maxtermFinset n).card := by
  by_cases hodd : n % 2 = 1
  · have heq := mintermFinset_card_eq_maxtermFinset_card_of_odd hodd
    omega
  · let r : Nat := n / 2
    have hn2r : n = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have hmin_eq : (mintermFinset n).card = Nat.choose (2 * r) r := by
      rw [mintermFinset_card, show (n + 1) / 2 = r by omega, ← hn2r]
    have hmax_eq : (maxtermFinset n).card = Nat.choose (2 * r) (r - 1) := by
      rw [maxtermFinset_card, show (n - 1) / 2 = r - 1 by omega, ← hn2r]
    have hs := Nat.choose_succ_right_eq (2 * r) (r - 1)
    have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr1
    have h2r_sub : 2 * r - (r - 1) = r + 1 := by omega
    rw [hr_sub, h2r_sub] at hs
    rw [hmin_eq, hmax_eq]
    constructor
    · have hmul : Nat.choose (2 * r) (r - 1) * r ≤ Nat.choose (2 * r) r * r := by
        rw [hs]
        exact Nat.mul_le_mul_left _ (by omega : r ≤ r + 1)
      exact Nat.le_of_mul_le_mul_right hmul hr1
    · have hmul : Nat.choose (2 * r) r * r ≤ (2 * Nat.choose (2 * r) (r - 1)) * r := by
        calc Nat.choose (2 * r) r * r = Nat.choose (2 * r) (r - 1) * (r + 1) := hs
          _ ≤ Nat.choose (2 * r) (r - 1) * (2 * r) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * Nat.choose (2 * r) (r - 1)) * r := by ring
      exact Nat.le_of_mul_le_mul_right hmul hr1

private theorem minterm_card_le_close_maxterm {n : Nat} (hn : 200 ≤ n) :
    100 * (mintermFinset n).card ≤ 101 * (maxtermFinset n).card := by
  by_cases hodd : n % 2 = 1
  · have heq := mintermFinset_card_eq_maxtermFinset_card_of_odd hodd
    omega
  · let r : Nat := n / 2
    have hn2r : n = 2 * r := by omega
    have hmin_eq : (mintermFinset n).card = Nat.choose (2 * r) r := by
      rw [mintermFinset_card, show (n + 1) / 2 = r by omega, ← hn2r]
    have hmax_eq : (maxtermFinset n).card = Nat.choose (2 * r) (r - 1) := by
      rw [maxtermFinset_card, show (n - 1) / 2 = r - 1 by omega, ← hn2r]
    have hs := Nat.choose_succ_right_eq (2 * r) (r - 1)
    have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    have h2r_sub : 2 * r - (r - 1) = r + 1 := by omega
    rw [hr_sub, h2r_sub] at hs
    rw [hmin_eq, hmax_eq]
    have hmul : (100 * Nat.choose (2 * r) r) * r ≤ (101 * Nat.choose (2 * r) (r - 1)) * r := by
      calc (100 * Nat.choose (2 * r) r) * r = 100 * (Nat.choose (2 * r) r * r) := by ring
        _ = 100 * (Nat.choose (2 * r) (r - 1) * (r + 1)) := by rw [hs]
        _ = Nat.choose (2 * r) (r - 1) * (100 * (r + 1)) := by ring
        _ ≤ Nat.choose (2 * r) (r - 1) * (101 * r) := Nat.mul_le_mul_left _ (by omega)
        _ = (101 * Nat.choose (2 * r) (r - 1)) * r := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private theorem gate_boundary_card_le {n : Nat} (_hn : 1 ≤ n) (g : PosThrGate n)
    (hl_half : g.supportFinset.card ≤ n / 2) :
    (((Finset.univ : Finset (Assign n × Fin n)).filter fun p =>
        p.1 ∈ maxtermFinset n ∧ p.1 p.2 = false ∧
          g.eval p.1 ≠ g.eval (flipCoord p.1 p.2)).card : ℝ) ≤
      Real.sqrt 2 * Real.sqrt (g.supportFinset.card : ℝ) *
        ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by
  let S : Finset (Fin n) := g.supportFinset
  let l : Nat := S.card
  let P : Finset (Assign n × Fin n) := Finset.univ.filter fun p =>
    p.1 ∈ maxtermFinset n ∧ p.1 p.2 = false ∧ g.eval p.1 ≠ g.eval (flipCoord p.1 p.2)
  have hP_in_S : ∀ p ∈ P, p.2 ∈ S := by
    intro p hp
    have hne := (Finset.mem_filter.mp hp).2.2.2
    by_contra hns
    have hcongr : g.eval p.1 = g.eval (flipCoord p.1 p.2) := by
      refine g.eval_congr_support fun i hi => ?_
      have hne_i : i ≠ p.2 := fun heq => hns (heq ▸ hi)
      exact (flipCoord_ne p.1 hne_i).symm
    exact hne hcongr
  by_cases hl0 : l = 0
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hl0
    have hP0 : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hpS := hP_in_S p hp
      rw [hS0] at hpS
      exact Finset.notMem_empty _ hpS
    change (P.card : ℝ) ≤ _
    rw [hP0, Finset.card_empty, Nat.cast_zero]
    positivity
  · let T : Finset (Fin n) := Finset.univ \ S
    have hSn : l ≤ n := by
      calc l = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := Finset.card_fin n
    have hT_card : T.card = n - l := by
      dsimp only [T, l]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    have heS_card : Fintype.card { i : Fin n // i ∈ S } = Fintype.card (Fin l) := by
      rw [Fintype.card_coe, Fintype.card_fin]
    have heT_card : Fintype.card { i : Fin n // i ∉ S } = Fintype.card (Fin (n - l)) := by
      rw [Fintype.card_subtype,
        show (Finset.univ.filter fun i : Fin n => i ∉ S) = T by ext i; simp [T],
        hT_card, Fintype.card_fin]
    let eS : Fin l ≃ { i : Fin n // i ∈ S } := (Fintype.equivOfCardEq heS_card).symm
    let eT : Fin (n - l) ≃ { i : Fin n // i ∉ S } := (Fintype.equivOfCardEq heT_card).symm
    let merge : Assign l → Assign (n - l) → Assign n := fun x y i =>
      if hi : i ∈ S then x (eS.symm ⟨i, hi⟩) else y (eT.symm ⟨i, hi⟩)
    let split1 : Assign n → Assign l := fun A j => A (eS j).1
    let split2 : Assign n → Assign (n - l) := fun A j => A (eT j).1
    have hsplit_merge : ∀ A : Assign n, merge (split1 A) (split2 A) = A := by
      intro A; funext i
      dsimp only [merge, split1, split2]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte]
        have heq : (eS (eS.symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
        rw [heq]
      · simp only [hi, ↓reduceDIte]
        have heq : (eT (eT.symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val (eT.apply_symm_apply ⟨i, hi⟩)
        rw [heq]
    have hmerge_split2 : ∀ x y, split2 (merge x y) = y := by
      intro x y; funext j
      dsimp only [split2, merge]
      have hj : (eT j).1 ∉ S := (eT j).2
      simp only [hj, ↓reduceDIte, Subtype.coe_eta, eT.symm_apply_apply]
    have hweight_merge : ∀ x y, hammingWeight (merge x y) = hammingWeight x + hammingWeight y := by
      intro x y
      unfold hammingWeight
      have hsplit_u : (Finset.univ.filter fun i : Fin n => merge x y i = true) =
          (S.filter fun i => merge x y i = true) ∪ (T.filter fun i => merge x y i = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, T, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (S.filter fun i => merge x y i = true)
          (T.filter fun i => merge x y i = true) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [hsplit_u, Finset.card_union_of_disjoint hdisj]
      have hc1 : (S.filter fun i => merge x y i = true).card =
          (Finset.univ.filter fun j : Fin l => x j = true).card := by
        refine Finset.card_bij (fun i hi => eS.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
        · intro i hi
          have hmi := (Finset.mem_filter.mp hi).2
          have hiS := (Finset.mem_filter.mp hi).1
          dsimp only [merge] at hmi
          simp only [hiS, ↓reduceDIte] at hmi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩
        · intro a ha b hb hab
          have h1 := congrArg eS hab
          rw [eS.apply_symm_apply ⟨a, (Finset.mem_filter.mp ha).1⟩,
            eS.apply_symm_apply ⟨b, (Finset.mem_filter.mp hb).1⟩] at h1
          exact congrArg Subtype.val h1
        · intro j hj
          have hxj := (Finset.mem_filter.mp hj).2
          refine ⟨(eS j).1, Finset.mem_filter.mpr ⟨(eS j).2, ?_⟩, ?_⟩
          · dsimp only [merge]
            simp only [(eS j).2, ↓reduceDIte, Subtype.coe_eta, eS.symm_apply_apply]
            exact hxj
          · simp only [Subtype.coe_eta, eS.symm_apply_apply]
      have hc2 : (T.filter fun i => merge x y i = true).card =
          (Finset.univ.filter fun j : Fin (n - l) => y j = true).card := by
        refine Finset.card_bij
          (fun i hi => eT.symm ⟨i, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2⟩) ?_ ?_ ?_
        · intro i hi
          have hmi := (Finset.mem_filter.mp hi).2
          have hiT : i ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
          dsimp only [merge] at hmi
          simp only [hiT, ↓reduceDIte] at hmi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩
        · intro a ha b hb hab
          have h1 := congrArg eT hab
          rw [eT.apply_symm_apply ⟨a, (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2⟩,
            eT.apply_symm_apply ⟨b, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2⟩] at h1
          exact congrArg Subtype.val h1
        · intro j hj
          have hyj := (Finset.mem_filter.mp hj).2
          refine ⟨(eT j).1,
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (eT j).2⟩, ?_⟩, ?_⟩
          · dsimp only [merge]
            simp only [(eT j).2, ↓reduceDIte, Subtype.coe_eta, eT.symm_apply_apply]
            exact hyj
          · simp only [Subtype.coe_eta, eT.symm_apply_apply]
      rw [hc1, hc2]
    let fLoc : Assign l → Bool := fun x =>
      decide (g.threshold ≤ ∑ j : Fin l, if x j = true then g.varWeight (eS j).1 else 0)
    have hfLoc_mono : ∀ {x y : Assign l}, leAssign x y → fLoc x = true → fLoc y = true := by
      intro x y hxy hx
      dsimp only [fLoc] at hx ⊢
      rw [decide_eq_true_eq] at hx ⊢
      refine le_trans hx (Finset.sum_le_sum fun j _ => ?_)
      by_cases hxj : x j = true
      · simp [hxj, hxy j hxj]
      · simp [hxj]
    have heval_merge : ∀ x y, g.eval (merge x y) = fLoc x := by
      intro x y
      unfold PosThrGate.eval
      dsimp only [fLoc]
      congr 1
      rw [PosThrGate.evalWeight_eq_sum]
      have hzero : ∀ i : Fin n, i ∉ S → (if merge x y i = true then g.varWeight i else 0) = 0 := by
        intro i hi
        have hw0 : g.varWeight i = 0 := by
          dsimp only [S, PosThrGate.supportFinset] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
          exact hi
        simp [hw0]
      have hsum_s : (∑ i : Fin n, if merge x y i = true then g.varWeight i else 0) =
          ∑ i ∈ S, if merge x y i = true then g.varWeight i else 0 := by
        rw [← Finset.sum_subset
          (f := fun i : Fin n => if merge x y i = true then g.varWeight i else 0)
          (Finset.subset_univ S)]
        intro i _ hi
        exact hzero i hi
      rw [hsum_s]
      congr 1
      refine Finset.sum_bij
        (s := S) (t := (Finset.univ : Finset (Fin l)))
        (f := fun i : Fin n => if merge x y i = true then g.varWeight i else 0)
        (g := fun j : Fin l => if x j = true then g.varWeight (eS j).1 else 0)
        (fun i hi => eS.symm ⟨i, hi⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb hab
        have h1 := congrArg eS hab
        rw [eS.apply_symm_apply ⟨a, ha⟩, eS.apply_symm_apply ⟨b, hb⟩] at h1
        exact congrArg Subtype.val h1
      · intro j _
        exact ⟨(eS j).1, (eS j).2, by simp only [Subtype.coe_eta, eS.symm_apply_apply]⟩
      · intro i hi
        dsimp only [merge]
        simp only [hi, ↓reduceDIte]
        have heq : (eS (eS.symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
        rw [heq]
    have hflip_merge : ∀ (A : Assign n) (j : Fin l),
        flipCoord A (eS j).1 = merge (flipCoord (split1 A) j) (split2 A) := by
      intro A j
      funext i
      dsimp only [merge, split1, split2]
      by_cases hji : i = (eS j).1
      · subst hji
        simp only [(eS j).2, ↓reduceDIte, Subtype.coe_eta, eS.symm_apply_apply, flipCoord_self]
      · rw [flipCoord_ne A hji]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]
          have hne : eS.symm ⟨i, hi⟩ ≠ j := by
            intro heq
            apply hji
            have h1 := congrArg eS heq
            rw [eS.apply_symm_apply ⟨i, hi⟩] at h1
            exact congrArg Subtype.val h1
          rw [flipCoord_ne _ hne]
          have heq : (eS (eS.symm ⟨i, hi⟩)).1 = i :=
            congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
          rw [heq]
        · simp only [hi, ↓reduceDIte]
          have heq : (eT (eT.symm ⟨i, hi⟩)).1 = i :=
            congrArg Subtype.val (eT.apply_symm_apply ⟨i, hi⟩)
          rw [heq]
    have hP_cov :
        P.card ≤ ∑ j : Fin l,
          (Finset.univ.filter fun A : Assign n =>
            A ∈ maxtermFinset n ∧ g.eval A ≠ g.eval (flipCoord A (eS j).1)).card := by
      have hsub : P ⊆ (Finset.univ : Finset (Fin l)).biUnion fun j =>
          (Finset.univ.filter fun A : Assign n =>
            A ∈ maxtermFinset n ∧ g.eval A ≠ g.eval (flipCoord A (eS j).1)).map
            ⟨fun A => (A, (eS j).1), fun _ _ h => (Prod.ext_iff.mp h).1⟩ := by
        intro p hp
        have hpS := hP_in_S p hp
        have hp_f := (Finset.mem_filter.mp hp).2
        let j : Fin l := eS.symm ⟨p.2, hpS⟩
        have hj_eq : (eS j).1 = p.2 := congrArg Subtype.val (eS.apply_symm_apply ⟨p.2, hpS⟩)
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_map.mpr ⟨p.1, ?_, ?_⟩⟩
        · rw [hj_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_f.1, hp_f.2.2⟩
        · exact Prod.ext rfl hj_eq
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.card_map]
    have hj_le : ∀ j : Fin l,
        (Finset.univ.filter fun A : Assign n =>
          A ∈ maxtermFinset n ∧ g.eval A ≠ g.eval (flipCoord A (eS j).1)).card ≤
            (sensFinset fLoc j).card * Nat.choose (n - l) ((n - l) / 2) := by
      intro j
      let Q : Finset (Assign n) := Finset.univ.filter fun A : Assign n =>
        A ∈ maxtermFinset n ∧ g.eval A ≠ g.eval (flipCoord A (eS j).1)
      have hsub : Q ⊆ (sensFinset fLoc j).biUnion fun x =>
          (Finset.univ.filter fun y : Assign (n - l) =>
            hammingWeight y = (n - 1) / 2 - hammingWeight x).map
            ⟨fun y => merge x y, fun y₁ y₂ h => by
              dsimp only at h
              rw [← hmerge_split2 x y₁, ← hmerge_split2 x y₂, h]⟩ := by
        intro A hA
        have hAf := (Finset.mem_filter.mp hA).2
        have hAm : hammingWeight A = (n - 1) / 2 := (Finset.mem_filter.mp hAf.1).2
        have hA_eq : merge (split1 A) (split2 A) = A := hsplit_merge A
        have hsens : split1 A ∈ sensFinset fLoc j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h1 : g.eval A = fLoc (split1 A) := by
            conv_lhs => rw [← hA_eq]
            exact heval_merge (split1 A) (split2 A)
          have h2 : g.eval (flipCoord A (eS j).1) = fLoc (flipCoord (split1 A) j) := by
            rw [hflip_merge A j]
            exact heval_merge (flipCoord (split1 A) j) (split2 A)
          rw [← h1, ← h2]
          exact hAf.2
        have hw : hammingWeight (split2 A) = (n - 1) / 2 - hammingWeight (split1 A) := by
          have hwm := hweight_merge (split1 A) (split2 A)
          rw [hA_eq, hAm] at hwm
          omega
        exact Finset.mem_biUnion.mpr ⟨split1 A, hsens,
          Finset.mem_map.mpr ⟨split2 A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hA_eq⟩⟩
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      calc ∑ x ∈ sensFinset fLoc j,
            ((Finset.univ.filter fun y : Assign (n - l) =>
              hammingWeight y = (n - 1) / 2 - hammingWeight x).map _).card
          = ∑ x ∈ sensFinset fLoc j, Nat.choose (n - l) ((n - 1) / 2 - hammingWeight x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.card_map, card_filter_hammingWeight]
        _ ≤ ∑ _x ∈ sensFinset fLoc j, Nat.choose (n - l) ((n - l) / 2) :=
              Finset.sum_le_sum fun x _ => choose_le_central (n - l) ((n - 1) / 2 - hammingWeight x)
        _ = (sensFinset fLoc j).card * Nat.choose (n - l) ((n - l) / 2) := by
              rw [Finset.sum_const, smul_eq_mul]
    have hP_nat : P.card ≤ (∑ j : Fin l, (sensFinset fLoc j).card) * Nat.choose (n - l) ((n - l) / 2) := by
      refine le_trans hP_cov ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hj_le j
    have hP_real : (P.card : ℝ) ≤
        ((2 : ℝ) ^ l * Real.sqrt (l : ℝ)) *
          ((2 : ℝ) ^ (n - l) / Real.sqrt (((n - l : Nat) : ℝ) + 1)) := by
      have hPr : (P.card : ℝ) ≤
          (∑ j : Fin l, ((sensFinset fLoc j).card : ℝ)) * (Nat.choose (n - l) ((n - l) / 2) : ℝ) := by
        exact_mod_cast hP_nat
      exact le_trans hPr (mul_le_mul (monotone_totalInfluence_le fLoc hfLoc_mono)
        (lemma2_central_binom_le (n - l)) (Nat.cast_nonneg _) (by positivity))
    have h2n : (2 : ℝ) ^ l * (2 : ℝ) ^ (n - l) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hSn]
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (((n - l : Nat) : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have hl_h : l ≤ n / 2 := hl_half
      have hn_le : n + 1 ≤ 2 * (n - l + 1) := by omega
      exact_mod_cast hn_le
    have hsqrt_inv : 1 / Real.sqrt (((n - l : Nat) : ℝ) + 1) ≤
        Real.sqrt 2 / Real.sqrt ((n : ℝ) + 1) := by
      have hpos1 : 0 < Real.sqrt (((n - l : Nat) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hpos2 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ hpos1 hpos2]
      simpa [one_mul] using hsqrt_le
    calc (P.card : ℝ)
        ≤ ((2 : ℝ) ^ l * Real.sqrt (l : ℝ)) *
            ((2 : ℝ) ^ (n - l) / Real.sqrt (((n - l : Nat) : ℝ) + 1)) := hP_real
      _ = Real.sqrt (l : ℝ) * (2 : ℝ) ^ n * (1 / Real.sqrt (((n - l : Nat) : ℝ) + 1)) := by
            rw [← h2n]; ring
      _ ≤ Real.sqrt (l : ℝ) * (2 : ℝ) ^ n * (Real.sqrt 2 / Real.sqrt ((n : ℝ) + 1)) := by
            exact mul_le_mul_of_nonneg_left hsqrt_inv (by positivity)
      _ = Real.sqrt 2 * Real.sqrt (l : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by ring

/-- **KP17 Theorem 10 (Deterministic Minterm/Maxterm Lower Bound):**
Every `MajDepth2 n k` circuit (`1 ≤ n`) with `k < (1 / 1000) * n^{2/3}` errs on strictly more than
`1 / 10` of `mintermFinset n ∪ maxtermFinset n`. -/
theorem theorem10_majDepth2_min_max_lb {n k : Nat} (hn : 1 ≤ n) (C₀ : MajDepth2 n k)
    (hk_lt : (k : ℝ) < (1 / 1000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    (1 / 10 : ℝ) <
      (((mintermFinset n ∪ maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) /
        ((mintermFinset n ∪ maxtermFinset n).card : ℝ) := by
  let U : Finset (Assign n) := mintermFinset n ∪ maxtermFinset n
  let Err : Finset (Assign n) := U.filter fun A => C₀.eval A ≠ majN n A
  have hdisj : Disjoint (mintermFinset n) (maxtermFinset n) := disjoint_mintermFinset_maxtermFinset hn
  have hU_card : U.card = (mintermFinset n).card + (maxtermFinset n).card :=
    Finset.card_union_of_disjoint hdisj
  have hU_nonempty : U.Nonempty := (mintermFinset_nonempty hn).mono Finset.subset_union_left
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU_nonempty)
  have hminmax := minterm_card_le_two_maxterm hn
  by_cases hk0 : k = 0
  · subst hk0
    have hbot : C₀.bottom = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero C₀.bottom_len)
    have hconst : ∀ A B : Assign n, C₀.eval A = C₀.eval B := by
      intro A B
      unfold MajDepth2.eval
      congr 1
      funext j
      exfalso
      have hlt : j.val < ([] : List (PosThrGate n)).length := hbot ▸ j.isLt
      simp at hlt
    obtain ⟨At, hAt⟩ := mintermFinset_nonempty hn
    have hErr_ge : (maxtermFinset n).card ≤ Err.card := by
      cases hval : C₀.eval At
      · refine le_trans hminmax.1 (Finset.card_le_card fun A hA => ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hA, ?_⟩
        rw [hconst A At, hval]
        have hm : majN n A = true := ((mem_mintermFinset_iff hn A).mp hA).1
        rw [hm]; decide
      · refine Finset.card_le_card fun A hA => ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hA, ?_⟩
        rw [hconst A At, hval]
        have hm : majN n A = false := ((mem_maxtermFinset_iff hn A).mp hA).1
        rw [hm]; decide
    have hU_le : U.card ≤ 3 * Err.card := by omega
    rw [lt_div_iff₀ hU_pos]
    have hUr : (U.card : ℝ) ≤ 3 * (Err.card : ℝ) := by exact_mod_cast hU_le
    linarith only [hUr, hU_pos]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hnr_cube : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hk_cube : (k : ℝ) ^ 3 < (1 / 1000 : ℝ) ^ 3 * (n : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hk_lt hk_pos.le (by norm_num : 3 ≠ 0)
      rw [mul_pow, hnr_cube] at h1
      exact h1
    have hk_mul_sqrt_sq : ((k : ℝ) * Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hk_pos.le]; ring
    have hk_mul_sqrt : (k : ℝ) * Real.sqrt (k : ℝ) < (n : ℝ) / 31622 := by
      have hsq : ((k : ℝ) * Real.sqrt (k : ℝ)) ^ 2 < ((n : ℝ) / 31622) ^ 2 := by
        rw [hk_mul_sqrt_sq, div_pow]
        have hcoeff : (1 / 1000 : ℝ) ^ 3 < 1 / (31622 : ℝ) ^ 2 := by norm_num
        linarith only [hk_cube, mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hn_pos)]
      have hlt_abs := sq_lt_sq.mp hsq
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hlt_abs
      exact hlt_abs
    have hn_big : 31623 ≤ n := by
      by_contra hle
      have hnb : (n : ℝ) ≤ 31622 := by exact_mod_cast (by omega : n ≤ 31622)
      have hn_sq : (n : ℝ) ^ 2 ≤ (31622 : ℝ) ^ 2 := by nlinarith only [hnb, hn_pos]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith only [hk_ge1, hk_sq]
      have h2 : (1 / 1000 : ℝ) ^ 3 * (n : ℝ) ^ 2 < 1 := by nlinarith only [hn_sq]
      linarith only [h1, h2, hk_cube]
    have hk_le_n : (k : ℝ) < (n : ℝ) / 1000 := by
      have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1r (by norm_num)
      rw [Real.rpow_one] at hpow_le
      linarith only [hk_lt, hpow_le]
    have hk_nat : 1000 * k ≤ n := by
      have : (1000 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by linarith only [hk_le_n]
      exact_mod_cast this
    have hclose := minterm_card_le_close_maxterm (by omega : 200 ≤ n)
    by_contra hle_err
    rw [not_lt, div_le_iff₀ hU_pos] at hle_err
    have hErr_max : (Err.card : ℝ) ≤ (201 / 1000 : ℝ) * ((maxtermFinset n).card : ℝ) := by
      have hU_max : (U.card : ℝ) ≤ (201 / 100 : ℝ) * ((maxtermFinset n).card : ℝ) := by
        have hnat : (100 : ℝ) * (U.card : ℝ) ≤ 201 * ((maxtermFinset n).card : ℝ) := by
          exact_mod_cast (by omega : 100 * U.card ≤ 201 * (maxtermFinset n).card)
        linarith only [hnat]
      linarith only [hle_err, hU_max]
    let Bnd : Finset (Assign n × Fin n) := Finset.univ.filter fun p =>
      p.1 ∈ maxtermFinset n ∧ p.1 p.2 = false ∧
        ∃ g ∈ C₀.bottom, g.eval p.1 ≠ g.eval (flipCoord p.1 p.2)
    have hBnd_sub : Bnd ⊆ (Finset.univ : Finset (Fin C₀.bottom.length)).biUnion fun j =>
        Finset.univ.filter fun p : Assign n × Fin n =>
          p.1 ∈ maxtermFinset n ∧ p.1 p.2 = false ∧
            C₀.bottom[j].eval p.1 ≠ C₀.bottom[j].eval (flipCoord p.1 p.2) := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2, g, hg, hne⟩
      rw [List.mem_iff_getElem] at hg
      rcases hg with ⟨j, hj, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2, hne⟩⟩
    have hmax_cent : (1 / 8 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) ≤
        ((maxtermFinset n).card : ℝ) := by
      have hge := lemma2_central_binom_ge hn
      rw [mul_div_assoc] at hge
      by_cases hodd : n % 2 = 1
      · rw [maxtermFinset_card, show (n - 1) / 2 = n / 2 by omega]
        linarith only [hge, show (0 : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) by positivity]
      · have hmin_eq : (mintermFinset n).card = Nat.choose n (n / 2) := by
          rw [mintermFinset_card, show (n + 1) / 2 = n / 2 by omega]
        have htwo : ((mintermFinset n).card : ℝ) ≤ 2 * ((maxtermFinset n).card : ℝ) := by
          exact_mod_cast hminmax.2
        rw [hmin_eq] at htwo
        linarith only [hge, htwo]
    have hBnd_card : (Bnd.card : ℝ) < (1 / 100 : ℝ) * (n : ℝ) * ((maxtermFinset n).card : ℝ) := by
      have hcard_le : Bnd.card ≤ ∑ j : Fin C₀.bottom.length,
          (Finset.univ.filter fun p : Assign n × Fin n =>
            p.1 ∈ maxtermFinset n ∧ p.1 p.2 = false ∧
              C₀.bottom[j].eval p.1 ≠ C₀.bottom[j].eval (flipCoord p.1 p.2)).card :=
        le_trans (Finset.card_le_card hBnd_sub) Finset.card_biUnion_le
      have hcard_r : (Bnd.card : ℝ) ≤ ∑ j : Fin C₀.bottom.length,
          Real.sqrt 2 * Real.sqrt (C₀.bottom[j].supportFinset.card : ℝ) *
            ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by
        have hcr : (Bnd.card : ℝ) ≤ ∑ j : Fin C₀.bottom.length,
            ((Finset.univ.filter fun p : Assign n × Fin n =>
              p.1 ∈ maxtermFinset n ∧ p.1 p.2 = false ∧
                C₀.bottom[j].eval p.1 ≠ C₀.bottom[j].eval (flipCoord p.1 p.2)).card : ℝ) := by
          exact_mod_cast hcard_le
        refine le_trans hcr (Finset.sum_le_sum fun j _ => ?_)
        have hj_mem : C₀.bottom[j] ∈ C₀.bottom := List.getElem_mem _
        have hj_sup : C₀.bottom[j].supportFinset.card ≤ k :=
          le_trans (C₀.bottom[j].supportFinset_card_le_totalWeight) (C₀.bottom_fanIn _ hj_mem)
        exact gate_boundary_card_le hn C₀.bottom[j] (by omega)
      have hterm : ∀ j : Fin C₀.bottom.length,
          Real.sqrt 2 * Real.sqrt (C₀.bottom[j].supportFinset.card : ℝ) *
            ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) ≤
            Real.sqrt 2 * Real.sqrt (k : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by
        intro j
        have hj_sup : C₀.bottom[j].supportFinset.card ≤ k :=
          le_trans (C₀.bottom[j].supportFinset_card_le_totalWeight)
            (C₀.bottom_fanIn _ (List.getElem_mem _))
        have hsq : Real.sqrt (C₀.bottom[j].supportFinset.card : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hj_sup)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
          (by positivity)
      have hsum_le : (Bnd.card : ℝ) ≤
          (C₀.bottom.length : ℝ) *
            (Real.sqrt 2 * Real.sqrt (k : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1))) := by
        refine le_trans hcard_r (le_trans (Finset.sum_le_sum fun j _ => hterm j) ?_)
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hlen_r : (C₀.bottom.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast C₀.bottom_len
      have hB1 : (Bnd.card : ℝ) ≤
          Real.sqrt 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) *
            ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by
        refine le_trans hsum_le ?_
        calc (C₀.bottom.length : ℝ) *
              (Real.sqrt 2 * Real.sqrt (k : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)))
            ≤ (k : ℝ) *
                (Real.sqrt 2 * Real.sqrt (k : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right hlen_r (by positivity)
          _ = Real.sqrt 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) *
                ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by ring
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
      have h2n_max : (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) ≤ 8 * ((maxtermFinset n).card : ℝ) := by
        linarith only [hmax_cent]
      have hB2 : (Bnd.card : ℝ) <
          (3 / 2 : ℝ) * ((n : ℝ) / 31622) * (8 * ((maxtermFinset n).card : ℝ)) := by
        have hpos_frac : 0 < (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) := by positivity
        have h1 : Real.sqrt 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) *
            ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) <
            (3 / 2 : ℝ) * ((n : ℝ) / 31622) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by
          refine mul_lt_mul_of_pos_right ?_ hpos_frac
          calc Real.sqrt 2 * ((k : ℝ) * Real.sqrt (k : ℝ))
              ≤ (3 / 2 : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
            _ < (3 / 2 : ℝ) * ((n : ℝ) / 31622) :=
                  mul_lt_mul_of_pos_left hk_mul_sqrt (by norm_num)
        have h2 : (3 / 2 : ℝ) * ((n : ℝ) / 31622) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) ≤
            (3 / 2 : ℝ) * ((n : ℝ) / 31622) * (8 * ((maxtermFinset n).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h2n_max (by positivity)
        linarith only [hB1, h1, h2]
      have hmax_pos : (0 : ℝ) < ((maxtermFinset n).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (maxtermFinset_nonempty hn))
      have hcoeff : (3 / 2 : ℝ) * ((n : ℝ) / 31622) * 8 ≤ (1 / 100 : ℝ) * (n : ℝ) := by
        linarith only [hn_pos]
      nlinarith only [hB2, hcoeff, hmax_pos]
    let HighBnd : Finset (Assign n) := (maxtermFinset n).filter fun A =>
      n ≤ 10 * (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card
    have hHigh_card : (HighBnd.card : ℝ) < (1 / 10 : ℝ) * ((maxtermFinset n).card : ℝ) := by
      have hsum_nat : HighBnd.card * n ≤ 10 * Bnd.card := by
        have h1 : HighBnd.card * n ≤
            ∑ A ∈ HighBnd, 10 * (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card := by
          calc HighBnd.card * n = ∑ _A ∈ HighBnd, n := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ A ∈ HighBnd, 10 * (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card :=
                Finset.sum_le_sum fun A hA => (Finset.mem_filter.mp hA).2
        have h2 : (∑ A ∈ HighBnd, (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card) ≤
            Bnd.card := by
          let emb : Assign n → Fin n ↪ Assign n × Fin n := fun A =>
            ⟨fun i => (A, i), fun _ _ h => (Prod.ext_iff.mp h).2⟩
          have hsum_eq :
              (∑ A ∈ HighBnd, (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card) =
              ∑ A ∈ HighBnd,
                ((Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).map (emb A)).card :=
            Finset.sum_congr rfl fun A _ => (Finset.card_map (emb A)).symm
          rw [hsum_eq, ← Finset.card_biUnion]
          · refine Finset.card_le_card ?_
            intro p hp
            rcases Finset.mem_biUnion.mp hp with ⟨A, _, hAi⟩
            rw [Finset.mem_map] at hAi
            rcases hAi with ⟨i, hi, rfl⟩
            exact (Finset.mem_filter.mp hi).2
          · intro A₁ _ A₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p h1 h2
            rw [Finset.mem_map] at h1 h2
            rcases h1 with ⟨i₁, _, rfl⟩
            rcases h2 with ⟨i₂, _, h2'⟩
            exact hne (Prod.ext_iff.mp h2').1.symm
        have h2' : (∑ A ∈ HighBnd, 10 * (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card) ≤
            10 * Bnd.card := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left 10 h2
        omega
      have hsum_r : (HighBnd.card : ℝ) * (n : ℝ) ≤ 10 * (Bnd.card : ℝ) := by exact_mod_cast hsum_nat
      have h10B : 10 * (Bnd.card : ℝ) < (1 / 10 : ℝ) * (n : ℝ) * ((maxtermFinset n).card : ℝ) := by
        linarith only [hBnd_card]
      have hmul_lt : (HighBnd.card : ℝ) * (n : ℝ) <
          ((1 / 10 : ℝ) * ((maxtermFinset n).card : ℝ)) * (n : ℝ) := by
        linarith only [hsum_r, h10B]
      exact lt_of_mul_lt_mul_right hmul_lt hn_pos.le
    let M : Finset (Assign n) := (maxtermFinset n).filter fun A =>
      C₀.eval A = false ∧ 10 * (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card < n
    have hM_cov : maxtermFinset n ⊆ M ∪ (Err ∩ maxtermFinset n) ∪ HighBnd := by
      intro A hA
      by_cases hhigh : n ≤ 10 * (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd).card
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hhigh⟩)
      · by_cases heval : C₀.eval A = false
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_filter.mpr ⟨hA, heval, by omega⟩
        · have heval_t : C₀.eval A = true := Bool.eq_true_of_not_eq_false heval
          have hmA : majN n A = false := ((mem_maxtermFinset_iff hn A).mp hA).1
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ hA, by rw [heval_t, hmA]; decide⟩, hA⟩
    have hM_nat : (maxtermFinset n).card ≤ M.card + Err.card + HighBnd.card := by
      refine le_trans (Finset.card_le_card hM_cov) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : (M ∪ Err ∩ maxtermFinset n).card ≤ M.card + Err.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left
          (Finset.card_le_card Finset.inter_subset_left) _)
      omega
    have hM_r : (69 / 100 : ℝ) * ((maxtermFinset n).card : ℝ) ≤ (M.card : ℝ) := by
      have hm_r : ((maxtermFinset n).card : ℝ) ≤ (M.card : ℝ) + (Err.card : ℝ) + (HighBnd.card : ℝ) := by
        exact_mod_cast hM_nat
      linarith only [hm_r, hErr_max, hHigh_card.le]
    let GoodPairs : Finset (Assign n × Fin n) := (M ×ˢ Finset.univ).filter fun p =>
      p.1 p.2 = false ∧ (p.1, p.2) ∉ Bnd
    have hGood_lb : ∀ A ∈ M, (39 / 100 : ℝ) * (n : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n => A i = false ∧ (A, i) ∉ Bnd).card : ℝ) := by
      intro A hA
      have hAf := Finset.mem_filter.mp hA
      have hw : hammingWeight A = (n - 1) / 2 := (Finset.mem_filter.mp hAf.1).2
      have hfalse_card : (Finset.univ.filter fun i : Fin n => A i = false).card = n - (n - 1) / 2 := by
        have hcomp := hammingWeight_compAssign A
        have heq : (Finset.univ.filter fun i : Fin n => A i = false) =
            Finset.univ.filter fun i : Fin n => (compAssign A) i = true := by
          ext i; simp [compAssign]
        rw [heq]
        change hammingWeight (compAssign A) = n - (n - 1) / 2
        omega
      have hcov : (Finset.univ.filter fun i : Fin n => A i = false) ⊆
          (Finset.univ.filter fun i : Fin n => A i = false ∧ (A, i) ∉ Bnd) ∪
            (Finset.univ.filter fun i : Fin n => (A, i) ∈ Bnd) := by
        intro i hi
        by_cases hb : (A, i) ∈ Bnd
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, hb⟩)
      have hle_c := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      have hbnd_lt := hAf.2.2
      have hnat_lb : 39 * n ≤ 100 * (Finset.univ.filter fun i : Fin n => A i = false ∧ (A, i) ∉ Bnd).card := by
        omega
      have hnat_r : (39 : ℝ) * (n : ℝ) ≤
          100 * ((Finset.univ.filter fun i : Fin n => A i = false ∧ (A, i) ∉ Bnd).card : ℝ) := by
        exact_mod_cast hnat_lb
      linarith only [hnat_r]
    have hGood_eq : GoodPairs.card =
        ∑ A ∈ M, (Finset.univ.filter fun i : Fin n => A i = false ∧ (A, i) ∉ Bnd).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Assign n × Fin n => p.1)
        (s := GoodPairs) (t := M)]
      · refine Finset.sum_congr rfl fun A hA => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          rw [hp1.2] at hp2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2.2⟩
        · intro a ha b hb hab
          have ha2 := (Finset.mem_filter.mp ha).2
          have hb2 := (Finset.mem_filter.mp hb).2
          exact Prod.ext (ha2.trans hb2.symm) hab
        · intro i hi
          have hif := (Finset.mem_filter.mp hi).2
          exact ⟨(A, i), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, Finset.mem_univ _⟩, hif⟩, rfl⟩, rfl⟩
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hGood_r : (26 / 100 : ℝ) * (n : ℝ) * ((maxtermFinset n).card : ℝ) <
        (GoodPairs.card : ℝ) := by
      have hsum_r : (M.card : ℝ) * ((39 / 100 : ℝ) * (n : ℝ)) ≤ (GoodPairs.card : ℝ) := by
        rw [hGood_eq]
        push_cast
        calc (M.card : ℝ) * ((39 / 100 : ℝ) * (n : ℝ))
            = ∑ _A ∈ M, (39 / 100 : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ A ∈ M, ((Finset.univ.filter fun i : Fin n =>
                A i = false ∧ (A, i) ∉ Bnd).card : ℝ) := Finset.sum_le_sum hGood_lb
      have hmax_pos : (0 : ℝ) < ((maxtermFinset n).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (maxtermFinset_nonempty hn))
      have hprod : (69 / 100 : ℝ) * ((maxtermFinset n).card : ℝ) * ((39 / 100 : ℝ) * (n : ℝ)) ≤
          (M.card : ℝ) * ((39 / 100 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hM_r (by positivity)
      have hgap : (26 / 100 : ℝ) * (n : ℝ) * ((maxtermFinset n).card : ℝ) <
          (69 / 100 : ℝ) * ((maxtermFinset n).card : ℝ) * ((39 / 100 : ℝ) * (n : ℝ)) := by
        nlinarith only [hn_pos, hmax_pos]
      linarith only [hgap, hprod, hsum_r]
    have hGood_ub : GoodPairs.card ≤ (Err ∩ mintermFinset n).card * ((n + 1) / 2) := by
      let f : Assign n × Fin n → Assign n := fun p => flipCoord p.1 p.2
      have hmaps : ∀ p ∈ GoodPairs, f p ∈ Err ∩ mintermFinset n := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpM, hpf, hnb⟩
        have hpA := (Finset.mem_product.mp hpM).1
        have hpAf := Finset.mem_filter.mp hpA
        have hwA : hammingWeight p.1 = (n - 1) / 2 := (Finset.mem_filter.mp hpAf.1).2
        have hflip_w : hammingWeight (flipCoord p.1 p.2) = (n + 1) / 2 := by
          have hw := hammingWeight_flipCoord p.1 p.2
          rw [hpf] at hw
          simp only [Bool.false_eq_true, ↓reduceIte] at hw
          omega
        have hf_min : f p ∈ mintermFinset n :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_w⟩
        have hno_diff : ∀ g ∈ C₀.bottom, g.eval p.1 = g.eval (flipCoord p.1 p.2) := by
          intro g hg
          by_contra hdiff
          exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpAf.1, hpf, g, hg, hdiff⟩)
        have hC_eq : C₀.eval (flipCoord p.1 p.2) = C₀.eval p.1 := by
          unfold MajDepth2.eval
          congr 1
          funext j
          exact (hno_diff C₀.bottom[j] (List.getElem_mem _)).symm
        have hm_f : majN n (flipCoord p.1 p.2) = true := ((mem_mintermFinset_iff hn _).mp hf_min).1
        have herr : f p ∈ Err := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hf_min, by
          dsimp only [f]
          rw [hC_eq, hpAf.2.1, hm_f]
          decide⟩
        exact Finset.mem_inter.mpr ⟨herr, hf_min⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ B ∈ Err ∩ mintermFinset n, (GoodPairs.filter fun p => f p = B).card
          ≤ ∑ _B ∈ Err ∩ mintermFinset n, ((n + 1) / 2) := by
              refine Finset.sum_le_sum fun B hB => ?_
              have hBm : hammingWeight B = (n + 1) / 2 :=
                (Finset.mem_filter.mp (Finset.mem_inter.mp hB).2).2
              rw [← hBm]
              unfold hammingWeight
              refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
              · intro p hp
                have hpf := (Finset.mem_coe.mp hp)
                have hpG := (Finset.mem_filter.mp hpf).1
                have hp_eq : flipCoord p.1 p.2 = B := (Finset.mem_filter.mp hpf).2
                have hp_false : p.1 p.2 = false := (Finset.mem_filter.mp hpG).2.1
                refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                rw [← hp_eq, flipCoord_self, hp_false]
                rfl
              · intro a ha b hb hab
                have ha2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                have ha1 : a.1 = flipCoord B a.2 := by
                  rw [← ha2, flipCoord_flipCoord]
                have hb1 : b.1 = flipCoord B b.2 := by
                  rw [← hb2, flipCoord_flipCoord]
                exact Prod.ext (ha1.trans ((congrArg (flipCoord B) hab).trans hb1.symm)) hab
        _ = (Err ∩ mintermFinset n).card * ((n + 1) / 2) := by
              rw [Finset.sum_const, smul_eq_mul]
    have hErr_ub : (GoodPairs.card : ℝ) ≤
        ((201 / 1000 : ℝ) * ((maxtermFinset n).card : ℝ)) * ((51 / 100 : ℝ) * (n : ℝ)) := by
      have h1 : (GoodPairs.card : ℝ) ≤ (Err.card : ℝ) * (((n + 1) / 2 : Nat) : ℝ) := by
        have : GoodPairs.card ≤ Err.card * ((n + 1) / 2) :=
          le_trans hGood_ub (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left))
        exact_mod_cast this
      have hhalf : (((n + 1) / 2 : Nat) : ℝ) ≤ (51 / 100 : ℝ) * (n : ℝ) := by
        have hnat : 100 * ((n + 1) / 2) ≤ 51 * n := by omega
        have hreal : (100 : ℝ) * (((n + 1) / 2 : Nat) : ℝ) ≤ 51 * (n : ℝ) := by exact_mod_cast hnat
        linarith only [hreal]
      have h2 := mul_le_mul hErr_max hhalf (Nat.cast_nonneg _) (by positivity)
      linarith only [h1, h2]
    have hmax_pos : (0 : ℝ) < ((maxtermFinset n).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (maxtermFinset_nonempty hn))
    nlinarith only [hGood_r, hErr_ub, hn_pos, hmax_pos]

/-- **KP17 Theorem 10 (Randomized Depth-2 Majority Lower Bound):**
Every randomized `MajDepth2 n k` circuit (`1 ≤ n`) computing `MAJ_n` with worst-case error
at most `1 / 10` on all `A : Assign n` must use fan-in `k ≥ (1 / 1000) * n^{2/3}`. -/
theorem theorem10_majDepth2_rand_lb {Ω : Type} [Fintype Ω] (D : ProbDist Ω)
    {n k : Nat} (hn : 1 ≤ n) (R : Ω → MajDepth2 n k)
    (hR : ∀ A : Assign n, probEvent D (fun ω => (R ω).eval A ≠ majN n A) ≤ (1 / 10 : ℝ)) :
    (1 / 1000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (k : ℝ) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ω, hω⟩ := lemma8_rand_to_det_min_max D hn R hR
  exact absurd (theorem10_majDepth2_min_max_lb hn (R ω) hlt) (not_lt.mpr hω)

end Theorem10

/-! ## Section 2: Lemma 11 (`k = n - 2` Standard-Majority Obstruction for Odd `n`) -/

section Lemma11

/-- Predicate stating that `g : PosThrGate n` is a standard unweighted majority over `k`
distinct variables (`g = PosThrGate.majOfList ws` with `ws.Nodup` and `ws.length = k`). -/
def IsStdMajGate {n : Nat} (g : PosThrGate n) (k : Nat) : Prop :=
  ∃ ws : List (Fin n), ws.Nodup ∧ ws.length = k ∧ g = PosThrGate.majOfList ws

/-- Predicate stating that `C : MajDepth2 n k` uses `k` standard `MAJ_k` bottom gates of `k`
distinct variables each, together with a standard `MAJ_k` top gate. -/
def IsStdMajDepth2 {n k : Nat} (C : MajDepth2 n k) : Prop :=
  C.bottom.length = k ∧
    (∀ g ∈ C.bottom, IsStdMajGate g k) ∧
    C.top = PosThrGate.majOfList (List.finRange C.bottom.length)

/-- One BFS expansion step along undirected edges in `edges : List (Fin n × Fin n)`. -/
private def stepAdj {n : Nat} (edges : List (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  S ∪ Finset.univ.filter fun w => ∃ u ∈ S, (u, w) ∈ edges ∨ (w, u) ∈ edges

/-- Connected component of vertex `v` induced by `edges` via `n`-step BFS saturation. -/
private def compOf {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  (stepAdj edges)^[n] {v}

private theorem subset_stepAdj {n : Nat} (edges : List (Fin n × Fin n)) (S : Finset (Fin n)) :
    S ⊆ stepAdj edges S :=
  Finset.subset_union_left

private theorem stepAdj_mono {n : Nat} (edges : List (Fin n × Fin n)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : stepAdj edges S ⊆ stepAdj edges T := by
  intro x hx
  rcases Finset.mem_union.mp hx with hxS | hxE
  · exact Finset.mem_union_left _ (h hxS)
  · rcases (Finset.mem_filter.mp hxE).2 with ⟨u, hu, hedge⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, h hu, hedge⟩)

private theorem mem_stepAdj_iterate_of_edge {n : Nat} (edges : List (Fin n × Fin n))
    {S : Finset (Fin n)} {t : Nat} {u w : Fin n} (hu : u ∈ (stepAdj edges)^[t] S)
    (he : (u, w) ∈ edges ∨ (w, u) ∈ edges) :
    w ∈ (stepAdj edges)^[t + 1] S := by
  rw [Function.iterate_succ_apply']
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, he⟩)

private theorem mem_iterate_mono {n : Nat} (edges : List (Fin n × Fin n)) (S : Finset (Fin n))
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    (stepAdj edges)^[t₁] S ⊆ (stepAdj edges)^[t₂] S := by
  have hstep : ∀ d : Nat, (stepAdj edges)^[t₁] S ⊆ (stepAdj edges)^[t₁ + d] S := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← add_assoc, Function.iterate_succ_apply']
        exact Finset.Subset.trans ih (subset_stepAdj edges _)
  simpa [Nat.add_sub_of_le h] using hstep (t₂ - t₁)

private theorem stepAdj_compOf {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) :
    stepAdj edges (compOf edges v) = compOf edges v := by
  unfold compOf
  by_cases hne : ∃ t < n, (stepAdj edges)^[t + 1] {v} = (stepAdj edges)^[t] {v}
  · rcases hne with ⟨t, ht, hfix⟩
    have hconst : ∀ d : Nat, (stepAdj edges)^[t + d] {v} = (stepAdj edges)^[t] {v} := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          have hs : (stepAdj edges)^[t + (d + 1)] {v} = stepAdj edges ((stepAdj edges)^[t + d] {v}) := by
            rw [← add_assoc]; exact Function.iterate_succ_apply' _ _ _
          rw [hs, ih, ← Function.iterate_succ_apply' (stepAdj edges) t {v}, hfix]
    have h1 := hconst (n - t)
    have h2 := hconst (n + 1 - t)
    rw [Nat.add_sub_cancel' ht.le] at h1
    rw [Nat.add_sub_cancel' (by omega : t ≤ n + 1)] at h2
    rw [← Function.iterate_succ_apply' (stepAdj edges) n {v}, h2, h1]
  · exfalso
    push Not at hne
    have hstrict : ∀ t : Nat, t ≤ n → t + 1 ≤ ((stepAdj edges)^[t] {v}).card := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
          have hsub : (stepAdj edges)^[t] {v} ⊂ (stepAdj edges)^[t + 1] {v} := by
            rw [Finset.ssubset_iff_subset_ne, Function.iterate_succ_apply']
            refine ⟨subset_stepAdj edges ((stepAdj edges)^[t] {v}), fun heq => ?_⟩
            apply hne t (by omega)
            rw [Function.iterate_succ_apply']
            exact heq.symm
          have hlt := Finset.card_lt_card hsub
          have ih' := ih (by omega)
          omega
    have hbig := hstrict n le_rfl
    have hle := Finset.card_le_univ ((stepAdj edges)^[n] ({v} : Finset (Fin n)))
    rw [Fintype.card_fin] at hle
    omega

private theorem mem_compOf_self {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) :
    v ∈ compOf edges v := by
  unfold compOf
  exact mem_iterate_mono edges {v} (Nat.zero_le n) (by simp)

private theorem mem_compOf_of_edge {n : Nat} (edges : List (Fin n × Fin n)) {v u w : Fin n}
    (hu : u ∈ compOf edges v) (he : (u, w) ∈ edges ∨ (w, u) ∈ edges) :
    w ∈ compOf edges v := by
  rw [← stepAdj_compOf edges v]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, he⟩)

private theorem compOf_subset_of_mem {n : Nat} (edges : List (Fin n × Fin n)) {v w : Fin n}
    (hw : w ∈ compOf edges v) : compOf edges w ⊆ compOf edges v := by
  have hiter : ∀ t : Nat, (stepAdj edges)^[t] {w} ⊆ compOf edges v := by
    intro t
    induction t with
    | zero => simpa using Finset.singleton_subset_iff.mpr hw
    | succ t ih =>
        rw [Function.iterate_succ_apply', ← stepAdj_compOf edges v]
        exact stepAdj_mono edges ih
  exact hiter n

private theorem mem_compOf_symm {n : Nat} (edges : List (Fin n × Fin n)) {v w : Fin n}
    (hw : w ∈ compOf edges v) : v ∈ compOf edges w := by
  have hiter : ∀ t : Nat, ∀ a b : Fin n,
      b ∈ (stepAdj edges)^[t] {a} → a ∈ (stepAdj edges)^[t] {b} := by
    intro t
    induction t with
    | zero =>
        intro a b h
        simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at h ⊢
        exact h.symm
    | succ t ih =>
        intro a b h
        rw [Function.iterate_succ_apply'] at h
        rcases Finset.mem_union.mp h with hprev | hnew
        · exact mem_iterate_mono edges {b} (Nat.le_succ t) (ih a b hprev)
        · rcases (Finset.mem_filter.mp hnew).2 with ⟨u, hu, he⟩
          have hau : a ∈ (stepAdj edges)^[t] {u} := ih a u hu
          have hub : u ∈ (stepAdj edges)^[1] {b} := by
            rw [Function.iterate_one]
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, by simp, ?_⟩)
            exact he.symm
          have hsub : (stepAdj edges)^[t] {u} ⊆ (stepAdj edges)^[t + 1] {b} := by
            have hid : (stepAdj edges)^[t + 1] {b} = (stepAdj edges)^[t] (stepAdj edges {b}) :=
              Function.iterate_succ_apply (stepAdj edges) t {b}
            rw [hid]
            have hmono : ∀ s : Nat, ∀ {A B : Finset (Fin n)}, A ⊆ B →
                (stepAdj edges)^[s] A ⊆ (stepAdj edges)^[s] B := by
              intro s
              induction s with
              | zero => intro A B hAB; exact hAB
              | succ s ihs =>
                  intro A B hAB
                  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                  exact stepAdj_mono edges (ihs hAB)
            exact hmono t (Finset.singleton_subset_iff.mpr (by simpa using hub))
          exact hsub hau
  exact hiter n v w hw

private theorem compOf_eq_of_mem {n : Nat} (edges : List (Fin n × Fin n)) {v w : Fin n}
    (hw : w ∈ compOf edges v) : compOf edges v = compOf edges w :=
  Finset.Subset.antisymm (compOf_subset_of_mem edges (mem_compOf_symm edges hw))
    (compOf_subset_of_mem edges hw)

private theorem exists_sub_edges_ge {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n)
    (k : Nat) (hk : k ≤ (compOf edges v).card - 1) :
    ∃ T : Finset (Fin n), v ∈ T ∧ T ⊆ compOf edges v ∧ T.card = 1 + k ∧
      k ≤ (Finset.univ.filter fun idx : Fin edges.length =>
        edges[idx].1 ∈ T ∧ edges[idx].2 ∈ T).card := by
  induction k with
  | zero =>
      refine ⟨{v}, Finset.mem_singleton_self v, Finset.singleton_subset_iff.mpr (mem_compOf_self edges v),
        by simp, Nat.zero_le _⟩
  | succ k ih =>
      obtain ⟨T, hvT, hTC, hTcard, hEcard⟩ := ih (by omega)
      have hT_lt : T.card < (compOf edges v).card := by omega
      have hnot_closed : ¬ (stepAdj edges T ⊆ T) := by
        intro hcl
        have hiter : ∀ t : Nat, (stepAdj edges)^[t] {v} ⊆ T := by
          intro t
          induction t with
          | zero => simpa using Finset.singleton_subset_iff.mpr hvT
          | succ t iht =>
              rw [Function.iterate_succ_apply']
              exact Finset.Subset.trans (stepAdj_mono edges iht) hcl
        have hC_sub : compOf edges v ⊆ T := hiter n
        exact absurd (Finset.card_le_card hC_sub) (not_le_of_gt hT_lt)
      have hex_out : ∃ w ∈ stepAdj edges T, w ∉ T := by
        by_contra hnone
        push Not at hnone
        exact hnot_closed hnone
      rcases hex_out with ⟨w, hwStep, hwNotT⟩
      have hwE : ∃ u ∈ T, (u, w) ∈ edges ∨ (w, u) ∈ edges := by
        rcases Finset.mem_union.mp hwStep with hwT | hwF
        · exact absurd hwT hwNotT
        · exact (Finset.mem_filter.mp hwF).2
      rcases hwE with ⟨u, huT, hedge⟩
      have hwC : w ∈ compOf edges v := mem_compOf_of_edge edges (hTC huT) hedge
      have hex_idx : ∃ idx : Fin edges.length,
          (edges[idx].1 = u ∧ edges[idx].2 = w) ∨ (edges[idx].1 = w ∧ edges[idx].2 = u) := by
        rcases hedge with h1 | h2
        · rw [List.mem_iff_getElem] at h1
          rcases h1 with ⟨idx, hidx, heq⟩
          exact ⟨⟨idx, hidx⟩, Or.inl (Prod.ext_iff.mp heq)⟩
        · rw [List.mem_iff_getElem] at h2
          rcases h2 with ⟨idx, hidx, heq⟩
          exact ⟨⟨idx, hidx⟩, Or.inr (Prod.ext_iff.mp heq)⟩
      rcases hex_idx with ⟨idx0, hidx0⟩
      let T' : Finset (Fin n) := insert w T
      have hsub_e :
          (Finset.univ.filter fun idx : Fin edges.length => edges[idx].1 ∈ T ∧ edges[idx].2 ∈ T) ⊂
            (Finset.univ.filter fun idx : Fin edges.length =>
              edges[idx].1 ∈ T' ∧ edges[idx].2 ∈ T') := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨idx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rcases hidx0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact ⟨Finset.mem_insert_of_mem huT, Finset.mem_insert_self w T⟩
            · rw [h1, h2]; exact ⟨Finset.mem_insert_self w T, Finset.mem_insert_of_mem huT⟩
          · intro hmem
            have h1 := (Finset.mem_filter.mp hmem).2
            rcases hidx0 with ⟨he1, he2⟩ | ⟨he1, he2⟩
            · rw [he2] at h1; exact hwNotT h1.2
            · rw [he1] at h1; exact hwNotT h1.1
        · intro idx hidx
          have hf := (Finset.mem_filter.mp hidx).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hf.1, Finset.mem_insert_of_mem hf.2⟩
      have hcard_lt := Finset.card_lt_card hsub_e
      refine ⟨T', Finset.mem_insert_of_mem hvT, Finset.insert_subset_iff.mpr ⟨hwC, hTC⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hwNotT, hTcard]; omega
      · omega

private theorem exists_subset_comp_edges_touch_le {n : Nat} (edges : List (Fin n × Fin n))
    (v : Fin n) (r : Nat) (hr : r ≤ (compOf edges v).card) :
    ∃ Z : Finset (Fin n), Z ⊆ compOf edges v ∧ Z.card = r ∧
      (r = 0 →
        (Finset.univ.filter fun idx : Fin edges.length =>
          edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v ∧
            (edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)).card = 0) ∧
      (r = (compOf edges v).card →
        (Finset.univ.filter fun idx : Fin edges.length =>
          edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v ∧
            (edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)).card =
          (Finset.univ.filter fun idx : Fin edges.length =>
            edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v).card) ∧
      ((0 < r ∧ r < (compOf edges v).card) →
        ((Finset.univ.filter fun idx : Fin edges.length =>
          edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v ∧
            (edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)).card : Int) ≤
          (r : Int) +
            (((Finset.univ.filter fun idx : Fin edges.length =>
              edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v).card : Int) -
              ((compOf edges v).card : Int)) + 1) := by
  let C : Finset (Fin n) := compOf edges v
  let EC : Finset (Fin edges.length) := Finset.univ.filter fun idx =>
    edges[idx].1 ∈ C ∧ edges[idx].2 ∈ C
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨∅, Finset.empty_subset _, rfl, fun _ => by simp, fun h => ?_, fun h => by omega⟩
    have hc1 : 1 ≤ (compOf edges v).card := Finset.card_pos.mpr ⟨v, mem_compOf_self edges v⟩
    have hceq : (compOf edges v).card = 0 := h.symm
    omega
  · by_cases hrc : r = C.card
    · subst hrc
      refine ⟨C, Finset.Subset.rfl, rfl, fun h => absurd h hr0, fun _ => ?_, fun h => by
        dsimp only [C] at h; omega⟩
      congr 1; ext idx; simp [EC, C]; tauto
    · have hk_le : C.card - r - 1 ≤ C.card - 1 := by omega
      obtain ⟨T, _, hTC, hTcard, hET⟩ := exists_sub_edges_ge edges v (C.card - r - 1) hk_le
      let Z : Finset (Fin n) := C \ T
      have hZcard : Z.card = r := by
        have hCcard : C.card = (compOf edges v).card := rfl
        rw [← hCcard] at hTcard
        dsimp only [Z]
        rw [Finset.card_sdiff_of_subset hTC, hTcard]
        omega
      let ET : Finset (Fin edges.length) := Finset.univ.filter fun idx =>
        edges[idx].1 ∈ T ∧ edges[idx].2 ∈ T
      let EZ : Finset (Fin edges.length) := Finset.univ.filter fun idx =>
        edges[idx].1 ∈ C ∧ edges[idx].2 ∈ C ∧ (edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)
      have hdisj_e : Disjoint ET EZ := by
        rw [Finset.disjoint_left]
        intro idx h1 h2
        have ht := (Finset.mem_filter.mp h1).2
        have hz : edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z := (Finset.mem_filter.mp h2).2.2.2
        rcases hz with hz1 | hz2
        · exact (Finset.mem_sdiff.mp hz1).2 ht.1
        · exact (Finset.mem_sdiff.mp hz2).2 ht.2
      have hsub_union : ET ∪ EZ ⊆ EC := by
        intro idx hidx
        rcases Finset.mem_union.mp hidx with h1 | h2
        · have ht := (Finset.mem_filter.mp h1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTC ht.1, hTC ht.2⟩
        · have hz := (Finset.mem_filter.mp h2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1, hz.2.1⟩
      have hsum_e : ET.card + EZ.card ≤ EC.card := by
        rw [← Finset.card_union_of_disjoint hdisj_e]
        exact Finset.card_le_card hsub_union
      refine ⟨Z, Finset.sdiff_subset, hZcard, fun h => absurd h hr0, fun h => absurd h hrc,
        fun _ => ?_⟩
      change (EZ.card : Int) ≤ (r : Int) + ((EC.card : Int) - (C.card : Int)) + 1
      have hET_i : (C.card : Int) - (r : Int) - 1 ≤ (ET.card : Int) := by
        have h1 : C.card - r - 1 ≤ ET.card := hET
        omega
      have hsum_i : (ET.card : Int) + (EZ.card : Int) ≤ (EC.card : Int) := by
        exact_mod_cast hsum_e
      omega

private def edgeSetOf {n : Nat} (edges : List (Fin n × Fin n)) (C : Finset (Fin n)) :
    Finset (Fin edges.length) :=
  Finset.univ.filter fun idx => edges[idx].1 ∈ C ∧ edges[idx].2 ∈ C

private def compPVal {n : Nat} (edges : List (Fin n × Fin n)) (C : Finset (Fin n)) : Int :=
  ((edgeSetOf edges C).card : Int) - (C.card : Int)

private theorem sum_getElem_card {n : Nat} (xs : List (Finset (Fin n))) :
    (∑ i : Fin xs.length, xs[i.val].card) = (xs.map Finset.card).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
      rw [ih]

private theorem exists_sorted_comps {n : Nat} (edges : List (Fin n × Fin n)) :
    ∃ comps : List (Finset (Fin n)),
      (∀ C ∈ comps, ∃ v : Fin n, C = compOf edges v) ∧
      (∀ v : Fin n, ∃ C ∈ comps, v ∈ C) ∧
      comps.Pairwise Disjoint ∧
      (∀ i j : Nat, (hi : i < comps.length) → (hj : j < comps.length) → i < j →
        compPVal edges comps[i] ≤ compPVal edges comps[j]) ∧
      (comps.map Finset.card).sum = n ∧
      (∑ i : Fin comps.length, (edgeSetOf edges comps[i.val]).card) = edges.length ∧
      (∀ C ∈ comps, -1 ≤ compPVal edges C) ∧
      (∀ C ∈ comps, ∀ idx : Fin edges.length, edges[idx].1 ∈ C → edges[idx].2 ∈ C) ∧
      (2 ≤ comps.length → ∀ (h0 : 0 < comps.length) (h1 : 1 < comps.length),
        compPVal edges comps[0] = -1 → compPVal edges comps[1] = -1 →
        comps[0].card ≤ comps[1].card) := by
  let rawComps : List (Finset (Fin n)) := ((List.finRange n).map (compOf edges)).dedup
  have hcomp_exists : ∀ C ∈ rawComps, ∃ v : Fin n, C = compOf edges v := by
    intro C hC
    rw [List.mem_dedup, List.mem_map] at hC
    exact ⟨_, (hC.choose_spec.2).symm⟩
  have hcomp_cov : ∀ v : Fin n, ∃ C ∈ rawComps, v ∈ C := by
    intro v
    refine ⟨compOf edges v, ?_, mem_compOf_self edges v⟩
    rw [List.mem_dedup, List.mem_map]
    exact ⟨v, List.mem_finRange v, rfl⟩
  have hcomp_disj : rawComps.Pairwise Disjoint := by
    have hnodup : rawComps.Nodup := List.nodup_dedup _
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨u, hu⟩ := hcomp_exists rawComps[i] (List.getElem_mem hi)
    obtain ⟨w, hw⟩ := hcomp_exists rawComps[j] (List.getElem_mem hj)
    rw [hu] at hxi; rw [hw] at hxj
    have heq_uw : compOf edges u = compOf edges w :=
      (compOf_eq_of_mem edges hxi).trans (compOf_eq_of_mem edges hxj).symm
    have hget_eq : rawComps[i] = rawComps[j] := hu.trans (heq_uw.trans hw.symm)
    have heq_idx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hget_eq
    have hval : i = j := congrArg Fin.val heq_idx
    omega
  let leComp : Finset (Fin n) → Finset (Fin n) → Bool := fun C₁ C₂ =>
    decide (compPVal edges C₁ < compPVal edges C₂ ∨
      (compPVal edges C₁ = compPVal edges C₂ ∧ C₁.card ≤ C₂.card))
  have : Std.Total (fun a b => leComp a b = true) := ⟨fun a b => by
    dsimp only [leComp]
    simp only [decide_eq_true_eq]
    rcases lt_trichotomy (compPVal edges a) (compPVal edges b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.card b.card with h1 | h2
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
    · exact Or.inr (Or.inl hgt)⟩
  have : IsTrans (Finset (Fin n)) (fun a b => leComp a b = true) := ⟨fun a b c hab hbc => by
    dsimp only [leComp] at hab hbc ⊢
    simp only [decide_eq_true_eq] at hab hbc ⊢
    rcases hab with h1 | ⟨e1, c1⟩ <;> rcases hbc with h2 | ⟨e2, c2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans c1 c2⟩⟩
  let comps : List (Finset (Fin n)) := rawComps.insertionSort (fun a b => leComp a b = true)
  have hperm : comps.Perm rawComps := List.perm_insertionSort _ rawComps
  have hsorted : comps.Pairwise (fun a b => leComp a b = true) :=
    List.pairwise_insertionSort _ rawComps
  have hcomps_le : ∀ i j : Nat, (hi : i < comps.length) → (hj : j < comps.length) → i < j →
      compPVal edges comps[i] ≤ compPVal edges comps[j] := by
    intro i j hi hj hij
    have hp := (List.pairwise_iff_getElem.mp hsorted) i j hi hj hij
    simp only [leComp, decide_eq_true_eq] at hp
    rcases hp with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hcomps_ex : ∀ C ∈ comps, ∃ v : Fin n, C = compOf edges v := fun C hC =>
    hcomp_exists C (hperm.mem_iff.mp hC)
  have hcomps_cov : ∀ v : Fin n, ∃ C ∈ comps, v ∈ C := fun v =>
    let ⟨C, hC, hvC⟩ := hcomp_cov v
    ⟨C, hperm.mem_iff.mpr hC, hvC⟩
  have hcomps_disj : comps.Pairwise Disjoint :=
    List.Perm.pairwise_iff (fun h => h.symm) hperm |>.mpr hcomp_disj
  have hsum_verts : (comps.map Finset.card).sum = n := by
    have hcard_u : (Finset.univ : Finset (Fin n)).card =
        ∑ i : Fin comps.length, comps[i.val].card := by
      have hbi' : (Finset.univ : Finset (Fin comps.length)).biUnion (fun i => comps[i.val]) =
          Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro _; trivial
        · intro _
          obtain ⟨C, hC, hvC⟩ := hcomps_cov v
          rw [List.mem_iff_getElem] at hC
          rcases hC with ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, hvC⟩
      rw [← hbi', Finset.card_biUnion]
      intro a _ b _ hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hcomps_disj) a.val b.val a.isLt b.isLt hlt
      · exact ((List.pairwise_iff_getElem.mp hcomps_disj) b.val a.val b.isLt a.isLt hgt).symm
    exact (sum_getElem_card comps).symm.trans (hcard_u.symm.trans (Finset.card_fin n))
  have hsum_edges : ∑ i : Fin comps.length, (edgeSetOf edges comps[i.val]).card = edges.length := by
    have hcov_e : (Finset.univ : Finset (Fin edges.length)) =
        (Finset.univ : Finset (Fin comps.length)).biUnion fun i => edgeSetOf edges comps[i.val] := by
      ext idx
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, edgeSetOf, Finset.mem_filter,
        true_iff]
      obtain ⟨C, hC, h1⟩ := hcomps_cov edges[idx].1
      obtain ⟨v, rfl⟩ := hcomps_ex C hC
      have h2 : edges[idx].2 ∈ compOf edges v :=
        mem_compOf_of_edge edges h1 (Or.inl (List.getElem_mem _))
      rw [List.mem_iff_getElem] at hC
      rcases hC with ⟨i, hi, heqi⟩
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · simpa [heqi] using h1
      · simpa [heqi] using h2
    have hc_univ :
        (∑ i : Fin comps.length, (edgeSetOf edges comps[i.val]).card) =
          (Finset.univ : Finset (Fin edges.length)).card := by
      rw [hcov_e, Finset.card_biUnion]
      intro a _ b _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro idx h1 h2
      have h1a := (Finset.mem_filter.mp h1).2.1
      have h2b := (Finset.mem_filter.mp h2).2.1
      have hdisj_ab : Disjoint comps[a.val] comps[b.val] := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hcomps_disj) a.val b.val a.isLt b.isLt hlt
        · exact ((List.pairwise_iff_getElem.mp hcomps_disj) b.val a.val b.isLt a.isLt hgt).symm
      exact (Finset.disjoint_left.mp hdisj_ab) h1a h2b
    exact hc_univ.trans (Finset.card_fin edges.length)
  have hp_ge : ∀ C ∈ comps, -1 ≤ compPVal edges C := by
    intro C hC
    obtain ⟨v, rfl⟩ := hcomps_ex C hC
    have hc1 : 1 ≤ (compOf edges v).card := Finset.card_pos.mpr ⟨v, mem_compOf_self edges v⟩
    obtain ⟨T, _, hTC, hTcard, hET⟩ :=
      exists_sub_edges_ge edges v ((compOf edges v).card - 1) le_rfl
    have hT_eq : T = compOf edges v := Finset.eq_of_subset_of_card_le hTC (by omega)
    subst hT_eq
    dsimp only [compPVal, edgeSetOf]
    omega
  have hcomps_edge :
      ∀ C ∈ comps, ∀ idx : Fin edges.length, edges[idx].1 ∈ C → edges[idx].2 ∈ C := by
    intro C hC idx h1
    obtain ⟨v, rfl⟩ := hcomps_ex C hC
    exact mem_compOf_of_edge edges h1 (Or.inl (List.getElem_mem _))
  refine ⟨comps, hcomps_ex, hcomps_cov, hcomps_disj, hcomps_le, hsum_verts, hsum_edges,
    hp_ge, hcomps_edge, ?_⟩
  intro hlen2 _ _ hp0 hp1
  have hp01 := (List.pairwise_iff_getElem.mp hsorted) 0 1 (by omega) (by omega) (by omega)
  simp only [leComp, decide_eq_true_eq, hp0, hp1, lt_self_iff_false, true_and, false_or] at hp01
  exact hp01

private theorem card_edges_touch_biUnion {n : Nat} (edges : List (Fin n × Fin n))
    (comps : List (Finset (Fin n)))
    (hcomps_cov : ∀ v : Fin n, ∃ C ∈ comps, v ∈ C)
    (hcomps_disj : comps.Pairwise Disjoint)
    (hcomps_edge : ∀ C ∈ comps, ∀ idx : Fin edges.length, edges[idx].1 ∈ C → edges[idx].2 ∈ C)
    (pick : Fin comps.length → Finset (Fin n))
    (hpick_sub : ∀ i : Fin comps.length, pick i ⊆ comps[i.val])
    (Z : Finset (Fin n)) (hZ_eq : Z = Finset.univ.biUnion pick) :
    (Finset.univ.filter fun idx : Fin edges.length =>
      edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z).card =
      ∑ i : Fin comps.length,
        (edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
          edges[idx].1 ∈ pick i ∨ edges[idx].2 ∈ pick i)).card := by
  have hunion_eq :
      (Finset.univ.filter fun idx : Fin edges.length =>
        edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z) =
        (Finset.univ : Finset (Fin comps.length)).biUnion fun i =>
          edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ pick i ∨ edges[idx].2 ∈ pick i) := by
    ext idx
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, hZ⟩
      rw [hZ_eq] at hZ
      obtain ⟨C, hC, h1⟩ := hcomps_cov edges[idx].1
      have h2 : edges[idx].2 ∈ C := hcomps_edge C hC idx h1
      rw [List.mem_iff_getElem] at hC
      rcases hC with ⟨i, hi, heqC⟩
      rw [← heqC] at h1 h2
      refine ⟨⟨i, hi⟩, Finset.mem_univ _, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
      rcases hZ with hZ1 | hZ2
      · rcases Finset.mem_biUnion.mp hZ1 with ⟨j, _, hj1⟩
        have hij : j = ⟨i, hi⟩ := by
          by_contra hne
          have h1j : edges[idx].1 ∈ comps[j.val] := hpick_sub j hj1
          have hdisj_ij : Disjoint comps[j.val] comps[i] := by
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hcomps_disj) j.val i j.isLt hi hlt
            · exact ((List.pairwise_iff_getElem.mp hcomps_disj) i j.val hi j.isLt hgt).symm
          exact (Finset.disjoint_left.mp hdisj_ij) h1j h1
        rw [hij] at hj1
        exact Or.inl hj1
      · rcases Finset.mem_biUnion.mp hZ2 with ⟨j, _, hj2⟩
        have hij : j = ⟨i, hi⟩ := by
          by_contra hne
          have h2j : edges[idx].2 ∈ comps[j.val] := hpick_sub j hj2
          have hdisj_ij : Disjoint comps[j.val] comps[i] := by
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hcomps_disj) j.val i j.isLt hi hlt
            · exact ((List.pairwise_iff_getElem.mp hcomps_disj) i j.val hi j.isLt hgt).symm
          exact (Finset.disjoint_left.mp hdisj_ij) h2j h2
        rw [hij] at hj2
        exact Or.inr hj2
    · rintro ⟨i, _, hi⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpi := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      rw [hZ_eq]
      rcases hpi with h1 | h2
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h2⟩)
  rw [hunion_eq, Finset.card_biUnion]
  intro a _ b _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro idx ha hb
  have ha1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2.1
  have hb1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2.1
  have hdisj_ab : Disjoint comps[a.val] comps[b.val] := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hcomps_disj) a.val b.val a.isLt b.isLt hlt
    · exact ((List.pairwise_iff_getElem.mp hcomps_disj) b.val a.val b.isLt a.isLt hgt).symm
  exact (Finset.disjoint_left.mp hdisj_ab) ha1 hb1

private theorem zero_set_touch_sum_lt {m n l : Nat} (hn : n = 2 * l + 1)
    (cCard : Fin m → Nat) (pVal : Fin m → Int) (rOf : Fin m → Nat) (touch : Fin m → Int)
    (j : Fin m)
    (hsum_c : (∑ i : Fin m, cCard i) = n)
    (hp_ge : ∀ i : Fin m, -1 ≤ pVal i)
    (hp_le : ∀ i₁ i₂ : Fin m, i₁.val < i₂.val → pVal i₁ ≤ pVal i₂)
    (hp_sum : (∑ i : Fin m, pVal i) ≤ -2)
    (hr_le : ∀ i : Fin m, rOf i ≤ cCard i)
    (hr_sum : (∑ i : Fin m, rOf i) = l)
    (ht_before : ∀ i : Fin m, i.val < j.val → touch i = (rOf i : Int) + pVal i)
    (ht_after : ∀ i : Fin m, j.val < i.val → touch i = (rOf i : Int))
    (ht_j_full : rOf j = cCard j → touch j ≤ (rOf j : Int) + pVal j)
    (ht_j_part : rOf j < cCard j → touch j ≤ (rOf j : Int) + pVal j + 1)
    (hbefore : ∀ i : Fin m, i.val < j.val → rOf i = cCard i)
    (hj_first_lt : rOf j < cCard j → 1 ≤ j.val) :
    (∑ i : Fin m, touch i) < (l : Int) := by
  have hsplit : (∑ i : Fin m, touch i) ≤
      (∑ i : Fin m, (rOf i : Int)) +
        (∑ i : Fin m, if i.val < j.val then pVal i else 0) +
        (if rOf j < cCard j then pVal j + 1 else pVal j) := by
    have hpt : ∀ i : Fin m, touch i ≤ (rOf i : Int) +
        (if i.val < j.val then pVal i else 0) +
        (if i = j then (if rOf j < cCard j then pVal j + 1 else pVal j) else 0) := by
      intro i
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · have hne : i ≠ j := fun h => by subst h; omega
        simp only [hij, ↓reduceIte, hne, add_zero]
        rw [ht_before i hij]
      · have hieq : i = j := Fin.ext hij
        subst hieq
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        by_cases hlt_i : rOf i < cCard i
        · simp only [hlt_i, ↓reduceIte]; exact (ht_j_part hlt_i).trans_eq (add_assoc _ _ _)
        · have heq_i : rOf i = cCard i := le_antisymm (hr_le i) (by omega)
          simp only [hlt_i, ↓reduceIte]; exact ht_j_full heq_i
      · have hne : i ≠ j := fun h => by subst h; omega
        have hnot : ¬ (i.val < j.val) := by omega
        simp only [hnot, ↓reduceIte, hne, add_zero]
        rw [ht_after i hij]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum_le
    simpa only [Finset.mem_univ, ↓reduceIte] using hsum_le
  have hl_sum_int : (∑ i : Fin m, (rOf i : Int)) = (l : Int) := by exact_mod_cast hr_sum
  rw [hl_sum_int] at hsplit
  have hdecomp : (∑ i : Fin m, pVal i) =
      ((∑ i : Fin m, if i.val < j.val then pVal i else 0) + pVal j) +
      (∑ i : Fin m, if j.val < i.val then pVal i else 0) := by
    have h1 : pVal j = ∑ i : Fin m, if i = j then pVal j else 0 := by
      rw [Finset.sum_ite_eq']; simp
    rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hne : i ≠ j := fun h => by subst h; omega
      have hnotgt : ¬ j.val < i.val := by omega
      simp [hlt, hne, hnotgt]
    · have hie : i = j := Fin.ext heq; subst hie; simp
    · have hne : i ≠ j := fun h => by subst h; omega
      have hnotlt : ¬ i.val < j.val := by omega
      simp [hnotlt, hne, hgt]
  by_cases hfull_j : rOf j = cCard j
  · have hj_not_lt : ¬ (rOf j < cCard j) := by omega
    simp only [hj_not_lt, ↓reduceIte] at hsplit
    have hjb_lt : j.val + 1 < m := by
      by_contra hge
      have htotal : (∑ i : Fin m, rOf i) = n := by
        have hpart : ∀ i : Fin m, rOf i = cCard i := fun i =>
          if hij : i.val < j.val then hbefore i hij
          else by have : i = j := Fin.ext (by have := j.isLt; have := i.isLt; omega); subst this; exact hfull_j
        rw [Finset.sum_congr rfl fun i _ => hpart i]
        exact hsum_c
      rw [hr_sum, hn] at htotal; omega
    have hexcess : (∑ i : Fin m, if i.val < j.val then pVal i else 0) + pVal j ≤ -1 := by
      by_cases hjp_neg : pVal j = -1
      · have hall_neg : ∀ i : Fin m, i.val ≤ j.val → pVal i = -1 := by
          intro i hi
          have hp_le' : pVal i ≤ pVal j :=
            if hij : i = j then by subst hij; exact le_rfl
            else hp_le i j (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)
          have := hp_ge i; omega
        have hle_sum : (∑ i : Fin m, if i.val < j.val then pVal i else 0) ≤ 0 :=
          Finset.sum_nonpos fun i _ => by
            split_ifs with hi
            · exact (hall_neg i hi.le).le.trans (by norm_num)
            · exact le_rfl
        linarith only [hle_sum, hjp_neg]
      · have hjp_nn : 0 ≤ pVal j := by have := hp_ge j; omega
        have htail_nn : 0 ≤ ∑ i : Fin m, if j.val < i.val then pVal i else 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with hi
            · exact le_trans hjp_nn (hp_le j i hi)
            · exact le_rfl
        linarith only [hp_sum, hdecomp, htail_nn]
    linarith only [hsplit, hexcess]
  · have hlt_j : rOf j < cCard j := lt_of_le_of_ne (hr_le j) hfull_j
    simp only [hlt_j, ↓reduceIte] at hsplit
    have hj_pos_idx : 1 ≤ j.val := hj_first_lt hlt_j
    by_cases hjp_neg : pVal j = -1
    · have hprev_neg : ∀ i : Fin m, i.val < j.val → pVal i = -1 := by
        intro i hi; have := hp_le i j hi; have := hp_ge i; omega
      let i0 : Fin m := ⟨0, by omega⟩
      have hi0_lt : i0.val < j.val := hj_pos_idx
      have hprev_sum : (∑ i : Fin m, if i.val < j.val then pVal i else 0) ≤ -1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have h0 : (if i0.val < j.val then pVal i0 else 0) = -1 := by simp [hi0_lt, hprev_neg i0 hi0_lt]
        have hrest : ∑ i ∈ Finset.univ.erase i0, (if i.val < j.val then pVal i else 0) ≤ 0 :=
          Finset.sum_nonpos fun i _ => by
            split_ifs with hi
            · rw [hprev_neg i hi]; norm_num
            · exact le_rfl
        linarith only [h0, hrest]
      rw [hjp_neg] at hsplit
      linarith only [hsplit, hprev_sum]
    · have hjp_nn : 0 ≤ pVal j := by have := hp_ge j; omega
      have htail_nn : 0 ≤ ∑ i : Fin m, if j.val < i.val then pVal i else 0 :=
        Finset.sum_nonneg fun i _ => by
          split_ifs with hi
          · exact le_trans hjp_nn (hp_le j i hi)
          · exact le_rfl
      linarith only [hsplit, hp_sum, hdecomp, htail_nn]

private def zspR {n : Nat} (comps : List (Finset (Fin n))) (l : Nat)
    (i : Fin comps.length) : Nat :=
  min comps[i.val].card (l - ((comps.take i.val).map Finset.card).sum)

private theorem exists_zero_set_pick_props {n l : Nat} (hl : 1 ≤ l) (hn : n = 2 * l + 1)
    (edges : List (Fin n × Fin n)) (comps : List (Finset (Fin n)))
    (hc_pos : 0 < comps.length)
    (hcomps_ex : ∀ C ∈ comps, ∃ v : Fin n, C = compOf edges v)
    (hcomps_disj : comps.Pairwise Disjoint)
    (hsum_verts : (comps.map Finset.card).sum = n) :
    ∃ pick : Fin comps.length → Finset (Fin n),
      (∀ i : Fin comps.length, pick i ⊆ comps[i.val] ∧ (pick i).card = zspR comps l i ∧
        (zspR comps l i = 0 → (edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
          edges[idx].1 ∈ pick i ∨ edges[idx].2 ∈ pick i)).card = 0) ∧
        (zspR comps l i = comps[i.val].card →
          (edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ pick i ∨ edges[idx].2 ∈ pick i)).card = (edgeSetOf edges comps[i.val]).card) ∧
        ((0 < zspR comps l i ∧ zspR comps l i < comps[i.val].card) →
          ((edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ pick i ∨ edges[idx].2 ∈ pick i)).card : Int) ≤
            (zspR comps l i : Int) + compPVal edges comps[i.val] + 1)) ∧
      (∀ a b : Fin comps.length, a ≠ b → Disjoint (pick a) (pick b)) ∧
      (∑ i : Fin comps.length, zspR comps l i) = l ∧
      (∃ j : Fin comps.length, (∀ i : Fin comps.length, i.val < j.val → zspR comps l i = comps[i.val].card) ∧
        0 < zspR comps l j ∧ (∀ i : Fin comps.length, j.val < i.val → zspR comps l i = 0) ∧
        (comps[0].card ≤ l → zspR comps l j < comps[j.val].card → 1 ≤ j.val)) := by
  let prefixCard (j : Nat) : Nat := ((comps.take j).map Finset.card).sum
  let rOf : Fin comps.length → Nat := zspR comps l
  have hex_Z : ∀ i : Fin comps.length, ∀ r : Nat, r ≤ comps[i.val].card →
      ∃ Z : Finset (Fin n), Z ⊆ comps[i.val] ∧ Z.card = r ∧
        (r = 0 → (edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
          edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)).card = 0) ∧
        (r = comps[i.val].card →
          (edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)).card = (edgeSetOf edges comps[i.val]).card) ∧
        ((0 < r ∧ r < comps[i.val].card) →
          ((edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)).card : Int) ≤
            (r : Int) + compPVal edges comps[i.val] + 1) := by
    intro i r hr
    obtain ⟨v, hv⟩ := hcomps_ex comps[i.val] (List.getElem_mem i.isLt)
    rw [hv] at hr ⊢
    obtain ⟨Z, hZC, hZc, h0, hc, hmid⟩ := exists_subset_comp_edges_touch_le edges v r hr
    refine ⟨Z, hZC, hZc, ?_, ?_, ?_⟩
    · intro hr0
      have hset : (edgeSetOf edges (compOf edges v) ∩ Finset.univ.filter (fun idx : Fin edges.length =>
          edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)) =
          Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v ∧
              (edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)) := by
        ext idx; simp only [edgeSetOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_assoc
      rw [hset]; exact h0 hr0
    · intro hrc
      have hset : (edgeSetOf edges (compOf edges v) ∩ Finset.univ.filter (fun idx : Fin edges.length =>
          edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)) =
          Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v ∧
              (edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)) := by
        ext idx; simp only [edgeSetOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_assoc
      rw [hset]; exact hc hrc
    · intro hbounds
      have hset : (edgeSetOf edges (compOf edges v) ∩ Finset.univ.filter (fun idx : Fin edges.length =>
          edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)) =
          Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ compOf edges v ∧ edges[idx].2 ∈ compOf edges v ∧
              (edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z)) := by
        ext idx; simp only [edgeSetOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_assoc
      rw [hset]; exact hmid hbounds
  have hrOf_le : ∀ i : Fin comps.length, rOf i ≤ comps[i.val].card := fun i => min_le_left _ _
  obtain ⟨pick, hpick_spec⟩ :=
    Classical.skolem.mp (fun i : Fin comps.length => hex_Z i (rOf i) (hrOf_le i))
  have hpick_disj : ∀ a b : Fin comps.length, a ≠ b → Disjoint (pick a) (pick b) := by
    intro a b hne
    have h1 := (hpick_spec a).1
    have h2 := (hpick_spec b).1
    have hd : Disjoint comps[a.val] comps[b.val] := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hcomps_disj) a.val b.val a.isLt b.isLt hlt
      · exact ((List.pairwise_iff_getElem.mp hcomps_disj) b.val a.val b.isLt a.isLt hgt).symm
    exact Finset.disjoint_left.mpr fun x hx1 hx2 => Finset.disjoint_left.mp hd (h1 hx1) (h2 hx2)
  have hpref_step : ∀ (j : Nat) (hj : j < comps.length),
      prefixCard (j + 1) = prefixCard j + comps[j].card := by
    intro j hj
    dsimp only [prefixCard]
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
  have hpref_le : ∀ j₁ j₂ : Nat, j₁ ≤ j₂ → prefixCard j₁ ≤ prefixCard j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m hm ih =>
        by_cases hm_lt : m < comps.length
        · rw [hpref_step m hm_lt]; omega
        · have hge : comps.length ≤ m := Nat.le_of_not_lt hm_lt
          have hge1 : comps.length ≤ m + 1 := Nat.le_succ_of_le hge
          change prefixCard j₁ ≤ prefixCard (m + 1)
          dsimp only [prefixCard] at ih ⊢
          rw [List.take_of_length_le hge] at ih
          rw [List.take_of_length_le hge1]
          exact ih
  have hsum_rOf : (∑ i : Fin comps.length, rOf i) = l := by
    have hpartial : ∀ m : Nat, m ≤ comps.length →
        (∑ i : Fin comps.length, if i.val < m then rOf i else 0) = min l (prefixCard m) := by
      intro m hm
      induction m with
      | zero => simp [prefixCard]
      | succ m ihm =>
          have hstep_sum :
              (∑ i : Fin comps.length, if i.val < m + 1 then rOf i else 0) =
                (∑ i : Fin comps.length, if i.val < m then rOf i else 0) + rOf ⟨m, hm⟩ := by
            have hpt : ∀ i : Fin comps.length,
                (if i.val < m + 1 then rOf i else 0) =
                  (if i.val < m then rOf i else 0) + (if i = ⟨m, hm⟩ then rOf ⟨m, hm⟩ else 0) := by
              intro i
              by_cases him : i.val = m
              · have hie : i = ⟨m, hm⟩ := Fin.ext him; subst hie; simp
              · have hne : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
                have hiff : i.val < m + 1 ↔ i.val < m := by omega
                simp [hne, hiff]
            rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          rw [hstep_sum, ihm (by omega), hpref_step m hm]
          dsimp only [rOf, zspR, prefixCard]; omega
    have hfull := hpartial comps.length le_rfl
    have hfull_sum : prefixCard comps.length = n := by
      dsimp only [prefixCard]; rw [List.take_length]; exact hsum_verts
    have hl_le_n : l ≤ prefixCard comps.length := by rw [hfull_sum]; omega
    simp only [Fin.isLt, ↓reduceIte] at hfull
    rw [hfull, min_eq_left hl_le_n]
  have hc_pos_len : 0 < comps.length := by
    rcases Nat.eq_zero_or_pos comps.length with h0 | h1
    · have hnil := List.eq_nil_of_length_eq_zero h0
      rw [hnil, List.map_nil, List.sum_nil] at hsum_verts
      omega
    · exact h1
  have hnonempty_pos : (Finset.univ.filter fun i : Fin comps.length => 0 < rOf i).Nonempty := by
    refine ⟨⟨0, hc_pos_len⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only [rOf, zspR, prefixCard]
    have hc1 : 1 ≤ comps[0].card := by
      obtain ⟨v, hv⟩ := hcomps_ex comps[0] (List.getElem_mem hc_pos_len)
      rw [hv]; exact Finset.card_pos.mpr ⟨v, mem_compOf_self edges v⟩
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero]
    exact lt_min hc1 hl
  let Spos := Finset.univ.filter fun i : Fin comps.length => 0 < rOf i
  obtain ⟨j, hj_eq⟩ : ∃ j : Fin comps.length, j = Spos.max' hnonempty_pos := ⟨_, rfl⟩
  have hj_mem : Spos.max' hnonempty_pos ∈ Spos := Finset.max'_mem Spos hnonempty_pos
  have hj_pos : 0 < rOf j := hj_eq ▸ (Finset.mem_filter.mp hj_mem).2
  refine ⟨pick, hpick_spec, hpick_disj, hsum_rOf, j, ?_, hj_pos, ?_, ?_⟩
  · intro i hij
    have hlt_l : prefixCard j.val < l := by dsimp only [rOf, zspR, prefixCard] at hj_pos ⊢; omega
    have hstep_le : prefixCard (i.val + 1) ≤ prefixCard j.val := hpref_le (i.val + 1) j.val hij
    rw [hpref_step i.val i.isLt] at hstep_le
    dsimp only [rOf, zspR, prefixCard] at *; omega
  · intro i hij
    by_contra hpos
    have hi_mem : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hpos⟩
    have hle := Finset.le_max' Spos i hi_mem
    have : i.val ≤ j.val := hj_eq ▸ hle
    omega
  · intro hc0 hlt_j
    by_contra hj0
    have hjz : j = ⟨0, hc_pos⟩ := Fin.ext (by change j.val = 0; omega)
    rw [hjz] at hlt_j
    simp only [zspR, List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero] at hlt_j
    omega

/-- **Graph Coloring Lemma (`Lemma 11` core):** For odd `n = 2 * l + 1` (`1 ≤ l`) and any
multigraph `edges : List (Fin n × Fin n)` with `edges.length ≤ n - 2`, there exists a vertex
subset `Z` of size `l` intersecting strictly fewer than `l` edges. -/
theorem exists_zero_set_edges_lt {n l : Nat} (hl : 1 ≤ l) (hn : n = 2 * l + 1)
    (edges : List (Fin n × Fin n)) (he_len : edges.length ≤ n - 2) :
    ∃ Z : Finset (Fin n), Z.card = l ∧
      (Finset.univ.filter fun idx : Fin edges.length =>
        edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z).card < l := by
  obtain ⟨comps, hcomps_ex, hcomps_cov, hcomps_disj, hcomps_le, hsum_verts, hsum_edges,
    hp_ge, hcomps_edge, hcard01⟩ := exists_sorted_comps edges
  have htwo_comps : 2 ≤ comps.length := by
    by_contra hlt
    rcases Nat.eq_zero_or_pos comps.length with h0 | h1
    · have hnil := List.eq_nil_of_length_eq_zero h0
      rw [hnil, List.map_nil, List.sum_nil] at hsum_verts
      omega
    · have hlen1 : comps.length = 1 := by omega
      have hp0 := hp_ge comps[0] (List.getElem_mem (by omega))
      have hsum1 :
          (∑ i : Fin comps.length, (((edgeSetOf edges comps[i.val]).card : Int) -
            (comps[i.val].card : Int))) = compPVal edges comps[0] := by
        have hsing : (Finset.univ : Finset (Fin comps.length)) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
        rw [hsing, Finset.sum_singleton]; rfl
      have hv_sum : (∑ i : Fin comps.length, (comps[i.val].card : Int)) = (n : Int) := by
        exact_mod_cast (sum_getElem_card comps).trans hsum_verts
      have he_sum : (∑ i : Fin comps.length, ((edgeSetOf edges comps[i.val]).card : Int)) =
          (edges.length : Int) := by
        exact_mod_cast hsum_edges
      rw [Finset.sum_sub_distrib, he_sum, hv_sum] at hsum1
      dsimp only [compPVal] at hp0 hsum1
      omega
  have hp_sum : (∑ i : Fin comps.length, compPVal edges comps[i.val]) ≤ -2 := by
    have hv_sum : (∑ i : Fin comps.length, (comps[i.val].card : Int)) = (n : Int) := by
      exact_mod_cast (sum_getElem_card comps).trans hsum_verts
    have he_sum : (∑ i : Fin comps.length, ((edgeSetOf edges comps[i.val]).card : Int)) =
        (edges.length : Int) := by
      exact_mod_cast hsum_edges
    simp only [compPVal]
    rw [Finset.sum_sub_distrib, he_sum, hv_sum]
    omega
  have hfirst_tree : compPVal edges comps[0] = -1 ∧ compPVal edges comps[1] = -1 := by
    have hp0 := hp_ge comps[0] (List.getElem_mem (by omega))
    have hp1 := hp_ge comps[1] (List.getElem_mem (by omega))
    have hge1 : ∀ i : Fin comps.length,
        1 ≤ i.val → compPVal edges comps[1] ≤ compPVal edges comps[i.val] := by
      intro i hi
      by_cases hi1 : i.val = 1
      · simp [hi1]
      · exact hcomps_le 1 i.val (by omega) i.isLt (by omega)
    by_cases hp1_neg : compPVal edges comps[1] = -1
    · have hp0_le := hcomps_le 0 1 (by omega) (by omega) (by omega)
      exact ⟨by linarith only [hp0, hp0_le, hp1_neg], hp1_neg⟩
    · have hp1_nn : 0 ≤ compPVal edges comps[1] := by omega
      let i0 : Fin comps.length := ⟨0, by omega⟩
      have hsum_lb : -1 ≤ ∑ i : Fin comps.length, compPVal edges comps[i.val] := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i0, compPVal edges comps[i.val] := by
          refine Finset.sum_nonneg fun i hi => ?_
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          have hi1 : 1 ≤ i.val := by
            have : i.val ≠ 0 := fun h => hne (Fin.ext h)
            omega
          exact le_trans hp1_nn (hge1 i hi1)
        have h0v : compPVal edges comps[i0.val] = compPVal edges comps[0] := rfl
        linarith only [hp0, h0v, hrest]
      linarith only [hp_sum, hsum_lb]
  have hcomp0_le : comps[0].card ≤ l := by
    have hc01 := hcard01 htwo_comps (by omega) (by omega) hfirst_tree.1 hfirst_tree.2
    have hsum12 : comps[0].card + comps[1].card ≤ n := by
      let s12 : Finset (Fin comps.length) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hs := Finset.sum_le_sum_of_subset (f := fun i : Fin comps.length => comps[i.val].card)
        (Finset.subset_univ s12)
      have hpair : s12.sum (fun i => comps[i.val].card) = comps[0].card + comps[1].card := by
        rw [Finset.sum_pair]
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      have hall : ∑ i : Fin comps.length, comps[i.val].card = n :=
        (sum_getElem_card comps).trans hsum_verts
      omega
    omega
  obtain ⟨pick, hpick_spec, hpick_disj, hsum_rOf, j, hbefore, hj_pos, hafter, hj_first_lt⟩ :=
    exists_zero_set_pick_props hl hn edges comps (by omega) hcomps_ex hcomps_disj hsum_verts
  obtain ⟨Z, hZ_eq⟩ : ∃ Z : Finset (Fin n), Z = Finset.univ.biUnion pick := ⟨_, rfl⟩
  have hZ_card : Z.card = l := by
    rw [hZ_eq, Finset.card_biUnion (fun a _ b _ h => hpick_disj a b h)]
    have hsum : (∑ i : Fin comps.length, (pick i).card) = ∑ i : Fin comps.length, zspR comps l i :=
      Finset.sum_congr rfl fun i _ => (hpick_spec i).2.1
    rw [hsum, hsum_rOf]
  have hcov_all_edges :
      (Finset.univ.filter fun idx : Fin edges.length => edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z).card =
        ∑ i : Fin comps.length,
          (edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
            edges[idx].1 ∈ pick i ∨ edges[idx].2 ∈ pick i)).card :=
    card_edges_touch_biUnion edges comps hcomps_cov hcomps_disj hcomps_edge pick
      (fun i => (hpick_spec i).1) Z hZ_eq
  let touch (i : Fin comps.length) : Int :=
    ((edgeSetOf edges comps[i.val] ∩ Finset.univ.filter (fun idx : Fin edges.length =>
      edges[idx].1 ∈ pick i ∨ edges[idx].2 ∈ pick i)).card : Int)
  have he_lt_int :
      ((Finset.univ.filter fun idx : Fin edges.length => edges[idx].1 ∈ Z ∨ edges[idx].2 ∈ Z).card : Int) <
        (l : Int) := by
    rw [hcov_all_edges, Nat.cast_sum]
    refine zero_set_touch_sum_lt hn (fun i => comps[i.val].card)
      (fun i => compPVal edges comps[i.val]) (zspR comps l) touch j
      ((sum_getElem_card comps).trans hsum_verts)
      (fun i => hp_ge comps[i.val] (List.getElem_mem i.isLt))
      (fun i₁ i₂ h => hcomps_le i₁.val i₂.val i₁.isLt i₂.isLt h)
      hp_sum
      (fun i => min_le_left _ _)
      hsum_rOf
      (fun i hi => by
        have hfull := hbefore i hi
        dsimp only [touch]
        rw [(hpick_spec i).2.2.2.1 hfull]
        dsimp only [compPVal]; rw [hfull]; omega)
      (fun i hi => by
        have hz := hafter i hi
        dsimp only [touch]
        rw [(hpick_spec i).2.2.1 hz, hz])
      (fun hfull => by
        dsimp only [touch]
        rw [(hpick_spec j).2.2.2.1 hfull, hfull]
        dsimp only [compPVal]; omega)
      (fun hlt => (hpick_spec j).2.2.2.2 ⟨hj_pos, hlt⟩)
      hbefore
      (hj_first_lt hcomp0_le)
  exact ⟨Z, hZ_card, by exact_mod_cast he_lt_int⟩

/-- **KP17 Lemma 11 (`k = n - 2` Standard-Majority Obstruction for Odd `n`):**
For odd `n = 2 * l + 1` (`1 ≤ l`), no `MajDepth2 n (n - 2)` circuit whose gates are all standard
unweighted majorities over `n - 2` distinct variables computes `majN n` everywhere. -/
theorem lemma11_odd_no_std_maj2 {n l : Nat} (hl : 1 ≤ l) (hn : n = 2 * l + 1)
    (C : MajDepth2 n (n - 2)) (hstd : IsStdMajDepth2 C) :
    ∃ A : Assign n, C.eval A ≠ majN n A := by
  have hk_eq : n - 2 = 2 * l - 1 := by omega
  rcases hstd with ⟨hlen, hbot, htop⟩
  have hbot_ex : ∀ g ∈ C.bottom, ∃ ws : List (Fin n),
      ws.Nodup ∧ ws.length = n - 2 ∧ g = PosThrGate.majOfList ws := hbot
  let edgeOf : PosThrGate n → Fin n × Fin n := fun g =>
    if hg : g ∈ C.bottom then
      let ws := (hbot_ex g hg).choose
      have hws : ws.Nodup ∧ ws.length = n - 2 ∧ g = PosThrGate.majOfList ws :=
        (hbot_ex g hg).choose_spec
      let Scomp : Finset (Fin n) := Finset.univ \ ws.toFinset
      have hS_card : Scomp.card = 2 := by
        dsimp only [Scomp]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
          List.toFinset_card_of_nodup hws.1, hws.2.1]
        omega
      let L := Scomp.toList
      have hL_len : L.length = 2 := by rw [Finset.length_toList]; exact hS_card
      (L[0]'(by omega), L[1]'(by omega))
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  let edges : List (Fin n × Fin n) := C.bottom.map edgeOf
  have hedges_len : edges.length ≤ n - 2 := by
    dsimp only [edges]
    rw [List.length_map, hlen]
  obtain ⟨Z, hZcard, hZedges⟩ := exists_zero_set_edges_lt hl hn edges hedges_len
  let A : Assign n := fun i => decide (i ∉ Z)
  have hZ_comp : (Finset.univ.filter fun i : Fin n => A i = true) = Finset.univ \ Z := by
    ext i; simp [A]
  have hwA : hammingWeight A = l + 1 := by
    unfold hammingWeight
    rw [hZ_comp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hZcard]
    omega
  have hmajA : majN n A = true := by
    rw [majN_eq_true_iff, hwA]; omega
  have hgate_true : ∀ idx : Fin C.bottom.length,
      C.bottom[idx.val].eval A = true →
        (edges[idx.val]'(by simp [edges])).1 ∈ Z ∨
        (edges[idx.val]'(by simp [edges])).2 ∈ Z := by
    intro idx heval
    have hg : C.bottom[idx.val] ∈ C.bottom := List.getElem_mem _
    let ws := (hbot_ex C.bottom[idx.val] hg).choose
    have hws : ws.Nodup ∧ ws.length = n - 2 ∧ C.bottom[idx.val] = PosThrGate.majOfList ws :=
      (hbot_ex C.bottom[idx.val] hg).choose_spec
    have heq_edge : edges[idx.val]'(by simp [edges]) =
        edgeOf C.bottom[idx.val] := by
      simp [edges]
    rw [heq_edge]
    dsimp only [edgeOf]
    simp only [hg, ↓reduceDIte]
    let Scomp : Finset (Fin n) := Finset.univ \ ws.toFinset
    have hS_card : Scomp.card = 2 := by
      dsimp only [Scomp]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
        List.toFinset_card_of_nodup hws.1, hws.2.1]
      omega
    let L := Scomp.toList
    have hL_nodup : L.Nodup := Finset.nodup_toList Scomp
    have hL_len : L.length = 2 := by rw [Finset.length_toList]; exact hS_card
    have hL_ne : L[0]'(by omega) ≠ L[1]'(by omega) := by
      intro heq
      have h01 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) heq)
      exact absurd h01 (by simp)
    have hS_eq : Scomp = {L[0]'(by omega), L[1]'(by omega)} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        have hxL : x ∈ L := Finset.mem_toList.mpr hx
        rw [List.mem_iff_getElem] at hxL
        rcases hxL with ⟨k, hk, rfl⟩
        have hk2 : k = 0 ∨ k = 1 := by omega
        rcases hk2 with rfl | rfl <;> simp
      · rw [Finset.card_pair hL_ne, hS_card]
    have hws_eval : C.bottom[idx.val].eval A = decide (l ≤ ws.countP fun i => A i) := by
      rw [hws.2.2]
      unfold PosThrGate.majOfList
      rw [PosThrGate.eval_ofVars, hws.2.1]
      congr 1; congr 1; omega
    rw [hws_eval, decide_eq_true_eq] at heval
    have hws_ones : ws.countP (fun i => A i) = (ws.toFinset.filter fun i => A i = true).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hws.1.filter _)]
      congr 1; ext i; simp
    have hdisj_f : Disjoint (ws.toFinset.filter fun i => A i = true)
        (Scomp.filter fun i => A i = true) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have h1w := (Finset.mem_filter.mp h1).1
      have h2s := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
      exact h2s h1w
    have hunion_f : (ws.toFinset.filter fun i => A i = true) ∪
        (Scomp.filter fun i => A i = true) = Finset.univ.filter fun i : Fin n => A i = true := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Scomp,
        Finset.mem_sdiff]
      tauto
    have hsum_ones : ws.countP (fun i => A i) + (Scomp.filter fun i => A i = true).card = l + 1 := by
      rw [hws_ones, ← Finset.card_union_of_disjoint hdisj_f, hunion_f]
      change hammingWeight A = l + 1
      exact hwA
    have hS_not_all_true : (Scomp.filter fun i => A i = true).card < 2 := by omega
    by_contra hnone
    push Not at hnone
    have h0_mem : L[0]'(by omega) ∉ Z := hnone.1
    have h1_mem : L[1]'(by omega) ∉ Z := hnone.2
    have h0_true : A (L[0]'(by omega)) = true := by simp [A, h0_mem]
    have h1_true : A (L[1]'(by omega)) = true := by simp [A, h1_mem]
    have hsub_two : ({L[0]'(by omega), L[1]'(by omega)} : Finset (Fin n)) ⊆
        Scomp.filter fun i => A i = true := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hS_eq]; simp [hx]
      · rcases hx with rfl | rfl <;> assumption
    have htwo_le := Finset.card_le_card hsub_two
    rw [Finset.card_pair hL_ne] at htwo_le
    omega
  have hcount_lt :
      (List.finRange C.bottom.length).countP (fun idx => C.bottom[idx].eval A) < l := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    refine lt_of_le_of_lt ?_ hZedges
    refine Finset.card_le_card_of_injOn
      (fun idx => ⟨idx.val, by simp [edges]⟩) ?_ ?_
    · intro idx hidx
      have hf := (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hidx))).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgate_true idx hf⟩)
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val (n := edges.length)) hab)
  have hC_eval : C.eval A = false := by
    unfold MajDepth2.eval
    rw [htop, PosThrGate.eval_majOfList, List.length_finRange, decide_eq_false_iff_not]
    omega
  refine ⟨A, ?_⟩
  rw [hC_eval, hmajA]
  decide

end Lemma11

/-! ## Section 3: Theorem 12 (Deterministic `O(n^{2/3})` Depth-3 Majority Circuit) -/

section Theorem12

/-- Column index set `colSet m p b i` selecting `u % b = i` inside `Fin (m * p)`. -/
def colSet (m p b : Nat) (i : Fin b) : Finset (Fin (m * p)) :=
  Finset.univ.filter fun u : Fin (m * p) => u.val % b = i.val

private theorem card_colSet_eq {m m₀ b : Nat} (hm₀ : 1 ≤ m₀) (hb : 1 ≤ b) (i : Fin b) :
    (colSet m (b * (2 * m₀)) b i).card = m * (2 * m₀) := by
  let p := b * (2 * m₀)
  have hbp_pos : 0 < b := hb
  rw [show m * (2 * m₀) = (Finset.univ : Finset (Fin m × Fin (2 * m₀))).card by simp]
  refine Finset.card_bij
    (s := colSet m p b i)
    (t := (Finset.univ : Finset (Fin m × Fin (2 * m₀))))
    (fun u _ => (⟨u.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (mul_comm m p))⟩,
      ⟨(u.val % p) / b, Nat.div_lt_of_lt_mul
        (Nat.mod_lt _ (by dsimp [p]; positivity))⟩)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    have hq : u₁.val / p = u₂.val / p := congrArg (fun x => x.1.val) heq
    have ht : (u₁.val % p) / b = (u₂.val % p) / b := congrArg (fun x => x.2.val) heq
    have hm1 : (u₁.val % p) % b = u₁.val % b :=
      Nat.mod_mod_of_dvd u₁.val ⟨2 * m₀, rfl⟩
    have hm2 : (u₂.val % p) % b = u₂.val % b :=
      Nat.mod_mod_of_dvd u₂.val ⟨2 * m₀, rfl⟩
    have hmod_b : (u₁.val % p) % b = (u₂.val % p) % b := by rw [hm1, hm2, h1, h2]
    have hmod_p : u₁.val % p = u₂.val % p := by
      have d1 := Nat.div_add_mod (u₁.val % p) b
      have d2 := Nat.div_add_mod (u₂.val % p) b
      rw [ht, hmod_b] at d1
      linarith only [d1, d2]
    exact Fin.ext (by
      have e1 := Nat.div_add_mod u₁.val p
      have e2 := Nat.div_add_mod u₂.val p
      rw [hq, hmod_p] at e1
      linarith only [e1, e2])
  · rintro ⟨j, t⟩ _
    have hlt_p : t.val * b + i.val < p := by
      have ht := t.isLt; have hi := i.isLt
      dsimp only [p]; nlinarith only [ht, hi]
    have hlt_mp : j.val * p + (t.val * b + i.val) < m * p := by
      have hj := j.isLt
      nlinarith only [hj, hlt_p]
    let u : Fin (m * p) := ⟨j.val * p + (t.val * b + i.val), hlt_mp⟩
    have hu_mem : u ∈ colSet m p b i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (j.val * (b * (2 * m₀)) + (t.val * b + i.val)) % b = i.val
      have hre : j.val * (b * (2 * m₀)) + (t.val * b + i.val) =
          i.val + b * (j.val * (2 * m₀) + t.val) := by ring
      rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    refine ⟨u, hu_mem, ?_⟩
    have hu_div : u.val / p = j.val := by
      change (j.val * p + (t.val * b + i.val)) / p = j.val
      rw [add_comm, Nat.add_mul_div_right _ _ (by dsimp [p]; positivity), Nat.div_eq_of_lt hlt_p,
        Nat.zero_add]
    have hu_mod : u.val % p = t.val * b + i.val := by
      change (j.val * p + (t.val * b + i.val)) % p = t.val * b + i.val
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_p]
    have ht_div : (u.val % p) / b = t.val := by
      rw [hu_mod, add_comm, Nat.add_mul_div_right _ _ hbp_pos, Nat.div_eq_of_lt i.isLt,
        Nat.zero_add]
    exact Prod.ext (Fin.ext hu_div) (Fin.ext ht_div)

private theorem sum_weightOn_colSet {m p b : Nat} (hb : 1 ≤ b) (v1 : Assign (m * p)) :
    (∑ i : Fin b, weightOn (colSet m p b i) v1) = hammingWeight v1 := by
  unfold weightOn hammingWeight
  have hpart : (Finset.univ.filter fun u : Fin (m * p) => v1 u = true) =
      (Finset.univ : Finset (Fin b)).biUnion fun i =>
        (colSet m p b i).filter fun u => v1 u = true := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, colSet]
    constructor
    · intro hu
      exact ⟨⟨u.val % b, Nat.mod_lt _ hb⟩, rfl, hu⟩
    · rintro ⟨_, _, hu⟩; exact hu
  rw [hpart, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro u h1 h2
  have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
  have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  exact hne (Fin.ext (e1.symm.trans e2))

private theorem block_col_prefix_count_bounds {b p w : Nat} (hb : 1 ≤ b) (hw : w ≤ p)
    (hdiv : b ∣ p) (i : Fin b) :
    let c := (Finset.univ.filter fun r : Fin p => r.val < w ∧ r.val % b = i.val).card
    (w : Int) - ((b : Int) - 1) ≤ (b : Int) * (c : Int) ∧
      (b : Int) * (c : Int) ≤ (w : Int) + ((b : Int) - 1) := by
  intro c
  rcases hdiv with ⟨L, hL⟩
  let q' := w / b
  let r' := w % b
  have hwr : q' * b + r' = w := by rw [mul_comm]; exact Nat.div_add_mod w b
  have hr'_lt : r' < b := Nat.mod_lt _ hb
  have hq'L : q' ≤ L := by
    have h1 : q' * b ≤ L * b := by
      calc q' * b ≤ w := by omega
        _ ≤ p := hw
        _ = L * b := by rw [hL, mul_comm]
    exact Nat.le_of_mul_le_mul_right h1 hb
  have hc_lt : c = if i.val < r' then q' + 1 else q' := by
    by_cases hir : i.val < r'
    · simp only [hir, ↓reduceIte]
      have hq'lt : q' < L := by
        by_contra hge
        have hqeq : q' = L := le_antisymm hq'L (by omega)
        have hwr_le : q' * b + r' ≤ L * b := by
          rw [hwr]; exact le_trans hw (by rw [hL, mul_comm])
        rw [hqeq] at hwr_le
        omega
      dsimp only [c]
      rw [show q' + 1 = (Finset.univ : Finset (Fin (q' + 1))).card by simp]
      refine Finset.card_bij
        (s := Finset.univ.filter fun r : Fin p => r.val < w ∧ r.val % b = i.val)
        (t := (Finset.univ : Finset (Fin (q' + 1))))
        (fun r hr => ⟨r.val / b, by
          have hrw := (Finset.mem_filter.mp hr).2.1
          have hrm := (Finset.mem_filter.mp hr).2.2
          have hd := Nat.div_add_mod r.val b
          have hlt' : (r.val / b) * b + i.val < q' * b + r' := by
            nlinarith only [hd, hrm, hrw, hwr]
          by_contra hge
          have hle : q' + 1 ≤ r.val / b := Nat.le_of_not_lt hge
          have hmul : (q' + 1) * b ≤ (r.val / b) * b := Nat.mul_le_mul_right b hle
          nlinarith only [hlt', hr'_lt, hmul]⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ heq
        have hd : r₁.val / b = r₂.val / b := congrArg Fin.val heq
        have hm1 : r₁.val % b = i.val := (Finset.mem_filter.mp hr₁).2.2
        have hm2 : r₂.val % b = i.val := (Finset.mem_filter.mp hr₂).2.2
        have d1 := Nat.div_add_mod r₁.val b
        have d2 := Nat.div_add_mod r₂.val b
        rw [hd, hm1] at d1
        exact Fin.ext (d1.symm.trans (by rw [← hm2]; exact d2))
      · intro t _
        have htb_lt_w : t.val * b + i.val < w := by
          have ht := t.isLt
          nlinarith only [ht, hir, hwr]
        refine ⟨⟨t.val * b + i.val, lt_of_lt_of_le htb_lt_w hw⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb_lt_w, ?_⟩, Fin.ext ?_⟩
        · change (t.val * b + i.val) % b = i.val
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        · dsimp only
          rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    · simp only [hir, ↓reduceIte]
      dsimp only [c]
      rw [show q' = (Finset.univ : Finset (Fin q')).card by simp]
      refine Finset.card_bij
        (s := Finset.univ.filter fun r : Fin p => r.val < w ∧ r.val % b = i.val)
        (t := (Finset.univ : Finset (Fin q')))
        (fun r hr => ⟨r.val / b, by
          have hrw := (Finset.mem_filter.mp hr).2.1
          have hrm := (Finset.mem_filter.mp hr).2.2
          have hd := Nat.div_add_mod r.val b
          have hlt' : (r.val / b) * b + i.val < q' * b + r' := by
            nlinarith only [hd, hrm, hrw, hwr]
          have hi_ge : r' ≤ i.val := Nat.le_of_not_lt hir
          by_contra hge
          have hle : q' ≤ r.val / b := Nat.le_of_not_lt hge
          have hmul : q' * b ≤ (r.val / b) * b := Nat.mul_le_mul_right b hle
          omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ heq
        have hd : r₁.val / b = r₂.val / b := congrArg Fin.val heq
        have hm1 : r₁.val % b = i.val := (Finset.mem_filter.mp hr₁).2.2
        have hm2 : r₂.val % b = i.val := (Finset.mem_filter.mp hr₂).2.2
        have d1 := Nat.div_add_mod r₁.val b
        have d2 := Nat.div_add_mod r₂.val b
        rw [hd, hm1] at d1
        exact Fin.ext (d1.symm.trans (by rw [← hm2]; exact d2))
      · intro t _
        have htb_lt_w : t.val * b + i.val < w := by
          have ht := t.isLt
          have hi := i.isLt
          nlinarith only [ht, hi, hwr]
        refine ⟨⟨t.val * b + i.val, lt_of_lt_of_le htb_lt_w hw⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb_lt_w, ?_⟩, Fin.ext ?_⟩
        · change (t.val * b + i.val) % b = i.val
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        · dsimp only
          rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  rw [hc_lt]
  by_cases hir : i.val < r'
  · simp only [hir, ↓reduceIte]
    have hb_eq : (b : Int) * ((q' + 1 : Nat) : Int) - (w : Int) = (b : Int) - (r' : Int) := by
      have hwr_i : (q' : Int) * (b : Int) + (r' : Int) = (w : Int) := by exact_mod_cast hwr
      push_cast; linarith only [hwr_i]
    have hr1 : 1 ≤ r' := by omega
    omega
  · simp only [hir, ↓reduceIte]
    have hb_eq : (b : Int) * (q' : Int) - (w : Int) = -(r' : Int) := by
      have hwr_i : (q' : Int) * (b : Int) + (r' : Int) = (w : Int) := by exact_mod_cast hwr
      linarith only [hwr_i]
    omega

private theorem weightOn_map_fin_eq {M N : Nat} (hMN : N = M)
    (S : Finset (Fin M)) (f : Fin M ↪ Fin N) (hf : ∀ u : Fin M, (f u).val = u.val)
    (g₁ : Assign N) (g₂ : Assign M) (hg : ∀ u : Fin M, g₁ ⟨u.val, hMN ▸ u.isLt⟩ = g₂ u) :
    weightOn (S.map f) g₁ = weightOn S g₂ := by
  unfold weightOn
  refine Finset.card_bij (fun x _ => ⟨x.val, hMN ▸ x.isLt⟩) ?_ ?_ ?_
  · intro x hx
    have hxf := Finset.mem_filter.mp hx
    rcases Finset.mem_map.mp hxf.1 with ⟨u, hu, rfl⟩
    have huv : (⟨(f u).val, hMN ▸ (f u).isLt⟩ : Fin M) = u := Fin.ext (hf u)
    rw [huv]
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    have hx_eq : f u = ⟨u.val, hMN ▸ u.isLt⟩ := Fin.ext (hf u)
    exact (hg u).symm.trans (hx_eq ▸ hxf.2)
  · intro x₁ _ x₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := M)) h)
  · intro u hu
    have huf := Finset.mem_filter.mp hu
    refine ⟨f u, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨u, huf.1, rfl⟩, ?_⟩,
      Fin.ext (hf u)⟩
    have hx_eq : f u = ⟨u.val, hMN ▸ u.isLt⟩ := Fin.ext (hf u)
    rw [hx_eq, hg u]
    exact huf.2

private def detLayer1 (n m p : Nat) (hm : m = (n + p - 1) / p) : List (PosThrGate n) :=
  (List.finRange (m * p)).map fun u =>
    let j : Fin ((n + p - 1) / p) :=
      ⟨u.val / p, by rw [← hm]; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (mul_comm m p))⟩
    let r : Nat := u.val % p
    let B := blockSet n p j
    let c1 := (p - B.card) / 2
    PosThrGate.ofSubVars B (r + 1 - c1)

private theorem detLayer1_length (n m p : Nat) (hm : m = (n + p - 1) / p) :
    (detLayer1 n m p hm).length = m * p := by
  simp [detLayer1]

private theorem detLayer1_eval (n m p : Nat) (hm : m = (n + p - 1) / p) (hp : 1 ≤ p)
    (A : Assign n) (u : Nat) (hu : u < m * p) :
    ((detLayer1 n m p hm)[u]'(by rw [detLayer1_length]; exact hu)).eval A =
      decide (u % p < weightOn (blockSet n p ⟨u / p,
        by rw [← hm]; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm m p))⟩) A +
          (p - (blockSet n p ⟨u / p,
            by rw [← hm]; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm m p))⟩).card) / 2) := by
  unfold detLayer1
  rw [List.getElem_map, List.getElem_finRange, PosThrGate.eval_ofSubVars]
  apply Bool.eq_iff_iff.mpr
  simp only [Fin.val_cast, decide_eq_true_eq]
  have hj_lt : u / p < (n + p - 1) / p := by
    rw [← hm]; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm m p))
  have hcard : (blockSet n p ⟨u / p, hj_lt⟩).card ≤ p := card_blockSet_le hp _
  have hwB := weightOn_le (blockSet n p ⟨u / p, hj_lt⟩) A
  omega

private def detLayer2 (len m p b Qcol : Nat) (hlen : len = m * p) :
    List (PosThrGate len) :=
  (List.finRange (b * (2 * b))).map fun v =>
    let i : Fin b :=
      ⟨v.val / (2 * b), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (mul_comm b (2 * b)))⟩
    let off : Nat := v.val % (2 * b)
    let S_col : Finset (Fin len) :=
      (colSet m p b i).map ⟨fun u : Fin (m * p) => ⟨u.val, by rw [hlen]; exact u.isLt⟩,
        fun a b' h => Fin.ext (congrArg (Fin.val (n := len)) h)⟩
    PosThrGate.ofSubVars S_col (Int.toNat ((Qcol : Int) - (b : Int) + 1 + (off : Int)))

private theorem detLayer2_length (len m p b Qcol : Nat) (hlen : len = m * p) :
    (detLayer2 len m p b Qcol hlen).length = b * (2 * b) := by
  simp [detLayer2]

private theorem detLayer2_eval {len m p b Qcol : Nat} (hlen : len = m * p)
    (v1 : Fin len → Bool) (v1_mp : Assign (m * p))
    (hv1_eq : ∀ u : Fin (m * p), v1 ⟨u.val, hlen ▸ u.isLt⟩ = v1_mp u)
    (v : Nat) (hv : v < b * (2 * b)) :
    ((detLayer2 len m p b Qcol hlen)[v]'(by rw [detLayer2_length]; exact hv)).eval v1 =
      decide (Int.toNat ((Qcol : Int) - (b : Int) + 1 + ((v % (2 * b) : Nat) : Int)) ≤
        weightOn (colSet m p b ⟨v / (2 * b),
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv (mul_comm b (2 * b)))⟩) v1_mp) := by
  unfold detLayer2
  rw [List.getElem_map, List.getElem_finRange, PosThrGate.eval_ofSubVars]
  rw [weightOn_map_fin_eq hlen _ _ (fun _ => rfl) v1 v1_mp hv1_eq]
  simp only [Fin.val_cast]

/-- **KP17 Theorem 12 Construction (`detDepth3Circuit`):** Explicit deterministic depth-3
majority circuit on `n ≥ 1` inputs with fan-in `k = max p (2 * b^2) ≤ 8 * n^{2/3}` (`[KP17-E1]`),
sorting `m ≤ b` padded blocks in Layer 1 and evaluating `[Q_col - b + 1 .. Q_col + b]` (`2 * b`
threshold gates per column `i : Fin b`) in Layer 2. -/
noncomputable def detDepth3Circuit (n : Nat) (hn : 1 ≤ n) :
    Σ k : Nat, PLift ((k : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3)) × MajDepth3 n k :=
  let b : Nat := max 1 (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3)))
  have hb1 : 1 ≤ b := le_max_left _ _
  let m₀ : Nat := (n + 2 * b ^ 2 - 1) / (2 * b ^ 2)
  have hb2_pos : 0 < 2 * b ^ 2 := by positivity
  have hm₀1 : 1 ≤ m₀ := Nat.div_pos (by omega) hb2_pos
  let q : Nat := b * m₀
  let p : Nat := 2 * q
  have hq1 : 1 ≤ q := by dsimp [q]; nlinarith only [hb1, hm₀1]
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  let m : Nat := (n + p - 1) / p
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hp1
  have hm_le_b : m ≤ b := by
    have hmp_le : n + p - 1 < (b + 1) * p := by
      have hb_mul : n ≤ b * p := by
        have hbp : b * p = m₀ * (2 * b ^ 2) := by dsimp [p, q]; ring
        have hdiv : m₀ * (2 * b ^ 2) + (n + 2 * b ^ 2 - 1) % (2 * b ^ 2) = n + 2 * b ^ 2 - 1 := by
          rw [mul_comm]; exact Nat.div_add_mod (n + 2 * b ^ 2 - 1) (2 * b ^ 2)
        have hmod : (n + 2 * b ^ 2 - 1) % (2 * b ^ 2) < 2 * b ^ 2 := Nat.mod_lt _ hb2_pos
        omega
      have hbp_add : (b + 1) * p = b * p + p := by ring
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hmp_le))
  let Qcol : Nat := m * m₀
  let k : Nat := max p (2 * b ^ 2)
  have hk_bound : (k : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn13_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hb_ge : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (b : ℝ) := by
      have : (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3)))
      exact le_trans (Nat.le_ceil _) this
    have hb_le : (b : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hceil_lt : (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hb_eq : b = Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3)) :=
        max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith only [hn13_ge1]))
      have hb_r : (b : ℝ) = (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) := by exact_mod_cast hb_eq
      linarith only [hb_r, hceil_lt, hn13_ge1]
    have hn23_eq : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hn13_le_23 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h2b2_le : (2 * (b : ℝ) ^ 2) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc 2 * (b : ℝ) ^ 2 ≤ 2 * (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
            nlinarith only [hb_le, hn13_ge1]
        _ = 8 * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
        _ = 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hn23_eq]
    have hp_le : (p : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hbp_nat : b * p ≤ n + 2 * b ^ 2 := by
        have hbp : b * p = m₀ * (2 * b ^ 2) := by dsimp [p, q]; ring
        have hdiv := Nat.div_mul_le_self (n + 2 * b ^ 2 - 1) (2 * b ^ 2)
        dsimp only [m₀] at hbp
        omega
      have hbp_r : (b : ℝ) * (p : ℝ) ≤ (n : ℝ) + 2 * (b : ℝ) ^ 2 := by exact_mod_cast hbp_nat
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hn_eq : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hdiv_n : (n : ℝ) / (b : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [div_le_iff₀ hb_pos]
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
            (b : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hb_ge (by positivity)
        linarith only [h1, hn_eq]
      have hp_div : (p : ℝ) ≤ (n : ℝ) / (b : ℝ) + 2 * (b : ℝ) := by
        have hmul_r : (b : ℝ) * (p : ℝ) ≤ ((n : ℝ) / (b : ℝ) + 2 * (b : ℝ)) * (b : ℝ) := by
          calc (b : ℝ) * (p : ℝ) ≤ (n : ℝ) + 2 * (b : ℝ) ^ 2 := hbp_r
            _ = ((n : ℝ) / (b : ℝ) + 2 * (b : ℝ)) * (b : ℝ) := by field_simp [hb_pos.ne']
        exact le_of_mul_le_mul_left (by linarith only [hmul_r]) hb_pos
      linarith only [hp_div, hdiv_n, hb_le, hn13_le_23]
    change ((max p (2 * b ^ 2) : Nat) : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3)
    rw [Nat.cast_max]
    push_cast
    exact max_le hp_le h2b2_le
  let layer1 : List (PosThrGate n) := detLayer1 n m p rfl
  have hl1_len : layer1.length = m * p := detLayer1_length n m p rfl
  let layer2 : List (PosThrGate layer1.length) := detLayer2 layer1.length m p b Qcol hl1_len
  have hl2_len : layer2.length = b * (2 * b) := detLayer2_length layer1.length m p b Qcol hl1_len
  let top : PosThrGate layer2.length := PosThrGate.majOfList (List.finRange layer2.length)
  ⟨k, ⟨hk_bound⟩, {
    layer1 := layer1
    layer2 := layer2
    top := top
    layer1_fanIn := by
      intro g hg
      dsimp only [layer1, detLayer1] at hg
      rw [List.mem_map] at hg
      rcases hg with ⟨u, _, rfl⟩
      rw [PosThrGate.totalWeight_ofSubVars]
      exact le_trans (card_blockSet_le hp1 _) (le_max_left _ _)
    layer2_fanIn := by
      intro g hg
      dsimp only [layer2, detLayer2] at hg
      rw [List.mem_map] at hg
      rcases hg with ⟨v, _, rfl⟩
      rw [PosThrGate.totalWeight_ofSubVars, Finset.card_map]
      have hv_lt : v.val / (2 * b) < b :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (mul_comm b (2 * b)))
      have hcol_le : (colSet m p b ⟨v.val / (2 * b), hv_lt⟩).card ≤ p := by
        have hp_eq : p = b * (2 * m₀) := by dsimp [p, q]; ring
        rw [hp_eq, card_colSet_eq hm₀1 hb1]
        exact Nat.mul_le_mul_right _ hm_le_b
      exact le_trans hcol_le (le_max_left _ _)
    top_fanIn := by
      dsimp only [top, PosThrGate.majOfList]
      rw [PosThrGate.totalWeight_ofVars, List.length_finRange, hl2_len]
      have : b * (2 * b) = 2 * b ^ 2 := by ring
      rw [this]
      exact le_max_right _ _
  }⟩

/-- **KP17 Theorem 12 (`O(n^{2/3})` Deterministic Depth-3 Majority Upper Bound):**
For every `n ≥ 1`, `detDepth3Circuit n hn` computes `majN n A` with zero errors on every
`A : Assign n`, with gate fan-in at most `8 * n^{2/3}`. -/
theorem theorem12_majDepth3_det_ub {n : Nat} (hn : 1 ≤ n) (A : Assign n) :
    (detDepth3Circuit n hn).2.2.eval A = majN n A := by
  let b : Nat := max 1 (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3)))
  have hb1 : 1 ≤ b := le_max_left _ _
  let m₀ : Nat := (n + 2 * b ^ 2 - 1) / (2 * b ^ 2)
  have hb2_pos : 0 < 2 * b ^ 2 := by positivity
  have hm₀1 : 1 ≤ m₀ := Nat.div_pos (by omega) hb2_pos
  let q : Nat := b * m₀
  let p : Nat := 2 * q
  have hq1 : 1 ≤ q := by dsimp [q]; nlinarith only [hb1, hm₀1]
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  let m : Nat := (n + p - 1) / p
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hp1
  have hm_le_b : m ≤ b := by
    have hmp_le : n + p - 1 < (b + 1) * p := by
      have hb_mul : n ≤ b * p := by
        have hbp : b * p = m₀ * (2 * b ^ 2) := by dsimp [p, q]; ring
        have hdiv : m₀ * (2 * b ^ 2) + (n + 2 * b ^ 2 - 1) % (2 * b ^ 2) = n + 2 * b ^ 2 - 1 := by
          rw [mul_comm]; exact Nat.div_add_mod (n + 2 * b ^ 2 - 1) (2 * b ^ 2)
        have hmod : (n + 2 * b ^ 2 - 1) % (2 * b ^ 2) < 2 * b ^ 2 := Nat.mod_lt _ hb2_pos
        omega
      have hbp_add : (b + 1) * p = b * p + p := by ring
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hmp_le))
  let Qcol : Nat := m * m₀
  let C := (detDepth3Circuit n hn).2.2
  have hexact_on_mm : ∀ A₀ : Assign n, IsMinterm n A₀ ∨ IsMaxterm n A₀ →
      C.eval A₀ = majN n A₀ := by
    intro A₀ hA₀
    let w : Fin m → Nat := fun j => weightOn (blockSet n p j) A₀ + (p - (blockSet n p j).card) / 2
    have hw_le : ∀ j : Fin m, w j ≤ p := by
      intro j
      have hwj := weightOn_le (blockSet n p j) A₀
      have hc := card_blockSet_le hp1 j
      dsimp only [w]; omega
    let v1 : Fin C.layer1.length → Bool := fun u => C.layer1[u].eval A₀
    have hv1_len : C.layer1.length = m * p := detLayer1_length n m p rfl
    have hv1_eq : ∀ (u : Fin C.layer1.length),
        v1 u = decide (u.val % p < w ⟨u.val / p,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_of_lt_of_eq u.isLt hv1_len) (mul_comm m p))⟩) := by
      intro u
      dsimp only [v1]
      rw [Fin.getElem_fin]
      exact detLayer1_eval n m p rfl hp1 A₀ u.val (hv1_len ▸ u.isLt)
    let v1_mp : Assign (m * p) := fun u => v1 ⟨u.val, by rw [hv1_len]; exact u.isLt⟩
    have hv1_mp_w : hammingWeight v1_mp = ∑ j : Fin m, w j := by
      have hpart : (Finset.univ.filter fun u : Fin (m * p) => v1_mp u = true) =
          (Finset.univ : Finset (Fin m)).biUnion fun j =>
            (Finset.univ.filter fun r : Fin p => r.val < w j).map
              ⟨fun r => ⟨j.val * p + r.val, by
                have hj := j.isLt; have hr := r.isLt; nlinarith only [hj, hr]⟩,
                fun a b' h => Fin.ext (Nat.add_left_cancel
                  (congrArg (Fin.val (n := m * p)) h))⟩ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · intro hu
          have huv := hv1_eq ⟨u.val, by rw [hv1_len]; exact u.isLt⟩
          change v1_mp u = _ at huv
          rw [hu, Eq.comm, decide_eq_true_iff] at huv
          let j : Fin m := ⟨u.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (mul_comm m p))⟩
          let r : Fin p := ⟨u.val % p, Nat.mod_lt _ hp1⟩
          refine ⟨j, r, huv, Fin.ext ?_⟩
          change (u.val / p) * p + u.val % p = u.val
          rw [mul_comm]; exact Nat.div_add_mod u.val p
        · rintro ⟨j, r, hrw, rfl⟩
          change v1 ⟨j.val * p + r.val, _⟩ = true
          rw [hv1_eq]
          rw [decide_eq_true_eq]
          have hdiv : (j.val * p + r.val) / p = j.val := by
            rw [add_comm, Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          have hmod : (j.val * p + r.val) % p = r.val := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          rw [hmod]
          simpa [show (⟨(j.val * p + r.val) / p, _⟩ : Fin m) = j from Fin.ext hdiv] using hrw
      unfold hammingWeight
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_map]
        trans (Finset.univ : Finset (Fin (w j))).card
        · refine Finset.card_bij
            (s := Finset.univ.filter fun r : Fin p => r.val < w j)
            (t := (Finset.univ : Finset (Fin (w j))))
            (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b' _ h => Fin.ext (congrArg (Fin.val (n := w j)) h)) ?_
          · intro t _
            have ht := t.isLt
            have hwj := hw_le j
            exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, Fin.ext rfl⟩
        · simp
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [Finset.mem_map] at h1 h2
        rcases h1 with ⟨r₁, _, hu1⟩
        rcases h2 with ⟨r₂, _, hu2⟩
        have hv1 : j₁.val * p + r₁.val = j₂.val * p + r₂.val :=
          congrArg Fin.val (hu1.trans hu2.symm)
        have hd : (j₁.val * p + r₁.val) / p = (j₂.val * p + r₂.val) / p := by rw [hv1]
        rw [add_comm, Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt r₁.isLt, Nat.zero_add,
          add_comm (j₂.val * p), Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt r₂.isLt,
          Nat.zero_add] at hd
        exact hne (Fin.ext hd)
    have hv1_mp_w_eq : hammingWeight v1_mp = hammingWeight A₀ + (m * p - n) / 2 := by
      rw [hv1_mp_w]
      dsimp only [w]
      rw [Finset.sum_add_distrib, sum_weightOn_blockSet hn hp1 A₀, sum_c1_blockSet_eq hn hq1]
    let Wcol : Fin b → Nat := fun i => weightOn (colSet m p b i) v1_mp
    have hsum_Wcol : (∑ i : Fin b, Wcol i) = hammingWeight v1_mp :=
      sum_weightOn_colSet hb1 v1_mp
    have hWcol_bds : ∀ i : Fin b,
        ((Qcol : Int) - (b : Int) ≤ (Wcol i : Int) ∧ (Wcol i : Int) ≤ (Qcol : Int) + (b : Int)) ∧
        (IsMinterm n A₀ → (Qcol : Int) - (b : Int) + 1 ≤ (Wcol i : Int)) := by
      intro i
      have hpart_i : Wcol i = ∑ j : Fin m,
          (Finset.univ.filter fun r : Fin p => r.val < w j ∧ r.val % b = i.val).card := by
        dsimp only [Wcol, weightOn]
        have hcol_filt :
            ((colSet m p b i).filter fun u => v1_mp u = true) =
              (Finset.univ : Finset (Fin m)).biUnion fun j =>
                (Finset.univ.filter fun r : Fin p => r.val < w j ∧ r.val % b = i.val).map
                  ⟨fun r => ⟨j.val * p + r.val, by
                    have hj := j.isLt; have hr := r.isLt; nlinarith only [hj, hr]⟩,
                    fun a b' h => Fin.ext (Nat.add_left_cancel
                      (congrArg (Fin.val (n := m * p)) h))⟩ := by
          ext u
          simp only [Finset.mem_filter, colSet, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          constructor
          · rintro ⟨hum, huv⟩
            have huv2 := hv1_eq ⟨u.val, by rw [hv1_len]; exact u.isLt⟩
            change v1_mp u = _ at huv2
            rw [huv, Eq.comm, decide_eq_true_iff] at huv2
            let j : Fin m :=
              ⟨u.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (mul_comm m p))⟩
            let r : Fin p := ⟨u.val % p, Nat.mod_lt _ hp1⟩
            have hp_div : b ∣ p := ⟨2 * m₀, by dsimp [p, q]; ring⟩
            have hrm : r.val % b = i.val := by
              change (u.val % p) % b = i.val
              rw [Nat.mod_mod_of_dvd u.val hp_div, hum]
            refine ⟨j, r, ⟨huv2, hrm⟩, Fin.ext ?_⟩
            change (u.val / p) * p + u.val % p = u.val
            rw [mul_comm]; exact Nat.div_add_mod u.val p
          · rintro ⟨j, r, ⟨hrw, hrm⟩, rfl⟩
            have hdiv : (j.val * p + r.val) / p = j.val := by
              rw [add_comm, Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
            have hmod : (j.val * p + r.val) % p = r.val := by
              rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
            have hmod_b : (j.val * p + r.val) % b = i.val := by
              have hre : j.val * p + r.val = r.val + b * (j.val * (2 * m₀)) := by
                dsimp [p, q]; ring
              rw [hre, Nat.add_mul_mod_self_left, hrm]
            refine ⟨hmod_b, ?_⟩
            change v1 ⟨j.val * p + r.val, _⟩ = true
            rw [hv1_eq, decide_eq_true_eq, hmod]
            simpa [show (⟨(j.val * p + r.val) / p, _⟩ : Fin m) = j from Fin.ext hdiv] using hrw
        rw [hcol_filt, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => Finset.card_map _
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro u h1 h2
          rw [Finset.mem_map] at h1 h2
          rcases h1 with ⟨r₁, _, hu1⟩
          rcases h2 with ⟨r₂, _, hu2⟩
          have hv1 : j₁.val * p + r₁.val = j₂.val * p + r₂.val :=
            congrArg Fin.val (hu1.trans hu2.symm)
          have hd : (j₁.val * p + r₁.val) / p = (j₂.val * p + r₂.val) / p := by rw [hv1]
          rw [add_comm, Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt r₁.isLt, Nat.zero_add,
            add_comm (j₂.val * p), Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt r₂.isLt,
            Nat.zero_add] at hd
          exact hne (Fin.ext hd)
      have hdiv_bp : b ∣ p := ⟨2 * m₀, by dsimp [p, q]; ring⟩
      have hsum_bds :
          (hammingWeight v1_mp : Int) - (m : Int) * ((b : Int) - 1) ≤ (b : Int) * (Wcol i : Int) ∧
            (b : Int) * (Wcol i : Int) ≤ (hammingWeight v1_mp : Int) + (m : Int) * ((b : Int) - 1) := by
        rw [hpart_i, hv1_mp_w]
        push_cast
        rw [Finset.mul_sum]
        have hlo := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          (block_col_prefix_count_bounds hb1 (hw_le j) hdiv_bp i).1
        have hhi := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          (block_col_prefix_count_bounds hb1 (hw_le j) hdiv_bp i).2
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlo
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hhi
        exact ⟨hlo, hhi⟩
      have hm_b_int : (m : Int) * ((b : Int) - 1) ≤ (b : Int) * ((b : Int) - 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_b) (by omega)
      have hb_Qcol : b * Qcol = m * q := by dsimp [Qcol, q]; ring
      have hb_Qcol_i : (b : Int) * (Qcol : Int) = (m : Int) * (q : Int) := by
        exact_mod_cast hb_Qcol
      have hmp_2mq : m * p = 2 * (m * q) := by dsimp [p]; ring
      have hdiv_mp : m * p + (n + p - 1) % p = n + p - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (n + p - 1) p
      have hmod_mp : (n + p - 1) % p < p := Nat.mod_lt _ hp1
      have hn_le_mp : n ≤ m * p := by omega
      have hmq_id : m * q = (n + 1) / 2 + (2 * (m * q) - n) / 2 := by omega
      have htot_bds : (b : Int) * (Qcol : Int) - 1 ≤ (hammingWeight v1_mp : Int) ∧
          (hammingWeight v1_mp : Int) ≤ (b : Int) * (Qcol : Int) := by
        rw [hv1_mp_w_eq, hmp_2mq]
        rcases hA₀ with hmin | hmax
        · have hw := (isMinterm_iff_hammingWeight hn A₀).mp hmin
          rw [hw, ← hmq_id, ← hb_Qcol]; omega
        · have hw := (isMaxterm_iff_hammingWeight hn A₀).mp hmax
          have hsub : (n - 1) / 2 + (2 * (m * q) - n) / 2 = m * q - 1 := by omega
          rw [hw, hsub, ← hb_Qcol]
          have hq1_pos : 1 ≤ b * Qcol := by rw [hb_Qcol]; nlinarith only [hm1, hq1]
          omega
      have hmul_b : (b : Int) * ((Qcol : Int) - (b : Int)) ≤ (b : Int) * (Wcol i : Int) ∧
          (b : Int) * (Wcol i : Int) ≤ (b : Int) * ((Qcol : Int) + (b : Int)) := by
        have hb_i : (1 : Int) ≤ (b : Int) := by exact_mod_cast hb1
        constructor
        · nlinarith only [hsum_bds.1, htot_bds.1, hm_b_int, hb_i]
        · nlinarith only [hsum_bds.2, htot_bds.2, hm_b_int, hb_i]
      have hb_pos_i : (0 : Int) < (b : Int) := by exact_mod_cast hb1
      have hbase : (Qcol : Int) - (b : Int) ≤ (Wcol i : Int) ∧ (Wcol i : Int) ≤ (Qcol : Int) + (b : Int) :=
        ⟨le_of_mul_le_mul_left hmul_b.1 hb_pos_i, le_of_mul_le_mul_left hmul_b.2 hb_pos_i⟩
      refine ⟨hbase, fun hmin => ?_⟩
      have hw := (isMinterm_iff_hammingWeight hn A₀).mp hmin
      have htot_eq : (hammingWeight v1_mp : Int) = (b : Int) * (Qcol : Int) := by
        rw [hv1_mp_w_eq, hw, hmp_2mq, ← hmq_id]
        exact_mod_cast hb_Qcol.symm
      have hmul_min : (b : Int) * ((Qcol : Int) - (b : Int) + 1) ≤ (b : Int) * (Wcol i : Int) := by
        nlinarith only [hsum_bds.1, htot_eq, hm_b_int, show (1 : Int) ≤ (b : Int) by exact_mod_cast hb1]
      exact le_of_mul_le_mul_left hmul_min hb_pos_i
    let v2 : Fin C.layer2.length → Bool := fun v => C.layer2[v].eval v1
    have hv2_len : C.layer2.length = b * (2 * b) :=
      detLayer2_length C.layer1.length m p b Qcol hv1_len
    have hcount2 :
        (List.finRange C.layer2.length).countP (fun v => v2 v) =
          ∑ i : Fin b, Int.toNat ((Wcol i : Int) - (Qcol : Int) + (b : Int)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      have hfin : ((List.finRange C.layer2.length).filter (fun v => v2 v)).toFinset.card =
          (Finset.univ.filter fun idx : Fin (b * (2 * b)) =>
            ((Qcol : Int) - (b : Int) + 1 + ((idx.val % (2 * b) : Nat) : Int) ≤
              (Wcol ⟨idx.val / (2 * b), Nat.div_lt_of_lt_mul
                (lt_of_lt_of_eq idx.isLt (mul_comm b (2 * b)))⟩ : Int))).card := by
        refine Finset.card_bij (fun v _ => ⟨v.val, by rw [← hv2_len]; exact v.isLt⟩) ?_ ?_ ?_
        · intro v hv
          have hv2 := (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
          dsimp only [v2] at hv2
          rw [Fin.getElem_fin] at hv2
          have hv_lt : v.val < b * (2 * b) := hv2_len ▸ v.isLt
          have hev := detLayer2_eval (Qcol := Qcol) hv1_len v1 v1_mp (fun _ => rfl) v.val hv_lt
          change ((C.layer2[v.val]'(v.isLt)).eval v1) = _ at hev
          rw [hev, decide_eq_true_eq] at hv2
          have hv2_i : (Qcol : Int) - (b : Int) + 1 + ((v.val % (2 * b) : Nat) : Int) ≤
              (Wcol ⟨v.val / (2 * b),
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv_lt (mul_comm b (2 * b)))⟩ : Int) :=
            le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hv2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2_i⟩
        · intro a _ b' _ hab
          exact Fin.ext (congrArg (Fin.val (n := b * (2 * b))) hab)
        · intro idx hidx
          have hidx_i := (Finset.mem_filter.mp hidx).2
          refine ⟨⟨idx.val, by rw [hv2_len]; exact idx.isLt⟩, ?_, Fin.ext rfl⟩
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨List.mem_finRange _, ?_⟩
          dsimp only [v2]
          rw [Fin.getElem_fin]
          have hev := detLayer2_eval (Qcol := Qcol) hv1_len v1 v1_mp (fun _ => rfl) idx.val idx.isLt
          change ((C.layer2[idx.val]'(by rw [hv2_len]; exact idx.isLt)).eval v1) = _ at hev
          rw [hev, decide_eq_true_eq]
          exact Int.toNat_le.mpr hidx_i
      rw [hfin, Finset.card_eq_sum_card_fiberwise
        (f := fun idx : Fin (b * (2 * b)) => (⟨idx.val / (2 * b),
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm b (2 * b)))⟩ : Fin b))
        (t := (Finset.univ : Finset (Fin b))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb2_pos' : 0 < 2 * b := by omega
      have hbij1 :
          ((Finset.univ.filter fun idx : Fin (b * (2 * b)) =>
              (Qcol : Int) - (b : Int) + 1 + ((idx.val % (2 * b) : Nat) : Int) ≤
                (Wcol ⟨idx.val / (2 * b), Nat.div_lt_of_lt_mul
                  (lt_of_lt_of_eq idx.isLt (mul_comm b (2 * b)))⟩ : Int)).filter fun idx =>
              (⟨idx.val / (2 * b), Nat.div_lt_of_lt_mul
                (lt_of_lt_of_eq idx.isLt (mul_comm b (2 * b)))⟩ : Fin b) = i).card =
            (Finset.univ.filter fun off : Fin (2 * b) =>
              (Qcol : Int) - (b : Int) + 1 + (off.val : Int) ≤ (Wcol i : Int)).card := by
        refine Finset.card_bij (fun idx _ => ⟨idx.val % (2 * b), Nat.mod_lt _ hb2_pos'⟩)
          ?_ ?_ ?_
        · intro idx hidx
          have h1 := Finset.mem_filter.mp hidx
          have h2 := (Finset.mem_filter.mp h1.1).2
          have hj_eq : (⟨idx.val / (2 * b), _⟩ : Fin b) = i := h1.2
          rw [hj_eq] at h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        · intro u₁ hu₁ u₂ hu₂ hmod
          have hj1 : u₁.val / (2 * b) = i.val := congrArg Fin.val (Finset.mem_filter.mp hu₁).2
          have hj2 : u₂.val / (2 * b) = i.val := congrArg Fin.val (Finset.mem_filter.mp hu₂).2
          have hm : u₁.val % (2 * b) = u₂.val % (2 * b) := congrArg Fin.val hmod
          have d1 := Nat.div_add_mod u₁.val (2 * b)
          have d2 := Nat.div_add_mod u₂.val (2 * b)
          rw [hj1] at d1; rw [hj2] at d2
          exact Fin.ext (by omega)
        · intro off hoff
          have hlt : i.val * (2 * b) + off.val < b * (2 * b) := by
            have hi := i.isLt; have ho := off.isLt; nlinarith only [hi, ho]
          let idx : Fin (b * (2 * b)) := ⟨i.val * (2 * b) + off.val, hlt⟩
          have hd : idx.val / (2 * b) = i.val := by
            change (i.val * (2 * b) + off.val) / (2 * b) = i.val
            rw [add_comm, Nat.add_mul_div_right _ _ hb2_pos', Nat.div_eq_of_lt off.isLt,
              Nat.zero_add]
          have hm : idx.val % (2 * b) = off.val := by
            change (i.val * (2 * b) + off.val) % (2 * b) = off.val
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt off.isLt]
          have ho2 := (Finset.mem_filter.mp hoff).2
          refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext hd⟩, Fin.ext hm⟩
          rw [hm, show (⟨idx.val / (2 * b), _⟩ : Fin b) = i from Fin.ext hd]
          exact ho2
      rw [hbij1]
      let c := Int.toNat ((Wcol i : Int) - (Qcol : Int) + (b : Int))
      have hbds := (hWcol_bds i).1
      have hc_le : c ≤ 2 * b := by dsimp only [c]; omega
      change _ = c
      rw [show c = (Finset.univ : Finset (Fin c)).card by simp]
      refine Finset.card_bij
        (s := Finset.univ.filter fun off : Fin (2 * b) =>
          (Qcol : Int) - (b : Int) + 1 + (off.val : Int) ≤ (Wcol i : Int))
        (t := (Finset.univ : Finset (Fin c)))
        (fun off hoff => ⟨off.val, by
          have ho := (Finset.mem_filter.mp hoff).2
          dsimp only [c]; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b' _ hab => Fin.ext (congrArg (Fin.val (n := c)) hab)) ?_
      · intro d _
        have hd := d.isLt
        have hdi : (Qcol : Int) - (b : Int) + 1 + (d.val : Int) ≤ (Wcol i : Int) := by
          dsimp only [c] at hd; omega
        exact ⟨⟨d.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩, Fin.ext rfl⟩
    have hcount2_int :
        ((List.finRange C.layer2.length).countP (fun v => v2 v) : Int) =
          (hammingWeight v1_mp : Int) - (b : Int) * (Qcol : Int) + (b : Int) ^ 2 := by
      rw [hcount2]
      push_cast
      have hterm : ∀ i : Fin b,
          ((Int.toNat ((Wcol i : Int) - (Qcol : Int) + (b : Int)) : Nat) : Int) =
            (Wcol i : Int) - (Qcol : Int) + (b : Int) := by
        intro i
        have hbds := (hWcol_bds i).1
        rw [Int.toNat_of_nonneg (by omega)]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsum_i : (∑ i : Fin b, (Wcol i : Int)) = (hammingWeight v1_mp : Int) := by
        exact_mod_cast hsum_Wcol
      rw [hsum_i]
      ring
    have htop_eq : C.eval A₀ = decide (b ^ 2 ≤ (List.finRange C.layer2.length).countP (fun v => v2 v)) := by
      change C.top.eval v2 = _
      have htop_def : C.top = PosThrGate.majOfList (List.finRange C.layer2.length) := rfl
      rw [htop_def, PosThrGate.eval_majOfList, List.length_finRange]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hb2_len : C.layer2.length = 2 * b ^ 2 := by rw [hv2_len]; ring
      constructor <;> intro h <;> omega
    have hhb : b * Qcol = m * q := by dsimp [Qcol, q]; ring
    have hmp_2mq : m * p = 2 * (m * q) := by dsimp [p]; ring
    have hdiv_mp : m * p + (n + p - 1) % p = n + p - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n + p - 1) p
    have hmod_mp : (n + p - 1) % p < p := Nat.mod_lt _ hp1
    have hn_le_mp : n ≤ m * p := by omega
    have hmq_id : m * q = (n + 1) / 2 + (2 * (m * q) - n) / 2 := by omega
    rw [htop_eq]
    rcases hA₀ with hmin | hmax
    · have hw := (isMinterm_iff_hammingWeight hn A₀).mp hmin
      have hmaj : majN n A₀ = true := hmin.1
      rw [hmaj, decide_eq_true_eq]
      have htot_eq : (hammingWeight v1_mp : Int) = (b : Int) * (Qcol : Int) := by
        rw [hv1_mp_w_eq, hw, hmp_2mq, ← hmq_id]
        exact_mod_cast hhb.symm
      have hcnt : ((List.finRange C.layer2.length).countP (fun v => v2 v) : Int) = (b : Int) ^ 2 := by
        rw [hcount2_int, htot_eq]; ring
      exact_mod_cast hcnt.ge
    · have hw := (isMaxterm_iff_hammingWeight hn A₀).mp hmax
      have hmaj : majN n A₀ = false := hmax.1
      rw [hmaj, decide_eq_false_iff_not, not_le]
      have hsub : (n - 1) / 2 + (2 * (m * q) - n) / 2 = m * q - 1 := by omega
      have htot_eq : (hammingWeight v1_mp : Int) = (b : Int) * (Qcol : Int) - 1 := by
        rw [hv1_mp_w_eq, hw, hmp_2mq, hsub, ← hhb]
        have hq1_pos : 1 ≤ b * Qcol := by rw [hhb]; nlinarith only [hm1, hq1]
        omega
      have hcnt : ((List.finRange C.layer2.length).countP (fun v => v2 v) : Int) = (b : Int) ^ 2 - 1 := by
        rw [hcount2_int, htot_eq]; ring
      exact_mod_cast (by omega : ((List.finRange C.layer2.length).countP (fun v => v2 v) : Int) < (b : Int) ^ 2)
  cases hmaj : majN n A
  · obtain ⟨A₀, hmax, hle⟩ := exists_maxterm_ge hn hmaj
    have hA₀ := hexact_on_mm A₀ (Or.inr hmax)
    have hmax_m : majN n A₀ = false := hmax.1
    rw [hmax_m] at hA₀
    by_contra hne
    have hAt : C.eval A = true := Bool.eq_true_of_not_eq_false hne
    have hA₀t : C.eval A₀ = true := C.eval_monotone hle hAt
    rw [hA₀t] at hA₀
    exact Bool.false_ne_true hA₀.symm
  · obtain ⟨A₀, hmin, hle⟩ := exists_minterm_le hn hmaj
    have hA₀ := hexact_on_mm A₀ (Or.inl hmin)
    have hmin_m : majN n A₀ = true := hmin.1
    rw [hmin_m] at hA₀
    exact C.eval_monotone hle hA₀

end Theorem12

end PNP.KP17DepthThreeRandomAndUBCore

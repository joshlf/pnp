/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cha07NOFRoundEliminationCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty Pointer Jumping Lower Bounds (`Cha07`, Theorems 1, 2, 3, 4 / 15, 16, 17)

Establishes the main multiparty Number-on-the-Forehead (NOF) pointer jumping communication lower
bounds of Amit Chakrabarti, *"Lower Bounds for Multi-Player Pointer Jumping"*, *CCC 2007*
(`https://doi.org/10.1109/CCC.2007.14`), full version ECCC TR07-014
(`https://eccc.weizmann.ac.il/report/2007/014/`), with zero black-box assumptions and zero
`MeasureTheory` imports:

1. **Concrete Entropy Constants & `MPJ_2` Base Case (`Section 1`):**
   - Proves `1 - H₂(1/3) ≥ 1/13` and `1 - H₂(1/6) ≥ 1/4`, and derives the two-player `MPJ_2`
     distributional communication lower bound `cha07_mpj2_lower_bound` from `Fact 14` (`Σ-INDEX`).
2. **Majority Amplification (`[Cha07-E2]`, `Section 2`):**
   - Refutes `7`-fold majority amplification (`binomTail7 (1/3) = 379/2187 > 1/6`), proves exact
     `9`-fold majority amplification (`binomTail9 (1/3) = 2851/19683 < 1/6` and monotonicity for
     `p ≤ 1/3` via a pure algebraic positive-polynomial identity), and constructs the parallel
     `9`-fold majority protocol `repeatMaj9` preserving `IsMyopic`, `IsConservative`, and
     `IsSplit km kc` over arbitrary output alphabets `Alph`.
3. **Boolean Pointer Jumping Lower Bounds (`Theorems 1 & 2` / `15 & 16`, `Section 3`):**
   - `cha07_theorem15_conservative_mpj_sixth` & `cha07_theorem15_conservative_mpj_third`:
     `Ω(n / k²)` randomized lower bound for conservative `k`-party `MPJ_k`.
   - `cha07_theorem16_myopic_mpj_sixth` & `cha07_theorem16_myopic_mpj_third`:
     `Ω(n / k)` randomized lower bound for myopic `k`-party `MPJ_k`.
4. **Non-Boolean Myopic Pointer Jumping Lower Bound (`Theorem 3` / `17`, `[Cha07-E3]`, `Section 4`):**
   - Defines `iterLog2`, exhibits explicit `[Cha07-E3]` failure witnesses at `L = 2` and `L = 6000`,
     and proves `cha07_theorem17_myopic_nonbool_mpj_sixth` (`> n · log₂^{(k-1)} n / 400`) and
     `cha07_theorem17_myopic_nonbool_mpj_third` (`> n · log₂^{(k-1)} n / 3600`) under the repaired
     tower floor `6400 ≤ iterLog2 (k - 1) n`.
5. **Hybrid `(k_m, k_c)`-Split Lower Bound (`Theorem 4`, `Section 5`):**
   - Proves `cha07_theorem4_split_mpj_sixth` and `cha07_theorem4_split_mpj_third`:
     `Ω(min(n / k_m, n / k_c²))` across all `(k_m, k_c)` splits (`k_m + k_c = k`), handling all
     boundary regimes (`k_m = 0`, `k_c = 0`, `k_c = 1`, and `k_m ≥ 1 ∧ k_c ≥ 2`).
-/

set_option autoImplicit false

namespace PNP.Cha07PointerJumpingBoundsTheorem

open scoped BigOperators
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.Cha07InfoCompressionCore
open PNP.Cha07NOFRoundEliminationCore

/-! ## Section 1: Concrete Binary Entropy Bounds and `MPJ_2` (`Σ-INDEX`) Base Case -/

section BaseCase

private theorem log2_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a / b) = log2 a - log2 b := by
  unfold log2; rw [Real.log_div ha.ne' hb.ne', sub_div]

/-- Exact rational lower bound on `1 - H₂(1/3)`: `1 / 13 ≤ 1 - H₂(1 / 3)` (via `3^39 < 2^62`). -/
theorem one_sub_binEntropy_third_ge : (1 / 13 : ℝ) ≤ 1 - binEntropy (1 / 3) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Real.log ((3 : ℝ) ^ 39) ≤ Real.log ((2 : ℝ) ^ 62) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  have hlog3 : log2 3 ≤ 62 / 39 := by
    unfold log2; rw [div_le_iff₀ hlog2]; push_cast at hpow; linarith
  have hH : binEntropy (1 / 3) = log2 3 - 2 / 3 := by
    unfold binEntropy negMulLog2
    simp only [show ¬((1 / 3 : ℝ) ≤ 0) by norm_num, show ¬((1 : ℝ) - 1 / 3 ≤ 0) by norm_num, ↓reduceIte]
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, log2_div_pos (by norm_num) (by norm_num),
      log2_div_pos (by norm_num) (by norm_num), log2_one, log2_two]
    ring
  linarith

/-- Exact rational lower bound on `1 - H₂(1/6)`: `1 / 4 ≤ 1 - H₂(1 / 6)` (via `6^12 < 5^10 · 2^9`). -/
theorem one_sub_binEntropy_sixth_ge : (1 / 4 : ℝ) ≤ 1 - binEntropy (1 / 6) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Real.log ((6 : ℝ) ^ 12) ≤ Real.log ((5 : ℝ) ^ 10 * (2 : ℝ) ^ 9) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hpow
  have hlog65 : 12 * log2 6 ≤ 10 * log2 5 + 9 := by
    unfold log2
    have hmul : 12 * Real.log 6 ≤ (10 * (Real.log 5 / Real.log 2) + 9) * Real.log 2 := by
      have : (10 * (Real.log 5 / Real.log 2) + 9) * Real.log 2 = 10 * Real.log 5 + 9 * Real.log 2 := by
        field_simp [hlog2.ne']
      rw [this]; push_cast at hpow; linarith
    have hdiv := (div_le_iff₀ hlog2).mpr hmul
    linarith [show 12 * (Real.log 6 / Real.log 2) = 12 * Real.log 6 / Real.log 2 by ring]
  have hH : binEntropy (1 / 6) = log2 6 - 5 / 6 * log2 5 := by
    unfold binEntropy negMulLog2
    simp only [show ¬((1 / 6 : ℝ) ≤ 0) by norm_num, show ¬((1 : ℝ) - 1 / 6 ≤ 0) by norm_num, ↓reduceIte]
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, log2_div_pos (by norm_num) (by norm_num),
      log2_div_pos (by norm_num) (by norm_num), log2_one]
    ring
  linarith

/-- **`MPJ_2` Distributional Communication Lower Bound (from `Cha07` `Fact 14` / `Σ-INDEX`):**
Any deterministic two-player NOF protocol `P` for `MPJ_2` over alphabet `Alph` (`2 ≤ |Alph|`) with
uniform error `detErr P U_2 ≤ ε ≤ 1 / 2` satisfies `(1 - H₂(ε)) · n · log₂ |Alph| ≤ sig 0`. -/
theorem cha07_mpj2_lower_bound {n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph] [Nonempty Alph]
    (hn : 0 < n) (hS : 2 ≤ Fintype.card Alph) {sig : Fin 1 → ℕ}
    (P : OneWayNOFDet 0 n Alph sig) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (herr : detErr P (mpjUnifDist 0 n Alph hn) ≤ ε) :
    (1 - binEntropy ε) * (n : ℝ) * log2 (Fintype.card Alph : ℝ) ≤ (sig 0 : ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let a₀ : Alph := Classical.arbitrary Alph
  let msg : (Fin n → Alph) → Fin (2 ^ sig 0) := fun g => P.msg0 (⟨0, hn⟩, Fin.elim0, g)
  let dec : Fin n → Fin (2 ^ sig 0) → Alph := fun i m =>
    P.out (i, Fin.elim0, fun _ => a₀) (fun q => castFinPow (congrArg sig (Fin.ext (by omega) : (0 : Fin 1) = q)) m)
  have heval : ∀ x : MPJInput 0 n Alph, P.eval x = dec x.1 (msg x.2.2) := fun x => by
    have hfs : x.2.1 = Fin.elim0 := funext fun s => Fin.elim0 s
    have hmsg : P.msg0 x = msg x.2.2 :=
      P.msg_nof 0 x (⟨0, hn⟩, Fin.elim0, x.2.2) _ (by unfold SameExcept; simp [hfs])
    have hout : P.out x (P.fullTrace x) = P.out (x.1, Fin.elim0, fun _ => a₀) (P.fullTrace x) :=
      P.out_nof x (x.1, Fin.elim0, fun _ => a₀) _ (by unfold SameExcept; simp [hfs])
    have htr : P.fullTrace x =
        fun q => castFinPow (congrArg sig (Fin.ext (by omega) : (0 : Fin 1) = q)) (msg x.2.2) := by
      funext q; have hq0 : q = 0 := Fin.ext (by omega); subst hq0; apply Fin.ext
      unfold OneWayNOFDet.fullTrace OneWayNOFDet.trace
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, castFinPow]
      rw [← hmsg]; unfold OneWayNOFDet.msg0
      exact congrArg (fun t => (P.msg 0 x t).val) (by funext _ h; exact absurd h (Nat.not_lt_zero _))
    unfold OneWayNOFDet.eval; rw [hout, htr]
  have h14 : (1 - binEntropy ε) * (n : ℝ) * log2 (Fintype.card Alph : ℝ) ≤
      log2 (Fintype.card (Fin (2 ^ sig 0)) : ℝ) := by
    refine cha07_fact14_sigma_index (M := Fin (2 ^ sig 0)) (by omega : 1 ≤ n) hS msg dec hε ?_
    refine le_trans (le_of_eq ?_) herr
    let e : MPJInput 0 n Alph ≃ Fin n × (Fin n → Alph) :=
      { toFun := fun x => (x.1, x.2.2), invFun := fun p => (p.1, Fin.elim0, p.2)
        left_inv := fun x => Prod.ext rfl (Prod.ext (funext fun s => Fin.elim0 s) rfl)
        right_inv := fun _ => rfl }
    have hcard : (Fintype.card (MPJInput 0 n Alph) : ℝ) =
        (n : ℝ) * (Fintype.card (Fin n → Alph) : ℝ) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hprob : ∀ x : MPJInput 0 n Alph, (mpjUnifDist 0 n Alph hn).prob x =
        (Fintype.card (MPJInput 0 n Alph) : ℝ)⁻¹ := fun x => by
      unfold mpjUnifDist; exact unifDist_prob x
    have hdet : detErr P (mpjUnifDist 0 n Alph hn) =
        (Fintype.card (MPJInput 0 n Alph) : ℝ)⁻¹ *
          ∑ x : MPJInput 0 n Alph, errInd (dec x.1 (msg x.2.2)) (x.2.2 x.1) := by
      unfold detErr expect; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [hprob x, heval x]; rfl
    rw [hdet, hcard, mul_inv,
      Fintype.sum_equiv e (fun x => errInd (dec x.1 (msg x.2.2)) (x.2.2 x.1))
        (fun p => errInd (dec p.1 (msg p.2)) (p.2 p.1)) (fun _ => rfl),
      Fintype.sum_prod_type]
    rw [div_eq_inv_mul, mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    unfold FinDist.probEvent; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
    rw [@unifDist_prob (Fin n → Alph) _ Fintype.decidablePiFintype _ g]
    unfold errInd; by_cases h : dec i (msg g) = g i <;> simp [h]
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, log2_pow, log2_two, mul_one] at h14
  exact h14

end BaseCase

/-! ## Section 2: `[Cha07-E2]` `7`-Fold Refutation & `9`-Fold Majority Amplification (`repeatMaj9`) -/

section MajorityAmplification

/-- Exact tail probability `Pr[Bin(7, p) ≥ 4]` of `7`-fold majority voting. -/
def binomTail7 (p : ℝ) : ℝ :=
  35 * p ^ 4 * (1 - p) ^ 3 + 21 * p ^ 5 * (1 - p) ^ 2 + 7 * p ^ 6 * (1 - p) + p ^ 7

/-- Exact tail probability `Pr[Bin(9, p) ≥ 5]` of `9`-fold majority voting. -/
def binomTail9 (p : ℝ) : ℝ :=
  126 * p ^ 5 * (1 - p) ^ 4 + 84 * p ^ 6 * (1 - p) ^ 3 + 36 * p ^ 7 * (1 - p) ^ 2 +
    9 * p ^ 8 * (1 - p) + p ^ 9

/-- **`[Cha07-E2]` `7`-Fold Majority Failure Witness:** `Pr[Bin(7, 1/3) ≥ 4] = 379 / 2187 > 1 / 6`. -/
theorem cha07_e2_majority7_fails :
    binomTail7 (1 / 3) = 379 / 2187 ∧ (1 / 6 : ℝ) < binomTail7 (1 / 3) := by
  unfold binomTail7; constructor <;> norm_num

/-- **`[Cha07-E2]` `9`-Fold Majority Success at `p = 1/3`:** `Pr[Bin(9, 1/3) ≥ 5] = 2851 / 19683 < 1 / 6`. -/
theorem cha07_e2_majority9_at_third :
    binomTail9 (1 / 3) = 2851 / 19683 ∧ binomTail9 (1 / 3) < 1 / 6 := by
  unfold binomTail9; constructor <;> norm_num

/-- Pure algebraic upper bound `binomTail9 p ≤ 2851 / 19683` for all `0 ≤ p ≤ 1 / 3` (zero calculus). -/
theorem binomTail9_le_of_le_third {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    binomTail9 p ≤ 2851 / 19683 := by
  let q : ℝ := 1 / 3 - p
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hid : 2851 / 19683 - binomTail9 p =
      (224 / 9) * q ^ 5 + (224 / 9) * q ^ 6 + 16 * q ^ 7 + 6 * q ^ 8 + q ^ 9 +
      (1120 / 9) * p * q ^ 4 + (448 / 3) * p * q ^ 5 + 112 * p * q ^ 6 + 48 * p * q ^ 7 + 9 * p * q ^ 8 +
      (2240 / 9) * p ^ 2 * q ^ 3 + (1120 / 3) * p ^ 2 * q ^ 4 + 336 * p ^ 2 * q ^ 5 + 168 * p ^ 2 * q ^ 6 +
        36 * p ^ 2 * q ^ 7 +
      (2240 / 9) * p ^ 3 * q ^ 2 + (4480 / 9) * p ^ 3 * q ^ 3 + 560 * p ^ 3 * q ^ 4 + 336 * p ^ 3 * q ^ 5 +
        84 * p ^ 3 * q ^ 6 +
      (1120 / 9) * p ^ 4 * q + (1120 / 3) * p ^ 4 * q ^ 2 + 560 * p ^ 4 * q ^ 3 + 420 * p ^ 4 * q ^ 4 +
        126 * p ^ 4 * q ^ 5 := by
    unfold binomTail9; dsimp only [q]; ring
  have hnn : 0 ≤ 2851 / 19683 - binomTail9 p := by rw [hid]; positivity
  linarith

/-- Majority vote over `9` outcomes in an arbitrary alphabet `Alph` (defaults to `a₀` if no symbol
appears at least `5` times). -/
def maj9 {Alph : Type} [DecidableEq Alph] (a₀ : Alph) (v : Fin 9 → Alph) : Alph :=
  match (List.finRange 9).find? (fun r => decide (5 ≤ (Finset.univ.filter (fun s : Fin 9 => v s = v r)).card)) with
  | some r => v r
  | none => a₀

/-- If at least `5` of the `9` coordinates equal `a`, then `maj9 a₀ v = a`. -/
theorem maj9_eq_of_five {Alph : Type} [DecidableEq Alph] (a₀ : Alph) (v : Fin 9 → Alph) (a : Alph)
    (h5 : 5 ≤ (Finset.univ.filter (fun s : Fin 9 => v s = a)).card) : maj9 a₀ v = a := by
  unfold maj9
  let pred : Fin 9 → Bool := fun r => decide (5 ≤ (Finset.univ.filter (fun s : Fin 9 => v s = v r)).card)
  cases hfind : (List.finRange 9).find? pred with
  | none =>
      have hne : (Finset.univ.filter (fun s : Fin 9 => v s = a)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨r₀, hr₀⟩ := hne
      have hvr : v r₀ = a := (Finset.mem_filter.mp hr₀).2
      have hfalse := List.find?_eq_none.mp hfind r₀ (List.mem_finRange r₀)
      have htrue : pred r₀ = true := by simp [pred, hvr, h5]
      exact absurd htrue hfalse
  | some r =>
      have hpr : 5 ≤ (Finset.univ.filter (fun s : Fin 9 => v s = v r)).card := by
        simpa [pred] using List.find?_some hfind
      by_contra hne
      have hdisj : Disjoint (Finset.univ.filter (fun s : Fin 9 => v s = a))
          (Finset.univ.filter (fun s : Fin 9 => v s = v r)) := by
        rw [Finset.disjoint_filter]; intro s _ ha hr; exact hne (hr.symm.trans ha)
      have hle : (Finset.univ.filter (fun s : Fin 9 => v s = a) ∪
          Finset.univ.filter (fun s : Fin 9 => v s = v r)).card ≤ 9 := by
        have := Finset.card_le_univ (Finset.univ.filter (fun s : Fin 9 => v s = a) ∪
          Finset.univ.filter (fun s : Fin 9 => v s = v r))
        simpa [Fintype.card_fin] using this
      rw [Finset.card_union_of_disjoint hdisj] at hle; omega

private theorem errInd_maj9_le {Alph : Type} [DecidableEq Alph] (a₀ : Alph) (v : Fin 9 → Alph) (a : Alph) :
    errInd (maj9 a₀ v) a ≤
      if 5 ≤ (Finset.univ.filter (fun r : Fin 9 => v r ≠ a)).card then 1 else 0 := by
  by_cases hbad : 5 ≤ (Finset.univ.filter (fun r : Fin 9 => v r ≠ a)).card
  · simp only [hbad, ↓reduceIte]; unfold errInd; split_ifs <;> norm_num
  · simp only [hbad, ↓reduceIte]
    have hcomp : (Finset.univ.filter (fun r : Fin 9 => v r = a)).card +
        (Finset.univ.filter (fun r : Fin 9 => v r ≠ a)).card = 9 := by
      have hdisj : Disjoint (Finset.univ.filter (fun r : Fin 9 => v r = a))
          (Finset.univ.filter (fun r : Fin 9 => v r ≠ a)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj,
        show Finset.univ.filter (fun r : Fin 9 => v r = a) ∪ Finset.univ.filter (fun r : Fin 9 => v r ≠ a) =
          Finset.univ by ext r; simp [em],
        Finset.card_univ, Fintype.card_fin]
    have hgood : 5 ≤ (Finset.univ.filter (fun r : Fin 9 => v r = a)).card := by omega
    rw [maj9_eq_of_five a₀ v a hgood]; unfold errInd; simp

private noncomputable def packVec9 (ℓ : ℕ) : (Fin 9 → Fin (2 ^ ℓ)) ≃ Fin (2 ^ (9 * ℓ)) :=
  Fintype.equivOfCardEq (by simp [← pow_mul, mul_comm])

/-- Parallel `9`-fold majority composition of `9` deterministic one-way NOF protocols. -/
noncomputable def parMaj9 {m n : ℕ} {Alph : Type} [DecidableEq Alph] {sig : Fin (m + 1) → ℕ}
    (a₀ : Alph) (Ps : Fin 9 → OneWayNOFDet m n Alph sig) :
    OneWayNOFDet m n Alph (fun p => 9 * sig p) where
  msg p x tr :=
    packVec9 (sig p) fun r => (Ps r).msg p x fun q hq => (packVec9 (sig q)).symm (tr q hq) r
  out x tr :=
    maj9 a₀ fun r => (Ps r).out x fun q => (packVec9 (sig q)).symm (tr q) r
  msg_nof p x y _ hxy := congrArg (packVec9 (sig p)) (funext fun r => (Ps r).msg_nof p x y _ hxy)
  out_nof x y _ hxy := congrArg (maj9 a₀) (funext fun r => (Ps r).out_nof x y _ hxy)

/-- Exact evaluation of `parMaj9`: majority vote of the `9` component outputs. -/
theorem parMaj9_eval {m n : ℕ} {Alph : Type} [DecidableEq Alph] {sig : Fin (m + 1) → ℕ}
    (a₀ : Alph) (Ps : Fin 9 → OneWayNOFDet m n Alph sig) (x : MPJInput m n Alph) :
    (parMaj9 a₀ Ps).eval x = maj9 a₀ (fun r => (Ps r).eval x) := by
  have htr : ∀ (k : ℕ) (hk : k ≤ m + 1) (q : Fin (m + 1)) (hq : q.val < k) (r : Fin 9),
      (packVec9 (sig q)).symm ((parMaj9 a₀ Ps).trace k hk x q hq) r = (Ps r).trace k hk x q hq := by
    intro k; induction k with
    | zero => intro _ _ hq; exact absurd hq (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk q hq r
        by_cases hlt : q.val < k
        · conv_lhs => unfold OneWayNOFDet.trace
          conv_rhs => unfold OneWayNOFDet.trace
          simp only [hlt, ↓reduceDIte]; exact ih (Nat.le_of_succ_le hk) q hlt r
        · have hqk : q = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega); subst hqk
          conv_lhs => unfold OneWayNOFDet.trace
          conv_rhs => unfold OneWayNOFDet.trace
          simp only [lt_self_iff_false, ↓reduceDIte]
          have hcast : castFinPow (congrArg (fun p => 9 * sig p) (rfl : (⟨k, hk⟩ : Fin (m + 1)) = ⟨k, hk⟩))
              ((parMaj9 a₀ Ps).msg ⟨k, hk⟩ x ((parMaj9 a₀ Ps).trace k (Nat.le_of_succ_le hk) x)) =
              (parMaj9 a₀ Ps).msg ⟨k, hk⟩ x ((parMaj9 a₀ Ps).trace k (Nat.le_of_succ_le hk) x) :=
            Fin.ext rfl
          have hcast2 : castFinPow (congrArg sig (rfl : (⟨k, hk⟩ : Fin (m + 1)) = ⟨k, hk⟩))
              ((Ps r).msg ⟨k, hk⟩ x ((Ps r).trace k (Nat.le_of_succ_le hk) x)) =
              (Ps r).msg ⟨k, hk⟩ x ((Ps r).trace k (Nat.le_of_succ_le hk) x) := Fin.ext rfl
          rw [hcast, hcast2]; dsimp only [parMaj9]; rw [(packVec9 _).symm_apply_apply]
          congr 1; funext q' hq'; exact ih (Nat.le_of_succ_le hk) q' hq' r
  unfold OneWayNOFDet.eval OneWayNOFDet.fullTrace; dsimp only [parMaj9]
  congr 1; funext r; congr 1; funext q; exact htr (m + 1) le_rfl q q.isLt r

/-- `parMaj9` preserves `IsMyopic`. -/
theorem parMaj9_isMyopic {m n : ℕ} {Alph : Type} [DecidableEq Alph] {sig : Fin (m + 1) → ℕ}
    (a₀ : Alph) (Ps : Fin 9 → OneWayNOFDet m n Alph sig) (h : ∀ r, IsMyopic (Ps r)) :
    IsMyopic (parMaj9 a₀ Ps) :=
  ⟨fun p x y _ hxy => congrArg (packVec9 (sig p)) (funext fun r => (h r).1 p x y _ hxy),
   fun x y _ hxy => congrArg (maj9 a₀) (funext fun r => (h r).2 x y _ hxy)⟩

/-- `parMaj9` preserves `IsConservative`. -/
theorem parMaj9_isConservative {m n : ℕ} {Alph : Type} [DecidableEq Alph] {sig : Fin (m + 1) → ℕ}
    (a₀ : Alph) (Ps : Fin 9 → OneWayNOFDet m n Alph sig) (h : ∀ r, IsConservative (Ps r)) :
    IsConservative (parMaj9 a₀ Ps) :=
  ⟨fun p x y _ hxy => congrArg (packVec9 (sig p)) (funext fun r => (h r).1 p x y _ hxy),
   fun x y _ hxy => congrArg (maj9 a₀) (funext fun r => (h r).2 x y _ hxy)⟩

/-- `parMaj9` preserves `IsSplit km kc`. -/
theorem parMaj9_isSplit {m n : ℕ} {Alph : Type} [DecidableEq Alph] {sig : Fin (m + 1) → ℕ}
    (a₀ : Alph) {km kc : ℕ} (Ps : Fin 9 → OneWayNOFDet m n Alph sig) (h : ∀ r, IsSplit km kc (Ps r)) :
    IsSplit km kc (parMaj9 a₀ Ps) :=
  ⟨(h 0).1,
   fun p x y _ hp hxy => congrArg (packVec9 (sig p)) (funext fun r => (h r).2.1 p x y _ hp hxy),
   fun p x y _ hp hxy => congrArg (packVec9 (sig p)) (funext fun r => (h r).2.2.1 p x y _ hp hxy),
   fun hlt x y _ hxy => congrArg (maj9 a₀) (funext fun r => (h r).2.2.2.1 hlt x y _ hxy),
   fun hle x y _ hxy => congrArg (maj9 a₀) (funext fun r => (h r).2.2.2.2 hle x y _ hxy)⟩

private abbrev RDist := PNP.RandomizedQueryAndCommCore.FinDist

private def iidVec {α : Type} (R : RDist α) : ∀ k : ℕ, RDist (Fin k → α)
  | 0 => PNP.RandomizedQueryAndCommCore.FinDist.pure Fin.elim0
  | k + 1 => (R.prod (iidVec R k)).map fun p => Fin.cons p.1 p.2

private def binomTailRec : ℕ → ℕ → ℝ → ℝ
  | 0, t, _ => if t = 0 then 1 else 0
  | _ + 1, 0, _ => 1
  | k + 1, t + 1, p => p * binomTailRec k t p + (1 - p) * binomTailRec k (t + 1) p

private theorem binomTailRec_zero_right (k : ℕ) (p : ℝ) : binomTailRec k 0 p = 1 := by
  cases k <;> simp [binomTailRec]

private theorem binomTailRec_9_5 (p : ℝ) : binomTailRec 9 5 p = binomTail9 p := by
  simp only [binomTailRec, binomTail9]; norm_num; ring

private theorem rdist_expect_const {α : Type} (R : RDist α) (c : ℝ) : R.expect (fun _ => c) = c := by
  unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
  have haux : ∀ L : List (ℝ × α), (L.map fun e => e.1 * c).sum = (L.map Prod.fst).sum * c := fun L => by
    induction L with | nil => simp | cons e rest ih => simp [ih, add_mul]
  rw [haux, R.sum_one, one_mul]

private theorem rdist_expect_ite {α : Type} (R : RDist α) (bad : α → Bool) (c₁ c₂ : ℝ) :
    R.expect (fun a => if bad a then c₁ else c₂) =
      R.expect (fun a => if bad a then 1 else 0) * c₁ +
        (1 - R.expect (fun a => if bad a then 1 else 0)) * c₂ := by
  have hpt : ∀ a : α, (if bad a then c₁ else c₂) =
      (if bad a then (1 : ℝ) else 0) * (c₁ - c₂) + c₂ := fun a => by cases bad a <;> simp
  have hlin : ∀ (L : List (ℝ × α)), (L.map fun e => e.1 * (if bad e.2 then c₁ else c₂)).sum =
      (L.map fun e => e.1 * (if bad e.2 then (1 : ℝ) else 0)).sum * (c₁ - c₂) +
        (L.map Prod.fst).sum * c₂ := fun L => by
    induction L with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih, hpt e.2]; ring
  unfold PNP.RandomizedQueryAndCommCore.FinDist.expect; rw [hlin R.entries, R.sum_one]; ring

private theorem iidVec_expect_tail {α : Type} (R : RDist α) (bad : α → Bool) :
    ∀ (k t : ℕ),
      (iidVec R k).expect (fun v =>
        if t ≤ (Finset.univ.filter (fun r : Fin k => bad (v r) = true)).card then (1 : ℝ) else 0) =
      binomTailRec k t (R.expect fun a => if bad a then 1 else 0)
  | 0, t => by simp [iidVec, binomTailRec]
  | k + 1, 0 => by simp [binomTailRec_zero_right, rdist_expect_const]
  | k + 1, t + 1 => by
      dsimp only [iidVec]
      rw [PNP.RandomizedQueryAndCommCore.FinDist.expect_map,
        PNP.RandomizedQueryAndCommCore.FinDist.expect_prod]
      have hcard : ∀ (a : α) (v : Fin k → α),
          (Finset.univ.filter (fun r : Fin (k + 1) =>
            bad (Fin.cons (α := fun _ => α) a v r) = true)).card =
          (if bad a = true then 1 else 0) +
            (Finset.univ.filter (fun r : Fin k => bad (v r) = true)).card := fun a v => by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ]; congr 1
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hstep : ∀ a : α, (iidVec R k).expect (fun v =>
            if t + 1 ≤ (Finset.univ.filter (fun r : Fin (k + 1) =>
                bad (Fin.cons (α := fun _ => α) a v r) = true)).card
            then (1 : ℝ) else 0) =
          if bad a then binomTailRec k t (R.expect fun x => if bad x then 1 else 0)
          else binomTailRec k (t + 1) (R.expect fun x => if bad x then 1 else 0) := fun a => by
        cases ha : bad a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have heq : (fun v : Fin k → α =>
              if t + 1 ≤ (Finset.univ.filter (fun r : Fin (k + 1) =>
                  bad (Fin.cons (α := fun _ => α) a v r) = true)).card
              then (1 : ℝ) else 0) =
            (fun v : Fin k → α =>
              if t + 1 ≤ (Finset.univ.filter (fun r : Fin k => bad (v r) = true)).card
              then 1 else 0) :=
            funext fun v => by rw [hcard a v, ha]; simp
          rw [heq]; exact iidVec_expect_tail R bad k (t + 1)
        · simp only [↓reduceIte]
          have heq : (fun v : Fin k → α =>
              if t + 1 ≤ (Finset.univ.filter (fun r : Fin (k + 1) =>
                  bad (Fin.cons (α := fun _ => α) a v r) = true)).card
              then (1 : ℝ) else 0) =
            (fun v : Fin k → α =>
              if t ≤ (Finset.univ.filter (fun r : Fin k => bad (v r) = true)).card
              then 1 else 0) :=
            funext fun v => by
              rw [hcard a v, ha]; simp only [↓reduceIte, Nat.add_comm 1, Nat.succ_le_succ_iff]
          rw [heq]; exact iidVec_expect_tail R bad k t
      simp_rw [hstep]; rw [rdist_expect_ite]; rfl

/-- **`[Cha07-E2]` `9`-Fold Majority Error Amplification (`1/3 → 2851/19683 < 1/6`):**
Amplifies any randomized one-way NOF protocol `R` in a `parMaj9`-closed subclass `Class` from
worst-case error `≤ 1 / 3` to worst-case error `≤ 2851 / 19683 < 1 / 6`, multiplying every player's
message length by `9`. -/
theorem cha07_e2_amplify_third_to_sixth {m n : ℕ} {Alph : Type} [DecidableEq Alph] [Nonempty Alph]
    {sig : Fin (m + 1) → ℕ}
    {Class : ∀ {sig' : Fin (m + 1) → ℕ}, OneWayNOFDet m n Alph sig' → Prop}
    (hclosed : ∀ (a₀ : Alph) (Ps : Fin 9 → OneWayNOFDet m n Alph sig),
      (∀ r, Class (Ps r)) → Class (parMaj9 a₀ Ps))
    (R : RandNOF m n Alph sig Class) (hR : ∀ x, randInputErr R x ≤ 1 / 3) :
    ∃ R9 : RandNOF m n Alph (fun p => 9 * sig p) Class,
      ∀ x, randInputErr R9 x ≤ 2851 / 19683 := by
  let a₀ : Alph := Classical.arbitrary Alph
  let R9 : RandNOF m n Alph (fun p => 9 * sig p) Class :=
    (iidVec R 9).map fun Ps => ⟨parMaj9 a₀ (fun r => (Ps r).val), hclosed a₀ _ (fun r => (Ps r).property)⟩
  refine ⟨R9, fun x => ?_⟩
  unfold randInputErr; dsimp only [R9]; rw [PNP.RandomizedQueryAndCommCore.FinDist.expect_map]
  let bad : { P : OneWayNOFDet m n Alph sig // Class P } → Bool :=
    fun P => decide (P.val.eval x ≠ mpjEval x)
  have hbad_eq : R.expect (fun P => if bad P then (1 : ℝ) else 0) = randInputErr R x := by
    unfold randInputErr PNP.RandomizedQueryAndCommCore.FinDist.expect; congr 1
    apply List.map_congr_left; intro e _
    dsimp only [bad, errInd]; by_cases h : e.2.val.eval x = mpjEval x <;> simp [h]
  have hp0 : 0 ≤ randInputErr R x := by
    rw [← hbad_eq]
    exact le_trans (by rw [rdist_expect_const])
      (PNP.RandomizedQueryAndCommCore.FinDist.expect_le_expect R (f := fun _ => 0)
        (fun e _ => by cases bad e.2 <;> norm_num))
  have hle : (iidVec R 9).expect (fun Ps => errInd ((parMaj9 a₀ (fun r => (Ps r).val)).eval x) (mpjEval x)) ≤
      (iidVec R 9).expect (fun Ps =>
        if 5 ≤ (Finset.univ.filter (fun r : Fin 9 => bad (Ps r) = true)).card then (1 : ℝ) else 0) :=
    PNP.RandomizedQueryAndCommCore.FinDist.expect_le_expect (iidVec R 9) fun e _ => by
      rw [parMaj9_eval]; simpa [bad] using errInd_maj9_le a₀ (fun r => (e.2 r).val.eval x) (mpjEval x)
  refine le_trans hle ?_
  rw [iidVec_expect_tail R bad 9 5, binomTailRec_9_5, hbad_eq]
  exact binomTail9_le_of_le_third hp0 (hR x)

end MajorityAmplification

/-! ## Section 3: Boolean Conservative & Myopic Lower Bounds (`Theorems 1 & 2` / `15 & 16`) -/

section BooleanBounds

private theorem conservative_round_elim_iter {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) (sig : Fin (m + 1) → ℕ) (P : OneWayNOFDet m n Bool sig) (_ : IsConservative P)
      (ε : ℝ) (_ : detErr P (mpjUnifDist m n Bool hn) ≤ ε),
      ∃ (sig0 : Fin 1 → ℕ) (Q : OneWayNOFDet 0 n Bool sig0),
        IsConservative Q ∧ sig0 0 ≤ P.cost ∧
        detErr Q (mpjUnifDist 0 n Bool hn) ≤ ε + (m : ℝ) * Real.sqrt ((P.cost : ℝ) / (n : ℝ))
  | 0, sig, P, hcons, ε, herr =>
      ⟨sig, P, hcons, by simp [OneWayNOFDet.cost], by simpa using herr⟩
  | m + 1, sig, P, hcons, ε, herr => by
      obtain ⟨Q1, hQ1c, hQ1e⟩ := cha07_lemma12_conservative hn P hcons herr
      have hcost_eq : Q1.cost = P.cost := by
        unfold OneWayNOFDet.cost cons0Sig
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Fin.succ_zero_eq_one]; ring
      have hsig0_le : (sig 0 : ℝ) ≤ (P.cost : ℝ) := by
        exact_mod_cast (Finset.single_le_sum (f := sig) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 2))) :
          sig 0 ≤ ∑ p, sig p)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq_le : Real.sqrt ((sig 0 : ℝ) / (n : ℝ)) ≤ Real.sqrt ((P.cost : ℝ) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsig0_le hn_pos.le)
      obtain ⟨sig0, Q0, hQ0c, hQ0cost, hQ0e⟩ := conservative_round_elim_iter hn m _ Q1 hQ1c
        (ε + Real.sqrt ((P.cost : ℝ) / (n : ℝ))) (le_trans hQ1e (by linarith))
      refine ⟨sig0, Q0, hQ0c, hcost_eq ▸ hQ0cost, ?_⟩
      rw [hcost_eq] at hQ0e; push_cast; linarith

/-- **`Cha07` `Theorem 2` / `Theorem 15` (Error `≤ 1 / 6`, Conservative `MPJ_k` `Ω(n / k²)`):**
Every randomized conservative `(m + 2)`-party one-way NOF protocol solving Boolean `MPJ_{m+2}` with
worst-case error `≤ 1 / 6` communicates strictly more than `n / (36 · (m + 2)²)` bits. -/
theorem cha07_theorem15_conservative_mpj_sixth {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (R : RandNOF m n Bool sig IsConservative) (hR : ∀ x, randInputErr R x ≤ 1 / 6) :
    (n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ) ^ 2) < (∑ p : Fin (m + 1), sig p : ℝ) := by
  let _ : Nonempty { P : OneWayNOFDet m n Bool sig // IsConservative P } :=
    ⟨⟨constNOFDet sig false, constNOFDet_isConservative sig false⟩⟩
  obtain ⟨P, hPc, hPe⟩ := yao_minimax_easy hn R hR (mpjUnifDist m n Bool hn)
  obtain ⟨sig0, Q0, _, hQ0cost, hQ0e⟩ := conservative_round_elim_iter hn m sig P hPc (1 / 6) hPe
  by_contra hle; push Not at hle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hC : (P.cost : ℝ) ≤ (n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ) ^ 2) := by
    simpa [OneWayNOFDet.cost] using hle
  have hdiv : (P.cost : ℝ) / (n : ℝ) ≤ (1 / (6 * ((m + 2 : ℕ) : ℝ))) ^ 2 := by
    rw [div_le_iff₀ hn_pos]; calc
      (P.cost : ℝ) ≤ (n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ) ^ 2) := hC
      _ = (1 / (6 * ((m + 2 : ℕ) : ℝ))) ^ 2 * (n : ℝ) := by field_simp [hk_pos.ne']; ring
  have hsqrt : Real.sqrt ((P.cost : ℝ) / (n : ℝ)) ≤ 1 / (6 * ((m + 2 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (6 * ((m + 2 : ℕ) : ℝ)))]
    exact Real.sqrt_le_sqrt hdiv
  have hm_le : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 2)
  have hm_mul : (m : ℝ) * Real.sqrt ((P.cost : ℝ) / (n : ℝ)) ≤ 1 / 6 := calc
    (m : ℝ) * Real.sqrt ((P.cost : ℝ) / (n : ℝ))
      ≤ ((m + 2 : ℕ) : ℝ) * (1 / (6 * ((m + 2 : ℕ) : ℝ))) :=
        mul_le_mul hm_le hsqrt (Real.sqrt_nonneg _) hk_pos.le
    _ = 1 / 6 := by field_simp [hk_pos.ne']
  have hbase := cha07_mpj2_lower_bound hn (by simp : 2 ≤ Fintype.card Bool) Q0
    (ε := 1 / 3) (by norm_num) (by linarith)
  simp only [Fintype.card_bool, Nat.cast_ofNat, log2_two, mul_one] at hbase
  have hsig0_le : (sig0 0 : ℝ) ≤ (P.cost : ℝ) := by exact_mod_cast hQ0cost
  have hk2 : (4 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    nlinarith
  have hC_small : (P.cost : ℝ) ≤ (n : ℝ) / 144 := le_trans hC (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  nlinarith [one_sub_binEntropy_third_ge]

/-- **`Cha07` `Theorem 2` / `Theorem 15` (Error `≤ 1 / 3`, Conservative `MPJ_k` `Ω(n / k²)`):**
Every randomized conservative `(m + 2)`-party one-way NOF protocol solving Boolean `MPJ_{m+2}` with
worst-case error `≤ 1 / 3` communicates strictly more than `n / (324 · (m + 2)²)` bits (`[Cha07-E2]`). -/
theorem cha07_theorem15_conservative_mpj_third {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (R : RandNOF m n Bool sig IsConservative) (hR : ∀ x, randInputErr R x ≤ 1 / 3) :
    (n : ℝ) / (324 * ((m + 2 : ℕ) : ℝ) ^ 2) < (∑ p : Fin (m + 1), sig p : ℝ) := by
  obtain ⟨R9, hR9⟩ := cha07_e2_amplify_third_to_sixth
    (Class := fun {_} P => IsConservative P) (fun a₀ Ps h => parMaj9_isConservative a₀ Ps h) R hR
  have h6 := cha07_theorem15_conservative_mpj_sixth hn R9 (fun x => le_trans (hR9 x) (by norm_num))
  have hsum : (∑ p : Fin (m + 1), (9 * sig p : ℕ) : ℝ) = 9 * (∑ p : Fin (m + 1), sig p : ℝ) := by
    push_cast; rw [← Finset.mul_sum]
  rw [hsum] at h6
  have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have h9 : (n : ℝ) / (324 * ((m + 2 : ℕ) : ℝ) ^ 2) =
      ((n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ) ^ 2)) / 9 := by field_simp [hk_pos.ne']; ring
  linarith

private theorem myopic_round_elim_iter {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) (sig : Fin (m + 1) → ℕ) (P : OneWayNOFDet m n Bool sig) (_ : IsMyopic P)
      (ε : ℝ) (_ : detErr P (mpjUnifDist m n Bool hn) ≤ ε),
      ∃ (sig0 : Fin 1 → ℕ) (Q : OneWayNOFDet 0 n Bool sig0),
        IsMyopic Q ∧ sig0 0 = sig (Fin.last m) ∧
        detErr Q (mpjUnifDist 0 n Bool hn) ≤ ε + ∑ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ))
  | 0, sig, P, hmyo, ε, herr => ⟨sig, P, hmyo, rfl, by simpa using herr⟩
  | m + 1, sig, P, hmyo, ε, herr => by
      obtain ⟨Q1, hQ1m, hQ1e⟩ := cha07_lemma12_myopic hn P hmyo herr
      obtain ⟨sig0, Q0, hQ0m, hQ0sig, hQ0e⟩ := myopic_round_elim_iter hn m (fun q => sig q.succ) Q1 hQ1m
        (ε + Real.sqrt ((sig 0 : ℝ) / (n : ℝ))) hQ1e
      refine ⟨sig0, Q0, hQ0m, hQ0sig, le_trans hQ0e (le_of_eq ?_)⟩
      rw [add_assoc]; congr 1; rw [Fin.sum_univ_succ]; rfl

/-- **`Cha07` `Theorem 1` / `Theorem 16` (Error `≤ 1 / 6`, Myopic `MPJ_k` `Ω(n / k)`):**
Every randomized myopic `(m + 2)`-party one-way NOF protocol solving Boolean `MPJ_{m+2}` with
worst-case error `≤ 1 / 6` communicates strictly more than `n / (36 · (m + 2))` bits. -/
theorem cha07_theorem16_myopic_mpj_sixth {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (R : RandNOF m n Bool sig IsMyopic) (hR : ∀ x, randInputErr R x ≤ 1 / 6) :
    (n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ)) < (∑ p : Fin (m + 1), sig p : ℝ) := by
  let _ : Nonempty { P : OneWayNOFDet m n Bool sig // IsMyopic P } :=
    ⟨⟨constNOFDet sig false, constNOFDet_isMyopic sig false⟩⟩
  obtain ⟨P, hPm, hPe⟩ := yao_minimax_easy hn R hR (mpjUnifDist m n Bool hn)
  obtain ⟨sig0, Q0, _, hQ0sig, hQ0e⟩ := myopic_round_elim_iter hn m sig P hPm (1 / 6) hPe
  by_contra hle; push Not at hle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hcs := sq_sum_le_card_mul_sum_sq_real (fun t : Fin m => Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ)))
  have hsum_sq : ∑ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ)) ^ 2 ≤
      (∑ p : Fin (m + 1), (sig p : ℝ)) / (n : ℝ) := by
    have hsq : ∀ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ)) ^ 2 = (sig t.castSucc : ℝ) / (n : ℝ) :=
      fun t => Real.sq_sqrt (by positivity)
    simp_rw [hsq, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rw [Fin.sum_univ_castSucc]; linarith [show (0 : ℝ) ≤ (sig (Fin.last m) : ℝ) by positivity]
  have hsum_le : ∑ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ)) ≤ 1 / 6 := by
    have hsq_bound : (∑ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ))) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := calc
      (∑ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ))) ^ 2
        ≤ (m : ℝ) * ∑ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ)) ^ 2 := hcs
      _ ≤ (m : ℝ) * ((∑ p : Fin (m + 1), (sig p : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg m)
      _ ≤ ((m + 2 : ℕ) : ℝ) * (((n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ))) / (n : ℝ)) :=
          mul_le_mul (by exact_mod_cast (by omega : m ≤ m + 2))
            (div_le_div_of_nonneg_right (by simpa using hle) hn_pos.le) (by positivity) hk_pos.le
      _ = (1 / 6 : ℝ) ^ 2 := by field_simp [hn_pos.ne', hk_pos.ne']; ring
    nlinarith [sq_nonneg ((∑ t : Fin m, Real.sqrt ((sig t.castSucc : ℝ) / (n : ℝ))) - 1 / 6)]
  have hbase := cha07_mpj2_lower_bound hn (by simp : 2 ≤ Fintype.card Bool) Q0
    (ε := 1 / 3) (by norm_num) (by linarith)
  simp only [Fintype.card_bool, Nat.cast_ofNat, log2_two, mul_one, hQ0sig] at hbase
  have hlast_le : (sig (Fin.last m) : ℝ) ≤ (∑ p : Fin (m + 1), sig p : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := sig) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last m)) :
      sig (Fin.last m) ≤ ∑ p, sig p)
  have hC_small : (∑ p : Fin (m + 1), sig p : ℝ) ≤ (n : ℝ) / 72 := le_trans hle (by
    have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  nlinarith [one_sub_binEntropy_third_ge]

/-- **`Cha07` `Theorem 1` / `Theorem 16` (Error `≤ 1 / 3`, Myopic `MPJ_k` `Ω(n / k)`):**
Every randomized myopic `(m + 2)`-party one-way NOF protocol solving Boolean `MPJ_{m+2}` with
worst-case error `≤ 1 / 3` communicates strictly more than `n / (324 · (m + 2))` bits (`[Cha07-E2]`). -/
theorem cha07_theorem16_myopic_mpj_third {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (R : RandNOF m n Bool sig IsMyopic) (hR : ∀ x, randInputErr R x ≤ 1 / 3) :
    (n : ℝ) / (324 * ((m + 2 : ℕ) : ℝ)) < (∑ p : Fin (m + 1), sig p : ℝ) := by
  obtain ⟨R9, hR9⟩ := cha07_e2_amplify_third_to_sixth
    (Class := fun {_} P => IsMyopic P) (fun a₀ Ps h => parMaj9_isMyopic a₀ Ps h) R hR
  have h6 := cha07_theorem16_myopic_mpj_sixth hn R9 (fun x => le_trans (hR9 x) (by norm_num))
  have hsum : (∑ p : Fin (m + 1), (9 * sig p : ℕ) : ℝ) = 9 * (∑ p : Fin (m + 1), sig p : ℝ) := by
    push_cast; rw [← Finset.mul_sum]
  rw [hsum] at h6
  have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have h9 : (n : ℝ) / (324 * ((m + 2 : ℕ) : ℝ)) = ((n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ))) / 9 := by
    field_simp [hk_pos.ne']; ring
  linarith

end BooleanBounds

/-! ## Section 4: Non-Boolean Myopic Pointer Jumping (`Theorem 3` / `17`, `[Cha07-E3]`) -/

section NonBooleanBounds

/-- Iterated base-2 logarithm `log₂^{(r)}(x)`, clamped to `0` once `iterLog2 r x ≤ 1`. -/
noncomputable def iterLog2 : ℕ → ℝ → ℝ
  | 0, x => x
  | r + 1, x => if iterLog2 r x ≤ 1 then 0 else log2 (iterLog2 r x)

private theorem rpow_two_log2 {y : ℝ} (hy : 0 < y) : (2 : ℝ) ^ (log2 y) = y := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold log2
  rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log hy]

private theorem iterLog2_succ_rpow {r : ℕ} {x : ℝ} (hpos : 0 < iterLog2 (r + 1) x) :
    1 < iterLog2 r x ∧ (2 : ℝ) ^ (iterLog2 (r + 1) x) = iterLog2 r x := by
  have hdef : iterLog2 (r + 1) x = if iterLog2 r x ≤ 1 then 0 else log2 (iterLog2 r x) := rfl
  rw [hdef] at hpos ⊢
  by_cases hle : iterLog2 r x ≤ 1
  · simp only [hle, ↓reduceIte] at hpos; linarith
  · simp only [hle, ↓reduceIte]
    have hgt : 1 < iterLog2 r x := lt_of_not_ge hle
    exact ⟨hgt, rpow_two_log2 (by linarith)⟩

private theorem linear_le_two_pow_of_ge_sixteen : ∀ q : ℕ, 16 ≤ q → 3600 * (q + 1) ≤ 2 ^ q := by
  intro q hq; induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih => rw [pow_succ]; omega

private theorem nine_mul_le_two_rpow_div_400 {L : ℝ} (hL : 6400 ≤ L) :
    9 * L ≤ (2 : ℝ) ^ (L / 400) := by
  set q : ℕ := Nat.floor (L / 400)
  have hq16 : 16 ≤ q := Nat.le_floor (by linarith : (16 : ℝ) ≤ L / 400)
  have hlt : L / 400 < (q : ℝ) + 1 := Nat.lt_floor_add_one (L / 400)
  have h9L : 9 * L < (3600 * (q + 1) : ℕ) := by push_cast; linarith
  have hpow_nat : ((3600 * (q + 1) : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) :=
    by exact_mod_cast linear_le_two_pow_of_ge_sixteen q hq16
  have hpow_rpow : ((2 ^ q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L / 400) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  linarith

private theorem two_rpow_ge_self {L : ℝ} (hL : 6400 ≤ L) : L ≤ (2 : ℝ) ^ L := by
  have h1 := nine_mul_le_two_rpow_div_400 hL
  have h2 : (2 : ℝ) ^ (L / 400) ≤ (2 : ℝ) ^ L :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- **`[Cha07-E3]` Explicit Failure Witnesses Refuting Unguarded `Theorem 17` and Certifying `L ≥ 6400`:**
1. At `L = 2`, the compression error `1/6 + 3 √(1/399) + 3 / (399 · 2 / 400)` exceeds `1/3`.
2. At `L = 6000` (`q = 15`), `9 · 6000 > 2^15`, so the factor `9 L ≤ 2^(L/400)` fails.
3. At `L ≥ 6400` (`q ≥ 16`), both `1/6 + 3 √(1/399) + 3 / 6384 < 1/3` and `9 L ≤ 2^(L/400)` hold. -/
theorem cha07_e3_unguarded_tower_failures :
    (1 / 3 : ℝ) < 1 / 6 + 3 * Real.sqrt (1 / 399) + 3 / (399 * 2 / 400) ∧
    (2 ^ 15 : ℕ) < 9 * 6000 ∧
    1 / 6 + 3 * Real.sqrt (1 / 399) + 3 / 6384 < (1 / 3 : ℝ) ∧
    (∀ L : ℝ, 6400 ≤ L → 9 * L ≤ (2 : ℝ) ^ (L / 400)) := by
  refine ⟨by nlinarith [Real.sqrt_nonneg (1 / 399 : ℝ)], by norm_num, ?_, fun L hL => nine_mul_le_two_rpow_div_400 hL⟩
  have hsq : 3 * Real.sqrt (1 / 399) < 1061 / 6384 := by
    have hlt : (3 * Real.sqrt (1 / 399)) ^ 2 < (1061 / 6384 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 399)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 / 399 : ℝ)]
  linarith

/-- **`Cha07` `Theorem 3` / `Theorem 17` (Error `≤ 1 / 6`, Non-Boolean Myopic `MPĴ_k`, `[Cha07-E3]`):**
Under the repaired tower floor `6400 ≤ iterLog2 (m + 1) n`, every randomized myopic `(m + 2)`-party
one-way NOF protocol solving non-Boolean `MPĴ_{m+2}` (`Alph = Fin n`) with worst-case error `≤ 1 / 6`
communicates strictly more than `n · iterLog2 (m + 1) n / 400` bits. -/
theorem cha07_theorem17_myopic_nonbool_mpj_sixth :
    ∀ (m n : ℕ) (_ : 0 < n) (sig : Fin (m + 1) → ℕ)
      (_ : 6400 ≤ iterLog2 (m + 1) (n : ℝ))
      (R : RandNOF m n (Fin n) sig IsMyopic) (_ : ∀ x, randInputErr R x ≤ 1 / 6),
      (n : ℝ) * iterLog2 (m + 1) (n : ℝ) / 400 < (∑ p : Fin (m + 1), sig p : ℝ)
  | 0, n, hn, sig, hL, R, hR => by
      have ⟨hn1, hrpow⟩ := iterLog2_succ_rpow (r := 0) (x := (n : ℝ)) (by linarith)
      have hn2 : 2 ≤ n := by
        have hgt : (1 : ℝ) < (n : ℝ) := by simpa [iterLog2] using hn1
        have : 1 < n := by exact_mod_cast hgt
        omega
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let _ : Nonempty { P : OneWayNOFDet 0 n (Fin n) sig // IsMyopic P } :=
        ⟨⟨constNOFDet sig ⟨0, hn⟩, constNOFDet_isMyopic sig _⟩⟩
      obtain ⟨P, _, hPe⟩ := yao_minimax_easy hn R hR (mpjUnifDist 0 n (Fin n) hn)
      have hbase := cha07_mpj2_lower_bound hn (by simpa [Fintype.card_fin] using hn2) P
        (ε := 1 / 6) (by norm_num) hPe
      rw [Fintype.card_fin] at hbase
      have hit : iterLog2 1 (n : ℝ) = log2 (n : ℝ) := by
        have hgt : (1 : ℝ) < (n : ℝ) := by simpa [iterLog2] using hn1
        change (if (n : ℝ) ≤ 1 then 0 else log2 (n : ℝ)) = log2 (n : ℝ)
        simp only [show ¬((n : ℝ) ≤ 1) by linarith, ↓reduceIte]
      rw [hit]; rw [Fin.sum_univ_one]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog_pos : (0 : ℝ) < log2 (n : ℝ) := by rw [← hit]; linarith
      nlinarith [one_sub_binEntropy_sixth_ge]
  | m + 1, n, hn, sig, hL, R, hR => by
      let L : ℝ := iterLog2 (m + 2) (n : ℝ)
      have hL6400 : 6400 ≤ L := hL
      have ⟨_, hrpow⟩ := iterLog2_succ_rpow (r := m + 1) (x := (n : ℝ)) (by linarith)
      have hL'_ge : 6400 ≤ iterLog2 (m + 1) (n : ℝ) := by
        rw [← hrpow]; exact le_trans hL6400 (two_rpow_ge_self hL6400)
      by_contra hC_le; push Not at hC_le
      set lam : ℝ := 399 * L / 400
      have hlam_pos : 0 < lam := by positivity
      have hlam_ge : 6384 ≤ lam := by dsimp only [lam]; linarith
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨R1, hR1⟩ := cha07_lemma13_nonbool_round_elim hn R hR hlam_pos
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsig0_le : (sig 0 : ℝ) ≤ (n : ℝ) * L / 400 := le_trans
        (by exact_mod_cast (Finset.single_le_sum (f := sig) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (0 : Fin (m + 2))) : sig 0 ≤ ∑ p, sig p)) hC_le
      have hrat : (sig 0 : ℝ) / ((n : ℝ) * lam) ≤ 1 / 399 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (n : ℝ) * lam = 399 * ((n : ℝ) * L / 400) := by dsimp only [lam]; ring
        linarith
      have hR1_third : ∀ x', randInputErr R1 x' ≤ 1 / 3 := fun x' => by
        have h1 := hR1 x'
        have hsq : Real.sqrt ((sig 0 : ℝ) / ((n : ℝ) * lam)) ≤ Real.sqrt (1 / 399) := Real.sqrt_le_sqrt hrat
        have hinv : 3 / lam ≤ 3 / 6384 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge
        linarith [cha07_e3_unguarded_tower_failures.2.2.1]
      obtain ⟨R2, hR2⟩ := cha07_e2_amplify_third_to_sixth
        (Class := fun {_} P => IsMyopic P) (fun a₀ Ps h => parMaj9_isMyopic a₀ Ps h) R1 hR1_third
      have hih := cha07_theorem17_myopic_nonbool_mpj_sixth m n hn _ hL'_ge R2
        (fun x' => le_trans (hR2 x') (by norm_num))
      set K : ℕ := Nat.floor ((2 : ℝ) ^ lam)
      have hK_pos : 1 ≤ K := Nat.le_floor (by
        rw [Nat.cast_one, show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam_pos.le)
      have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ lam := Nat.floor_le (by positivity)
      have hcost_nat : ∑ q : Fin (m + 1), 9 * cons0Sig (K * sig 1) (fun r => sig r.succ) q ≤
          9 * K * ∑ p : Fin (m + 2), sig p := by
        rw [← Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_succ (f := sig),
          Fin.sum_univ_succ (f := fun r : Fin (m + 1) => sig r.succ)]
        simp only [cons0Sig, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Fin.succ_zero_eq_one]
        have htail : ∑ r : Fin m, sig r.succ.succ ≤ K * ∑ r : Fin m, sig r.succ.succ :=
          Nat.le_mul_of_pos_left _ hK_pos
        nlinarith
      have hcost_real : (∑ q : Fin (m + 1), (9 * cons0Sig (K * sig 1) (fun r => sig r.succ) q : ℕ) : ℝ) ≤
          (n : ℝ) * iterLog2 (m + 1) (n : ℝ) / 400 := by
        have h1 : (∑ q : Fin (m + 1), (9 * cons0Sig (K * sig 1) (fun r => sig r.succ) q : ℕ) : ℝ) ≤
            9 * (K : ℝ) * (∑ p : Fin (m + 2), sig p : ℝ) := by exact_mod_cast hcost_nat
        have h2 : 9 * (K : ℝ) * (∑ p : Fin (m + 2), sig p : ℝ) ≤
            9 * (2 : ℝ) ^ lam * ((n : ℝ) * L / 400) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hC_le
            (by positivity) (by positivity)
        have h3 : 9 * (2 : ℝ) ^ lam * ((n : ℝ) * L / 400) ≤
            (2 : ℝ) ^ (L / 400) * (2 : ℝ) ^ lam * ((n : ℝ) / 400) := by
          have h9 := nine_mul_le_two_rpow_div_400 hL6400
          have heq1 : 9 * (2 : ℝ) ^ lam * ((n : ℝ) * L / 400) =
              (9 * L) * ((2 : ℝ) ^ lam * ((n : ℝ) / 400)) := by ring
          have heq2 : (2 : ℝ) ^ (L / 400) * (2 : ℝ) ^ lam * ((n : ℝ) / 400) =
              (2 : ℝ) ^ (L / 400) * ((2 : ℝ) ^ lam * ((n : ℝ) / 400)) := by ring
          rw [heq1, heq2]; exact mul_le_mul_of_nonneg_right h9 (by positivity)
        have h4 : (2 : ℝ) ^ (L / 400) * (2 : ℝ) ^ lam = (2 : ℝ) ^ L := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp only [lam]; ring
        rw [h4, hrpow] at h3; linarith
      linarith

/-- **`Cha07` `Theorem 3` / `Theorem 17` (Error `≤ 1 / 3`, Non-Boolean Myopic `MPĴ_k`, `[Cha07-E2, E3]`):**
Under `6400 ≤ iterLog2 (m + 1) n`, every randomized myopic `(m + 2)`-party one-way NOF protocol
solving non-Boolean `MPĴ_{m+2}` with worst-case error `≤ 1 / 3` communicates strictly more than
`n · iterLog2 (m + 1) n / 3600` bits. -/
theorem cha07_theorem17_myopic_nonbool_mpj_third {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (hL : 6400 ≤ iterLog2 (m + 1) (n : ℝ))
    (R : RandNOF m n (Fin n) sig IsMyopic) (hR : ∀ x, randInputErr R x ≤ 1 / 3) :
    (n : ℝ) * iterLog2 (m + 1) (n : ℝ) / 3600 < (∑ p : Fin (m + 1), sig p : ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨R9, hR9⟩ := cha07_e2_amplify_third_to_sixth
    (Class := fun {_} P => IsMyopic P) (fun a₀ Ps h => parMaj9_isMyopic a₀ Ps h) R hR
  have h6 := cha07_theorem17_myopic_nonbool_mpj_sixth m n hn _ hL R9
    (fun x => le_trans (hR9 x) (by norm_num))
  have hsum : (∑ p : Fin (m + 1), (9 * sig p : ℕ) : ℝ) = 9 * (∑ p : Fin (m + 1), sig p : ℝ) := by
    push_cast; rw [← Finset.mul_sum]
  rw [hsum] at h6; linarith

end NonBooleanBounds

/-! ## Section 5: Hybrid `(k_m, k_c)`-Split Lower Bound (`Cha07`, Theorem 4 / Section 6) -/

section SplitHybridBounds

/-- Any `(m + 1, 1)`-split protocol is automatically myopic (a conservative final output player
depends only on `mpjFollow`, which is determined by `SameMyopicView (Fin.last (m + 1))`). -/
theorem isMyopic_of_isSplit_one {m n : ℕ} {Alph : Type} {sig : Fin (m + 1) → ℕ}
    {P : OneWayNOFDet m n Alph sig} (h : IsSplit (m + 1) 1 P) : IsMyopic P :=
  ⟨fun p x y tr hxy => h.2.1 p x y tr p.isLt hxy,
   fun x y tr hxy => by
     unfold SameMyopicView at hxy
     simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, show ¬(m + 1 ≤ m) by omega] at hxy
     exact h.2.2.2.2 le_rfl x y tr (by
       unfold SameConservativeView
       simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, show ¬(m + 1 ≤ m) by omega, ↓reduceDIte]
       rw [hxy.1, hxy.2])⟩

private theorem split_elim_myopic_prefix {n : ℕ} (hn : 0 < n) (mc : ℕ) :
    ∀ (km m : ℕ) (hm : m = km + mc) (sig : Fin (m + 1) → ℕ) (P : OneWayNOFDet m n Bool sig)
      (_ : IsSplit km (mc + 2) P) (ε : ℝ) (_ : detErr P (mpjUnifDist m n Bool hn) ≤ ε),
      ∃ (sig_c : Fin (mc + 1) → ℕ) (Q : OneWayNOFDet mc n Bool sig_c),
        IsConservative Q ∧ (∑ q : Fin (mc + 1), sig_c q) ≤ (∑ p : Fin (m + 1), sig p) ∧
        detErr Q (mpjUnifDist mc n Bool hn) ≤
          ε + ∑ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ))
  | 0, m, hm, sig, P, hsp, ε, herr => by
      have hm' : m = mc := by omega
      subst hm'
      have hcons : IsConservative P := (isConservative_iff_isSplit P).mpr (by simpa using hsp)
      exact ⟨sig, P, hcons, le_rfl, by simpa using herr⟩
  | km + 1, m, hm, sig, P, hsp, ε, herr => by
      have hm' : m = (km + mc) + 1 := by omega
      subst hm'
      obtain ⟨Q₁, hQ₁sp, hQ₁e⟩ := cha07_lemma12_split_step hn P hsp (mpjUnifDist (km + mc) n Bool hn)
        (ε := ε) (by rw [mpjLiftDist_unif (km + mc) n Bool hn]; exact herr)
      obtain ⟨sig_c, Q, hQc, hQcost, hQe⟩ := split_elim_myopic_prefix hn mc km (km + mc) rfl
        (fun q => sig q.succ) Q₁ hQ₁sp (ε + Real.sqrt ((sig 0 : ℝ) / (n : ℝ))) hQ₁e
      refine ⟨sig_c, Q, hQc, le_trans hQcost ?_, le_trans hQe (le_of_eq ?_)⟩
      · rw [Fin.sum_univ_succ (f := sig)]; omega
      · rw [add_assoc]; congr 1; rw [Fin.sum_univ_succ]; rfl

/-- Clean lower-bound target `min(n / (c · k_m), n / (c · k_c²))` with boundary handling when
`k_m = 0` or `k_c = 0`. -/
noncomputable def splitCostBound (n c km kc : ℕ) : ℝ :=
  if km = 0 then (n : ℝ) / ((c : ℝ) * ((kc : ℝ) ^ 2))
  else if kc = 0 then (n : ℝ) / ((c : ℝ) * (km : ℝ))
  else min ((n : ℝ) / ((c : ℝ) * (km : ℝ))) ((n : ℝ) / ((c : ℝ) * ((kc : ℝ) ^ 2)))

/-- **`Cha07` `Theorem 4` (Error `≤ 1 / 6`, `(k_m, k_c)`-Split Hybrid `MPJ_k` `Ω(min(n/k_m, n/k_c²))`):**
Every randomized `(km, kc)`-split `(m + 2)`-party one-way NOF protocol (`km + kc = m + 2`) solving
Boolean `MPJ_{m+2}` with worst-case error `≤ 1 / 6` communicates strictly more than
`splitCostBound n 144 km kc` bits (in particular `> min(n/(144 km), n/(144 kc²))` whenever
`km ≥ 1 ∧ kc ≥ 1`). -/
theorem cha07_theorem4_split_mpj_sixth {m n km kc : ℕ} (hn : 0 < n) (hsum : km + kc = m + 2)
    {sig : Fin (m + 1) → ℕ} (R : RandNOF m n Bool sig (IsSplit km kc))
    (hR : ∀ x, randInputErr R x ≤ 1 / 6) :
    splitCostBound n 144 km kc < (∑ p : Fin (m + 1), sig p : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hkm0 : km = 0
  · subst hkm0
    have hkc : kc = m + 2 := by omega
    subst hkc
    let Rc : RandNOF m n Bool sig IsConservative :=
      R.map fun P => ⟨P.val, (isConservative_iff_isSplit P.val).mpr P.property⟩
    have hRc : ∀ x, randInputErr Rc x ≤ 1 / 6 := fun x => by
      unfold randInputErr; dsimp only [Rc]
      rw [PNP.RandomizedQueryAndCommCore.FinDist.expect_map]; exact hR x
    have h15 := cha07_theorem15_conservative_mpj_sixth hn Rc hRc
    unfold splitCostBound; simp only [↓reduceIte]
    have hlt : (n : ℝ) / ((144 : ℕ) * (((m + 2 : ℕ) : ℝ) ^ 2)) <
        (n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ) ^ 2) := by
      have hk2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      simp only [Nat.cast_ofNat]; nlinarith [mul_pos hn_pos hk2]
    linarith
  · by_cases hkc0 : kc = 0
    · subst hkc0
      have hkm : km = m + 2 := by omega
      subst hkm
      let Rm : RandNOF m n Bool sig IsMyopic :=
        R.map fun P => ⟨P.val, (isMyopic_iff_isSplit P.val).mpr P.property⟩
      have hRm : ∀ x, randInputErr Rm x ≤ 1 / 6 := fun x => by
        unfold randInputErr; dsimp only [Rm]
        rw [PNP.RandomizedQueryAndCommCore.FinDist.expect_map]; exact hR x
      have h16 := cha07_theorem16_myopic_mpj_sixth hn Rm hRm
      unfold splitCostBound; simp only [hkm0, ↓reduceIte]
      have hlt : (n : ℝ) / ((144 : ℕ) * ((m + 2 : ℕ) : ℝ)) <
          (n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ)) := by
        have hk1 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        simp only [Nat.cast_ofNat]; nlinarith [mul_pos hn_pos hk1]
      linarith
    · by_cases hkc1 : kc = 1
      · subst hkc1
        have hkm : km = m + 1 := by omega
        subst hkm
        let Rm : RandNOF m n Bool sig IsMyopic :=
          R.map fun P => ⟨P.val, isMyopic_of_isSplit_one P.property⟩
        have hRm : ∀ x, randInputErr Rm x ≤ 1 / 6 := fun x => by
          unfold randInputErr; dsimp only [Rm]
          rw [PNP.RandomizedQueryAndCommCore.FinDist.expect_map]; exact hR x
        have h16 := cha07_theorem16_myopic_mpj_sixth hn Rm hRm
        unfold splitCostBound; simp only [hkm0, one_ne_zero, ↓reduceIte]
        have hmin : min ((n : ℝ) / ((144 : ℕ) * ((m + 1 : ℕ) : ℝ))) ((n : ℝ) / ((144 : ℕ) * ((1 : ℕ) : ℝ) ^ 2)) ≤
            (n : ℝ) / (36 * ((m + 2 : ℕ) : ℝ)) := le_trans (min_le_left _ _) (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ 2 * (m + 1))
          simp only [Nat.cast_ofNat]; nlinarith)
        linarith
      · -- Main hybrid regime: `km ≥ 1` and `kc ≥ 2`, so `kc = mc + 2` and `m = km + mc`.
        have hkm1 : 1 ≤ km := by omega
        have hkc2 : 2 ≤ kc := by omega
        obtain ⟨mc, rfl⟩ : ∃ mc, kc = mc + 2 := ⟨kc - 2, by omega⟩
        have hm_eq : m = km + mc := by omega
        subst hm_eq
        let _ : Nonempty { P : OneWayNOFDet (km + mc) n Bool sig // IsSplit km (mc + 2) P } :=
          ⟨⟨constNOFDet sig false, constNOFDet_isSplit sig false hsum⟩⟩
        obtain ⟨P, hPsp, hPe⟩ := yao_minimax_easy hn R hR (mpjUnifDist (km + mc) n Bool hn)
        obtain ⟨sig_c, Qc, hQcc, hQc_cost, hQce⟩ :=
          split_elim_myopic_prefix hn mc km (km + mc) rfl sig P hPsp (1 / 6) hPe
        obtain ⟨sig0, Q0, _, hQ0cost, hQ0e⟩ := conservative_round_elim_iter hn mc sig_c Qc hQcc _ hQce
        by_contra hle; push Not at hle
        unfold splitCostBound at hle; simp only [hkm0, show mc + 2 ≠ 0 by omega, ↓reduceIte] at hle
        have hkm_pos : (0 : ℝ) < (km : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkc_pos : (0 : ℝ) < ((mc + 2 : ℕ) : ℝ) := by positivity
        have hC_km : (∑ p : Fin (km + mc + 1), sig p : ℝ) ≤ (n : ℝ) / (144 * (km : ℝ)) := by
          simpa only [Nat.cast_ofNat] using le_trans hle (min_le_left _ _)
        have hC_kc : (∑ p : Fin (km + mc + 1), sig p : ℝ) ≤ (n : ℝ) / (144 * ((mc + 2 : ℕ) : ℝ) ^ 2) := by
          simpa only [Nat.cast_ofNat] using le_trans hle (min_le_right _ _)
        have hcs := sq_sum_le_card_mul_sum_sq_real
          (fun t : Fin km => Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ)))
        have hsum_sq : ∑ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 ≤
            (∑ p : Fin (km + mc + 1), (sig p : ℝ)) / (n : ℝ) := by
          have hsq : ∀ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 =
              (sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ) := fun t => Real.sq_sqrt (by positivity)
          simp_rw [hsq, ← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          let emb : Fin km ↪ Fin (km + mc + 1) :=
            ⟨fun t => ⟨t.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          calc ∑ t : Fin km, (sig (emb t) : ℝ)
              = ∑ p ∈ Finset.univ.map emb, (sig p : ℝ) :=
                  (Finset.sum_map Finset.univ emb (fun p => (sig p : ℝ))).symm
            _ ≤ ∑ p : Fin (km + mc + 1), (sig p : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun p => Nat.cast_nonneg _
        have hmyo_err : ∑ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ)) ≤ 1 / 12 := by
          have hsq_b : (∑ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ))) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := calc
            (∑ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ))) ^ 2
              ≤ (km : ℝ) * ∑ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ)) ^ 2 := hcs
            _ ≤ (km : ℝ) * ((∑ p : Fin (km + mc + 1), (sig p : ℝ)) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg km)
            _ ≤ (km : ℝ) * (((n : ℝ) / (144 * (km : ℝ))) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by simpa using hC_km) hn_pos.le)
                  (Nat.cast_nonneg km)
            _ = (1 / 12 : ℝ) ^ 2 := by field_simp [hn_pos.ne', hkm_pos.ne']; ring
          nlinarith [sq_nonneg ((∑ t : Fin km, Real.sqrt ((sig ⟨t.val, by omega⟩ : ℝ) / (n : ℝ))) - 1 / 12)]
        have hQc_real : (Qc.cost : ℝ) ≤ (n : ℝ) / (144 * ((mc + 2 : ℕ) : ℝ) ^ 2) :=
          le_trans (by exact_mod_cast hQc_cost) hC_kc
        have hdiv_c : (Qc.cost : ℝ) / (n : ℝ) ≤ (1 / (12 * ((mc + 2 : ℕ) : ℝ))) ^ 2 := by
          rw [div_le_iff₀ hn_pos]; calc
            (Qc.cost : ℝ) ≤ (n : ℝ) / (144 * ((mc + 2 : ℕ) : ℝ) ^ 2) := hQc_real
            _ = (1 / (12 * ((mc + 2 : ℕ) : ℝ))) ^ 2 * (n : ℝ) := by field_simp [hkc_pos.ne']; ring
        have hsqrt_c : Real.sqrt ((Qc.cost : ℝ) / (n : ℝ)) ≤ 1 / (12 * ((mc + 2 : ℕ) : ℝ)) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (12 * ((mc + 2 : ℕ) : ℝ)))]
          exact Real.sqrt_le_sqrt hdiv_c
        have hcons_err : (mc : ℝ) * Real.sqrt ((Qc.cost : ℝ) / (n : ℝ)) ≤ 1 / 12 := calc
          (mc : ℝ) * Real.sqrt ((Qc.cost : ℝ) / (n : ℝ))
            ≤ ((mc + 2 : ℕ) : ℝ) * (1 / (12 * ((mc + 2 : ℕ) : ℝ))) :=
              mul_le_mul (by exact_mod_cast (by omega : mc ≤ mc + 2)) hsqrt_c (Real.sqrt_nonneg _) hkc_pos.le
          _ = 1 / 12 := by field_simp [hkc_pos.ne']
        have hbase := cha07_mpj2_lower_bound hn (by simp : 2 ≤ Fintype.card Bool) Q0
          (ε := 1 / 3) (by norm_num) (by linarith)
        simp only [Fintype.card_bool, Nat.cast_ofNat, log2_two, mul_one] at hbase
        have hsig0_le : (sig0 0 : ℝ) ≤ (n : ℝ) / 144 := calc
          (sig0 0 : ℝ) ≤ (Qc.cost : ℝ) := by exact_mod_cast hQ0cost
          _ ≤ (∑ p : Fin (km + mc + 1), sig p : ℝ) := by exact_mod_cast hQc_cost
          _ ≤ (n : ℝ) / (144 * (km : ℝ)) := hC_km
          _ ≤ (n : ℝ) / 144 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (1 : ℝ) ≤ (km : ℝ) := by exact_mod_cast hkm1
              nlinarith
        nlinarith [one_sub_binEntropy_third_ge]

/-- **`Cha07` `Theorem 4` (Error `≤ 1 / 3`, `(k_m, k_c)`-Split Hybrid `MPJ_k` `Ω(min(n/k_m, n/k_c²))`):**
Every randomized `(km, kc)`-split `(m + 2)`-party one-way NOF protocol (`km + kc = m + 2`) solving
Boolean `MPJ_{m+2}` with worst-case error `≤ 1 / 3` communicates strictly more than
`splitCostBound n 1296 km kc` bits (`[Cha07-E2]`). -/
theorem cha07_theorem4_split_mpj_third {m n km kc : ℕ} (hn : 0 < n) (hsum : km + kc = m + 2)
    {sig : Fin (m + 1) → ℕ} (R : RandNOF m n Bool sig (IsSplit km kc))
    (hR : ∀ x, randInputErr R x ≤ 1 / 3) :
    splitCostBound n 1296 km kc < (∑ p : Fin (m + 1), sig p : ℝ) := by
  obtain ⟨R9, hR9⟩ := cha07_e2_amplify_third_to_sixth
    (Class := fun {_} P => IsSplit km kc P) (fun a₀ Ps h => parMaj9_isSplit a₀ Ps h) R hR
  have h6 := cha07_theorem4_split_mpj_sixth hn hsum R9 (fun x => le_trans (hR9 x) (by norm_num))
  have hsum9 : (∑ p : Fin (m + 1), (9 * sig p : ℕ) : ℝ) = 9 * (∑ p : Fin (m + 1), sig p : ℝ) := by
    push_cast; rw [← Finset.mul_sum]
  rw [hsum9] at h6
  have hdiv : splitCostBound n 1296 km kc = splitCostBound n 144 km kc / 9 := by
    unfold splitCostBound; split_ifs with h1 h2
    · simp only [Nat.cast_ofNat]; ring
    · simp only [Nat.cast_ofNat]; ring
    · simp only [Nat.cast_ofNat]
      have ha : (n : ℝ) / (1296 * (km : ℝ)) = (n : ℝ) / (144 * (km : ℝ)) / 9 := by ring
      have hb : (n : ℝ) / (1296 * (kc : ℝ) ^ 2) = (n : ℝ) / (144 * (kc : ℝ) ^ 2) / 9 := by ring
      by_cases hle : (n : ℝ) / (144 * (km : ℝ)) ≤ (n : ℝ) / (144 * (kc : ℝ) ^ 2)
      · rw [min_eq_left hle, min_eq_left (by linarith)]; exact ha
      · rw [min_eq_right (le_of_not_ge hle), min_eq_right (by linarith)]; exact hb
  linarith

end SplitHybridBounds

end PNP.Cha07PointerJumpingBoundsTheorem

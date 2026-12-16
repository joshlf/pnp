/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sergeev12WeightedCSAConstructionCore
/-!
# Sergeev (2012) Upper Bounds for Counting, Majority, Threshold, Symmetric, and Multiplication Formulas

Constructive Boolean formulas over `B_2` and `B_0 = {∧, ∨, ¬}` for I. S. Sergeev, *Upper bounds for the formula size
of the majority function* (`arXiv:1208.3874`, 2012; *Russian Math.* 2014), purely over `ℚ` / `ℤ` / `ℕ` (`0` `Mathlib`,
`0` `Real`, `0` axioms):

1. `findLCut`, `Nat.log2` absorption (`(Nat.log2 n + 1) ^ d ≤ (2 * d) ^ d * n`), and all 5 `Part B` `Fp` certs.
2. Generic `PoolMap`, `FormOps` (`b2FormOps`/`b0FormOps`), topological-rank `allSteps`, and `mapFinLists`.
3. Standard-encoding `StdCSA` schedules (`M_3` `O(n^{197/61})` on `B_2`, `M_4` `O(n^{294/61})` on `B_0`) for `SYM_n`.
4. Typed `(X, T)`-wire `TypedCSA` schedules (`Eq. (2)`, `SFA_5`, `SFA_7`) for `C_n`, `TH_k^n`, `MAJ_n`, and `MULT_n`.
-/
namespace PNP.Sergeev12UpperBoundTheorem
open PNP.FMP82FullBasisFormulaCore PNP.Sergeev12FormulaEncoderCore PNP.Sergeev12WeightedCSAConstructionCore
/-! ## Section 1: Geometric Cutoff `findLCut`, `Nat.log2` Absorption, & `Fp` Certificates -/
private theorem nat_pow_add_one_ge (a L : Nat) (_ha : 1 ≤ a) : a ^ L + L * a ^ (L - 1) ≤ (a + 1) ^ L := by
  induction L with | zero => simp | succ L ih =>
    cases L with | zero => simp | succ k =>
      rw [Nat.add_sub_cancel] at ih ⊢
      have h1 : (a + 1) ^ (k + 1 + 1) = (a + 1) ^ (k + 1) * a + (a + 1) ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have heq : (a ^ (k + 1) + (k + 1) * a ^ k) * a + a ^ (k + 1) = a ^ (k + 1 + 1) + (k + 1 + 1) * a ^ (k + 1) := by
        rw [Nat.add_mul, ← Nat.pow_succ a (k + 1), Nat.mul_assoc, ← Nat.pow_succ a k, Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.le_trans (Nat.le_of_eq heq.symm)
        (h1 ▸ Nat.add_le_add (Nat.mul_le_mul_right a ih) (Nat.pow_le_pow_left (Nat.le_succ a) (k + 1)))
private theorem lcut_witness_at (G0 MCut lamNum lamDen : Nat) (hM : 0 < MCut) (hden : 0 < lamDen) (hlt : lamDen <
    lamNum) : G0 * lamDen ^ (G0 * lamDen + 1) ≤ MCut * lamNum ^ (G0 * lamDen + 1) := by
  have hb := nat_pow_add_one_ge lamDen (G0 * lamDen + 1) hden; rw [Nat.add_sub_cancel] at hb
  have hge1 : G0 * lamDen ^ (G0 * lamDen + 1) ≤ (G0 * lamDen + 1) * lamDen ^ (G0 * lamDen) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm G0, Nat.mul_assoc, Nat.mul_comm (lamDen ^ _)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact Nat.le_trans (Nat.le_trans (by rw [← Nat.one_mul ((lamDen + 1) ^ _)]; omega) (Nat.mul_le_mul_right _ hM))
    (Nat.mul_le_mul_left MCut (Nat.pow_le_pow_left hlt (G0 * lamDen + 1)))
/-- Computable bounded search returning the minimal `L` with `G0 * lamDen ^ L ≤ MCut * lamNum ^ L`. -/
def findLCutAux (G0 MCut lamNum lamDen : Nat) : Nat → Nat → Nat
  | 0, L => L
  | fuel + 1, L => if G0 * lamDen ^ L ≤ MCut * lamNum ^ L then L else findLCutAux G0 MCut lamNum lamDen fuel (L + 1)
/-- Minimal geometric cutoff `L_cut` satisfying `G0 * lamDen ^ L_cut ≤ MCut * lamNum ^ L_cut`. -/
def findLCut (G0 MCut lamNum lamDen : Nat) : Nat := findLCutAux G0 MCut lamNum lamDen (G0 * lamDen + 2) 0
private theorem findLCutAux_le {G0 MCut lamNum lamDen fuel start L0 : Nat} (hex : ∃ k, k < fuel ∧ G0 * lamDen ^ (start
    + k) ≤ MCut * lamNum ^ (start + k)) (hmin : ∀ j < start, ¬ (G0 * lamDen ^ j ≤ MCut * lamNum ^ j)) (hres : L0 =
    findLCutAux G0 MCut lamNum lamDen fuel start) : G0 * lamDen ^ L0 ≤ MCut * lamNum ^ L0 ∧ (∀ j < L0, ¬ (G0 * lamDen
    ^ j ≤ MCut * lamNum ^ j)) := by
  induction fuel generalizing start with
  | zero => rcases hex with ⟨_, hk, _⟩; exact absurd hk (Nat.not_lt_zero _)
  | succ fuel ih =>
    simp only [findLCutAux] at hres; by_cases hnow : G0 * lamDen ^ start ≤ MCut * lamNum ^ start
    · simp only [hnow, ↓reduceIte] at hres; subst hres; exact ⟨hnow, hmin⟩
    · simp only [hnow, ↓reduceIte] at hres
      exact ih (start := start + 1) (by
        rcases hex with ⟨_ | k, hk, hs⟩
        · exact absurd hs hnow
        · exact ⟨k, Nat.lt_of_succ_lt_succ hk, by rwa [show start + 1 + k = start + (k + 1) from by omega]⟩)
        (fun j hj => if h : j < start then hmin j h else (show j = start from by omega) ▸ hnow) hres
/-- Specification of `findLCut`: yields the minimal `L` with `G0 * lamDen ^ L ≤ MCut * lamNum ^ L`. -/
theorem findLCut_spec (G0 MCut lamNum lamDen : Nat) (hM : 0 < MCut) (hden : 0 < lamDen) (hlt : lamDen < lamNum) :
    let L := findLCut G0 MCut lamNum lamDen
    G0 * lamDen ^ L ≤ MCut * lamNum ^ L ∧ (∀ j < L, MCut * lamNum ^ j < G0 * lamDen ^ j) := by
  have hres := findLCutAux_le ⟨G0 * lamDen + 1, Nat.lt_succ_self _,
    by simpa [Nat.zero_add] using lcut_witness_at G0 MCut lamNum lamDen hM hden hlt⟩
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) rfl
  exact ⟨hres.1, fun j hj => Nat.lt_of_not_le (hres.2 j hj)⟩
/-- Rational consequences of `findLCut`: cutoff inequality, pre-cutoff lower bound, and `O(G0)` ceiling. -/
theorem findLCut_rat (G0 MCut lamNum lamDen : Nat) (hM : 0 < MCut) (hden : 0 < lamDen) (hlt : lamDen < lamNum) :
    let L := findLCut G0 MCut lamNum lamDen; let lam : Rat := (lamNum : Rat) / (lamDen : Rat)
    let lamInv : Rat := (lamDen : Rat) / (lamNum : Rat)
    (G0 : Rat) * lamInv ^ L ≤ (MCut : Rat) ∧ (∀ W < L, (MCut : Rat) < (G0 : Rat) * lamInv ^ W) ∧
    (∀ T : Nat, (MCut : Rat) * lam ^ T < (G0 : Rat) → T < L) ∧
    (MCut < G0 → 0 < L ∧ lam ^ L < lam * ((G0 : Rat) / (MCut : Rat))) := by
  intro L lam lamInv; rcases findLCut_spec G0 MCut lamNum lamDen hM hden hlt with ⟨hle, hmin⟩
  have hnum := Nat.lt_trans hden hlt; have hM_r := rat_natCast_lt_natCast.mpr hM
  have hden_r := rat_natCast_lt_natCast.mpr hden; have hnum_r := rat_natCast_lt_natCast.mpr hnum
  have hlam1 : (1 : Rat) ≤ lam := by
    rw [rat_le_div_iff hden_r, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hlt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rat_frac_pow hnum L, Rat.div_def, ← Rat.mul_assoc, ← Rat.natCast_mul, ← Rat.div_def,
        rat_div_le_iff (rat_natCast_lt_natCast.mpr (Nat.pow_pos hnum)), ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr hle
  · intro W hW
    have hp := rat_natCast_lt_natCast.mpr (Nat.pow_pos hnum (n := W))
    have hm := Rat.mul_lt_mul_of_pos_right (rat_natCast_lt_natCast.mpr (hmin W hW)) (rat_inv_pos hp)
    rw [Rat.natCast_mul, Rat.mul_assoc (MCut : Rat),
      Rat.mul_inv_cancel _ (fun h0 => Rat.lt_irrefl (h0 ▸ hp)), Rat.mul_one] at hm
    rwa [rat_frac_pow hnum W, Rat.div_def, ← Rat.mul_assoc, ← Rat.natCast_mul]
  · intro T hT; exact Classical.byContradiction fun hnot => by
      have hL_ge : (G0 : Rat) ≤ (MCut : Rat) * lam ^ L := by
        rw [rat_frac_pow hden L, Rat.div_def, ← Rat.mul_assoc, ← Rat.natCast_mul, ← Rat.div_def,
            rat_le_div_iff (rat_natCast_lt_natCast.mpr (Nat.pow_pos hden)), ← Rat.natCast_mul]
        exact Rat.natCast_le_natCast.mpr hle
      exact Rat.lt_irrefl (rat_lt_of_le_of_lt hL_ge (rat_lt_of_le_of_lt
        (Rat.mul_le_mul_of_nonneg_left (rat_pow_le_pow_right hlam1 (Nat.le_of_not_lt hnot)) (Rat.le_of_lt hM_r)) hT))
  · intro hMG; have h0L : 0 < L := Classical.byContradiction fun h0 => by
      have hle0 : G0 * lamDen ^ 0 ≤ MCut * lamNum ^ 0 := by simpa only [L, Nat.eq_zero_of_not_pos h0] using hle
      rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one] at hle0; omega
    have hp := rat_natCast_lt_natCast.mpr (Nat.pow_pos hden (n := L - 1))
    have hm := Rat.mul_lt_mul_of_pos_right
      (rat_natCast_lt_natCast.mpr (hmin (L - 1) (Nat.sub_lt h0L Nat.zero_lt_one))) (rat_inv_pos hp)
    rw [Rat.natCast_mul (G0 : Nat), Rat.mul_assoc (G0 : Rat),
        Rat.mul_inv_cancel _ (fun h0 => Rat.lt_irrefl (h0 ▸ hp)), Rat.mul_one, Rat.natCast_mul MCut,
        Rat.mul_assoc (MCut : Rat), ← Rat.div_def, ← rat_frac_pow hden (L - 1)] at hm
    have hdiv := Rat.mul_lt_mul_of_pos_right hm (rat_inv_pos hM_r)
    rw [Rat.mul_comm (MCut : Rat), Rat.mul_assoc (lam ^ (L - 1)),
        Rat.mul_inv_cancel _ (fun h0 => Rat.lt_irrefl (h0 ▸ hM_r)), Rat.mul_one, ← Rat.div_def] at hdiv
    refine ⟨h0L, ?_⟩
    rw [show lam ^ L = lam * lam ^ (L - 1) from by rw [Rat.mul_comm, ← Rat.pow_succ, Nat.sub_add_cancel h0L]]
    exact Rat.mul_lt_mul_of_pos_left hdiv (rat_div_pos hnum_r hden_r)
private theorem nat_le_two_pow (x : Nat) : x ≤ 2 ^ x := by
  induction x with | zero => simp | succ x ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos x; omega
/-- Polynomial-in-`Nat.log2` absorption: for `d ≥ 1` and `n ≥ 1`, `(Nat.log2 n + 1) ^ d ≤ (2 * d) ^ d * n`. -/
theorem nat_log2_pow_absorption (d : Nat) (hd : 1 ≤ d) (n : Nat) (hn : 1 ≤ n) : (Nat.log2 n + 1) ^ d ≤ (2 * d) ^ d * n
    := by
  let t := Nat.log2 n
  have hpow : t / d + 1 ≤ 2 * 2 ^ (t / d) := by have := nat_le_two_pow (t / d); have := Nat.two_pow_pos (t / d); omega
  have hstep1 : t + 1 ≤ (2 * d) * 2 ^ (t / d) := by
    have := Nat.div_add_mod t d; have := Nat.mod_lt t hd; have h1 := Nat.mul_le_mul_left d hpow
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2] at h1; omega
  have hpow_d := Nat.pow_le_pow_left hstep1 d; rw [Nat.mul_pow, ← Nat.pow_mul] at hpow_d
  exact Nat.le_trans hpow_d (Nat.mul_le_mul_left ((2 * d) ^ d)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self t d))
      (Nat.log2_self_le (Nat.ne_of_gt hn))))
private theorem nat_pow_core {x : Nat} {P_rat : Rat} {qNum qDen lamNum lamDen L a b K n : Nat} (hqd : 0 < qDen) (hld :
    0 < lamDen) (hP0 : 0 ≤ P_rat) (hx : (x : Rat) ≤ P_rat * ((qNum : Rat) / (qDen : Rat)) ^ L) (hroot : ((qNum : Rat)
    / (qDen : Rat)) ^ a ≤ ((lamNum : Rat) / (lamDen : Rat)) ^ b) (hlamL : ((lamNum : Rat) / (lamDen : Rat)) ^ L ≤ (K :
    Rat) * (n : Rat)) : (x : Rat) ^ a ≤ P_rat ^ a * ((K : Rat) ^ b * (n : Rat) ^ b) := by
  let q := (qNum : Rat) / (qDen : Rat); let lam := (lamNum : Rat) / (lamDen : Rat)
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le qNum)) (rat_natCast_lt_natCast.mpr hqd)
  have hl0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le lamNum)) (rat_natCast_lt_natCast.mpr hld)
  have hxa := rat_pow_le_pow_left (Rat.natCast_le_natCast.mpr (Nat.zero_le x)) hx a
  rw [rat_mul_pow, ← rat_pow_mul q L a, Nat.mul_comm L a, rat_pow_mul q a L] at hxa
  have htail := Rat.le_trans (rat_pow_le_pow_left (Rat.pow_nonneg hq0) hroot L)
    ((by rw [← rat_pow_mul, Nat.mul_comm b L, rat_pow_mul] : (lam ^ b) ^ L = (lam ^ L) ^ b) ▸
      rat_pow_le_pow_left (Rat.pow_nonneg hl0) hlamL b)
  exact (rat_mul_pow _ _ _).symm ▸ Rat.le_trans hxa (Rat.mul_le_mul_of_nonneg_left htail (Rat.pow_nonneg hP0))
/-- Helper lifting `((x : Rat) ≤ C0 * (Nat.log2 n + 1) ^ eLog * q ^ L)` into `x ^ a ≤ C_final * n ^ (b + 1)`. -/
theorem nat_pow_bound_with_log {x C0 eLog qNum qDen lamNum lamDen L a b K n : Nat} (hqd : 0 < qDen) (hld : 0 < lamDen)
    (ha : 1 ≤ a) (he : 1 ≤ eLog) (hn : 1 ≤ n) (hx : (x : Rat) ≤ (C0 : Rat) * (((Nat.log2 n + 1 : Nat) : Rat) ^ eLog) *
    ((qNum : Rat) / (qDen : Rat)) ^ L) (hroot : ((qNum : Rat) / (qDen : Rat)) ^ a ≤ ((lamNum : Rat) / (lamDen : Rat))
    ^ b) (hlamL : ((lamNum : Rat) / (lamDen : Rat)) ^ L ≤ (K : Rat) * (n : Rat)) : x ^ a ≤ C0 ^ a * (2 * (eLog * a)) ^
    (eLog * a) * K ^ b * n ^ (b + 1) := by
  have hcore := nat_pow_core hqd hld (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le C0))
    (Rat.pow_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le (Nat.log2 n + 1))) (n := eLog))) hx hroot hlamL
  rw [rat_mul_pow, ← rat_pow_mul ((Nat.log2 n + 1 : Nat) : Rat) eLog a] at hcore
  have hrat_rhs : (C0 : Rat) ^ a * ((Nat.log2 n + 1 : Nat) : Rat) ^ (eLog * a) * ((K : Rat) ^ b * (n : Rat) ^ b) ≤
      ((C0 ^ a * (2 * (eLog * a)) ^ (eLog * a) * K ^ b * n ^ (b + 1) : Nat) : Rat) := by
    rw [show (C0 : Rat) ^ a * ((Nat.log2 n + 1 : Nat) : Rat) ^ (eLog * a) * ((K : Rat) ^ b * (n : Rat) ^ b) =
        ((C0 ^ a * (Nat.log2 n + 1) ^ (eLog * a) * K ^ b * n ^ b : Nat) : Rat) from by
      simp only [Rat.natCast_mul, Rat.natCast_pow]
      rw [Rat.mul_assoc ((C0 : Rat) ^ a * ((Nat.log2 n + 1 : Nat) : Rat) ^ (eLog * a))]]
    refine Rat.natCast_le_natCast.mpr ?_
    have hmul1 := Nat.mul_le_mul_right (n ^ b) (Nat.mul_le_mul_right (K ^ b)
      (Nat.mul_le_mul_left (C0 ^ a) (nat_log2_pow_absorption (eLog * a) (Nat.mul_pos he ha) n hn)))
    rwa [show C0 ^ a * ((2 * (eLog * a)) ^ (eLog * a) * n) * K ^ b * n ^ b =
        C0 ^ a * (2 * (eLog * a)) ^ (eLog * a) * K ^ b * n ^ (b + 1) from by
      rw [Nat.pow_succ, ← Nat.mul_assoc (C0 ^ a), Nat.mul_assoc _ n (K ^ b), Nat.mul_comm n (K ^ b),
          ← Nat.mul_assoc _ (K ^ b) n, Nat.mul_assoc _ n (n ^ b), Nat.mul_comm n (n ^ b)]] at hmul1
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_pow] using Rat.le_trans hcore hrat_rhs)
/-- Helper lifting `((x : Rat) ≤ C0 * n * q ^ L)` with linear `n` factor. -/
theorem nat_pow_bound_with_lin {x C0 qNum qDen lamNum lamDen L a b K n : Nat} (hqd : 0 < qDen) (hld : 0 < lamDen) (hx
    : (x : Rat) ≤ (C0 : Rat) * (n : Rat) * ((qNum : Rat) / (qDen : Rat)) ^ L) (hroot : ((qNum : Rat) / (qDen : Rat)) ^
    a ≤ ((lamNum : Rat) / (lamDen : Rat)) ^ b) (hlamL : ((lamNum : Rat) / (lamDen : Rat)) ^ L ≤ (K : Rat) * (n : Rat))
    : x ^ a ≤ C0 ^ a * K ^ b * n ^ (a + b) := by
  have hxa2 := nat_pow_core hqd hld
    (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le C0)) (Rat.natCast_le_natCast.mpr (Nat.zero_le n)))
    hx hroot hlamL
  rw [rat_mul_pow] at hxa2
  have hrhs : (C0 : Rat) ^ a * (n : Rat) ^ a * ((K : Rat) ^ b * (n : Rat) ^ b) =
      ((C0 ^ a * K ^ b * n ^ (a + b) : Nat) : Rat) := by
    simp only [Rat.natCast_pow, Rat.natCast_mul]
    rw [Rat.mul_assoc ((C0 : Rat) ^ a), ← Rat.mul_assoc ((n : Rat) ^ a) ((K : Rat) ^ b),
    Rat.mul_comm ((n : Rat) ^ a) ((K : Rat) ^ b), Rat.mul_assoc ((K : Rat) ^ b), ← rat_pow_add, Rat.mul_assoc]
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_pow] using hrhs ▸ hxa2)
/-- Coarsen exponents in `ℕ`: if `1 ≤ C, 1 ≤ m, 1 ≤ n, b ≤ b' * m, x ^ (a * m) ≤ C * n ^ b`,
then `x ^ a ≤ C * n ^ b'`. -/
theorem nat_pow_coarsen {x C a m b b' n : Nat} (hC : 1 ≤ C) (hm : 1 ≤ m) (hn : 1 ≤ n) (hb : b ≤ b' * m) (h : x ^ (a *
    m) ≤ C * n ^ b) : x ^ a ≤ C * n ^ b' := by
  have hmul := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq (Nat.pow_one C).symm) (Nat.pow_le_pow_right hC hm))
    (by have h1 := Nat.pow_le_pow_right hn hb; rwa [Nat.pow_mul] at h1)
  rw [← Nat.mul_pow] at hmul
  exact Classical.byContradiction fun hnot => by
    have hlt := Nat.pow_lt_pow_left (Nat.lt_of_not_le hnot) (Nat.ne_of_gt hm); rw [Nat.pow_mul] at h; omega
/-- Lift `x ^ a ≤ C * n ^ e` to `x ^ a' ≤ C ^ a' * n ^ b'` when `e * a' ≤ b' * a`. -/
theorem nat_pow_lift_coarsen_exp {x C a e a' b' n : Nat} (hC : 1 ≤ C) (ha : 1 ≤ a) (hn : 1 ≤ n) (hcoarsen : e * a' ≤
    b' * a) (h : x ^ a ≤ C * n ^ e) : x ^ a' ≤ C ^ a' * n ^ b' :=
  nat_pow_coarsen (Nat.one_le_pow a' C hC) ha hn hcoarsen (by
    calc x ^ (a' * a) = (x ^ a) ^ a' := by rw [Nat.mul_comm a' a, Nat.pow_mul]
      _ ≤ (C * n ^ e) ^ a' := Nat.pow_le_pow_left h a'
      _ = C ^ a' * n ^ (e * a') := by rw [Nat.mul_pow, ← Nat.pow_mul])
/-- Lift `x ^ a ≤ C * n ^ (a + b)` to `x ^ a' ≤ C ^ a' * n ^ b'` when `(a + b) * a' ≤ b' * a`. -/
theorem nat_pow_lift_coarsen {x C a b a' b' n : Nat} (hC : 1 ≤ C) (ha : 1 ≤ a) (hn : 1 ≤ n) (hcoarsen : (a + b) * a' ≤
    b' * a) (h : x ^ a ≤ C * n ^ (a + b)) : x ^ a' ≤ C ^ a' * n ^ b' :=
  nat_pow_lift_coarsen_exp hC ha hn hcoarsen h
/-- All 5 `Part B` exact `Fp` certifications required by `WirePool` cutoffs and `q^L_0 ≥ 2`. -/
theorem all5_wirepool_fp_certs : (((20001 : Rat) / 20000) ^ 500 ≤ ((31250511 : Rat) / 31250000) ^ 1529 ∧ (2 : Rat) ≤
    ((20001 : Rat) / 20000) ^ 34804 ∧ (16 : Rat) * ((31250511 : Rat) / 31250000) ^ 35000 ≤ (63 : Rat) ∧ (5 : Rat) ≤
    (320 : Rat) * ((31250000 : Rat) / 31250511) ^ 34804) ∧ (((20001 : Rat) / 20000) ^ 1000 ≤ ((1000010993 : Rat) /
    1000000000) ^ 4549 ∧ (2 : Rat) ≤ ((20001 : Rat) / 20000) ^ 19187 ∧ (16 : Rat) * ((1000010993 : Rat) / 1000000000)
    ^ 20000 ≤ (63 : Rat) ∧ (4 : Rat) ≤ (128 : Rat) * ((1000000000 : Rat) / 1000010993) ^ 19187) ∧ (((5001 : Rat) /
    5000) ^ 500 ≤ ((100004407 : Rat) / 100000000) ^ 2269 ∧ (2 : Rat) ≤ ((5001 : Rat) / 5000) ^ 9325 ∧ (80 : Rat) *
    ((100004407 : Rat) / 100000000) ^ 10000 ≤ (255 : Rat) ∧ (6 : Rat) ≤ ((256 : Rat) / 10) * ((100000000 : Rat) /
    100004407) ^ 9325) ∧ (((10001 : Rat) / 10000) ^ 61 ≤ ((1000044853 : Rat) / 1000000000) ^ 136 ∧ (2 : Rat) ≤ ((10001
    : Rat) / 10000) ^ 29517 ∧ (100000 : Rat) * ((1000044853 : Rat) / 1000000000) ^ 70000 ≤ (3999999 : Rat) ∧ (16 :
    Rat) ≤ ((4000000 : Rat) / 5000) * ((1000000000 : Rat) / 1000044853) ^ 29517) ∧ (((10001 : Rat) / 10000) ^ 61 ≤
    ((1000026181 : Rat) / 1000000000) ^ 233 ∧ (2 : Rat) ≤ ((10001 : Rat) / 10000) ^ 15176 ∧ (100000 : Rat) *
    ((1000026181 : Rat) / 1000000000) ^ 16000 ≤ (499999 : Rat) ∧ (18 : Rat) ≤ ((500000 : Rat) / 5000) * ((1000000000 :
    Rat) / 1000026181) ^ 15176) := by
  have rat_nat : ∀ k : Nat, ((k : Nat) : Rat) / ((1 : Nat) : Rat) = (k : Rat) := fun k => by
    have hinv1 : (1 : Rat)⁻¹ = 1 := (Rat.one_mul (1 : Rat)⁻¹).symm.trans
      (Rat.mul_inv_cancel 1 (fun h => Rat.lt_irrefl (h ▸ (by decide : (0 : Rat) < 1))))
    rw [Rat.div_def, show ((1 : Nat) : Rat) = 1 from rfl, hinv1, Rat.mul_one]
  have fp_two : ∀ (bn bd E : Nat), 0 < bd → fpLe (powUp (ofFracUp 2 1) 1) (powDown (ofFracDown bn bd) E) = true →
      (2 : Rat) ≤ ((bn : Rat) / (bd : Rat)) ^ E := fun _ _ _ hbd hfp => by
    change ((2 : Nat) : Rat) ≤ _; rw [← rat_nat 2, ← Rat.pow_one (((2 : Nat) : Rat) / ((1 : Nat) : Rat))]
    exact rat_frac_pow_le_of_fp (by decide) hbd 1 _ hfp
  have fp_mul_nat : ∀ (c an ad e b : Nat), 0 < ad →
      fpLe (mulUp (ofFracUp c 1) (powUp (ofFracUp an ad) e)) (ofFracDown b 1) = true →
      (c : Rat) * ((an : Rat) / (ad : Rat)) ^ e ≤ (b : Rat) := fun c an ad e b had hfp => by
    have ha0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le an)) (rat_natCast_lt_natCast.mpr had)
    exact Rat.le_trans (Rat.le_trans (rat_mul_le_mul (rat_nat c ▸ le_ofFracUp c 1 (by decide))
      (Rat.le_trans (rat_pow_le_pow_left ha0 (le_ofFracUp an ad had) e) (powUp_sound _ e))
      (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (Rat.pow_nonneg ha0)) (mulUp_sound _ _))
      (Rat.le_trans (fpLe_sound hfp) (rat_nat b ▸ ofFracDown_le b 1 (by decide)))
  have fp_le_mul : ∀ (a cn cd bn bd e : Nat), 0 < cd → 0 < bd →
      fpLe (ofFracUp a 1) (mulDown (ofFracDown cn cd) (powDown (ofFracDown bn bd) e)) = true →
      (a : Rat) ≤ ((cn : Rat) / (cd : Rat)) * ((bn : Rat) / (bd : Rat)) ^ e := fun a cn cd bn bd e hcd hbd hfp =>
    Rat.le_trans (rat_nat a ▸ le_ofFracUp a 1 (by decide)) (Rat.le_trans (fpLe_sound hfp)
      (Rat.le_trans (mulDown_sound _ _) (rat_mul_le_mul (ofFracDown_le cn cd hcd)
        (Rat.le_trans (powDown_sound _ e) (rat_pow_le_pow_left (Fp.toRat_nonneg _) (ofFracDown_le bn bd hbd) e))
        (Fp.toRat_nonneg _) (Fp.toRat_nonneg _))))
  refine ⟨⟨rat_frac_pow_le_of_fp (by decide) (by decide) 500 1529 (by decide), fp_two _ _ 34804 (by decide) (by decide),
      fp_mul_nat 16 31250511 31250000 35000 63 (by decide) (by decide),
      by have h := fp_le_mul 5 320 1 31250000 31250511 34804 (by decide) (by decide) (by decide)
         rwa [rat_nat 320] at h⟩,
    ⟨rat_frac_pow_le_of_fp (by decide) (by decide) 1000 4549 (by decide), fp_two _ _ 19187 (by decide) (by decide),
      fp_mul_nat 16 1000010993 1000000000 20000 63 (by decide) (by decide),
      by have h := fp_le_mul 4 128 1 1000000000 1000010993 19187 (by decide) (by decide) (by decide)
         rwa [rat_nat 128] at h⟩,
    ⟨rat_frac_pow_le_of_fp (by decide) (by decide) 500 2269 (by decide), fp_two _ _ 9325 (by decide) (by decide),
      fp_mul_nat 80 100004407 100000000 10000 255 (by decide) (by decide),
      fp_le_mul 6 256 10 100000000 100004407 9325 (by decide) (by decide) (by decide)⟩,
    ⟨rat_frac_pow_le_of_fp (by decide) (by decide) 61 136 (by decide), fp_two _ _ 29517 (by decide) (by decide),
      fp_mul_nat 100000 1000044853 1000000000 70000 3999999 (by decide) (by decide),
      fp_le_mul 16 4000000 5000 1000000000 1000044853 29517 (by decide) (by decide) (by decide)⟩,
    ⟨rat_frac_pow_le_of_fp (by decide) (by decide) 61 233 (by decide), fp_two _ _ 15176 (by decide) (by decide),
      fp_mul_nat 100000 1000026181 1000000000 16000 499999 (by decide) (by decide),
      fp_le_mul 18 500000 5000 1000000000 1000026181 15176 (by decide) (by decide) (by decide)⟩⟩
/-! ## Section 2: Bucket `PoolMap`, `FormOps` Interface, and Generic `WirePool` Helpers -/
/-- A column-and-level indexed pool of Boolean formula wires. -/
abbrev PoolMap (α : Type) : Type := Nat → Nat → List α
/-- Replace the single bucket at `(c, w)` in `p`. -/
def poolSet {α : Type} (p : PoolMap α) (c w : Nat) (xs : List α) : PoolMap α :=
  fun c' w' => if c' = c ∧ w' = w then xs else p c' w'
/-- Append `xs` to bucket `(c, w)` in `p`. -/
def poolPush {α : Type} (p : PoolMap α) (c w : Nat) (xs : List α) : PoolMap α := poolSet p c w (p c w ++ xs)
/-- Pop `k` wires (padded with `d`) from bucket `(c, w)` in `p`. -/
def poolPop {α : Type} (d : α) (p : PoolMap α) (c w k : Nat) : PoolMap α × List α :=
  (poolSet p c w ((p c w).drop k), takePad d k (p c w))
/-- Flatten all buckets at levels `0 .. W_top` in column `c` into a single wire list. -/
def flattenPool {α : Type} (p : PoolMap α) (W_top c : Nat) : List α := (List.range (W_top + 1)).flatMap (p c)
private theorem listSum_flatMap {α β : Type} (l : List α) (f : α → List β) (w : β → Nat) : listSum (l.flatMap f) w =
    listSum l (fun a => listSum (f a) w) := by
  induction l with
  | nil => simp [listSum_nil]
  | cons _ _ ih => simp [List.flatMap_cons, listSum_append, listSum_cons, ih]
/-- Updating bucket `(c, w)` (`w ≤ W_top`) replaces `listSum (p c w) val` with `listSum xs val`. -/
theorem listSum_flattenPool_poolSet {α : Type} (p : PoolMap α) (c w W_top : Nat) (hw : w ≤ W_top) (xs : List α) (val :
    α → Nat) : listSum (flattenPool (poolSet p c w xs) W_top c) val + listSum (p c w) val = listSum (flattenPool p
    W_top c) val + listSum xs val := by
  simp only [flattenPool, listSum_flatMap]
  have heq : ∀ l : List Nat, l.Nodup → listSum l (fun w' => listSum (poolSet p c w xs c w') val) +
      (if w ∈ l then listSum (p c w) val else 0) = listSum l (fun w' => listSum (p c w') val) +
        (if w ∈ l then listSum xs val else 0) := fun l hnd => by
    induction l with | nil => simp [listSum_nil] | cons a rest ih =>
      rw [List.nodup_cons] at hnd; simp only [listSum_cons, List.mem_cons]; have ihr := ih hnd.2
      by_cases haw : a = w
      · subst haw; have hcongr := listSum_congr (l := rest)
          (f := fun w' => listSum (poolSet p c a xs c w') val) (g := fun w' => listSum (p c w') val) fun w' hw' =>
          congrArg (fun x => listSum x val) (by simp [poolSet, show w' ≠ a from fun h => hnd.1 (h ▸ hw')])
        rw [hcongr, show poolSet p c a xs c a = xs from by simp [poolSet]]; simp [hnd.1]; omega
      · have hor : (w = a ∨ w ∈ rest) ↔ w ∈ rest := ⟨fun h => h.resolve_left (Ne.symm haw), Or.inr⟩
        simp only [show poolSet p c w xs c a = p c a from by simp [poolSet, haw], hor]; omega
  simpa [List.mem_range.mpr (by omega : w < W_top + 1)] using heq (List.range (W_top + 1)) List.nodup_range
/-- Updating bucket `(c, w)` leaves `flattenPool` at every other column `c' ≠ c` unchanged. -/
theorem flattenPool_poolSet_ne {α : Type} (p : PoolMap α) {c c' w W_top : Nat} (hne : c' ≠ c) (xs : List α) :
    flattenPool (poolSet p c w xs) W_top c' = flattenPool p W_top c' := by
  simp only [flattenPool]; congr 1; funext w'; simp [poolSet, hne]
/-- Congruence for `colsWeightedSum` on columns `≤ S`. -/
theorem colsWeightedSum_congr {α : Type} {cols₁ cols₂ : Nat → List α} {val : α → Nat} {S : Nat} (h : ∀ c ≤ S, cols₁ c
    = cols₂ c) : colsWeightedSum cols₁ val S = colsWeightedSum cols₂ val S := by
  induction S with | zero => simp [colsWeightedSum, h 0 (Nat.le_refl 0)] | succ S ih =>
    simp only [colsWeightedSum]; rw [ih (fun c hc => h c (Nat.le_succ_of_le hc)), h _ (Nat.le_refl _)]
private theorem colsWeightedSum_poolSet_eq {α : Type} (p : PoolMap α) {c w S_top W_top : Nat} (hc : c ≤ S_top) (xs :
    List α) (val : α → Nat) (kL kR : Nat) (hcol : listSum (flattenPool (poolSet p c w xs) W_top c) val + kL = listSum
    (flattenPool p W_top c) val + kR) : colsWeightedSum (flattenPool (poolSet p c w xs) W_top) val S_top + 2 ^ c * kL
    = colsWeightedSum (flattenPool p W_top) val S_top + 2 ^ c * kR := by
  induction S_top with
  | zero => rcases Nat.eq_zero_of_le_zero hc with rfl; simpa [colsWeightedSum] using hcol
  | succ S ih =>
    simp only [colsWeightedSum]; by_cases hcs : c = S + 1
    · subst hcs
      have hmul : 2 ^ (S + 1) * listSum (flattenPool (poolSet p (S + 1) w xs) W_top (S + 1)) val + 2 ^ (S + 1) * kL =
          2 ^ (S + 1) * listSum (flattenPool p W_top (S + 1)) val + 2 ^ (S + 1) * kR := by
        rw [← Nat.mul_add, ← Nat.mul_add, hcol]
      rw [colsWeightedSum_congr (S := S) (val := val) fun c' _ =>
        flattenPool_poolSet_ne p (by omega) xs (c := S + 1) (w := w) (W_top := W_top) (c' := c')]; omega
    · rw [flattenPool_poolSet_ne p (by omega) xs (c := c) (w := w) (W_top := W_top) (c' := S + 1)]
      have := ih (by omega); omega
/-- Pushing `xs` into `(c, w)` (`c ≤ S_top`, `w ≤ W_top`) adds `2 ^ c * listSum xs val` to `colsWeightedSum`. -/
theorem colsWeightedSum_poolPush {α : Type} (p : PoolMap α) (c w S_top W_top : Nat) (hc : c ≤ S_top) (hw : w ≤ W_top)
    (xs : List α) (val : α → Nat) : colsWeightedSum (flattenPool (poolPush p c w xs) W_top) val S_top =
    colsWeightedSum (flattenPool p W_top) val S_top + 2 ^ c * listSum xs val := by
  have hcol := listSum_flattenPool_poolSet p c w W_top hw (p c w ++ xs) val; rw [listSum_append] at hcol
  simpa [poolPush] using colsWeightedSum_poolSet_eq p hc (p c w ++ xs) val 0 (listSum xs val) (by omega)
/-- Popping `k` wires from `(c, w)` (`c ≤ S_top`, `w ≤ W_top`) preserves `colsWeightedSum` with the popped list. -/
theorem colsWeightedSum_poolPop {α : Type} (d : α) (p : PoolMap α) (c w k S_top W_top : Nat) (hc : c ≤ S_top) (hw : w
    ≤ W_top) (val : α → Nat) (hd : val d = 0) : let res := poolPop d p c w k
    colsWeightedSum (flattenPool res.1 W_top) val S_top + 2 ^ c * listSum res.2 val =
      colsWeightedSum (flattenPool p W_top) val S_top := by
  have htd := listSum_takePad_add_drop d val hd k (p c w)
  have hcol := listSum_flattenPool_poolSet p c w W_top hw ((p c w).drop k) val
  simpa [poolPop] using colsWeightedSum_poolSet_eq p hc ((p c w).drop k) val (listSum (takePad d k (p c w)) val) 0
    (by omega)
/-- Abstract formula basis operations unifying `B2Form` (`B_2`) and `B_0`. -/
structure FormOps where
  Form : Nat → Type
  (constBool : ∀ {n : Nat}, Bool → Form n) (constFalse : ∀ {n : Nat}, Form n)
  (var : ∀ {n : Nat}, Fin n → Form n) (andGate : ∀ {n : Nat}, Form n → Form n → Form n)
  (eval : ∀ {n : Nat}, Form n → (Fin n → Bool) → Bool) (leafSize : ∀ {n : Nat}, Form n → Nat)
  (occCount : ∀ {n : Nat}, Form n → Fin n → Nat) (subst : ∀ {k n : Nat}, Form k → (Fin k → Form n) → Form n)
  (eval_constBool : ∀ {n : Nat} (b : Bool) (x : Fin n → Bool), eval (constBool (n := n) b) x = b)
  (leafSize_constBool : ∀ {n : Nat} (b : Bool), leafSize (constBool (n := n) b) = 0)
  (eval_constFalse : ∀ {n : Nat} (x : Fin n → Bool), eval (constFalse (n := n)) x = false)
  (leafSize_constFalse : ∀ {n : Nat}, leafSize (constFalse (n := n)) = 0)
  (eval_var : ∀ {n : Nat} (i : Fin n) (x : Fin n → Bool), eval (var i) x = x i)
  (leafSize_var : ∀ {n : Nat} (i : Fin n), leafSize (var i) = 1)
  (eval_andGate : ∀ {n : Nat} (a b : Form n) (x : Fin n → Bool), eval (andGate a b) x = (eval a x && eval b x))
  (leafSize_andGate : ∀ {n : Nat} (a b : Form n), leafSize (andGate a b) = leafSize a + leafSize b)
  (eval_subst : ∀ {k n : Nat} (φ : Form k) (args : Fin k → Form n) (x : Fin n → Bool),
    eval (subst φ args) x = eval φ (fun i => eval (args i) x))
  (leafSize_subst_le : ∀ {k n : Nat} (φ : Form k) (args : Fin k → Form n) {w : Fin k → Nat},
    (∀ i, leafSize (args i) ≤ w i) → leafSize (subst φ args) ≤ finSum (fun i => occCount φ i * w i))
  (fa3Reduce : ∀ {n : Nat}, Nat → (Nat → List (Form n)) → (Nat → List (Form n)))
  (fa3Reduce_length : ∀ {n : Nat} (S K : Nat) (cols : Nat → List (Form n)),
    (∀ s ≤ S, (cols s).length ≤ K + 2) → ∀ s ≤ S, (fa3Reduce K cols s).length ≤ 2)
  (fa3Reduce_sum : ∀ {n : Nat} (S K : Nat) (cols : Nat → List (Form n)) (x : Fin n → Bool),
    ∃ M : Nat, colsWeightedSum (fa3Reduce K cols) (fun f => (eval f x).toNat) S + 2 ^ (S + 1) * M =
      colsWeightedSum cols (fun f => (eval f x).toNat) S)
  (fa3Base : Nat) (fa3Base_pos : 1 ≤ fa3Base) (add2Factor : Nat) (add2Factor_pos : 1 ≤ add2Factor)
  (fa3Reduce_leafSize : ∀ {n : Nat} (K : Nat) (cols : Nat → List (Form n)) (B aBase : Rat),
    1 ≤ B → 1 ≤ aBase → (∀ s, ∀ f ∈ cols s, (leafSize f : Rat) ≤ B * aBase ^ s) →
    ∀ s, ∀ f ∈ fa3Reduce K cols s, (leafSize f : Rat) ≤ (fa3Base : Rat) ^ K * B * aBase ^ s)
  (add2Bit : ∀ {n : Nat}, List (Form n) → List (Form n) → Nat → Form n)
  (eval_add2Bit : ∀ {n : Nat} (as bs : List (Form n)) (k : Nat) (x : Fin n → Bool), eval (add2Bit as bs k) x =
    decide (((bitsVal (as.map (fun f => eval f x)) + bitsVal (bs.map (fun f => eval f x))) / 2 ^ k) % 2 = 1))
  (leafSize_add2Bit_extract_le : ∀ {n : Nat} (cols : Nat → List (Form n)) (S k : Nat) (C aBase : Rat),
    1 ≤ C → 1 ≤ aBase → (∀ s, ∀ f ∈ cols s, (leafSize f : Rat) ≤ C * aBase ^ s) →
    (leafSize (add2Bit (extractRow constFalse 0 cols S) (extractRow constFalse 1 cols S) k) : Rat) ≤
      (add2Factor : Rat) * ((k + 1 : Nat) : Rat) * C * aBase ^ k)
  (geConst : ∀ {n : Nat}, List (Form n) → Nat → Form n)
  (eval_geConst : ∀ {n : Nat} (ys : List (Form n)) (t : Nat) (x : Fin n → Bool),
    eval (geConst ys t) x = decide (t ≤ bitsVal (ys.map (fun f => eval f x))))
  (leafSize_geConst_le : ∀ {n : Nat} (ys : List (Form n)) (t : Nat), leafSize (geConst ys t) ≤ 2 * listSum ys leafSize)
  (shannonMSB : ∀ {n : Nat}, (Nat → Bool) → Nat → List (Nat × Form n) → Form n)
  (eval_shannonMSB : ∀ {n : Nat} (σ : Nat → Bool) (acc : Nat) (ps : List (Nat × Form n)) (x : Fin n → Bool),
    eval (shannonMSB σ acc ps) x = σ (acc + listSum ps (fun (w, f) => if eval f x then w else 0)))
  (leafSize_shannonMSB_le : ∀ {n : Nat} (σ : Nat → Bool) (acc : Nat) (y : Nat → Form n) (S : Nat),
    leafSize (shannonMSB σ acc (shannonBits y S)) ≤ shannonTreeBound (fun s => leafSize (y s)) S)
/-- `FormOps` instance for full-basis `B_2` formulas. -/
def b2FormOps : FormOps :=
  { Form := B2Form, constBool := B2Form.const, constFalse := .const false, var := B2Form.var, andGate := b2And,
    eval := B2Form.eval, leafSize := B2Form.leafSize, occCount := B2Form.occCount, subst := b2Subst,
    eval_constBool := fun _ _ => rfl, leafSize_constBool := fun _ => rfl, eval_constFalse := fun _ => rfl,
    leafSize_constFalse := rfl, eval_var := fun _ _ => rfl, leafSize_var := fun _ => rfl,
    eval_andGate := fun _ _ _ => by simp [B2Form.eval], leafSize_andGate := fun _ _ => by simp [B2Form.leafSize],
    eval_subst := eval_b2Subst, leafSize_subst_le := @leafSize_b2Subst_le, fa3Reduce := fa3ReduceRawB2,
    fa3Reduce_length := fa3ReduceRawB2_length, fa3Reduce_sum := fa3ReduceRawB2_sum, fa3Base := 6,
    fa3Base_pos := by decide, fa3Reduce_leafSize := @fa3ReduceRawB2_leafSize, add2Bit := add2BitB2,
    eval_add2Bit := eval_add2BitB2, add2Factor := 4, add2Factor_pos := by decide,
    leafSize_add2Bit_extract_le := @leafSize_add2BitB2_extract_le, geConst := geConstB2,
    eval_geConst := eval_geConstB2, leafSize_geConst_le := leafSize_geConstB2_le, shannonMSB := shannonMSB_B2,
    eval_shannonMSB := eval_shannonMSB_B2, leafSize_shannonMSB_le := leafSize_shannonMSB_B2_le }
/-- `FormOps` instance for standard-basis `B_0` formulas. -/
def b0FormOps : FormOps :=
  { Form := B0Form, constBool := B0Form.const, constFalse := .const false, var := B0Form.var, andGate := B0Form.and,
    eval := B0Form.eval, leafSize := B0Form.leafSize, occCount := B0Form.occCount, subst := B0Form.subst,
    eval_constBool := fun _ _ => rfl, leafSize_constBool := fun _ => rfl, eval_constFalse := fun _ => rfl,
    leafSize_constFalse := rfl, eval_var := fun _ _ => rfl, leafSize_var := fun _ => rfl,
    eval_andGate := fun _ _ _ => rfl, leafSize_andGate := fun _ _ => rfl, eval_subst := B0Form.eval_subst,
    leafSize_subst_le := @B0Form.leafSize_subst_le, fa3Reduce := fa3ReduceRawB0,
    fa3Reduce_length := fa3ReduceRawB0_length, fa3Reduce_sum := fa3ReduceRawB0_sum, fa3Base := 12,
    fa3Base_pos := by decide, fa3Reduce_leafSize := @fa3ReduceRawB0_leafSize, add2Bit := add2BitB0,
    eval_add2Bit := eval_add2BitB0, add2Factor := 8, add2Factor_pos := by decide,
    leafSize_add2Bit_extract_le := @leafSize_add2BitB0_extract_le, geConst := geConstB0,
    eval_geConst := eval_geConstB0, leafSize_geConst_le := leafSize_geConstB0_le, shannonMSB := shannonMSB_B0,
    eval_shannonMSB := eval_shannonMSB_B0, leafSize_shannonMSB_le := leafSize_shannonMSB_B0_le }
private def finCons {α : Type} {m : Nat} (x : α) (xs : Fin m → α) : Fin (m + 1) → α
  | ⟨0, _⟩ => x | ⟨k + 1, hk⟩ => xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
@[simp] private theorem finCons_zero {α : Type} {m : Nat} (x : α) (xs : Fin m → α) : finCons x xs 0 = x := rfl
@[simp] private theorem finCons_succ {α : Type} {m : Nat} (x : α) (xs : Fin m → α) (j : Fin m) :
    finCons x xs j.succ = xs j := by cases j; rfl
/-- Sequentially pop `m` indexed slots `(col, level, count)` from a `PoolMap`. -/
def popFin {α : Type} (d : α) (p : PoolMap α) : (m : Nat) → (Fin m → Nat × Nat × Nat) → PoolMap α × (Fin m → List α)
  | 0, _ => (p, fun i => Fin.elim0 i)
  | m + 1, coord => let c0 := coord 0; let (p1, got0) := poolPop d p c0.1 c0.2.1 c0.2.2
    let (p2, rest) := popFin d p1 m (fun i => coord i.succ); (p2, finCons got0 rest)
/-- Sequentially push `m` indexed output lists to `(col, level)` buckets in a `PoolMap`. -/
def pushFin {α : Type} (p : PoolMap α) : (m : Nat) → (Fin m → Nat × Nat) → (Fin m → List α) → PoolMap α
  | 0, _, _ => p
  | m + 1, c, outs => pushFin (poolPush p (c 0).1 (c 0).2 (outs 0)) m (fun i => c i.succ) (fun i => outs i.succ)
/-- Every wire returned by `popFin` has length equal to the requested count `(coord i).2.2`. -/
theorem popFin_length {α : Type} (d : α) (p : PoolMap α) (m : Nat) (coord : Fin m → Nat × Nat × Nat) (i : Fin m) :
    ((popFin d p m coord).2 i).length = (coord i).2.2 := by
  induction m generalizing p with | zero => exact Fin.elim0 i | succ m ih =>
    simp only [popFin]; rcases i with ⟨_ | k, hk⟩
    · exact length_takePad d _ _
    · exact ih _ (fun j => coord j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
@[simp] private theorem finSum_finZero (f : Fin 0 → Nat) : finSum f = 0 := by simp [finSum_eq_listSum]
private theorem finSum_finSucc {m : Nat} (f : Fin (m + 1) → Nat) : finSum f = f 0 + finSum (fun i : Fin m => f i.succ)
    := by
  simp only [finSum_eq_listSum, List.finRange_succ, listSum_cons]; congr 1
  induction (List.finRange m) with | nil => rfl | cons _ _ ih => simp only [List.map_cons, listSum_cons, ih]
/-- `popFin` preserves `colsWeightedSum` together with the popped slot sums. -/
theorem colsWeightedSum_popFin {α : Type} (d : α) (p : PoolMap α) (m S_top W_top : Nat)
    (coord : Fin m → Nat × Nat × Nat) (hc : ∀ i, (coord i).1 ≤ S_top) (hw : ∀ i, (coord i).2.1 ≤ W_top)
    (val : α → Nat) (hd : val d = 0) :
    let res := popFin d p m coord
    colsWeightedSum (flattenPool res.1 W_top) val S_top + finSum (fun i => 2 ^ (coord i).1 * listSum (res.2 i) val) =
      colsWeightedSum (flattenPool p W_top) val S_top := by
  induction m generalizing p with | zero => simp [popFin] | succ m ih =>
    simp only [popFin]; let p0 := poolPop d p (coord 0).1 (coord 0).2.1 (coord 0).2.2
    have h0 := colsWeightedSum_poolPop d p (coord 0).1 (coord 0).2.1 (coord 0).2.2 S_top W_top (hc 0) (hw 0) val hd
    have hrest := ih p0.1 (fun i => coord i.succ) (fun i => hc i.succ) (fun i => hw i.succ)
    have hfin := finSum_finSucc (fun i : Fin (m + 1) =>
      2 ^ (coord i).1 * listSum (finCons p0.2 (popFin d p0.1 m (fun j => coord j.succ)).2 i) val)
    simp only [finCons_zero, finCons_succ] at hfin
    rw [hfin, Nat.add_left_comm, hrest, Nat.add_comm _ (colsWeightedSum (flattenPool p0.1 W_top) val S_top), h0]
/-- `pushFin` adds `finSum (fun i => 2 ^ (coord i).1 * listSum (outs i) val)` to `colsWeightedSum`. -/
theorem colsWeightedSum_pushFin {α : Type} (p : PoolMap α) (m S_top W_top : Nat) (coord : Fin m → Nat × Nat) (outs :
    Fin m → List α) (hc : ∀ i, (coord i).1 ≤ S_top) (hw : ∀ i, (coord i).2 ≤ W_top) (val : α → Nat) : colsWeightedSum
    (flattenPool (pushFin p m coord outs) W_top) val S_top = colsWeightedSum (flattenPool p W_top) val S_top + finSum
    (fun i => 2 ^ (coord i).1 * listSum (outs i) val) := by
  induction m generalizing p with | zero => simp [pushFin] | succ m ih =>
    simp only [pushFin]
    have h0 := colsWeightedSum_poolPush p (coord 0).1 (coord 0).2 S_top W_top (hc 0) (hw 0) (outs 0) val
    rw [ih _ (fun i => coord i.succ) (fun i => outs i.succ) (fun i => hc i.succ) (fun i => hw i.succ), h0,
      finSum_finSucc (fun i : Fin (m + 1) => 2 ^ (coord i).1 * listSum (outs i) val)]; omega
/-- Exact bucket-length effect of `popFin` on `(c, w)`. -/
theorem popFin_bucket_len {α : Type} (d : α) (p : PoolMap α) (m : Nat) (coord : Fin m → Nat × Nat × Nat) (c w : Nat) :
    ((popFin d p m coord).1 c w).length = (p c w).length - finSum (fun i => if (coord i).1 = c ∧ (coord i).2.1 = w
    then (coord i).2.2 else 0) := by
  induction m generalizing p with | zero => simp [popFin] | succ m ih =>
    simp only [popFin]
    have hp1 : ((poolPop d p (coord 0).1 (coord 0).2.1 (coord 0).2.2).1 c w).length =
        (p c w).length - (if (coord 0).1 = c ∧ (coord 0).2.1 = w then (coord 0).2.2 else 0) := by
      dsimp only [poolPop, poolSet]; split
      · next h => rw [h.1, h.2]; simp [List.length_drop]
      · next h => simp [show ¬ ((coord 0).1 = c ∧ (coord 0).2.1 = w) from fun hm => h ⟨hm.1.symm, hm.2.symm⟩]
    rw [ih _ (fun i => coord i.succ), hp1,
      finSum_finSucc (fun i : Fin (m + 1) => if (coord i).1 = c ∧ (coord i).2.1 = w then (coord i).2.2 else 0),
      Nat.sub_sub]
/-- Exact bucket-length effect of `pushFin` on `(c, w)`. -/
theorem pushFin_bucket_len {α : Type} (p : PoolMap α) (m : Nat) (coord : Fin m → Nat × Nat) (outs : Fin m → List α) (c
    w : Nat) : (pushFin p m coord outs c w).length = (p c w).length + finSum (fun i => if (coord i).1 = c ∧ (coord
    i).2 = w then (outs i).length else 0) := by
  induction m generalizing p with | zero => simp [pushFin] | succ m ih =>
    simp only [pushFin]
    have hp1 : (poolPush p (coord 0).1 (coord 0).2 (outs 0) c w).length =
        (p c w).length + (if (coord 0).1 = c ∧ (coord 0).2 = w then (outs 0).length else 0) := by
      dsimp only [poolPush, poolSet]; split
      · next h => rw [h.1, h.2]; simp [List.length_append]
      · next h => simp [show ¬ ((coord 0).1 = c ∧ (coord 0).2 = w) from fun hm => h ⟨hm.1.symm, hm.2.symm⟩]
    rw [ih _ (fun i => coord i.succ) (fun i => outs i.succ), hp1,
      finSum_finSucc (fun i : Fin (m + 1) => if (coord i).1 = c ∧ (coord i).2 = w then (outs i).length else 0),
      Nat.add_assoc]
/-- Leaf-invariant preservation across `popFin`. -/
theorem popFin_leaf_ok {α : Type} (d : α) (p : PoolMap α) (m : Nat) (coord : Fin m → Nat × Nat × Nat) (P : Nat → Nat →
    α → Prop) (hd : ∀ c w, P c w d) (hp : ∀ c w, ∀ x ∈ p c w, P c w x) : (∀ c w, ∀ x ∈ (popFin d p m coord).1 c w, P c
    w x) ∧ (∀ i, ∀ x ∈ (popFin d p m coord).2 i, P (coord i).1 (coord i).2.1 x) := by
  induction m generalizing p with | zero => exact ⟨hp, fun i => Fin.elim0 i⟩ | succ m ih =>
    simp only [popFin]; let res0 := poolPop d p (coord 0).1 (coord 0).2.1 (coord 0).2.2
    have hp1 : ∀ c w, ∀ x ∈ res0.1 c w, P c w x := fun c w x hx => by
      dsimp only [res0, poolPop, poolSet] at hx; split at hx
      · next h => rcases h with ⟨rfl, rfl⟩; exact hp _ _ x (List.mem_of_mem_drop hx)
      · exact hp c w x hx
    have hrest := ih res0.1 (fun i => coord i.succ) hp1
    refine ⟨hrest.1, fun | ⟨0, _⟩ => fun x hx => (mem_takePad hx).elim (hp _ _ x) (fun h => h ▸ hd _ _)
                          | ⟨k + 1, hk⟩ => hrest.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩
/-- Leaf-invariant preservation across `pushFin`. -/
theorem pushFin_leaf_ok {α : Type} (p : PoolMap α) (m : Nat) (coord : Fin m → Nat × Nat) (outs : Fin m → List α) (P :
    Nat → Nat → α → Prop) (hp : ∀ c w, ∀ x ∈ p c w, P c w x) (ho : ∀ i, ∀ x ∈ outs i, P (coord i).1 (coord i).2 x) : ∀
    c w, ∀ x ∈ pushFin p m coord outs c w, P c w x := by
  induction m generalizing p with | zero => exact hp | succ m ih =>
    simp only [pushFin]; exact ih _ (fun i => coord i.succ) (fun i => outs i.succ) (fun c w x hx => by
      dsimp only [poolPush, poolSet] at hx; split at hx
      · next h => rcases h with ⟨rfl, rfl⟩; rw [List.mem_append] at hx; exact hx.elim (hp _ _ x) (ho 0 x)
      · exact hp c w x hx) (fun i => ho i.succ)
/-- Splitting `colsWeightedSum` at `S ≤ S_top` drops columns `> S` into a `2 ^ (S + 1)` multiple. -/
theorem colsWeightedSum_split_le {α : Type} (cols : Nat → List α) (w : α → Nat) {S S_top : Nat} (hle : S ≤ S_top) : ∃
    M : Nat, colsWeightedSum cols w S + 2 ^ (S + 1) * M = colsWeightedSum cols w S_top := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with | zero => exact ⟨0, by simp⟩ | succ k ih =>
    rcases ih (by omega) with ⟨M, hM⟩
    have hcw : colsWeightedSum cols w (S + (k + 1)) =
        colsWeightedSum cols w (S + k) + 2 ^ (S + k + 1) * listSum (cols (S + k + 1)) w := by
      rw [show S + (k + 1) = (S + k) + 1 from by omega, colsWeightedSum]
    have hp : 2 ^ (S + k + 1) = 2 ^ (S + 1) * 2 ^ k := by rw [show S + k + 1 = (S + 1) + k from by omega, Nat.pow_add]
    refine ⟨M + 2 ^ k * listSum (cols (S + k + 1)) w, ?_⟩
    rw [hcw, ← hM, hp, Nat.mul_add, ← Nat.mul_assoc (2 ^ (S + 1)) (2 ^ k)]; omega
/-- Helper exchanging `finSum` and `listSum`. -/
theorem finSum_listSum {m : Nat} {α : Type} (l : List α) (f : Fin m → α → Nat) : finSum (fun i => listSum l (f i)) =
    listSum l (fun a => finSum (fun i => f i a)) := by
  induction l with | nil => simp [listSum_nil, finSum_zero] | cons _ _ ih => simp only [listSum_cons, finSum_add, ih]
/-- Helper turning `listSum (l.filter p) f` into an un-filtered `listSum`. -/
theorem listSum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) : listSum (l.filter p) f = listSum l (fun
    a => if p a = true then f a else 0) := by
  induction l with | nil => simp [listSum_nil] | cons a _ ih =>
    simp only [List.filter_cons]; cases hp : p a <;> simp [listSum_cons, ih, hp]
/-- Filtering `List.finRange m` inside `listSum` matches `finSum` over an `if`. -/
theorem listSum_filter_finRange {m : Nat} (p : Fin m → Bool) (f : Fin m → Nat) : listSum ((List.finRange m).filter p)
    f = finSum (fun i => if p i = true then f i else 0) := by rw [listSum_filter, finSum_eq_listSum]
/-- On a duplicate-free list, summing an `a = t` indicator yields `g t` iff `t ∈ l`. -/
theorem listSum_ite_eq_of_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (t : α) (g : α → Nat) :
    listSum l (fun a => if a = t then g a else 0) = if t ∈ l then g t else 0 := by
  induction l with | nil => simp [listSum_nil] | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [listSum_cons, List.mem_cons]; by_cases hat : a = t
    · subst hat; have hzero : listSum rest (fun b => if b = a then g b else 0) = 0 :=
        (listSum_congr fun b hb => by simp [show b ≠ a from fun h => hnd.1 (h ▸ hb)]).trans (listSum_zero rest)
      simp [hzero]
    · simp only [hat, ↓reduceIte, Ne.symm hat, false_or, ih hnd.2, Nat.zero_add]
/-- Generic `foldl` invariant preservation lemma. -/
theorem foldl_preserve {α β : Type} (step : β → α → β) (l : List α) (P : β → Prop) (hstep : ∀ b u, u ∈ l → P b → P
    (step b u)) {b₀ : β} (hb : P b₀) : P (l.foldl step b₀) := by
  induction l generalizing b₀ with
  | nil => exact hb
  | cons u _ ih => exact ih (fun b v hv => hstep b v (List.mem_cons_of_mem u hv)) (hstep b₀ u List.mem_cons_self hb)
/-- Monotone-phase trace length identity: `(initLen + totalPush) - totalPop`. -/
theorem trace_bucket_len_foldl {Step : Type} (l : List Step) (stepLen : Nat → Step → Nat) (pu po : Step → Nat)
    (initLen : Nat) (hupd : ∀ acc u, u ∈ l → stepLen acc u = (acc - po u) + pu u) (hdisj : ∀ u ∈ l, po u = 0 ∨ pu u =
    0) (hpw : List.Pairwise (fun u v => 0 < po u → pu v = 0) l) : l.foldl stepLen initLen = (initLen + listSum l pu) -
    listSum l po := by
  induction l generalizing initLen with | nil => simp [listSum_nil] | cons u rest ih =>
    rw [List.pairwise_cons] at hpw; have hu_mem : u ∈ u :: rest := List.mem_cons_self
    simp only [List.foldl_cons, listSum_cons, hupd initLen u hu_mem]
    rw [ih _ (fun a v hv => hupd a v (List.mem_cons_of_mem u hv))
      (fun v hv => hdisj v (List.mem_cons_of_mem u hv)) hpw.2]
    rcases Nat.eq_zero_or_pos (po u) with h0 | hpo_pos
    · rw [h0]; omega
    · have hpu0 := (hdisj u hu_mem).resolve_left (Nat.ne_of_gt hpo_pos)
      have hrest0 : listSum rest pu = 0 := (listSum_congr fun v hv => hpw.1 v hv hpo_pos).trans (listSum_zero rest)
      rw [hpu0, hrest0, Nat.add_zero, Nat.add_zero, Nat.sub_sub]
/-- Count how many indices in `List.range k` lie in `[A, B)`. -/
theorem listSum_range_interval (k A B : Nat) : listSum (List.range k) (fun w => if A ≤ w ∧ w < B then 1 else 0) ≤ min
    k B - A := by
  induction k with | zero => simp [listSum_nil] | succ k ih =>
    rw [List.range_succ, listSum_append, listSum_cons, listSum_nil, Nat.add_zero]
    by_cases h : A ≤ k ∧ k < B <;> simp only [h, and_self, ↓reduceIte] <;> omega
private def stepRow (S slope y L_cut : Nat) : List (Nat × Nat) :=
  (List.range (S + 1)).filterMap fun c => if slope * c + y < L_cut then some (c, slope * c + y) else none
/-- Canonical topological-rank schedule `(c, slope * c + r)` across `c ≤ S, L0 ≤ r, < L_cut`. -/
def allSteps (S slope L0 L_cut : Nat) : List (Nat × Nat) :=
  (List.range (L_cut - L0)).flatMap fun d => stepRow S slope (L0 + d) L_cut
/-- Exact coordinate characterization of `allSteps`. -/
theorem mem_allSteps {S slope L0 L_cut c L : Nat} : (c, L) ∈ allSteps S slope L0 L_cut ↔ c ≤ S ∧ slope * c + L0 ≤ L ∧
    L < L_cut := by
  simp only [allSteps, stepRow, List.mem_flatMap, List.mem_filterMap, List.mem_range]; constructor
  · rintro ⟨d, _, c', _, hsome⟩; split at hsome
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl⟩; omega
    · simp at hsome
  · rintro ⟨hc, hlo, hlt⟩; refine ⟨L - slope * c - L0, by omega, c, by omega, ?_⟩
    rw [show slope * c + (L0 + (L - slope * c - L0)) = L from by omega]; simp only [hlt, ↓reduceIte]
private theorem nodup_stepRow (S slope y L_cut : Nat) : (stepRow S slope y L_cut).Nodup := by
  have hgen : ∀ l : List Nat, l.Nodup →
      (l.filterMap fun c => if slope * c + y < L_cut then some (c, slope * c + y) else none).Nodup := by
    intro l hnd; induction l with | nil => simp | cons a _ ih =>
      rw [List.nodup_cons] at hnd; simp only [List.filterMap_cons]; by_cases hlt : slope * a + y < L_cut
      · simp only [hlt, ↓reduceIte, List.nodup_cons]; refine ⟨fun hm => ?_, ih hnd.2⟩
        rcases List.mem_filterMap.mp hm with ⟨b, hb, hs⟩; split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hnd.1 (hs.1 ▸ hb)
        · simp at hs
      · simp only [hlt, ↓reduceIte]; exact ih hnd.2
  exact hgen (List.range (S + 1)) List.nodup_range
private theorem pairwise_flatMap_rank {S slope L0 L_cut : Nat} : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) → ((l.flatMap
    fun d => stepRow S slope (L0 + d) L_cut).Pairwise (fun u v : Nat × Nat => u.2 - slope * u.1 ≤ v.2 - slope * v.1))
    := by
  intro l hpw; induction l with | nil => simp | cons d _ ih =>
    rw [List.pairwise_cons] at hpw; rw [List.flatMap_cons, List.pairwise_append]
    have hr : ∀ d' u, u ∈ stepRow S slope (L0 + d') L_cut → u.2 - slope * u.1 = L0 + d' := fun d' ⟨_, _⟩ hm => by
      rcases List.mem_filterMap.mp hm with ⟨c, _, hs⟩; split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩; dsimp only; omega
      · simp at hs
    have hself : ∀ {m : List (Nat × Nat)}, (∀ u ∈ m, u.2 - slope * u.1 = L0 + d) →
        m.Pairwise (fun u v => u.2 - slope * u.1 ≤ v.2 - slope * v.1) := fun {m} hm => by
      induction m with | nil => simp | cons x _ ihx =>
        rw [List.pairwise_cons]; exact ⟨fun y hy => by
          have := hm x List.mem_cons_self; have := hm y (List.mem_cons_of_mem x hy); omega,
          ihx fun z hz => hm z (List.mem_cons_of_mem x hz)⟩
    refine ⟨hself (hr d), ih hpw.2, fun u hu v hv => ?_⟩
    rcases List.mem_flatMap.mp hv with ⟨d', hd', hv'⟩; have := hr d u hu; have := hr d' v hv'
    have := hpw.1 d' hd'; omega
private theorem pairwise_lt_range (k : Nat) : (List.range k).Pairwise (· < ·) := by
  induction k with | zero => simp | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, by simp, fun a ha b hb => by rw [List.mem_range] at ha; rw [List.mem_singleton] at hb; omega⟩
/-- `allSteps` contains no duplicate coordinates. -/
theorem nodup_allSteps (S slope L0 L_cut : Nat) : (allSteps S slope L0 L_cut).Nodup := by
  dsimp only [allSteps]
  have hgen : ∀ l : List Nat, l.Nodup → (l.flatMap fun d => stepRow S slope (L0 + d) L_cut).Nodup := by
    intro l hnd; induction l with | nil => simp | cons d _ ih =>
      rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_stepRow S slope (L0 + d) L_cut, ih hnd.2, fun u hu v hv heq => ?_⟩
      subst heq; rcases List.mem_filterMap.mp hu with ⟨_, _, h1⟩; rcases List.mem_flatMap.mp hv with ⟨d2, hd2, hv2⟩
      rcases List.mem_filterMap.mp hv2 with ⟨_, _, h2⟩; split at h1; split at h2
      · simp only [Option.some.injEq] at h1 h2; rcases Prod.mk.inj (h1.trans h2.symm) with ⟨rfl, _⟩
        exact hnd.1 ((show d = d2 from by omega) ▸ hd2)
      · simp at h2
      · simp at h1
  exact hgen (List.range (L_cut - L0)) List.nodup_range
/-- `allSteps` visits unit coordinates in nondecreasing topological rank `L - slope * c`. -/
theorem pairwise_rank_allSteps (S slope L0 L_cut : Nat) : (allSteps S slope L0 L_cut).Pairwise (fun u v : Nat × Nat =>
    u.2 - slope * u.1 ≤ v.2 - slope * v.1) :=
  pairwise_flatMap_rank ((pairwise_lt_range _).imp fun h => Nat.le_of_lt h)
/-- Apply a tuple-gadget batchwise across `k` parallel slices of `inN` wire lists. -/
def mapFinLists {α β : Type} {inN outN : Nat} (d : α) (g : (Fin inN → α) → Fin outN → β) :
    Nat → (Fin inN → List α) → Fin outN → List β
  | 0, _ => fun _ => []
  | k + 1, lists => fun r => g (fun i => (lists i).headD d) r :: mapFinLists d g k (fun i => (lists i).tail) r
/-- Every output list produced by `mapFinLists` has length `k`. -/
theorem mapFinLists_length {α β : Type} {inN outN : Nat} (d : α) (g : (Fin inN → α) → Fin outN → β) (k : Nat) (lists :
    Fin inN → List α) (r : Fin outN) : (mapFinLists d g k lists r).length = k := by
  induction k generalizing lists with | zero => rfl | succ _ ih => simp [mapFinLists, ih]
/-- Membership witness for `mapFinLists`. -/
theorem mapFinLists_mem {α β : Type} {inN outN : Nat} (d : α) (g : (Fin inN → α) → Fin outN → β) (P : Fin inN → α →
    Prop) (hd : ∀ i, P i d) (k : Nat) (lists : Fin inN → List α) (hl : ∀ i, ∀ a ∈ lists i, P i a) (r : Fin outN) {y :
    β} (hy : y ∈ mapFinLists d g k lists r) : ∃ xs : Fin inN → α, (∀ i, P i (xs i)) ∧ y = g xs r := by
  induction k generalizing lists with
  | zero => simp [mapFinLists] at hy
  | succ k ih =>
    simp only [mapFinLists, List.mem_cons] at hy; rcases hy with rfl | ht
    · refine ⟨fun i => (lists i).headD d, fun i => ?_, rfl⟩
      cases h : lists i with | nil => simp [h, hd i] | cons a _ => simp [h]; exact hl i a (h ▸ List.mem_cons_self)
    · exact ih (fun i => (lists i).tail) (fun i a ha => by
        cases h : lists i with | nil => simp [h] at ha | cons _ _ => simp [h] at ha; exact hl i a (h ▸ .tail _ ha)) ht
private theorem list_eq_headD_cons_tail {α : Type} (d : α) (l : List α) (h : 0 < l.length) : l = l.headD d :: l.tail
    := by cases l with | nil => simp at h | cons _ _ => rfl
/-- Weighted evaluation conservation across `mapFinLists` when every input list has length `k`. -/
theorem mapFinLists_weighted_sum {α : Type} {inN outN : Nat} (d : α) (g : (Fin inN → α) → Fin outN → α) (inSig : Fin
    inN → Nat) (outSig : Fin outN → Nat) (ev : α → Nat) (hg : ∀ xs : Fin inN → α, finSum (fun r => 2 ^ outSig r * ev
    (g xs r)) = finSum (fun i => 2 ^ inSig i * ev (xs i))) (k : Nat) (lists : Fin inN → List α) (hlen : ∀ i, (lists
    i).length = k) : finSum (fun r => 2 ^ outSig r * listSum (mapFinLists d g k lists r) ev) = finSum (fun i => 2 ^
    inSig i * listSum (lists i) ev) := by
  induction k generalizing lists with
  | zero => simp [mapFinLists, fun i => List.length_eq_zero_iff.mp (hlen i), listSum_nil]
  | succ k ih =>
    simp only [mapFinLists, listSum_cons, Nat.mul_add, finSum_add]
    have hih := ih (fun i => (lists i).tail) fun i => by rw [List.length_tail, hlen i]; simp
    have hhd := hg (fun i => (lists i).headD d)
    have hsp : finSum (fun i => 2 ^ inSig i * listSum (lists i) ev) =
        finSum (fun i => 2 ^ inSig i * ev ((lists i).headD d)) +
          finSum (fun i => 2 ^ inSig i * listSum (lists i).tail ev) := by
      rw [← finSum_add]; refine finSum_congr fun i => ?_; cases hl : lists i with
      | nil => have := hlen i; simp [hl] at this
      | cons _ _ => simp [listSum_cons, Nat.mul_add]
    omega
/-- `2 ^ Nat.log2 n ≤ n` for `n ≥ 1`. -/
theorem nat_two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)
/-- `n < 2 ^ (Nat.log2 n + 1)` for `n ≥ 1`. -/
theorem nat_lt_two_pow_log2_succ {n : Nat} (hn : 1 ≤ n) : n < 2 ^ (Nat.log2 n + 1) :=
  (Nat.log2_lt (Nat.ne_of_gt hn)).mp (Nat.lt_succ_self _)
/-- `2 ^ (Nat.log2 n + 1) ≤ 2 * n` for `n ≥ 1`. -/
theorem nat_two_pow_log2_succ_le {n : Nat} (hn : 1 ≤ n) : 2 ^ (Nat.log2 n + 1) ≤ 2 * n := by
  have h := nat_two_pow_log2_le hn; rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 h
private theorem finSum_nonzero {m : Nat} (f : Fin m → Nat) (hf : 0 < finSum f) : ∃ i, 0 < f i :=
  Classical.byContradiction fun hno => by
    have := (finSum_congr fun i => Nat.eq_zero_of_not_pos (fun hp => hno ⟨i, hp⟩)).trans finSum_zero; omega
private theorem rat_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem trace_bucket_len_of_rank {Step α : Type} (steps : List Step) (R : Step → Step → Prop) (hpw_rank :
    steps.Pairwise R) (hrefl : ∀ u, R u u) (stepFn : α → Step → α) (proj : α → Nat) (po pu : Step → Nat) (init : α)
    (hstep : ∀ s u, proj (stepFn s u) = (proj s - po u) + pu u) (hrev : ∀ u ∈ steps, ∀ v ∈ steps, 0 < po u → 0 < pu v
    → ¬ R u v) : proj (steps.foldl stepFn init) = (proj init + listSum steps pu) - listSum steps po := by
  have hdisj : ∀ u ∈ steps, po u = 0 ∨ pu u = 0 := fun u hu => by
    rcases Nat.eq_zero_or_pos (po u) with h0 | hpo; exact Or.inl h0
    rcases Nat.eq_zero_or_pos (pu u) with h0' | hpu; exact Or.inr h0'
    exact absurd (hrefl u) (hrev u hu u hu hpo hpu)
  have hsub : ∀ {l : List Step}, (∀ x ∈ l, x ∈ steps) → l.Pairwise R →
      l.Pairwise (fun u v => 0 < po u → pu v = 0) := fun {l} hl hpl => by
    induction l with | nil => simp | cons a _ ih =>
      rw [List.pairwise_cons] at hpl ⊢
      refine ⟨fun b hb hpoa => ?_, ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) hpl.2⟩
      rcases Nat.eq_zero_or_pos (pu b) with h0 | hpub; exact h0
      exact absurd (hpl.1 b hb) (hrev a (hl a List.mem_cons_self) b (hl b (List.mem_cons_of_mem a hb)) hpoa hpub)
  have hfold : ∀ (l : List Step) (s : α), proj (l.foldl stepFn s) =
      l.foldl (fun len u => (len - po u) + pu u) (proj s) := fun l s => by
    induction l generalizing s with | nil => rfl | cons u _ ih => simp only [List.foldl_cons]; rw [ih, hstep]
  rw [hfold]
  exact trace_bucket_len_foldl steps (fun len u => (len - po u) + pu u) pu po (proj init) (fun _ _ _ => rfl)
    hdisj (hsub (fun _ hx => hx) hpw_rank)
private theorem listSum_steps_fin {Step : Type} [DecidableEq Step] (steps : List Step) (hnd : steps.Nodup) {m : Nat}
    (P : Step → Fin m → Prop) [∀ u i, Decidable (P u i)] (active : Step → Bool) (coord : Fin m → Step) (hcond : Fin m
    → Prop) [∀ i, Decidable (hcond i)] (heqv : ∀ u ∈ steps, ∀ i, (active u = true ∧ P u i) ↔ (u = coord i ∧ hcond i))
    (term : Step → Nat) : listSum steps (fun u => if active u = true then finSum (fun i : Fin m => if P u i then term
    u else 0) else 0) = finSum (fun i : Fin m => if hcond i ∧ coord i ∈ steps then term (coord i) else 0) := by
  rw [show listSum steps (fun u => if active u = true then finSum (fun i : Fin m => if P u i then term u else 0)
      else 0) = listSum steps (fun u => finSum fun i : Fin m => if active u = true ∧ P u i then term u else 0) from
    listSum_congr fun u _ => by by_cases hub : active u = true <;> simp [hub, finSum_zero], ← finSum_listSum]
  refine finSum_congr fun i => ?_
  have hsub : listSum steps (fun u => if active u = true ∧ P u i then term u else 0) =
      listSum steps (fun u => if u = coord i then if hcond i then term (coord i) else 0 else 0) :=
    listSum_congr fun u hu => by
      by_cases hp : active u = true ∧ P u i
      · have hq := (heqv u hu i).mp hp; simp only [eq_true hp, eq_true hq.1, eq_true hq.2, ↓reduceIte]; rw [hq.1]
      · simp only [eq_false hp, ↓reduceIte]; by_cases heq : u = coord i <;> by_cases hh : hcond i <;> simp [heq, hh]
        exact absurd ((heqv u hu i).mpr ⟨heq, hh⟩) hp
  rw [hsub, listSum_ite_eq_of_nodup hnd]
  by_cases hm : coord i ∈ steps <;> (by_cases hh : hcond i <;> simp [hm, hh])
private theorem subst_leaf_rat_le (ops : FormOps) {k n : Nat} (tmpl : ops.Form k) (args : Fin k → ops.Form n) (occ :
    Fin k → Nat) (hocc : ∀ i, ops.occCount tmpl i = occ i) (B : Rat) (w : Fin k → Rat) (hargs : ∀ i, (ops.leafSize
    (args i) : Rat) ≤ B * w i) : (ops.leafSize (ops.subst tmpl args) : Rat) ≤ B * listRatSum ((List.finRange k).map
    fun i => (occ i : Rat) * w i) := by
  have hcast := Rat.natCast_le_natCast.mpr (Nat.le_trans
    (ops.leafSize_subst_le tmpl args (w := fun i => ops.leafSize (args i)) (fun _ => Nat.le_refl _))
    (Nat.le_of_eq (finSum_congr fun i => by rw [hocc i])))
  rw [finSum_eq_listSum, natCast_listSum] at hcast
  have hcast' : (ops.leafSize (ops.subst tmpl args) : Rat) ≤
      listRatSum ((List.finRange k).map fun i => (occ i : Rat) * (ops.leafSize (args i) : Rat)) :=
    Rat.le_trans hcast (rat_le_of_eq (congrArg listRatSum (List.map_congr_left fun i _ => Rat.natCast_mul _ _)))
  refine Rat.le_trans hcast' ?_
  rw [listRatSum_mul_left]; apply listRatSum_le_listRatSum; intro i _
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (hargs i) (Rat.natCast_le_natCast.mpr (Nat.zero_le (occ i))))
    (rat_le_of_eq (by rw [← Rat.mul_assoc (occ i : Rat), Rat.mul_comm (occ i : Rat) B, Rat.mul_assoc B]))
/-! ## Section 3: Shared `Rat`/`Fp` Lifting Helpers & `StdCSA` Schedules (`SYM_n`) -/
private instance : Std.Associative (· * · : Rat → Rat → Rat) := ⟨Rat.mul_assoc⟩
private instance : Std.Commutative (· * · : Rat → Rat → Rat) := ⟨Rat.mul_comm⟩
private instance : Std.Associative (· + · : Rat → Rat → Rat) := ⟨Rat.add_assoc⟩
private instance : Std.Commutative (· + · : Rat → Rat → Rat) := ⟨Rat.add_comm⟩
private theorem rat_one_pow (k : Nat) : (1 : Rat) ^ k = 1 := by
  induction k with | zero => rfl | succ _ ih => rw [Rat.pow_succ, ih, Rat.mul_one]
private theorem rat_pow_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : Nat) : a ^ k ≤ 1 := by
  induction k with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ _ ih => rw [Rat.pow_succ]; simpa [Rat.one_mul] using rat_mul_le_mul ih ha1 (Rat.pow_nonneg ha0) ha0
private theorem rat_assoc_pull (m a b c : Rat) : m * (a * b * c) = a * (m * b * c) := by ac_rfl
private theorem gateCount_tail_le {mult G0 MCut lamNum lamDen L_cut L_p K unitMax : Nat} (hld : 0 < lamDen) (hlt :
    lamDen < lamNum) (_hM : 0 < MCut) (hG0_L : (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L_cut ≤ (MCut : Rat))
    (hdiff : L_cut ≤ L_p + K) (hcap : (MCut : Rat) * ((lamNum : Rat) / (lamDen : Rat)) ^ K ≤ (unitMax : Rat)) :
    gateCount mult G0 lamNum lamDen L_p ≤ mult * unitMax := by
  let lam := (lamNum : Rat) / (lamDen : Rat); let lamInv := (lamDen : Rat) / (lamNum : Rat)
  have hdr := rat_natCast_lt_natCast.mpr hld; have hnr := rat_natCast_lt_natCast.mpr (Nat.lt_trans hld hlt)
  have hlam1 : (1 : Rat) ≤ lam := by
    rw [rat_le_div_iff hdr, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hlt)
  have hi0 := Rat.le_of_lt (rat_div_pos hdr hnr)
  have hlm : lamInv * lam = 1 := by
    simp only [lamInv, lam, Rat.div_def]
    rw [show (lamDen : Rat) * (lamNum : Rat)⁻¹ * ((lamNum : Rat) * (lamDen : Rat)⁻¹) =
        ((lamNum : Rat) * (lamNum : Rat)⁻¹) * ((lamDen : Rat) * (lamDen : Rat)⁻¹) by ac_rfl,
      Rat.mul_inv_cancel _ (fun h => by rw [h] at hnr; exact Rat.lt_irrefl hnr),
      Rat.mul_inv_cancel _ (fun h => by rw [h] at hdr; exact Rat.lt_irrefl hdr), Rat.one_mul]
  have hsp : lamInv ^ L_p ≤ lamInv ^ L_cut * lam ^ K := by
    by_cases hLp : L_p ≤ L_cut
    · have heq : lamInv ^ L_p = lamInv ^ L_cut * lam ^ (L_cut - L_p) := by
        rw [← Rat.mul_one (lamInv ^ L_p), ← rat_one_pow (L_cut - L_p), ← hlm, rat_mul_pow,
            ← Rat.mul_assoc, ← rat_pow_add, show L_p + (L_cut - L_p) = L_cut from by omega]
      exact heq ▸ Rat.mul_le_mul_of_nonneg_left (rat_pow_le_pow_right hlam1 (by omega)) (Rat.pow_nonneg hi0)
    · have hi1 : lamInv ≤ 1 := by
        rw [rat_div_le_iff hnr, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hlt)
      have h1 : lamInv ^ L_p ≤ lamInv ^ L_cut := by
        rw [show L_p = L_cut + (L_p - L_cut) from by omega, rat_pow_add]
        simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (rat_pow_le_one hi0 hi1 _) (Rat.pow_nonneg hi0)
      exact Rat.le_trans h1
        (by simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (rat_pow_ge_one hlam1 K) (Rat.pow_nonneg hi0))
  have hm0 := Rat.natCast_le_natCast.mpr (Nat.zero_le mult)
  have hdiv : (gateCount mult G0 lamNum lamDen L_p : Rat) ≤ (mult : Rat) * ((G0 : Rat) * lamInv ^ L_p) := by
    dsimp only [gateCount]
    have hp := rat_natCast_lt_natCast.mpr (Nat.pow_pos (Nat.lt_trans hld hlt) : 0 < lamNum ^ L_p)
    rw [show (mult : Rat) * ((G0 : Rat) * lamInv ^ L_p) = ((mult * G0 * lamDen ^ L_p : Nat) : Rat) /
        ((lamNum ^ L_p : Nat) : Rat) from by
      dsimp only [lamInv]; rw [rat_frac_pow (Nat.lt_trans hld hlt), Rat.div_def, Rat.div_def]
      simp only [Rat.natCast_mul]; ac_rfl, rat_le_div_iff hp, ← Rat.natCast_mul, Nat.mul_assoc mult G0]
    exact Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self _ _)
  have h1 := Rat.le_trans hdiv (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left hsp (Rat.natCast_le_natCast.mpr (Nat.zero_le _))) hm0)
  rw [← Rat.mul_assoc (G0 : Rat)] at h1
  have h2 := Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hG0_L
    (Rat.pow_nonneg (Rat.le_trans (by decide : (0 : Rat) ≤ 1) hlam1))) hm0)
  have h3 := Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_left hcap hm0)
  rw [← Rat.natCast_mul] at h3; exact Rat.natCast_le_natCast.mp h3
private theorem outGateCount_le {mult G0 MCut lamNum lamDen L0 maxOutShift L_cut w_b unitMax : Nat} {sh : Int} (hld :
    0 < lamDen) (hlt : lamDen < lamNum) (hM : 0 < MCut) (hG0_L : (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^
    L_cut ≤ (MCut : Rat)) (hcap : (MCut : Rat) * ((lamNum : Rat) / (lamDen : Rat)) ^ (L0 + maxOutShift) ≤ (unitMax :
    Rat)) (hsh : sh ≤ (maxOutShift : Int)) (hnn : (0 : Int) ≤ (w_b : Int) - sh) (hlo : L_cut - L0 ≤ w_b) (hlt_w :
    ((w_b : Int) - sh).toNat < L_cut) : gateCount mult G0 lamNum lamDen ((w_b : Int) - sh).toNat ≤ if w_b < L_cut +
    maxOutShift then mult * unitMax else 0 := by
  have h1 : (w_b : Int) - sh < (L_cut : Int) := by
    have : (((w_b : Int) - sh).toNat : Int) < (L_cut : Int) := Int.ofNat_lt.mpr hlt_w
    have := Int.toNat_of_nonneg hnn; omega
  have hwb : w_b < L_cut + maxOutShift := by omega
  simp only [hwb, ↓reduceIte]
  exact gateCount_tail_le hld hlt hM hG0_L (by have := Int.toNat_of_nonneg hnn; omega) hcap
private theorem slope_sub_cast (slope c a : Nat) (h : a ≤ c) : (slope : Int) * ((c - a : Nat) : Int) = (slope : Int) *
    (c : Int) - (slope : Int) * (a : Int) := by rw [Int.ofNat_sub h, Int.mul_sub]
private theorem gateCount_ge_of_rat {G0 lamNum lamDen L0 n : Nat} (hld : 0 < lamDen) (hlt : lamDen < lamNum) (h : (n :
    Rat) ≤ (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0) : n ≤ gateCount 1 G0 lamNum lamDen L0 := by
  have hp := Nat.pow_pos (Nat.lt_trans hld hlt) (n := L0)
  rw [rat_frac_pow (Nat.lt_trans hld hlt), Rat.div_def, ← Rat.mul_assoc, ← Rat.natCast_mul, ← Rat.div_def,
      rat_le_div_iff (rat_natCast_lt_natCast.mpr hp), ← Rat.natCast_mul] at h
  exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.one_mul] using Rat.natCast_le_natCast.mp h)
private theorem unitMax_of_fp {MCut lamNum lamDen E qU : Nat} (hld : 0 < lamDen) (hM : 0 < MCut) (hfp : fpLe (powUp
    (ofFracUp lamNum lamDen) E) (powDown (ofFracDown qU MCut) 1) = true) : (MCut : Rat) * ((lamNum : Rat) / (lamDen :
    Rat)) ^ E ≤ (qU : Rat) := by
  have h := rat_frac_pow_le_of_fp hld hM E 1 hfp; rw [Rat.pow_one] at h
  have hr := (rat_le_div_iff (rat_natCast_lt_natCast.mpr hM)).mp h; rwa [Rat.mul_comm] at hr
private theorem fpListCons_of_fp {lamNum lamDen mNum mDen MCut G0 W : Nat} (prod cons : List (Nat × Nat × Int)) (hld :
    0 < lamDen) (hln : 0 < lamNum) (hmd : 0 < mDen) (hG0 : 0 < G0) (hW : (MCut : Rat) < (G0 : Rat) * ((lamDen : Rat) /
    (lamNum : Rat)) ^ W) (hpg : ∀ c m (sh : Int), (c, m, sh) ∈ prod → (0 : Int) ≤ (W : Int) - sh) (hcg : ∀ c m (sh :
    Int), (c, m, sh) ∈ cons → (0 : Int) ≤ (W : Int) + sh) (hcons_bound : consCoeffSum cons * mDen ≤ mNum * MCut)
    (hcheck : fpShiftConsCheck lamNum lamDen prod cons mNum mDen = true) : listSum prod (fun (c, m, sh) => c *
    gateCount m G0 lamNum lamDen ((W : Int) - sh).toNat) ≤ listSum cons (fun (c, m, sh) => c * gateCount m G0 lamNum
    lamDen ((W : Int) + sh).toNat) := by
  have h1 : ((consCoeffSum cons + 0 : Nat) : Rat) ≤ ((mNum : Rat) / (mDen : Rat)) * (MCut : Rat) := by
    rw [Rat.div_def, show (mNum : Rat) * (mDen : Rat)⁻¹ * (MCut : Rat) = (mNum : Rat) * (MCut : Rat) * (mDen : Rat)⁻¹
      by ac_rfl, ← Rat.div_def, rat_le_div_iff (rat_natCast_lt_natCast.mpr hmd), ← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (by omega)
  simpa only [Nat.add_zero] using fpShiftConsCheck_sound lamNum lamDen prod cons mNum mDen G0 W 0
    hld hln hmd hG0 hcheck hpg hcg (Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hW)
      (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le mNum)) (rat_natCast_lt_natCast.mpr hmd))))
private theorem init_drain_of_fp {req C2 MCutDen lamNum lamDen L0 : Nat} (hMCut : 0 < MCutDen) (hlam : 0 < lamNum)
    (hreq : 1 ≤ req) (hcert : (req : Rat) ≤ ((C2 : Rat) / (MCutDen : Rat)) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0) :
    (1 : Rat) ≤ (C2 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0 :=
  Rat.le_trans (Rat.natCast_le_natCast.mpr hreq) (Rat.le_trans hcert (Rat.mul_le_mul_of_nonneg_right
    (by rw [rat_div_le_iff (rat_natCast_lt_natCast.mpr hMCut), ← Rat.natCast_mul]
        exact Rat.natCast_le_natCast.mpr (Nat.le_mul_of_pos_right C2 hMCut))
    (Rat.pow_nonneg (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hlam)))))
private theorem stdRowLeaf_of_fp {inN qNum qDen L0 outSig L : Nat} (inSig : Fin inN → Nat) (inShift : Fin inN → Nat)
    (occRow : Fin inN → Nat) (outShift : Int) (hqd : 0 < qDen) (hL : L0 ≤ L) (hin : ∀ i : Fin inN, inShift i ≤ L0)
    (hout : (0 : Int) ≤ (L0 : Int) + outShift) (hcheck : fpWeightedRowCheck qNum qDen L0 ((List.finRange inN).map fun
    i => (occRow i * 1999 ^ inSig i, 1000 ^ inSig i, inShift i)) (1999 ^ outSig) (1000 ^ outSig) outShift = true) :
    listRatSum ((List.finRange inN).map fun i => (occRow i : Rat) * (((1999 : Rat) / 1000) ^ inSig i) * (((qNum : Rat)
    / (qDen : Rat)) ^ (L - inShift i))) ≤ (((1999 : Rat) / 1000) ^ outSig) * (((qNum : Rat) / (qDen : Rat)) ^ ((L :
    Int) + outShift).toNat) := by
  let terms := (List.finRange inN).map fun i => (occRow i * 1999 ^ inSig i, 1000 ^ inSig i, inShift i)
  have hsnd := fpWeightedRowCheck_sound qNum qDen L0 terms (1999 ^ outSig) (1000 ^ outSig) outShift L hqd
    (Nat.pow_pos (by decide)) hL hout hcheck fun cn cd iS hm => by
      rw [List.mem_map] at hm; rcases hm with ⟨i, _, heq⟩; simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, rfl⟩; exact ⟨Nat.pow_pos (by decide), hin i⟩
  have hlhs : listRatSum (terms.map fun (cn, cd, iS) =>
        ((cn : Rat) / (cd : Rat)) * ((qNum : Rat) / (qDen : Rat)) ^ (L - iS)) =
      listRatSum ((List.finRange inN).map fun i => (occRow i : Rat) * ((1999 : Rat) / 1000) ^ inSig i *
        ((qNum : Rat) / (qDen : Rat)) ^ (L - inShift i)) := by
    dsimp only [terms]; rw [List.map_map]; congr 1; refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [Rat.natCast_mul, Rat.div_def, Rat.mul_assoc (occRow i : Rat),
        ← Rat.div_def ((1999 ^ inSig i : Nat) : Rat) ((1000 ^ inSig i : Nat) : Rat),
        (rat_frac_pow (by decide : 0 < 1000) _).symm]; ac_rfl
  dsimp only at hsnd; rwa [hlhs, (rat_frac_pow (by decide : 0 < 1000) _).symm] at hsnd
private theorem stdColCons_keep_of_fp {inN outN lamNum lamDen mNum mDen MCut consMax L0 sMax G0 s W : Nat} (inSig :
    Fin inN → Nat) (outSig : Fin outN → Nat) (inShift : Fin inN → Nat) (outShift : Fin outN → Int) (keep : Fin outN →
    Bool) (hld : 0 < lamDen) (hln : 0 < lamNum) (hmd : 0 < mDen) (hG0 : 0 < G0) (hW : (MCut : Rat) < (G0 : Rat) *
    ((lamDen : Rat) / (lamNum : Rat)) ^ W) (hs_in : ∀ i, inSig i ≤ sMax) (hs_out : ∀ r, outSig r ≤ sMax) (hcons_bound
    : consMax * mDen ≤ mNum * MCut) (hinN_le : inN ≤ consMax) (hk : ∀ r : Fin outN, outSig r ≤ min s sMax → (L0 : Int)
    ≤ (W : Int) - outShift r → keep r = true) (hge : ∀ r : Fin outN, outSig r ≤ min s sMax → keep r = true → (0 : Int)
    ≤ (W : Int) - outShift r) (hcheck : fpShiftConsCheck lamNum lamDen (((List.finRange outN).filter fun r => decide
    (outSig r ≤ min s sMax) && keep r).map fun r => (1, 1, outShift r)) (((List.finRange inN).filter fun i => decide
    (inSig i ≤ min s sMax)).map fun i => (1, 1, (inShift i : Int))) mNum mDen = true) : finSum (fun r : Fin outN => if
    outSig r ≤ s ∧ (L0 : Int) ≤ (W : Int) - outShift r then gateCount 1 G0 lamNum lamDen ((W : Int) - outShift
    r).toNat else 0) ≤ finSum (fun i : Fin inN => if inSig i ≤ s then gateCount 1 G0 lamNum lamDen (W + inShift i)
    else 0) := by
  let prod := ((List.finRange outN).filter fun r => decide (outSig r ≤ min s sMax) && keep r).map
    fun r => (1, 1, outShift r)
  let cons := ((List.finRange inN).filter fun i => decide (inSig i ≤ min s sMax)).map fun i => (1, 1, (inShift i : Int))
  have hlen : consCoeffSum cons ≤ consMax := by
    have hc : ∀ l : List (Fin inN), consCoeffSum (l.map fun i => (1, 1, (inShift i : Int))) = l.length := fun l => by
      induction l with | nil => rfl | cons _ _ ih => simp [consCoeffSum, ih, Nat.add_comm]
    dsimp only [cons]; rw [hc]
    have hf := List.length_filter_le (fun i : Fin inN => decide (inSig i ≤ min s sMax)) (List.finRange inN)
    rw [List.length_finRange] at hf; omega
  have hsnd := fpListCons_of_fp prod cons hld hln hmd hG0 hW (fun _ _ _ hm => by
      rcases List.mem_map.mp hm with ⟨r, hr, heq⟩; rcases List.mem_filter.mp hr with ⟨_, hr⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hr heq
      rcases heq with ⟨_, _, rfl⟩; exact hge r hr.1 hr.2)
    (fun _ _ _ hm => by rcases List.mem_map.mp hm with ⟨i, _, heq⟩; simp only [Prod.mk.injEq] at heq; omega)
    (Nat.le_trans (Nat.mul_le_mul_right mDen hlen) hcons_bound) hcheck
  have hprod_eq : listSum prod (fun (c, m, sh) => c * gateCount m G0 lamNum lamDen ((W : Int) - sh).toNat) =
      finSum (fun r : Fin outN => if outSig r ≤ min s sMax ∧ keep r = true then
        gateCount 1 G0 lamNum lamDen ((W : Int) - outShift r).toNat else 0) := by
    have hm : ∀ l : List (Fin outN), listSum (l.map fun r => (1, 1, outShift r)) (fun (c, m, sh) =>
        c * gateCount m G0 lamNum lamDen ((W : Int) - sh).toNat) =
        listSum l (fun r => gateCount 1 G0 lamNum lamDen ((W : Int) - outShift r).toNat) := fun l => by
      induction l <;> simp [listSum_nil, listSum_cons, *]
    dsimp only [prod]; rw [hm, listSum_filter_finRange]; exact finSum_congr fun r => by simp [Bool.and_eq_true]
  have hcons_eq : listSum cons (fun (c, m, sh) => c * gateCount m G0 lamNum lamDen ((W : Int) + sh).toNat) =
      finSum (fun i : Fin inN => if inSig i ≤ min s sMax then gateCount 1 G0 lamNum lamDen (W + inShift i) else 0) := by
    have hm : ∀ l : List (Fin inN), listSum (l.map fun i => (1, 1, (inShift i : Int))) (fun (c, m, sh) =>
        c * gateCount m G0 lamNum lamDen ((W : Int) + sh).toNat) =
        listSum l (fun i => gateCount 1 G0 lamNum lamDen (W + inShift i)) := fun l => by
      induction l with
      | nil => simp [listSum_nil]
      | cons _ _ ih => simp only [List.map_cons, listSum_cons, ih, Nat.one_mul]; congr 2
    dsimp only [cons]; rw [hm, listSum_filter_finRange]; exact finSum_congr fun i => by simp
  rw [hprod_eq, hcons_eq] at hsnd
  refine Nat.le_trans (finSum_le_finSum fun r => ?_) (Nat.le_trans hsnd (Nat.le_of_eq (finSum_congr fun i => ?_)))
  · have ho := hs_out r
    by_cases h1 : outSig r ≤ s
    · by_cases h2 : (L0 : Int) ≤ (W : Int) - outShift r
      · have h1' : outSig r ≤ min s sMax := by omega
        simp only [h1, h2, h1', hk r h1' h2, and_self, ↓reduceIte, Nat.le_refl]
      · simp [h1, h2]
    · simp [h1]
  · have := hs_in i; simp [show inSig i ≤ min s sMax ↔ inSig i ≤ s from by omega]
/-- Parameterized specification for a single-wire-type `(inN, outN)` compressor (`M_3` or `M_4`). -/
structure StdCSA where
  ops : FormOps
  (inN outN maxCol slope L0 : Nat)
  minOutShift : Int
  (maxOutShift topExp unitMax qNum qDen lamNum lamDen MCut C2 : Nat)
  inSig : Fin inN → Nat
  outSig : Fin outN → Nat
  inShift : Fin inN → Nat
  outShift : Fin outN → Int
  occMatrix : Fin outN → Fin inN → Nat
  template : Fin outN → ops.Form inN
  template_eval : ∀ (x : Fin inN → Bool),
    finSum (fun r => 2 ^ outSig r * (ops.eval (template r) x).toNat) = finSum (fun i => 2 ^ inSig i * (x i).toNat)
  template_occ : ∀ (r : Fin outN) (i : Fin inN), ops.occCount (template r) i = occMatrix r i
  (hqDen : 0 < qDen) (hq_ge : qDen ≤ qNum) (hq_le2 : qNum ≤ 2 * qDen) (hlamDen : 0 < lamDen)
  (hlam_lt : lamDen < lamNum) (hlam_le2 : lamNum ≤ 2 * lamDen) (hMCut : 0 < MCut) (hMCut_lt_C2 : MCut < C2)
  (hL0_pos : 0 < L0) (hinShift_le_L0 : ∀ i, inShift i ≤ L0) (houtShift_lo : ∀ r, minOutShift ≤ outShift r)
  (houtShift_hi : ∀ r, outShift r ≤ (maxOutShift : Int)) (hL0_minOut_pos : (0 : Int) < (L0 : Int) + minOutShift)
  (hinSig_le_maxCol : ∀ i, inSig i ≤ maxCol) (houtSig_le_maxCol : ∀ r, outSig r ≤ maxCol) (iInit : Fin inN)
  (hiInit_sig : inSig iInit = 0) (hiInit_shift : inShift iInit = L0)
  (hinit_drain : (1 : Rat) ≤ (C2 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0)
  (htopo : ∀ (r : Fin outN) (i : Fin inN),
    (0 : Int) < outShift r + (inShift i : Int) - (slope : Int) * ((outSig r : Int) - (inSig i : Int)))
  (hslope_lam : ((lamNum : Rat) / (lamDen : Rat)) ^ slope ≤ 2)
  (htopExp_bound : ((MCut : Rat) * ((lamNum : Rat) / (lamDen : Rat)) ^ topExp) ≤ ((C2 - 1 : Nat) : Rat))
  (hL0_lt_topExp : L0 < topExp)
  (hunitMax_bound : (MCut : Rat) * ((lamNum : Rat) / (lamDen : Rat)) ^ (L0 + maxOutShift) ≤ (unitMax : Rat))
  (rowLeaf : ∀ (r : Fin outN) (L : Nat), L0 ≤ L →
    listRatSum ((List.finRange inN).map fun i => (occMatrix r i : Rat) * (((1999 : Rat) / 1000) ^ inSig i) *
        (((qNum : Rat) / (qDen : Rat)) ^ (L - inShift i))) ≤
      (((1999 : Rat) / 1000) ^ outSig r) * (((qNum : Rat) / (qDen : Rat)) ^ ((L : Int) + outShift r).toNat))
  (colCons : ∀ (G0 s W : Nat), 0 < G0 → ((MCut : Rat) < (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ W) →
    (L0 : Int) + minOutShift ≤ (W : Int) →
    finSum (fun r : Fin outN => if outSig r ≤ s ∧ (L0 : Int) ≤ (W : Int) - outShift r then
      gateCount 1 G0 lamNum lamDen ((W : Int) - outShift r).toNat else 0) ≤
    finSum (fun i : Fin inN => if inSig i ≤ s then gateCount 1 G0 lamNum lamDen (W + inShift i) else 0))
/-- Execute one `StdCSA` unit step at `(c, L)` on a `PoolMap`. -/
def stdUnitStep (csa : StdCSA) {n : Nat} (G0 : Nat) (p : PoolMap (csa.ops.Form n)) (u : Nat × Nat) : PoolMap
    (csa.ops.Form n) :=
  let count := gateCount 1 G0 csa.lamNum csa.lamDen u.2
  let popped := popFin csa.ops.constFalse p csa.inN (fun i => (u.1 + csa.inSig i, u.2 - csa.inShift i, count))
  let outs := mapFinLists csa.ops.constFalse (fun xs r => csa.ops.subst (csa.template r) xs) count popped.2
  pushFin popped.1 csa.outN (fun r => (u.1 + csa.outSig r, ((u.2 : Int) + csa.outShift r).toNat)) outs
/-- Execute the entire topological `StdCSA` `WirePool` schedule over `allSteps`. -/
def stdRunPool (csa : StdCSA) {n : Nat} (G0 S L_cut : Nat) (initPool : PoolMap (csa.ops.Form n)) : PoolMap
    (csa.ops.Form n) :=
  (allSteps S csa.slope csa.L0 L_cut).foldl (stdUnitStep csa G0) initPool
private theorem stdUnitStep_sum (csa : StdCSA) {n : Nat} (G0 S W_top : Nat) (p : PoolMap (csa.ops.Form n)) (u : Nat ×
    Nat) (hu : u ∈ allSteps S csa.slope csa.L0 (W_top + 1)) (hL_hi : ∀ r, ((u.2 : Int) + csa.outShift r).toNat ≤
    W_top) (x : Fin n → Bool) : colsWeightedSum (flattenPool (stdUnitStep csa G0 p u) W_top) (fun f => (csa.ops.eval f
    x).toNat) (S + csa.maxCol) = colsWeightedSum (flattenPool p W_top) (fun f => (csa.ops.eval f x).toNat) (S +
    csa.maxCol) := by
  rcases mem_allSteps.mp hu with ⟨hcS, hL_lo, _⟩; let S_top := S + csa.maxCol
  let count := gateCount 1 G0 csa.lamNum csa.lamDen u.2
  let inC := fun i => (u.1 + csa.inSig i, u.2 - csa.inShift i, count)
  let outC := fun r => (u.1 + csa.outSig r, ((u.2 : Int) + csa.outShift r).toNat)
  let popped := popFin csa.ops.constFalse p csa.inN inC
  let outs := mapFinLists csa.ops.constFalse (fun xs r => csa.ops.subst (csa.template r) xs) count popped.2
  have hpop := colsWeightedSum_popFin csa.ops.constFalse p csa.inN S_top W_top inC
    (fun i => Nat.add_le_add hcS (csa.hinSig_le_maxCol i)) (fun i => by dsimp only [inC]; omega)
    (fun f => (csa.ops.eval f x).toNat) (by rw [csa.ops.eval_constFalse]; rfl)
  have hpush := colsWeightedSum_pushFin popped.1 csa.outN S_top W_top outC outs
    (fun r => Nat.add_le_add hcS (csa.houtSig_le_maxCol r)) hL_hi (fun f => (csa.ops.eval f x).toNat)
  have hmap := mapFinLists_weighted_sum csa.ops.constFalse (fun xs r => csa.ops.subst (csa.template r) xs)
    csa.inSig csa.outSig (fun f => (csa.ops.eval f x).toNat)
    (fun xs => Eq.trans (finSum_congr fun r => by rw [csa.ops.eval_subst])
      (csa.template_eval (fun i => csa.ops.eval (xs i) x)))
    count popped.2 (fun i => popFin_length csa.ops.constFalse p csa.inN inC i)
  dsimp only [stdUnitStep]; rw [hpush, ← hpop]
  rw [show finSum (fun r => 2 ^ (outC r).1 * listSum (outs r) (fun f => (csa.ops.eval f x).toNat)) =
      2 ^ u.1 * finSum (fun r => 2 ^ csa.outSig r * listSum (outs r) (fun f => (csa.ops.eval f x).toNat)) from
    (finSum_congr fun r => by dsimp only [outC]; rw [Nat.pow_add, Nat.mul_assoc]).trans
      (finSum_mul_left (2 ^ u.1) (fun r => 2 ^ csa.outSig r * listSum (outs r) (fun f => (csa.ops.eval f x).toNat))),
    hmap, ← finSum_mul_left]
  congr 1; exact finSum_congr fun i => by dsimp only [inC]; rw [Nat.pow_add, Nat.mul_assoc]
private theorem stdUnitStep_leaf (csa : StdCSA) {n : Nat} (G0 S L_cut : Nat) (p : PoolMap (csa.ops.Form n)) (u : Nat ×
    Nat) (hu : u ∈ allSteps S csa.slope csa.L0 L_cut) (hp : ∀ c w, ∀ f ∈ p c w, (csa.ops.leafSize f : Rat) ≤ ((1999 :
    Rat) / 1000) ^ c * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w) : ∀ c w, ∀ f ∈ stdUnitStep csa G0 p u c w,
    (csa.ops.leafSize f : Rat) ≤ ((1999 : Rat) / 1000) ^ c * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w := by
  have hL0_le : csa.L0 ≤ u.2 := Nat.le_trans (Nat.le_add_left csa.L0 _) (mem_allSteps.mp hu).2.1
  let aBase : Rat := (1999 : Rat) / 1000; let q := (csa.qNum : Rat) / (csa.qDen : Rat)
  have ha0 : 0 ≤ aBase := rat_div_nonneg (Rat.natCast_le_natCast.mpr (by decide : 0 ≤ 1999))
    (rat_natCast_lt_natCast.mpr (by decide : 0 < 1000))
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le csa.qNum)) (rat_natCast_lt_natCast.mpr csa.hqDen)
  let P : Nat → Nat → csa.ops.Form n → Prop := fun c w f => (csa.ops.leafSize f : Rat) ≤ aBase ^ c * q ^ w
  have hd : ∀ c w, P c w csa.ops.constFalse := fun c w => by
    dsimp only [P]; rw [csa.ops.leafSize_constFalse]; exact Rat.mul_nonneg (Rat.pow_nonneg ha0) (Rat.pow_nonneg hq0)
  let count := gateCount 1 G0 csa.lamNum csa.lamDen u.2
  let inC := fun i => (u.1 + csa.inSig i, u.2 - csa.inShift i, count)
  have hpop := popFin_leaf_ok csa.ops.constFalse p csa.inN inC P hd hp
  refine pushFin_leaf_ok _ csa.outN (fun r => (u.1 + csa.outSig r, ((u.2 : Int) + csa.outShift r).toNat))
    _ P hpop.1 fun r y hy => ?_
  rcases mapFinLists_mem csa.ops.constFalse (fun xs r => csa.ops.subst (csa.template r) xs)
    (fun i x => P (inC i).1 (inC i).2.1 x) (fun i => hd _ _) count _ hpop.2 r hy with ⟨xs, hxs, rfl⟩
  dsimp only [P]
  have hs := subst_leaf_rat_le csa.ops (csa.template r) xs (csa.occMatrix r) (csa.template_occ r)
    (aBase ^ u.1) (fun i => aBase ^ csa.inSig i * q ^ (u.2 - csa.inShift i)) fun i => by
      have hxi := hxs i; dsimp only [P, inC] at hxi; rwa [rat_pow_add, Rat.mul_assoc] at hxi
  rw [congrArg listRatSum (List.map_congr_left fun i _ => (Rat.mul_assoc _ _ _).symm)] at hs
  have hf := Rat.le_trans hs (Rat.mul_le_mul_of_nonneg_left (csa.rowLeaf r u.2 hL0_le) (Rat.pow_nonneg ha0))
  rwa [← Rat.mul_assoc, ← rat_pow_add] at hf
private theorem stdUnitStep_bucket_len (csa : StdCSA) {n : Nat} (G0 : Nat) (p : PoolMap (csa.ops.Form n)) (u : Nat ×
    Nat) (c_b w_b : Nat) : (stdUnitStep csa G0 p u c_b w_b).length = ((p c_b w_b).length - finSum (fun i : Fin csa.inN
    => if u.1 + csa.inSig i = c_b ∧ u.2 - csa.inShift i = w_b then gateCount 1 G0 csa.lamNum csa.lamDen u.2 else 0)) +
    finSum (fun r : Fin csa.outN => if u.1 + csa.outSig r = c_b ∧ ((u.2 : Int) + csa.outShift r).toNat = w_b then
    gateCount 1 G0 csa.lamNum csa.lamDen u.2 else 0) := by
  dsimp only [stdUnitStep]; rw [pushFin_bucket_len, popFin_bucket_len]; congr 2; funext r; dsimp only
  split; rw [mapFinLists_length]; rfl
private theorem length_flattenPool {α : Type} (p : PoolMap α) (W_top c : Nat) : (flattenPool p W_top c).length =
    listSum (List.range (W_top + 1)) (fun w_b => (p c w_b).length) := by
  dsimp only [flattenPool]; induction (List.range (W_top + 1)) with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, List.length_append, listSum_cons, ih]
private theorem initPool0_sum_eq (ops : FormOps) (n W_top S_top : Nat) (x : Fin n → Bool) :
    let initPool : PoolMap (ops.Form n) := fun c w => if c = 0 ∧ w = 0 then (List.finRange n).map ops.var else []
    colsWeightedSum (flattenPool initPool W_top) (fun f => (ops.eval f x).toNat) S_top = hammingWeight x := by
  intro initPool
  have hcol0 : listSum (flattenPool initPool W_top 0) (fun f => (ops.eval f x).toNat) = hammingWeight x := by
    have hfl0 : flattenPool initPool W_top 0 = (List.finRange n).map ops.var := by
      dsimp only [flattenPool, initPool]; rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h0 : ∀ k, (List.range k).flatMap (fun a => if (0 : Nat) = 0 ∧ a.succ = 0 then
          (List.finRange n).map ops.var else []) = [] :=
        fun k => by induction k with | zero => rfl | succ _ _ => simp [List.range_succ, List.flatMap_append]
      change (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 then _ else []) ++ (List.range W_top).flatMap (fun a =>
        if (0 : Nat) = 0 ∧ a.succ = 0 then (List.finRange n).map ops.var else []) = _
      rw [h0 W_top]; simp
    rw [hfl0]; dsimp only [hammingWeight, finCount]; rw [finSum_eq_listSum]; clear hfl0
    induction (List.finRange n) with | nil => simp [listSum_nil] | cons i _ ih =>
      simp only [List.map_cons, listSum_cons, ops.eval_var, ih]; cases x i <;> simp
  induction S_top with | zero => simp [colsWeightedSum, hcol0] | succ s ih =>
    have hfl : flattenPool initPool W_top (s + 1) = [] := by
      dsimp only [flattenPool, initPool]
      induction (List.range (W_top + 1)) with | nil => rfl | cons _ _ _ => simp [List.flatMap_cons]
    rw [colsWeightedSum, ih, hfl, listSum_nil, Nat.mul_zero, Nat.add_zero]
private theorem range_interval_le (L0 maxOutShift L_cut W_top Cap : Nat) (f : Nat → Nat) (hfb : ∀ w_b, f w_b ≤ if
    L_cut - L0 ≤ w_b ∧ w_b < L_cut + maxOutShift then Cap else 0) : listSum (List.range (W_top + 1)) f ≤ (L0 +
    maxOutShift) * Cap := by
  have hcon : listSum (List.range (W_top + 1))
        (fun w_b => if L_cut - L0 ≤ w_b ∧ w_b < L_cut + maxOutShift then Cap else 0) =
      Cap * listSum (List.range (W_top + 1))
        (fun w_b => if L_cut - L0 ≤ w_b ∧ w_b < L_cut + maxOutShift then 1 else 0) := by
    rw [← listSum_mul_left]; exact listSum_congr fun _ _ => by split <;> simp
  have h2 := Nat.mul_le_mul_left Cap (listSum_range_interval (W_top + 1) (L_cut - L0) (L_cut + maxOutShift))
  rw [← hcon, Nat.mul_comm Cap] at h2
  exact Nat.le_trans (listSum_le_listSum (l := List.range (W_top + 1)) fun w_b _ => hfb w_b)
    (Nat.le_trans h2 (Nat.mul_le_mul_right Cap (by omega)))
private theorem cap_branch {L0 maxOutShift L_cut w_b capF capT lenF puF puT poF poT : Nat} (hbl : lenF = (puF + puT) -
    (poF + poT)) (hm : L_cut - L0 ≤ w_b → puF ≤ (if w_b < L_cut + maxOutShift then capF else 0) ∧ puT ≤ (if w_b <
    L_cut + maxOutShift then capT else 0)) (hlo : w_b < L_cut - L0 → puF + puT ≤ poF + poT) : lenF ≤ if L_cut - L0 ≤
    w_b ∧ w_b < L_cut + maxOutShift then capF + capT else 0 := by
  by_cases h2 : L_cut - L0 ≤ w_b
  · rcases hm h2 with ⟨hf, ht⟩
    by_cases h1 : w_b < L_cut + maxOutShift <;> simp only [h2, h1, and_self, ↓reduceIte] at hf ht ⊢ <;> omega
  · have hc := hlo (by omega); simp only [h2, false_and, ↓reduceIte]; omega
private theorem stdRunPool_bucket_len (csa : StdCSA) {n : Nat} (G0 S L_cut : Nat) (initPool : PoolMap (csa.ops.Form
    n)) (c_b w_b : Nat) : (stdRunPool csa G0 S L_cut initPool c_b w_b).length = ((initPool c_b w_b).length + finSum
    (fun r : Fin csa.outN => if csa.outSig r ≤ c_b ∧ (0 : Int) ≤ (w_b : Int) - csa.outShift r ∧ (c_b - csa.outSig r,
    ((w_b : Int) - csa.outShift r).toNat) ∈ allSteps S csa.slope csa.L0 L_cut then gateCount 1 G0 csa.lamNum
    csa.lamDen ((w_b : Int) - csa.outShift r).toNat else 0)) - finSum (fun i : Fin csa.inN => if csa.inSig i ≤ c_b ∧
    (c_b - csa.inSig i, w_b + csa.inShift i) ∈ allSteps S csa.slope csa.L0 L_cut then gateCount 1 G0 csa.lamNum
    csa.lamDen (w_b + csa.inShift i) else 0) := by
  let steps := allSteps S csa.slope csa.L0 L_cut
  let pu : Nat × Nat → Nat := fun u => finSum fun r : Fin csa.outN =>
    if u.1 + csa.outSig r = c_b ∧ ((u.2 : Int) + csa.outShift r).toNat = w_b then
      gateCount 1 G0 csa.lamNum csa.lamDen u.2 else 0
  let po : Nat × Nat → Nat := fun u => finSum fun i : Fin csa.inN =>
    if u.1 + csa.inSig i = c_b ∧ u.2 - csa.inShift i = w_b then gateCount 1 G0 csa.lamNum csa.lamDen u.2 else 0
  have hrev : ∀ u ∈ steps, ∀ v ∈ steps, 0 < po u → 0 < pu v →
      ¬ (u.2 - csa.slope * u.1 ≤ v.2 - csa.slope * v.1) := fun u hu v hv hpo hpu => by
    rcases mem_allSteps.mp hu with ⟨_, hu_lo, _⟩; rcases mem_allSteps.mp hv with ⟨_, hv_lo, _⟩
    rcases finSum_nonzero _ hpo with ⟨i, hi⟩; rcases finSum_nonzero _ hpu with ⟨r, hr⟩
    have hic : u.1 + csa.inSig i = c_b ∧ u.2 - csa.inShift i = w_b :=
      Classical.byContradiction fun hnot => by simp only [eq_false hnot, ↓reduceIte] at hi; omega
    have hrc : v.1 + csa.outSig r = c_b ∧ ((v.2 : Int) + csa.outShift r).toNat = w_b :=
      Classical.byContradiction fun hnot => by simp only [eq_false hnot, ↓reduceIte] at hr; omega
    have := Nat.le_trans (csa.hinShift_le_L0 i) (Nat.le_trans (Nat.le_add_left _ _) hu_lo)
    have := csa.houtShift_lo r; have := csa.hL0_minOut_pos
    have := Nat.le_trans (Nat.le_add_left csa.L0 _) hv_lo; have := csa.htopo r i
    have hv_sub : ((v.2 - csa.slope * v.1 : Nat) : Int) = (v.2 : Int) - (csa.slope : Int) * (v.1 : Int) := by
      rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    have hu_sub : ((u.2 - csa.slope * u.1 : Nat) : Int) = (u.2 : Int) - (csa.slope : Int) * (u.1 : Int) := by
      rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    have hmul : (csa.slope : Int) * ((csa.outSig r : Int) - (csa.inSig i : Int)) =
        (csa.slope : Int) * (u.1 : Int) - (csa.slope : Int) * (v.1 : Int) := by
      rw [show (csa.outSig r : Int) - (csa.inSig i : Int) = (u.1 : Int) - (v.1 : Int) from by omega, Int.mul_sub]
    omega
  have hnd := nodup_allSteps S csa.slope csa.L0 L_cut
  have hpu_eq := listSum_steps_fin steps hnd
    (fun u r => u.1 + csa.outSig r = c_b ∧ ((u.2 : Int) + csa.outShift r).toNat = w_b) (fun _ => true)
    (fun r => (c_b - csa.outSig r, ((w_b : Int) - csa.outShift r).toNat))
    (fun r => csa.outSig r ≤ c_b ∧ (0 : Int) ≤ (w_b : Int) - csa.outShift r) (fun u hu r => by
      have hp : (0 : Int) < (u.2 : Int) + csa.outShift r := by
        have := (mem_allSteps.mp hu).2.1; have := csa.houtShift_lo r; have := csa.hL0_minOut_pos; omega
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨Prod.ext (by omega) (by omega), ⟨by omega, by omega⟩⟩,
        fun ⟨heq, _, _⟩ => have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; ⟨rfl, by omega, by omega⟩⟩)
    (fun u => gateCount 1 G0 csa.lamNum csa.lamDen u.2)
  have hpo_eq := listSum_steps_fin steps hnd
    (fun u i => u.1 + csa.inSig i = c_b ∧ u.2 - csa.inShift i = w_b) (fun _ => true)
    (fun i => (c_b - csa.inSig i, w_b + csa.inShift i)) (fun i => csa.inSig i ≤ c_b) (fun u hu i => by
      have hl := Nat.le_trans (csa.hinShift_le_L0 i) (Nat.le_trans (Nat.le_add_left csa.L0 _) (mem_allSteps.mp hu).2.1)
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨Prod.ext (by omega) (by omega), by omega⟩,
        fun ⟨heq, _⟩ => have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; ⟨rfl, by omega, by omega⟩⟩)
    (fun u => gateCount 1 G0 csa.lamNum csa.lamDen u.2)
  dsimp only [stdRunPool] at *
  rw [trace_bucket_len_of_rank steps (fun u v => u.2 - csa.slope * u.1 ≤ v.2 - csa.slope * v.1)
    (pairwise_rank_allSteps S csa.slope csa.L0 L_cut) (fun _ => Nat.le_refl _) (stdUnitStep csa G0)
    (fun p => (p c_b w_b).length) po pu initPool (fun s u => stdUnitStep_bucket_len csa G0 s u c_b w_b) hrev]
  dsimp only [pu, po]; simp only [↓reduceIte, and_assoc] at hpu_eq hpo_eq; rw [hpu_eq, hpo_eq]; dsimp only [steps]
  have hdec : ∀ {P : Prop} {d1 d2 : Decidable P} {a b : Nat}, @ite Nat P d1 a b = @ite Nat P d2 a b :=
    fun {P d1 d2 a b} => congrArg (fun d => @ite Nat P d a b) (Subsingleton.elim d1 d2)
  exact congr (congrArg (fun x y => (initPool c_b w_b).length + x - y) (finSum_congr fun _ => hdec))
    (finSum_congr fun _ => hdec)
private theorem int_sub_lt_of_toNat_lt {a L : Nat} {sh : Int} (hnn : (0 : Int) ≤ (a : Int) - sh) (hlt : ((a : Int) -
    sh).toNat < L) : (a : Int) - sh < (L : Int) :=
  by have : (((a : Int) - sh).toNat : Int) < (L : Int) := Int.ofNat_lt.mpr hlt; have := Int.toNat_of_nonneg hnn; omega
private theorem int_le_sub_of_le_toNat {a L : Nat} {sh : Int} (hnn : (0 : Int) ≤ (a : Int) - sh) (hle : L ≤ ((a : Int)
    - sh).toNat) : (L : Int) ≤ (a : Int) - sh :=
  by have : (L : Int) ≤ (((a : Int) - sh).toNat : Int) := Int.ofNat_le.mpr hle; have := Int.toNat_of_nonneg hnn; omega
private theorem finSum_fin1 {f : Fin 1 → Nat} : finSum f = f 0 := by
  rw [finSum_finSucc, finSum_congr (fun i => Fin.elim0 i), finSum_zero, Nat.add_zero]
private theorem listSum_range_succ {f : Nat → Nat} (k : Nat) : listSum (List.range (k + 1)) f = listSum (List.range k)
    f + f k := by rw [List.range_succ, listSum_append, listSum_cons, listSum_nil, Nat.add_zero]
private theorem finSum_const_nat (m c : Nat) : finSum (fun _ : Fin m => c) = m * c := by
  induction m with | zero => simp [finSum_finZero] | succ _ ih => rw [finSum_finSucc, ih, Nat.succ_mul, Nat.add_comm]
private theorem finSum_zero_of {m : Nat} {f : Fin m → Nat} (h : ∀ i, f i = 0) : finSum f = 0 :=
  (finSum_congr h).trans finSum_zero
private theorem finSum_const_le {m c : Nat} {f : Fin m → Nat} (h : ∀ i, f i ≤ c) : finSum f ≤ m * c :=
  Nat.le_trans (finSum_le_finSum h) (Nat.le_of_eq (finSum_const_nat m c))
private theorem stdRunPool_col_len (csa : StdCSA) {n G0 S L_cut : Nat} (_hn : 1 ≤ n) (hG0 : 0 < G0) (hG0_L : (G0 :
    Rat) * ((csa.lamDen : Rat) / (csa.lamNum : Rat)) ^ L_cut ≤ (csa.MCut : Rat)) (hW_lt : ∀ W < L_cut, (csa.MCut :
    Rat) < (G0 : Rat) * ((csa.lamDen : Rat) / (csa.lamNum : Rat)) ^ W) (hL0_lt : csa.L0 < L_cut) (hdrain : n ≤
    gateCount 1 G0 csa.lamNum csa.lamDen csa.L0) (initPool : PoolMap (csa.ops.Form n)) (hinit00 : (initPool 0
    0).length = n) (hinitNe : ∀ c w, ¬ (c = 0 ∧ w = 0) → (initPool c w).length = 0) :
    let finalPool := stdRunPool csa G0 S L_cut initPool
    ∀ c ≤ S, (flattenPool finalPool (L_cut + csa.maxOutShift) c).length ≤
      (csa.L0 + csa.maxOutShift) * csa.outN * csa.unitMax := by
  intro finalPool c hc
  have hrange : ∀ w_b, (finalPool c w_b).length ≤
      if L_cut - csa.L0 ≤ w_b ∧ w_b < L_cut + csa.maxOutShift then csa.outN * csa.unitMax else 0 := fun w_b => by
    let pushR (r : Fin csa.outN) : Nat := if csa.outSig r ≤ c ∧ (0 : Int) ≤ (w_b : Int) - csa.outShift r ∧
        (c - csa.outSig r, ((w_b : Int) - csa.outShift r).toNat) ∈ allSteps S csa.slope csa.L0 L_cut then
      gateCount 1 G0 csa.lamNum csa.lamDen ((w_b : Int) - csa.outShift r).toNat else 0
    let popI (i : Fin csa.inN) : Nat := if csa.inSig i ≤ c ∧
        (c - csa.inSig i, w_b + csa.inShift i) ∈ allSteps S csa.slope csa.L0 L_cut then
      gateCount 1 G0 csa.lamNum csa.lamDen (w_b + csa.inShift i) else 0
    have hblen := stdRunPool_bucket_len csa G0 S L_cut initPool c w_b
    change (finalPool c w_b).length = (initPool c w_b).length + finSum pushR - finSum popI at hblen
    by_cases hcb0 : c = 0 ∧ w_b = 0
    · rcases hcb0 with ⟨rfl, rfl⟩
      have hp0 : finSum pushR = 0 := (finSum_congr fun r => by
        dsimp only [pushR]; split
        · next hm => exfalso; have := (mem_allSteps.mp hm.2.2).2.1
                     have := csa.houtShift_lo r; have := csa.hL0_minOut_pos; omega
        · rfl).trans finSum_zero
      have hi : popI csa.iInit = gateCount 1 G0 csa.lamNum csa.lamDen csa.L0 := by
        dsimp only [popI]; simp [csa.hiInit_sig, csa.hiInit_shift, mem_allSteps, hL0_lt]
      rw [hblen, hinit00, hp0, Nat.add_zero,
          Nat.sub_eq_zero_of_le (Nat.le_trans hdrain (hi ▸ le_finSum popI csa.iInit))]; exact Nat.zero_le _
    · rw [hinitNe c w_b hcb0, Nat.zero_add] at hblen
      refine Nat.le_trans (cap_branch (L0 := csa.L0) (maxOutShift := csa.maxOutShift) (L_cut := L_cut)
        (w_b := w_b) (capF := csa.outN * csa.unitMax) (puT := 0) (poT := 0) (capT := 0) (by simpa using hblen)
        (fun hhi => ⟨Nat.le_trans (finSum_const_le (fun r => by
          dsimp only [pushR]; split
          · next hm =>
            simpa [Nat.one_mul] using outGateCount_le (mult := 1) csa.hlamDen csa.hlam_lt csa.hMCut
              hG0_L csa.hunitMax_bound (csa.houtShift_hi r) hm.2.1 hhi (mem_allSteps.mp hm.2.2).2.2
          · exact Nat.zero_le _)) (by by_cases hlt : w_b < L_cut + csa.maxOutShift <;> simp [hlt]), Nat.zero_le _⟩)
        (fun hlo => by
          rw [Nat.add_zero, Nat.add_zero]
          by_cases hex : ∃ r : Fin csa.outN, csa.outSig r ≤ c ∧ (0 : Int) ≤ (w_b : Int) - csa.outShift r ∧
              (c - csa.outSig r, ((w_b : Int) - csa.outShift r).toNat) ∈ allSteps S csa.slope csa.L0 L_cut
          · rcases hex with ⟨r0, ho_le, hr0_ge, hr0_mem⟩
            have hr0_lo := (mem_allSteps.mp hr0_mem).2.1
            have hwm : (csa.L0 : Int) + csa.minOutShift ≤ (w_b : Int) := by
              have := int_le_sub_of_le_toNat hr0_ge hr0_lo
              have := csa.houtShift_lo r0; omega
            have hle_p : finSum pushR ≤ finSum (fun r : Fin csa.outN => if csa.outSig r ≤ c ∧
                (csa.L0 : Int) ≤ (w_b : Int) - csa.outShift r then
                gateCount 1 G0 csa.lamNum csa.lamDen ((w_b : Int) - csa.outShift r).toNat else 0) :=
              finSum_le_finSum fun r => by
                dsimp only [pushR]; split
                · next hr =>
                  have := int_le_sub_of_le_toNat hr.2.1 (mem_allSteps.mp hr.2.2).2.1
                  simp only [hr.1, show (csa.L0 : Int) ≤ (w_b : Int) - csa.outShift r from by omega,
                    and_self, ↓reduceIte]
                  exact Nat.le_refl _
                · exact Nat.zero_le _
            have hge_c : finSum (fun i : Fin csa.inN => if csa.inSig i ≤ c then
                gateCount 1 G0 csa.lamNum csa.lamDen (w_b + csa.inShift i) else 0) ≤ finSum popI :=
              finSum_le_finSum fun i => by
                dsimp only [popI]; split
                · next hi =>
                  have hm : csa.inSig i ≤ c ∧
                      (c - csa.inSig i, w_b + csa.inShift i) ∈ allSteps S csa.slope csa.L0 L_cut := by
                    refine ⟨hi, mem_allSteps.mpr ⟨by omega, ?_, ?_⟩⟩
                    · have := int_le_sub_of_le_toNat hr0_ge hr0_lo
                      have := csa.htopo r0 i; have := slope_sub_cast csa.slope c (csa.outSig r0) ho_le
                      have := slope_sub_cast csa.slope c (csa.inSig i) hi
                      have := Int.mul_sub (csa.slope : Int) (csa.outSig r0 : Int) (csa.inSig i : Int)
                      omega
                    · have := csa.hinShift_le_L0 i; omega
                  simp [hm]
                · exact Nat.zero_le _
            have hcons := csa.colCons G0 c w_b hG0 (hW_lt w_b (by omega)) hwm; omega
          · exact Nat.le_trans (Nat.le_of_eq ((finSum_congr fun r => by
              dsimp only [pushR]; split
              · next hm => exact absurd ⟨r, hm⟩ hex
              · rfl).trans finSum_zero)) (Nat.zero_le _))) (by simp)
  rw [length_flattenPool, Nat.mul_assoc (csa.L0 + csa.maxOutShift) csa.outN csa.unitMax]
  exact range_interval_le csa.L0 csa.maxOutShift L_cut (L_cut + csa.maxOutShift) (csa.outN * csa.unitMax) _ hrange
private theorem lcut_lam_le {G0 MCut lamNum lamDen C2 n : Nat} (hMCut : 0 < MCut) (hMCut_lt : MCut < C2) (hn : 1 ≤ n)
    (hld : 0 < lamDen) (hlt : lamDen < lamNum) (hle2 : lamNum ≤ 2 * lamDen) (hG0 : G0 = C2 * n) : ((lamNum : Rat) /
    (lamDen : Rat)) ^ (findLCut G0 MCut lamNum lamDen) ≤ ((2 * C2 : Nat) : Rat) * (n : Rat) := by
  have hL := findLCut_rat G0 MCut lamNum lamDen hMCut hld hlt
  have hMG : MCut < G0 := by rw [hG0]; have := Nat.le_mul_of_pos_right C2 hn; omega
  have hl2 : ((lamNum : Rat) / (lamDen : Rat)) ≤ 2 := by
    rw [rat_div_le_iff (rat_natCast_lt_natCast.mpr hld), show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr hle2
  have hG : (G0 : Rat) / (MCut : Rat) ≤ (G0 : Rat) := by
    rw [rat_div_le_iff (rat_natCast_lt_natCast.mpr hMCut)]
    simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr hMCut) (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
  have hp := rat_mul_le_mul hl2 hG
    (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hld))
    (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (rat_natCast_lt_natCast.mpr hMCut))
  exact Rat.le_trans (Rat.le_trans (Rat.le_of_lt (hL.2.2.2 hMG).2) hp)
    (rat_le_of_eq (by rw [hG0, show (2 : Rat) = ((2 : Nat) : Rat) from rfl, Rat.natCast_mul, Rat.natCast_mul]; ac_rfl))
private theorem q_pow_le_two_pow {qNum qDen : Nat} (hqd : 0 < qDen) (_hq_ge : qDen ≤ qNum) (hq_le2 : qNum ≤ 2 * qDen)
    (E : Nat) : ((qNum : Rat) / (qDen : Rat)) ^ E ≤ ((2 ^ E : Nat) : Rat) := by
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le qNum)) (rat_natCast_lt_natCast.mpr hqd)
  have hq2 : (qNum : Rat) / (qDen : Rat) ≤ 2 := by
    rw [rat_div_le_iff (rat_natCast_lt_natCast.mpr hqd), show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr hq_le2
  exact rat_two_pow_natCast E ▸ rat_pow_le_pow_left hq0 hq2 E
private theorem tail_reduce_add2 (ops : FormOps) {n S colMax B_init qNum qDen maxOutShift L_cut : Nat} (wireCols : Nat
    → List (ops.Form n)) (aBase : Rat) (hqd : 0 < qDen) (hq_ge : qDen ≤ qNum) (hB : 1 ≤ B_init) (ha : 1 ≤ aBase) (hlen
    : ∀ c ≤ S, (wireCols c).length ≤ colMax) (hleaf : ∀ c ≤ S, ∀ f ∈ wireCols c, (ops.leafSize f : Rat) ≤ (B_init :
    Rat) * ((qNum : Rat) / (qDen : Rat)) ^ (maxOutShift + L_cut) * aBase ^ c) : let q := (qNum : Rat) / (qDen : Rat)
    let colsS : Nat → List (ops.Form n) := fun c => if c ≤ S then wireCols c else []
    let redCols := ops.fa3Reduce colMax colsS; let row0 := extractRow ops.constFalse 0 redCols S
    let row1 := extractRow ops.constFalse 1 redCols S; let y := fun k => ops.add2Bit row0 row1 k
    let M_rat : Rat := ((ops.add2Factor * ops.fa3Base ^ colMax * B_init : Nat) : Rat) * q ^ (maxOutShift + L_cut)
    1 ≤ M_rat ∧ (∀ (x : Fin n → Bool) (k : Nat), k ≤ S →
      ops.eval (y k) x = decide (((colsWeightedSum wireCols (fun f => (ops.eval f x).toNat) S) / 2 ^ k) % 2 = 1)) ∧
    (∀ x : Fin n → Bool, bitsVal ((List.range (S + 1)).map fun k => ops.eval (y k) x) =
      (colsWeightedSum wireCols (fun f => (ops.eval f x).toNat) S) % 2 ^ (S + 1)) ∧
    (∀ k ≤ S, (ops.leafSize (y k) : Rat) ≤ M_rat * ((k + 1 : Nat) : Rat) * aBase ^ k) := by
  intro q colsS redCols row0 row1 y M_rat
  have hBq : (1 : Rat) ≤ (B_init : Rat) * q ^ (maxOutShift + L_cut) := by
    simpa [Rat.one_mul] using rat_mul_le_mul (Rat.natCast_le_natCast.mpr hB) (rat_pow_ge_one (by
      rw [rat_le_div_iff (rat_natCast_lt_natCast.mpr hqd), Rat.one_mul]; exact Rat.natCast_le_natCast.mpr hq_ge) _)
      (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1)
  have hfB1 : 1 ≤ (ops.fa3Base : Rat) ^ colMax * ((B_init : Rat) * q ^ (maxOutShift + L_cut)) := by
    simpa [Rat.one_mul] using rat_mul_le_mul (rat_pow_ge_one (Rat.natCast_le_natCast.mpr ops.fa3Base_pos) colMax)
      hBq (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1)
  have hM1 : 1 ≤ M_rat := Rat.le_trans (by
      simpa [Rat.one_mul] using rat_mul_le_mul (Rat.natCast_le_natCast.mpr ops.add2Factor_pos) hfB1
        (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1))
    (rat_le_of_eq (by dsimp only [M_rat]; simp only [Rat.natCast_mul, Rat.natCast_pow]; ac_rfl))
  have hred_len := ops.fa3Reduce_length S colMax colsS fun c hc => by
    dsimp only [colsS]; simp only [hc, ↓reduceIte]; exact Nat.le_trans (hlen c hc) (Nat.le_add_right _ 2)
  have hred_leaf := ops.fa3Reduce_leafSize colMax colsS ((B_init : Rat) * q ^ (maxOutShift + L_cut)) aBase hBq ha
    fun c f hf => by
      dsimp only [colsS] at hf; split at hf
      · next hc => exact hleaf c hc f hf
      · cases hf
  have heval_sum : ∀ x : Fin n → Bool, bitsVal (row0.map fun f => ops.eval f x) +
      bitsVal (row1.map fun f => ops.eval f x) + 2 ^ (S + 1) * (ops.fa3Reduce_sum S colMax colsS x).choose =
      colsWeightedSum wireCols (fun f => (ops.eval f x).toNat) S := fun x => by
    rw [bitsVal_extractRows_eq ops.constFalse (fun f => ops.eval f x) (ops.eval_constFalse x) redCols S hred_len]
    exact (ops.fa3Reduce_sum S colMax colsS x).choose_spec.trans
      (colsWeightedSum_congr (S := S) fun c hc => by simp [colsS, hc])
  have hy_eval : ∀ (x : Fin n → Bool) (k : Nat), k ≤ S → ops.eval (y k) x =
      decide (((colsWeightedSum wireCols (fun f => (ops.eval f x).toNat) S) / 2 ^ k) % 2 = 1) := fun x k hk => by
    let M := (ops.fa3Reduce_sum S colMax colsS x).choose
    have hpow : 2 ^ (S + 1) = 2 ^ k * (2 * 2 ^ (S - k)) := by
      rw [show S + 1 = k + (1 + (S - k)) from by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdiv : (bitsVal (row0.map fun f => ops.eval f x) + bitsVal (row1.map fun f => ops.eval f x) +
        2 ^ (S + 1) * M) / 2 ^ k =
        (bitsVal (row0.map fun f => ops.eval f x) + bitsVal (row1.map fun f => ops.eval f x)) / 2 ^ k +
          2 * (2 ^ (S - k) * M) := by
      rw [hpow, Nat.mul_assoc (2 ^ k), Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.mul_assoc 2]
    dsimp only [y]; rw [ops.eval_add2Bit, ← heval_sum x, hdiv, Nat.add_mul_mod_self_left]
  refine ⟨hM1, hy_eval, fun x => by
    rw [List.map_congr_left (g := fun k => decide (((colsWeightedSum wireCols (fun f => (ops.eval f x).toNat) S) /
      2 ^ k) % 2 = 1)) fun k hk => hy_eval x k (Nat.lt_succ_iff.mp (List.mem_range.mp hk)), bitsVal_binaryDigits],
    fun k _ => Rat.le_trans (ops.leafSize_add2Bit_extract_le redCols S k
      ((ops.fa3Base : Rat) ^ colMax * ((B_init : Rat) * q ^ (maxOutShift + L_cut))) aBase hfB1 ha hred_leaf)
      (rat_le_of_eq (by dsimp only [M_rat]; simp only [Rat.natCast_mul, Rat.natCast_pow]; ac_rfl))⟩
private theorem tail_sym_of_wireCols (ops : FormOps) {m colMax maxOutShift C2 MCut qNum qDen lamNum lamDen a b : Nat}
    (wireCols : Nat → List (ops.Form (m + 1))) (σ : Fin (m + 2) → Bool) (hqd : 0 < qDen) (hq_ge : qDen ≤ qNum) (hq_le2
    : qNum ≤ 2 * qDen) (hld : 0 < lamDen) (hlt : lamDen < lamNum) (hle2 : lamNum ≤ 2 * lamDen) (hMCut : 0 < MCut)
    (hMCut_lt : MCut < C2) (ha : 1 ≤ a) (hroot : ((qNum : Rat) / (qDen : Rat)) ^ a ≤ ((lamNum : Rat) / (lamDen : Rat))
    ^ b) (hlen : ∀ c ≤ Nat.log2 (m + 1), (wireCols c).length ≤ colMax) (hleaf : ∀ c ≤ Nat.log2 (m + 1), ∀ f ∈ wireCols
    c, (ops.leafSize f : Rat) ≤ (1 : Nat) * ((qNum : Rat) / (qDen : Rat)) ^ (maxOutShift + findLCut (C2 * (m + 1))
    MCut lamNum lamDen) * ((1999 : Rat) / 1000) ^ c) (hsum : ∀ x : Fin (m + 1) → Bool, colsWeightedSum wireCols (fun f
    => (ops.eval f x).toNat) (Nat.log2 (m + 1)) = hammingWeight x) : let K0
    := 4000001 * ops.add2Factor * ops.fa3Base ^ colMax * 2 ^ maxOutShift; let C := (2 * K0) ^ a * (2 * C2) ^ b
    ∃ φ : ops.Form (m + 1), ops.eval φ = evalSym σ ∧ (ops.leafSize φ) ^ a ≤ C * (m + 1) ^ (a + b) ∧
      (∀ a' b' : Nat, 1 ≤ a' → (a + b) * a' ≤ b' * a → (ops.leafSize φ) ^ a' ≤ C ^ a' * (m + 1) ^ b') := by
  intro K0 C; let n := m + 1; let S := Nat.log2 n; let L_cut := findLCut (C2 * n) MCut lamNum lamDen
  let q := (qNum : Rat) / (qDen : Rat); have hn_pos : 1 ≤ n := by omega
  have hC : 1 ≤ C := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 4000001) ops.add2Factor_pos) (Nat.one_le_pow _ _ ops.fa3Base_pos))
    (Nat.one_le_pow _ _ (by decide : 0 < 2))))) (Nat.one_le_pow _ _ (by omega))
  have ha1 : (1 : Rat) ≤ (1999 : Rat) / 1000 := by
    rw [show (1999 : Rat) = ((1999 : Nat) : Rat) from rfl, show (1000 : Rat) = ((1000 : Nat) : Rat) from rfl,
      rat_le_div_iff (rat_natCast_lt_natCast.mpr (by decide : 0 < 1000)), Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr (by decide : 1000 ≤ 1999)
  have htail := tail_reduce_add2 ops wireCols ((1999 : Rat) / 1000) hqd hq_ge (by decide) ha1 hlen hleaf
  let colsS := fun c => if c ≤ S then wireCols c else []
  let y := fun k => ops.add2Bit (extractRow ops.constFalse 0 (ops.fa3Reduce colMax colsS) S)
    (extractRow ops.constFalse 1 (ops.fa3Reduce colMax colsS) S) k
  let σ' : Nat → Bool := fun w => if h : w ≤ n then σ ⟨w, Nat.lt_succ_of_le h⟩ else false
  let φ := ops.shannonMSB σ' 0 (shannonBits y S)
  let M_rat : Rat := ((ops.add2Factor * ops.fa3Base ^ colMax * 1 : Nat) : Rat) * q ^ (maxOutShift + L_cut)
  have hM0 : 0 ≤ M_rat := Rat.le_trans (by decide : (0 : Rat) ≤ 1) htail.1
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le qNum)) (rat_natCast_lt_natCast.mpr hqd)
  have hqL0 : 0 ≤ q ^ L_cut := Rat.pow_nonneg hq0
  have hf0 : 0 ≤ ((ops.add2Factor * ops.fa3Base ^ colMax * 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have h400 : 1 + 4000000 * M_rat ≤ 4000001 * M_rat := Rat.le_trans (rat_add_le_add_right _ htail.1)
    (rat_le_of_eq (by
      have h1 : ((1 : Nat) : Rat) * M_rat + ((4000000 : Nat) : Rat) * M_rat = ((4000001 : Nat) : Rat) * M_rat := by
        rw [← Rat.add_mul, ← Rat.natCast_add]
      rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul,
        show ((4000000 : Nat) : Rat) = 4000000 from rfl, show ((4000001 : Nat) : Rat) = 4000001 from rfl] at h1))
  have hMle : 4000001 * M_rat ≤ (K0 : Rat) * q ^ L_cut := by
    have hs1 := rat_mul_le_mul (Rat.le_refl : (4000001 : Rat) ≤ 4000001) (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (q_pow_le_two_pow hqd hq_ge hq_le2 maxOutShift) hqL0) hf0)
      (by decide : (0 : Rat) ≤ 4000001) (Rat.mul_nonneg hf0 (Rat.mul_nonneg (Rat.pow_nonneg hq0) hqL0))
    dsimp only [M_rat]; rw [rat_pow_add]; refine Rat.le_trans hs1 (rat_le_of_eq (by
      dsimp only [K0]; rw [show (4000001 : Rat) = ((4000001 : Nat) : Rat) from rfl]
      simp only [Rat.natCast_mul, Rat.natCast_pow, Nat.mul_one]; ac_rfl))
  have h2S : ((2 ^ (S + 1) : Nat) : Rat) ≤ (2 : Rat) * (n : Rat) := by
    have hle := Rat.natCast_le_natCast.mpr (nat_two_pow_log2_succ_le hn_pos); rwa [Rat.natCast_mul] at hle
  have hlin : (ops.leafSize φ : Rat) ≤ ((2 * K0 : Nat) : Rat) * (n : Rat) * q ^ L_cut :=
    Rat.le_trans (Rat.le_trans (Rat.le_trans (Rat.natCast_le_natCast.mpr (ops.leafSize_shannonMSB_le σ' 0 y S))
        (shannonTreeBound_geom_le (fun s => ops.leafSize (y s)) S M_rat hM0 htail.2.2.2))
        (Rat.mul_le_mul_of_nonneg_left h400 (Rat.natCast_le_natCast.mpr (Nat.zero_le _))))
      (Rat.le_trans (rat_mul_le_mul h2S hMle (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4000001) hM0)) (rat_le_of_eq (by
        rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, Rat.natCast_mul 2 K0]; ac_rfl)))
  have hcore := nat_pow_bound_with_lin hqd hld hlin hroot (lcut_lam_le hMCut hMCut_lt hn_pos hld hlt hle2 rfl)
  exact ⟨φ, funext fun x => by
    dsimp only [φ]; rw [ops.eval_shannonMSB, Nat.zero_add, listSum_shannonBits_eq_bitsVal y (fun f => ops.eval f x) S]
    change σ' (bitsVal ((List.range (S + 1)).map fun k => ops.eval (y k) x)) = evalSym σ x
    rw [htail.2.2.1 x, hsum x,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hammingWeight_le x) (nat_lt_two_pow_log2_succ hn_pos))]
    by_cases hhw : hammingWeight x ≤ n; · simp only [σ', evalSym, hhw, ↓reduceDIte]
    · exact absurd (hammingWeight_le x) hhw, hcore, fun a' b' _ hc => nat_pow_lift_coarsen hC ha hn_pos hc hcore⟩
private theorem listRatSum_map_const (m : Nat) (v : Rat) : listRatSum ((List.range m).map fun _ => v) = (m : Rat) * v
    := by
  have happ : ∀ l (x : Rat), listRatSum (l ++ [x]) = listRatSum l + x := fun l x => by
    induction l with
    | nil => simp [listRatSum, Rat.add_zero, Rat.zero_add]
    | cons _ _ ih => simp [listRatSum, ih, Rat.add_assoc]
  induction m with | zero => simp [listRatSum, Rat.zero_mul] | succ m ihm =>
    simp only [List.range_succ, List.map_append, List.map_singleton]
    rw [happ, ihm, Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
/-- Binary integer value of an `n`-bit Boolean vector `x`. -/
def natVal {n : Nat} (x : Fin n → Bool) : Nat := finSum fun i : Fin n => (x i).toNat * 2 ^ i.val
/-- Counting bit function `C_n[j]`: `j`-th binary digit of `hammingWeight x`. -/
def countingBitFn (n j : Nat) (x : Fin n → Bool) : Bool := decide ((hammingWeight x / 2 ^ j) % 2 = 1)
/-- Multiplication bit function `MULT_n[j]`: `j`-th binary digit of the product of two `n`-bit inputs. -/
def multBitFn (n j : Nat) (x : Fin (2 * n) → Bool) : Bool := decide ((natVal (fun i : Fin n => x ⟨i.val, by omega⟩) *
  natVal (fun k : Fin n => x ⟨n + k.val, by omega⟩) / 2 ^ j) % 2 = 1)
private theorem tail_cn_and_th_of_wireCols (ops : FormOps) {m B_init colMax maxOutShift C2 MCut qNum qDen lamNum
    lamDen a b : Nat} (wireCols : Nat → List (ops.Form (m + 1))) (hB : 1 ≤ B_init) (hqd : 0 < qDen) (hq_ge : qDen ≤
    qNum) (hq_le2 : qNum ≤ 2 * qDen) (hld : 0 < lamDen) (hlt : lamDen < lamNum) (hle2 : lamNum ≤ 2 * lamDen) (hMCut :
    0 < MCut) (hMCut_lt : MCut < C2) (ha : 1 ≤ a) (hroot : ((qNum : Rat) / (qDen : Rat)) ^ a ≤ ((lamNum : Rat) /
    (lamDen : Rat)) ^ b) (hlen : ∀ c ≤ Nat.log2 (m + 1), (wireCols c).length ≤ colMax) (hleaf : ∀ c ≤ Nat.log2 (m +
    1), ∀ f ∈ wireCols c, (ops.leafSize f : Rat) ≤ (B_init : Rat) * ((qNum : Rat) / (qDen : Rat)) ^ (maxOutShift +
    findLCut (C2 * (m + 1)) MCut lamNum lamDen) * (1 : Rat) ^ c) (hsum : ∀ x : Fin (m + 1) → Bool, colsWeightedSum
    wireCols (fun f => (ops.eval f x).toNat) (Nat.log2 (m + 1)) = hammingWeight x) : let K0
    := 2 * B_init * ops.add2Factor * ops.fa3Base ^ colMax * 2 ^ maxOutShift
    let C := K0 ^ a * (4 * a) ^ (2 * a) * (2 * C2) ^ b
    (∀ j : Nat, ∃ φ : ops.Form (m + 1), ops.eval φ = countingBitFn (m + 1) j ∧
      (ops.leafSize φ) ^ a ≤ C * (m + 1) ^ (b + 1) ∧
      (∀ a' b' : Nat, 1 ≤ a' → (b + 1) * a' ≤ b' * a → (ops.leafSize φ) ^ a' ≤ C ^ a' * (m + 1) ^ b')) ∧
    (∀ t : Nat, ∃ φ : ops.Form (m + 1), ops.eval φ = thFn (m + 1) t ∧ (ops.leafSize φ) ^ a ≤ C * (m + 1) ^ (b + 1) ∧
      (∀ a' b' : Nat, 1 ≤ a' → (b + 1) * a' ≤ b' * a → (ops.leafSize φ) ^ a' ≤ C ^ a' * (m + 1) ^ b')) := by
  intro K0 C; let n := m + 1; let S := Nat.log2 n; let L_cut := findLCut (C2 * n) MCut lamNum lamDen
  let q := (qNum : Rat) / (qDen : Rat); have hn_pos : 1 ≤ n := by omega
  have hC : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (by decide : 0 < 2) hB) ops.add2Factor_pos) (Nat.one_le_pow _ _ ops.fa3Base_pos))
    (Nat.one_le_pow _ _ (by decide : 0 < 2)))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
  have htail := tail_reduce_add2 ops wireCols (1 : Rat) hqd hq_ge hB Rat.le_refl hlen hleaf
  let colsS := fun c => if c ≤ S then wireCols c else []
  let y := fun k => ops.add2Bit (extractRow ops.constFalse 0 (ops.fa3Reduce colMax colsS) S)
    (extractRow ops.constFalse 1 (ops.fa3Reduce colMax colsS) S) k
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le qNum)) (rat_natCast_lt_natCast.mpr hqd)
  let M0 := ops.add2Factor * ops.fa3Base ^ colMax * B_init
  have hM_mul : 2 * (M0 * 2 ^ maxOutShift) = K0 := by dsimp only [M0, K0]; ac_rfl
  have hqL0 : 0 ≤ q ^ L_cut := Rat.pow_nonneg hq0
  have hM0p : (M0 : Rat) * q ^ (maxOutShift + L_cut) ≤ ((M0 * 2 ^ maxOutShift : Nat) : Rat) * q ^ L_cut := by
    rw [rat_pow_add]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right
      (q_pow_le_two_pow hqd hq_ge hq_le2 maxOutShift) hqL0) (Rat.natCast_le_natCast.mpr (Nat.zero_le M0)))
      (rat_le_of_eq (by simp only [Rat.natCast_mul, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl]; ac_rfl))
  have hy_bd : ∀ k ≤ S, (ops.leafSize (y k) : Rat) ≤
      ((S + 1 : Nat) : Rat) * (((M0 * 2 ^ maxOutShift : Nat) : Rat) * q ^ L_cut) := fun k hk => by
    have h2 := Rat.le_trans (by simpa only [rat_one_pow, Rat.mul_one] using htail.2.2.2 k hk)
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (by omega : k + 1 ≤ S + 1))
        (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le M0)) (Rat.pow_nonneg hq0)))
    rw [Rat.mul_comm ((M0 : Rat) * q ^ (maxOutShift + L_cut)) ((S + 1 : Nat) : Rat)] at h2
    exact Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_left hM0p (Rat.natCast_le_natCast.mpr (Nat.zero_le _)))
  have lift_log2 : ∀ ψ : ops.Form n, (ops.leafSize ψ : Rat) ≤ (K0 : Rat) * (((S + 1 : Nat) : Rat) ^ 2) * q ^ L_cut →
      (ops.leafSize ψ) ^ a ≤ C * n ^ (b + 1) ∧
      (∀ a' b' : Nat, 1 ≤ a' → (b + 1) * a' ≤ b' * a → (ops.leafSize ψ) ^ a' ≤ C ^ a' * n ^ b') := fun ψ hl => by
    have hc := nat_pow_bound_with_log hqd hld ha (by decide : 1 ≤ 2) hn_pos hl hroot
      (lcut_lam_le hMCut hMCut_lt hn_pos hld hlt hle2 rfl)
    have hc' : (ops.leafSize ψ) ^ a ≤ C * n ^ (b + 1) := by
      dsimp only [C]; rwa [show 2 * (2 * a) = 4 * a from by omega] at hc
    exact ⟨hc', fun a' b' _ hco => nat_pow_lift_coarsen_exp hC ha hn_pos hco hc'⟩
  refine ⟨fun j => ?_, fun t => ?_⟩
  · by_cases hj : j ≤ S
    · refine ⟨y j, funext fun x => by rw [htail.2.1 x j hj, hsum x]; rfl, lift_log2 (y j) ?_⟩
      have hS1 : ((S + 1 : Nat) : Rat) ≤ ((S + 1 : Nat) : Rat) ^ 2 := by
        rw [Rat.pow_succ, Rat.pow_one]; simpa [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ S + 1)) (Rat.natCast_le_natCast.mpr (Nat.zero_le (S + 1)))
      exact Rat.le_trans (Rat.le_trans (hy_bd j hj) (rat_mul_le_mul hS1 (Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (hM_mul ▸ Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hqL0)
        (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
        (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hqL0))) (rat_le_of_eq (by ac_rfl))
    · refine ⟨ops.constBool false, funext fun x => by
        rw [ops.eval_constBool]; dsimp only [countingBitFn]
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (hammingWeight_le x)
          (nat_lt_two_pow_log2_succ hn_pos)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : S + 1 ≤ j)))]; rfl,
        by rw [ops.leafSize_constBool, Nat.zero_pow ha]; exact Nat.zero_le _,
        fun _ _ ha' _ => by rw [ops.leafSize_constBool, Nat.zero_pow ha']; exact Nat.zero_le _⟩
  · let ys := (List.range (S + 1)).map y; let φ := ops.geConst ys t
    have hys : listRatSum (ys.map fun s => (ops.leafSize s : Rat)) ≤
        ((S + 1 : Nat) : Rat) * (((S + 1 : Nat) : Rat) * (((M0 * 2 ^ maxOutShift : Nat) : Rat) * q ^ L_cut)) := by
      dsimp only [ys]; rw [List.map_map]
      exact Rat.le_trans (listRatSum_le_listRatSum (List.range (S + 1)) _ _ fun k hk =>
        hy_bd k (Nat.lt_succ_iff.mp (List.mem_range.mp hk)))
        (rat_le_of_eq (listRatSum_map_const (S + 1)
          (((S + 1 : Nat) : Rat) * (((M0 * 2 ^ maxOutShift : Nat) : Rat) * q ^ L_cut))))
    rw [← natCast_listSum] at hys
    exact ⟨φ, funext fun x => by
      dsimp only [φ, ys]; rw [ops.eval_geConst, List.map_map]
      change decide (t ≤ bitsVal ((List.range (S + 1)).map fun k => ops.eval (y k) x)) = thFn n t x
      rw [htail.2.2.1 x, hsum x, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hammingWeight_le x)
        (nat_lt_two_pow_log2_succ hn_pos))]; rfl,
      lift_log2 φ (Rat.le_trans (Rat.le_trans (Rat.natCast_le_natCast.mpr (ops.leafSize_geConst_le ys t)) (by
        rw [Rat.natCast_mul]; exact Rat.mul_le_mul_of_nonneg_left hys (by decide : (0 : Rat) ≤ ((2 : Nat) : Rat))))
        (rat_le_of_eq (by rw [Rat.pow_succ, Rat.pow_one, ← hM_mul, Rat.natCast_mul 2]; ac_rfl)))⟩
private theorem tail_mult_of_wireCols (ops : FormOps) {n j B_init colMax maxOutShift C2 MCut qNum qDen lamNum lamDen a
    b : Nat} (wireCols : Nat → List (ops.Form (2 * n))) (hn_pos : 1 ≤ n) (hj : j < 2 * n) (hB : 1 ≤ B_init) (hqd : 0 <
    qDen) (hq_ge : qDen ≤ qNum) (hq_le2 : qNum ≤ 2 * qDen) (hld : 0 < lamDen) (hlt : lamDen < lamNum) (hle2 : lamNum ≤
    2 * lamDen) (hMCut : 0 < MCut) (hMCut_lt : MCut < C2) (ha : 1 ≤ a) (hroot : ((qNum : Rat) / (qDen : Rat)) ^ a ≤
    ((lamNum : Rat) / (lamDen : Rat)) ^ b) (hlen : ∀ c ≤ j, (wireCols c).length ≤ colMax) (hleaf : ∀ c ≤ j, ∀ f ∈
    wireCols c, (ops.leafSize f : Rat) ≤ (B_init : Rat) * ((qNum : Rat) / (qDen : Rat)) ^ (maxOutShift + findLCut (C2
    * n) MCut lamNum lamDen) * (1 : Rat) ^ c) (hsum : ∀ x : Fin (2 * n) → Bool, decide (((colsWeightedSum wireCols
    (fun f => (ops.eval f x).toNat) j) / 2 ^ j) % 2 = 1) = multBitFn n j x) : let K0
    := 2 * B_init * ops.add2Factor * ops.fa3Base ^ colMax * 2 ^ maxOutShift; let C := K0 ^ a * (2 * C2) ^ b
    ∃ φ : ops.Form (2 * n), ops.eval φ = multBitFn n j ∧ (ops.leafSize φ) ^ a ≤ C * n ^ (a + b) ∧
      (∀ a' b' : Nat, 1 ≤ a' → (a + b) * a' ≤ b' * a → (ops.leafSize φ) ^ a' ≤ C ^ a' * n ^ b') := by
  intro K0 C; let L_cut := findLCut (C2 * n) MCut lamNum lamDen; let q := (qNum : Rat) / (qDen : Rat)
  have hC : 1 ≤ C := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (by decide : 0 < 2) hB) ops.add2Factor_pos) (Nat.one_le_pow _ _ ops.fa3Base_pos))
    (Nat.one_le_pow _ _ (by decide : 0 < 2)))) (Nat.one_le_pow _ _ (by omega))
  have htail := tail_reduce_add2 ops wireCols (1 : Rat) hqd hq_ge hB Rat.le_refl hlen hleaf
  let colsS := fun c => if c ≤ j then wireCols c else []
  let φ := ops.add2Bit (extractRow ops.constFalse 0 (ops.fa3Reduce colMax colsS) j)
    (extractRow ops.constFalse 1 (ops.fa3Reduce colMax colsS) j) j
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le qNum)) (rat_natCast_lt_natCast.mpr hqd)
  have hqL0 : 0 ≤ q ^ L_cut := Rat.pow_nonneg hq0
  have h1 := htail.2.2.2 j (Nat.le_refl j); rw [rat_one_pow, Rat.mul_one, rat_pow_add] at h1
  have hlin : (ops.leafSize φ : Rat) ≤ (K0 : Rat) * (n : Rat) * q ^ L_cut :=
    Rat.le_trans (Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (by omega : j + 1 ≤ 2 * n))
        (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (Rat.mul_nonneg (Rat.pow_nonneg hq0) hqL0))))
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left
          (Rat.mul_le_mul_of_nonneg_right (q_pow_le_two_pow hqd hq_ge hq_le2 maxOutShift) hqL0)
          (Rat.natCast_le_natCast.mpr (Nat.zero_le (ops.add2Factor * ops.fa3Base ^ colMax * B_init))))
          (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 * n)))) (rat_le_of_eq (by
        dsimp only [K0, q, L_cut]
        try rw [show findLCut (n * C2) MCut lamNum lamDen = findLCut (C2 * n) MCut lamNum lamDen from
          congrArg (fun k => findLCut k MCut lamNum lamDen) (Nat.mul_comm n C2)]
        simp only [Rat.natCast_mul, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl]; ac_rfl)))
  have hcore := nat_pow_bound_with_lin hqd hld hlin hroot (lcut_lam_le hMCut hMCut_lt hn_pos hld hlt hle2 rfl)
  exact ⟨φ, funext fun x => by rw [htail.2.1 x j (Nat.le_refl j), hsum x],
    hcore, fun a' b' _ hc => nat_pow_lift_coarsen hC ha hn_pos hc hcore⟩
/-- Universal symmetric Boolean function upper bound from any certified `StdCSA` schedule. -/
theorem sym_upper_of_stdCSA (csa : StdCSA) (a b : Nat) (ha : 1 ≤ a) (hroot : ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ a
    ≤ ((csa.lamNum : Rat) / (csa.lamDen : Rat)) ^ b) : ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (σ : Fin (n + 1) → Bool), ∃ φ :
    csa.ops.Form n, csa.ops.eval φ = evalSym σ ∧ (csa.ops.leafSize φ) ^ a ≤ C * n ^ (a + b) ∧ (∀ a' b' : Nat, 1 ≤ a' →
    (a + b) * a' ≤ b' * a → (csa.ops.leafSize φ) ^ a' ≤ C ^ a' * n ^ b') := by
  let colMax := (csa.L0 + csa.maxOutShift) * csa.outN * csa.unitMax
  let K0 := 4000001 * csa.ops.add2Factor * csa.ops.fa3Base ^ colMax * 2 ^ csa.maxOutShift
  let C := (2 * K0) ^ a * (2 * csa.C2) ^ b
  have hC0 : 1 ≤ 2 * K0 := Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 4000001) csa.ops.add2Factor_pos) (Nat.one_le_pow _ _ csa.ops.fa3Base_pos))
    (Nat.one_le_pow _ _ (by decide : 0 < 2)))
  refine ⟨C, Nat.mul_pos (Nat.one_le_pow _ _ hC0)
    (Nat.one_le_pow _ _ (by have := csa.hMCut; have := csa.hMCut_lt_C2; omega)), fun
    | 0, σ => ⟨csa.ops.constBool (σ 0), funext fun x => by rw [csa.ops.eval_constBool]; simp only [evalSym]; congr 1,
        by rw [csa.ops.leafSize_constBool, Nat.zero_pow ha]; exact Nat.zero_le _,
        fun _ _ ha' _ => by rw [csa.ops.leafSize_constBool, Nat.zero_pow ha']; exact Nat.zero_le _⟩
    | m + 1, σ => by
      let n := m + 1
      have hn_pos : 1 ≤ n := by omega
      let S := Nat.log2 n; let G0 := csa.C2 * n
      have hG0 : 0 < G0 := by have := csa.hMCut; have := csa.hMCut_lt_C2; exact Nat.mul_pos (by omega) hn_pos
      let L_cut := findLCut G0 csa.MCut csa.lamNum csa.lamDen; let lam : Rat := (csa.lamNum : Rat) / (csa.lamDen : Rat)
      let q : Rat := (csa.qNum : Rat) / (csa.qDen : Rat)
      have hLcut := findLCut_rat G0 csa.MCut csa.lamNum csa.lamDen csa.hMCut csa.hlamDen csa.hlam_lt
      have hLcut_above : csa.slope * S + csa.topExp < L_cut := hLcut.2.2.1 _ (by
        have hl0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le csa.lamNum))
          (rat_natCast_lt_natCast.mpr csa.hlamDen)
        have hps : lam ^ (csa.slope * S) ≤ (2 ^ S : Nat) := by
          rw [rat_pow_mul]; exact rat_two_pow_natCast S ▸ rat_pow_le_pow_left (Rat.pow_nonneg hl0) csa.hslope_lam S
        rw [rat_pow_add, Rat.mul_comm (lam ^ (csa.slope * S)), ← Rat.mul_assoc]
        refine rat_lt_of_le_of_lt (rat_mul_le_mul csa.htopExp_bound (Rat.le_trans hps (Rat.natCast_le_natCast.mpr
          (nat_two_pow_log2_le hn_pos))) (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
          (Rat.pow_nonneg hl0)) (Rat.pow_nonneg hl0)) ?_
        rw [← Rat.natCast_mul]; apply rat_natCast_lt_natCast.mpr
        have := csa.hMCut_lt_C2; exact Nat.mul_lt_mul_of_pos_right (by omega) hn_pos)
      have hdrain : n ≤ gateCount 1 G0 csa.lamNum csa.lamDen csa.L0 := gateCount_ge_of_rat csa.hlamDen csa.hlam_lt (by
        have hm := Rat.mul_le_mul_of_nonneg_right csa.hinit_drain (Rat.natCast_le_natCast.mpr (Nat.zero_le n))
        rw [Rat.one_mul] at hm; exact Rat.le_trans hm (rat_le_of_eq (by dsimp only [G0]; rw [Rat.natCast_mul]; ac_rfl)))
      let W_top := L_cut + csa.maxOutShift; let S_top := S + csa.maxCol
      let initPool : PoolMap (csa.ops.Form n) :=
        fun c w => if c = 0 ∧ w = 0 then (List.finRange n).map csa.ops.var else []
      let finalPool := stdRunPool csa G0 S L_cut initPool; let wireCols := flattenPool finalPool W_top
      have hws_top : ∀ x : Fin n → Bool,
          colsWeightedSum wireCols (fun f => (csa.ops.eval f x).toNat) S_top = hammingWeight x := fun x =>
        (foldl_preserve (stdUnitStep csa G0) (allSteps S csa.slope csa.L0 L_cut)
          (fun p => colsWeightedSum (flattenPool p W_top) (fun f => (csa.ops.eval f x).toNat) S_top =
            colsWeightedSum (flattenPool initPool W_top) (fun f => (csa.ops.eval f x).toNat) S_top)
          (fun b u hu heq => by
            have hm := mem_allSteps.mp hu
            rw [stdUnitStep_sum csa G0 S W_top b u (mem_allSteps.mpr ⟨hm.1, hm.2.1, by dsimp only [W_top]; omega⟩)
              (fun r => by have := csa.houtShift_hi r; have := hm.2.2; dsimp only [W_top]; omega) x, heq]) rfl).trans
          (initPool0_sum_eq csa.ops n W_top S_top x)
      have hws : ∀ x : Fin n → Bool,
          colsWeightedSum wireCols (fun f => (csa.ops.eval f x).toNat) S = hammingWeight x := fun x => by
        rcases colsWeightedSum_split_le wireCols (fun f => (csa.ops.eval f x).toNat) (Nat.le_add_right S csa.maxCol)
          with ⟨M, hM⟩
        change colsWeightedSum wireCols (fun f => (csa.ops.eval f x).toNat) S + 2 ^ (S + 1) * M =
          colsWeightedSum wireCols (fun f => (csa.ops.eval f x).toNat) S_top at hM
        rw [hws_top x] at hM; have hlt2 := Nat.lt_of_le_of_lt (hammingWeight_le x) (nat_lt_two_pow_log2_succ hn_pos)
        change hammingWeight x < 2 ^ (S + 1) at hlt2
        rcases Nat.eq_zero_or_pos M with rfl | hpos
        · omega
        · exfalso; have := Nat.le_mul_of_pos_right (2 ^ (S + 1)) hpos; omega
      have hw_len : ∀ c ≤ S, (wireCols c).length ≤ colMax := stdRunPool_col_len csa hn_pos hG0 hLcut.1 hLcut.2.1
        (by have := csa.hL0_lt_topExp; omega) hdrain initPool (by simp [initPool])
        (fun c w hne => by dsimp only [initPool]; simp [hne])
      have hw_leaf : ∀ c w_b, ∀ f ∈ finalPool c w_b,
          (csa.ops.leafSize f : Rat) ≤ ((1999 : Rat) / 1000) ^ c * q ^ w_b :=
        foldl_preserve (stdUnitStep csa G0) (allSteps S csa.slope csa.L0 L_cut) _ (stdUnitStep_leaf csa G0 S L_cut)
          (fun c w_b f hf => by
            dsimp only [initPool] at hf; split at hf
            · next h0 =>
              rcases h0 with ⟨rfl, rfl⟩; rcases List.mem_map.mp hf with ⟨_, _, rfl⟩
              rw [csa.ops.leafSize_var, Rat.pow_zero, Rat.pow_zero, Rat.mul_one]; exact Rat.le_refl
            · simp at hf)
      have hq1 : 1 ≤ q := by
        rw [rat_le_div_iff (rat_natCast_lt_natCast.mpr csa.hqDen), Rat.one_mul]
        exact Rat.natCast_le_natCast.mpr csa.hq_ge
      have hcols_leaf : ∀ c ≤ S, ∀ f ∈ wireCols c,
          (csa.ops.leafSize f : Rat) ≤ (1 : Nat) * q ^ (csa.maxOutShift + L_cut) * ((1999 : Rat) / 1000) ^ c :=
        fun c _ f hf => by
          dsimp only [wireCols, flattenPool] at hf; rcases List.mem_flatMap.mp hf with ⟨w_b, hwm, hf_in⟩
          rw [List.mem_range] at hwm
          have h1 := Rat.le_trans (hw_leaf c w_b f hf_in) (Rat.mul_le_mul_of_nonneg_left
            (rat_pow_le_pow_right hq1 (n := csa.maxOutShift + L_cut) (by dsimp only [W_top] at hwm; omega))
            (Rat.pow_nonneg (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le 1999))
              (rat_natCast_lt_natCast.mpr (by decide : 0 < 1000))) (n := c)))
          have hcast : ((1 : Nat) : Rat) = 1 := by decide
          rw [hcast, Rat.one_mul]
          rwa [Rat.mul_comm (((1999 : Rat) / 1000) ^ c)] at h1
      exact tail_sym_of_wireCols csa.ops wireCols σ csa.hqDen csa.hq_ge csa.hq_le2 csa.hlamDen csa.hlam_lt
        csa.hlam_le2 csa.hMCut csa.hMCut_lt_C2 ha hroot hw_len hcols_leaf hws⟩
private theorem m3InShift_le (i : Fin 15) : m3InShift i ≤ 29517 := by revert i; decide
private theorem m3InSig_le (i : Fin 15) : m3InSig i ≤ 5 := by revert i; decide
private theorem m3OutSig_le (r : Fin 6) : m3OutSig r ≤ 5 := by revert r; decide
private theorem m3OutShift_ge (r : Fin 6) : (0 : Int) ≤ (29517 : Int) + m3OutShift r := by revert r; decide
private theorem m3OutShift_le (r : Fin 6) : m3OutShift r ≤ 8772 := by revert r; decide
private theorem m3ColCheck_keep (s : Fin 6) : fpShiftConsCheck 1000044853 1000000000 (((List.finRange 6).filter fun r
    => decide (m3OutSig r ≤ s.val) && true).map fun r => (1, 1, m3OutShift r)) (((List.finRange 15).filter fun i =>
    decide (m3InSig i ≤ s.val)).map fun i => (1, 1, (m3InShift i : Int))) 1 5000 = true := by
  have hc := m3_partB_cert.2.2.2.2 s; dsimp only [m3ColCheck] at hc
  rwa [show ((List.finRange 6).filter fun r => decide (m3OutSig r ≤ s.val) && true) =
      (List.finRange 6).filter fun r => decide (m3OutSig r ≤ s.val) from by congr 1; funext r; exact Bool.and_true _]
private def m4ColCheckKeep (s : Nat) (keep : Fin 6 → Bool) : Bool := fpShiftConsCheck 1000026181 1000000000
  (((List.finRange 6).filter fun r => decide (m4OutSig r ≤ s) && keep r).map fun r => (1, 1, m4OutShift r))
  ((List.finRange 17).map fun i => (1, 1, (m4InShift i : Int))) 1 5000
private def m4Keep3 (r : Fin 6) : Bool := decide (r.val ≠ 3)
private def m4Keep34 (r : Fin 6) : Bool := decide (r.val ≠ 3 ∧ r.val ≠ 4)
private theorem m4InShift_le (i : Fin 17) : m4InShift i ≤ 15176 := by revert i; decide
private theorem m4OutSig_le (r : Fin 6) : m4OutSig r ≤ 3 := by revert r; decide
private theorem m4OutShift_ge (r : Fin 6) : (0 : Int) ≤ (15176 : Int) + m4OutShift r := by revert r; decide
private theorem m4OutShift_le (r : Fin 6) : m4OutShift r ≤ 42067 := by revert r; decide
private theorem m4ColNo3_all (s : Fin 4) : m4ColCheckKeep s.val m4Keep3 = true := by revert s; decide
private theorem m4ColNo34_all (s : Fin 4) : m4ColCheckKeep s.val m4Keep34 = true := by revert s; decide
private theorem m4ColCheck_full (s : Fin 4) : m4ColCheckKeep s.val (fun _ => true) = true := by revert s; decide
private theorem m4RowCheck_expand (r : Fin 6) : fpWeightedRowCheck 10001 10000 15176 ((List.finRange 17).map fun i =>
    (m4Matrix r i * 1999 ^ 0, 1000 ^ 0, m4InShift i)) (1999 ^ m4OutSig r) (1000 ^ m4OutSig r) (m4OutShift r) = true
    := by have hc := m4_partB_cert.2.2.1 r; dsimp only [m4RowCheck] at hc; simpa [Nat.pow_zero, Nat.mul_one] using hc
private theorem m4OutShift_of_lt (r : Fin 6) : m4OutShift r ≤ 42067 ∧ (r.val ≠ 3 → m4OutShift r ≤ 37675) ∧ (r.val ≠ 3
    → r.val ≠ 4 → m4OutShift r ≤ 32527) ∧ (r.val = 3 → m4OutShift r = 42067) ∧ (r.val = 4 → m4OutShift r = 37675)
    := by revert r; decide
private theorem m4ColCons (G0 s W : Nat) (hG0 : 0 < G0) (hW : (100000 : Rat) < (G0 : Rat) * ((1000000000 : Rat) /
    (1000026181 : Rat)) ^ W) (hWmin : (15176 : Int) + 21975 ≤ (W : Int)) : finSum (fun r : Fin 6 => if m4OutSig r ≤ s
    ∧ (15176 : Int) ≤ (W : Int) - m4OutShift r then gateCount 1 G0 1000026181 1000000000 ((W : Int) - m4OutShift
    r).toNat else 0) ≤ finSum (fun i : Fin 17 => if 0 ≤ s then gateCount 1 G0 1000026181 1000000000 (W + m4InShift i)
    else 0) := by
  let s' : Fin 4 := ⟨min s 3, by omega⟩
  have hfl : ((List.finRange 17).filter fun (_ : Fin 17) => decide (0 ≤ min s 3)) = List.finRange 17 := by simp
  let go (keep : Fin 6 → Bool) (hk : ∀ r : Fin 6, (15176 : Int) ≤ (W : Int) - m4OutShift r → keep r = true)
      (hge : ∀ r : Fin 6, keep r = true → (0 : Int) ≤ (W : Int) - m4OutShift r)
      (hck : m4ColCheckKeep s'.val keep = true) :=
    stdColCons_keep_of_fp (fun _ => 0) m4OutSig m4InShift m4OutShift keep (by decide) (by decide) (by decide)
      hG0 hW (fun _ => Nat.zero_le 3) m4OutSig_le (by decide : 17 * 5000 ≤ 1 * 100000) (Nat.le_refl 17)
      (fun r _ => hk r) (fun r _ => hge r) (by
        change fpShiftConsCheck 1000026181 1000000000 _ (((List.finRange 17).filter fun _ =>
          decide (0 ≤ min s 3)).map fun i => (1, 1, (m4InShift i : Int))) 1 5000 = true; rw [hfl]; exact hck)
  exact if h1 : W < 37675 then go m4Keep34
    (fun r hr => decide_eq_true ⟨fun h => by have := (m4OutShift_of_lt r).2.2.2.1 h; omega,
      fun h => by have := (m4OutShift_of_lt r).2.2.2.2 h; omega⟩)
    (fun r hk => by have hk' := of_decide_eq_true hk; have := (m4OutShift_of_lt r).2.2.1 hk'.1 hk'.2; omega)
    (m4ColNo34_all s')
  else if h2 : W < 42067 then go m4Keep3
    (fun r hr => decide_eq_true fun h => by have := (m4OutShift_of_lt r).2.2.2.1 h; omega)
    (fun r hk => by have := (m4OutShift_of_lt r).2.1 (of_decide_eq_true hk); omega) (m4ColNo3_all s')
  else go (fun _ => true) (fun _ _ => rfl) (fun r _ => by have := m4OutShift_le r; omega) (m4ColCheck_full s')
/-- Certified `M_3` `(15, 6)`-CSA `StdCSA` schedule over `B_2` (`p = 61/136`, `O(n^{3.23})`). -/
def m3CSA : StdCSA :=
  { ops := b2FormOps, inN := 15, outN := 6, maxCol := 5, slope := 2458, L0 := 29517, minOutShift := -4498,
    maxOutShift := 8772, topExp := 70000, unitMax := 600000, qNum := 10001, qDen := 10000, lamNum := 1000044853,
    lamDen := 1000000000, MCut := 100000, C2 := 4000000, inSig := m3InSig, outSig := m3OutSig, inShift := m3InShift,
    outShift := m3OutShift, occMatrix := m3Matrix, template := b2CSA15to6,
    template_eval := fun x => by simpa [b2FormOps] using b2CSA15to6_spec x, template_occ := b2CSA15to6_occ,
    hqDen := by decide, hq_ge := by decide, hq_le2 := by decide, hlamDen := by decide, hlam_lt := by decide,
    hlam_le2 := by decide, hMCut := by decide, hMCut_lt_C2 := by decide, hL0_pos := by decide,
    hinShift_le_L0 := by decide, houtShift_lo := by decide, houtShift_hi := by decide, hL0_minOut_pos := by decide,
    hinSig_le_maxCol := by decide, houtSig_le_maxCol := by decide, iInit := 14, hiInit_sig := by decide,
    hiInit_shift := by decide, htopo := fun r i => by have := m3_partB_cert.2.2.1 r i; omega,
    hinit_drain := init_drain_of_fp (by decide) (by decide) (by decide : 1 ≤ 16) all5_wirepool_fp_certs.2.2.2.1.2.2.2,
    hslope_lam := m3_partB_cert.2.1, htopExp_bound := all5_wirepool_fp_certs.2.2.2.1.2.2.1, hL0_lt_topExp := by decide,
    hunitMax_bound := unitMax_of_fp (by decide) (by decide) (by decide),
    rowLeaf := fun r L hL => stdRowLeaf_of_fp m3InSig m3InShift (m3Matrix r) (m3OutShift r)
      (by decide) hL m3InShift_le (m3OutShift_ge r) (m3_partB_cert.2.2.2.1 r),
    colCons := fun G0 s W hG0 hW _ => stdColCons_keep_of_fp m3InSig m3OutSig m3InShift m3OutShift (fun _ => true)
      (by decide) (by decide) (by decide) hG0 hW m3InSig_le m3OutSig_le (by decide : 15 * 5000 ≤ 1 * 100000)
      (Nat.le_refl 15) (fun _ _ _ => rfl) (fun r _ _ => by have := m3OutShift_le r; omega)
      (m3ColCheck_keep ⟨min s 5, by omega⟩) }
/-- Certified `M_4` `(17, 6)`-CSA `StdCSA` schedule over `B_0` (`p = 61/233`, `O(n^{4.82})`). -/
def m4CSA : StdCSA :=
  { ops := b0FormOps, inN := 17, outN := 6, maxCol := 3, slope := 0, L0 := 15176, minOutShift := 21975,
    maxOutShift := 42067, topExp := 16000, unitMax := 500000, qNum := 10001, qDen := 10000, lamNum := 1000026181,
    lamDen := 1000000000, MCut := 100000, C2 := 500000, inSig := fun _ => 0, outSig := m4OutSig,
    inShift := m4InShift, outShift := m4OutShift, occMatrix := m4Matrix, template := b0CSA17to6,
    template_eval := fun x => by dsimp only [b0FormOps]; rw [b0CSA17to6_spec x]; exact finSum_congr fun i => by simp,
    template_occ := b0CSA17to6_occ, hqDen := by decide, hq_ge := by decide, hq_le2 := by decide, hlamDen := by decide,
    hlam_lt := by decide, hlam_le2 := by decide, hMCut := by decide, hMCut_lt_C2 := by decide, hL0_pos := by decide,
    hinShift_le_L0 := by decide, houtShift_lo := by decide, houtShift_hi := by decide, hL0_minOut_pos := by decide,
    hinSig_le_maxCol := by decide, houtSig_le_maxCol := by decide, iInit := 16, hiInit_sig := rfl,
    hiInit_shift := by decide, htopo := fun r i => by have := m4_partB_cert.2.1 r i; omega,
    hinit_drain := init_drain_of_fp (by decide) (by decide) (by decide : 1 ≤ 18) all5_wirepool_fp_certs.2.2.2.2.2.2.2,
    hslope_lam := by rw [Rat.pow_zero]; exact Rat.natCast_le_natCast.mpr (by decide : 1 ≤ 2),
    htopExp_bound := all5_wirepool_fp_certs.2.2.2.2.2.2.1, hL0_lt_topExp := by decide,
    hunitMax_bound := unitMax_of_fp (by decide) (by decide) (by decide),
    rowLeaf := fun r L hL => stdRowLeaf_of_fp (fun _ => 0) m4InShift (m4Matrix r) (m4OutShift r)
      (by decide) hL m4InShift_le (m4OutShift_ge r) (m4RowCheck_expand r), colCons := m4ColCons }
/-- `[Sergeev (2012)]` Explicit `B_2` upper bound `L_{B2}(SYM_n) = O(n^{197/61}) ⊆ O(n^{3.23})`
constructed via the `(15, 6)`-CSA `M_3` (`b2CSA15to6`), `FA_3`, `ADD_2`, and MSB Shannon tree. -/
theorem sergeev12_sym_b2_upper : ∃ C : Nat, ∀ (n : Nat) (σ : Fin (n + 1) → Bool), ∃ φ : B2Form n, φ.eval = evalSym σ ∧
    φ.leafSize ^ 61 ≤ C * n ^ 197 ∧ φ.leafSize ^ 100 ≤ C * n ^ 323 := by
  rcases sym_upper_of_stdCSA m3CSA 61 136 (by decide) all5_wirepool_fp_certs.2.2.2.1.1 with ⟨C0, hC0, hC⟩
  refine ⟨C0 ^ 100, fun n σ => ?_⟩; rcases hC n σ with ⟨φ, hev, _, hpow⟩
  exact ⟨φ, hev, Nat.le_trans (hpow 61 197 (by decide) (by decide))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC0 (by decide))), hpow 100 323 (by decide) (by decide)⟩
/-- `[Sergeev (2012)]` Explicit `B_0` upper bound `L_{B0}(SYM_n) = O(n^{294/61}) ⊆ O(n^{4.82})`
constructed via the `(17, 6)`-CSA `M_4` (`b0CSA17to6`), `FA_3`, `ADD_2`, and MSB Shannon tree. -/
theorem sergeev12_sym_b0_upper : ∃ C : Nat, ∀ (n : Nat) (σ : Fin (n + 1) → Bool), ∃ φ : B0Form n, φ.eval = evalSym σ ∧
    φ.leafSize ^ 61 ≤ C * n ^ 294 ∧ φ.leafSize ^ 50 ≤ C * n ^ 241 := by
  rcases sym_upper_of_stdCSA m4CSA 61 233 (by decide) all5_wirepool_fp_certs.2.2.2.2.1 with ⟨C0, hC0, hC⟩
  refine ⟨C0 ^ 61, fun n σ => ?_⟩; rcases hC n σ with ⟨φ, hev, _, hpow⟩
  exact ⟨φ, hev, hpow 61 294 (by decide) (by decide),
    Nat.le_trans (hpow 50 241 (by decide) (by decide)) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC0 (by decide)))⟩
/-! ## Section 4: Typed Multi-Wire (`Eq. (2)`, `SFA_5`, `SFA_7`) CSA Bounds (`C_n`, `TH_k^n`, `MAJ_n`, `MULT_n`) -/
private theorem div_lt_of_lt_mul_right {m n k : Nat} (h : m < n * k) : m / k < n := by
  by_cases hlt : m / k < n; exact hlt
  exfalso; have := Nat.div_add_mod m k; have := Nat.mul_le_mul_left k (Nat.le_of_not_lt hlt)
  rw [Nat.mul_comm k n] at *; omega
/-- Input level shift indexed by packed argument slot `p : Fin (inX + inT * tDim)`. -/
def argShift {inX inT tDim : Nat} (inXShift : Fin inX → Nat) (inTShift : Fin inT → Nat) (p : Fin (inX + inT * tDim)) :
    Nat :=
  if h : p.val < inX then inXShift ⟨p.val, h⟩
  else inTShift ⟨(p.val - inX) / tDim, div_lt_of_lt_mul_right (by omega)⟩
/-- Input rational leaf weight indexed by packed argument slot `p : Fin (inX + inT * tDim)`. -/
def argWt {inX inT tDim : Nat} (ht : 0 < tDim) (tWeight : Fin tDim → Rat) (p : Fin (inX + inT * tDim)) : Rat :=
  if _ : p.val < inX then 1 else tWeight ⟨(p.val - inX) % tDim, Nat.mod_lt _ ht⟩
/-- Pack `inX` scalar items and `inT` `tDim`-tuples into `Fin (inX + inT * tDim) → α`. -/
def packArgs {α : Type} {inX inT tDim : Nat} (ht : 0 < tDim) (xs : Fin inX → α) (ts : Fin inT → (Fin tDim → α)) : Fin
    (inX + inT * tDim) → α := fun p =>
  if h : p.val < inX then xs ⟨p.val, h⟩
  else ts ⟨(p.val - inX) / tDim, div_lt_of_lt_mul_right (by omega)⟩ ⟨(p.val - inX) % tDim, Nat.mod_lt _ ht⟩
private theorem eval_packArgs (ops : FormOps) {n inX inT tDim : Nat} (ht : 0 < tDim) (xs : Fin inX → ops.Form n) (ts :
    Fin inT → (Fin tDim → ops.Form n)) (x : Fin n → Bool) : (fun p => ops.eval (packArgs ht xs ts p) x) = packArgs ht
    (fun i => ops.eval (xs i) x) (fun j k => ops.eval (ts j k) x) := by funext p; dsimp only [packArgs]; split <;> rfl
/-- Two-unit column-major step schedule `(c, L, false), (c, L, true)` over `c ≤ S, L0 ≤ L < L_cut`. -/
def allTypedSteps (S L0 L_cut : Nat) : List (Nat × Nat × Bool) :=
  (List.range (S + 1)).flatMap fun c =>
    (List.range (L_cut - L0)).flatMap fun d => [(c, L0 + d, false), (c, L0 + d, true)]
private theorem mem_allTypedSteps {S L0 L_cut c L : Nat} {b : Bool} : (c, L, b) ∈ allTypedSteps S L0 L_cut ↔ c ≤ S ∧
    L0 ≤ L ∧ L < L_cut := by
  simp only [allTypedSteps, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]; constructor
  · rintro ⟨c', hc', d, hd, h | h⟩ <;> simp only [Prod.mk.injEq] at h <;> omega
  · rintro ⟨hc, hlo, hlt⟩; refine ⟨c, by omega, L - L0, by omega, ?_⟩
    have hL : L0 + (L - L0) = L := by omega
    cases b <;> simp [hL]
private theorem nodup_and_pairwise_allTypedSteps (S L0 L_cut : Nat) : (allTypedSteps S L0 L_cut).Nodup ∧
    (allTypedSteps S L0 L_cut).Pairwise (fun u v => u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2.1 ≤ v.2.1)) := by
  let pair (c d : Nat) := [(c, L0 + d, false), (c, L0 + d, true)]
  have hcol : ∀ c : Nat, ∀ {l : List Nat}, l.Pairwise (· < ·) → (l.flatMap (pair c)).Nodup ∧
      (l.flatMap (pair c)).Pairwise (fun u v => u.1 = c ∧ v.1 = c ∧ u.2.1 ≤ v.2.1) := fun c l hpw => by
    induction l with | nil => simp | cons d rest ih =>
      rw [List.pairwise_cons] at hpw; rcases ih hpw.2 with ⟨ih_nd, ih_pw⟩
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, pair]
      have hnot : ∀ b : Bool, (c, L0 + d, b) ∉ rest.flatMap (pair c) := fun b hm => by
        rcases List.mem_flatMap.mp hm with ⟨d', hd', hmem⟩; have := hpw.1 d' hd'
        simp only [pair, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hp : ∀ v ∈ rest.flatMap (pair c), c = c ∧ v.1 = c ∧ L0 + d ≤ v.2.1 := fun v hv => by
        rcases List.mem_flatMap.mp hv with ⟨d', hd', hmem⟩; have := hpw.1 d' hd'
        simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> exact ⟨rfl, rfl, Nat.add_le_add_left (by omega) L0⟩
      refine ⟨⟨(fun hm => by
        simp only [List.mem_cons, Prod.mk.injEq] at hm; rcases hm with h | hm'
        · exact absurd h.2.2 (by decide)
        · exact absurd hm' (hnot false)), hnot true, ih_nd⟩,
        by rw [List.pairwise_cons, List.pairwise_cons]
           exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ⟨rfl, rfl, Nat.le_refl _⟩) (hp v), hp, ih_pw⟩⟩
  have houter : ∀ {l : List Nat}, l.Pairwise (· < ·) →
      (l.flatMap fun c => (List.range (L_cut - L0)).flatMap (pair c)).Nodup ∧
      (l.flatMap fun c => (List.range (L_cut - L0)).flatMap (pair c)).Pairwise
        (fun u v => u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2.1 ≤ v.2.1)) := fun {l} hpw => by
    induction l with | nil => simp | cons c rest ih =>
      rw [List.pairwise_cons] at hpw; rcases ih hpw.2 with ⟨ih_nd, ih_pw⟩
      rcases hcol c (pairwise_lt_range (L_cut - L0)) with ⟨hc_nd, hc_pw⟩
      have hf : ∀ u ∈ (List.range (L_cut - L0)).flatMap (pair c), u.1 = c := fun u hu => by
        rcases List.mem_flatMap.mp hu with ⟨_, _, hm⟩
        simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> rfl
      have hr : ∀ v ∈ rest.flatMap (fun c' => (List.range (L_cut - L0)).flatMap (pair c')), c < v.1 := fun v hv => by
        simp only [List.mem_flatMap] at hv; rcases hv with ⟨c', hc', _, _, hm'⟩; have := hpw.1 c' hc'
        simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hm'; rcases hm' with rfl | rfl <;> exact this
      rw [List.flatMap_cons]; exact ⟨List.nodup_append.mpr ⟨hc_nd, ih_nd,
          fun u hu v hv h => by subst h; have := hf u hu; have := hr u hv; omega⟩,
        List.pairwise_append.mpr ⟨hc_pw.imp fun h => Or.inr ⟨h.1.trans h.2.1.symm, h.2.2⟩, ih_pw,
          fun u hu v hv => Or.inl (by have := hf u hu; have := hr v hv; omega)⟩⟩
  exact houter (pairwise_lt_range (S + 1))
private def mapTypedLists {α β : Type} (dX : α) (dT : β) {inX inT outX : Nat}
    (fn : (Fin inX → α) → (Fin inT → β) → (Fin outX → α) × β) :
    Nat → (Fin inX → List α) → (Fin inT → List β) → (Fin outX → List α) × List β
  | 0, _, _ => (fun _ => [], [])
  | k + 1, xs, ts => let out := fn (fun i => (xs i).headD dX) (fun j => (ts j).headD dT)
    let rest := mapTypedLists dX dT fn k (fun i => (xs i).tail) (fun j => (ts j).tail)
    (fun r => out.1 r :: rest.1 r, out.2 :: rest.2)
private theorem mapTypedLists_length {α β : Type} (dX : α) (dT : β) {inX inT outX : Nat} (fn : (Fin inX → α) → (Fin
    inT → β) → (Fin outX → α) × β) (k : Nat) (xs : Fin inX → List α) (ts : Fin inT → List β) : (∀ r, ((mapTypedLists
    dX dT fn k xs ts).1 r).length = k) ∧ (mapTypedLists dX dT fn k xs ts).2.length = k := by
  induction k generalizing xs ts with
  | zero => simp [mapTypedLists]
  | succ _ ih => have h := ih (fun i => (xs i).tail) (fun j => (ts j).tail); simp [mapTypedLists, h.1, h.2]
private theorem mem_of_mem_tail {γ : Type} {l : List γ} {a : γ} (ha : a ∈ l.tail) : a ∈ l := by
  cases l with | nil => cases ha | cons _ _ => exact List.mem_cons_of_mem _ ha
private theorem mapTypedLists_mem {α β : Type} (dX : α) (dT : β) {inX inT outX : Nat} (fn : (Fin inX → α) → (Fin inT →
    β) → (Fin outX → α) × β) (P : Fin inX → α → Prop) (Q : Fin inT → β → Prop) (hdX : ∀ i, P i dX) (hdT : ∀ j, Q j dT)
    (k : Nat) (xs : Fin inX → List α) (ts : Fin inT → List β) (hxs : ∀ i, ∀ a ∈ xs i, P i a) (hts : ∀ j, ∀ b ∈ ts j, Q
    j b) : (∀ r, ∀ y ∈ (mapTypedLists dX dT fn k xs ts).1 r, ∃ hx ht, (∀ i, P i (hx i)) ∧ (∀ j, Q j (ht j)) ∧ y = (fn
    hx ht).1 r) ∧ (∀ y ∈ (mapTypedLists dX dT fn k xs ts).2, ∃ hx ht, (∀ i, P i (hx i)) ∧ (∀ j, Q j (ht j)) ∧ y = (fn
    hx ht).2) := by
  induction k generalizing xs ts with
  | zero => simp [mapTypedLists]
  | succ _ ih =>
    have hm : ∀ {γ : Type} (d : γ) (l : List γ) (R : γ → Prop), R d → (∀ a ∈ l, R a) → R (l.headD d) :=
      fun d l R hd hl => by cases l with | nil => exact hd | cons a _ => exact hl a List.mem_cons_self
    have hr := ih (fun i => (xs i).tail) (fun j => (ts j).tail)
      (fun i a ha => hxs i a (mem_of_mem_tail ha)) (fun j b hb => hts j b (mem_of_mem_tail hb))
    refine ⟨fun r y hy => ?_, fun y hy => ?_⟩ <;>
      (simp only [mapTypedLists, List.mem_cons] at hy; rcases hy with rfl | hy')
    · exact ⟨_, _, fun i => hm _ _ _ (hdX i) (hxs i), fun j => hm _ _ _ (hdT j) (hts j), rfl⟩
    · exact hr.1 r y hy'
    · exact ⟨_, _, fun i => hm _ _ _ (hdX i) (hxs i), fun j => hm _ _ _ (hdT j) (hts j), rfl⟩
    · exact hr.2 y hy'
private theorem mapTypedLists_sum {α β : Type} (dX : α) (dT : β) {inX inT outX tPow : Nat} (evX : α → Nat) (evT : β →
    Nat) (Inv : β → Prop) (fn : (Fin inX → α) → (Fin inT → β) → (Fin outX → α) × β) (hInv_d : Inv dT) (hfn : ∀ hx ht,
    (∀ j, Inv (ht j)) → Inv (fn hx ht).2 ∧ finSum (fun r => evX ((fn hx ht).1 r)) + tPow * evT (fn hx ht).2 = finSum
    (fun i => evX (hx i)) + finSum (fun j => evT (ht j))) (k : Nat) (xs : Fin inX → List α) (ts : Fin inT → List β)
    (hts : ∀ j, ∀ b ∈ ts j, Inv b) : (∀ b ∈ (mapTypedLists dX dT fn k xs ts).2, Inv b) ∧ (∀ (_hlx : ∀ i, (xs i).length
    = k) (_hlt : ∀ j, (ts j).length = k), finSum (fun r => listSum ((mapTypedLists dX dT fn k xs ts).1 r) evX) + tPow
    * listSum (mapTypedLists dX dT fn k xs ts).2 evT = finSum (fun i => listSum (xs i) evX) + finSum (fun j => listSum
    (ts j) evT)) := by
  induction k generalizing xs ts with
  | zero => exact ⟨fun _ hm => (by cases hm), fun hlx hlt => by simp [mapTypedLists,
      fun i => List.length_eq_zero_iff.mp (hlx i), fun j => List.length_eq_zero_iff.mp (hlt j), listSum_nil]⟩
  | succ k ih =>
    rcases ih (fun i => (xs i).tail) (fun j => (ts j).tail)
      (fun j b hb => hts j b (mem_of_mem_tail hb)) with ⟨ih_inv, ih_sum⟩
    have hstep := hfn (fun i => (xs i).headD dX) (fun j => (ts j).headD dT) fun j => by
      cases h : ts j with | nil => simp [hInv_d] | cons a _ => simp; exact hts j a (h ▸ List.mem_cons_self)
    refine ⟨fun b hb => by
        simp only [mapTypedLists, List.mem_cons] at hb; rcases hb with rfl | hb'; exact hstep.1; exact ih_inv b hb',
      fun hlx hlt => by
        have heq : ∀ {γ : Type} (d : γ) (ev : γ → Nat) (l : List γ), l.length = k + 1 →
            ev (l.headD d) + listSum l.tail ev = listSum l ev := fun d ev l hl => by
          cases l with | nil => simp at hl | cons _ _ => simp [listSum_cons]
        have := ih_sum (fun i => by simp [hlx i]) (fun j => by simp [hlt j]); simp only [mapTypedLists, listSum_cons]
        rw [finSum_add, finSum_congr (fun i => (heq dX evX (xs i) (hlx i)).symm), finSum_add,
            finSum_congr (fun j => (heq dT evT (ts j) (hlt j)).symm), finSum_add, Nat.mul_add]; omega⟩
private theorem colsWeightedSum_listSum_congr {α : Type} {c1 c2 : Nat → List α} {w : α → Nat} {S : Nat} (h : ∀ c ≤ S,
    listSum (c1 c) w = listSum (c2 c) w) : colsWeightedSum c1 w S = colsWeightedSum c2 w S := by
  induction S with
  | zero => simp [colsWeightedSum, h 0 (Nat.le_refl 0)]
  | succ _ ih => simp only [colsWeightedSum]; rw [ih (fun c hc => h c (Nat.le_succ_of_le hc)), h _ (Nat.le_refl _)]
private theorem listSum_map_fn {α β : Type} (l : List α) (f : α → β) (w : β → Nat) : listSum (l.map f) w = listSum l
    (fun a => w (f a)) := by induction l with | nil => simp [listSum_nil] | cons _ _ ih => simp [listSum_cons, ih]
private theorem colsWeightedSum_col0 {α : Type} (l : List α) (w : α → Nat) (S : Nat) : colsWeightedSum (fun c => if c
    = 0 then l else []) w S = listSum l w := by
  induction S with
  | zero => simp [colsWeightedSum]
  | succ _ ih =>
    simpa only [colsWeightedSum, Nat.succ_ne_zero, ↓reduceIte, listSum_nil, Nat.mul_zero, Nat.add_zero] using ih
/-- One unit (`u0` = `false` or `u1` = `true`) specification of a typed `(X, T)`-wire CSA. -/
structure TypedUnitSpec (ops : FormOps) (tDim : Nat) (htDim : 0 < tDim)
    (tVal : (Fin tDim → Bool) → Nat) (InvT : (Fin tDim → Bool) → Bool) where
  (mult inX inT outX outTCol : Nat) (inXShift : Fin inX → Nat) (inTShift : Fin inT → Nat)
  (outXShift : Fin outX → Int) (outTShift : Int)
  (templateX : Fin outX → ops.Form (inX + inT * tDim)) (templateT : Fin tDim → ops.Form (inX + inT * tDim))
  (occX : Fin outX → Fin (inX + inT * tDim) → Nat) (occT : Fin tDim → Fin (inX + inT * tDim) → Nat)
  (templateX_occ : ∀ r i, ops.occCount (templateX r) i = occX r i)
  (templateT_occ : ∀ k i, ops.occCount (templateT k) i = occT k i)
  (template_eval : ∀ (xs : Fin inX → Bool) (ts : Fin inT → (Fin tDim → Bool)), (∀ j, InvT (ts j) = true) →
    let env := packArgs htDim xs ts; InvT (fun k => ops.eval (templateT k) env) = true ∧
    finSum (fun r => (ops.eval (templateX r) env).toNat) + 2 ^ outTCol * tVal (fun k => ops.eval (templateT k) env) =
      finSum (fun i => (xs i).toNat) + finSum (fun j => tVal (ts j)))
/-- Full column-major schedule specification for a two-unit typed `(X, T)`-wire CSA (`Eq. (2)`, `SFA_5`, `SFA_7`). -/
structure TypedCSA where
  ops : FormOps
  (tDim tOutLen tOutScale : Nat) (htDim : 0 < tDim) (htOutScale : 1 ≤ tOutScale)
  (tWeight : Fin tDim → Rat) (htWeight_nn : ∀ k, 0 ≤ tWeight k) (tVal : (Fin tDim → Bool) → Nat)
  (InvT : (Fin tDim → Bool) → Bool) (htPadInv : InvT (fun _ => false) = true) (htPadZero : tVal (fun _ => false) = 0)
  (tDecode : Fin tOutLen → ops.Form tDim)
  (tDecode_eval : ∀ ts : Fin tDim → Bool, InvT ts = true →
    finSum (fun m : Fin tOutLen => (ops.eval (tDecode m) ts).toNat) = tVal ts)
  (tDecode_leaf : ∀ m : Fin tOutLen,
    listRatSum ((List.finRange tDim).map fun k => (ops.occCount (tDecode m) k : Rat) * tWeight k) ≤ (tOutScale : Rat))
  (L0 wInit maxOutShift topExp unitMax qNum qDen lamNum lamDen MCut C2 : Nat) (hwInit_le_L0 : wInit ≤ L0)
  (unit : Bool → TypedUnitSpec ops tDim htDim tVal InvT) (hqDen : 0 < qDen) (hq_ge : qDen ≤ qNum)
  (hq_le2 : qNum ≤ 2 * qDen) (hlamDen : 0 < lamDen) (hlam_lt : lamDen < lamNum) (hlam_le2 : lamNum ≤ 2 * lamDen)
  (hMCut : 0 < MCut) (hMCut_lt_C2 : MCut < C2)
  (hMCut_topExp : (MCut : Rat) * ((lamNum : Rat) / (lamDen : Rat)) ^ topExp ≤ ((C2 - 1 : Nat) : Rat))
  (hunitMax : (MCut : Rat) * ((lamNum : Rat) / (lamDen : Rat)) ^ (L0 + maxOutShift) ≤ (unitMax : Rat))
  (hqPow_init : (1 : Rat) ≤ ((qNum : Rat) / (qDen : Rat)) ^ wInit)
  (hC2_drain : (1 : Rat) ≤ (C2 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0)
  (hinX_le : ∀ b i, (unit b).inXShift i ≤ L0) (hinT_le : ∀ b j, (unit b).inTShift j ≤ L0)
  (houtX_bounds : ∀ b r, (0 : Int) ≤ (L0 : Int) + (unit b).outXShift r ∧ (unit b).outXShift r ≤ (maxOutShift : Int))
  (houtT_bounds : ∀ b, (0 : Int) ≤ (L0 : Int) + (unit b).outTShift ∧ (unit b).outTShift ≤ (maxOutShift : Int))
  (houtTCol_le : ∀ b, (unit b).outTCol ≤ 1)
  (htopoX : ∀ bv bu (r : Fin (unit bv).outX) (i : Fin (unit bu).inX),
    (0 : Int) < (unit bv).outXShift r + ((unit bu).inXShift i : Int))
  (htopoT : ∀ bv bu (j : Fin (unit bu).inT),
    0 < (unit bv).outTCol ∨ (0 : Int) < (unit bv).outTShift + ((unit bu).inTShift j : Int))
  (hinitNoProdX : ∀ b (r : Fin (unit b).outX), (wInit : Int) < (L0 : Int) + (unit b).outXShift r)
  (hinitDrainX : ∀ n G0 : Nat, 1 ≤ n → (n : Rat) ≤ (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0 →
    n ≤ finSum (fun i : Fin (unit false).inX =>
        if wInit + (unit false).inXShift i = L0 then gateCount (unit false).mult G0 lamNum lamDen L0 else 0) +
      finSum (fun i : Fin (unit true).inX =>
        if wInit + (unit true).inXShift i = L0 then gateCount (unit true).mult G0 lamNum lamDen L0 else 0))
  (hrowX : ∀ b r L, L0 ≤ L → let u := unit b; listRatSum ((List.finRange (u.inX + u.inT * tDim)).map fun p =>
    (u.occX r p : Rat) * argWt htDim tWeight p * ((qNum : Rat) / (qDen : Rat)) ^ (L - argShift u.inXShift u.inTShift p))
    ≤ ((qNum : Rat) / (qDen : Rat)) ^ ((L : Int) + u.outXShift r).toNat)
  (hrowT : ∀ b k L, L0 ≤ L → let u := unit b; listRatSum ((List.finRange (u.inX + u.inT * tDim)).map fun p =>
    (u.occT k p : Rat) * argWt htDim tWeight p * ((qNum : Rat) / (qDen : Rat)) ^ (L - argShift u.inXShift u.inTShift p))
    ≤ tWeight k * ((qNum : Rat) / (qDen : Rat)) ^ ((L : Int) + u.outTShift).toNat)
  (hconsX : ∀ G0 W L_cut : Nat, 0 < G0 → (MCut : Rat) < (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ W →
    W < L_cut - L0 → W ≠ wInit →
    finSum (fun r : Fin (unit false).outX => if (L0 : Int) ≤ (W : Int) - (unit false).outXShift r then
      gateCount (unit false).mult G0 lamNum lamDen ((W : Int) - (unit false).outXShift r).toNat else 0) +
    finSum (fun r : Fin (unit true).outX => if (L0 : Int) ≤ (W : Int) - (unit true).outXShift r then
      gateCount (unit true).mult G0 lamNum lamDen ((W : Int) - (unit true).outXShift r).toNat else 0) ≤
    finSum (fun i : Fin (unit false).inX => if L0 ≤ W + (unit false).inXShift i then
      gateCount (unit false).mult G0 lamNum lamDen (W + (unit false).inXShift i) else 0) +
    finSum (fun i : Fin (unit true).inX => if L0 ≤ W + (unit true).inXShift i then
      gateCount (unit true).mult G0 lamNum lamDen (W + (unit true).inXShift i) else 0))
  (hconsT : ∀ G0 W L_cut : Nat, 0 < G0 → (MCut : Rat) < (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ W →
    W < L_cut - L0 →
    (if (L0 : Int) ≤ (W : Int) - (unit false).outTShift then
      gateCount (unit false).mult G0 lamNum lamDen ((W : Int) - (unit false).outTShift).toNat else 0) +
    (if (L0 : Int) ≤ (W : Int) - (unit true).outTShift then
      gateCount (unit true).mult G0 lamNum lamDen ((W : Int) - (unit true).outTShift).toNat else 0) ≤
    finSum (fun j : Fin (unit false).inT => if L0 ≤ W + (unit false).inTShift j then
      gateCount (unit false).mult G0 lamNum lamDen (W + (unit false).inTShift j) else 0) +
    finSum (fun j : Fin (unit true).inT => if L0 ≤ W + (unit true).inTShift j then
      gateCount (unit true).mult G0 lamNum lamDen (W + (unit true).inTShift j) else 0))
/-- Maximum surviving single-column wire count `(X + T)` after `L_cut` for a `TypedCSA`. -/
def TypedCSA.colMax (csa : TypedCSA) : Nat :=
  (csa.L0 + csa.maxOutShift) * ((csa.unit false).outX * (csa.unit false).mult +
    (csa.unit true).outX * (csa.unit true).mult + csa.tOutLen * ((csa.unit false).mult + (csa.unit true).mult)) *
    csa.unitMax
/-- Execute a single step `u = (c, L, b)` on a `(X, T)` `PoolMap` pair. -/
def typedUnitStep (csa : TypedCSA) {n : Nat} (G0 : Nat) (p : PoolMap (csa.ops.Form n) × PoolMap (Fin csa.tDim →
    csa.ops.Form n)) (u : Nat × Nat × Bool) : PoolMap (csa.ops.Form n) × PoolMap (Fin csa.tDim → csa.ops.Form n) :=
  let spec := csa.unit u.2.2; let count := gateCount spec.mult G0 csa.lamNum csa.lamDen u.2.1
  let dT : Fin csa.tDim → csa.ops.Form n := fun _ => csa.ops.constFalse
  let popX := popFin csa.ops.constFalse p.1 spec.inX (fun i => (u.1, u.2.1 - spec.inXShift i, count))
  let popT := popFin dT p.2 spec.inT (fun j => (u.1, u.2.1 - spec.inTShift j, count))
  let outs := mapTypedLists csa.ops.constFalse dT (fun xs ts => let args := packArgs csa.htDim xs ts
    (fun r => csa.ops.subst (spec.templateX r) args, fun k => csa.ops.subst (spec.templateT k) args))
    count popX.2 popT.2
  (pushFin popX.1 spec.outX (fun r => (u.1, ((u.2.1 : Int) + spec.outXShift r).toNat)) outs.1,
   pushFin popT.1 1 (fun _ => (u.1 + spec.outTCol, ((u.2.1 : Int) + spec.outTShift).toNat)) (fun _ => outs.2))
/-- Run the complete column-major `(X, T)` `WirePool` schedule over `c ≤ S` and `L0 ≤ L < L_cut`. -/
def typedRunPool (csa : TypedCSA) {n : Nat} (G0 S L_cut : Nat) (init : PoolMap (csa.ops.Form n) × PoolMap (Fin
    csa.tDim → csa.ops.Form n)) : PoolMap (csa.ops.Form n) × PoolMap (Fin csa.tDim → csa.ops.Form n) :=
  (allTypedSteps S csa.L0 L_cut).foldl (typedUnitStep csa G0) init
private theorem typedUnitStep_sum (csa : TypedCSA) {n : Nat} (G0 S L_cut W_top : Nat) (p : PoolMap (csa.ops.Form n) ×
    PoolMap (Fin csa.tDim → csa.ops.Form n)) (u : Nat × Nat × Bool) (hu1 : u.1 ≤ S) (hu2 : csa.L0 ≤ u.2.1) (hu3 :
    u.2.1 < L_cut) (hW : L_cut + csa.maxOutShift ≤ W_top) (x : Fin n → Bool) (hInv : ∀ c w, ∀ ts ∈ p.2 c w, csa.InvT
    (fun k => csa.ops.eval (ts k) x) = true) : (∀ c w, ∀ ts ∈ (typedUnitStep csa G0 p u).2 c w, csa.InvT (fun k =>
    csa.ops.eval (ts k) x) = true) ∧ (colsWeightedSum (flattenPool (typedUnitStep csa G0 p u).1 W_top) (fun f =>
    (csa.ops.eval f x).toNat) (S + 1) + colsWeightedSum (flattenPool (typedUnitStep csa G0 p u).2 W_top) (fun ts =>
    csa.tVal (fun k => csa.ops.eval (ts k) x)) (S + 1) = colsWeightedSum (flattenPool p.1 W_top) (fun f =>
    (csa.ops.eval f x).toNat) (S + 1) + colsWeightedSum (flattenPool p.2 W_top) (fun ts => csa.tVal (fun k =>
    csa.ops.eval (ts k) x)) (S + 1)) := by
  let spec := csa.unit u.2.2; let count := gateCount spec.mult G0 csa.lamNum csa.lamDen u.2.1
  let dT : Fin csa.tDim → csa.ops.Form n := fun _ => csa.ops.constFalse
  let inXC := fun i : Fin spec.inX => (u.1, u.2.1 - spec.inXShift i, count)
  let inTC := fun j : Fin spec.inT => (u.1, u.2.1 - spec.inTShift j, count)
  let popX := popFin csa.ops.constFalse p.1 spec.inX inXC; let popT := popFin dT p.2 spec.inT inTC
  let fn := fun (xs : Fin spec.inX → csa.ops.Form n) (ts : Fin spec.inT → (Fin csa.tDim → csa.ops.Form n)) =>
    let args := packArgs csa.htDim xs ts
    (fun r => csa.ops.subst (spec.templateX r) args, fun k => csa.ops.subst (spec.templateT k) args)
  let outs := mapTypedLists csa.ops.constFalse dT fn count popX.2 popT.2
  let outXC := fun r : Fin spec.outX => (u.1, ((u.2.1 : Int) + spec.outXShift r).toNat)
  let outTC := fun _ : Fin 1 => (u.1 + spec.outTCol, ((u.2.1 : Int) + spec.outTShift).toNat)
  let evX := fun f => (csa.ops.eval f x).toNat
  let evT := fun ts : Fin csa.tDim → csa.ops.Form n => csa.tVal (fun k => csa.ops.eval (ts k) x)
  let Inv : (Fin csa.tDim → csa.ops.Form n) → Prop := fun ts => csa.InvT (fun k => csa.ops.eval (ts k) x) = true
  have hInv_d : Inv dT := by dsimp only [Inv, dT]; simp only [csa.ops.eval_constFalse]; exact csa.htPadInv
  let popT_all := popFin_leaf_ok dT p.2 spec.inT inTC (fun _ _ ts => Inv ts) (fun _ _ => hInv_d) hInv
  have hfn : ∀ hx ht, (∀ j, Inv (ht j)) → Inv (fn hx ht).2 ∧
      finSum (fun r => evX ((fn hx ht).1 r)) + 2 ^ spec.outTCol * evT (fn hx ht).2 =
        finSum (fun i => evX (hx i)) + finSum (fun j => evT (ht j)) := fun hx ht htj => by
    have hs := spec.template_eval (fun i => csa.ops.eval (hx i) x) (fun j k => csa.ops.eval (ht j k) x) htj
    have hsub : ∀ (φ : csa.ops.Form (spec.inX + spec.inT * csa.tDim)),
        csa.ops.eval (csa.ops.subst φ (packArgs csa.htDim hx ht)) x =
        csa.ops.eval φ (packArgs csa.htDim (fun i => csa.ops.eval (hx i) x) (fun j k => csa.ops.eval (ht j k) x)) :=
      fun φ => by rw [csa.ops.eval_subst, eval_packArgs]
    dsimp only [fn, Inv, evX, evT]; simp only [hsub]; exact hs
  have hmap := mapTypedLists_sum csa.ops.constFalse dT evX evT Inv fn hInv_d hfn count popX.2 popT.2 popT_all.2
  have hpx := colsWeightedSum_popFin csa.ops.constFalse p.1 spec.inX (S + 1) W_top inXC
    (fun _ => by dsimp only [inXC]; omega) (fun i => by have := csa.hinX_le u.2.2 i; dsimp only [inXC, spec]; omega)
    evX (by dsimp only [evX]; rw [csa.ops.eval_constFalse]; rfl)
  have hpt := colsWeightedSum_popFin dT p.2 spec.inT (S + 1) W_top inTC
    (fun _ => by dsimp only [inTC]; omega) (fun j => by have := csa.hinT_le u.2.2 j; dsimp only [inTC, spec]; omega)
    evT (by dsimp only [evT, dT]; simp only [csa.ops.eval_constFalse]; exact csa.htPadZero)
  have hpux := colsWeightedSum_pushFin popX.1 spec.outX (S + 1) W_top outXC outs.1
    (fun _ => by dsimp only [outXC]; omega)
    (fun r => by have := csa.houtX_bounds u.2.2 r; dsimp only [outXC, spec]; omega) evX
  have hput := colsWeightedSum_pushFin popT.1 1 (S + 1) W_top outTC (fun _ => outs.2)
    (fun _ => by have := csa.houtTCol_le u.2.2; dsimp only [outTC, spec]; omega)
    (fun _ => by have := csa.houtT_bounds u.2.2; dsimp only [outTC, spec]; omega) evT
  refine ⟨pushFin_leaf_ok popT.1 1 outTC (fun _ => outs.2) (fun _ _ ts => Inv ts) popT_all.1 (fun _ => hmap.1), by
    dsimp only [typedUnitStep]
    rw [hpux, hput, finSum_fin1]
    dsimp only [outXC, outTC]
    rw [Nat.pow_add, Nat.mul_assoc, finSum_mul_left, ← hpx, ← hpt]
    dsimp only [inXC, inTC]
    rw [finSum_mul_left, finSum_mul_left, Nat.add_add_add_comm,
      show 2 ^ u.1 * finSum (fun r => listSum (outs.1 r) evX) +
        2 ^ u.1 * (2 ^ spec.outTCol * listSum outs.2 evT) = 2 ^ u.1 * finSum (fun i => listSum (popX.2 i) evX) +
        2 ^ u.1 * finSum (fun j => listSum (popT.2 j) evT) from by
          rw [← Nat.mul_add, ← Nat.mul_add,
            hmap.2 (fun i => popFin_length _ p.1 spec.inX inXC i) (fun j => popFin_length dT p.2 spec.inT inTC j)]]
    exact (Nat.add_add_add_comm _ _ _ _).symm⟩
private theorem typedUnitStep_leaf (csa : TypedCSA) {n B_init : Nat} (G0 : Nat) (p : PoolMap (csa.ops.Form n) ×
    PoolMap (Fin csa.tDim → csa.ops.Form n)) (u : Nat × Nat × Bool) (hL0 : csa.L0 ≤ u.2.1) (hB : 0 ≤ (B_init : Rat))
    (hpX : ∀ c w, ∀ f ∈ p.1 c w, (csa.ops.leafSize f : Rat) ≤ (B_init : Rat) * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^
    w) (hpT : ∀ c w, ∀ ts ∈ p.2 c w, ∀ k : Fin csa.tDim, (csa.ops.leafSize (ts k) : Rat) ≤ (B_init : Rat) *
    csa.tWeight k * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w) : (∀ c w, ∀ f ∈ (typedUnitStep csa G0 p u).1 c w,
    (csa.ops.leafSize f : Rat) ≤ (B_init : Rat) * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w) ∧ (∀ c w, ∀ ts ∈
    (typedUnitStep csa G0 p u).2 c w, ∀ k : Fin csa.tDim, (csa.ops.leafSize (ts k) : Rat) ≤ (B_init : Rat) *
    csa.tWeight k * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w) := by
  let spec := csa.unit u.2.2; let count := gateCount spec.mult G0 csa.lamNum csa.lamDen u.2.1
  let q := (csa.qNum : Rat) / (csa.qDen : Rat)
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le csa.qNum)) (rat_natCast_lt_natCast.mpr csa.hqDen)
  let dT : Fin csa.tDim → csa.ops.Form n := fun _ => csa.ops.constFalse
  let PX : Nat → Nat → csa.ops.Form n → Prop := fun _ w f => (csa.ops.leafSize f : Rat) ≤ (B_init : Rat) * q ^ w
  let PT : Nat → Nat → (Fin csa.tDim → csa.ops.Form n) → Prop :=
    fun _ w ts => ∀ k, (csa.ops.leafSize (ts k) : Rat) ≤ (B_init : Rat) * csa.tWeight k * q ^ w
  have hdX : ∀ c w, PX c w csa.ops.constFalse := fun _ _ => by
    dsimp only [PX]; rw [csa.ops.leafSize_constFalse]; exact Rat.mul_nonneg hB (Rat.pow_nonneg hq0)
  have hdT : ∀ c w, PT c w dT := fun _ _ k => by
    dsimp only [dT]; rw [csa.ops.leafSize_constFalse]
    exact Rat.mul_nonneg (Rat.mul_nonneg hB (csa.htWeight_nn k)) (Rat.pow_nonneg hq0)
  let inXC := fun i : Fin spec.inX => (u.1, u.2.1 - spec.inXShift i, count)
  let inTC := fun j : Fin spec.inT => (u.1, u.2.1 - spec.inTShift j, count)
  let popX := popFin csa.ops.constFalse p.1 spec.inX inXC; let popT := popFin dT p.2 spec.inT inTC
  have hpopX := popFin_leaf_ok csa.ops.constFalse p.1 spec.inX inXC PX hdX hpX
  have hpopT := popFin_leaf_ok dT p.2 spec.inT inTC PT hdT hpT
  let fn := fun (xs : Fin spec.inX → csa.ops.Form n) (ts : Fin spec.inT → (Fin csa.tDim → csa.ops.Form n)) =>
    let args := packArgs csa.htDim xs ts
    (fun r => csa.ops.subst (spec.templateX r) args, fun k => csa.ops.subst (spec.templateT k) args)
  have hmem := mapTypedLists_mem csa.ops.constFalse dT fn (fun i f => PX (inXC i).1 (inXC i).2.1 f)
    (fun j ts => PT (inTC j).1 (inTC j).2.1 ts) (fun i => hdX (inXC i).1 (inXC i).2.1)
    (fun j => hdT (inTC j).1 (inTC j).2.1) count _ _ hpopX.2 hpopT.2
  have hsub_gen : ∀ (tmpl : csa.ops.Form (spec.inX + spec.inT * csa.tDim))
      (occ : Fin (spec.inX + spec.inT * csa.tDim) → Nat), (∀ p, csa.ops.occCount tmpl p = occ p) →
      ∀ hx ht, (∀ i, PX (inXC i).1 (inXC i).2.1 (hx i)) → (∀ j, PT (inTC j).1 (inTC j).2.1 (ht j)) →
        (csa.ops.leafSize (csa.ops.subst tmpl (packArgs csa.htDim hx ht)) : Rat) ≤
          (B_init : Rat) * listRatSum ((List.finRange (spec.inX + spec.inT * csa.tDim)).map fun p =>
            (occ p : Rat) * argWt csa.htDim csa.tWeight p * q ^ (u.2.1 - argShift spec.inXShift spec.inTShift p)) :=
    fun tmpl occ hocc hx ht hpx hpt => by
      let w := fun p : Fin (spec.inX + spec.inT * csa.tDim) =>
        argWt csa.htDim csa.tWeight p * q ^ (u.2.1 - argShift spec.inXShift spec.inTShift p)
      refine Rat.le_trans (subst_leaf_rat_le csa.ops tmpl _ occ hocc (B_init : Rat) w fun p => by
          dsimp only [packArgs, w, argWt, argShift]; by_cases hp : p.val < spec.inX
          · simp only [hp, ↓reduceDIte, Rat.one_mul]; exact hpx ⟨p.val, hp⟩
          · simp only [hp, ↓reduceDIte]; rw [← Rat.mul_assoc]
            exact hpt ⟨(p.val - spec.inX) / csa.tDim, div_lt_of_lt_mul_right (by omega)⟩
              ⟨(p.val - spec.inX) % csa.tDim, Nat.mod_lt _ csa.htDim⟩)
        (rat_le_of_eq (congrArg ((B_init : Rat) * listRatSum ·)
          (List.map_congr_left fun p _ => (Rat.mul_assoc _ _ _).symm)))
  let outs := mapTypedLists csa.ops.constFalse dT fn count popX.2 popT.2
  dsimp only [typedUnitStep]
  refine ⟨pushFin_leaf_ok popX.1 spec.outX (fun r => (u.1, ((u.2.1 : Int) + spec.outXShift r).toNat))
      outs.1 PX hpopX.1 (fun r y hy => by
        rcases hmem.1 r y hy with ⟨hx, ht, hpx, hpt, rfl⟩
        exact Rat.le_trans (hsub_gen (spec.templateX r) (spec.occX r) (spec.templateX_occ r) hx ht hpx hpt)
          (Rat.mul_le_mul_of_nonneg_left (csa.hrowX u.2.2 r u.2.1 hL0) hB)),
    pushFin_leaf_ok popT.1 1 (fun _ => (u.1 + spec.outTCol, ((u.2.1 : Int) + spec.outTShift).toNat))
      (fun _ => outs.2) PT hpopT.1 (fun _ ts hts k => by
        rcases hmem.2 ts hts with ⟨hx, ht, hpx, hpt, rfl⟩
        dsimp only [PT]
        rw [Rat.mul_assoc]
        exact Rat.le_trans (hsub_gen (spec.templateT k) (spec.occT k) (spec.templateT_occ k) hx ht hpx hpt)
          (Rat.mul_le_mul_of_nonneg_left (csa.hrowT u.2.2 k u.2.1 hL0) hB))⟩
private def poX (csa : TypedCSA) (G0 c_b w_b : Nat) (u : Nat × Nat × Bool) : Nat := let s := csa.unit u.2.2
  finSum fun i : Fin s.inX =>
    if u.1 = c_b ∧ u.2.1 - s.inXShift i = w_b then gateCount s.mult G0 csa.lamNum csa.lamDen u.2.1 else 0
private def puX (csa : TypedCSA) (G0 c_b w_b : Nat) (u : Nat × Nat × Bool) : Nat := let s := csa.unit u.2.2
  finSum fun r : Fin s.outX => if u.1 = c_b ∧ ((u.2.1 : Int) + s.outXShift r).toNat = w_b then
    gateCount s.mult G0 csa.lamNum csa.lamDen u.2.1 else 0
private def poT (csa : TypedCSA) (G0 c_b w_b : Nat) (u : Nat × Nat × Bool) : Nat := let s := csa.unit u.2.2
  finSum fun j : Fin s.inT =>
    if u.1 = c_b ∧ u.2.1 - s.inTShift j = w_b then gateCount s.mult G0 csa.lamNum csa.lamDen u.2.1 else 0
private def puT (csa : TypedCSA) (G0 c_b w_b : Nat) (u : Nat × Nat × Bool) : Nat := let s := csa.unit u.2.2
  if u.1 + s.outTCol = c_b ∧ ((u.2.1 : Int) + s.outTShift).toNat = w_b then
    gateCount s.mult G0 csa.lamNum csa.lamDen u.2.1 else 0
private theorem typedUnitStep_bucket_len (csa : TypedCSA) {n : Nat} (G0 : Nat) (p : PoolMap (csa.ops.Form n) × PoolMap
    (Fin csa.tDim → csa.ops.Form n)) (u : Nat × Nat × Bool) (c_b w_b : Nat) : ((typedUnitStep csa G0 p u).1 c_b
    w_b).length = ((p.1 c_b w_b).length - poX csa G0 c_b w_b u) + puX csa G0 c_b w_b u ∧ ((typedUnitStep csa G0 p u).2
    c_b w_b).length = ((p.2 c_b w_b).length - poT csa G0 c_b w_b u) + puT csa G0 c_b w_b u := by
  dsimp only [typedUnitStep, poX, puX, poT, puT]; constructor
  · rw [pushFin_bucket_len, popFin_bucket_len]; congr 2; funext r; dsimp only
    split; rw [(mapTypedLists_length _ _ _ _ _ _).1 r]; rfl
  · rw [pushFin_bucket_len, popFin_bucket_len, finSum_fin1]; congr 1; dsimp only
    split; rw [(mapTypedLists_length _ _ _ _ _ _).2]; rfl
private theorem listSum_split_bool (steps : List (Nat × Nat × Bool)) (f : Nat × Nat × Bool → Nat) : listSum steps f =
    listSum steps (fun u => if u.2.2 = false then f (u.1, u.2.1, false) else 0) + listSum steps (fun u => if u.2.2 =
    true then f (u.1, u.2.1, true) else 0) := by
  induction steps with | nil => simp [listSum_nil] | cons u _ ih =>
    simp only [listSum_cons]; cases hb : u.2.2
    · rw [show (u.1, u.2.1, false) = u from Prod.ext rfl (Prod.ext rfl hb.symm)]; simp; omega
    · rw [show (u.1, u.2.1, true) = u from Prod.ext rfl (Prod.ext rfl hb.symm)]; simp; omega
private theorem sum_typed_fin {S L0 L_cut : Nat} (hnd : (allTypedSteps S L0 L_cut).Nodup) (b : Bool) {m : Nat} (P :
    Nat × Nat × Bool → Fin m → Prop) [∀ u i, Decidable (P u i)] (coord : Fin m → Nat × Nat) (hcond : Fin m → Prop) [∀
    i, Decidable (hcond i)] (heqv : ∀ u ∈ allTypedSteps S L0 L_cut, ∀ i, (u.2.2 = b ∧ P u i) ↔ (u = ((coord i).1,
    (coord i).2, b) ∧ hcond i)) (term : Nat → Nat) : listSum (allTypedSteps S L0 L_cut) (fun u => if u.2.2 = b then
    finSum (fun i : Fin m => if P u i then term u.2.1 else 0) else 0) = finSum (fun i : Fin m => if hcond i ∧ (coord
    i).1 ≤ S ∧ L0 ≤ (coord i).2 ∧ (coord i).2 < L_cut then term (coord i).2 else 0) := by
  simpa only [decide_eq_true_eq, mem_allTypedSteps] using listSum_steps_fin (allTypedSteps S L0 L_cut) hnd P
    (fun u => decide (u.2.2 = b)) (fun i => ((coord i).1, (coord i).2, b)) hcond
    (fun u hu i => by simpa [decide_eq_true_eq] using heqv u hu i) (fun u => term u.2.1)
private theorem out_shift_eqv {c_b w_b colOff : Nat} {sh : Int} {uc uL : Nat} {ub b : Bool} (hnn : (0 : Int) ≤ (uL :
    Int) + sh) : (ub = b ∧ uc + colOff = c_b ∧ ((uL : Int) + sh).toNat = w_b) ↔ ((uc, uL, ub) = (c_b - colOff, ((w_b :
    Int) - sh).toNat, b) ∧ (colOff ≤ c_b ∧ (0 : Int) ≤ (w_b : Int) - sh)) := by
  constructor <;> rintro ⟨h1, h2⟩
  · have heq : (uL : Int) + sh = (w_b : Int) := by rw [← Int.toNat_of_nonneg hnn, h2.2]
    have hnn2 : (0 : Int) ≤ (w_b : Int) - sh := by omega
    exact ⟨Prod.ext (by omega) (Prod.ext (Int.ofNat.inj (by
      change (uL : Int) = (((w_b : Int) - sh).toNat : Int)
      rw [Int.toNat_of_nonneg hnn2]; omega)) h1), ⟨by omega, hnn2⟩⟩
  · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, by omega, by rw [Int.toNat_of_nonneg h2.2]; simp [Int.toNat_natCast]⟩
private theorem in_shift_eqv {c_b w_b sh uc uL : Nat} {ub b : Bool} (hle : sh ≤ uL) : (ub = b ∧ uc = c_b ∧ uL - sh =
    w_b) ↔ ((uc, uL, ub) = (c_b, w_b + sh, b) ∧ True) := by
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨Prod.ext h2.1 (Prod.ext (by rw [← h2.2, Nat.sub_add_cancel hle]) h1), trivial⟩
  · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
private def trOutX (csa : TypedCSA) (G0 S L_cut c_b w_b : Nat) (b : Bool) (r : Fin (csa.unit b).outX) : Nat :=
  let w := ((w_b : Int) - (csa.unit b).outXShift r).toNat
  if (0 : Int) ≤ (w_b : Int) - (csa.unit b).outXShift r ∧ c_b ≤ S ∧ csa.L0 ≤ w ∧ w < L_cut then
    gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen w else 0
private def trInX (csa : TypedCSA) (G0 S L_cut c_b w_b : Nat) (b : Bool) (i : Fin (csa.unit b).inX) : Nat :=
  if True ∧ c_b ≤ S ∧ csa.L0 ≤ w_b + (csa.unit b).inXShift i ∧ w_b + (csa.unit b).inXShift i < L_cut then
    gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen (w_b + (csa.unit b).inXShift i) else 0
private def trOutT (csa : TypedCSA) (G0 S L_cut c_b w_b : Nat) (b : Bool) (_ : Fin 1) : Nat :=
  let w := ((w_b : Int) - (csa.unit b).outTShift).toNat
  if ((csa.unit b).outTCol ≤ c_b ∧ (0 : Int) ≤ (w_b : Int) - (csa.unit b).outTShift) ∧
      c_b - (csa.unit b).outTCol ≤ S ∧ csa.L0 ≤ w ∧ w < L_cut then
    gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen w else 0
private def trInT (csa : TypedCSA) (G0 S L_cut c_b w_b : Nat) (b : Bool) (j : Fin (csa.unit b).inT) : Nat :=
  if True ∧ c_b ≤ S ∧ csa.L0 ≤ w_b + (csa.unit b).inTShift j ∧ w_b + (csa.unit b).inTShift j < L_cut then
    gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen (w_b + (csa.unit b).inTShift j) else 0
private theorem typedRunPool_bucket_len (csa : TypedCSA) {n : Nat} (G0 S L_cut : Nat) (init : PoolMap (csa.ops.Form n)
    × PoolMap (Fin csa.tDim → csa.ops.Form n)) (c_b w_b : Nat) : ((typedRunPool csa G0 S L_cut init).1 c_b w_b).length
    = ((init.1 c_b w_b).length + (finSum (trOutX csa G0 S L_cut c_b w_b false) + finSum (trOutX csa G0 S L_cut c_b w_b
    true))) - (finSum (trInX csa G0 S L_cut c_b w_b false) + finSum (trInX csa G0 S L_cut c_b w_b true)) ∧
    ((typedRunPool csa G0 S L_cut init).2 c_b w_b).length = ((init.2 c_b w_b).length + (finSum (trOutT csa G0 S L_cut
    c_b w_b false) + finSum (trOutT csa G0 S L_cut c_b w_b true))) - (finSum (trInT csa G0 S L_cut c_b w_b false) +
    finSum (trInT csa G0 S L_cut c_b w_b true)) := by
  let steps := allTypedSteps S csa.L0 L_cut; rcases nodup_and_pairwise_allTypedSteps S csa.L0 L_cut with ⟨hnd, hpw⟩
  have hx_rev : ∀ u ∈ steps, ∀ v ∈ steps, 0 < poX csa G0 c_b w_b u → 0 < puX csa G0 c_b w_b v →
      ¬ (u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2.1 ≤ v.2.1)) := fun ⟨uc, uL, ub⟩ hu ⟨vc, vL, vb⟩ hv hpo hpu => by
    rcases mem_allTypedSteps.mp hu with ⟨_, hu_lo, _⟩; rcases mem_allTypedSteps.mp hv with ⟨_, hv_lo, _⟩
    dsimp only [poX] at hpo; dsimp only [puX] at hpu
    rcases finSum_nonzero _ hpo with ⟨i, hi⟩; rcases finSum_nonzero _ hpu with ⟨r, hr⟩
    have huc : uc = c_b ∧ uL - (csa.unit ub).inXShift i = w_b :=
      Classical.byContradiction fun h => by simp only [eq_false h, ↓reduceIte] at hi; omega
    have hvc : vc = c_b ∧ ((vL : Int) + (csa.unit vb).outXShift r).toNat = w_b :=
      Classical.byContradiction fun h => by simp only [eq_false h, ↓reduceIte] at hr; omega
    have hnn : (0 : Int) ≤ (vL : Int) + (csa.unit vb).outXShift r := by
      have := (csa.houtX_bounds vb r).1; omega
    have : (vL : Int) + (csa.unit vb).outXShift r = (w_b : Int) := by
      rw [← Int.toNat_of_nonneg hnn, hvc.2]
    have := Nat.le_trans (csa.hinX_le ub i) hu_lo; have := csa.htopoX vb ub r i; dsimp only; omega
  have ht_rev : ∀ u ∈ steps, ∀ v ∈ steps, 0 < poT csa G0 c_b w_b u → 0 < puT csa G0 c_b w_b v →
      ¬ (u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2.1 ≤ v.2.1)) := fun ⟨uc, uL, ub⟩ hu ⟨vc, vL, vb⟩ hv hpo hpu => by
    rcases mem_allTypedSteps.mp hu with ⟨_, hu_lo, _⟩; rcases mem_allTypedSteps.mp hv with ⟨_, hv_lo, _⟩
    dsimp only [poT] at hpo; dsimp only [puT] at hpu; rcases finSum_nonzero _ hpo with ⟨j, hj⟩
    have huc : uc = c_b ∧ uL - (csa.unit ub).inTShift j = w_b :=
      Classical.byContradiction fun h => by simp only [eq_false h, ↓reduceIte] at hj; omega
    have hvc : vc + (csa.unit vb).outTCol = c_b ∧ ((vL : Int) + (csa.unit vb).outTShift).toNat = w_b :=
      Classical.byContradiction fun h => by simp only [eq_false h, ↓reduceIte] at hpu; omega
    have hnn : (0 : Int) ≤ (vL : Int) + (csa.unit vb).outTShift := by
      have := (csa.houtT_bounds vb).1; omega
    have : (vL : Int) + (csa.unit vb).outTShift = (w_b : Int) := by
      rw [← Int.toNat_of_nonneg hnn, hvc.2]
    have := Nat.le_trans (csa.hinT_le ub j) hu_lo; have := csa.htopoT vb ub j; dsimp only; omega
  let R : (Nat × Nat × Bool) → (Nat × Nat × Bool) → Prop := fun u v => u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2.1 ≤ v.2.1)
  have hx_pu := fun b : Bool => sum_typed_fin hnd b
    (fun u r => u.1 = c_b ∧ ((u.2.1 : Int) + (csa.unit b).outXShift r).toNat = w_b)
    (fun r => (c_b, ((w_b : Int) - (csa.unit b).outXShift r).toNat))
    (fun r => (0 : Int) ≤ (w_b : Int) - (csa.unit b).outXShift r) (fun ⟨_, uL, ub⟩ hu r => by
      have huL := (mem_allTypedSteps.mp hu).2.1
      have hnn : (0 : Int) ≤ (uL : Int) + (csa.unit b).outXShift r := by
        have := (csa.houtX_bounds b r).1; omega
      simpa only [Nat.add_zero, Nat.zero_le, true_and, Nat.sub_zero] using
        out_shift_eqv (c_b := c_b) (w_b := w_b) (colOff := 0) hnn (ub := ub) (b := b))
    (fun L => gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen L)
  have hx_po := fun b : Bool => sum_typed_fin hnd b (fun u i => u.1 = c_b ∧ u.2.1 - (csa.unit b).inXShift i = w_b)
    (fun i => (c_b, w_b + (csa.unit b).inXShift i)) (fun _ => True)
    (fun _ hu i => in_shift_eqv (Nat.le_trans (csa.hinX_le b i) (mem_allTypedSteps.mp hu).2.1))
    (fun L => gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen L)
  have ht_pu := fun b : Bool => sum_typed_fin (m := 1) hnd b
    (fun u _ => u.1 + (csa.unit b).outTCol = c_b ∧ ((u.2.1 : Int) + (csa.unit b).outTShift).toNat = w_b)
    (fun _ => (c_b - (csa.unit b).outTCol, ((w_b : Int) - (csa.unit b).outTShift).toNat))
    (fun _ => (csa.unit b).outTCol ≤ c_b ∧ (0 : Int) ≤ (w_b : Int) - (csa.unit b).outTShift) (fun ⟨_, uL, ub⟩ hu _ => by
      have huL := (mem_allTypedSteps.mp hu).2.1
      have hnn : (0 : Int) ≤ (uL : Int) + (csa.unit b).outTShift := by
        have := (csa.houtT_bounds b).1; omega
      exact out_shift_eqv (c_b := c_b) (w_b := w_b) (colOff := (csa.unit b).outTCol) hnn (ub := ub) (b := b))
    (fun L => gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen L)
  have ht_po := fun b : Bool => sum_typed_fin hnd b (fun u j => u.1 = c_b ∧ u.2.1 - (csa.unit b).inTShift j = w_b)
    (fun j => (c_b, w_b + (csa.unit b).inTShift j)) (fun _ => True)
    (fun _ hu j => in_shift_eqv (Nat.le_trans (csa.hinT_le b j) (mem_allTypedSteps.mp hu).2.1))
    (fun L => gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen L)
  have hpuT : ∀ b : Bool, (fun u : Nat × Nat × Bool => if u.2.2 = b then puT csa G0 c_b w_b (u.1, u.2.1, b) else 0) =
      (fun u => if u.2.2 = b then finSum (fun _ : Fin 1 => if u.1 + (csa.unit b).outTCol = c_b ∧
        ((u.2.1 : Int) + (csa.unit b).outTShift).toNat = w_b then
        gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen u.2.1 else 0) else 0) :=
    fun b => funext fun u => by by_cases h : u.2.2 = b <;> simp [h, puT, finSum_fin1]
  dsimp only [typedRunPool]; exact ⟨by
    rw [trace_bucket_len_of_rank steps R hpw (fun _ => Or.inr ⟨rfl, Nat.le_refl _⟩) (typedUnitStep csa G0)
        (fun p => (p.1 c_b w_b).length) (poX csa G0 c_b w_b) (puX csa G0 c_b w_b) init
        (fun s u => (typedUnitStep_bucket_len csa G0 s u c_b w_b).1) hx_rev,
      listSum_split_bool steps (puX csa G0 c_b w_b), listSum_split_bool steps (poX csa G0 c_b w_b)]
    dsimp only [puX, poX]; rw [hx_pu false, hx_pu true, hx_po false, hx_po true]; rfl, by
    rw [trace_bucket_len_of_rank steps R hpw (fun _ => Or.inr ⟨rfl, Nat.le_refl _⟩) (typedUnitStep csa G0)
        (fun p => (p.2 c_b w_b).length) (poT csa G0 c_b w_b) (puT csa G0 c_b w_b) init
        (fun s u => (typedUnitStep_bucket_len csa G0 s u c_b w_b).2) ht_rev,
      listSum_split_bool steps (puT csa G0 c_b w_b), listSum_split_bool steps (poT csa G0 c_b w_b),
      hpuT false, hpuT true, ht_pu false, ht_pu true]
    dsimp only [poT]; rw [ht_po false, ht_po true]; rfl⟩
private theorem typedRunPool_col_len (csa : TypedCSA) {arity n G0 S L_cut : Nat} (hn : 1 ≤ n) (hG0 : 0 < G0) (hG0_L :
    (G0 : Rat) * ((csa.lamDen : Rat) / (csa.lamNum : Rat)) ^ L_cut ≤ (csa.MCut : Rat)) (hW_lt : ∀ W < L_cut, (csa.MCut
    : Rat) < (G0 : Rat) * ((csa.lamDen : Rat) / (csa.lamNum : Rat)) ^ W) (hL0_lt : csa.L0 < L_cut) (hdrain : (n : Rat)
    ≤ (G0 : Rat) * ((csa.lamDen : Rat) / (csa.lamNum : Rat)) ^ csa.L0) (initX : Nat → List (csa.ops.Form arity))
    (hlenX : ∀ c ≤ S, (initX c).length ≤ n) :
    let initP : PoolMap (csa.ops.Form arity) × PoolMap (Fin csa.tDim → csa.ops.Form arity) :=
      (fun c w => if c ≤ S ∧ w = csa.wInit then initX c else [], fun _ _ => [])
    let finalP := typedRunPool csa G0 S L_cut initP; let W_top := L_cut + csa.maxOutShift
    ∀ c ≤ S, (flattenPool finalP.1 W_top c).length + csa.tOutLen * (flattenPool finalP.2 W_top c).length ≤
      csa.colMax := by
  intro initP finalP W_top c hc
  have hpoX : ∀ w_b, w_b < L_cut - csa.L0 → ∀ b, finSum (fun i : Fin (csa.unit b).inX =>
      if csa.L0 ≤ w_b + (csa.unit b).inXShift i
      then gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen (w_b + (csa.unit b).inXShift i) else 0) =
      finSum (trInX csa G0 S L_cut c w_b b) := fun w_b hw_lt b => finSum_congr fun i => by
    dsimp only [trInX]; have := csa.hinX_le b i; have hlt_cut : w_b + (csa.unit b).inXShift i < L_cut := by omega
    by_cases h : csa.L0 ≤ w_b + (csa.unit b).inXShift i <;> simp [hc, h, hlt_cut]
  have hpoT : ∀ w_b, w_b < L_cut - csa.L0 → ∀ b, finSum (fun j : Fin (csa.unit b).inT =>
      if csa.L0 ≤ w_b + (csa.unit b).inTShift j
      then gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen (w_b + (csa.unit b).inTShift j) else 0) =
      finSum (trInT csa G0 S L_cut c w_b b) := fun w_b hw_lt b => finSum_congr fun j => by
    dsimp only [trInT]; have := csa.hinT_le b j; have hlt_cut : w_b + (csa.unit b).inTShift j < L_cut := by omega
    by_cases h : csa.L0 ≤ w_b + (csa.unit b).inTShift j <;> simp [hc, h, hlt_cut]
  have hrangeX : ∀ w_b, (finalP.1 c w_b).length ≤ if L_cut - csa.L0 ≤ w_b ∧ w_b < L_cut + csa.maxOutShift then
      ((csa.unit false).outX * (csa.unit false).mult + (csa.unit true).outX * (csa.unit true).mult) * csa.unitMax
      else 0 := fun w_b => by
    have hbl := (typedRunPool_bucket_len csa G0 S L_cut initP c w_b).1; by_cases hw : w_b = csa.wInit
    · have hpu0 : ∀ b, finSum (trOutX csa G0 S L_cut c w_b b) = 0 := fun b => finSum_zero_of fun r => by
        dsimp only [trOutX]; split
        · next h => exfalso; have := Int.toNat_of_nonneg h.1; have := csa.hinitNoProdX b r; omega
        · rfl
      have hpo_b : ∀ b, finSum (fun i : Fin (csa.unit b).inX => if csa.wInit + (csa.unit b).inXShift i = csa.L0 then
            gateCount (csa.unit b).mult G0 csa.lamNum csa.lamDen csa.L0 else 0) ≤
          finSum (trInX csa G0 S L_cut c w_b b) := fun b => finSum_le_finSum fun i => by
        dsimp only [trInX]; by_cases h : csa.wInit + (csa.unit b).inXShift i = csa.L0
        · rw [hw]; simp [h, hc, hL0_lt]
        · simp only [h, ↓reduceIte]; exact Nat.zero_le _
      have := Nat.le_trans (csa.hinitDrainX n G0 hn hdrain) (Nat.add_le_add (hpo_b false) (hpo_b true))
      have hi_le : (initP.1 c w_b).length ≤ n := by
        dsimp only [initP]; simp only [hc, hw, and_self, ↓reduceIte]; exact hlenX c hc
      rw [hbl, hpu0 false, hpu0 true]; split <;> omega
    · rw [show (initP.1 c w_b).length = 0 from by dsimp only [initP]; simp [hw], Nat.zero_add] at hbl
      refine Nat.le_trans (cap_branch (L0 := csa.L0) (maxOutShift := csa.maxOutShift) (L_cut := L_cut) hbl
        (fun hhi =>
          let hcap : ∀ b : Bool, finSum (trOutX csa G0 S L_cut c w_b b) ≤
              if w_b < L_cut + csa.maxOutShift then (csa.unit b).outX * ((csa.unit b).mult * csa.unitMax) else 0 :=
            fun b => Nat.le_trans (finSum_const_le fun r => by
              dsimp only [trOutX]; split
              · next h =>
                exact outGateCount_le csa.hlamDen csa.hlam_lt csa.hMCut hG0_L csa.hunitMax
                  (csa.houtX_bounds b r).2 h.1 hhi h.2.2.2
              · exact Nat.zero_le _) (by split <;> simp)
          ⟨hcap false, hcap true⟩)
        (fun hlo => by
          have := csa.hconsX G0 w_b L_cut hG0 (hW_lt w_b (by omega)) (by omega) hw
          have hpu : ∀ b, finSum (trOutX csa G0 S L_cut c w_b b) ≤ finSum (fun r : Fin (csa.unit b).outX =>
              if (csa.L0 : Int) ≤ (w_b : Int) - (csa.unit b).outXShift r then gateCount (csa.unit b).mult G0
                csa.lamNum csa.lamDen ((w_b : Int) - (csa.unit b).outXShift r).toNat else 0) :=
            fun b => finSum_le_finSum fun r => by
              dsimp only [trOutX]; split
              · next h => simp only [int_le_sub_of_le_toNat h.1 h.2.2.1, ↓reduceIte]; exact Nat.le_refl _
              · exact Nat.zero_le _
          have := hpu false; have := hpu true; have := hpoX w_b (by omega) false
          have := hpoX w_b (by omega) true; omega)) (by split <;> simp [Nat.add_mul, Nat.mul_assoc])
  have hrangeT : ∀ w_b, (finalP.2 c w_b).length ≤ if L_cut - csa.L0 ≤ w_b ∧ w_b < L_cut + csa.maxOutShift then
      ((csa.unit false).mult + (csa.unit true).mult) * csa.unitMax else 0 := fun w_b => by
    have hbl := (typedRunPool_bucket_len csa G0 S L_cut initP c w_b).2
    rw [show (initP.2 c w_b).length = 0 from rfl, Nat.zero_add] at hbl
    refine Nat.le_trans (cap_branch (L0 := csa.L0) (maxOutShift := csa.maxOutShift) (L_cut := L_cut) hbl
        (fun hhi =>
          let hcap : ∀ b : Bool, finSum (trOutT csa G0 S L_cut c w_b b) ≤
              if w_b < L_cut + csa.maxOutShift then (csa.unit b).mult * csa.unitMax else 0 := fun b => by
            rw [finSum_fin1]; dsimp only [trOutT]; split
            · next h =>
              exact outGateCount_le csa.hlamDen csa.hlam_lt csa.hMCut hG0_L csa.hunitMax
                (csa.houtT_bounds b).2 h.1.2 hhi h.2.2.2
            · exact Nat.zero_le _
          ⟨hcap false, hcap true⟩)
        (fun hlo => by
          have := csa.hconsT G0 w_b L_cut hG0 (hW_lt w_b (by omega)) (by omega)
          have hpu : ∀ b, finSum (trOutT csa G0 S L_cut c w_b b) ≤
              if (csa.L0 : Int) ≤ (w_b : Int) - (csa.unit b).outTShift then gateCount (csa.unit b).mult G0
                csa.lamNum csa.lamDen ((w_b : Int) - (csa.unit b).outTShift).toNat else 0 := fun b => by
            rw [finSum_fin1]; dsimp only [trOutT]; split
            · next h => simp only [int_le_sub_of_le_toNat h.1.2 h.2.2.1, ↓reduceIte]; exact Nat.le_refl _
            · exact Nat.zero_le _
          have := hpu false; have := hpu true; have := hpoT w_b (by omega) false
          have := hpoT w_b (by omega) true; omega)) (by split <;> simp [Nat.add_mul])
  refine Nat.le_trans (Nat.add_le_add (length_flattenPool finalP.1 W_top c ▸ range_interval_le csa.L0 csa.maxOutShift
      L_cut W_top _ _ hrangeX) (Nat.mul_le_mul_left csa.tOutLen (length_flattenPool finalP.2 W_top c ▸
        range_interval_le csa.L0 csa.maxOutShift L_cut W_top _ _ hrangeT))) (Nat.le_of_eq ?_)
  dsimp only [TypedCSA.colMax]
  rw [Nat.mul_comm csa.tOutLen ((csa.L0 + csa.maxOutShift) * _), Nat.mul_assoc (csa.L0 + csa.maxOutShift) _ csa.tOutLen,
    ← Nat.mul_add (csa.L0 + csa.maxOutShift), Nat.mul_assoc _ csa.unitMax csa.tOutLen, Nat.mul_comm csa.unitMax,
    ← Nat.mul_assoc _ csa.tOutLen csa.unitMax, Nat.mul_comm _ csa.tOutLen, ← Nat.add_mul _ _ csa.unitMax,
    ← Nat.mul_assoc]
private theorem colsWeightedSum_add {α β : Type} (c1 : Nat → List α) (c2 : Nat → List β) (w1 : α → Nat) (w2 : β → Nat)
    (c3 : Nat → List α) (w3 : α → Nat) (S : Nat) (h : ∀ c ≤ S, listSum (c3 c) w3 = listSum (c1 c) w1 + listSum (c2 c)
    w2) : colsWeightedSum c3 w3 S = colsWeightedSum c1 w1 S + colsWeightedSum c2 w2 S := by
  induction S with
  | zero => simp [colsWeightedSum, h 0 (Nat.le_refl 0)]
  | succ _ ih =>
    simp only [colsWeightedSum]; rw [ih (fun c hc => h c (Nat.le_succ_of_le hc)), h _ (Nat.le_refl _), Nat.mul_add]
    omega
private theorem flattenPool_nil_of_eq {α : Type} (p : PoolMap α) (W c : Nat) (h : ∀ w, p c w = []) : flattenPool p W c
    = [] := by
  dsimp only [flattenPool]; induction (List.range (W + 1)) with | nil => rfl | cons w _ ih => simp [h w, ih]
private theorem wireCols_of_typedCSA (csa : TypedCSA) {arity nInit S B_init : Nat} (hn : 1 ≤ nInit) (_hB : 1 ≤ B_init)
    (initX : Nat → List (csa.ops.Form arity)) (hlenX : ∀ c ≤ S, (initX c).length ≤ nInit) (hleafX : ∀ c ≤ S, ∀ f ∈
    initX c, (csa.ops.leafSize f : Rat) ≤ (B_init : Rat) * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ csa.wInit) (hL0_top
    : csa.L0 ≤ csa.topExp) :
    let G0 := csa.C2 * nInit; let L_cut := findLCut G0 csa.MCut csa.lamNum csa.lamDen
    let W_top := L_cut + csa.maxOutShift
    let initP : PoolMap (csa.ops.Form arity) × PoolMap (Fin csa.tDim → csa.ops.Form arity) :=
      (fun c w => if c ≤ S ∧ w = csa.wInit then initX c else [], fun _ _ => [])
    let finalP := typedRunPool csa G0 S L_cut initP
    let wireCols : Nat → List (csa.ops.Form arity) := fun c =>
      flattenPool finalP.1 W_top c ++ (flattenPool finalP.2 W_top c).flatMap fun ts =>
        (List.finRange csa.tOutLen).map fun m => csa.ops.subst (csa.tDecode m) ts
    (∀ c ≤ S, (wireCols c).length ≤ csa.colMax) ∧
    (∀ c ≤ S, ∀ f ∈ wireCols c, (csa.ops.leafSize f : Rat) ≤ ((csa.tOutScale * B_init : Nat) : Rat) *
      ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ (csa.maxOutShift + L_cut) * (1 : Rat) ^ c) ∧
    (∀ x : Fin arity → Bool, ∃ M : Nat,
      colsWeightedSum wireCols (fun f => (csa.ops.eval f x).toNat) S + 2 ^ (S + 1) * M =
        colsWeightedSum (fun c => if c ≤ S then initX c else []) (fun f => (csa.ops.eval f x).toNat) S) := by
  intro G0 L_cut W_top initP finalP wireCols
  have hG0 : 0 < G0 := by have := csa.hMCut; have := csa.hMCut_lt_C2; exact Nat.mul_pos (by omega) hn
  have hLcut := findLCut_rat G0 csa.MCut csa.lamNum csa.lamDen csa.hMCut csa.hlamDen csa.hlam_lt
  have hL0_lt : csa.L0 < L_cut := Nat.lt_of_le_of_lt hL0_top (hLcut.2.2.1 csa.topExp
    (rat_lt_of_le_of_lt csa.hMCut_topExp (rat_natCast_lt_natCast.mpr (by
      have := csa.hMCut_lt_C2; have := csa.hMCut; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hn)))))
  have hdrain_rat : (nInit : Rat) ≤ (G0 : Rat) * ((csa.lamDen : Rat) / (csa.lamNum : Rat)) ^ csa.L0 := Rat.le_trans
    (by simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left csa.hC2_drain
          (Rat.natCast_le_natCast.mpr (Nat.zero_le nInit)))
    (rat_le_of_eq (by dsimp only [G0]; rw [Nat.mul_comm csa.C2 nInit, Rat.natCast_mul, Rat.mul_assoc]))
  have hcol_len := typedRunPool_col_len csa hn hG0 hLcut.1 hLcut.2.1 hL0_lt hdrain_rat initX hlenX
  have hq0 := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le csa.qNum)) (rat_natCast_lt_natCast.mpr csa.hqDen)
  have hq_ge1 : (1 : Rat) ≤ (csa.qNum : Rat) / (csa.qDen : Rat) := by
    rw [rat_le_div_iff (rat_natCast_lt_natCast.mpr csa.hqDen), Rat.one_mul]; exact Rat.natCast_le_natCast.mpr csa.hq_ge
  have hB0 : (0 : Rat) ≤ (B_init : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hleaf_pool := foldl_preserve (typedUnitStep csa G0) (allTypedSteps S csa.L0 L_cut)
    (fun p => (∀ c w, ∀ f ∈ p.1 c w, (csa.ops.leafSize f : Rat) ≤ (B_init : Rat) * ((csa.qNum : Rat) /
        (csa.qDen : Rat)) ^ w) ∧ (∀ c w, ∀ ts ∈ p.2 c w, ∀ k : Fin csa.tDim,
        (csa.ops.leafSize (ts k) : Rat) ≤ (B_init : Rat) * csa.tWeight k * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w))
    (fun p u hu h => typedUnitStep_leaf csa G0 p u (mem_allTypedSteps.mp hu).2.1 hB0 h.1 h.2) (b₀ := initP)
    ⟨(fun c w f hf => by
      dsimp only [initP] at hf; split at hf
      · next h => exact h.2 ▸ hleafX c h.1 f hf
      · cases hf),
     (fun _ _ _ hm _ => by cases hm)⟩
  refine ⟨fun c hc => ?_, fun c _ f hf => ?_, fun x => ?_⟩
  · dsimp only [wireCols]; rw [List.length_append, show ((flattenPool finalP.2 W_top c).flatMap fun ts =>
        (List.finRange csa.tOutLen).map fun m => csa.ops.subst (csa.tDecode m) ts).length =
      csa.tOutLen * (flattenPool finalP.2 W_top c).length from by induction (flattenPool finalP.2 W_top c) with
      | nil => simp | cons _ _ ih => simp [List.flatMap_cons, List.length_append, ih, Nat.mul_add, Nat.mul_one]; omega]
    exact hcol_len c hc
  · dsimp only [wireCols] at hf; rw [List.mem_append, rat_one_pow, Rat.mul_one] at *
    have hq_wt : ∀ w ≤ W_top, ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w ≤
        ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ (csa.maxOutShift + L_cut) :=
      fun _ hw => by rw [Nat.add_comm csa.maxOutShift L_cut]; exact rat_pow_le_pow_right hq_ge1 hw
    rcases hf with hf1 | hf2
    · simp only [flattenPool, List.mem_flatMap, List.mem_range] at hf1; rcases hf1 with ⟨w_b, _, hf1⟩
      exact Rat.le_trans (Rat.le_trans (hleaf_pool.1 c w_b f hf1) (Rat.mul_le_mul_of_nonneg_left
        (hq_wt w_b (by omega)) hB0)) (Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (Nat.le_mul_of_pos_left B_init csa.htOutScale)) (Rat.pow_nonneg hq0))
    · simp only [List.mem_flatMap, flattenPool, List.mem_range, List.mem_map] at hf2
      rcases hf2 with ⟨ts, ⟨w_b, _, hts⟩, m, _, rfl⟩
      have h1 := subst_leaf_rat_le csa.ops (csa.tDecode m) ts (fun k => csa.ops.occCount (csa.tDecode m) k)
        (fun _ => rfl) ((B_init : Rat) * ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w_b) csa.tWeight (fun k => by
          rw [Rat.mul_assoc, Rat.mul_comm (((csa.qNum : Rat) / (csa.qDen : Rat)) ^ w_b) (csa.tWeight k),
            ← Rat.mul_assoc]; exact hleaf_pool.2 c w_b ts hts k)
      exact Rat.le_trans (Rat.le_trans (Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left (csa.tDecode_leaf m)
        (Rat.mul_nonneg hB0 (Rat.pow_nonneg hq0)))) (Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_left (hq_wt w_b (by omega)) hB0)
          (Rat.natCast_le_natCast.mpr (Nat.zero_le csa.tOutScale)))) (rat_le_of_eq (by
        rw [Rat.mul_comm ((B_init : Rat) * _) (csa.tOutScale : Rat),
          ← Rat.mul_assoc (csa.tOutScale : Rat) (B_init : Rat), ← Rat.natCast_mul]))
  · let evX := fun f => (csa.ops.eval f x).toNat
    let evT := fun ts : Fin csa.tDim → csa.ops.Form arity => csa.tVal (fun k => csa.ops.eval (ts k) x)
    have hinit_sum : colsWeightedSum (flattenPool initP.1 W_top) evX (S + 1) +
        colsWeightedSum (flattenPool initP.2 W_top) evT (S + 1) =
        colsWeightedSum (fun c => if c ≤ S then initX c else []) evX S := by
      have ht0 : colsWeightedSum (flattenPool initP.2 W_top) evT (S + 1) = 0 := by
        rw [colsWeightedSum_congr (cols₂ := fun _ => []) fun _ _ => flattenPool_nil_of_eq _ _ _ fun _ => rfl,
          colsWeightedSum_listSum_congr (c2 := fun c => if c = 0 then ([] : List _) else [])
            fun _ _ => by simp [listSum_nil], colsWeightedSum_col0]; rfl
      have hx_eq : ∀ c ≤ S, listSum (flattenPool initP.1 W_top c) evX = listSum (initX c) evX := fun c hc => by
        rw [show listSum (flattenPool initP.1 W_top c) evX = listSum (List.range (W_top + 1))
            (fun w => if w = csa.wInit then listSum (initX c) evX else 0) from by
            dsimp only [flattenPool, initP]; rw [listSum_flatMap]; refine listSum_congr fun w _ => ?_
            by_cases hw : w = csa.wInit <;> simp [hc, hw, listSum_nil], listSum_ite_eq_of_nodup List.nodup_range]
        simp [List.mem_range.mpr (by have := csa.hwInit_le_L0; omega : csa.wInit < W_top + 1)]
      rw [ht0, Nat.add_zero]; simp only [colsWeightedSum, flattenPool_nil_of_eq initP.1 W_top (S + 1) fun w => by
        dsimp only [initP]; simp [show ¬ (S + 1 ≤ S ∧ w = csa.wInit) from fun h => by omega],
        listSum_nil, Nat.mul_zero, Nat.add_zero, colsWeightedSum_listSum_congr fun c hc => hx_eq c hc]
      exact colsWeightedSum_congr fun c hc => by simp only [eq_true hc, ↓reduceIte]
    have hrun := foldl_preserve (typedUnitStep csa G0) (allTypedSteps S csa.L0 L_cut)
      (fun p => (∀ c w, ∀ ts ∈ p.2 c w, csa.InvT (fun k => csa.ops.eval (ts k) x) = true) ∧
        colsWeightedSum (flattenPool p.1 W_top) evX (S + 1) + colsWeightedSum (flattenPool p.2 W_top) evT (S + 1) =
        colsWeightedSum (fun c => if c ≤ S then initX c else []) evX S)
      (fun p u hu h => have hm := mem_allTypedSteps.mp hu
        have hs := typedUnitStep_sum csa G0 S L_cut W_top p u hm.1 hm.2.1 hm.2.2 (Nat.le_refl _) x h.1
        ⟨hs.1, hs.2.trans h.2⟩) (b₀ := initP) ⟨(fun _ _ _ hm => by cases hm), hinit_sum⟩
    have hws := colsWeightedSum_add (flattenPool finalP.1 W_top) (flattenPool finalP.2 W_top) evX evT wireCols evX S
      (fun c _ => by
        dsimp only [wireCols]; rw [listSum_append, listSum_flatMap]; congr 1
        refine listSum_congr fun ts hts => ?_; simp only [flattenPool, List.mem_flatMap, List.mem_range] at hts
        rcases hts with ⟨w_b, _, hts⟩
        rw [show listSum ((List.finRange csa.tOutLen).map fun m => csa.ops.subst (csa.tDecode m) ts) evX =
            finSum fun m : Fin csa.tOutLen => (csa.ops.eval (csa.tDecode m) (fun k => csa.ops.eval (ts k) x)).toNat
          from by rw [finSum_eq_listSum, listSum_map_fn]
                  exact listSum_congr fun m _ => congrArg Bool.toNat (csa.ops.eval_subst _ _ x)]
        exact csa.tDecode_eval _ (hrun.1 c w_b ts hts))
    refine ⟨listSum (flattenPool finalP.1 W_top (S + 1)) evX + listSum (flattenPool finalP.2 W_top (S + 1)) evT, ?_⟩
    have hsplit := hrun.2; simp only [colsWeightedSum] at hsplit
    dsimp only [finalP, typedRunPool, evX] at hsplit hws ⊢; rw [hws, Nat.mul_add]; omega
private theorem cn_th_maj_upper_of_typedCSA (csa : TypedCSA) (a b : Nat) (ha : 1 ≤ a) (hL0_top : csa.L0 ≤ csa.topExp)
    (hroot : ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ a ≤ ((csa.lamNum : Rat) / (csa.lamDen : Rat)) ^ b) : ∃ C : Nat, 1
    ≤ C ∧ (∀ n j : Nat, ∃ φ : csa.ops.Form n, csa.ops.eval φ = countingBitFn n j ∧ (csa.ops.leafSize φ) ^ a ≤ C * n ^
    (b + 1) ∧ (∀ a' b' : Nat, 1 ≤ a' → (b + 1) * a' ≤ b' * a → (csa.ops.leafSize φ) ^ a' ≤ C ^ a' * n ^ b')) ∧ (∀ n t
    : Nat, ∃ φ : csa.ops.Form n, csa.ops.eval φ = thFn n t ∧ (csa.ops.leafSize φ) ^ a ≤ C * n ^ (b + 1) ∧ (∀ a' b' :
    Nat, 1 ≤ a' → (b + 1) * a' ≤ b' * a → (csa.ops.leafSize φ) ^ a' ≤ C ^ a' * n ^ b')) := by
  let K0 := 2 * (csa.tOutScale * 1) * csa.ops.add2Factor * csa.ops.fa3Base ^ csa.colMax * 2 ^ csa.maxOutShift
  let C := K0 ^ a * (4 * a) ^ (2 * a) * (2 * csa.C2) ^ b
  have hC_pos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos csa.htOutScale (by decide : 0 < 1))) csa.ops.add2Factor_pos)
    (Nat.one_le_pow _ _ csa.ops.fa3Base_pos)) (Nat.one_le_pow _ _ (by decide : 0 < 2))))
    (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by have := csa.hMCut; have := csa.hMCut_lt_C2; omega))
  have hboth : ∀ m : Nat,
      (∀ j : Nat, ∃ φ : csa.ops.Form (m + 1), csa.ops.eval φ = countingBitFn (m + 1) j ∧
        (csa.ops.leafSize φ) ^ a ≤ C * (m + 1) ^ (b + 1) ∧
        (∀ a' b' : Nat, 1 ≤ a' → (b + 1) * a' ≤ b' * a → (csa.ops.leafSize φ) ^ a' ≤ C ^ a' * (m + 1) ^ b')) ∧
      (∀ t : Nat, ∃ φ : csa.ops.Form (m + 1), csa.ops.eval φ = thFn (m + 1) t ∧
        (csa.ops.leafSize φ) ^ a ≤ C * (m + 1) ^ (b + 1) ∧ (∀ a' b' : Nat, 1 ≤ a' → (b + 1) * a' ≤ b' * a →
          (csa.ops.leafSize φ) ^ a' ≤ C ^ a' * (m + 1) ^ b')) := fun m => by
    let n := m + 1; let S := Nat.log2 n
    let initX : Nat → List (csa.ops.Form n) := fun c => if c = 0 then (List.finRange n).map csa.ops.var else []
    have hw := wireCols_of_typedCSA csa (arity := n) (nInit := n) (S := S) (by omega) (by decide : 1 ≤ 1) initX
      (fun c _ => by dsimp only [initX]; split <;> simp) (fun c _ f hf => by
        dsimp only [initX] at hf; split at hf
        · rcases List.mem_map.mp hf with ⟨_, _, rfl⟩
          rw [csa.ops.leafSize_var]; simpa [Rat.one_mul] using csa.hqPow_init
        · cases hf) hL0_top
    refine tail_cn_and_th_of_wireCols csa.ops _ (Nat.mul_pos csa.htOutScale (by decide)) csa.hqDen csa.hq_ge
      csa.hq_le2 csa.hlamDen csa.hlam_lt csa.hlam_le2 csa.hMCut csa.hMCut_lt_C2 ha hroot hw.1 hw.2.1 fun x => by
      rcases hw.2.2 x with ⟨M, hM⟩
      have hlist0 : listSum ((List.finRange n).map csa.ops.var)
          (fun f => (csa.ops.eval f x).toNat) = hammingWeight x := by
        rw [listSum_map_fn, ← finSum_eq_listSum]
        exact finSum_congr fun i => by rw [csa.ops.eval_var]; cases x i <;> rfl
      rw [colsWeightedSum_congr (cols₁ := fun c => if c ≤ S then initX c else [])
        (cols₂ := fun c => if c = 0 then (List.finRange n).map csa.ops.var else [])
        (fun c hc => by dsimp only [initX]; simp [hc]), colsWeightedSum_col0, hlist0] at hM
      have hlt2 := Nat.lt_of_le_of_lt (hammingWeight_le x) (nat_lt_two_pow_log2_succ (by omega : 1 ≤ n))
      change hammingWeight x < 2 ^ (S + 1) at hlt2
      have hM0 : M = 0 := Classical.byContradiction fun hne => by
        have := Nat.le_mul_of_pos_right (2 ^ (S + 1)) (Nat.one_le_iff_ne_zero.mpr hne); omega
      rw [hM0, Nat.mul_zero, Nat.add_zero] at hM; exact hM
  have hz0 : ∀ (b : Bool) {k : Nat}, 1 ≤ k → csa.ops.leafSize (csa.ops.constBool (n := 0) b) ^ k = 0 :=
    fun b _ hk => by rw [csa.ops.leafSize_constBool, Nat.zero_pow hk]
  refine ⟨C, hC_pos, fun
    | 0, _ => ⟨csa.ops.constBool false, funext fun x => by
        rw [csa.ops.eval_constBool]; dsimp only [countingBitFn]
        rw [show hammingWeight x = 0 from by have := hammingWeight_le x; omega, Nat.zero_div]; rfl,
        by rw [hz0 _ ha]; exact Nat.zero_le _, fun _ _ ha' _ => by rw [hz0 _ ha']; exact Nat.zero_le _⟩
    | m + 1, j => (hboth m).1 j, fun
    | 0, t => ⟨csa.ops.constBool (decide (t ≤ 0)), funext fun x => by
        rw [csa.ops.eval_constBool]; dsimp only [thFn, evalSym, thSpectrum]
        simp [show hammingWeight x = 0 from by have := hammingWeight_le x; omega],
        by rw [hz0 _ ha]; exact Nat.zero_le _, fun _ _ ha' _ => by rw [hz0 _ ha']; exact Nat.zero_le _⟩
    | m + 1, t => (hboth m).2 t⟩
/-- Partial-product AND gates in column `c` (`i + k = c`) for `n`-bit binary multiplication. -/
def multColWires (ops : FormOps) (n c : Nat) : List (ops.Form (2 * n)) := (List.finRange n).filterMap fun i : Fin n =>
  if h : i.val ≤ c ∧ c - i.val < n then
    some (ops.andGate (ops.var ⟨i.val, by omega⟩) (ops.var ⟨n + (c - i.val), by omega⟩)) else none
private theorem listSum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) : listSum l1 (fun a => listSum
    l2 (f a)) = listSum l2 (fun b => listSum l1 (fun a => f a b)) := by
  induction l1 with | nil => simp [listSum_nil] | cons a rest ih =>
    simp only [listSum_cons, ih]
    have hadd : ∀ l : List β, listSum l (f a) + listSum l (fun b => listSum rest (fun a' => f a' b)) =
        listSum l (fun b => f a b + listSum rest (fun a' => f a' b)) := fun l => by
      induction l with | nil => simp [listSum_nil] | cons b t iht => simp only [listSum_cons]; omega
    exact hadd l2
private theorem multColWires_sum (ops : FormOps) (n j : Nat) (x : Fin (2 * n) → Bool) : ∃ HI : Nat, natVal (fun i :
    Fin n => x ⟨i.val, by omega⟩) * natVal (fun k : Fin n => x ⟨n + k.val, by omega⟩) = colsWeightedSum (multColWires
    ops n) (fun f => (ops.eval f x).toNat) j + 2 ^ (j + 1) * HI := by
  let A : Fin n → Bool := fun i => x ⟨i.val, by omega⟩; let B : Fin n → Bool := fun k => x ⟨n + k.val, by omega⟩
  let term : Fin n → Fin n → Nat := fun i k => (A i).toNat * (B k).toNat * 2 ^ (i.val + k.val)
  have hprod : natVal A * natVal B = finSum (fun i => finSum fun k => term i k) := by
    dsimp only [natVal, term]
    rw [← finSum_mul_left, finSum_congr fun k => by rw [Nat.mul_comm (finSum _), ← finSum_mul_left]]
    simp only [finSum_eq_listSum]; rw [listSum_swap]
    exact listSum_congr fun i _ => listSum_congr fun k _ => by rw [Nat.pow_add]; ac_rfl
  have hsplit : finSum (fun i => finSum fun k => term i k) =
      finSum (fun i => finSum fun k => if i.val + k.val ≤ j then term i k else 0) +
      finSum (fun i => finSum fun k => if j < i.val + k.val then term i k else 0) := by
    rw [← finSum_add]; refine finSum_congr fun i => (finSum_congr fun k => ?_).trans (finSum_add _ _)
    by_cases h : i.val + k.val ≤ j <;> simp [h, show j < i.val + k.val ↔ ¬ i.val + k.val ≤ j from by omega]
  have hhi : ∃ HI : Nat, finSum (fun i => finSum fun k => if j < i.val + k.val then term i k else 0) =
      2 ^ (j + 1) * HI :=
    ⟨finSum (fun i => finSum fun k =>
      if j < i.val + k.val then (A i).toNat * (B k).toNat * 2 ^ (i.val + k.val - (j + 1)) else 0), by
    rw [← finSum_mul_left]
    refine finSum_congr fun i => (finSum_congr fun k => ?_).trans (finSum_mul_left (2 ^ (j + 1)) _)
    split
    · next h => dsimp only [term]; rw [show 2 ^ (i.val + k.val) = 2 ^ (j + 1) * 2 ^ (i.val + k.val - (j + 1)) from by
        rw [← Nat.pow_add, show j + 1 + (i.val + k.val - (j + 1)) = i.val + k.val from by omega]]; ac_rfl
    · simp⟩
  have hcol_fm : ∀ c : Nat, 2 ^ c * listSum (multColWires ops n c) (fun f => (ops.eval f x).toNat) =
      finSum (fun i : Fin n =>
        if h : i.val ≤ c ∧ c - i.val < n then (A i).toNat * (B ⟨c - i.val, h.2⟩).toNat * 2 ^ c else 0) := fun c => by
    have hfm : ∀ l : List (Fin n), listSum (l.filterMap fun i : Fin n => if h : i.val ≤ c ∧ c - i.val < n then
          some (ops.andGate (ops.var ⟨i.val, by omega⟩) (ops.var ⟨n + (c - i.val), by omega⟩)) else none)
        (fun f => (ops.eval f x).toNat) =
        listSum l (fun i => if h : i.val ≤ c ∧ c - i.val < n then (A i).toNat * (B ⟨c - i.val, h.2⟩).toNat else 0) :=
      fun l => by induction l with | nil => simp [listSum_nil] | cons i _ ih =>
        rw [List.filterMap_cons, listSum_cons]; by_cases h : i.val ≤ c ∧ c - i.val < n
        · simp only [eq_true h, ↓reduceDIte, listSum_cons, ih, ops.eval_andGate, ops.eval_var]
          congr 1; dsimp only [A, B]; cases x ⟨i.val, by omega⟩ <;> cases x ⟨n + (c - i.val), by omega⟩ <;> rfl
        · simp only [eq_false h, ↓reduceDIte, ih, Nat.zero_add]
    dsimp only [multColWires]; rw [hfm, finSum_eq_listSum, ← listSum_mul_left]
    exact listSum_congr fun i _ => by by_cases h : i.val ≤ c ∧ c - i.val < n <;> simp [h, Nat.mul_comm]
  have hcr : colsWeightedSum (multColWires ops n) (fun f => (ops.eval f x).toNat) j = listSum (List.range (j + 1))
      (fun c => 2 ^ c * listSum (multColWires ops n c) (fun f => (ops.eval f x).toNat)) := by
    clear hcol_fm hsplit hprod hhi; induction j with
    | zero => simp [colsWeightedSum, List.range_succ, listSum_cons, listSum_nil]
    | succ _ ih => simp only [colsWeightedSum]; rw [listSum_range_succ, ih]
  have hlo : colsWeightedSum (multColWires ops n) (fun f => (ops.eval f x).toNat) j =
      finSum (fun i => finSum fun k => if i.val + k.val ≤ j then term i k else 0) := by
    rw [hcr, listSum_congr (fun c _ => hcol_fm c)]; simp only [finSum_eq_listSum]; rw [listSum_swap]
    refine listSum_congr fun i _ => Eq.trans
      (b := listSum (List.range (j + 1)) fun c => listSum (List.finRange n)
        (fun k => if i.val + k.val = c then term i k else 0)) (listSum_congr fun c _ => by
      by_cases h : i.val ≤ c ∧ c - i.val < n
      · simp only [eq_true h, ↓reduceDIte]; let k0 : Fin n := ⟨c - i.val, h.2⟩
        rw [show listSum (List.finRange n) (fun k => if i.val + k.val = c then term i k else 0) =
            listSum (List.finRange n) (fun k => if k = k0 then term i k0 else 0) from listSum_congr fun k _ => by
            by_cases hk : k = k0
            · rw [hk]; simp [show i.val + k0.val = c from by dsimp only [k0]; omega]
            · simp only [eq_false (fun hm => hk (Fin.ext (by dsimp only [k0]; omega)) : i.val + k.val ≠ c),
                eq_false hk, ↓reduceIte], listSum_ite_eq_of_nodup (List.nodup_finRange n)]
        simp only [eq_true (List.mem_finRange k0), ↓reduceIte]; dsimp only [term, k0]
        rw [show i.val + (c - i.val) = c from by omega]
      · simp only [eq_false h, ↓reduceDIte]; rw [listSum_congr (g := fun _ => 0) fun k _ => by
          simp [show i.val + k.val ≠ c from fun hm => h ⟨by omega, by have := k.isLt; omega⟩], listSum_zero]) (by
      rw [listSum_swap]; refine listSum_congr fun k _ => ?_
      rw [show listSum (List.range (j + 1)) (fun c => if i.val + k.val = c then term i k else 0) =
          listSum (List.range (j + 1)) (fun c => if c = i.val + k.val then term i k else 0) from
          listSum_congr fun c _ => by simp only [eq_comm], listSum_ite_eq_of_nodup List.nodup_range]
      simp [List.mem_range, Nat.lt_succ_iff])
  rcases hhi with ⟨HI, hHI⟩; exact ⟨HI, by rw [hprod, hsplit, hHI, hlo]⟩
private theorem mult_bit_upper_of_typedCSA (csa : TypedCSA) (a b : Nat) (ha : 1 ≤ a) (hL0_top : csa.L0 ≤ csa.topExp)
    (hroot : ((csa.qNum : Rat) / (csa.qDen : Rat)) ^ a ≤ ((csa.lamNum : Rat) / (csa.lamDen : Rat)) ^ b) : ∃ C : Nat, 1
    ≤ C ∧ ∀ n j : Nat, j < 2 * n → ∃ φ : csa.ops.Form (2 * n), csa.ops.eval φ = multBitFn n j ∧ (csa.ops.leafSize φ) ^
    a ≤ C * n ^ (a + b) ∧ (∀ a' b' : Nat, 1 ≤ a' → (a + b) * a' ≤ b' * a → (csa.ops.leafSize φ) ^ a' ≤ C ^ a' * n ^
    b') := by
  let K0 := 2 * (csa.tOutScale * 2) * csa.ops.add2Factor * csa.ops.fa3Base ^ csa.colMax * 2 ^ csa.maxOutShift
  let C := K0 ^ a * (2 * csa.C2) ^ b
  have hK0_pos : 1 ≤ K0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2)
    (Nat.mul_pos csa.htOutScale (by decide : 0 < 2))) csa.ops.add2Factor_pos)
    (Nat.one_le_pow _ _ csa.ops.fa3Base_pos)) (Nat.one_le_pow _ _ (by decide : 0 < 2))
  refine ⟨C, Nat.mul_pos (Nat.one_le_pow _ _ hK0_pos)
    (Nat.one_le_pow _ _ (by have := csa.hMCut; have := csa.hMCut_lt_C2; omega)), fun
    | 0, _, hj => absurd hj (by omega)
    | m + 1, j, hj => by
      let n := m + 1
      have hw := wireCols_of_typedCSA csa (arity := 2 * n) (nInit := n) (S := j) (by omega) (by decide : 1 ≤ 2)
        (multColWires csa.ops n) (fun _ _ => Nat.le_trans (List.length_filterMap_le _ _) (by simp))
        (fun c _ f hf => by
          dsimp only [multColWires] at hf; rcases List.mem_filterMap.mp hf with ⟨i, _, hsome⟩
          by_cases h : i.val ≤ c ∧ c - i.val < n
          · simp only [eq_true h, ↓reduceDIte, Option.some.injEq] at hsome; subst hsome
            rw [csa.ops.leafSize_andGate, csa.ops.leafSize_var, csa.ops.leafSize_var]
            simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left csa.hqPow_init
              (Rat.natCast_le_natCast.mpr (Nat.zero_le 2))
          · simp only [eq_false h, ↓reduceDIte] at hsome; simp at hsome) hL0_top
      exact tail_mult_of_wireCols csa.ops _ (by omega : 1 ≤ n) hj (Nat.mul_pos csa.htOutScale (by decide))
        csa.hqDen csa.hq_ge csa.hq_le2 csa.hlamDen csa.hlam_lt csa.hlam_le2 csa.hMCut csa.hMCut_lt_C2
        ha hroot hw.1 hw.2.1 fun x => by
          rcases hw.2.2 x with ⟨M, hM⟩
          rw [colsWeightedSum_congr (cols₁ := fun c => if c ≤ j then multColWires csa.ops n c else [])
            (cols₂ := multColWires csa.ops n) (fun c hc => by simp [hc])] at hM
          rcases multColWires_sum csa.ops n j x with ⟨HI, hHI⟩; rw [← hM, Nat.add_assoc, ← Nat.mul_add] at hHI
          dsimp only [multBitFn]
          rw [hHI, Nat.pow_succ, Nat.mul_assoc (2 ^ j) 2, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
            Nat.add_mul_mod_self_left]⟩
/-! ## Section 4b: Concrete `Eq. (2)`, `SFA_5`, and `SFA_7` Upper-Bound Theorems -/
private theorem nat_rat_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 :=
  fun h => Rat.lt_irrefl (h ▸ rat_natCast_lt_natCast.mpr hn)
private theorem rat_div_mul_cancel {a b : Nat} (hb : 0 < b) : ((a : Rat) / (b : Rat)) * (b : Rat) = (a : Rat) := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm _ (b : Rat), Rat.mul_inv_cancel _ (nat_rat_ne_zero hb), Rat.mul_one]
private theorem rat_div_eq_div {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) : (a : Rat) / (b : Rat) =
    (c : Rat) / (d : Rat) := by
  refine rat_eq_of_mul_eq_right (rat_mul_ne_zero (nat_rat_ne_zero hb) (nat_rat_ne_zero hd)) ?_
  rw [← Rat.mul_assoc, rat_div_mul_cancel hb, Rat.mul_comm (b : Rat), ← Rat.mul_assoc, rat_div_mul_cancel hd,
      ← Rat.natCast_mul, h, Rat.natCast_mul]
private theorem rat_comb2_eq {c0 c1 n0 d0 n1 d1 cn cd : Nat} (hd0 : 0 < d0) (hd1 : 0 < d1) (hcd : 0 < cd) (h : (c0 *
    n0 * d1 + c1 * n1 * d0) * cd = cn * (d0 * d1)) : (c0 : Rat) * ((n0 : Rat) / (d0 : Rat)) + (c1 : Rat) * ((n1 : Rat)
    / (d1 : Rat)) = (cn : Rat) / (cd : Rat) := by
  have hden_ne : ((d0 * d1 : Nat) : Rat) ≠ 0 :=
    (Rat.natCast_mul d0 d1).symm ▸ rat_mul_ne_zero (nat_rat_ne_zero hd0) (nat_rat_ne_zero hd1)
  have hm : ((c0 : Rat) * ((n0 : Rat) / (d0 : Rat)) + (c1 : Rat) * ((n1 : Rat) / (d1 : Rat))) *
      ((d0 * d1 : Nat) : Rat) = ((c0 * n0 * d1 + c1 * n1 * d0 : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.add_mul, ← Rat.mul_assoc, Rat.mul_assoc (c0 : Rat), rat_div_mul_cancel hd0,
        Rat.mul_comm (d0 : Rat), ← Rat.mul_assoc ((c1 : Rat) * ((n1 : Rat) / (d1 : Rat))) (d1 : Rat) (d0 : Rat),
        Rat.mul_assoc (c1 : Rat), rat_div_mul_cancel hd1,
        ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_add]
  exact (rat_eq_of_mul_eq_right hden_ne (hm.trans (rat_div_mul_cancel (Nat.mul_pos hd0 hd1)).symm)).trans
    (rat_div_eq_div (Nat.mul_pos hd0 hd1) hcd h)
private theorem rat_comb4_eq {c0 c1 c2 c3 cn cd : Nat} (hcd : 0 < cd) (h : (c0 * 615000 + c1 * 1032093 + c2 * 615000 +
    c3 * 2064186) * cd = cn * 839100) : (c0 : Rat) * (((6150 : Nat) : Rat) / ((8391 : Nat) : Rat)) + (c1 : Rat) *
    (((123 : Nat) : Rat) / ((100 : Nat) : Rat)) + (c2 : Rat) * (((6150 : Nat) : Rat) / ((8391 : Nat) : Rat)) + (c3 :
    Rat) * (((246 : Nat) : Rat) / ((100 : Nat) : Rat)) = (cn : Rat) / (cd : Rat) := by
  rw [rat_div_eq_div (a := 6150) (b := 8391) (c := 615000) (d := 839100) (by decide) (by decide) (by decide),
      rat_div_eq_div (a := 123) (b := 100) (c := 1032093) (d := 839100) (by decide) (by decide) (by decide),
      rat_div_eq_div (a := 246) (b := 100) (c := 2064186) (d := 839100) (by decide) (by decide) (by decide)]
  have hl : ((c0 : Rat) * (((615000 : Nat) : Rat) / ((839100 : Nat) : Rat)) +
      (c1 : Rat) * (((1032093 : Nat) : Rat) / ((839100 : Nat) : Rat)) +
      (c2 : Rat) * (((615000 : Nat) : Rat) / ((839100 : Nat) : Rat)) +
      (c3 : Rat) * (((2064186 : Nat) : Rat) / ((839100 : Nat) : Rat))) * ((839100 : Nat) : Rat) =
      ((c0 * 615000 + c1 * 1032093 + c2 * 615000 + c3 * 2064186 : Nat) : Rat) := by
    simp only [Rat.add_mul, Rat.mul_assoc, rat_div_mul_cancel (by decide : 0 < 839100),
      ← Rat.natCast_mul, ← Rat.natCast_add]
  exact (rat_eq_of_mul_eq_right (nat_rat_ne_zero (by decide))
    (hl.trans (rat_div_mul_cancel (by decide : 0 < 839100)).symm)).trans (rat_div_eq_div (by decide) hcd h)
private theorem rat_mul_one_div_one (x : Rat) : x * 1 = x / ((1 : Nat) : Rat) := by
  rw [Rat.mul_one, show ((1 : Nat) : Rat) = 1 from rfl, Rat.div_def,
      (Rat.one_mul (1 : Rat)⁻¹).symm.trans (Rat.mul_inv_cancel 1 (by decide)), Rat.mul_one]
private theorem gateCount_mono_mult {m1 m2 G0 lamNum lamDen E : Nat} (hm : m1 ≤ m2) : gateCount m1 G0 lamNum lamDen E
    ≤ gateCount m2 G0 lamNum lamDen E :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right G0 hm))
private theorem drain_of_term0 {G0 lamNum lamDen L0 n mult tgt : Nat} (hld : 0 < lamDen) (hlt : lamDen < lamNum) (hm :
    1 ≤ mult) (hdn : (n : Rat) ≤ (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0) (hle : gateCount mult G0 lamNum
    lamDen L0 ≤ tgt) : n ≤ tgt :=
  Nat.le_trans (gateCount_ge_of_rat hld hlt hdn) (Nat.le_trans (gateCount_mono_mult hm) hle)
private theorem rat_div_mul_drain {req C2_src C2 L0 lamDen lamNum : Nat} (hreq : 0 < req) (hle : C2_src ≤ req * C2)
    (hln : 0 < lamNum) (hcert : (req : Rat) ≤ (C2_src : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0) : (1 : Rat) ≤
    (C2 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ L0 := by
  have hp0 := Rat.pow_nonneg (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le lamDen))
    (rat_natCast_lt_natCast.mpr hln)) (n := L0)
  have h1 := Rat.le_trans hcert (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle) hp0)
  rw [Rat.natCast_mul, Rat.mul_assoc] at h1
  have hm := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (rat_inv_pos (rat_natCast_lt_natCast.mpr hreq)))
  rwa [Rat.mul_comm _ (req : Rat), Rat.mul_inv_cancel _ (nat_rat_ne_zero hreq), ← Rat.mul_assoc (req : Rat)⁻¹,
       Rat.mul_comm _ (req : Rat), Rat.mul_inv_cancel _ (nat_rat_ne_zero hreq), Rat.one_mul] at hm
private theorem rat_div_le_nat {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) : (a : Rat) / (b : Rat) ≤ (c : Rat) := by
  rw [rat_div_le_iff (rat_natCast_lt_natCast.mpr hb), ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr h
private theorem finSum_fin2 {f : Fin 2 → Nat} : finSum f = f 0 + f 1 := by rw [finSum_finSucc, finSum_fin1]; rfl
private theorem finSum_fin3 {f : Fin 3 → Nat} : finSum f = f 0 + (f 1 + f 2) := by
  rw [finSum_finSucc, finSum_finSucc, finSum_fin1]; rfl
private theorem finSum_fin4 {f : Fin 4 → Nat} : finSum f = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [finSum_finSucc, finSum_finSucc, finSum_finSucc, finSum_fin1]; rfl
private theorem typedRowLeaf_of_fp {qNum qDen L0 rhsNum rhsDen L : Nat} {outS : Int} (hqd : 0 < qDen) (hrd : 0 <
    rhsDen) (hL0 : L0 ≤ L) (hmax_out : (0 : Int) ≤ (L0 : Int) + outS) {terms : List (Nat × Nat × Nat)} {lhs rhsW :
    Rat} (hcheck : fpWeightedRowCheck qNum qDen L0 terms rhsNum rhsDen outS = true) (hin : terms.all (fun t => decide
    (0 < t.2.1 ∧ t.2.2 ≤ L0)) = true) (hlhs : lhs ≤ listRatSum (terms.map fun (cn, cd, iS) => ((cn : Rat) / (cd :
    Rat)) * ((qNum : Rat) / (qDen : Rat)) ^ (L - iS))) (hrhs : (rhsNum : Rat) / (rhsDen : Rat) ≤ rhsW) : lhs ≤ rhsW *
    ((qNum : Rat) / (qDen : Rat)) ^ ((L : Int) + outS).toNat :=
  Rat.le_trans hlhs (Rat.le_trans (fpWeightedRowCheck_sound qNum qDen L0 terms rhsNum rhsDen outS L hqd hrd hL0
    hmax_out hcheck (fun cn cd iS hm => of_decide_eq_true (List.all_eq_true.mp hin (cn, cd, iS) hm)))
    (Rat.mul_le_mul_of_nonneg_right hrhs (Rat.pow_nonneg (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      (rat_natCast_lt_natCast.mpr hqd)))))
private theorem typedRowX_of_fp {qNum qDen L0 L : Nat} {outS : Int} (hqd : 0 < qDen) (hL0 : L0 ≤ L) (hmax_out : (0 :
    Int) ≤ (L0 : Int) + outS) {terms : List (Nat × Nat × Nat)} {lhs : Rat} (hcheck : fpWeightedRowCheck qNum qDen L0
    terms 1 1 outS = true) (hin : terms.all (fun t => decide (0 < t.2.1 ∧ t.2.2 ≤ L0)) = true) (hlhs : lhs ≤
    listRatSum (terms.map fun (cn, cd, iS) => ((cn : Rat) / (cd : Rat)) * ((qNum : Rat) / (qDen : Rat)) ^ (L - iS))) :
    lhs ≤ ((qNum : Rat) / (qDen : Rat)) ^ ((L : Int) + outS).toNat := by
  have h1c : ((1 : Nat) : Rat) = 1 := rfl
  rw [← Rat.one_mul (((qNum : Rat) / (qDen : Rat)) ^ ((L : Int) + outS).toNat)]
  exact typedRowLeaf_of_fp hqd (by decide) hL0 hmax_out hcheck hin hlhs
    (Rat.le_trans (rat_div_le_nat (c := 1) (by decide) (by decide)) (by rw [h1c]; exact Rat.le_refl))
private theorem fp_cons_step {L0 lamNum lamDen mNum mDen MCut G0 W : Nat} {prod cons : List (Nat × Nat × Int)} (hden :
    0 < lamDen) (hnum : 0 < lamNum) (hmd : 0 < mDen) (hG0 : 0 < G0) (hW : (MCut : Rat) < (G0 : Rat) * ((lamDen : Rat)
    / (lamNum : Rat)) ^ W) (hslack : consCoeffSum cons * mDen ≤ mNum * MCut) (hchk : fpShiftConsCheck lamNum lamDen
    prod cons mNum mDen = true) (hprod : ∀ t ∈ prod, (0 : Int) ≤ (W : Int) - t.2.2) (hcons_nn : ∀ t ∈ cons, (0 : Int)
    ≤ t.2.2) (hcons_L0 : ∀ t ∈ cons, L0 ≤ W + t.2.2.toNat) : listSum prod (fun t => t.1 * gateCount t.2.1 G0 lamNum
    lamDen ((W : Int) - t.2.2).toNat) ≤ listSum cons (fun t => if L0 ≤ W + t.2.2.toNat then t.1 * gateCount t.2.1 G0
    lamNum lamDen (W + t.2.2.toNat) else 0) := by
  have hfp := Nat.le_trans (Nat.le_add_right _ 0)
    (fpShiftConsCheck_sound lamNum lamDen prod cons mNum mDen G0 W 0 hden hnum hmd hG0 hchk
      (fun c m s hm => by have := hprod (c, m, s) hm; dsimp only at this; omega)
      (fun c m s hm => by have := hcons_nn (c, m, s) hm; dsimp only at this; omega) (by
        rw [Nat.add_zero]
        exact Rat.le_trans (by
          rw [Rat.div_def, Rat.mul_comm (mNum : Rat), Rat.mul_assoc, Rat.mul_comm (mDen : Rat)⁻¹,
            ← Rat.div_def, rat_le_div_iff (rat_natCast_lt_natCast.mpr hmd), ← Rat.natCast_mul, ← Rat.natCast_mul]
          exact Rat.natCast_le_natCast.mpr hslack) (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hW)
            (rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le mNum)) (rat_natCast_lt_natCast.mpr hmd)))))
  refine Nat.le_trans hfp (Nat.le_of_eq (listSum_congr fun t ht => ?_))
  have hnn := hcons_nn t ht; dsimp only
  rw [show ((W : Int) + t.2.2).toNat = W + t.2.2.toNat from by omega]; simp only [hcons_L0 t ht, ↓reduceIte]
private theorem listSum_cons2 {α : Type} (f : α → Nat) (a b : α) : listSum [a, b] f = f a + f b := by
  simp [listSum_cons, listSum_nil]
private theorem listSum_cons3 {α : Type} (f : α → Nat) (a b c : α) : listSum [a, b, c] f = f a + (f b + f c) := by
  simp [listSum_cons, listSum_nil]
private theorem listSum_cons4 {α : Type} (f : α → Nat) (a b c d : α) : listSum [a, b, c, d] f = (f a + (f b + f c)) +
    f d := by simp only [listSum_cons, listSum_nil, Nat.add_zero]; omega
private theorem listSum_cons5 {α : Type} (f : α → Nat) (a b c d e : α) : listSum [a, b, c, d, e] f = f a + (f b + (f c
    + (f d + f e))) := by simp [listSum_cons, listSum_nil]
private theorem ite_one_mul (c : Prop) [Decidable c] (x : Nat) : (if c then 1 * x else 0) = (if c then x else 0)
    := by split <;> simp [Nat.one_mul]
private theorem ite_two_mul (c : Prop) [Decidable c] (x : Nat) : (if c then 2 * x else 0) = (if c then x else 0) + (if
    c then x else 0) := by split <;> omega
private theorem listSum_cons_map (L0 G0 lamNum lamDen W : Nat) (l : List (Nat × Nat × Nat)) : listSum (l.map fun t =>
    (t.1, t.2.1, Int.ofNat t.2.2)) (fun t => if L0 ≤ W + t.2.2.toNat then t.1 * gateCount t.2.1 G0 lamNum lamDen (W +
    t.2.2.toNat) else 0) = listSum l (fun t => if L0 ≤ W + t.2.2 then t.1 * gateCount t.2.1 G0 lamNum lamDen (W +
    t.2.2) else 0) := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a _ ih => simp only [List.map_cons, listSum_cons]; rw [show (Int.ofNat a.2.2).toNat = a.2.2 from rfl, ih]
private theorem fp_cons1_list {L0 lamNum lamDen mNum mDen MCut G0 W m1 : Nat} {s1 : Int} (cons : List (Nat × Nat ×
    Nat)) (hden : 0 < lamDen) (hnum : 0 < lamNum) (hmd : 0 < mDen) (hG0 : 0 < G0) (hW : (MCut : Rat) < (G0 : Rat) *
    ((lamDen : Rat) / (lamNum : Rat)) ^ W) (hslack : consCoeffSum (cons.map fun t => (t.1, t.2.1, Int.ofNat t.2.2)) *
    mDen ≤ mNum * MCut) (hchk : fpShiftConsCheck lamNum lamDen [(1, m1, s1)] (cons.map fun t => (t.1, t.2.1, Int.ofNat
    t.2.2)) mNum mDen = true) (hL0 : (L0 : Int) ≤ (W : Int) - s1 → ∀ t ∈ cons, L0 ≤ W + t.2.2) : (if (L0 : Int) ≤ (W :
    Int) - s1 then gateCount m1 G0 lamNum lamDen ((W : Int) - s1).toNat else 0) ≤ listSum cons (fun t => if L0 ≤ W +
    t.2.2 then t.1 * gateCount t.2.1 G0 lamNum lamDen (W + t.2.2) else 0) := by
  by_cases h1 : (L0 : Int) ≤ (W : Int) - s1
  · simp only [h1, ↓reduceIte]; exact Nat.le_trans (by
      simpa [listSum_cons, listSum_nil] using fp_cons_step (L0 := L0) hden hnum hmd hG0 hW hslack hchk
        (fun t hm => by simp at hm; rcases hm with rfl; dsimp only; omega)
        (fun t hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact Int.natCast_nonneg _)
        (fun t hm => by rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩; exact hL0 h1 x hx))
      (Nat.le_of_eq (listSum_cons_map L0 G0 lamNum lamDen W cons))
  · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
private theorem fp_cons2_list {L0 lamNum lamDen mNum mDen MCut G0 W mA mB : Nat} {sA sB : Int} (prodBoth : List (Nat ×
    Nat × Int)) (cons : List (Nat × Nat × Nat)) (hden : 0 < lamDen) (hnum : 0 < lamNum) (hmd : 0 < mDen) (hG0 : 0 <
    G0) (hW : (MCut : Rat) < (G0 : Rat) * ((lamDen : Rat) / (lamNum : Rat)) ^ W) (hord : (L0 : Int) ≤ (W : Int) - sB →
    (L0 : Int) ≤ (W : Int) - sA) (hslack : consCoeffSum (cons.map fun t => (t.1, t.2.1, Int.ofNat t.2.2)) * mDen ≤
    mNum * MCut) (hboth : prodBoth = [(1, mA, sA), (1, mB, sB)] ∨ prodBoth = [(1, mB, sB), (1, mA, sA)]) (hchkB :
    fpShiftConsCheck lamNum lamDen prodBoth (cons.map fun t => (t.1, t.2.1, Int.ofNat t.2.2)) mNum mDen = true) (hchkA
    : fpShiftConsCheck lamNum lamDen [(1, mA, sA)] (cons.map fun t => (t.1, t.2.1, Int.ofNat t.2.2)) mNum mDen = true)
    (hL0 : (L0 : Int) ≤ (W : Int) - sA → ∀ t ∈ cons, L0 ≤ W + t.2.2) : (if (L0 : Int) ≤ (W : Int) - sA then gateCount
    mA G0 lamNum lamDen ((W : Int) - sA).toNat else 0) + (if (L0 : Int) ≤ (W : Int) - sB then gateCount mB G0 lamNum
    lamDen ((W : Int) - sB).toNat else 0) ≤ listSum cons (fun t => if L0 ≤ W + t.2.2 then t.1 * gateCount t.2.1 G0
    lamNum lamDen (W + t.2.2) else 0) := by
  have hnn : ∀ t ∈ cons.map (fun t => (t.1, t.2.1, Int.ofNat t.2.2)), (0 : Int) ≤ t.2.2 :=
    fun t hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact Int.natCast_nonneg _
  rw [← listSum_cons_map L0 G0 lamNum lamDen W cons]; by_cases hB : (L0 : Int) ≤ (W : Int) - sB
  · have hA := hord hB; simp only [hA, hB, ↓reduceIte]
    have hfp := fp_cons_step hden hnum hmd hG0 hW hslack hchkB (fun t hm => by
      rcases hboth with rfl | rfl <;> simp at hm <;> rcases hm with rfl | rfl <;> dsimp only <;> omega)
      hnn (fun t hm => by rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩; exact hL0 hA x hx)
    rcases hboth with rfl | rfl <;> simp only [listSum_cons, listSum_nil, Nat.one_mul, Nat.add_zero] at hfp <;> omega
  · by_cases hA : (L0 : Int) ≤ (W : Int) - sA
    · simp only [hA, hB, ↓reduceIte]; simpa [listSum_cons, listSum_nil] using fp_cons_step hden hnum hmd hG0 hW
        hslack hchkA (fun t hm => by simp at hm; rcases hm with rfl; dsimp only; omega)
        hnn (fun t hm => by rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩; exact hL0 hA x hx)
    · simp only [hA, hB, ↓reduceIte]; exact Nat.zero_le _
private theorem th_half_eq_maj (n : Nat) : thFn n ((n + 1) / 2) = majFn n := funext fun x => by
  dsimp only [thFn, majFn, evalSym, thSpectrum, majSpectrum]
  by_cases h : n ≤ 2 * hammingWeight x <;>
    simp [h, show (n + 1) / 2 ≤ hammingWeight x ↔ n ≤ 2 * hammingWeight x from by omega]
private abbrev rq (a b : Nat) : Rat := (a : Rat) / (b : Rat)
private abbrev rowTermSum (inX inT tDim : Nat) (ht : 0 < tDim) (w : Fin tDim → Rat) (inXS : Fin inX → Nat) (inTS : Fin
    inT → Nat) (q : Rat) (L : Nat) (occ : Fin (inX + inT * tDim) → Nat) : Rat :=
  listRatSum ((List.finRange (inX + inT * tDim)).map fun p =>
    (occ p : Rat) * argWt ht w p * q ^ (L - argShift inXS inTS p))
private theorem sum_fin5_x3_t1 {L qNum qDen c0 c1 c2 c3 c4 s0 s1 s2 sT cn cd : Nat} (hcd : 0 < cd) (hcomb : (c3 * 1 *
    2500 + c4 * 1453 * 5) * cd = cn * (5 * 2500)) : rowTermSum 3 1 2 (by decide) (fnOfList 0 [rq 1 5, rq 1453 2500])
    (fnOfList 0 [s0, s1, s2]) (fnOfList 0 [sT]) (rq qNum qDen) L (fnOfList 0 [c0, c1, c2, c3, c4]) = rq c0 1 * rq qNum
    qDen ^ (L - s0) + rq c1 1 * rq qNum qDen ^ (L - s1) + rq c2 1 * rq qNum qDen ^ (L - s2) + rq cn cd * rq qNum qDen
    ^ (L - sT) := by
  let q := rq qNum qDen
  change (c0 : Rat) * 1 * q ^ (L - s0) + ((c1 : Rat) * 1 * q ^ (L - s1) + ((c2 : Rat) * 1 * q ^ (L - s2) +
    ((c3 : Rat) * rq 1 5 * q ^ (L - sT) + ((c4 : Rat) * rq 1453 2500 * q ^ (L - sT) + 0)))) = _
  rw [Rat.add_zero, ← Rat.add_mul _ _ (q ^ (L - sT)), rat_comb2_eq (by decide) (by decide) hcd hcomb,
    rat_mul_one_div_one (c0 : Rat), rat_mul_one_div_one (c1 : Rat), rat_mul_one_div_one (c2 : Rat)]
  simp only [q, Rat.add_assoc]
private theorem sum_fin5_x1_t2 {L qNum qDen c0 c1 c2 c3 c4 s0 sT0 sT1 n0 d0 n1 d1 cn0 cd0 cn1 cd1 : Nat} (hd0 : 0 <
    d0) (hd1 : 0 < d1) (hcd0 : 0 < cd0) (hcd1 : 0 < cd1) (hc01 : (c1 * n0 * d1 + c2 * n1 * d0) * cd0 = cn0 * (d0 *
    d1)) (hc23 : (c3 * n0 * d1 + c4 * n1 * d0) * cd1 = cn1 * (d0 * d1)) : rowTermSum 1 2 2 (by decide) (fnOfList 0 [rq
    n0 d0, rq n1 d1]) (fnOfList 0 [s0]) (fnOfList 0 [sT0, sT1]) (rq qNum qDen) L (fnOfList 0 [c0, c1, c2, c3, c4]) =
    rq c0 1 * rq qNum qDen ^ (L - s0) + rq cn0 cd0 * rq qNum qDen ^ (L - sT0) + rq cn1 cd1 * rq qNum qDen ^ (L - sT1)
    := by
  let q := rq qNum qDen
  change (c0 : Rat) * 1 * q ^ (L - s0) + ((c1 : Rat) * rq n0 d0 * q ^ (L - sT0) +
    ((c2 : Rat) * rq n1 d1 * q ^ (L - sT0) + ((c3 : Rat) * rq n0 d0 * q ^ (L - sT1) +
    ((c4 : Rat) * rq n1 d1 * q ^ (L - sT1) + 0)))) = _
  rw [Rat.add_zero, ← Rat.add_mul _ _ (q ^ (L - sT1)), rat_comb2_eq hd0 hd1 hcd1 hc23,
    ← Rat.add_assoc ((c1 : Rat) * _ * _), ← Rat.add_mul _ _ (q ^ (L - sT0)),
    rat_comb2_eq hd0 hd1 hcd0 hc01, rat_mul_one_div_one (c0 : Rat)]; simp only [q, Rat.add_assoc]
private theorem sfa7_t4 {a0 a1 a2 a3 cn cd : Nat} {w : Rat} (hcd : 0 < cd) (ha : (a0 * 615000 + a1 * 1032093 + a2 *
    615000 + a3 * 2064186) * cd = cn * 839100) : (a0 : Rat) * rq 6150 8391 * w + ((a1 : Rat) * rq 123 100 * w + ((a2 :
    Rat) * rq 6150 8391 * w + (a3 : Rat) * rq 246 100 * w)) = rq cn cd * w := by
  rw [← Rat.add_assoc ((a0 : Rat) * _ * _),
    ← Rat.add_assoc _ ((a2 : Rat) * _ * _), ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, rat_comb4_eq hcd ha]
private theorem sfa7_t4' {a0 a1 a2 a3 cn cd : Nat} {w y : Rat} (hcd : 0 < cd) (ha : (a0 * 615000 + a1 * 1032093 + a2 *
    615000 + a3 * 2064186) * cd = cn * 839100) : (a0 : Rat) * rq 6150 8391 * w + ((a1 : Rat) * rq 123 100 * w + ((a2 :
    Rat) * rq 6150 8391 * w + ((a3 : Rat) * rq 246 100 * w + y))) = rq cn cd * w + y := by
  rw [← Rat.add_assoc ((a2 : Rat) * _ * _),
    ← Rat.add_assoc ((a1 : Rat) * _ * _), ← Rat.add_assoc ((a0 : Rat) * _ * _), sfa7_t4 hcd ha]
private theorem sum_fin9_x1_t2_4 {L c0 a0 a1 a2 a3 b0 b1 b2 b3 s0 sT0 sT1 cn0 cd0 cn1 cd1 : Nat} (hcd0 : 0 < cd0)
    (hcd1 : 0 < cd1) (ha : (a0 * 615000 + a1 * 1032093 + a2 * 615000 + a3 * 2064186) * cd0 = cn0 * 839100) (hb : (b0 *
    615000 + b1 * 1032093 + b2 * 615000 + b3 * 2064186) * cd1 = cn1 * 839100) : rowTermSum 1 2 4 (by decide) (fnOfList
    0 [rq 6150 8391, rq 123 100, rq 6150 8391, rq 246 100]) (fnOfList 0 [s0]) (fnOfList 0 [sT0, sT1]) (rq 5001 5000) L
    (fnOfList 0 [c0, a0, a1, a2, a3, b0, b1, b2, b3]) = rq c0 1 * rq 5001 5000 ^ (L - s0) + rq cn0 cd0 * rq 5001 5000
    ^ (L - sT0) + rq cn1 cd1 * rq 5001 5000 ^ (L - sT1) := by
  let q := rq 5001 5000
  change (c0 : Rat) * 1 * q ^ (L - s0) + ((a0 : Rat) * rq 6150 8391 * q ^ (L - sT0) +
    ((a1 : Rat) * rq 123 100 * q ^ (L - sT0) + ((a2 : Rat) * rq 6150 8391 * q ^ (L - sT0) +
    ((a3 : Rat) * rq 246 100 * q ^ (L - sT0) + ((b0 : Rat) * rq 6150 8391 * q ^ (L - sT1) +
    ((b1 : Rat) * rq 123 100 * q ^ (L - sT1) + ((b2 : Rat) * rq 6150 8391 * q ^ (L - sT1) +
    ((b3 : Rat) * rq 246 100 * q ^ (L - sT1) + 0)))))))) = _
  rw [Rat.add_zero, sfa7_t4 hcd1 hb, sfa7_t4' hcd0 ha, rat_mul_one_div_one (c0 : Rat)]
  simp only [q, Rat.add_assoc]
private theorem sum_fin8_x4_t1_4 {L c0 c1 c2 c3 a0 a1 a2 a3 s0 s1 s2 s3 sT0 cn0 cd0 : Nat} (hcd0 : 0 < cd0) (ha : (a0
    * 615000 + a1 * 1032093 + a2 * 615000 + a3 * 2064186) * cd0 = cn0 * 839100) : rowTermSum 4 1 4 (by decide)
    (fnOfList 0 [rq 6150 8391, rq 123 100, rq 6150 8391, rq 246 100]) (fnOfList 0 [s0, s1, s2, s3]) (fnOfList 0 [sT0])
    (rq 5001 5000) L (fnOfList 0 [c0, c1, c2, c3, a0, a1, a2, a3]) = rq c0 1 * rq 5001 5000 ^ (L - s0) + (rq c1 1 * rq
    5001 5000 ^ (L - s1) + (rq c2 1 * rq 5001 5000 ^ (L - s2) + (rq c3 1 * rq 5001 5000 ^ (L - s3) + rq cn0 cd0 * rq
    5001 5000 ^ (L - sT0)))) := by
  let q := rq 5001 5000
  change (c0 : Rat) * 1 * q ^ (L - s0) + ((c1 : Rat) * 1 * q ^ (L - s1) + ((c2 : Rat) * 1 * q ^ (L - s2) +
    ((c3 : Rat) * 1 * q ^ (L - s3) + ((a0 : Rat) * rq 6150 8391 * q ^ (L - sT0) +
    ((a1 : Rat) * rq 123 100 * q ^ (L - sT0) + ((a2 : Rat) * rq 6150 8391 * q ^ (L - sT0) +
    ((a3 : Rat) * rq 246 100 * q ^ (L - sT0) + 0))))))) = _
  rw [Rat.add_zero, sfa7_t4 hcd0 ha, rat_mul_one_div_one (c0 : Rat), rat_mul_one_div_one (c1 : Rat),
    rat_mul_one_div_one (c2 : Rat), rat_mul_one_div_one (c3 : Rat)]
private def eq2U0X : Fin 1 → B2Form 5 :=
  fun _ => mdfaApply (.var 0) (.var 3) (.var 4) (.var 2) (b2Xor (.var 1) (.var 2)) 0
private def eq2U0T : Fin 2 → B2Form 5
  | 0 => mdfaApply (.var 0) (.var 3) (.var 4) (.var 2) (b2Xor (.var 1) (.var 2)) 1
  | 1 => mdfaApply (.var 0) (.var 3) (.var 4) (.var 2) (b2Xor (.var 1) (.var 2)) 2
private def eq2U0OccX : Fin 1 → Fin 5 → Nat := fun _ => fnOfList 0 [1, 1, 1, 0, 1]
private def eq2U0OccT : Fin 2 → Fin 5 → Nat | 0 => fnOfList 0 [1, 0, 0, 2, 1] | 1 => fnOfList 0 [2, 1, 2, 1, 2]
private theorem eq2U0_occ_ok : (∀ r i, b2FormOps.occCount (eq2U0X r) i = eq2U0OccX r i) ∧ (∀ k i, b2FormOps.occCount
    (eq2U0T k) i = eq2U0OccT k i) := by decide
private def eq2U1X : Fin 1 → B2Form 5 := fun _ => mdfaB2 0
private def eq2U1T : Fin 2 → B2Form 5 | 0 => mdfaB2 1 | 1 => mdfaB2 2
private def eq2U1OccX : Fin 1 → Fin 5 → Nat := fun _ => fnOfList 0 [1, 0, 1, 0, 1]
private def eq2U1OccT : Fin 2 → Fin 5 → Nat | 0 => fnOfList 0 [1, 2, 1, 0, 0] | 1 => fnOfList 0 [2, 1, 2, 1, 1]
private theorem eq2U1_occ_ok : (∀ r i, b2FormOps.occCount (eq2U1X r) i = eq2U1OccX r i) ∧ (∀ k i, b2FormOps.occCount
    (eq2U1T k) i = eq2U1OccT k i) := by decide
private theorem eq2_eval_ok :
    (∀ (xs : Fin 3 → Bool) (ts : Fin 1 → (Fin 2 → Bool)), (∀ _j : Fin 1, true = true) →
      let env := packArgs (by decide : 0 < 2) xs ts; true = true ∧
      finSum (fun r => (b2FormOps.eval (eq2U0X r) env).toNat) + 2 ^ 1 * ((b2FormOps.eval (eq2U0T 0) env).toNat +
          (xor (b2FormOps.eval (eq2U0T 0) env) (b2FormOps.eval (eq2U0T 1) env)).toNat) =
        finSum (fun i => (xs i).toNat) + finSum (fun j => (ts j 0).toNat + (xor (ts j 0) (ts j 1)).toNat)) ∧
    (∀ (xs : Fin 1 → Bool) (ts : Fin 2 → (Fin 2 → Bool)), (∀ _j : Fin 2, true = true) →
      let env := packArgs (by decide : 0 < 2) xs ts; true = true ∧
      finSum (fun r => (b2FormOps.eval (eq2U1X r) env).toNat) + 2 ^ 1 * ((b2FormOps.eval (eq2U1T 0) env).toNat +
          (xor (b2FormOps.eval (eq2U1T 0) env) (b2FormOps.eval (eq2U1T 1) env)).toNat) =
        finSum (fun i => (xs i).toNat) + finSum (fun j => (ts j 0).toNat + (xor (ts j 0) (ts j 1)).toNat)) := by
  refine ⟨fun xs ts _ => ⟨rfl, ?_⟩, fun xs ts _ => ⟨rfl, ?_⟩⟩
  · rw [finSum_fin1, finSum_fin3, finSum_fin1, show packArgs (by decide : 0 < 2) xs ts =
      fnOfList false [xs 0, xs 1, xs 2, ts 0 0, ts 0 1] from
        funext fun | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => by simp [packArgs, fnOfList]]
    cases xs 0 <;> cases xs 1 <;> cases xs 2 <;> cases ts 0 0 <;> cases ts 0 1 <;> rfl
  · rw [finSum_fin1, finSum_fin1, finSum_fin2, show packArgs (by decide : 0 < 2) xs ts =
      fnOfList false [xs 0, ts 0 0, ts 0 1, ts 1 0, ts 1 1] from
        funext fun | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => by simp [packArgs, fnOfList]]
    cases xs 0 <;> cases ts 0 0 <;> cases ts 0 1 <;> cases ts 1 0 <;> cases ts 1 1 <;> rfl
private def eq2W : Fin 2 → Rat := fnOfList 0 [rq 1 5, rq 1453 2500]
private abbrev eq2XS0 : Fin 3 → Nat := fnOfList 0 [24800, 12164, 19792]
private abbrev eq2TS0 : Fin 1 → Nat := fnOfList 0 [7456]
private abbrev eq2XS1 : Fin 1 → Nat := fnOfList 0 [34804]
private abbrev eq2TS1 : Fin 2 → Nat := fnOfList 0 [17452, 0]
private theorem eq2_rows_ok : (∀ L : Nat, 34804 ≤ L → rowTermSum 3 1 2 (by decide) eq2W eq2XS0 eq2TS0 (rq 20001 20000)
    L (eq2U0OccX 0) ≤ rq 20001 20000 ^ ((L : Int) + 9473).toNat ∧ rowTermSum 1 2 2 (by decide) eq2W eq2XS1 eq2TS1 (rq
    20001 20000) L (eq2U1OccX 0) ≤ rq 20001 20000 ^ ((L : Int) + (-8 : Int)).toNat) ∧ (∀ (k : Fin 2) (L : Nat), 34804
    ≤ L → rowTermSum 3 1 2 (by decide) eq2W eq2XS0 eq2TS0 (rq 20001 20000) L (eq2U0OccT k) ≤ eq2W k * rq 20001 20000 ^
    ((L : Int) + 31483).toNat ∧ rowTermSum 1 2 2 (by decide) eq2W eq2XS1 eq2TS1 (rq 20001 20000) L (eq2U1OccT k) ≤
    eq2W k * rq 20001 20000 ^ ((L : Int) + 21484).toNat) := by
  have hz : ∀ d : Nat, rq 0 d = 0 := fun d => by
    have : ((0 : Nat) : Rat) = 0 := rfl; rw [rq, Rat.div_def, this, Rat.zero_mul]
  refine ⟨fun L hL => ⟨?_, ?_⟩, fun k L hL => match k with | ⟨0, _⟩ => ⟨?_, ?_⟩ | ⟨1, _⟩ => ⟨?_, ?_⟩⟩
  · refine typedRowX_of_fp (by decide) hL (by decide) eq2_partB_cert.2.1 (by decide) (by
      dsimp only [eq2U0OccX, eq2W]; rw [sum_fin5_x3_t1 (cn := 1453) (cd := 2500) (by decide) (by decide)]
      simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl)
  · refine typedRowX_of_fp (by decide) hL (by decide) eq2_partB_cert.2.2.2.2.1 (by decide) (by
      dsimp only [eq2U1OccX, eq2W]; rw [sum_fin5_x1_t2 (hd0 := by decide) (hd1 := by decide) (cn0 := 1453)
        (cd0 := 2500) (cn1 := 1453) (cd1 := 2500) (by decide) (by decide) (by decide) (by decide)]
      simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl)
  · refine typedRowLeaf_of_fp (by decide) (by decide) hL (by decide) eq2_partB_cert.2.2.1 (by decide) (by
      dsimp only [eq2U0OccT, eq2W]; rw [sum_fin5_x3_t1 (cn := 2453) (cd := 2500) (by decide) (by decide)]
      simp only [List.map, listRatSum, hz 1, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl) Rat.le_refl
  · refine typedRowLeaf_of_fp (by decide) (by decide) hL (by decide) eq2_partB_cert.2.2.2.2.2.1 (by decide) (by
      dsimp only [eq2U1OccT, eq2W]; rw [sum_fin5_x1_t2 (hd0 := by decide) (hd1 := by decide) (cn0 := 2453)
        (cd0 := 2500) (cn1 := 0) (cd1 := 2500) (by decide) (by decide) (by decide) (by decide)]
      simp only [List.map, listRatSum, hz 2500, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl) Rat.le_refl
  · refine typedRowLeaf_of_fp (by decide) (by decide) hL (by decide) eq2_partB_cert.2.2.2.1 (by decide) (by
      dsimp only [eq2U0OccT, eq2W]; rw [sum_fin5_x3_t1 (cn := 3406) (cd := 2500) (by decide) (by decide)]
      simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl) Rat.le_refl
  · refine typedRowLeaf_of_fp (by decide) (by decide) hL (by decide) eq2_partB_cert.2.2.2.2.2.2.1 (by decide) (by
      dsimp only [eq2U1OccT, eq2W]; rw [sum_fin5_x1_t2 (hd0 := by decide) (hd1 := by decide) (cn0 := 3406)
        (cd0 := 2500) (cn1 := 1953) (cd1 := 2500) (by decide) (by decide) (by decide) (by decide)]
      simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl) Rat.le_refl
private def eq2TVal : (Fin 2 → Bool) → Nat := fun ts => (ts 0).toNat + (xor (ts 0) (ts 1)).toNat
private def eq2U0 : TypedUnitSpec b2FormOps 2 (by decide) eq2TVal (fun _ => true) :=
  { mult := 2945, inX := 3, inT := 1, outX := 1, outTCol := 1, inXShift := eq2XS0, inTShift := eq2TS0,
    outXShift := fnOfList 0 [9473], outTShift := 31483, templateX := eq2U0X, templateT := eq2U0T, occX := eq2U0OccX,
    occT := eq2U0OccT, templateX_occ := eq2U0_occ_ok.1, templateT_occ := eq2U0_occ_ok.2,
    template_eval := eq2_eval_ok.1 }
private def eq2U1 : TypedUnitSpec b2FormOps 2 (by decide) eq2TVal (fun _ => true) :=
  { mult := 7055, inX := 1, inT := 2, outX := 1, outTCol := 1, inXShift := eq2XS1, inTShift := eq2TS1,
    outXShift := fnOfList 0 [-8], outTShift := 21484, templateX := eq2U1X, templateT := eq2U1T, occX := eq2U1OccX,
    occT := eq2U1OccT, templateX_occ := eq2U1_occ_ok.1, templateT_occ := eq2U1_occ_ok.2,
    template_eval := eq2_eval_ok.2 }
private def eq2TDecode : Fin 2 → B2Form 2 := fnOfList (.const false) [.var 0, b2Xor (.var 0) (.var 1)]
/-- Certified `Eq. (2)` weighted `(X, T)`-wire `TypedCSA` schedule over `B_2` (`p = 500/1529`). -/
def eq2CSA : TypedCSA :=
  { ops := b2FormOps, tDim := 2, htDim := by decide, tOutLen := 2, tOutScale := 1, htOutScale := by decide,
    tWeight := eq2W, htWeight_nn := fun | ⟨0,_⟩ | ⟨1,_⟩ => rat_div_nonneg (by decide) (by decide),
    tVal := eq2TVal, InvT := fun _ => true, htPadInv := rfl, htPadZero := rfl, tDecode := eq2TDecode,
    tDecode_eval := fun ts _ => by rw [finSum_fin2]; cases ts 0 <;> cases ts 1 <;> rfl,
    tDecode_leaf := fun
      | ⟨0, _⟩ => by
        change (1 : Rat) * rq 1 5 + ((0 : Rat) * rq 1453 2500 + 0) ≤ ((1 : Nat) : Rat)
        rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]; exact rat_div_le_nat (by decide) (by decide)
      | ⟨1, _⟩ => by
        change ((1 : Nat) : Rat) * rq 1 5 + (((1 : Nat) : Rat) * rq 1453 2500 + 0) ≤ ((1 : Nat) : Rat)
        rw [Rat.add_zero, rat_comb2_eq (c0:=1) (c1:=1) (n0:=1) (d0:=5) (n1:=1453) (d1:=2500)
          (cn:=1953) (cd:=2500) (by decide) (by decide) (by decide) (by decide)]
        exact rat_div_le_nat (by decide) (by decide),
    L0 := 34804, wInit := 0, hwInit_le_L0 := by decide, maxOutShift := 31483, topExp := 35000, unitMax := 64,
    qNum := 20001, qDen := 20000, lamNum := 31250511, lamDen := 31250000, MCut := 16, C2 := 64,
    unit := fun | false => eq2U0 | true => eq2U1, hqDen := by decide, hq_ge := by decide, hq_le2 := by decide,
    hlamDen := by decide, hlam_lt := by decide, hlam_le2 := by decide, hMCut := by decide, hMCut_lt_C2 := by decide,
    hMCut_topExp := all5_wirepool_fp_certs.1.2.2.1, hunitMax := unitMax_of_fp (by decide) (by decide) (by decide),
    hqPow_init := by rw [Rat.pow_zero]; exact Rat.le_refl,
    hC2_drain := rat_div_mul_drain (by decide : 0 < 5) (by decide : 320 ≤ 5 * 64)
      (by decide) all5_wirepool_fp_certs.1.2.2.2,
    hinX_le := fun b i => by cases b <;> (revert i; decide), hinT_le := fun b j => by cases b <;> (revert j; decide),
    houtX_bounds := fun b r => by cases b <;> (revert r; decide), houtT_bounds := fun b => by cases b <;> decide,
    houtTCol_le := fun b => by cases b <;> decide,
    htopoX := fun bv bu r i => by cases bv <;> cases bu <;> (revert r i; decide),
    htopoT := fun bv bu j => by cases bv <;> cases bu <;> exact Or.inl (by decide),
    hinitNoProdX := fun b r => by cases b <;> (revert r; decide),
    hinitDrainX := fun n G0 _ hdn => drain_of_term0 (by decide) (by decide) (by decide : 1 ≤ 7055) hdn (by
      have heq := finSum_fin1 (f := fun i : Fin 1 =>
        if 0 + eq2U1.inXShift i = 34804 then gateCount 7055 G0 31250511 31250000 34804 else 0)
      simp only [show 0 + eq2U1.inXShift (0 : Fin 1) = 34804 from rfl, ↓reduceIte] at heq
      dsimp only [eq2U1] at heq ⊢; rw [heq]; omega),
    hrowX := fun | false, ⟨0,_⟩, L, hL => (eq2_rows_ok.1 L hL).1 | true, ⟨0,_⟩, L, hL => (eq2_rows_ok.1 L hL).2,
    hrowT := fun b k L hL => b.casesOn (eq2_rows_ok.2 k L hL).1 (eq2_rows_ok.2 k L hL).2,
    hconsX := fun G0 W _ hG0 hW _ _ => by
      dsimp only [eq2U0, eq2U1, fnOfList]; rw [finSum_fin1, finSum_fin1, finSum_fin3, finSum_fin1]
      have h := fp_cons2_list (L0 := 34804) (mA := 7055) (mB := 2945) (sA := -8) (sB := 9473)
        [(1, 2945, 9473), (1, 7055, -8)] [(1, 2945, 24800), (1, 2945, 12164), (1, 2945, 19792), (1, 7055, 34804)]
        (by decide) (by decide) (by decide) hG0 hW (fun _ => by omega) (by decide) (Or.inr rfl)
        eq2_partB_cert.2.2.2.2.2.2.2.1 (by decide)
        (fun _ t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> (dsimp only; omega))
      rw [listSum_cons4] at h; dsimp only at h; simp only [ite_one_mul] at h; rw [Nat.add_comm] at h; exact h,
    hconsT := fun G0 W _ hG0 hW _ => by
      dsimp only [eq2U0, eq2U1, fnOfList]; rw [finSum_fin1, finSum_fin2]
      have h := fp_cons2_list (L0 := 34804) (mA := 7055) (mB := 2945) (sA := 21484) (sB := 31483)
        [(1, 2945, 31483), (1, 7055, 21484)] [(1, 2945, 7456), (1, 7055, 17452), (1, 7055, 0)]
        (by decide) (by decide) (by decide) hG0 hW (fun _ => by omega) (by decide) (Or.inr rfl)
        eq2_partB_cert.2.2.2.2.2.2.2.2 (by decide)
        (fun _ t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> (dsimp only; omega))
      rw [listSum_cons3] at h; dsimp only at h; simp only [ite_one_mul] at h; rw [Nat.add_comm] at h; exact h }
private def sfa5W : Fin 2 → Rat := fnOfList 0 [rq 12 5, rq 12 5]
private def sfa5TVal : (Fin 2 → Bool) → Nat := fun ts => (ts 0).toNat + (ts 1).toNat
private def sfa5InvT : (Fin 2 → Bool) → Bool := fun ts => (!ts 0) || ts 1
private def sfa5TDecode : Fin 2 → B0Form 2 := fnOfList (.const false) [.var 0, .var 1]
private def sfa5U0X : Fin 1 → B0Form 5 := fun _ => sfa5B0 0
private def sfa5U0T : Fin 2 → B0Form 5 | 0 => sfa5B0 1 | 1 => sfa5B0 2
private def sfa5U0OccX : Fin 1 → Fin 5 → Nat := fun _ => fnOfList 0 [4, 4, 4, 2, 2]
private def sfa5U0OccT : Fin 2 → Fin 5 → Nat | 0 => fnOfList 0 [2, 2, 1, 1, 1] | 1 => fnOfList 0 [2, 1, 2, 1, 1]
private def sfa5U1X : Fin 0 → B0Form 2 := fun r => Fin.elim0 r
private def sfa5U1T : Fin 2 → B0Form 2 | 0 => .and (.var 0) (.var 1) | 1 => .or (.var 0) (.var 1)
private def sfa5U1OccX : Fin 0 → Fin 2 → Nat := fun r => Fin.elim0 r
private def sfa5U1OccT : Fin 2 → Fin 2 → Nat := fun _ => fnOfList 0 [1, 1]
private theorem sfa5_eval_ok : (∀ (xs : Fin 1 → Bool) (ts : Fin 2 → (Fin 2 → Bool)), (∀ j : Fin 2, sfa5InvT (ts j) =
    true) → let env := packArgs (by decide : 0 < 2) xs ts; sfa5InvT (fun k => b0FormOps.eval (sfa5U0T k) env) = true ∧
      finSum (fun r => (b0FormOps.eval (sfa5U0X r) env).toNat) +
        2 ^ 1 * sfa5TVal (fun k => b0FormOps.eval (sfa5U0T k) env) =
        finSum (fun i => (xs i).toNat) + finSum (fun j => sfa5TVal (ts j))) ∧
    (∀ (xs : Fin 2 → Bool) (ts : Fin 0 → (Fin 2 → Bool)), (∀ j : Fin 0, sfa5InvT (ts j) = true) →
      let env := packArgs (by decide : 0 < 2) xs ts; sfa5InvT (fun k => b0FormOps.eval (sfa5U1T k) env) = true ∧
      finSum (fun r => (b0FormOps.eval (sfa5U1X r) env).toNat) +
        2 ^ 0 * sfa5TVal (fun k => b0FormOps.eval (sfa5U1T k) env) =
        finSum (fun i => (xs i).toNat) + finSum (fun j => sfa5TVal (ts j))) := by
  refine ⟨fun xs ts ht => ?_, fun xs ts _ => ?_⟩
  · have hpair : ∀ j : Fin 2, ((ts j 0 && ts j 1) = ts j 0) ∧ ((ts j 0 || ts j 1) = ts j 1) := fun j => by
      have hj := ht j; dsimp only [sfa5InvT] at hj; revert hj
      cases ts j 0 <;> cases ts j 1 <;> intro hj <;> (first | exact ⟨rfl, rfl⟩ | exact absurd hj (by decide))
    have henv : packArgs (by decide : 0 < 2) xs ts =
        fnOfList false [xs 0, ts 0 0 && ts 0 1, ts 0 0 || ts 0 1, ts 1 0 && ts 1 1, ts 1 0 || ts 1 1] := by
      rw [(hpair 0).1, (hpair 0).2, (hpair 1).1, (hpair 1).2]
      exact funext fun | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => by simp [packArgs, fnOfList]
    rcases sfa5B0_spec (xs 0) (ts 0 0) (ts 0 1) (ts 1 0) (ts 1 1) with ⟨hab, haob, hsum⟩
    refine ⟨?_, ?_⟩
    · dsimp only [sfa5InvT, sfa5U0T, b0FormOps]; rw [henv, hab, haob]
      match h4 : decide (4 ≤ (xs 0).toNat + (ts 0 0).toNat + (ts 0 1).toNat + (ts 1 0).toNat + (ts 1 1).toNat),
            h2 : decide (2 ≤ (xs 0).toNat + (ts 0 0).toNat + (ts 0 1).toNat + (ts 1 0).toNat + (ts 1 1).toNat) with
      | false, _ | true, true => rfl
      | true, false => have := of_decide_eq_true h4; have := of_decide_eq_false h2; omega
    · rw [finSum_fin1, finSum_fin2, sfa5TVal, sfa5TVal, sfa5TVal, finSum_fin1]
      dsimp only [sfa5U0X, sfa5U0T, b0FormOps]; rw [henv]; omega
  · have henv : packArgs (by decide : 0 < 2) xs ts = fnOfList false [xs 0, xs 1] :=
      funext fun | ⟨0,_⟩ | ⟨1,_⟩ => by simp [packArgs, fnOfList]
    dsimp only [sfa5InvT, sfa5U1X, sfa5U1T, sfa5TVal, b0FormOps]
    rw [finSum_finZero, finSum_finZero, finSum_fin2, henv]; cases xs 0 <;> cases xs 1 <;> decide
private abbrev sfa5XS0 : Fin 1 → Nat := fnOfList 0 [2049]
private abbrev sfa5TS0 : Fin 2 → Nat := fnOfList 0 [19187, 5702]
private abbrev sfa5XS1 : Fin 2 → Nat := fnOfList 0 [0, 0]
private def sfa5U0 : TypedUnitSpec b0FormOps 2 (by decide) sfa5TVal sfa5InvT :=
  { mult := 6861, inX := 1, inT := 2, outX := 1, outTCol := 1, inXShift := sfa5XS0, inTShift := sfa5TS0,
    outXShift := fnOfList 0 [58015], outTShift := 24509, templateX := sfa5U0X, templateT := sfa5U0T,
    occX := sfa5U0OccX, occT := sfa5U0OccT, templateX_occ := fun | ⟨0, _⟩ => sfa5B0_occ.1,
    templateT_occ := fun | ⟨0, _⟩ => sfa5B0_occ.2.1 | ⟨1, _⟩ => sfa5B0_occ.2.2, template_eval := sfa5_eval_ok.1 }
private def sfa5U1 : TypedUnitSpec b0FormOps 2 (by decide) sfa5TVal sfa5InvT :=
  { mult := 3139, inX := 2, inT := 0, outX := 0, outTCol := 0, inXShift := sfa5XS1, inTShift := fun j => Fin.elim0 j,
    outXShift := fun r => Fin.elim0 r, outTShift := -3646, templateX := sfa5U1X, templateT := sfa5U1T,
    occX := sfa5U1OccX, occT := sfa5U1OccT, templateX_occ := fun r => Fin.elim0 r,
    templateT_occ := fun k => by revert k; decide, template_eval := sfa5_eval_ok.2 }
private theorem sfa5_rows_ok : (∀ L : Nat, 19187 ≤ L → rowTermSum 1 2 2 (by decide) sfa5W sfa5XS0 sfa5TS0 (rq 20001
    20000) L (sfa5U0OccX 0) ≤ rq 20001 20000 ^ ((L : Int) + 58015).toNat) ∧ (∀ (k : Fin 2) (L : Nat), 19187 ≤ L →
    rowTermSum 1 2 2 (by decide) sfa5W sfa5XS0 sfa5TS0 (rq 20001 20000) L (sfa5U0OccT k) ≤ sfa5W k * rq 20001 20000 ^
    ((L : Int) + 24509).toNat ∧ rowTermSum 2 0 2 (by decide) sfa5W sfa5XS1 (fun j => Fin.elim0 j) (rq 20001 20000) L
    (sfa5U1OccT k) ≤ sfa5W k * rq 20001 20000 ^ ((L : Int) + (-3646 : Int)).toNat) := by
  refine ⟨fun L hL => ?_, fun k L hL => ⟨?_, ?_⟩⟩
  · refine typedRowX_of_fp (by decide) hL (by decide) sfa5_partB_cert.2.1 (by decide) (by
      dsimp only [sfa5U0OccX, sfa5W]; rw [sum_fin5_x1_t2 (n0:=12) (d0:=5) (n1:=12) (d1:=5) (cn0:=96) (cd0:=5)
        (cn1:=48) (cd1:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl)
  · refine typedRowLeaf_of_fp (by decide) (by decide) hL (by decide) sfa5_partB_cert.2.2.1 (by decide) (by
      match k with
      | ⟨0, _⟩ | ⟨1, _⟩ =>
        dsimp only [sfa5U0OccT, sfa5W]; rw [sum_fin5_x1_t2 (n0:=12) (d0:=5) (n1:=12) (d1:=5) (cn0:=36) (cd0:=5)
          (cn1:=24) (cd1:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl)
      (by match k with | ⟨0, _⟩ | ⟨1, _⟩ => exact Rat.le_refl)
  · refine typedRowLeaf_of_fp (by decide) (by decide) hL (by decide) sfa5_partB_cert.2.2.2.1 (by decide) (by
      dsimp only [sfa5U1OccT]; change ((1 : Nat) : Rat) * 1 * rq 20001 20000 ^ (L - 0) +
        (((1 : Nat) : Rat) * 1 * rq 20001 20000 ^ (L - 0) + 0) ≤ rq 2 1 * rq 20001 20000 ^ (L - 0) + 0
      rw [Rat.add_zero, Rat.mul_one, ← Rat.add_mul, Rat.add_zero, ← Rat.natCast_add 1 1]
      exact rat_le_of_eq (congrArg (· * rq 20001 20000 ^ (L - 0)) ((Rat.mul_one _).symm.trans (rat_mul_one_div_one _))))
      (by match k with | ⟨0, _⟩ | ⟨1, _⟩ => exact Rat.le_refl)
/-- Certified `SFA_5` weighted `(X, T)`-wire `TypedCSA` schedule over `B_0` (`p = 1000/4549`). -/
def sfa5CSA : TypedCSA :=
  { ops := b0FormOps, tDim := 2, htDim := by decide, tOutLen := 2, tOutScale := 3, htOutScale := by decide,
    tWeight := sfa5W, htWeight_nn := fun | ⟨0,_⟩ | ⟨1,_⟩ => rat_div_nonneg (by decide) (by decide),
    tVal := sfa5TVal, InvT := sfa5InvT, htPadInv := rfl, htPadZero := rfl, tDecode := sfa5TDecode,
    tDecode_eval := fun ts _ => by dsimp only [sfa5TDecode, sfa5TVal, b0FormOps, fnOfList]; rw [finSum_fin2]; rfl,
    tDecode_leaf := fun
      | ⟨0, _⟩ => by
        change (1 : Rat) * rq 12 5 + ((0 : Rat) * rq 12 5 + 0) ≤ ((3 : Nat) : Rat)
        rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]; exact rat_div_le_nat (by decide) (by decide)
      | ⟨1, _⟩ => by
        change (0 : Rat) * rq 12 5 + ((1 : Rat) * rq 12 5 + 0) ≤ ((3 : Nat) : Rat)
        rw [Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.add_zero]; exact rat_div_le_nat (by decide) (by decide),
    L0 := 19187, wInit := 19187, hwInit_le_L0 := by decide, maxOutShift := 58015, topExp := 20000, unitMax := 64,
    qNum := 20001, qDen := 20000, lamNum := 1000010993, lamDen := 1000000000, MCut := 16, C2 := 64,
    unit := fun | false => sfa5U0 | true => sfa5U1, hqDen := by decide, hq_ge := by decide, hq_le2 := by decide,
    hlamDen := by decide, hlam_lt := by decide, hlam_le2 := by decide, hMCut := by decide, hMCut_lt_C2 := by decide,
    hMCut_topExp := all5_wirepool_fp_certs.2.1.2.2.1, hunitMax := unitMax_of_fp (by decide) (by decide) (by decide),
    hqPow_init := Rat.le_trans (Rat.natCast_le_natCast.mpr (by decide : 1 ≤ 2)) all5_wirepool_fp_certs.2.1.2.1,
    hC2_drain := rat_div_mul_drain (by decide : 0 < 4) (by decide : 128 ≤ 4 * 64)
      (by decide) all5_wirepool_fp_certs.2.1.2.2.2,
    hinX_le := fun b i => by cases b <;> (revert i; decide),
    hinT_le := fun | false, j => by dsimp only [sfa5U0] at j ⊢; revert j; decide | true, j => Fin.elim0 j,
    houtX_bounds := fun | false, r => by dsimp only [sfa5U0] at r ⊢; revert r; decide | true, r => Fin.elim0 r,
    houtT_bounds := fun b => by cases b <;> decide, houtTCol_le := fun b => by cases b <;> decide,
    htopoX := fun | false, bu, r, i => by dsimp only [sfa5U0] at r; cases bu <;> (revert r i; decide)
                  | true, _, r, _ => Fin.elim0 r,
    htopoT := fun | false, _, _ => Or.inl (by decide)
                  | true, false, j => Or.inr (by dsimp only [sfa5U0] at j ⊢; revert j; decide)
                  | true, true, j => Fin.elim0 j,
    hinitNoProdX := fun | false, r => by dsimp only [sfa5U0] at r ⊢; revert r; decide | true, r => Fin.elim0 r,
    hinitDrainX := fun n G0 _ hdn => drain_of_term0 (by decide) (by decide) (by decide : 1 ≤ 3139) hdn (by
      have heq := finSum_fin2 (f := fun i : Fin 2 =>
        if 19187 + sfa5U1.inXShift i = 19187 then gateCount 3139 G0 1000010993 1000000000 19187 else 0)
      simp only [show 19187 + sfa5U1.inXShift (0 : Fin 2) = 19187 from rfl,
        show 19187 + sfa5U1.inXShift (1 : Fin 2) = 19187 from rfl, ↓reduceIte] at heq
      dsimp only [sfa5U1] at heq ⊢; rw [heq]; omega),
    hrowX := fun | false, ⟨0,_⟩, L, hL => sfa5_rows_ok.1 L hL | true, r, _, _ => Fin.elim0 r,
    hrowT := fun | false, k, L, hL => (sfa5_rows_ok.2 k L hL).1 | true, k, L, hL => (sfa5_rows_ok.2 k L hL).2,
    hconsX := fun G0 W _ hG0 hW _ _ => by
      dsimp only [sfa5U0, sfa5U1, fnOfList]; rw [finSum_fin1, finSum_finZero, Nat.add_zero, finSum_fin1, finSum_fin2]
      have h := fp_cons1_list (L0 := 19187) (m1 := 6861) (s1 := 58015) [(1, 6861, 2049), (2, 3139, 0)]
        (by decide) (by decide) (by decide) hG0 hW (by decide) sfa5_partB_cert.2.2.2.2.1
        (fun _ t ht => by simp at ht; rcases ht with rfl | rfl <;> (dsimp only; omega))
      rw [listSum_cons2] at h; dsimp only at h; rw [ite_one_mul, ite_two_mul] at h; exact h,
    hconsT := fun G0 W _ hG0 hW _ => by
      dsimp only [sfa5U0, sfa5U1, fnOfList]; rw [finSum_fin2, finSum_finZero, Nat.add_zero]
      have h := fp_cons2_list (L0 := 19187) (mA := 3139) (mB := 6861) (sA := -3646) (sB := 24509)
        [(1, 6861, 24509), (1, 3139, -3646)] [(1, 6861, 19187), (1, 6861, 5702)]
        (by decide) (by decide) (by decide) hG0 hW (fun _ => by omega) (by decide) (Or.inr rfl)
        sfa5_partB_cert.2.2.2.2.2 (by decide)
        (fun _ t ht => by simp at ht; rcases ht with rfl | rfl <;> (dsimp only; omega))
      rw [listSum_cons2] at h; dsimp only at h; simp only [ite_one_mul] at h; rw [Nat.add_comm] at h; exact h }
private def sfa7W : Fin 4 → Rat := fnOfList 0 [rq 6150 8391, rq 123 100, rq 6150 8391, rq 246 100]
private def sfa7TVal : (Fin 4 → Bool) → Nat := fun ts => (ts 0).toNat + (ts 1).toNat + (ts 2).toNat
private def sfa7InvT : (Fin 4 → Bool) → Bool :=
  fun ts => ((!ts 2) || ts 1) && ((!ts 1) || ts 0) && (ts 3 == xor (ts 0) (xor (ts 1) (ts 2)))
private def sfa7TDecode : Fin 3 → B0Form 4 | ⟨0, _⟩ => .var 0 | ⟨1, _⟩ => .var 1 | ⟨2, _⟩ => .var 2
private def sfa7U0X : Fin 1 → B0Form 9 := fun _ => sfa7B0 0
private def sfa7U0T : Fin 4 → B0Form 9 | 0 => sfa7B0 1 | 1 => sfa7B0 2 | 2 => sfa7B0 3 | 3 => sfa7B0 4
private def sfa7U0OccX : Fin 1 → Fin 9 → Nat := fun _ => fnOfList 0 [4, 0, 0, 0, 4, 0, 0, 0, 2]
private def sfa7U0OccT : Fin 4 → Fin 9 → Nat
  | 0 => fnOfList 0 [2, 2, 1, 0, 0, 1, 1, 0, 0] | 1 => fnOfList 0 [4, 2, 2, 2, 0, 1, 1, 1, 0]
  | 2 => fnOfList 0 [2, 0, 1, 2, 0, 0, 1, 1, 0] | 3 => fnOfList 0 [8, 4, 4, 4, 0, 2, 2, 2, 0]
private def sfa7U1X : Fin 1 → B0Form 8 := fun _ => sfa7PrimeB0 0
private def sfa7U1T : Fin 4 → B0Form 8
  | 0 => sfa7PrimeB0 1 | 1 => sfa7PrimeB0 2 | 2 => sfa7PrimeB0 3 | 3 => sfa7PrimeB0 4
private def sfa7U1OccX : Fin 1 → Fin 8 → Nat := fun _ => fnOfList 0 [8, 8, 8, 8, 0, 0, 0, 2]
private def sfa7U1OccT : Fin 4 → Fin 8 → Nat
  | 0 => fnOfList 0 [3, 3, 3, 3, 1, 1, 0, 0] | 1 => fnOfList 0 [6, 6, 6, 6, 1, 1, 1, 0]
  | 2 => fnOfList 0 [3, 3, 3, 3, 0, 1, 1, 0] | 3 => fnOfList 0 [12, 12, 12, 12, 2, 2, 2, 0]
private theorem sfa7_eval_ok : (∀ (xs : Fin 1 → Bool) (ts : Fin 2 → (Fin 4 → Bool)), (∀ j : Fin 2, sfa7InvT (ts j) =
    true) → let env := packArgs (by decide : 0 < 4) xs ts; sfa7InvT (fun k => b0FormOps.eval (sfa7U0T k) env) = true ∧
      finSum (fun r => (b0FormOps.eval (sfa7U0X r) env).toNat) + 2 ^ 1 * sfa7TVal (fun k =>
        b0FormOps.eval (sfa7U0T k) env) = finSum (fun i => (xs i).toNat) + finSum (fun j => sfa7TVal (ts j))) ∧
    (∀ (xs : Fin 4 → Bool) (ts : Fin 1 → (Fin 4 → Bool)), (∀ j : Fin 1, sfa7InvT (ts j) = true) →
      let env := packArgs (by decide : 0 < 4) xs ts; sfa7InvT (fun k => b0FormOps.eval (sfa7U1T k) env) = true ∧
      finSum (fun r => (b0FormOps.eval (sfa7U1X r) env).toNat) + 2 ^ 1 * sfa7TVal (fun k =>
        b0FormOps.eval (sfa7U1T k) env) = finSum (fun i => (xs i).toNat) + finSum (fun j => sfa7TVal (ts j))) := by
  have hinv_in : ∀ a : Fin 4 → Bool, sfa7InvT a = true → let wt := (a 0).toNat + (a 1).toNat + (a 2).toNat
      a 0 = decide (1 ≤ wt) ∧ a 1 = decide (2 ≤ wt) ∧ a 2 = decide (3 ≤ wt) ∧ a 3 = xor (a 0) (xor (a 1) (a 2)) :=
    fun a ha => by
      dsimp only [sfa7InvT] at ha; cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
        rw [h0, h1, h2, h3] at ha <;> (first | exact absurd ha (by decide) | exact ⟨rfl, rfl, rfl, rfl⟩)
  let mkQ : Nat → Fin 4 → Bool := fun wt => fun
    | ⟨0, _⟩ => decide (2 ≤ wt) | ⟨1, _⟩ => decide (4 ≤ wt)
    | ⟨2, _⟩ => decide (6 ≤ wt) | ⟨3, _⟩ => xor (decide (2 ≤ wt)) (xor (decide (4 ≤ wt)) (decide (6 ≤ wt)))
  have hinv_out : ∀ wt : Nat, sfa7InvT (mkQ wt) = true := fun wt => by
    dsimp only [sfa7InvT, mkQ]; by_cases h2 : 2 ≤ wt <;> by_cases h4 : 4 ≤ wt <;> by_cases h6 : 6 ≤ wt <;>
      simp [h2, h4, h6] <;> omega
  have hmkVec : ∀ {m : Nat} (g : Fin 5 → B0Form m) (u : Fin 4 → B0Form m) (env0 env1 : Fin m → Bool) (wt : Nat),
      u 0 = g 1 → u 1 = g 2 → u 2 = g 3 → u 3 = g 4 → env0 = env1 →
      (g 1).eval env1 = decide (2 ≤ wt) → (g 2).eval env1 = decide (4 ≤ wt) → (g 3).eval env1 = decide (6 ≤ wt) →
      (g 4).eval env1 = xor ((g 1).eval env1) (xor ((g 2).eval env1) ((g 3).eval env1)) →
      (fun k : Fin 4 => b0FormOps.eval (u k) env0) = mkQ wt :=
    fun g u _ _ _ e0 e1 e2 e3 heq h1 h2 h3 hx => funext fun
    | ⟨0,_⟩ => by dsimp only [b0FormOps]; change (u 0).eval _ = mkQ _ 0; rw [e0, heq, h1]
    | ⟨1,_⟩ => by dsimp only [b0FormOps]; change (u 1).eval _ = mkQ _ 1; rw [e1, heq, h2]
    | ⟨2,_⟩ => by dsimp only [b0FormOps]; change (u 2).eval _ = mkQ _ 2; rw [e2, heq, h3]
    | ⟨3,_⟩ => by dsimp only [b0FormOps]; change (u 3).eval _ = mkQ _ 3; rw [e3, heq, hx, h1, h2, h3]
  refine ⟨fun xs ts ht => ?_, fun xs ts ht => ?_⟩
  · rcases hinv_in (ts 0) (ht 0) with ⟨ha0, ha1, ha2, ha3⟩; rcases hinv_in (ts 1) (ht 1) with ⟨hb0, hb1, hb2, hb3⟩
    let wtA := (ts 0 0).toNat + (ts 0 1).toNat + (ts 0 2).toNat
    let wtB := (ts 1 0).toNat + (ts 1 1).toNat + (ts 1 2).toNat
    have henv : packArgs (by decide : 0 < 4) xs ts = fnOfList false [xs 0, decide (1 ≤ wtA), decide (2 ≤ wtA),
        decide (3 ≤ wtA), xor (ts 0 0) (xor (ts 0 1) (ts 0 2)), decide (1 ≤ wtB), decide (2 ≤ wtB), decide (3 ≤ wtB),
        xor (ts 1 0) (xor (ts 1 1) (ts 1 2))] := by
      rw [← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3]
      exact funext fun | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => by simp [packArgs, fnOfList]
    rcases sfa7B0_spec (xs 0) (ts 0 0) (ts 0 1) (ts 0 2) (ts 1 0) (ts 1 1) (ts 1 2) with ⟨hq1, hq2, hq3, hqx, hsum⟩
    refine ⟨hmkVec sfa7B0 sfa7U0T _ _ ((xs 0).toNat + wtA + wtB) rfl rfl rfl rfl henv hq1 hq2 hq3 hqx ▸
      hinv_out _, ?_⟩
    rw [finSum_fin1, finSum_fin1, finSum_fin2, sfa7TVal, sfa7TVal, sfa7TVal]
    dsimp only [sfa7U0X, sfa7U0T, b0FormOps]; rw [henv]; dsimp only [wtA, wtB]; omega
  · rcases hinv_in (ts 0) (ht 0) with ⟨ha0, ha1, ha2, ha3⟩
    let wtA := (ts 0 0).toNat + (ts 0 1).toNat + (ts 0 2).toNat
    have henv : packArgs (by decide : 0 < 4) xs ts = fnOfList false [xs 0, xs 1, xs 2, xs 3,
        decide (1 ≤ wtA), decide (2 ≤ wtA), decide (3 ≤ wtA), xor (ts 0 0) (xor (ts 0 1) (ts 0 2))] := by
      rw [← ha0, ← ha1, ← ha2, ← ha3]
      exact funext fun | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => by simp [packArgs, fnOfList]
    rcases sfa7PrimeB0_spec (xs 0) (xs 1) (xs 2) (xs 3) (ts 0 0) (ts 0 1) (ts 0 2) with ⟨hq1, hq2, hq3, hqx, hsum⟩
    refine ⟨hmkVec sfa7PrimeB0 sfa7U1T _ _ ((xs 0).toNat + (xs 1).toNat + (xs 2).toNat + (xs 3).toNat + wtA)
      rfl rfl rfl rfl henv hq1 hq2 hq3 hqx ▸ hinv_out _, ?_⟩
    rw [finSum_fin1, finSum_fin4, finSum_fin1, sfa7TVal, sfa7TVal]; dsimp only [sfa7U1X, sfa7U1T, b0FormOps]
    rw [henv]; dsimp only [wtA]; omega
private abbrev sfa7XS0 : Fin 1 → Nat := fnOfList 0 [7161]
private abbrev sfa7TS0 : Fin 2 → Nat := fnOfList 0 [5137, 1268]
private abbrev sfa7XS1 : Fin 4 → Nat := fnOfList 0 [9325, 9324, 9324, 9325]
private abbrev sfa7TS1 : Fin 1 → Nat := fnOfList 0 [0]
private def sfa7U0 : TypedUnitSpec b0FormOps 4 (by decide) sfa7TVal sfa7InvT :=
  { mult := 535, inX := 1, inT := 2, outX := 1, outTCol := 1, inXShift := sfa7XS0, inTShift := sfa7TS0,
    outXShift := fnOfList 0 [10580], outTShift := 6991, templateX := sfa7U0X, templateT := sfa7U0T,
    occX := sfa7U0OccX, occT := sfa7U0OccT, templateX_occ := fun | ⟨0, _⟩ => sfa7B0_occ.1,
    templateT_occ := (fun
      | ⟨0,_⟩ => sfa7B0_occ.2.1 | ⟨1,_⟩ => sfa7B0_occ.2.2.1
      | ⟨2,_⟩ => sfa7B0_occ.2.2.2.1 | ⟨3,_⟩ => sfa7B0_occ.2.2.2.2), template_eval := sfa7_eval_ok.1 }
private def sfa7U1 : TypedUnitSpec b0FormOps 4 (by decide) sfa7TVal sfa7InvT :=
  { mult := 465, inX := 4, inT := 1, outX := 1, outTCol := 1, inXShift := sfa7XS1, inTShift := sfa7TS1,
    outXShift := fnOfList 0 [11453], outTShift := 8259, templateX := sfa7U1X, templateT := sfa7U1T,
    occX := sfa7U1OccX, occT := sfa7U1OccT, templateX_occ := fun | ⟨0, _⟩ => sfa7PrimeB0_occ.1,
    templateT_occ := (fun
      | ⟨0,_⟩ => sfa7PrimeB0_occ.2.1 | ⟨1,_⟩ => sfa7PrimeB0_occ.2.2.1
      | ⟨2,_⟩ => sfa7PrimeB0_occ.2.2.2.1 | ⟨3,_⟩ => sfa7PrimeB0_occ.2.2.2.2), template_eval := sfa7_eval_ok.2 }
private theorem sfa7_rows_ok : (∀ L : Nat, 9325 ≤ L → rowTermSum 1 2 4 (by decide) sfa7W sfa7XS0 sfa7TS0 (rq 5001
    5000) L (sfa7U0OccX 0) ≤ rq 5001 5000 ^ ((L : Int) + 10580).toNat ∧ rowTermSum 4 1 4 (by decide) sfa7W sfa7XS1
    sfa7TS1 (rq 5001 5000) L (sfa7U1OccX 0) ≤ rq 5001 5000 ^ ((L : Int) + 11453).toNat) ∧ (∀ (k : Fin 4) (L : Nat),
    9325 ≤ L → rowTermSum 1 2 4 (by decide) sfa7W sfa7XS0 sfa7TS0 (rq 5001 5000) L (sfa7U0OccT k) ≤ sfa7W k * rq 5001
    5000 ^ ((L : Int) + 6991).toNat ∧ rowTermSum 4 1 4 (by decide) sfa7W sfa7XS1 sfa7TS1 (rq 5001 5000) L (sfa7U1OccT
    k) ≤ sfa7W k * rq 5001 5000 ^ ((L : Int) + 8259).toNat) := by
  have r9T : ∀ L (k : Fin 4) {c0 a0 a1 a2 a3 b0 b1 b2 b3 cn0 cd0 cn1 cd1 rhsN rhsD : Nat}, 9325 ≤ L →
      (0 < cd0 ∧ 0 < cd1 ∧ 0 < rhsD ∧
        (a0 * 615000 + a1 * 1032093 + a2 * 615000 + a3 * 2064186) * cd0 = cn0 * 839100 ∧
        (b0 * 615000 + b1 * 1032093 + b2 * 615000 + b3 * 2064186) * cd1 = cn1 * 839100 ∧
        [(c0, 1, 7161), (cn0, cd0, 5137), (cn1, cd1, 1268)].all (fun t => decide (0 < t.2.1 ∧ t.2.2 ≤ 9325)) = true) →
      sfa7U0OccT k = fnOfList 0 [c0, a0, a1, a2, a3, b0, b1, b2, b3] →
      fpWeightedRowCheck 5001 5000 9325 [(c0, 1, 7161), (cn0, cd0, 5137), (cn1, cd1, 1268)] rhsN rhsD 6991 = true →
      (rq rhsN rhsD ≤ sfa7W k) → rowTermSum 1 2 4 (by decide) sfa7W sfa7XS0 sfa7TS0 (rq 5001 5000) L (sfa7U0OccT k) ≤
        sfa7W k * rq 5001 5000 ^ ((L : Int) + 6991).toNat :=
    fun L k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL ⟨h0, h1, hrd, ha, hb, hin⟩ hocc hchk hrw => by
      refine typedRowLeaf_of_fp (by decide) hrd hL (by decide) hchk hin ?_ hrw
      rw [hocc]; dsimp only [sfa7W]; rw [sum_fin9_x1_t2_4 h0 h1 ha hb]
      simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl
  have r8T : ∀ L (k : Fin 4) {c0 c1 c2 c3 a0 a1 a2 a3 cn0 cd0 rhsN rhsD : Nat}, 9325 ≤ L →
      (0 < cd0 ∧ 0 < rhsD ∧ (a0 * 615000 + a1 * 1032093 + a2 * 615000 + a3 * 2064186) * cd0 = cn0 * 839100 ∧
        [(c0, 1, 9325), (c1, 1, 9324), (c2, 1, 9324), (c3, 1, 9325), (cn0, cd0, 0)].all
          (fun t => decide (0 < t.2.1 ∧ t.2.2 ≤ 9325)) = true) →
      sfa7U1OccT k = fnOfList 0 [c0, c1, c2, c3, a0, a1, a2, a3] → fpWeightedRowCheck 5001 5000 9325
        [(c0, 1, 9325), (c1, 1, 9324), (c2, 1, 9324), (c3, 1, 9325), (cn0, cd0, 0)] rhsN rhsD 8259 = true →
      (rq rhsN rhsD ≤ sfa7W k) → rowTermSum 4 1 4 (by decide) sfa7W sfa7XS1 sfa7TS1 (rq 5001 5000) L (sfa7U1OccT k) ≤
        sfa7W k * rq 5001 5000 ^ ((L : Int) + 8259).toNat :=
    fun L k _ _ _ _ _ _ _ _ _ _ _ _ hL ⟨h0, hrd, ha, hin⟩ hocc hchk hrw => by
      refine typedRowLeaf_of_fp (by decide) hrd hL (by decide) hchk hin ?_ hrw
      rw [hocc]; dsimp only [sfa7W]; rw [sum_fin8_x4_t1_4 h0 ha]
      simp only [List.map, listRatSum, Rat.add_zero]; exact Rat.le_refl
  let p := sfa7_partB_cert.2.2; let q := p.2.2.2.2.2
  refine ⟨fun L hL => ⟨?_, ?_⟩, fun k L hL => match k with
    | ⟨0, _⟩ => ⟨r9T L 0 hL (by decide) rfl p.1 Rat.le_refl, r8T L 0 hL (by decide) rfl q.1 Rat.le_refl⟩
    | ⟨1, _⟩ => ⟨r9T L 1 hL (by decide) rfl p.2.1 Rat.le_refl, r8T L 1 hL (by decide) rfl q.2.1 Rat.le_refl⟩
    | ⟨2, _⟩ => ⟨r9T L 2 hL (by decide) rfl p.2.2.1 Rat.le_refl, r8T L 2 hL (by decide) rfl q.2.2.1 Rat.le_refl⟩
    | ⟨3, _⟩ => ⟨r9T L 3 hL (by decide) rfl p.2.2.2.1 Rat.le_refl, r8T L 3 hL (by decide) rfl q.2.2.2.1 Rat.le_refl⟩⟩
  · refine typedRowX_of_fp (by decide) hL (by decide) sfa7_partB_cert.2.1 (by decide) ?_
    dsimp only [sfa7U0OccX, sfa7W]; rw [sum_fin9_x1_t2_4 (cn0 := 984) (cd0 := 100) (cn1 := 492) (cd1 := 100)
      (by decide) (by decide) (by decide) (by decide)]
    simp only [List.map, listRatSum, Rat.add_zero, Rat.add_assoc]; exact Rat.le_refl
  · refine typedRowX_of_fp (by decide) hL (by decide) sfa7_partB_cert.2.2.2.2.2.2.1 (by decide) ?_
    dsimp only [sfa7U1OccX, sfa7W]; rw [sum_fin8_x4_t1_4 (cn0 := 492) (cd0 := 100) (by decide) (by decide)]
    simp only [List.map, listRatSum, Rat.add_zero]; exact Rat.le_refl
/-- Certified `SFA_7` weighted `(X, T)`-wire `TypedCSA` schedule over `B_0` (`p = 500/2269`). -/
def sfa7CSA : TypedCSA :=
  { ops := b0FormOps, tDim := 4, htDim := by decide, tOutLen := 3, tOutScale := 2, htOutScale := by decide,
    tWeight := sfa7W, htWeight_nn := fun | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩ => rat_div_nonneg (by decide) (by decide),
    tVal := sfa7TVal, InvT := sfa7InvT, htPadInv := rfl, htPadZero := rfl, tDecode := sfa7TDecode,
    tDecode_eval := fun ts _ => by dsimp only [sfa7TDecode, sfa7TVal, b0FormOps]; rw [finSum_fin3, Nat.add_assoc]; rfl,
    tDecode_leaf := fun
      | ⟨0,_⟩ => by
        change (1 : Rat) * rq 6150 8391 + ((0 : Rat) * rq 123 100 + ((0 : Rat) * rq 6150 8391 +
          ((0 : Rat) * rq 246 100 + 0))) ≤ ((2 : Nat) : Rat)
        simp only [Rat.one_mul, Rat.zero_mul, Rat.add_zero]; exact rat_div_le_nat (by decide) (by decide)
      | ⟨1,_⟩ => by
        change (0 : Rat) * rq 6150 8391 + ((1 : Rat) * rq 123 100 + ((0 : Rat) * rq 6150 8391 +
          ((0 : Rat) * rq 246 100 + 0))) ≤ ((2 : Nat) : Rat)
        simp only [Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add]; exact rat_div_le_nat (by decide) (by decide)
      | ⟨2,_⟩ => by
        change (0 : Rat) * rq 6150 8391 + ((0 : Rat) * rq 123 100 + ((1 : Rat) * rq 6150 8391 +
          ((0 : Rat) * rq 246 100 + 0))) ≤ ((2 : Nat) : Rat)
        simp only [Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add]; exact rat_div_le_nat (by decide) (by decide),
    L0 := 9325, wInit := 0, hwInit_le_L0 := by decide, maxOutShift := 11453, topExp := 10000, unitMax := 256,
    qNum := 5001, qDen := 5000, lamNum := 100004407, lamDen := 100000000, MCut := 80, C2 := 256,
    unit := fun | false => sfa7U0 | true => sfa7U1, hqDen := by decide, hq_ge := by decide, hq_le2 := by decide,
    hlamDen := by decide, hlam_lt := by decide, hlam_le2 := by decide, hMCut := by decide, hMCut_lt_C2 := by decide,
    hMCut_topExp := all5_wirepool_fp_certs.2.2.1.2.2.1, hunitMax := unitMax_of_fp (by decide) (by decide) (by decide),
    hqPow_init := by rw [Rat.pow_zero]; exact Rat.le_refl,
    hC2_drain := rat_div_mul_drain (by decide : 0 < 6) (by decide : 6 * 256 ≤ 6 * 256) (by decide)
      (Rat.le_trans all5_wirepool_fp_certs.2.2.1.2.2.2 (Rat.mul_le_mul_of_nonneg_right
        (rat_div_le_nat (by decide) (by decide)) (Rat.pow_nonneg (rat_div_nonneg
          (Rat.natCast_le_natCast.mpr (Nat.zero_le 100000000)) (rat_natCast_lt_natCast.mpr (by decide)))))),
    hinX_le := fun b i => by cases b <;> (revert i; decide), hinT_le := fun b j => by cases b <;> (revert j; decide),
    houtX_bounds := fun b r => by cases b <;> (revert r; decide), houtT_bounds := fun b => by cases b <;> decide,
    houtTCol_le := fun b => by cases b <;> decide,
    htopoX := fun bv bu r i => by cases bv <;> cases bu <;> (revert r i; decide),
    htopoT := fun bv bu j => by cases bv <;> cases bu <;> exact Or.inl (by decide),
    hinitNoProdX := fun b r => by cases b <;> (revert r; decide),
    hinitDrainX := fun n G0 _ hdn => drain_of_term0 (by decide) (by decide) (by decide : 1 ≤ 465) hdn (by
      have heq := finSum_finSucc (f := fun i : Fin 4 =>
        if 0 + sfa7U1.inXShift i = 9325 then gateCount 465 G0 100004407 100000000 9325 else 0)
      simp only [show 0 + sfa7U1.inXShift (0 : Fin 4) = 9325 from rfl, ↓reduceIte] at heq
      dsimp only [sfa7U1] at heq ⊢; rw [heq]; omega),
    hrowX := fun | false, ⟨0,_⟩, L, hL => (sfa7_rows_ok.1 L hL).1 | true, ⟨0,_⟩, L, hL => (sfa7_rows_ok.1 L hL).2,
    hrowT := fun | false, k, L, hL => (sfa7_rows_ok.2 k L hL).1 | true, k, L, hL => (sfa7_rows_ok.2 k L hL).2,
    hconsX := fun G0 W _ hG0 hW _ _ => by
      dsimp only [sfa7U0, sfa7U1, fnOfList]; rw [finSum_fin1, finSum_fin1, finSum_fin1, finSum_fin4]
      have h := fp_cons2_list (L0 := 9325) (mA := 535) (mB := 465) (sA := 10580) (sB := 11453)
        [(1, 535, 10580), (1, 465, 11453)]
        [(1, 535, 7161), (1, 465, 9325), (1, 465, 9324), (1, 465, 9324), (1, 465, 9325)]
        (by decide) (by decide) (by decide) hG0 hW (fun _ => by omega) (by decide) (Or.inl rfl)
        sfa7_partB_cert.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        (fun _ t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
      rw [listSum_cons5] at h; dsimp only at h; simp only [ite_one_mul] at h; exact h,
    hconsT := fun G0 W _ hG0 hW _ => by
      dsimp only [sfa7U0, sfa7U1, fnOfList]; rw [finSum_fin2, finSum_fin1]
      have h := fp_cons2_list (L0 := 9325) (mA := 535) (mB := 465) (sA := 6991) (sB := 8259)
        [(1, 535, 6991), (1, 465, 8259)] [(1, 535, 5137), (1, 535, 1268), (1, 465, 0)]
        (by decide) (by decide) (by decide) hG0 hW (fun _ => by omega) (by decide) (Or.inl rfl)
        sfa7_partB_cert.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
        (fun _ t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> (dsimp only; omega))
      rw [listSum_cons3] at h; dsimp only at h; simp only [ite_one_mul] at h; rw [← Nat.add_assoc] at h; exact h }
private theorem sym_upper_slice (csa : TypedCSA) (a b a' b' : Nat) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hL0 : csa.L0 ≤
    csa.topExp) (hco : (b + 1) * a' ≤ b' * a) (hr : rq csa.qNum csa.qDen ^ a ≤ rq csa.lamNum csa.lamDen ^ b) : ∃ C :
    Nat, (∀ n j : Nat, ∃ φ : csa.ops.Form n, csa.ops.eval φ = countingBitFn n j ∧ (csa.ops.leafSize φ) ^ a' ≤ C * n ^
    b') ∧ (∀ n t : Nat, ∃ φ : csa.ops.Form n, csa.ops.eval φ = thFn n t ∧ (csa.ops.leafSize φ) ^ a' ≤ C * n ^ b') ∧ (∀
    n : Nat, ∃ φ : csa.ops.Form n, csa.ops.eval φ = majFn n ∧ (csa.ops.leafSize φ) ^ a' ≤ C * n ^ b') :=
  let ⟨C0, _, hcn, hth⟩ := cn_th_maj_upper_of_typedCSA csa a b ha hL0 hr
  ⟨C0 ^ a', fun n j => let ⟨φ, hev, _, hp⟩ := hcn n j; ⟨φ, hev, hp a' b' ha' hco⟩,
    fun n t => let ⟨φ, hev, _, hp⟩ := hth n t; ⟨φ, hev, hp a' b' ha' hco⟩,
    fun n => let ⟨φ, hev, _, hp⟩ := hth n ((n + 1) / 2); ⟨φ, hev.trans (th_half_eq_maj n), hp a' b' ha' hco⟩⟩
private theorem eq2_slice : ∃ C : Nat, (∀ n j : Nat, ∃ φ : B2Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^ 50
    ≤ C * n ^ 153) ∧ (∀ n t : Nat, ∃ φ : B2Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 50 ≤ C * n ^ 153) ∧ (∀ n :
    Nat, ∃ φ : B2Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n ^ 153) := sym_upper_slice eq2CSA 500 1529 50 153
  (by decide) (by decide) (by decide) (by decide) all5_wirepool_fp_certs.1.1
private theorem sfa5_slice : ∃ C : Nat, (∀ n j : Nat, ∃ φ : B0Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^
    100 ≤ C * n ^ 455) ∧ (∀ n t : Nat, ∃ φ : B0Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 100 ≤ C * n ^ 455) ∧
    (∀ n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 100 ≤ C * n ^ 455) := sym_upper_slice sfa5CSA 1000
    4549 100 455 (by decide) (by decide) (by decide) (by decide) all5_wirepool_fp_certs.2.1.1
private theorem sfa7_slice : ∃ C : Nat, (∀ n j : Nat, ∃ φ : B0Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^
    50 ≤ C * n ^ 227) ∧ (∀ n t : Nat, ∃ φ : B0Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 50 ≤ C * n ^ 227) ∧ (∀
    n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n ^ 227) := sym_upper_slice sfa7CSA 500 2269
    50 227 (by decide) (by decide) (by decide) (by decide) all5_wirepool_fp_certs.2.2.1.1
/-- `O(n^{3.06})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 153`) for `C_n` over `B_2` via `Eq. (2)`. -/
theorem sergeev12_cn_b2_upper : ∃ C : Nat, ∀ n j : Nat, ∃ φ : B2Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^ 50 ≤
    C * n ^ 153 := let ⟨C, h, _, _⟩ := eq2_slice; ⟨C, h⟩
/-- `O(n^{3.06})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 153`) for `TH_k^n` over `B_2` via `Eq. (2)`. -/
theorem sergeev12_th_b2_upper : ∃ C : Nat, ∀ n t : Nat, ∃ φ : B2Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 50 ≤ C * n ^
    153 := let ⟨C, _, h, _⟩ := eq2_slice; ⟨C, h⟩
/-- `O(n^{3.06})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 153`) for `MAJ_n` over `B_2` via `Eq. (2)`. -/
theorem sergeev12_maj_b2_upper : ∃ C : Nat, ∀ n : Nat, ∃ φ : B2Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n ^
    153 := let ⟨C, _, _, h⟩ := eq2_slice; ⟨C, h⟩
/-- `O(n^{4.06})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 203`) for `MULT_n` over `B_2` via `Eq. (2)`. -/
theorem sergeev12_mult_b2_upper : ∃ C : Nat, ∀ n j : Nat, j < 2 * n → ∃ φ : B2Form (2 * n), φ.eval = multBitFn n j ∧
    φ.leafSize ^ 50 ≤ C * n ^ 203 :=
  let ⟨C0, _, h⟩ := mult_bit_upper_of_typedCSA eq2CSA 500 1529 (by decide) (by decide) all5_wirepool_fp_certs.1.1
  ⟨C0 ^ 50, fun n j hj => let ⟨φ, hev, _, hp⟩ := h n j hj; ⟨φ, hev, hp 50 203 (by decide) (by decide)⟩⟩
/-- `O(n^{4.55})` formula-size upper bound (`φ.leafSize ^ 100 ≤ C * n ^ 455`) for `C_n` over `B_0` via `SFA_5`. -/
theorem sergeev12_cn_b0_sfa5_upper : ∃ C : Nat, ∀ n j : Nat, ∃ φ : B0Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^
    100 ≤ C * n ^ 455 := let ⟨C, h, _, _⟩ := sfa5_slice; ⟨C, h⟩
/-- `O(n^{4.55})` formula-size upper bound (`φ.leafSize ^ 100 ≤ C * n ^ 455`) for `TH_k^n` over `B_0` via `SFA_5`. -/
theorem sergeev12_th_b0_sfa5_upper : ∃ C : Nat, ∀ n t : Nat, ∃ φ : B0Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 100 ≤ C
    * n ^ 455 := let ⟨C, _, h, _⟩ := sfa5_slice; ⟨C, h⟩
/-- `O(n^{4.55})` formula-size upper bound (`φ.leafSize ^ 100 ≤ C * n ^ 455`) for `MAJ_n` over `B_0` via `SFA_5`. -/
theorem sergeev12_maj_b0_sfa5_upper : ∃ C : Nat, ∀ n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 100 ≤ C *
    n ^ 455 := let ⟨C, _, _, h⟩ := sfa5_slice; ⟨C, h⟩
/-- `O(n^{4.54})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 227`) for `C_n` over `B_0` via `SFA_7`. -/
theorem sergeev12_cn_b0_sfa7_upper : ∃ C : Nat, ∀ n j : Nat, ∃ φ : B0Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^
    50 ≤ C * n ^ 227 := let ⟨C, h, _, _⟩ := sfa7_slice; ⟨C, h⟩
/-- `O(n^{4.54})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 227`) for `TH_k^n` over `B_0` via `SFA_7`. -/
theorem sergeev12_th_b0_sfa7_upper : ∃ C : Nat, ∀ n t : Nat, ∃ φ : B0Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 50 ≤ C *
    n ^ 227 := let ⟨C, _, h, _⟩ := sfa7_slice; ⟨C, h⟩
/-- `O(n^{4.54})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 227`) for `MAJ_n` over `B_0` via `SFA_7`. -/
theorem sergeev12_maj_b0_sfa7_upper : ∃ C : Nat, ∀ n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n
    ^ 227 := let ⟨C, _, _, h⟩ := sfa7_slice; ⟨C, h⟩
/-- `O(n^{5.54})` formula-size upper bound (`φ.leafSize ^ 50 ≤ C * n ^ 277`) for `MULT_n` over `B_0` via `SFA_7`. -/
theorem sergeev12_mult_b0_upper : ∃ C : Nat, ∀ n j : Nat, j < 2 * n → ∃ φ : B0Form (2 * n), φ.eval = multBitFn n j ∧
    φ.leafSize ^ 50 ≤ C * n ^ 277 :=
  let ⟨C0, _, h⟩ := mult_bit_upper_of_typedCSA sfa7CSA 500 2269 (by decide) (by decide) all5_wirepool_fp_certs.2.2.1.1
  ⟨C0 ^ 50, fun n j hj => let ⟨φ, hev, _, hp⟩ := h n j hj; ⟨φ, hev, hp 50 277 (by decide) (by decide)⟩⟩
end PNP.Sergeev12UpperBoundTheorem

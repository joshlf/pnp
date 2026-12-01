/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Rational Minsky–Papert Symmetrization & Quadratic-Node Lagrange Bound

This module provides the elementary `ℚ`-valued Boolean symmetrization and Lagrange
interpolation lower/upper bound machinery used in `PNP.BCEIPBlackBoxSoDLowerBound`:

1. **`RatConjPoly` & Symmetrization (`symmRatConjPoly`):**
   Represents `ℚ`-linear combinations of positive conjunctions over `Fin m` and expresses their
   exact uniform slice averages over `w`-element subsets via binomial-weighted univariate polynomials.
2. **Quadratic-Node Lagrange Bound (`poly_lagrange_or_bound`, `poly_lagrange_or_contradiction`):**
   Evaluates univariate polynomials of degree `≤ d` at `1 + 32 i² ≤ m` (`i = 0, …, d`) and bounds
   `|p(0)| ≤ (153 / 128) · U` whenever `0 ≤ p(node i) ≤ U`.
-/

namespace PNP.BCEIPTFNP

/-! ## Section 1: Elementary `ℚ` Minsky–Papert Symmetrization & Quadratic Lagrange Bound -/

/-- A `ℚ`-linear combination of positive Boolean conjunctions over `Fin m`. -/
abbrev RatConjPoly (m : Nat) := List (Rat × Finset (Fin m))

/-- Evaluates a `RatConjPoly m` on a Boolean point `z : Fin m → Bool`. -/
def evalRatConjPoly {m : Nat} (P : RatConjPoly m) (z : Fin m → Bool) : Rat :=
  (P.map fun t => if ∀ i ∈ t.2, z i = true then t.1 else 0).sum

private theorem descFactorial_mul_factorial_eq (n k : Nat) (hkn : k ≤ n) :
    Nat.descFactorial n k * Nat.factorial (n - k) = Nat.factorial n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : k ≤ n := Nat.le_of_succ_le hkn
    rw [Nat.descFactorial_succ n k, mul_assoc]
    have hfac : (n - k) * Nat.factorial (n - (k + 1)) = Nat.factorial (n - k) := by
      have hpos : n - k = (n - (k + 1)) + 1 := by omega
      rw [hpos, Nat.factorial_succ]
    rw [mul_left_comm, hfac]
    exact ih hk1

private theorem choose_mul_descFactorial_eq (m w k : Nat) (hkm : k ≤ m) :
    Nat.choose m w * Nat.descFactorial w k =
      (if k ≤ w then Nat.choose (m - k) (w - k) else 0) * Nat.descFactorial m k := by
  by_cases hwm : m < w
  · have h1 : Nat.choose m w = 0 := Nat.choose_eq_zero_of_lt hwm
    by_cases hkw : k ≤ w
    · have h2 : Nat.choose (m - k) (w - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2, hkw]
    · simp [h1, hkw]
  · have hwle : w ≤ m := Nat.not_lt.mp hwm
    by_cases hkw : k ≤ w
    · simp only [hkw, ↓reduceIte]
      have hpos : 0 < Nat.factorial (w - k) * Nat.factorial (m - w) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      refine Nat.mul_right_cancel hpos ?_
      have hL1 : Nat.descFactorial w k * Nat.factorial (w - k) = Nat.factorial w :=
        descFactorial_mul_factorial_eq w k hkw
      have hC1 : Nat.choose m w * Nat.factorial w * Nat.factorial (m - w) = Nat.factorial m :=
        Nat.choose_mul_factorial_mul_factorial hwle
      have hL2 : Nat.descFactorial m k * Nat.factorial (m - k) = Nat.factorial m :=
        descFactorial_mul_factorial_eq m k hkm
      have hsub : (m - k) - (w - k) = m - w := by omega
      have hC2 : Nat.choose (m - k) (w - k) * Nat.factorial (w - k) * Nat.factorial (m - w) =
          Nat.factorial (m - k) := by
        rw [← hsub]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      calc
        Nat.choose m w * Nat.descFactorial w k * ((w - k).factorial * (m - w).factorial)
            = Nat.choose m w * (Nat.descFactorial w k * (w - k).factorial) * (m - w).factorial := by
              ring
        _ = Nat.choose m w * w.factorial * (m - w).factorial := by rw [hL1]
        _ = m.factorial := hC1
        _ = Nat.descFactorial m k * (m - k).factorial := hL2.symm
        _ = Nat.descFactorial m k *
            ((m - k).choose (w - k) * (w - k).factorial * (m - w).factorial) := by rw [hC2]
        _ = (m - k).choose (w - k) * Nat.descFactorial m k *
            ((w - k).factorial * (m - w).factorial) := by ring
    · simp only [hkw, ↓reduceIte, Nat.zero_mul]
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.mul_zero]

private theorem sum_powersetCard_subset_card (m w : Nat) (S : Finset (Fin m)) :
    (∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard w, if S ⊆ U then (1 : Nat) else 0) =
      if S.card ≤ w then Nat.choose (m - S.card) (w - S.card) else 0 := by
  by_cases hSw : S.card ≤ w
  · simp only [hSw, ↓reduceIte]
    have hfilt : (∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
        if S ⊆ U then (1 : Nat) else 0) =
        (((Finset.univ : Finset (Fin m)).powersetCard w).filter (S ⊆ ·)).card := by
      rw [Finset.card_filter]
    have hchoose : ((Finset.univ \ S : Finset (Fin m)).powersetCard (w - S.card)).card =
        Nat.choose (m - S.card) (w - S.card) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
      congr 1
      have : (S ∩ Finset.univ).card = S.card := by rw [Finset.inter_univ]
      omega
    rw [hfilt, ← hchoose]
    refine Finset.card_bij (fun U _ => U \ S) ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      · have hcard := Finset.card_sdiff_add_card_inter U S
        have hinter : U ∩ S = S := Finset.inter_eq_right.mpr hU.2
        rw [hinter] at hcard
        omega
    · intro U₁ hU₁ U₂ hU₂ heq
      simp only [Finset.mem_filter] at hU₁ hU₂
      have h1 : U₁ = (U₁ \ S) ∪ S := (Finset.sdiff_union_of_subset hU₁.2).symm
      have h2 : U₂ = (U₂ \ S) ∪ S := (Finset.sdiff_union_of_subset hU₂.2).symm
      rw [h1, h2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T S := Finset.disjoint_left.mpr fun x hx => by
        have := hT.1 hx
        simp only [Finset.mem_sdiff] at this
        exact this.2
      refine ⟨T ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2]
      have hcard_disj : (Finset.univ \ S : Finset (Fin m)).card = m - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hTle := Finset.card_le_card hT.1
      rw [hT.2, hcard_disj] at hTle
      omega
  · simp only [hSw, ↓reduceIte]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hUcard := (Finset.mem_powersetCard.mp hU).2
    have hnot : ¬ (S ⊆ U) := fun hsub => hSw (le_trans (Finset.card_le_card hsub) hUcard.le)
    simp only [hnot, ↓reduceIte]

/-- Evaluates a univariate `ℚ`-polynomial (lowest-degree coefficient first) via Horner's rule. -/
def ratPolyEval : List Rat → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c + x * ratPolyEval cs x

private def ratPolyAdd : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: ratPolyAdd as bs

private theorem ratPolyAdd_eval (p q : List Rat) (x : Rat) :
    ratPolyEval (ratPolyAdd p q) x = ratPolyEval p x + ratPolyEval q x := by
  induction p generalizing q with
  | nil => simp [ratPolyAdd, ratPolyEval]
  | cons a as ih =>
    cases q with
    | nil => simp [ratPolyAdd, ratPolyEval]
    | cons b bs =>
      simp only [ratPolyAdd, ratPolyEval, ih]
      ring

private theorem ratPolyAdd_length_le (p q : List Rat) :
    (ratPolyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [ratPolyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [ratPolyAdd]
    | cons b bs =>
      have := ih bs
      simp only [ratPolyAdd, List.length_cons]
      omega

private def ratPolyScale (c : Rat) (p : List Rat) : List Rat :=
  p.map (c * ·)

private theorem ratPolyScale_eval (c : Rat) (p : List Rat) (x : Rat) :
    ratPolyEval (ratPolyScale c p) x = c * ratPolyEval p x := by
  induction p with
  | nil => simp [ratPolyScale, ratPolyEval]
  | cons a as ih =>
    simp only [ratPolyScale, List.map_cons, ratPolyEval] at ih ⊢
    rw [ih]
    ring

private theorem ratPolyScale_length (c : Rat) (p : List Rat) :
    (ratPolyScale c p).length = p.length := by
  simp [ratPolyScale]

private def ratPolySum (ps : List (List Rat)) : List Rat :=
  ps.foldr ratPolyAdd []

private theorem ratPolySum_eval (ps : List (List Rat)) (x : Rat) :
    ratPolyEval (ratPolySum ps) x = (ps.map fun p => ratPolyEval p x).sum := by
  induction ps with
  | nil => simp [ratPolySum, ratPolyEval]
  | cons p rest ih =>
    simp only [ratPolySum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ratPolyAdd_eval, ih]

private theorem ratPolySum_length_le (ps : List (List Rat)) (L : Nat)
    (hlen : ∀ p ∈ ps, p.length ≤ L) : (ratPolySum ps).length ≤ L := by
  induction ps with
  | nil => simp [ratPolySum]
  | cons p rest ih =>
    simp only [ratPolySum, List.foldr_cons]
    have hp : p.length ≤ L := hlen p List.mem_cons_self
    have hr : (ratPolySum rest).length ≤ L := ih fun q hq => hlen q (List.mem_cons_of_mem _ hq)
    exact le_trans (ratPolyAdd_length_le p (ratPolySum rest)) (max_le hp hr)

private def ratPolyMul : List Rat → List Rat → List Rat
  | [], _ => []
  | [a], q => ratPolyScale a q
  | a :: as, q =>
    match q with
    | [] => []
    | _ :: _ => ratPolyAdd (ratPolyScale a q) (0 :: ratPolyMul as q)

private theorem ratPolyMul_eval (p q : List Rat) (x : Rat) :
    ratPolyEval (ratPolyMul p q) x = ratPolyEval p x * ratPolyEval q x := by
  induction p with
  | nil => simp [ratPolyMul, ratPolyEval]
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [ratPolyMul, ratPolyScale_eval, ratPolyEval]
      ring
    | cons b bs =>
      cases q with
      | nil => simp [ratPolyMul, ratPolyEval]
      | cons q₀ qs =>
        dsimp only [ratPolyMul]
        rw [ratPolyAdd_eval, ratPolyScale_eval]
        simp only [ratPolyEval] at ih ⊢
        rw [ih]
        ring

private theorem ratPolyMul_length_le (p q : List Rat) (d₁ d₂ : Nat)
    (hp : p.length ≤ d₁ + 1) (hq : q.length ≤ d₂ + 1) :
    (ratPolyMul p q).length ≤ d₁ + d₂ + 1 := by
  induction p generalizing d₁ with
  | nil => simp [ratPolyMul]
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [ratPolyMul, ratPolyScale_length]
      omega
    | cons b bs =>
      cases q with
      | nil => simp [ratPolyMul]
      | cons q₀ qs =>
        dsimp only [ratPolyMul]
        have hd₁ : 1 ≤ d₁ := by simp only [List.length_cons] at hp; omega
        have hrec : (ratPolyMul (b :: bs) (q₀ :: qs)).length ≤ (d₁ - 1) + d₂ + 1 :=
          ih (d₁ - 1) (by simp only [List.length_cons] at hp ⊢; omega)
        have hleft : (ratPolyScale a (q₀ :: qs)).length ≤ d₁ + d₂ + 1 := by
          rw [ratPolyScale_length]; omega
        have hright : (0 :: ratPolyMul (b :: bs) (q₀ :: qs)).length ≤ d₁ + d₂ + 1 := by
          simp only [List.length_cons]; omega
        exact le_trans (ratPolyAdd_length_le _ _) (max_le hleft hright)

private def ratPolyQuot : List Rat → Rat → List Rat
  | [], _ => []
  | [_], _ => []
  | _ :: b :: rest, a => ratPolyEval (b :: rest) a :: ratPolyQuot (b :: rest) a

private theorem ratPolyQuot_spec (p : List Rat) (a x : Rat) :
    ratPolyEval p x - ratPolyEval p a = (x - a) * ratPolyEval (ratPolyQuot p a) x := by
  induction p with
  | nil => simp [ratPolyEval, ratPolyQuot]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [ratPolyEval, ratPolyQuot]
      ring
    | cons b rest =>
      simp only [ratPolyQuot, ratPolyEval] at ih ⊢
      calc
        c + x * (b + x * ratPolyEval rest x) - (c + a * (b + a * ratPolyEval rest a))
            = (x - a) * (b + a * ratPolyEval rest a) +
              x * ((b + x * ratPolyEval rest x) - (b + a * ratPolyEval rest a)) := by ring
        _ = (x - a) * (b + a * ratPolyEval rest a) +
            x * ((x - a) * ratPolyEval (ratPolyQuot (b :: rest) a) x) := by rw [ih]
        _ = (x - a) * (b + a * ratPolyEval rest a +
            x * ratPolyEval (ratPolyQuot (b :: rest) a) x) := by ring

private theorem ratPolyQuot_length_le (p : List Rat) (a : Rat) :
    (ratPolyQuot p a).length ≤ p.length - 1 := by
  induction p with
  | nil => simp [ratPolyQuot]
  | cons c cs ih =>
    cases cs with
    | nil => simp [ratPolyQuot]
    | cons b rest =>
      simp only [ratPolyQuot, List.length_cons] at ih ⊢
      omega

private theorem ratPoly_vanish_of_roots :
    ∀ (xs : List Rat), xs.Nodup → ∀ (p : List Rat), p.length ≤ xs.length →
      (∀ x ∈ xs, ratPolyEval p x = 0) → ∀ x, ratPolyEval p x = 0
  | [], _, p, hp, _, x => by
    have : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hp)
    subst this; rfl
  | a :: rest, hnd, p, hp, hroots, x => by
    have hnd' := List.nodup_cons.mp hnd
    have ha : ratPolyEval p a = 0 := hroots a List.mem_cons_self
    let q := ratPolyQuot p a
    have hq_len : q.length ≤ rest.length := by
      have hql : q.length ≤ p.length - 1 := ratPolyQuot_length_le p a
      simp only [List.length_cons] at hp
      omega
    have hq_roots : ∀ y ∈ rest, ratPolyEval q y = 0 := fun y hy => by
      have hne : y - a ≠ 0 := sub_ne_zero.mpr fun heq => hnd'.1 (heq ▸ hy)
      have hy0 : ratPolyEval p y = 0 := hroots y (List.mem_cons_of_mem _ hy)
      have hspec := ratPolyQuot_spec p a y
      rw [hy0, ha, sub_zero] at hspec
      exact (mul_eq_zero.mp hspec.symm).resolve_left hne
    have hq0 := ratPoly_vanish_of_roots rest hnd'.2 q hq_len hq_roots x
    have hspec := ratPolyQuot_spec p a x
    rw [ha, sub_zero, hq0, mul_zero] at hspec
    exact hspec

private def lagrangeFactors {d : Nat} (nodes : Fin (d + 1) → Rat) (i : Fin (d + 1)) :
    List (Fin (d + 1)) → List Rat
  | [] => [1]
  | j :: js =>
    if j = i then lagrangeFactors nodes i js
    else ratPolyMul [-(nodes j) / (nodes i - nodes j), 1 / (nodes i - nodes j)]
      (lagrangeFactors nodes i js)

private def lagrangePoly {d : Nat} (nodes : Fin (d + 1) → Rat) (i : Fin (d + 1)) : List Rat :=
  lagrangeFactors nodes i (List.finRange (d + 1))

private theorem lagrangeFactors_length_le {d : Nat} (nodes : Fin (d + 1) → Rat) (i : Fin (d + 1))
    (js : List (Fin (d + 1))) :
    (lagrangeFactors nodes i js).length ≤ js.countP (fun j => decide (j ≠ i)) + 1 := by
  induction js with
  | nil => simp [lagrangeFactors]
  | cons j rest ih =>
    dsimp only [lagrangeFactors]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, List.countP_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, Nat.add_zero]
      exact ih
    · simp only [hji, ↓reduceIte, List.countP_cons, ne_eq, not_false_eq_true, decide_true]
      have hlen1 : ([-(nodes j) / (nodes i - nodes j), 1 / (nodes i - nodes j)] : List Rat).length ≤
          1 + 1 := by simp
      have hmul := ratPolyMul_length_le [-(nodes j) / (nodes i - nodes j), 1 / (nodes i - nodes j)]
        (lagrangeFactors nodes i rest) 1 (rest.countP (fun k => decide (k ≠ i))) hlen1 ih
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hmul

private theorem list_countP_compl {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem countP_finRange_ne {n : Nat} (i : Fin n) :
    (List.finRange n).countP (fun j => decide (j ≠ i)) ≤ n - 1 := by
  have hsum := list_countP_compl (List.finRange n) (fun j => decide (j ≠ i))
  have hi_mem : i ∈ List.finRange n := List.mem_finRange i
  have hpos : 0 < (List.finRange n).countP (fun j => !decide (j ≠ i)) := by
    rw [List.countP_pos_iff]
    exact ⟨i, hi_mem, by simp⟩
  rw [List.length_finRange] at hsum
  omega

private theorem lagrangePoly_length_le {d : Nat} (nodes : Fin (d + 1) → Rat) (i : Fin (d + 1)) :
    (lagrangePoly nodes i).length ≤ d + 1 := by
  have h1 := lagrangeFactors_length_le nodes i (List.finRange (d + 1))
  have h2 := countP_finRange_ne i
  dsimp only [lagrangePoly]
  omega

private theorem lagrangeFactors_eval {d : Nat} (nodes : Fin (d + 1) → Rat) (i : Fin (d + 1))
    (js : List (Fin (d + 1))) (x : Rat) :
    ratPolyEval (lagrangeFactors nodes i js) x =
      (js.map fun j => if j = i then (1 : Rat) else (x - nodes j) / (nodes i - nodes j)).prod := by
  induction js with
  | nil => simp [lagrangeFactors, ratPolyEval]
  | cons j rest ih =>
    dsimp only [lagrangeFactors, List.map_cons, List.prod_cons]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      rw [ih]
      simp [List.map_cons, List.prod_cons]
    · simp only [hji, ↓reduceIte]
      rw [ratPolyMul_eval, ih]
      simp only [List.map_cons, List.prod_cons, hji, ↓reduceIte]
      congr 1
      simp only [ratPolyEval, mul_zero, add_zero]
      ring

private theorem lagrangePoly_eval_self {d : Nat} (nodes : Fin (d + 1) → Rat)
    (hinj : Function.Injective nodes) (i : Fin (d + 1)) :
    ratPolyEval (lagrangePoly nodes i) (nodes i) = 1 := by
  dsimp only [lagrangePoly]
  rw [lagrangeFactors_eval]
  refine List.prod_eq_one fun r hr => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]
    exact div_self (sub_ne_zero.mpr fun h => hji (hinj h).symm)

private theorem lagrangePoly_eval_ne {d : Nat} (nodes : Fin (d + 1) → Rat) {i k : Fin (d + 1)}
    (hne : k ≠ i) : ratPolyEval (lagrangePoly nodes i) (nodes k) = 0 := by
  dsimp only [lagrangePoly]
  rw [lagrangeFactors_eval]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨k, List.mem_finRange k, ?_⟩)
  simp [hne]

private theorem ratPoly_lagrange_interp {d : Nat} (nodes : Fin (d + 1) → Rat)
    (hinj : Function.Injective nodes) (p : List Rat) (hp : p.length ≤ d + 1) :
    ratPolyEval p 0 =
      ((List.finRange (d + 1)).map fun i =>
        ratPolyEval p (nodes i) * ratPolyEval (lagrangePoly nodes i) 0).sum := by
  let interpTerms := (List.finRange (d + 1)).map fun i =>
    ratPolyScale (ratPolyEval p (nodes i)) (lagrangePoly nodes i)
  let interp := ratPolySum interpTerms
  let diff := ratPolyAdd p (ratPolyScale (-1) interp)
  have hinterp_len : interp.length ≤ d + 1 := by
    refine ratPolySum_length_le interpTerms (d + 1) fun q hq => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    rw [ratPolyScale_length]
    exact lagrangePoly_length_le nodes i
  have hdiff_len : diff.length ≤ ((List.finRange (d + 1)).map nodes).length := by
    rw [List.length_map, List.length_finRange]
    exact le_trans (ratPolyAdd_length_le _ _) (max_le hp (by rw [ratPolyScale_length]; exact hinterp_len))
  have hnd : ((List.finRange (d + 1)).map nodes).Nodup :=
    List.Nodup.map hinj (List.nodup_finRange (d + 1))
  have hvanish : ∀ x ∈ (List.finRange (d + 1)).map nodes, ratPolyEval diff x = 0 := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    dsimp only [diff]
    rw [ratPolyAdd_eval, ratPolyScale_eval]
    have hev_interp : ratPolyEval interp (nodes k) = ratPolyEval p (nodes k) := by
      dsimp only [interp, interpTerms]
      rw [ratPolySum_eval, List.map_map]
      have hterm : ((List.finRange (d + 1)).map fun i =>
          ratPolyEval (ratPolyScale (ratPolyEval p (nodes i)) (lagrangePoly nodes i)) (nodes k)) =
          (List.finRange (d + 1)).map fun i => if i = k then ratPolyEval p (nodes k) else 0 := by
        refine List.map_congr_left fun i _ => ?_
        rw [ratPolyScale_eval]
        by_cases hik : i = k
        · subst hik
          rw [lagrangePoly_eval_self nodes hinj i, mul_one]
          simp
        · rw [lagrangePoly_eval_ne nodes (Ne.symm hik), mul_zero]
          simp [hik]
      have hmap : (List.map (fun i => ratPolyEval (ratPolyScale (ratPolyEval p (nodes i))
          (lagrangePoly nodes i)) (nodes k)) (List.finRange (d + 1))).sum =
          ((List.finRange (d + 1)).map fun i => if i = k then ratPolyEval p (nodes k) else 0).sum :=
        congrArg List.sum hterm
      change ((List.map (fun i => ratPolyEval (ratPolyScale (ratPolyEval p (nodes i))
          (lagrangePoly nodes i)) (nodes k)) (List.finRange (d + 1))).sum) = ratPolyEval p (nodes k)
      rw [hmap]
      have hsum := List.sum_map_ite_eq (List.finRange (d + 1))
        (fun _ => ratPolyEval p (nodes k)) (fun _ => (0 : Rat)) k
      have hcnt_pos : 0 < List.count k (List.finRange (d + 1)) :=
        List.count_pos_iff.mpr (List.mem_finRange k)
      have hcnt_le : List.count k (List.finRange (d + 1)) ≤ 1 :=
        List.nodup_iff_count_le_one.mp (List.nodup_finRange (d + 1)) k
      have hcnt : List.count k (List.finRange (d + 1)) = 1 := by omega
      have hzero : (List.map (fun _ => (0 : Rat)) (List.finRange (d + 1))).sum = 0 := by
        simp
      rw [hsum, hcnt, one_smul, sub_zero, hzero, add_zero]
    rw [hev_interp]
    ring
  have h0 := ratPoly_vanish_of_roots ((List.finRange (d + 1)).map nodes) hnd diff hdiff_len hvanish 0
  dsimp only [diff] at h0
  rw [ratPolyAdd_eval, ratPolyScale_eval] at h0
  have heq : ratPolyEval p 0 = ratPolyEval interp 0 := by linarith
  rw [heq]
  dsimp only [interp, interpTerms]
  rw [ratPolySum_eval, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  dsimp only [Function.comp_def]
  rw [ratPolyScale_eval]

private def quadNode (i : Nat) : Rat := 1 + 32 * (i : Rat) ^ 2

private theorem quadNode_inj {d : Nat} :
    Function.Injective (fun i : Fin (d + 1) => quadNode i.val) := by
  intro a b h
  dsimp only [quadNode] at h
  have hsq : (a.val : Rat) ^ 2 = (b.val : Rat) ^ 2 := by linarith
  have hnat : a.val ^ 2 = b.val ^ 2 := by exact_mod_cast hsq
  have heq : a.val = b.val := by nlinarith
  exact Fin.ext heq

private def prodOneAdd32 : Nat → Rat
  | 0 => 1
  | k + 1 => prodOneAdd32 k * (1 + 1 / (32 * ((k + 1 : Nat) : Rat) ^ 2))

private theorem prodOneAdd32_le (d : Nat) :
    prodOneAdd32 d ≤ (17 / 16 : Rat) - 1 / (16 * ((d + 1 : Nat) : Rat)) := by
  induction d with
  | zero => norm_num [prodOneAdd32]
  | succ k ih =>
    dsimp only [prodOneAdd32]
    let u : Rat := ((k + 1 : Nat) : Rat)
    have hu1 : (1 : Rat) ≤ u := by
      dsimp only [u]; exact_mod_cast (by omega : 1 ≤ k + 1)
    have hu_pos : 0 < u := by linarith
    have hfac_nonneg : 0 ≤ 1 + 1 / (32 * u ^ 2) := by positivity
    have hmul : prodOneAdd32 k * (1 + 1 / (32 * u ^ 2)) ≤
        ((17 / 16 : Rat) - 1 / (16 * u)) * (1 + 1 / (32 * u ^ 2)) :=
      mul_le_mul_of_nonneg_right ih hfac_nonneg
    have hstep : ((17 / 16 : Rat) - 1 / (16 * u)) * (1 + 1 / (32 * u ^ 2)) ≤
        (17 / 16 : Rat) - 1 / (16 * (u + 1)) := by
      have hden : 0 < 512 * u ^ 3 * (u + 1) := by positivity
      have hid : ((17 / 16 : Rat) - 1 / (16 * (u + 1)) -
          ((17 / 16 : Rat) - 1 / (16 * u)) * (1 + 1 / (32 * u ^ 2))) *
          (512 * u ^ 3 * (u + 1)) = (15 * u - 1) * (u - 1) := by
        field_simp
        ring
      have hnum : 0 ≤ (15 * u - 1) * (u - 1) := mul_nonneg (by linarith) (by linarith)
      rw [← hid] at hnum
      have hdiv := nonneg_of_mul_nonneg_left hnum hden
      linarith
    have hu_cast : ((k + 1 + 1 : Nat) : Rat) = u + 1 := by
      dsimp only [u]; push_cast; ring
    change prodOneAdd32 k * (1 + 1 / (32 * u ^ 2)) ≤
      (17 / 16 : Rat) - 1 / (16 * ((k + 1 + 1 : Nat) : Rat))
    rw [hu_cast]
    exact le_trans hmul hstep

private theorem prodOneAdd32_le_17_16 (d : Nat) : prodOneAdd32 d ≤ (17 / 16 : Rat) := by
  have h1 := prodOneAdd32_le d
  have h2 : (0 : Rat) ≤ 1 / (16 * ((d + 1 : Nat) : Rat)) := by positivity
  linarith

private def sumInvSq : Nat → Rat
  | 0 => 0
  | k + 1 => sumInvSq k + 1 / ((k + 1 : Nat) : Rat) ^ 2

private theorem sumInvSq_le (d : Nat) (hd : 1 ≤ d) :
    sumInvSq d ≤ 2 - 1 / (d : Rat) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num [sumInvSq]
    | succ k' =>
      have ih' := ih (by omega)
      dsimp only [sumInvSq]
      let u : Rat := ((k' + 1 : Nat) : Rat)
      have hu1 : (1 : Rat) ≤ u := by dsimp only [u]; exact_mod_cast (by omega : 1 ≤ k' + 1)
      have hden : 0 < u * (u + 1) ^ 2 := by positivity
      have hid : ((2 - 1 / (u + 1)) - (2 - 1 / u + 1 / (u + 1) ^ 2)) * (u * (u + 1) ^ 2) = 1 := by
        field_simp
        ring
      have hnum : (0 : Rat) ≤ 1 := by norm_num
      rw [← hid] at hnum
      have hstep := nonneg_of_mul_nonneg_left hnum hden
      have hu_eq : ((k' + 1 + 1 : Nat) : Rat) = u + 1 := by dsimp only [u]; push_cast; ring
      change sumInvSq (k' + 1) + 1 / ((k' + 1 + 1 : Nat) : Rat) ^ 2 ≤
        2 - 1 / ((k' + 1 + 1 : Nat) : Rat)
      rw [hu_eq]
      linarith

private theorem sumInvSq_le_two (d : Nat) : sumInvSq d ≤ 2 := by
  cases d with
  | zero => norm_num [sumInvSq]
  | succ k =>
    have h1 := sumInvSq_le (k + 1) (by omega)
    have h2 : (0 : Rat) ≤ 1 / ((k + 1 : Nat) : Rat) := by positivity
    linarith

private def prodQuadErr (d i : Nat) : Rat :=
  ((List.range' 1 d).map fun j => if j = i then (1 : Rat) else 1 + 1 / (32 * (j : Rat) ^ 2)).prod

private theorem list_prod_le_of_nonneg {α : Type*} (l : List α) (f g : α → Rat)
    (hnonneg : ∀ x ∈ l, 0 ≤ f x) (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha0 : 0 ≤ f a := hnonneg a List.mem_cons_self
    have hale : f a ≤ g a := hle a List.mem_cons_self
    have hrest0 : 0 ≤ (rest.map f).prod := List.prod_nonneg fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact hnonneg x (List.mem_cons_of_mem _ hx)
    have hrest_le : (rest.map f).prod ≤ (rest.map g).prod :=
      ih (fun x hx => hnonneg x (List.mem_cons_of_mem _ hx))
        (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    have hg0 : 0 ≤ g a := le_trans ha0 hale
    exact mul_le_mul hale hrest_le hrest0 hg0

private theorem range'_concat_one (s k : Nat) :
    List.range' s (k + 1) = List.range' s k ++ [s + k] := by
  induction k generalizing s with
  | zero => simp [List.range']
  | succ r ih =>
    rw [List.range'_succ, ih (s + 1), List.range'_succ, List.cons_append]
    simp [Nat.add_left_comm, Nat.add_comm]

private theorem range'_one_eq_map (k : Nat) :
    List.range' 1 k = (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ r ih =>
    rw [range'_concat_one, List.range_succ, List.map_append, ih, List.map_cons, List.map_nil]
    simp [Nat.add_comm]

private theorem prodQuadErr_zero_eq (d : Nat) : prodQuadErr d 0 = prodOneAdd32 d := by
  induction d with
  | zero => simp [prodQuadErr, prodOneAdd32]
  | succ k ih =>
    dsimp only [prodQuadErr] at ih ⊢
    rw [range'_concat_one 1 k]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    have hne : 1 + k ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [ih, prodOneAdd32, show 1 + k = k + 1 by omega]

private theorem prodQuadErr_le (d i : Nat) : prodQuadErr d i ≤ (17 / 16 : Rat) := by
  have hle : prodQuadErr d i ≤ prodQuadErr d 0 := by
    refine list_prod_le_of_nonneg (List.range' 1 d) _ _ ?_ ?_
    · intro j _; split_ifs <;> positivity
    · intro j hj
      have hjpos : j ≠ 0 := by
        have := List.mem_range'.mp hj
        omega
      simp only [hjpos, ↓reduceIte]
      split_ifs
      · have h0 : (0 : Rat) ≤ 1 / (32 * (j : Rat) ^ 2) := by positivity
        linarith
      · exact le_rfl
  rw [prodQuadErr_zero_eq] at hle
  exact le_trans hle (prodOneAdd32_le_17_16 d)

private def prodSqGap (d i : Nat) : Rat :=
  ((List.range' 1 d).map fun j =>
    if j = i then (1 : Rat)
    else ((j : Rat) ^ 2) / |((j : Rat) ^ 2 - (i : Rat) ^ 2)|).prod

private def teleRHS (d i : Nat) : Rat :=
  2 * (((List.range i).map fun t => ((d - t : Nat) : Rat)).prod) /
    (((List.range i).map fun t => ((d + t + 1 : Nat) : Rat)).prod)

private theorem list_prod_div_distrib {α : Type*} (l : List α) (f g : α → Rat) :
    (l.map fun x => f x / g x).prod = (l.map f).prod / (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ring

private theorem prod_range'_eq_rev_range (m : Nat) (_hm : 1 ≤ m) :
    ((List.range' 1 (m - 1)).map fun (j : Nat) => ((m - j : Nat) : Rat)).prod =
      ((List.range' 1 (m - 1)).map fun (j : Nat) => (j : Rat)).prod := by
  have haux : ∀ k : Nat, ((List.range k).map fun (t : Nat) => ((k - t : Nat) : Rat)).prod =
      ((List.range' 1 k).map fun (j : Nat) => (j : Rat)).prod := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, Nat.sub_zero, List.map_map]
      have hl : (List.map (fun x : Nat => ((r + 1 - (x + 1) : Nat) : Rat)) (List.range r)).prod =
          ((List.range r).map fun (t : Nat) => ((r - t : Nat) : Rat)).prod := by
        refine congrArg List.prod (List.map_congr_left fun (x : Nat) _ => ?_)
        congr 1; omega
      have hrhs : ((List.range' 1 (r + 1)).map fun (j : Nat) => (j : Rat)).prod =
          ((List.range' 1 r).map fun (j : Nat) => (j : Rat)).prod * ((r + 1 : Nat) : Rat) := by
        rw [range'_concat_one 1 r, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, show 1 + r = r + 1 by omega]
      change ((r + 1 : Nat) : Rat) *
          (List.map (fun x : Nat => ((r + 1 - Nat.succ x : Nat) : Rat)) (List.range r)).prod = _
      rw [show (fun x : Nat => ((r + 1 - Nat.succ x : Nat) : Rat)) =
        (fun x : Nat => ((r + 1 - (x + 1) : Nat) : Rat)) from rfl, hl, ih, hrhs, mul_comm]
  have hrev : ((List.range' 1 (m - 1)).map fun (j : Nat) => ((m - j : Nat) : Rat)).prod =
      ((List.range (m - 1)).map fun (t : Nat) => (((m - 1) - t : Nat) : Rat)).prod := by
    rw [range'_one_eq_map (m - 1), List.map_map]
    congr 1
    refine List.map_congr_left fun (t : Nat) _ => ?_
    dsimp only [Function.comp_def]
    congr 1
    omega
  rw [hrev, haux (m - 1)]

private theorem prodSqGap_self (i : Nat) (hi : 1 ≤ i) : prodSqGap i i = teleRHS i i := by
  have hr : List.range' 1 i = List.range' 1 (i - 1) ++ [1 + (i - 1)] := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega]
    exact range'_concat_one 1 (i - 1)
  have hgap : prodSqGap i i =
      (((List.range' 1 (i - 1)).map fun (j : Nat) => (j : Rat)).prod *
        ((List.range' 1 (i - 1)).map fun (j : Nat) => (j : Rat)).prod) /
      (((List.range' 1 (i - 1)).map fun (j : Nat) => ((i - j : Nat) : Rat)).prod *
        ((List.range' 1 (i - 1)).map fun (j : Nat) => ((i + j : Nat) : Rat)).prod) := by
    dsimp only [prodSqGap]
    rw [hr, List.map_append, List.prod_append]
    have hlast : 1 + (i - 1) = i := by omega
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hlast, ↓reduceIte,
      mul_one]
    have hmap : ((List.range' 1 (i - 1)).map fun (j : Nat) =>
        if j = i then (1 : Rat) else (j : Rat) ^ 2 / |(j : Rat) ^ 2 - (i : Rat) ^ 2|) =
        ((List.range' 1 (i - 1)).map fun (j : Nat) =>
          ((j : Rat) * (j : Rat)) / (((i - j : Nat) : Rat) * ((i + j : Nat) : Rat))) := by
      refine List.map_congr_left fun (j : Nat) hj => ?_
      have hji : j < i := by
        obtain ⟨t, ht, hjeq⟩ := List.mem_range'.mp hj
        omega
      have hjne : j ≠ i := Nat.ne_of_lt hji
      simp only [hjne, ↓reduceIte]
      have hpos : (j : Rat) ^ 2 - (i : Rat) ^ 2 < 0 := by
        have hlt : (j : Rat) < (i : Rat) := by exact_mod_cast hji
        nlinarith
      rw [abs_of_neg hpos, Nat.cast_sub (le_of_lt hji), Nat.cast_add]
      ring
    rw [hmap, list_prod_div_distrib]
    congr 1
    · rw [← List.prod_map_mul]
    · rw [← List.prod_map_mul]
  have hnum_rel : ((List.range i).map fun (t : Nat) => ((i - t : Nat) : Rat)).prod =
      (i : Rat) * ((List.range' 1 (i - 1)).map fun (j : Nat) => (j : Rat)).prod := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.sub_zero, List.prod_cons]
    have heq1 : ((i - 1 + 1 : Nat) : Rat) = (i : Rat) := by congr 1; omega
    rw [heq1]
    congr 1
    have hrev1 : ((List.range' 1 (i - 1)).map fun (j : Nat) => ((i - j : Nat) : Rat)).prod =
        ((List.range' 1 (i - 1)).map fun (j : Nat) => (j : Rat)).prod :=
      prod_range'_eq_rev_range i hi
    rw [← hrev1, range'_one_eq_map (i - 1), List.map_map]
    congr 1
    refine List.map_congr_left fun (x : Nat) _ => ?_
    dsimp only [Function.comp_def]
    congr 1
    omega
  have hden_rel : ((List.range i).map fun (t : Nat) => ((i + t + 1 : Nat) : Rat)).prod =
      (2 * (i : Rat)) * ((List.range' 1 (i - 1)).map fun (j : Nat) => ((i + j : Nat) : Rat)).prod := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    have h2i : (((i - 1 + 1) + (i - 1) + 1 : Nat) : Rat) = 2 * (i : Rat) := by
      rw [show (i - 1 + 1) + (i - 1) + 1 = 2 * i by omega]; push_cast; ring
    rw [h2i, range'_one_eq_map (i - 1), List.map_map, mul_comm]
    congr 1
    congr 1
    refine List.map_congr_left fun (x : Nat) _ => ?_
    dsimp only [Function.comp_def]
    congr 1
    omega
  rw [hgap, prod_range'_eq_rev_range i hi]
  dsimp only [teleRHS]
  rw [hnum_rel, hden_rel]
  have hi_ne : (i : Rat) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hA_ne : ((List.range' 1 (i - 1)).map fun (j : Nat) => (j : Rat)).prod ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp h0
    obtain ⟨t, _, hjeq⟩ := List.mem_range'.mp hj
    have hjpos : j ≠ 0 := by omega
    exact hjpos (by exact_mod_cast hje)
  have hB_ne : ((List.range' 1 (i - 1)).map fun (j : Nat) => ((i + j : Nat) : Rat)).prod ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨j, _, hje⟩ := List.mem_map.mp h0
    have hne : i + j ≠ 0 := by omega
    exact hne (by exact_mod_cast hje)
  field_simp

private theorem list_prod_abs {α : Type*} (l : List α) (f : α → Rat) :
    |(l.map f).prod| = (l.map fun x => |f x|).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, ih]

private theorem pmap_fin_eq_map {d : Nat} (l : List Nat) (hl : ∀ m ∈ l, m < d + 1)
    (f : Fin (d + 1) → Rat) (g : Nat → Rat)
    (hfg : ∀ m (hm : m ∈ l), f ⟨m, hl m hm⟩ = g m) :
    l.pmap (fun m hm => f ⟨m, hm⟩) hl = l.map g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.pmap, List.map_cons]
    refine congrArg₂ (· :: ·) (hfg a List.mem_cons_self) ?_
    exact ih (fun m hm => hl m (List.mem_cons_of_mem _ hm))
      (fun m hm => hfg m (List.mem_cons_of_mem _ hm))

private theorem prodSqGap_eq_teleRHS (d i : Nat) (hi : 1 ≤ i) (hid : i ≤ d) :
    prodSqGap d i = teleRHS d i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hid
  induction k with
  | zero => exact prodSqGap_self i hi
  | succ k ih =>
    have ih' := ih (by omega)
    let m := i + k
    have hm_ge : i ≤ m := by dsimp only [m]; omega
    have hgap_step : prodSqGap (m + 1) i =
        prodSqGap m i * ((((m + 1 : Nat) : Rat) ^ 2) /
          |((m + 1 : Nat) : Rat) ^ 2 - (i : Rat) ^ 2|) := by
      dsimp only [prodSqGap]
      rw [range'_concat_one 1 m, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, show 1 + m = m + 1 by omega]
      have hne : m + 1 ≠ i := by omega
      simp only [hne, ↓reduceIte]
    have hpos_diff : 0 < ((m + 1 : Nat) : Rat) ^ 2 - (i : Rat) ^ 2 := by
      have hlt : (i : Rat) < ((m + 1 : Nat) : Rat) := by exact_mod_cast (by omega : i < m + 1)
      have hi0 : (0 : Rat) ≤ (i : Rat) := by positivity
      nlinarith
    have hid_i : i = (i - 1) + 1 := by omega
    have hnum_step : ((List.range i).map fun (t : Nat) => ((m + 1 - t : Nat) : Rat)).prod *
        (((m + 1 - i : Nat) : Rat)) =
        ((m + 1 : Nat) : Rat) * ((List.range i).map fun (t : Nat) => ((m - t : Nat) : Rat)).prod := by
      have hL : ((List.range i).map fun (t : Nat) => ((m + 1 - t : Nat) : Rat)).prod =
          ((m + 1 : Nat) : Rat) *
            ((List.range (i - 1)).map fun (t : Nat) => ((m - t : Nat) : Rat)).prod := by
        conv_lhs => rw [hid_i, List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, Function.comp_def, Nat.sub_zero, List.prod_cons]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun (x : Nat) _ => ?_)
        congr 1; omega
      have hR : ((List.range i).map fun (t : Nat) => ((m - t : Nat) : Rat)).prod =
          ((List.range (i - 1)).map fun (t : Nat) => ((m - t : Nat) : Rat)).prod *
            ((m + 1 - i : Nat) : Rat) := by
        conv_lhs => rw [hid_i, List.range_succ]
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        congr 2; omega
      rw [hL, hR]
      ring
    have hden_step : ((List.range i).map fun (t : Nat) => ((m + 1 + t + 1 : Nat) : Rat)).prod *
        ((m + 1 : Nat) : Rat) =
        ((m + 1 + i : Nat) : Rat) * ((List.range i).map fun (t : Nat) =>
          ((m + t + 1 : Nat) : Rat)).prod := by
      have hL : ((List.range i).map fun (t : Nat) => ((m + 1 + t + 1 : Nat) : Rat)).prod =
          ((List.range (i - 1)).map fun (t : Nat) => ((m + 1 + t + 1 : Nat) : Rat)).prod *
            ((m + 1 + i : Nat) : Rat) := by
        conv_lhs => rw [hid_i, List.range_succ]
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        congr 2; omega
      have hR : ((List.range i).map fun (t : Nat) => ((m + t + 1 : Nat) : Rat)).prod =
          ((m + 1 : Nat) : Rat) *
            ((List.range (i - 1)).map fun (t : Nat) => ((m + 1 + t + 1 : Nat) : Rat)).prod := by
        conv_lhs => rw [hid_i, List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, Function.comp_def, List.prod_cons]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun (x : Nat) _ => ?_)
        congr 1; omega
      rw [hL, hR]
      ring
    have hm1_eq : i + (k + 1) = m + 1 := by dsimp only [m]; omega
    rw [hm1_eq, hgap_step, ih', abs_of_pos hpos_diff]
    dsimp only [teleRHS]
    have hdenA_ne : ((List.range i).map fun (t : Nat) => ((m + t + 1 : Nat) : Rat)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro h0; obtain ⟨t, _, ht⟩ := List.mem_map.mp h0
      exact (by omega : m + t + 1 ≠ 0) (by exact_mod_cast ht)
    have hdenB_ne : ((List.range i).map fun (t : Nat) => ((m + 1 + t + 1 : Nat) : Rat)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro h0; obtain ⟨t, _, ht⟩ := List.mem_map.mp h0
      exact (by omega : m + 1 + t + 1 ≠ 0) (by exact_mod_cast ht)
    have hmi_ne : ((m + 1 - i : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : m + 1 - i ≠ 0)
    have hm1_ne : ((m + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have hdiff_fac : ((m + 1 : Nat) : Rat) ^ 2 - (i : Rat) ^ 2 =
        ((m + 1 - i : Nat) : Rat) * ((m + 1 + i : Nat) : Rat) := by
      rw [Nat.cast_sub (by omega : i ≤ m + 1)]
      push_cast
      ring
    rw [hdiff_fac]
    have hnum_div : ((List.range i).map fun (t : Nat) => ((m + 1 - t : Nat) : Rat)).prod =
        (((m + 1 : Nat) : Rat) * ((List.range i).map fun (t : Nat) => ((m - t : Nat) : Rat)).prod) /
          ((m + 1 - i : Nat) : Rat) :=
      eq_div_of_mul_eq hmi_ne hnum_step
    have hden_div : ((List.range i).map fun (t : Nat) => ((m + 1 + t + 1 : Nat) : Rat)).prod =
        (((m + 1 + i : Nat) : Rat) * ((List.range i).map fun (t : Nat) =>
          ((m + t + 1 : Nat) : Rat)).prod) / ((m + 1 : Nat) : Rat) :=
      eq_div_of_mul_eq hm1_ne hden_step
    rw [hnum_div, hden_div]
    have hmi_prod_ne : ((m + 1 + i : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : m + 1 + i ≠ 0)
    dsimp only [m] at *
    push_cast at hdenA_ne hdenB_ne hmi_ne hm1_ne hmi_prod_ne ⊢
    field_simp

private theorem teleRHS_le_two (d i : Nat) (hid : i ≤ d) : teleRHS d i ≤ 2 := by
  dsimp only [teleRHS]
  have hden_pos : 0 < ((List.range i).map fun t => ((d + t + 1 : Nat) : Rat)).prod := by
    refine List.prod_pos ?_
    intro r hr; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    exact_mod_cast (by omega : 0 < d + t + 1)
  have hprod_le : ((List.range i).map fun t => ((d - t : Nat) : Rat)).prod ≤
      ((List.range i).map fun t => ((d + t + 1 : Nat) : Rat)).prod := by
    refine list_prod_le_of_nonneg (List.range i) _ _ ?_ ?_
    · intro t _; positivity
    · intro t _; exact_mod_cast (by omega : d - t ≤ d + t + 1)
  rw [div_le_iff₀ hden_pos]
  linarith

private theorem finRange_succ_eq_cons_pmap (d : Nat) :
    List.finRange (d + 1) =
      ⟨0, Nat.zero_lt_succ d⟩ :: (List.range' 1 d).pmap (fun m hm => ⟨m, hm⟩)
        (fun m hm => by obtain ⟨t, _, rfl⟩ := List.mem_range'.mp hm; omega) := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_finRange, List.length_pmap, List.length_range']
  · intro idx h1 h2
    cases idx with
    | zero => simp
    | succ k =>
      apply Fin.ext
      simp [List.getElem_pmap, List.getElem_range']
      omega

private theorem sumInvSq_eq_list_sum (d : Nat) :
    sumInvSq d = ((List.range' 1 d).map fun (m : Nat) => 1 / ((m : Rat) ^ 2)).sum := by
  induction d with
  | zero => simp [sumInvSq]
  | succ r ih =>
    rw [range'_concat_one 1 r, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ← ih, sumInvSq, show 1 + r = r + 1 by omega]

private theorem abs_lagrangePoly_quadNodes_zero_bound (d : Nat) (i : Fin (d + 1)) :
    |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0| ≤
      if i.val = 0 then (17 / 16 : Rat) else (17 / 256 : Rat) * (1 / ((i.val : Rat) ^ 2)) := by
  dsimp only [lagrangePoly]
  rw [lagrangeFactors_eval]
  have hmap_abs : |((List.finRange (d + 1)).map fun j =>
      if j = i then (1 : Rat) else (0 - quadNode j.val) / (quadNode i.val - quadNode j.val)).prod| =
      ((List.finRange (d + 1)).map fun j =>
        if j = i then (1 : Rat)
        else quadNode j.val / |quadNode j.val - quadNode i.val|).prod := by
    rw [list_prod_abs]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte, zero_sub, abs_div, abs_neg]
      have hqpos : 0 ≤ quadNode j.val := by dsimp only [quadNode]; positivity
      rw [abs_of_nonneg hqpos, abs_sub_comm]
  rw [hmap_abs]
  rw [finRange_succ_eq_cons_pmap d, List.map_cons, List.prod_cons, List.map_pmap]
  by_cases hi0 : i.val = 0
  · have hi_eq : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = i := Fin.ext hi0.symm
    simp only [hi0, ↓reduceIte, hi_eq, one_mul]
    have hprod_eq : ((List.range' 1 d).pmap (fun m (hm : m < d + 1) =>
        if (⟨m, hm⟩ : Fin (d + 1)) = i then (1 : Rat)
        else quadNode m / |quadNode m - quadNode 0|)
        (fun m hm => by obtain ⟨t, _, rfl⟩ := List.mem_range'.mp hm; omega)).prod =
        prodQuadErr d 0 := by
      dsimp only [prodQuadErr]
      congr 1
      refine pmap_fin_eq_map (List.range' 1 d) _ (fun j : Fin (d + 1) =>
        if j = i then (1 : Rat) else quadNode j.val / |quadNode j.val - quadNode 0|) _ ?_
      intro m hm
      obtain ⟨t, ht, hm_eq⟩ := List.mem_range'.mp hm
      rw [Nat.one_mul] at hm_eq
      have hm_ge : 1 ≤ m := by omega
      have hne0 : m ≠ 0 := by omega
      have hm_lt : m < d + 1 := by omega
      have hne_fin : (⟨m, hm_lt⟩ : Fin (d + 1)) ≠ i := by
        intro h; exact hne0 ((congrArg Fin.val h).trans hi0)
      simp only [hne_fin, hne0, ↓reduceIte, quadNode, Nat.cast_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have hpos : 0 < 32 * ((m : Nat) : Rat) ^ 2 := by
        have hkpos : (0 : Rat) < ((m : Nat) : Rat) := by exact_mod_cast hm_ge
        positivity
      have heq_sub : 1 + 32 * ((m : Nat) : Rat) ^ 2 - 1 = 32 * ((m : Nat) : Rat) ^ 2 := by ring
      rw [heq_sub, abs_of_pos hpos]
      field_simp
      ring
    rw [hprod_eq, prodQuadErr_zero_eq]
    exact prodOneAdd32_le_17_16 d
  · have hi_pos : 1 ≤ i.val := by omega
    have hi_le : i.val ≤ d := by omega
    have hne0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ≠ i := fun h =>
      hi0 (congrArg Fin.val h).symm
    simp only [hi0, ↓reduceIte, hne0]
    have hfirst : quadNode 0 / |quadNode 0 - quadNode i.val| =
        1 / (32 * (i.val : Rat) ^ 2) := by
      dsimp only [quadNode]
      have hlt : 1 - (1 + 32 * (i.val : Rat) ^ 2) < 0 := by
        have : (0 : Rat) < (i.val : Rat) := by exact_mod_cast hi_pos
        linarith [sq_pos_of_pos this]
      have hsub : 1 - (1 + 32 * (i.val : Rat) ^ 2) = -(32 * (i.val : Rat) ^ 2) := by ring
      have hpos : 0 ≤ 32 * (i.val : Rat) ^ 2 := by positivity
      simp [hsub, abs_neg, abs_of_nonneg hpos]
    rw [hfirst]
    have htail_eq : ((List.range' 1 d).pmap (fun m (hm : m < d + 1) =>
        if (⟨m, hm⟩ : Fin (d + 1)) = i then (1 : Rat)
        else quadNode m / |quadNode m - quadNode i.val|)
        (fun m hm => by obtain ⟨t, _, rfl⟩ := List.mem_range'.mp hm; omega)).prod =
        prodQuadErr d i.val * prodSqGap d i.val := by
      dsimp only [prodQuadErr, prodSqGap]
      rw [← List.prod_map_mul]
      congr 1
      refine pmap_fin_eq_map (List.range' 1 d) _ (fun j : Fin (d + 1) =>
        if j = i then (1 : Rat) else quadNode j.val / |quadNode j.val - quadNode i.val|) _ ?_
      intro m hm
      obtain ⟨t, ht, hm_eq⟩ := List.mem_range'.mp hm
      rw [Nat.one_mul] at hm_eq
      have hm_lt : m < d + 1 := by omega
      have hm_ge : 1 ≤ m := by omega
      by_cases hmi : m = i.val
      · have hfin : (⟨m, hm_lt⟩ : Fin (d + 1)) = i := Fin.ext hmi
        simp [hmi]
      · have hfin : (⟨m, hm_lt⟩ : Fin (d + 1)) ≠ i :=
          fun h => hmi (congrArg Fin.val h)
        simp only [hfin, hmi, ↓reduceIte, quadNode]
        have hmpos : (0 : Rat) < ((m : Nat) : Rat) := by exact_mod_cast hm_ge
        have hmne : ((m : Nat) : Rat) ≠ 0 := ne_of_gt hmpos
        have hsub_eq : (1 + 32 * ((m : Nat) : Rat) ^ 2) -
            (1 + 32 * (i.val : Rat) ^ 2) =
            32 * (((m : Nat) : Rat) ^ 2 - (i.val : Rat) ^ 2) := by ring
        rw [hsub_eq, abs_mul, abs_of_pos (by norm_num : (0 : Rat) < 32)]
        have hgap_ne : |((m : Nat) : Rat) ^ 2 - (i.val : Rat) ^ 2| ≠ 0 := by
          rw [abs_ne_zero]
          intro h
          have heq : ((m : Nat) : Rat) ^ 2 = (i.val : Rat) ^ 2 := sub_eq_zero.mp h
          have heqn : m ^ 2 = i.val ^ 2 := by exact_mod_cast heq
          exact hmi (by nlinarith)
        field_simp
        ring
    rw [htail_eq, prodSqGap_eq_teleRHS d i.val hi_pos hi_le]
    have hq_nonneg : 0 ≤ prodQuadErr d i.val := by
      refine List.prod_nonneg fun r hr => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      split_ifs <;> positivity
    have ht_nonneg : 0 ≤ teleRHS d i.val := by
      dsimp only [teleRHS]
      refine div_nonneg (mul_nonneg (by norm_num) (List.prod_nonneg fun r hr => ?_))
        (List.prod_nonneg fun r hr => ?_)
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; positivity
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; positivity
    have hprod_bound : prodQuadErr d i.val * teleRHS d i.val ≤ (17 / 16 : Rat) * 2 :=
      mul_le_mul (prodQuadErr_le d i.val) (teleRHS_le_two d i.val hi_le) ht_nonneg (by norm_num)
    have hinv_nonneg : (0 : Rat) ≤ 1 / (32 * (i.val : Rat) ^ 2) := by positivity
    calc
      1 / (32 * (i.val : Rat) ^ 2) * (prodQuadErr d i.val * teleRHS d i.val)
          ≤ 1 / (32 * (i.val : Rat) ^ 2) * ((17 / 16 : Rat) * 2) :=
        mul_le_mul_of_nonneg_left hprod_bound hinv_nonneg
      _ = (17 / 256 : Rat) * (1 / (i.val : Rat) ^ 2) := by ring

private theorem sum_abs_lagrangePoly_quadNodes_le (d : Nat) :
    ((List.finRange (d + 1)).map fun i =>
      |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0|).sum ≤
      (153 / 128 : Rat) := by
  have h1 : ((List.finRange (d + 1)).map fun i =>
      |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0|).sum ≤
      ((List.finRange (d + 1)).map fun i : Fin (d + 1) =>
        if i.val = 0 then (17 / 16 : Rat) else (17 / 256 : Rat) * (1 / ((i.val : Rat) ^ 2))).sum := by
    refine List.sum_le_sum fun i _ => abs_lagrangePoly_quadNodes_zero_bound d i
  have hsum_rhs : ((List.finRange (d + 1)).map fun i : Fin (d + 1) =>
        if i.val = 0 then (17 / 16 : Rat) else (17 / 256 : Rat) * (1 / ((i.val : Rat) ^ 2))).sum =
      (17 / 16 : Rat) + (17 / 256 : Rat) * sumInvSq d := by
    rw [finRange_succ_eq_cons_pmap d, List.map_cons, List.sum_cons]
    simp only [↓reduceIte]
    congr 1
    have heq_map : ((List.range' 1 d).pmap (fun m (hm : m < d + 1) =>
        if (⟨m, hm⟩ : Fin (d + 1)).val = 0 then (17 / 16 : Rat)
        else (17 / 256 : Rat) * (1 / ((⟨m, hm⟩ : Fin (d + 1)).val : Rat) ^ 2))
        (fun m hm => by obtain ⟨t, _, rfl⟩ := List.mem_range'.mp hm; omega)).sum =
        ((List.range' 1 d).map fun (m : Nat) => (17 / 256 : Rat) * (1 / ((m : Rat) ^ 2))).sum := by
      congr 1
      refine pmap_fin_eq_map (List.range' 1 d) _ (fun j : Fin (d + 1) =>
        if j.val = 0 then (17 / 16 : Rat) else (17 / 256 : Rat) * (1 / ((j.val : Rat) ^ 2))) _ ?_
      intro m hm
      obtain ⟨t, _, hm_eq⟩ := List.mem_range'.mp hm
      have hne0 : m ≠ 0 := by omega
      simp [hne0]
    rw [List.map_pmap, heq_map, sumInvSq_eq_list_sum d, List.sum_map_mul_left]
  have h2 := sumInvSq_le_two d
  linarith

private def fallingRatPoly (m : Nat) : Nat → List Rat
  | 0 => [1]
  | k + 1 => ratPolyMul [- ((k : Rat) / ((m - k : Nat) : Rat)),
      1 / ((m - k : Nat) : Rat)] (fallingRatPoly m k)

private theorem fallingRatPoly_length_le (m k : Nat) :
    (fallingRatPoly m k).length ≤ k + 1 := by
  induction k with
  | zero => simp [fallingRatPoly]
  | succ k ih =>
    dsimp only [fallingRatPoly]
    have hmul := ratPolyMul_length_le [-((k : Rat) / ((m - k : Nat) : Rat)),
        1 / ((m - k : Nat) : Rat)] (fallingRatPoly m k) 1 k
      (by simp only [List.length_cons, List.length_nil]; omega) ih
    omega

private theorem fallingRatPoly_eval (m k w : Nat) (hkm : k ≤ m) :
    ratPolyEval (fallingRatPoly m k) (w : Rat) =
      ((Nat.descFactorial w k : Nat) : Rat) / ((Nat.descFactorial m k : Nat) : Rat) := by
  induction k with
  | zero => simp [fallingRatPoly, ratPolyEval]
  | succ k ih =>
    have hkm' : k ≤ m := Nat.le_of_succ_le hkm
    have ih' := ih hkm'
    dsimp only [fallingRatPoly]
    rw [ratPolyMul_eval, ih']
    rw [Nat.descFactorial_succ w k, Nat.descFactorial_succ m k]
    have hlin : ratPolyEval [-((k : Rat) / ((m - k : Nat) : Rat)),
        1 / ((m - k : Nat) : Rat)] (w : Rat) =
        ((w : Rat) - (k : Rat)) / ((m - k : Nat) : Rat) := by
      simp only [ratPolyEval, mul_zero, add_zero]
      ring
    rw [hlin]
    by_cases hkw : k ≤ w
    · have hsub : (w : Rat) - (k : Rat) = ((w - k : Nat) : Rat) := by
        rw [Nat.cast_sub hkw]
      rw [hsub]
      push_cast
      ring
    · have hzero : w - k = 0 := by omega
      have hwlt : w < k := by omega
      have hdesc0 : Nat.descFactorial w k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hwlt
      simp [hzero, hdesc0]

/-- Symmetrizes a `RatConjPoly m` into a univariate `ℚ`-polynomial evaluated on Hamming weights. -/
def symmRatConjPoly {m : Nat} (P : RatConjPoly m) : List Rat :=
  ratPolySum (P.map fun t => ratPolyScale t.1 (fallingRatPoly m t.2.card))

private theorem symmRatConjPoly_length_le {m d : Nat} (P : RatConjPoly m)
    (hdeg : ∀ t ∈ P, t.2.card ≤ d) :
    (symmRatConjPoly P).length ≤ d + 1 := by
  dsimp only [symmRatConjPoly]
  refine ratPolySum_length_le _ (d + 1) fun q hq => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  rw [ratPolyScale_length]
  exact le_trans (fallingRatPoly_length_le m t.2.card) (Nat.succ_le_succ (hdeg t ht))

private theorem symmRatConjPoly_eval_mul_choose {m d w : Nat} (hd : d ≤ m) (_hw : w ≤ m)
    (P : RatConjPoly m) (hdeg : ∀ t ∈ P, t.2.card ≤ d) :
    ratPolyEval (symmRatConjPoly P) (w : Rat) * ((Nat.choose m w : Nat) : Rat) =
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
        evalRatConjPoly P (fun i => decide (i ∈ U)) := by
  dsimp only [symmRatConjPoly, evalRatConjPoly]
  rw [ratPolySum_eval, List.map_map, ← List.sum_map_mul_right]
  have hRHS_aux : ∀ Q : RatConjPoly m, (∀ t ∈ Q, t.2.card ≤ d) →
      (Q.map fun t => (((fun p => ratPolyEval p (w : Rat)) ∘
          fun t => ratPolyScale t.1 (fallingRatPoly m t.2.card)) t) *
          ((Nat.choose m w : Nat) : Rat)).sum =
        ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
          (Q.map fun t => if ∀ i ∈ t.2, decide (i ∈ U) = true then t.1 else 0).sum := by
    intro Q hQdeg
    induction Q with
    | nil => simp
    | cons t rest ih =>
      have htdeg : t.2.card ≤ d := hQdeg t List.mem_cons_self
      have hrest : ∀ t' ∈ rest, t'.2.card ≤ d := fun t' ht' =>
        hQdeg t' (List.mem_cons_of_mem _ ht')
      have ih' := ih hrest
      have hterm_lhs :
          (((fun p => ratPolyEval p (w : Rat)) ∘
            fun t => ratPolyScale t.1 (fallingRatPoly m t.2.card)) t) *
            ((Nat.choose m w : Nat) : Rat) =
          t.1 * (((if t.2.card ≤ w then Nat.choose (m - t.2.card) (w - t.2.card)
            else 0 : Nat) : Rat)) := by
        dsimp only [Function.comp_def]
        have htm : t.2.card ≤ m := le_trans htdeg hd
        rw [ratPolyScale_eval, fallingRatPoly_eval m t.2.card w htm]
        have hdesc_ne : ((Nat.descFactorial m t.2.card : Nat) : Rat) ≠ 0 := by
          have hpos : 0 < Nat.descFactorial m t.2.card := Nat.descFactorial_pos.mpr htm
          exact_mod_cast (Nat.ne_of_gt hpos)
        have hrel : (Nat.choose m w * Nat.descFactorial w t.2.card : Rat) =
            ((if t.2.card ≤ w then Nat.choose (m - t.2.card) (w - t.2.card) else 0) *
              Nat.descFactorial m t.2.card : Rat) := by
          exact_mod_cast choose_mul_descFactorial_eq m w t.2.card htm
        rw [mul_assoc, div_mul_eq_mul_div, mul_comm ((Nat.descFactorial w t.2.card : Nat) : Rat) _,
          hrel, mul_div_cancel_right₀ _ hdesc_ne]
      have hcard_eq := sum_powersetCard_subset_card m w t.2
      have hsum_term : (∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
          if ∀ i ∈ t.2, decide (i ∈ U) = true then t.1 else 0) =
          t.1 * ((∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
            if t.2 ⊆ U then (1 : Nat) else 0 : Nat) : Rat) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        have hiff : (∀ i ∈ t.2, decide (i ∈ U) = true) ↔ t.2 ⊆ U := by
          rw [Finset.subset_iff]
          simp only [decide_eq_true_eq]
        by_cases hsub : t.2 ⊆ U
        · have htrue : (∀ i ∈ t.2, decide (i ∈ U) = true) = True :=
            propext ⟨fun _ => trivial, fun _ => hiff.mpr hsub⟩
          have hsubt : (t.2 ⊆ U) = True := propext ⟨fun _ => trivial, fun _ => hsub⟩
          simp only [htrue, hsubt, ↓reduceIte, Nat.cast_one, mul_one]
        · have hfalse : (∀ i ∈ t.2, decide (i ∈ U) = true) = False :=
            propext ⟨fun h => hsub (hiff.mp h), False.elim⟩
          have hsubf : (t.2 ⊆ U) = False := propext ⟨hsub, False.elim⟩
          simp only [hfalse, hsubf, ↓reduceIte, Nat.cast_zero, mul_zero]
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [hterm_lhs, ih', hsum_term, hcard_eq]
  exact hRHS_aux P hdeg

/-- **Elementary `ℚ` Minsky–Papert & Quadratic-Node Lagrange `OR_m` Lower Bound:**
Any bounded-degree `RatConjPoly m` with `m ≥ 1 + 32 * d²` that is `≥ R` on `0^m` and
bounded in `[0, U]` on every nonzero Boolean input satisfies `R ≤ (153 / 128) * U`. -/
theorem poly_lagrange_or_bound {m d : Nat} (hm : 1 + 32 * d ^ 2 ≤ m)
    (P : RatConjPoly m) (hdeg : ∀ t ∈ P, t.2.card ≤ d) (R U : Rat)
    (hR0 : R ≤ evalRatConjPoly P (fun _ => false))
    (hnonneg : ∀ z : Fin m → Bool, (∃ i, z i = true) → 0 ≤ evalRatConjPoly P z)
    (hU : ∀ z : Fin m → Bool, (∃ i, z i = true) → evalRatConjPoly P z ≤ U) :
    R ≤ (153 / 128 : Rat) * U := by
  have hd_le_m : d ≤ m := by
    have : d ≤ d ^ 2 := by nlinarith
    omega
  let p := symmRatConjPoly P
  have hp_len : p.length ≤ d + 1 := symmRatConjPoly_length_le P hdeg
  have hp0 : R ≤ ratPolyEval p 0 := by
    have h0 := symmRatConjPoly_eval_mul_choose hd_le_m (Nat.zero_le m) P hdeg
    simp only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Finset.powersetCard_zero, Finset.sum_singleton, Finset.notMem_empty,
      decide_false] at h0
    dsimp only [p]
    linarith
  have hp_nodes : ∀ i : Fin (d + 1),
      0 ≤ ratPolyEval p (quadNode i.val) ∧ ratPolyEval p (quadNode i.val) ≤ U := by
    intro i
    let w := 1 + 32 * i.val ^ 2
    have hw_pos : 1 ≤ w := by dsimp only [w]; omega
    have hw_le : w ≤ m := by
      have hi : i.val ≤ d := by omega
      have hsq : i.val ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hi 2
      dsimp only [w]
      omega
    have hchoose_pos : (0 : Rat) < ((Nat.choose m w : Nat) : Rat) := by
      exact_mod_cast Nat.choose_pos hw_le
    have hq := symmRatConjPoly_eval_mul_choose hd_le_m hw_le P hdeg
    have hw_cast : (w : Rat) = quadNode i.val := by
      dsimp only [w, quadNode]; push_cast; ring
    rw [hw_cast] at hq
    have hsum_nonneg : 0 ≤ ∑ U' ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
        evalRatConjPoly P (fun j => decide (j ∈ U')) := by
      refine Finset.sum_nonneg fun U' hU' => ?_
      have hcard := (Finset.mem_powersetCard.mp hU').2
      have hne : U'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      exact hnonneg _ ⟨j, decide_eq_true hj⟩
    have hsum_le : (∑ U' ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
        evalRatConjPoly P (fun j => decide (j ∈ U'))) ≤
        U * ((Nat.choose m w : Nat) : Rat) := by
      have hconst : U * ((Nat.choose m w : Nat) : Rat) =
          ∑ _U' ∈ (Finset.univ : Finset (Fin m)).powersetCard w, U := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm]
      rw [hconst]
      refine Finset.sum_le_sum fun U' hU' => ?_
      have hcard := (Finset.mem_powersetCard.mp hU').2
      have hne : U'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      exact hU _ ⟨j, decide_eq_true hj⟩
    constructor
    · have hmul0 : 0 ≤ ratPolyEval p (quadNode i.val) * ((Nat.choose m w : Nat) : Rat) := by
        dsimp only [p]; linarith
      exact nonneg_of_mul_nonneg_left hmul0 hchoose_pos
    · have hmulU : ratPolyEval p (quadNode i.val) * ((Nat.choose m w : Nat) : Rat) ≤
          U * ((Nat.choose m w : Nat) : Rat) := by
        dsimp only [p]; linarith
      exact le_of_mul_le_mul_right hmulU hchoose_pos
  have hU_nonneg : 0 ≤ U :=
    le_trans (hp_nodes ⟨0, Nat.zero_lt_succ d⟩).1 (hp_nodes ⟨0, Nat.zero_lt_succ d⟩).2
  have hinterp := ratPoly_lagrange_interp (fun i : Fin (d + 1) => quadNode i.val)
    quadNode_inj p hp_len
  have hbound : ratPolyEval p 0 ≤
      U * ((List.finRange (d + 1)).map fun i =>
        |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0|).sum := by
    rw [hinterp, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun i _ => ?_
    calc
      ratPolyEval p (quadNode i.val) *
          ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0
          ≤ |ratPolyEval p (quadNode i.val) *
              ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0| :=
        le_abs_self _
      _ = |ratPolyEval p (quadNode i.val)| *
            |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0| :=
        abs_mul _ _
      _ = ratPolyEval p (quadNode i.val) *
            |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0| := by
        rw [abs_of_nonneg (hp_nodes i).1]
      _ ≤ U * |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0| :=
        mul_le_mul_of_nonneg_right (hp_nodes i).2 (abs_nonneg _)
  have hsum_le := sum_abs_lagrangePoly_quadNodes_le d
  have hmul_sum : U * ((List.finRange (d + 1)).map fun i =>
      |ratPolyEval (lagrangePoly (fun k : Fin (d + 1) => quadNode k.val) i) 0|).sum ≤
      U * (153 / 128 : Rat) :=
    mul_le_mul_of_nonneg_left hsum_le hU_nonneg
  linarith

/-- Contradiction form of `poly_lagrange_or_bound` when `0 < R` and `U ≤ (5 / 8) * R`. -/
theorem poly_lagrange_or_contradiction {m d : Nat} (hm : 1 + 32 * d ^ 2 ≤ m)
    (P : RatConjPoly m) (hdeg : ∀ t ∈ P, t.2.card ≤ d) {R U : Rat} (hR : 0 < R)
    (hRU : U ≤ (5 / 8 : Rat) * R)
    (hR0 : R ≤ evalRatConjPoly P (fun _ => false))
    (hnonneg : ∀ z : Fin m → Bool, (∃ i, z i = true) → 0 ≤ evalRatConjPoly P z)
    (hU : ∀ z : Fin m → Bool, (∃ i, z i = true) → evalRatConjPoly P z ≤ U) :
    False := by
  have hbound := poly_lagrange_or_bound hm P hdeg R U hR0 hnonneg hU
  linarith


end PNP.BCEIPTFNP

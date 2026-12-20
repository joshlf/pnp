/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25HeightExprCore

/-!
# Section 10b: Tight Height Lower Bound (`Proposition 10.8`, `Lemmas 10.9-10.13`, `Theorem 10.6`)

This module formalizes Section 10.3 (`Proposition 10.8`, `Lemmas 10.9-10.13`, and `Theorem 10.6`)
of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Block Invariants and Word Decomposition (`Properties 1-6`, `Lemmas 10.9-10.13`):**
   - Structural reachability properties for `B_{n,m}` blocks, condition `(C)` invariance under
     flattening, and level-induction diagonal infinity propagation.
2. **Height Lower Bound and Main Hierarchy Theorem:**
   - `prop10_8_no_tractable_witness_pred` and `thm10_6_height_hierarchy`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 4: Non-Existence of Height `< n` Witnesses (`Prop 10.8`, `Lem 10.9-10.13`, `Thm 10.6`) -/

private def evalWordBnm (n m : Nat) : List (Fin n) -> Mat Omega 3 3
  | [] => Mat.idMat srOmega 3
  | a :: ws => Mat.mul srOmega (matBnm n m a) (evalWordBnm n m ws)

private theorem evalWordBnm_append (n m : Nat) (u v : List (Fin n)) :
    evalWordBnm n m (u ++ v) = Mat.mul srOmega (evalWordBnm n m u) (evalWordBnm n m v) := by
  induction u with
  | nil => simp only [List.nil_append, evalWordBnm, Mat.idMat_mul]
  | cons a us ih => simp only [List.cons_append, evalWordBnm, ih, Mat.mul_assoc]

private def evalWordBn1 (n : Nat) : List (Fin n) -> Omega
  | [] => .zero
  | a :: ws => Omega.add (valBn1 a) (evalWordBn1 n ws)

private theorem evalWordBn1_append (n : Nat) (u v : List (Fin n)) :
    evalWordBn1 n (u ++ v) = Omega.add (evalWordBn1 n u) (evalWordBn1 n v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, evalWordBn1]
    cases evalWordBn1 n v <;> rfl
  | cons a us ih =>
    simp only [List.cons_append, evalWordBn1, ih, Omega.add_assoc]

private theorem evalWordBn1_ne_negInf (n : Nat) (w : List (Fin n)) :
    Not (evalWordBn1 n w = .negInf) := by
  induction w with
  | nil => intro h; cases h
  | cons a ws ih =>
    dsimp only [evalWordBn1]
    have ha : valBn1 a = .zero \/ valBn1 a = .one := by
      dsimp only [valBn1]; by_cases h : a.val = 0 <;> simp [h]
    cases ha with
    | inl h0 =>
      rw [h0]; cases hw : evalWordBn1 n ws with
      | negInf => exact absurd hw ih
      | zero => intro h; cases h
      | one => intro h; cases h
      | infty => intro h; cases h
    | inr h1 =>
      rw [h1]; cases hw : evalWordBn1 n ws with
      | negInf => exact absurd hw ih
      | zero => intro h; cases h
      | one => intro h; cases h
      | infty => intro h; cases h

private theorem evalWordBn1_eq_one_of_gt {n : Nat} (w : List (Fin n))
    (hex : exists a : Fin n, MemL a w /\ 0 < a.val) :
    evalWordBn1 n w = .one := by
  induction w with
  | nil => cases hex with | intro a ha => cases ha.1
  | cons b bs ih =>
    cases hex with | intro a ha =>
    cases List.mem_cons.mp ha.1 with
    | inl heq =>
      subst heq
      dsimp only [evalWordBn1, valBn1]
      rw [ite_eq_right (by omega)]
      cases hb : evalWordBn1 n bs with
      | negInf => exact absurd hb (evalWordBn1_ne_negInf n bs)
      | zero => rfl
      | one => rfl
      | infty =>
        exfalso
        have hle : forall u : List (Fin n), Omega.le (evalWordBn1 n u) .one := by
          intro u; induction u with
          | nil => trivial
          | cons c cs ihc =>
            dsimp only [evalWordBn1, valBn1]
            by_cases hc : c.val = 0 <;> simp only [hc, ite_true, ite_false] <;>
              cases hcs : evalWordBn1 n cs <;> rw [hcs] at ihc <;> first | trivial | cases ihc
        have h1 := hle bs; rw [hb] at h1; cases h1
    | inr hmem =>
      have hbs := ih (Exists.intro a (And.intro hmem ha.2))
      dsimp only [evalWordBn1, valBn1]; rw [hbs]
      by_cases hb : b.val = 0 <;> simp [hb, Omega.add]

private theorem inMBarAB_autAnBn_word (n : Nat) {e : SemigroupElem 1 (bnStates n) OmegaBar}
    (he : InMBarAB (autAn n) (autBn n) e) :
    exists w : List (Fin n), Not (w = []) /\
      e.ofBar = .elem (Fin.mk 0 Nat.zero_lt_one) .one (Fin.mk 0 Nat.zero_lt_one)
        (Mat.ofBar (Mat.barNMax ((autBn n).evalMat w))) := by
  let q0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
  induction he with
  | gen a p q =>
    have hp : p = q0 := Subsingleton.elim p q0
    have hq : q = q0 := Subsingleton.elim q q0
    subst hp; subst hq
    refine Exists.intro [a] (And.intro (by intro h; cases h) ?_)
    dsimp only [genStepBar, genStepNMax, SemigroupElem.barNMax, SemigroupElem.ofBar,
      MaxPlusAutomaton.evalMat]
    have h1 : Mat.mul srNMax ((autBn n).trans a) (Mat.idMat srNMax (bnStates n)) = (autBn n).trans a :=
      Mat.mul_idMat srNMax _
    rw [h1]; rfl
  | mul _ _ ih1 ih2 =>
    cases ih1 with | intro w1 hw1 => cases ih2 with | intro w2 hw2 =>
    have hne12 : Not (w1 ++ w2 = []) := by
      cases w1 with | nil => exact absurd rfl hw1.1 | cons _ _ => intro h; cases h
    refine Exists.intro (w1 ++ w2) (And.intro hne12 ?_)
    rw [SemigroupElem.ofBar_mul, hw1.2, hw2.2]
    dsimp only [SemigroupElem.mul]; rw [ite_eq_left rfl]
    have hadd : srOmega.add .one .one = .one := rfl
    have hmat : Mat.mul srOmega (Mat.ofBar (Mat.barNMax ((autBn n).evalMat w1)))
        (Mat.ofBar (Mat.barNMax ((autBn n).evalMat w2))) =
        Mat.ofBar (Mat.barNMax ((autBn n).evalMat (w1 ++ w2))) := by
      rw [<- Mat.ofBar_mul, <- Mat.barNMax_mul, <- MaxPlusAutomaton.evalMat_append]
    rw [hadd, hmat]

private theorem isBlockDiag_evalMat_autBn (n : Nat) (w : List (Fin n)) :
    IsBlockDiag n (Mat.ofBar (Mat.barNMax ((autBn n).evalMat w))) := by
  induction w with
  | nil =>
    intro s t hne
    have hneq : Not (s = t) := fun h => hne (by rw [h])
    dsimp only [MaxPlusAutomaton.evalMat, Mat.ofBar, Mat.barNMax, Mat.idMat, srNMax]
    rw [ite_eq_right hneq]; rfl
  | cons a ws ih =>
    have hmul : Mat.ofBar (Mat.barNMax ((autBn n).evalMat (a :: ws))) =
        Mat.mul srOmega (Mat.ofBar (Mat.barNMax ((autBn n).trans a)))
          (Mat.ofBar (Mat.barNMax ((autBn n).evalMat ws))) := by
      change Mat.ofBar (Mat.barNMax (Mat.mul srNMax ((autBn n).trans a) ((autBn n).evalMat ws))) = _
      rw [Mat.barNMax_mul, Mat.ofBar_mul]
    rw [hmul]; exact isBlockDiag_mul (isBlockDiag_gen a) ih

private theorem block1_evalMat_autBn (n : Nat) (w : List (Fin n)) :
    block1 (Mat.ofBar (Mat.barNMax ((autBn n).evalMat w))) = evalWordBn1 n w := by
  induction w with
  | nil =>
    dsimp only [block1, MaxPlusAutomaton.evalMat, Mat.ofBar, Mat.barNMax, Mat.idMat, srNMax, evalWordBn1]
    rw [ite_eq_left rfl]; rfl
  | cons a ws ih =>
    have hmul : Mat.ofBar (Mat.barNMax ((autBn n).evalMat (a :: ws))) =
        Mat.mul srOmega (Mat.ofBar (Mat.barNMax ((autBn n).trans a)))
          (Mat.ofBar (Mat.barNMax ((autBn n).evalMat ws))) := by
      change Mat.ofBar (Mat.barNMax (Mat.mul srNMax ((autBn n).trans a) ((autBn n).evalMat ws))) = _
      rw [Mat.barNMax_mul, Mat.ofBar_mul]
    rw [hmul, block1_mul (isBlockDiag_gen a), block1_gen, ih]; rfl

private theorem blockM_evalMat_autBn (n m : Nat) (hm1 : 1 <= m) (hmn : m < n) (w : List (Fin n)) :
    blockM m hm1 hmn (Mat.ofBar (Mat.barNMax ((autBn n).evalMat w))) = evalWordBnm n m w := by
  induction w with
  | nil =>
    funext i j
    dsimp only [blockM, MaxPlusAutomaton.evalMat, Mat.ofBar, Mat.barNMax, Mat.idMat, srNMax, evalWordBnm, srOmega]
    by_cases hij : i = j
    . subst hij
      rw [ite_eq_left (rfl : stateBm n m hm1 hmn i = stateBm n m hm1 hmn i),
        ite_eq_left (rfl : i = i)]
      rfl
    . have hneq : Not (stateBm n m hm1 hmn i = stateBm n m hm1 hmn j) := fun heq => by
        have hval := congrArg Fin.val heq; dsimp only [stateBm] at hval; exact hij (Fin.ext (by omega))
      rw [ite_eq_right hneq, ite_eq_right hij]; rfl
  | cons a ws ih =>
    have hmul : Mat.ofBar (Mat.barNMax ((autBn n).evalMat (a :: ws))) =
        Mat.mul srOmega (Mat.ofBar (Mat.barNMax ((autBn n).trans a)))
          (Mat.ofBar (Mat.barNMax ((autBn n).evalMat ws))) := by
      change Mat.ofBar (Mat.barNMax (Mat.mul srNMax ((autBn n).trans a) ((autBn n).evalMat ws))) = _
      rw [Mat.barNMax_mul, Mat.ofBar_mul]
    rw [hmul, blockM_mul m hm1 hmn (isBlockDiag_gen a), blockM_gen, ih]; rfl

private theorem omega_add_ne_negInf {x y : Omega} (hx : Not (x = .negInf)) (hy : Not (y = .negInf)) :
    Not (Omega.add x y = .negInf) := by
  cases x <;> cases y <;> simp_all [Omega.add]

private theorem mul_entry_ne_negInf {d : Nat} {P Q : Mat Omega d d} (i k j : Fin d)
    (h1 : Not (P i k = .negInf)) (h2 : Not (Q k j = .negInf)) :
    Not (Mat.mul srOmega P Q i j = .negInf) := by
  have hle : Omega.le (Omega.add (P i k) (Q k j)) (Mat.mul srOmega P Q i j) :=
    Mat.add_le_mul srOmega P Q i k j
  intro hneg; rw [hneg] at hle
  cases hadd : Omega.add (P i k) (Q k j) with
  | negInf => exact omega_add_ne_negInf h1 h2 hadd
  | zero => rw [hadd] at hle; cases hle
  | one => rw [hadd] at hle; cases hle
  | infty => rw [hadd] at hle; cases hle

private theorem mul_entry_eq_infty {d : Nat} {P Q : Mat Omega d d} (i k j : Fin d)
    (h1 : (P i k = .infty /\ Not (Q k j = .negInf)) \/ (Not (P i k = .negInf) /\ Q k j = .infty)) :
    Mat.mul srOmega P Q i j = .infty := by
  have hle : Omega.le (Omega.add (P i k) (Q k j)) (Mat.mul srOmega P Q i j) :=
    Mat.add_le_mul srOmega P Q i k j
  have hinf : Omega.add (P i k) (Q k j) = .infty := by
    cases h1 with
    | inl hp => cases hx : P i k <;> cases hy : Q k j <;> rw [hx, hy] at hp <;> simp_all [Omega.add]
    | inr hp => cases hx : P i k <;> cases hy : Q k j <;> rw [hx, hy] at hp <;> simp_all [Omega.add]
  rw [hinf] at hle
  cases hm : Mat.mul srOmega P Q i j <;> rw [hm] at hle <;> first | rfl | cases hle

private def f0 : Fin 3 := Fin.mk 0 (by omega)
private def f1 : Fin 3 := Fin.mk 1 (by omega)
private def f2 : Fin 3 := Fin.mk 2 (by omega)

/-- Structural invariant (`Properties 1, 2, 3, 6`) preserved by all `B_{n,m}` expressions. -/
private def Props1236 (P : Mat Omega 3 3) : Prop :=
  Not (P f0 f0 = .negInf) /\
  (Not (P f1 f1 = .negInf) \/ Not (P f1 f2 = .negInf)) /\
  (Not (P f2 f1 = .negInf) \/ Not (P f2 f2 = .negInf)) /\
  (Not (P f0 f1 = .negInf) \/ Not (P f1 f1 = .negInf))

private theorem props1236_id : Props1236 (Mat.idMat srOmega 3) :=
  And.intro (by decide) (And.intro (Or.inl (by decide)) (And.intro (Or.inr (by decide)) (Or.inr (by decide))))

private theorem props1236_letter {n m : Nat} (hm1 : 1 <= m) (a : Fin n) :
    Props1236 (matBnm n m a) := by
  rcases Nat.lt_trichotomy a.val m with hlt | heq | hgt
  . by_cases h0 : a.val = 0
    . rw [(matBnm_eq_cases hm1 a).1 h0]
      exact And.intro (by decide) (And.intro (Or.inl (by decide)) (And.intro (Or.inr (by decide)) (Or.inr (by decide))))
    . rw [(matBnm_eq_cases hm1 a).2.1 (by omega) hlt]
      exact And.intro (by decide) (And.intro (Or.inl (by decide)) (And.intro (Or.inr (by decide)) (Or.inr (by decide))))
  . rw [(matBnm_eq_cases hm1 a).2.2.1 heq]
    exact And.intro (by decide) (And.intro (Or.inr (by decide)) (And.intro (Or.inr (by decide)) (Or.inl (by decide))))
  . rw [(matBnm_eq_cases hm1 a).2.2.2 hgt]
    exact And.intro (by decide) (And.intro (Or.inl (by decide)) (And.intro (Or.inl (by decide)) (Or.inr (by decide))))

private theorem props1236_mul {P Q : Mat Omega 3 3} (hp : Props1236 P) (hq : Props1236 Q) :
    Props1236 (Mat.mul srOmega P Q) := by
  refine And.intro (mul_entry_ne_negInf f0 f0 f0 hp.1 hq.1) (And.intro ?_ (And.intro ?_ ?_))
  . rcases hp.2.1 with h11 | h12
    . rcases hq.2.1 with q11 | q12
      . exact Or.inl (mul_entry_ne_negInf f1 f1 f1 h11 q11)
      . exact Or.inr (mul_entry_ne_negInf f1 f1 f2 h11 q12)
    . rcases hq.2.2.1 with q21 | q22
      . exact Or.inl (mul_entry_ne_negInf f1 f2 f1 h12 q21)
      . exact Or.inr (mul_entry_ne_negInf f1 f2 f2 h12 q22)
  . rcases hp.2.2.1 with h21 | h22
    . rcases hq.2.1 with q11 | q12
      . exact Or.inl (mul_entry_ne_negInf f2 f1 f1 h21 q11)
      . exact Or.inr (mul_entry_ne_negInf f2 f1 f2 h21 q12)
    . rcases hq.2.2.1 with q21 | q22
      . exact Or.inl (mul_entry_ne_negInf f2 f2 f1 h22 q21)
      . exact Or.inr (mul_entry_ne_negInf f2 f2 f2 h22 q22)
  . rcases hq.2.2.2 with q01 | q11
    . exact Or.inl (mul_entry_ne_negInf f0 f0 f1 hp.1 q01)
    . rcases hp.2.2.2 with p01 | p11
      . exact Or.inl (mul_entry_ne_negInf f0 f1 f1 p01 q11)
      . exact Or.inr (mul_entry_ne_negInf f1 f1 f1 p11 q11)

private theorem props1236_of_bar {P Q : Mat Omega 3 3} (hbar : Mat.bar P = Mat.bar Q)
    (hp : Props1236 P) : Props1236 Q := by
  have hne : forall i j : Fin 3, Not (P i j = .negInf) -> Not (Q i j = .negInf) := fun i j h => by
    have hb := congrFun (congrFun hbar i) j
    dsimp only [Mat.bar] at hb
    cases hpi : P i j <;> cases hqi : Q i j <;> simp_all [Omega.bar]
  exact And.intro (hne f0 f0 hp.1)
    (And.intro (hp.2.1.imp (hne f1 f1) (hne f1 f2))
      (And.intro (hp.2.2.1.imp (hne f2 f1) (hne f2 f2))
        (hp.2.2.2.imp (hne f0 f1) (hne f1 f1))))

private theorem props1236_word {n m : Nat} (hm1 : 1 <= m) (w : List (Fin n)) :
    Props1236 (evalWordBnm n m w) := by
  induction w with
  | nil => exact props1236_id
  | cons a ws ih => exact props1236_mul (props1236_letter hm1 a) ih

private theorem prop4_word {n m : Nat} (hm1 : 1 <= m) (w : List (Fin n))
    (hgt : exists a : Fin n, MemL a w /\ m < a.val) :
    Not (evalWordBnm n m w f1 f0 = .negInf) /\ Not (evalWordBnm n m w f2 f0 = .negInf) := by
  induction w with
  | nil => cases hgt with | intro a ha => cases ha.1
  | cons b bs ih =>
    cases hgt with | intro a ha =>
    cases List.mem_cons.mp ha.1 with
    | inl heq =>
      subst heq
      have hbg : matBnm n m a = matGt := (matBnm_eq_cases hm1 a).2.2.2 ha.2
      have h10 : Not (matBnm n m a f1 f0 = .negInf) := by rw [hbg]; decide
      have h20 : Not (matBnm n m a f2 f0 = .negInf) := by rw [hbg]; decide
      have h00 := (props1236_word hm1 bs).1
      exact And.intro (mul_entry_ne_negInf f1 f0 f0 h10 h00) (mul_entry_ne_negInf f2 f0 f0 h20 h00)
    | inr hmem =>
      have hbs := ih (Exists.intro a (And.intro hmem ha.2))
      have hb := props1236_letter hm1 b
      exact And.intro
        (hb.2.1.elim (fun h => mul_entry_ne_negInf f1 f1 f0 h hbs.1)
          (fun h => mul_entry_ne_negInf f1 f2 f0 h hbs.2))
        (hb.2.2.1.elim (fun h => mul_entry_ne_negInf f2 f1 f0 h hbs.1)
          (fun h => mul_entry_ne_negInf f2 f2 f0 h hbs.2))

private theorem evalWordBnm_no_am {n m : Nat} (hm1 : 1 <= m) (w : List (Fin n))
    (hno : forall a : Fin n, MemL a w -> Not (a.val = m)) :
    Not (evalWordBnm n m w f1 f1 = .negInf) := by
  induction w with
  | nil =>
    dsimp only [evalWordBnm, Mat.idMat, srOmega]; rw [ite_eq_left rfl]; intro h; cases h
  | cons a ws ih =>
    have hna := hno a List.mem_cons_self
    have ha11 : Not (matBnm n m a f1 f1 = .negInf) := by
      rcases Nat.lt_trichotomy a.val m with hlt | heq | hgt
      . by_cases h0 : a.val = 0
        . rw [(matBnm_eq_cases hm1 a).1 h0]; decide
        . rw [(matBnm_eq_cases hm1 a).2.1 (by omega) hlt]; decide
      . exact absurd heq hna
      . rw [(matBnm_eq_cases hm1 a).2.2.2 hgt]; decide
    exact mul_entry_ne_negInf f1 f1 f1 ha11 (ih (fun b hb => hno b (List.mem_cons_of_mem a hb)))

private theorem prop5_all_am_followed {n m : Nat} (hm1 : 1 <= m) :
    forall w : List (Fin n),
      (forall p s : List (Fin n), forall a : Fin n,
        w = p ++ (a :: s) -> a.val = m -> exists b : Fin n, MemL b s /\ m < b.val) ->
      Not (evalWordBnm n m w f1 f1 = .negInf) /\
      ((exists b : Fin n, MemL b w /\ m < b.val) -> Not (evalWordBnm n m w f2 f1 = .negInf)) := by
  intro w
  induction w with
  | nil =>
    intro _
    refine And.intro ?_ (fun h => by cases h with | intro b hb => cases hb.1)
    dsimp only [evalWordBnm, Mat.idMat, srOmega]; rw [ite_eq_left rfl]; intro h; cases h
  | cons a ws ih =>
    intro hfol
    have hfol_ws : forall p s : List (Fin n), forall c : Fin n,
        ws = p ++ (c :: s) -> c.val = m -> exists b : Fin n, MemL b s /\ m < b.val := by
      intro p s c hws hc; exact hfol (a :: p) s c (by simp [hws]) hc
    have ih' := ih hfol_ws
    have h11 : Not (evalWordBnm n m (a :: ws) f1 f1 = .negInf) := by
      by_cases ham : a.val = m
      . have hgt_ws := hfol [] ws a rfl ham
        have h12 : Not (matBnm n m a f1 f2 = .negInf) := by
          rw [(matBnm_eq_cases hm1 a).2.2.1 ham]; decide
        exact mul_entry_ne_negInf f1 f2 f1 h12 (ih'.2 hgt_ws)
      . have ha11 : Not (matBnm n m a f1 f1 = .negInf) := by
          rcases Nat.lt_trichotomy a.val m with hlt | heq | hgt
          . by_cases h0 : a.val = 0
            . rw [(matBnm_eq_cases hm1 a).1 h0]; decide
            . rw [(matBnm_eq_cases hm1 a).2.1 (by omega) hlt]; decide
          . exact absurd heq ham
          . rw [(matBnm_eq_cases hm1 a).2.2.2 hgt]; decide
        exact mul_entry_ne_negInf f1 f1 f1 ha11 ih'.1
    refine And.intro h11 (fun hgt => ?_)
    by_cases hagt : m < a.val
    . have h21 : Not (matBnm n m a f2 f1 = .negInf) := by
        rw [(matBnm_eq_cases hm1 a).2.2.2 hagt]; decide
      exact mul_entry_ne_negInf f2 f1 f1 h21 ih'.1
    . have hgt_ws : exists b : Fin n, MemL b ws /\ m < b.val := by
        cases hgt with | intro b hb =>
        cases List.mem_cons.mp hb.1 with
        | inl heq => subst heq; exact absurd hb.2 hagt
        | inr hmem => exact Exists.intro b (And.intro hmem hb.2)
      have h22 : Not (matBnm n m a f2 f2 = .negInf) := by
        rcases Nat.lt_trichotomy a.val m with hlt | heq | hgt2
        . by_cases h0 : a.val = 0
          . rw [(matBnm_eq_cases hm1 a).1 h0]; decide
          . rw [(matBnm_eq_cases hm1 a).2.1 (by omega) hlt]; decide
        . rw [(matBnm_eq_cases hm1 a).2.2.1 heq]; decide
        . exact absurd hgt2 hagt
      exact mul_entry_ne_negInf f2 f2 f1 h22 (ih'.2 hgt_ws)

private theorem prop5_word {n m : Nat} (hm1 : 1 <= m) (w : List (Fin n))
    (hgt : exists a : Fin n, MemL a w /\ m < a.val) :
    Not (evalWordBnm n m w f1 f1 = .negInf) /\ Not (evalWordBnm n m w f2 f1 = .negInf) := by
  by_cases hfol : forall p s : List (Fin n), forall a : Fin n,
      w = p ++ (a :: s) -> a.val = m -> exists b : Fin n, MemL b s /\ m < b.val
  . have h := prop5_all_am_followed hm1 w hfol
    exact And.intro h.1 (h.2 hgt)
  . have hlast : exists p s : List (Fin n), exists a : Fin n,
        w = p ++ (a :: s) /\ a.val = m /\
        (forall b : Fin n, MemL b s -> Not (b.val = m)) /\
        (forall b : Fin n, MemL b s -> Not (m < b.val)) := by
      have hex : exists p s : List (Fin n), exists a : Fin n,
          w = p ++ (a :: s) /\ a.val = m /\ Not (exists b : Fin n, MemL b s /\ m < b.val) :=
        Classical.byContradiction fun hno =>
          hfol (fun p s a hw ha => Classical.byContradiction fun hns =>
            hno (Exists.intro p (Exists.intro s (Exists.intro a (And.intro hw (And.intro ha hns))))))
      cases hex with | intro p0 h1 => cases h1 with | intro s0 h2 => cases h2 with | intro a0 h3 =>
      have go : forall suff : List (Fin n),
          (exists p1 s1 : List (Fin n), exists a1 : Fin n,
            w = p1 ++ (a1 :: s1) /\ a1.val = m /\ s1.length <= suff.length /\
            (forall b : Fin n, MemL b s1 -> Not (m < b.val))) ->
          exists p s : List (Fin n), exists a : Fin n,
            w = p ++ (a :: s) /\ a.val = m /\
            (forall b : Fin n, MemL b s -> Not (b.val = m)) /\
            (forall b : Fin n, MemL b s -> Not (m < b.val)) := by
        intro suff
        induction suff with
        | nil =>
          intro h
          cases h with | intro p1 h1 => cases h1 with | intro s1 h2 => cases h2 with | intro a1 h3 =>
          have hs1 : s1 = [] := by cases s1 with | nil => rfl | cons _ _ => simp at h3
          subst hs1
          exact Exists.intro p1 (Exists.intro [] (Exists.intro a1
            (And.intro h3.1 (And.intro h3.2.1 (And.intro (fun _ hm => by cases hm) (fun _ hm => by cases hm))))))
        | cons _ rest ihr =>
          intro h
          cases h with | intro p1 h1 => cases h1 with | intro s1 h2 => cases h2 with | intro a1 h3 =>
          by_cases hno_am : forall b : Fin n, MemL b s1 -> Not (b.val = m)
          . exact Exists.intro p1 (Exists.intro s1 (Exists.intro a1
              (And.intro h3.1 (And.intro h3.2.1 (And.intro hno_am h3.2.2.2)))))
          . have hex2 : exists b : Fin n, MemL b s1 /\ b.val = m :=
              Classical.byContradiction fun hnone =>
                hno_am (fun b hb hbm => hnone (Exists.intro b (And.intro hb hbm)))
            cases hex2 with | intro b hb =>
            cases List.append_of_mem hb.1 with | intro sL hsR => cases hsR with | intro sR hs1eq =>
            refine ihr (Exists.intro (p1 ++ (a1 :: sL)) (Exists.intro sR (Exists.intro b
              (And.intro ?_ (And.intro hb.2 (And.intro ?_ ?_))))))
            . rw [h3.1, hs1eq]; simp [List.append_assoc]
            . have hlen : s1.length = sL.length + 1 + sR.length := by
                rw [hs1eq, List.length_append, List.length_cons]; omega
              have hle := h3.2.2.1; simp only [List.length_cons] at hle; omega
            . intro c hc
              exact h3.2.2.2 c (by rw [hs1eq]; exact List.mem_append_right _ (List.mem_cons_of_mem b hc))
      exact go s0 (Exists.intro p0 (Exists.intro s0 (Exists.intro a0
        (And.intro h3.1 (And.intro h3.2.1 (And.intro (Nat.le_refl _) (fun b hb hgtb =>
          h3.2.2 (Exists.intro b (And.intro hb hgtb)))))))))
    cases hlast with | intro p h1 => cases h1 with | intro s h2 => cases h2 with | intro a h3 =>
    cases h3 with | intro hw h4 => cases h4 with | intro ham h5 =>
    have hgt_p : exists b : Fin n, MemL b p /\ m < b.val := by
      cases hgt with | intro b hb =>
      rw [hw] at hb
      cases List.mem_append.mp hb.1 with
      | inl hmp => exact Exists.intro b (And.intro hmp hb.2)
      | inr hms =>
        cases List.mem_cons.mp hms with
        | inl heq => subst heq; omega
        | inr hms' => exact absurd hb.2 (h5.2 b hms')
    have hp4 := prop4_word hm1 p hgt_p
    have ha01 : Not (matBnm n m a f0 f1 = .negInf) := by
      rw [(matBnm_eq_cases hm1 a).2.2.1 ham]; decide
    have hs11 := evalWordBnm_no_am hm1 s h5.1
    rw [hw, evalWordBnm_append]
    have has1 : Not (evalWordBnm n m (a :: s) f0 f1 = .negInf) :=
      mul_entry_ne_negInf f0 f1 f1 ha01 hs11
    exact And.intro
      (mul_entry_ne_negInf f1 f0 f1 hp4.1 has1)
      (mul_entry_ne_negInf f2 f0 f1 hp4.2 has1)

/-- Condition `(C)` from Section 10.3 (`Lemmas 10.12-10.13`). -/
private def CondC (P : Mat Omega 3 3) : Prop :=
  Not (P f1 f0 = .negInf) /\ Not (P f2 f0 = .negInf) /\
  Not (P f2 f1 = .negInf) /\ P f1 f1 = .infty

private theorem lem10_11 {n m : Nat} (hm1 : 1 <= m) (u v : List (Fin n))
    (P : Mat Omega 3 3) (hinf : P f1 f1 = .infty) :
    let Q := Mat.mul srOmega (evalWordBnm n m u) (Mat.mul srOmega P (evalWordBnm n m v))
    Q f0 f1 = .infty \/ Q f0 f2 = .infty \/ Q f1 f1 = .infty \/ Q f1 f2 = .infty := by
  have hu := (props1236_word hm1 u).2.2.2
  have hv := (props1236_word hm1 v).2.1
  rcases hu with hu01 | hu11 <;> rcases hv with hv11 | hv12
  . left
    exact mul_entry_eq_infty f0 f1 f1 (Or.inr (And.intro hu01
      (mul_entry_eq_infty f1 f1 f1 (Or.inl (And.intro hinf hv11)))))
  . right; left
    exact mul_entry_eq_infty f0 f1 f2 (Or.inr (And.intro hu01
      (mul_entry_eq_infty f1 f1 f2 (Or.inl (And.intro hinf hv12)))))
  . right; right; left
    exact mul_entry_eq_infty f1 f1 f1 (Or.inr (And.intro hu11
      (mul_entry_eq_infty f1 f1 f1 (Or.inl (And.intro hinf hv11)))))
  . right; right; right
    exact mul_entry_eq_infty f1 f1 f2 (Or.inr (And.intro hu11
      (mul_entry_eq_infty f1 f1 f2 (Or.inl (And.intro hinf hv12)))))

private theorem flat_f11_eq_infty {Q : Mat Omega 3 3}
    (hq11 : Not (Q f1 f1 = .negInf))
    (hq3 : Mat.mul srOmega (Mat.mul srOmega Q Q) Q f1 f1 = .infty) :
    Mat.flat Q f1 f1 = .infty := by
  dsimp only [Mat.flat]
  have hb11 : Not (Mat.ofBar (Mat.bar Q) f1 f1 = .negInf) := by
    dsimp only [Mat.ofBar, Mat.bar]
    cases h : Q f1 f1 <;> simp_all [Omega.bar, Omega.ofBar]
  have hbr11 : Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega Q Q) Q) f1 f1 = .infty := by
    dsimp only [Mat.bracketDiag]; rw [ite_eq_left rfl]; exact hq3
  exact mul_entry_eq_infty f1 f1 f1
    (Or.inl (And.intro (mul_entry_eq_infty f1 f1 f1 (Or.inr (And.intro hb11 hbr11))) hb11))

private theorem lem10_12 {n m : Nat} (hm1 : 1 <= m) (v w : List (Fin n))
    (Pu : Mat Omega 3 3) (hpu : Props1236 Pu) (hinf : Pu f1 f1 = .infty)
    (hgt : exists a : Fin n, MemL a (v ++ w) /\ m < a.val)
    (hpid : Mat.IsPathIdempotent
      (Mat.mul srOmega (evalWordBnm n m v) (Mat.mul srOmega Pu (evalWordBnm n m w)))) :
    CondC (Mat.flat (Mat.mul srOmega (evalWordBnm n m v) (Mat.mul srOmega Pu (evalWordBnm n m w)))) := by
  let Pv := evalWordBnm n m v
  let Pw := evalWordBnm n m w
  let Q := Mat.mul srOmega Pv (Mat.mul srOmega Pu Pw)
  have hne_flat : forall i j : Fin 3, Not (Q i j = .negInf) -> Not (Mat.flat Q i j = .negInf) := by
    intro i j h hf
    have hbar : Omega.bar (Mat.flat Q i j) = Omega.bar (Q i j) :=
      congrFun (congrFun (Mat.bar_flat_of_pathIdem hpid) i) j
    rw [hf] at hbar
    cases hq : Q i j <;> rw [hq] at hbar <;> first | exact absurd hq h | cases hbar
  have hgv_or_gw : (exists a : Fin n, MemL a v /\ m < a.val) \/
      (exists a : Fin n, MemL a w /\ m < a.val) := by
    cases hgt with | intro a ha =>
    cases List.mem_append.mp ha.1 with
    | inl hv => exact Or.inl (Exists.intro a (And.intro hv ha.2))
    | inr hw => exact Or.inr (Exists.intro a (And.intro hw ha.2))
  have hPvu : Props1236 (Mat.mul srOmega Pv Pu) := props1236_mul (props1236_word hm1 v) hpu
  have hPuw : Props1236 (Mat.mul srOmega Pu Pw) := props1236_mul hpu (props1236_word hm1 w)
  have hc1 : Not (Q f1 f0 = .negInf) := by
    rcases hgv_or_gw with hgv | hgw
    . exact mul_entry_ne_negInf f1 f0 f0 (prop4_word hm1 v hgv).1 hPuw.1
    . have hw4 := prop4_word hm1 w hgw
      have hQeq : Q = Mat.mul srOmega (Mat.mul srOmega Pv Pu) Pw := (Mat.mul_assoc srOmega Pv Pu Pw).symm
      rw [hQeq]
      exact hPvu.2.1.elim
        (fun h => mul_entry_ne_negInf f1 f1 f0 h hw4.1)
        (fun h => mul_entry_ne_negInf f1 f2 f0 h hw4.2)
  have hc2 : Not (Q f2 f0 = .negInf) := by
    rcases hgv_or_gw with hgv | hgw
    . exact mul_entry_ne_negInf f2 f0 f0 (prop4_word hm1 v hgv).2 hPuw.1
    . have hw4 := prop4_word hm1 w hgw
      have hQeq : Q = Mat.mul srOmega (Mat.mul srOmega Pv Pu) Pw := (Mat.mul_assoc srOmega Pv Pu Pw).symm
      rw [hQeq]
      exact hPvu.2.2.1.elim
        (fun h => mul_entry_ne_negInf f2 f1 f0 h hw4.1)
        (fun h => mul_entry_ne_negInf f2 f2 f0 h hw4.2)
  have hc3 : Not (Q f2 f1 = .negInf) := by
    rcases hgv_or_gw with hgv | hgw
    . have hv4 := prop4_word hm1 v hgv
      have hv5 := prop5_word hm1 v hgv
      exact hPuw.2.2.2.elim
        (fun h => mul_entry_ne_negInf f2 f0 f1 hv4.2 h)
        (fun h => mul_entry_ne_negInf f2 f1 f1 hv5.2 h)
    . have hw5 := prop5_word hm1 w hgw
      have hQeq : Q = Mat.mul srOmega (Mat.mul srOmega Pv Pu) Pw := (Mat.mul_assoc srOmega Pv Pu Pw).symm
      rw [hQeq]
      exact hPvu.2.2.1.elim
        (fun h => mul_entry_ne_negInf f2 f1 f1 h hw5.1)
        (fun h => mul_entry_ne_negInf f2 f2 f1 h hw5.2)
  have hq11 : Not (Q f1 f1 = .negInf) := by
    rcases hgv_or_gw with hgv | hgw
    . have hv4 := prop4_word hm1 v hgv
      have hv5 := prop5_word hm1 v hgv
      exact hPuw.2.2.2.elim
        (fun h => mul_entry_ne_negInf f1 f0 f1 hv4.1 h)
        (fun h => mul_entry_ne_negInf f1 f1 f1 hv5.1 h)
    . have hw5 := prop5_word hm1 w hgw
      have hQeq : Q = Mat.mul srOmega (Mat.mul srOmega Pv Pu) Pw := (Mat.mul_assoc srOmega Pv Pu Pw).symm
      rw [hQeq]
      exact hPvu.2.1.elim
        (fun h => mul_entry_ne_negInf f1 f1 f1 h hw5.1)
        (fun h => mul_entry_ne_negInf f1 f2 f1 h hw5.2)
  have hgt_wv : exists a : Fin n, MemL a (w ++ v) /\ m < a.val := by
    cases hgt with | intro a ha =>
    cases List.mem_append.mp ha.1 with
    | inl hv => exact Exists.intro a (And.intro (List.mem_append_right w hv) ha.2)
    | inr hw => exact Exists.intro a (And.intro (List.mem_append_left v hw) ha.2)
  have hwv4 := prop4_word hm1 (w ++ v) hgt_wv
  have hwv5 := prop5_word hm1 (w ++ v) hgt_wv
  have hleft : Not (Mat.mul srOmega (Mat.mul srOmega Pv Pu) (evalWordBnm n m (w ++ v)) f1 f1 = .negInf) :=
    hPvu.2.1.elim
      (fun h => mul_entry_ne_negInf f1 f1 f1 h hwv5.1)
      (fun h => mul_entry_ne_negInf f1 f2 f1 h hwv5.2)
  have hright : Not (Mat.mul srOmega (evalWordBnm n m (w ++ v)) (Mat.mul srOmega Pu Pw) f1 f1 = .negInf) :=
    hPuw.2.2.2.elim
      (fun h => mul_entry_ne_negInf f1 f0 f1 hwv4.1 h)
      (fun h => mul_entry_ne_negInf f1 f1 f1 hwv5.1 h)
  have hq3_eq : Mat.mul srOmega (Mat.mul srOmega Q Q) Q =
      Mat.mul srOmega (Mat.mul srOmega (Mat.mul srOmega Pv Pu) (evalWordBnm n m (w ++ v)))
        (Mat.mul srOmega Pu (Mat.mul srOmega (evalWordBnm n m (w ++ v)) (Mat.mul srOmega Pu Pw))) := by
    dsimp only [Q]
    rw [evalWordBnm_append]
    repeat rw [Mat.mul_assoc]
  have hq3_inf : Mat.mul srOmega (Mat.mul srOmega Q Q) Q f1 f1 = .infty := by
    rw [hq3_eq]
    exact mul_entry_eq_infty f1 f1 f1
      (Or.inr (And.intro hleft (mul_entry_eq_infty f1 f1 f1 (Or.inl (And.intro hinf hright)))))
  exact And.intro (hne_flat f1 f0 hc1)
    (And.intro (hne_flat f2 f0 hc2) (And.intro (hne_flat f2 f1 hc3) (flat_f11_eq_infty hq11 hq3_inf)))

private theorem condC_sand_f11 {n m : Nat} (hm1 : 1 <= m) (x y : List (Fin n))
    (Pu : Mat Omega 3 3) (hC : CondC Pu) :
    Not (Mat.mul srOmega (evalWordBnm n m x) (Mat.mul srOmega Pu (evalWordBnm n m y)) f1 f1 = .negInf) := by
  have hx := (props1236_word hm1 x).2.1
  have hy := (props1236_word hm1 y).2.2.2
  have hu11 : Not (Pu f1 f1 = .negInf) := by rw [hC.2.2.2]; intro h; cases h
  have hmid : Not (Mat.mul srOmega Pu (evalWordBnm n m y) f1 f1 = .negInf) /\
      Not (Mat.mul srOmega Pu (evalWordBnm n m y) f2 f1 = .negInf) := by
    rcases hy with hy01 | hy11
    . exact And.intro (mul_entry_ne_negInf f1 f0 f1 hC.1 hy01)
        (mul_entry_ne_negInf f2 f0 f1 hC.2.1 hy01)
    . exact And.intro (mul_entry_ne_negInf f1 f1 f1 hu11 hy11)
        (mul_entry_ne_negInf f2 f1 f1 hC.2.2.1 hy11)
  exact hx.elim (fun h => mul_entry_ne_negInf f1 f1 f1 h hmid.1)
    (fun h => mul_entry_ne_negInf f1 f2 f1 h hmid.2)

private theorem lem10_13 {n m : Nat} (hm1 : 1 <= m) (v w : List (Fin n))
    (Pu : Mat Omega 3 3) (hC : CondC Pu)
    (hpid : Mat.IsPathIdempotent
      (Mat.mul srOmega (evalWordBnm n m v) (Mat.mul srOmega Pu (evalWordBnm n m w)))) :
    CondC (Mat.flat (Mat.mul srOmega (evalWordBnm n m v) (Mat.mul srOmega Pu (evalWordBnm n m w)))) := by
  let Pv := evalWordBnm n m v
  let Pw := evalWordBnm n m w
  let Q := Mat.mul srOmega Pv (Mat.mul srOmega Pu Pw)
  have hne_flat : forall i j : Fin 3, Not (Q i j = .negInf) -> Not (Mat.flat Q i j = .negInf) := by
    intro i j h hf
    have hbar : Omega.bar (Mat.flat Q i j) = Omega.bar (Q i j) :=
      congrFun (congrFun (Mat.bar_flat_of_pathIdem hpid) i) j
    rw [hf] at hbar
    cases hq : Q i j <;> rw [hq] at hbar <;> first | exact absurd hq h | cases hbar
  have hv := props1236_word hm1 v
  have hw := props1236_word hm1 w
  have hu11 : Not (Pu f1 f1 = .negInf) := by rw [hC.2.2.2]; intro h; cases h
  have h10_uw : Not (Mat.mul srOmega Pu Pw f1 f0 = .negInf) := mul_entry_ne_negInf f1 f0 f0 hC.1 hw.1
  have h20_uw : Not (Mat.mul srOmega Pu Pw f2 f0 = .negInf) := mul_entry_ne_negInf f2 f0 f0 hC.2.1 hw.1
  have hc1 : Not (Q f1 f0 = .negInf) :=
    hv.2.1.elim (fun h => mul_entry_ne_negInf f1 f1 f0 h h10_uw)
      (fun h => mul_entry_ne_negInf f1 f2 f0 h h20_uw)
  have hc2 : Not (Q f2 f0 = .negInf) :=
    hv.2.2.1.elim (fun h => mul_entry_ne_negInf f2 f1 f0 h h10_uw)
      (fun h => mul_entry_ne_negInf f2 f2 f0 h h20_uw)
  have hc3 : Not (Q f2 f1 = .negInf) := by
    have hmid : Not (Mat.mul srOmega Pu Pw f1 f1 = .negInf) /\ Not (Mat.mul srOmega Pu Pw f2 f1 = .negInf) := by
      rcases hw.2.2.2 with hw01 | hw11
      . exact And.intro (mul_entry_ne_negInf f1 f0 f1 hC.1 hw01)
          (mul_entry_ne_negInf f2 f0 f1 hC.2.1 hw01)
      . exact And.intro (mul_entry_ne_negInf f1 f1 f1 hu11 hw11)
          (mul_entry_ne_negInf f2 f1 f1 hC.2.2.1 hw11)
    exact hv.2.2.1.elim (fun h => mul_entry_ne_negInf f2 f1 f1 h hmid.1)
      (fun h => mul_entry_ne_negInf f2 f2 f1 h hmid.2)
  have hq11 : Not (Q f1 f1 = .negInf) := condC_sand_f11 hm1 v w Pu hC
  have hleft : Not (Mat.mul srOmega Pv (Mat.mul srOmega Pu (evalWordBnm n m (w ++ v))) f1 f1 = .negInf) :=
    condC_sand_f11 hm1 v (w ++ v) Pu hC
  have hright : Not (Mat.mul srOmega (evalWordBnm n m (w ++ v)) (Mat.mul srOmega Pu Pw) f1 f1 = .negInf) :=
    condC_sand_f11 hm1 (w ++ v) w Pu hC
  have hq3_eq : Mat.mul srOmega (Mat.mul srOmega Q Q) Q =
      Mat.mul srOmega (Mat.mul srOmega Pv (Mat.mul srOmega Pu (evalWordBnm n m (w ++ v))))
        (Mat.mul srOmega Pu (Mat.mul srOmega (evalWordBnm n m (w ++ v)) (Mat.mul srOmega Pu Pw))) := by
    dsimp only [Q]; rw [evalWordBnm_append]; repeat rw [Mat.mul_assoc]
  have hq3_inf : Mat.mul srOmega (Mat.mul srOmega Q Q) Q f1 f1 = .infty := by
    rw [hq3_eq]
    exact mul_entry_eq_infty f1 f1 f1
      (Or.inr (And.intro hleft (mul_entry_eq_infty f1 f1 f1 (Or.inl (And.intro hC.2.2.2 hright)))))
  exact And.intro (hne_flat f1 f0 hc1)
    (And.intro (hne_flat f2 f0 hc2) (And.intro (hne_flat f2 f1 hc3) (flat_f11_eq_infty hq11 hq3_inf)))

/-- Unrolled word representation of a `TractableCore (autAn n) (autBn n) k`. -/
private structure CoreWords (n : Nat) where
  -- Nonempty base word at level `0` (before stabilization).
  w0 : List (Fin n)
  -- Nonemptiness of `w0`.
  hw0 : Not (w0 = [])
  -- Left wrapper words at each level.
  lefts : Nat -> List (Fin n)
  -- Right wrapper words at each level.
  rights : Nat -> List (Fin n)

private def evalCoreBnm {n : Nat} (m : Nat) (cw : CoreWords n) : Nat -> Mat Omega 3 3
  | 0 => Mat.stab (evalWordBnm n m cw.w0)
  | i + 1 =>
      Mat.flat (Mat.mul srOmega (evalWordBnm n m (cw.lefts i))
        (Mat.mul srOmega (evalCoreBnm m cw i) (evalWordBnm n m (cw.rights i))))

private def evalCoreBn1 {n : Nat} (cw : CoreWords n) : Nat -> Omega
  | 0 =>
      let v := evalWordBn1 n cw.w0
      Omega.add (Omega.add v (Omega.stab v)) v
  | i + 1 =>
      let v := Omega.add (evalWordBn1 n (cw.lefts i))
        (Omega.add (evalCoreBn1 cw i) (evalWordBn1 n (cw.rights i)))
      Omega.add (Omega.add (Omega.ofBar (Omega.bar v)) (Omega.add (Omega.add v v) v)) (Omega.ofBar (Omega.bar v))

private theorem optMulBarLR_autAnBn_word (n : Nat)
    (l r : Option (SemigroupElem 1 (bnStates n) OmegaBar))
    (hl : forall g, l = some g -> InMBarAB (autAn n) (autBn n) g)
    (hr : forall g, r = some g -> InMBarAB (autAn n) (autBn n) g)
    (M0 : Mat Omega (bnStates n) (bnStates n)) :
    exists wl wr : List (Fin n),
      optMulBarL l (optMulBarR (.elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one) M0) r) =
        .elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one)
          (Mat.mul srOmega (Mat.ofBar (Mat.barNMax ((autBn n).evalMat wl)))
            (Mat.mul srOmega M0 (Mat.ofBar (Mat.barNMax ((autBn n).evalMat wr))))) := by
  let q0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
  have hidMat : Mat.ofBar (Mat.barNMax ((autBn n).evalMat [])) = Mat.idMat srOmega (bnStates n) := by
    funext i j; dsimp only [MaxPlusAutomaton.evalMat, Mat.ofBar, Mat.barNMax, Mat.idMat, srNMax, srOmega]
    by_cases h : i = j <;> simp [h, NMax.bar, Omega.ofBar]
  have hr_ex : exists wr : List (Fin n),
      optMulBarR (.elem q0 .infty q0 M0) r =
        .elem q0 .infty q0 (Mat.mul srOmega M0 (Mat.ofBar (Mat.barNMax ((autBn n).evalMat wr)))) := by
    cases r with
    | none => exact Exists.intro [] (by dsimp only [optMulBarR, Option.elim]; rw [hidMat, Mat.mul_idMat])
    | some gr =>
      cases inMBarAB_autAnBn_word n (hr gr rfl) with | intro wr hwr =>
      refine Exists.intro wr ?_
      dsimp only [optMulBarR, Option.elim]; rw [hwr.2]
      dsimp only [SemigroupElem.mul]; rw [ite_eq_left rfl]; rfl
  cases hr_ex with | intro wr hwr =>
  rw [hwr]
  cases l with
  | none =>
    exact Exists.intro [] (Exists.intro wr
      (by dsimp only [optMulBarL, Option.elim]; rw [hidMat, Mat.idMat_mul]))
  | some gl =>
    cases inMBarAB_autAnBn_word n (hl gl rfl) with | intro wl hwl =>
    refine Exists.intro wl (Exists.intro wr ?_)
    dsimp only [optMulBarL, Option.elim]; rw [hwl.2]
    dsimp only [SemigroupElem.mul]; rw [ite_eq_left rfl]; rfl

private theorem tractableCore_to_coreWords {n k : Nat} {g : SemigroupElem 1 (bnStates n) Omega}
    (hc : TractableCore (autAn n) (autBn n) k g) :
    exists cw : CoreWords n, exists M : Mat Omega (bnStates n) (bnStates n),
      g = .elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one) M /\
      IsBlockDiag n M /\
      block1 M = evalCoreBn1 cw k /\
      (forall m (hm1 : 1 <= m) (hmn : m < n),
        blockM m hm1 hmn M = evalCoreBnm m cw k /\
        Mat.IsPathIdempotent (evalWordBnm n m cw.w0) /\
        (forall i, i < k ->
          Mat.IsPathIdempotent (Mat.mul srOmega (evalWordBnm n m (cw.lefts i))
            (Mat.mul srOmega (evalCoreBnm m cw i) (evalWordBnm n m (cw.rights i)))))) := by
  let q0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
  induction hc with
  | base e he hid hnb =>
    cases inMBarAB_autAnBn_word n he with | intro w0 hw0 =>
    let M0 := Mat.ofBar (Mat.barNMax ((autBn n).evalMat w0))
    have hdiag0 := isBlockDiag_evalMat_autBn n w0
    have hpidE : e.ofBar.IsPathIdempotent := (SemigroupElem.isPathIdem_ofBar_iff e).mpr (And.intro hid hnb)
    rw [hw0.2] at hpidE
    have hpidM0 : Mat.IsPathIdempotent M0 := hpidE.2
    have hstab : e.ofBar.stab = .elem q0 .infty q0 (Mat.stab M0) := by
      rw [hw0.2]; dsimp only [SemigroupElem.stab]; rw [ite_eq_left rfl]; rfl
    refine Exists.intro
      { w0 := w0, hw0 := hw0.1, lefts := fun _ => [], rights := fun _ => [] }
      (Exists.intro (Mat.stab M0) (And.intro hstab (And.intro (isBlockDiag_stab hdiag0) (And.intro ?_ ?_))))
    . rw [block1_stab hdiag0, block1_evalMat_autBn]; rfl
    . intro m hm1 hmn
      refine And.intro ?_ (And.intro ?_ (fun _ hi => by omega))
      . rw [blockM_stab m hm1 hmn hdiag0, blockM_evalMat_autBn]; rfl
      . rw [<- blockM_evalMat_autBn n m hm1 hmn w0]
        exact blocks_of_isPathIdem hdiag0 hpidM0 m hm1 hmn
  | @flatStep k0 cur0 l r hc0 hl hr hpid ih =>
    cases ih with | intro cw0 h1 => cases h1 with | intro M0 h2 =>
    cases h2 with | intro hcur h3 => cases h3 with | intro hdiag0 h4 =>
    cases h4 with | intro hb1_0 hbM_0 =>
    cases optMulBarLR_autAnBn_word n l r hl hr M0 with | intro wl hwl =>
    cases hwl with | intro wr hwrap0 =>
    let Ml := Mat.ofBar (Mat.barNMax ((autBn n).evalMat wl))
    let Mr := Mat.ofBar (Mat.barNMax ((autBn n).evalMat wr))
    let Mprod := Mat.mul srOmega Ml (Mat.mul srOmega M0 Mr)
    have hwrap : optMulBarL l (optMulBarR cur0 r) = .elem q0 .infty q0 Mprod := by
      rw [hcur]; exact hwrap0
    have hdiagL := isBlockDiag_evalMat_autBn n wl
    have hdiagR := isBlockDiag_evalMat_autBn n wr
    have hdiagProd := isBlockDiag_mul hdiagL (isBlockDiag_mul hdiag0 hdiagR)
    have hpidM : Mat.IsPathIdempotent Mprod := by rw [hwrap] at hpid; exact hpid.2
    let cw : CoreWords n :=
      { w0 := cw0.w0
        hw0 := cw0.hw0
        lefts := fun i => if i < k0 then cw0.lefts i else wl
        rights := fun i => if i < k0 then cw0.rights i else wr }
    have hev1_eq : forall i, i <= k0 -> evalCoreBn1 cw i = evalCoreBn1 cw0 i := by
      intro i; induction i with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        dsimp only [evalCoreBn1, cw]
        rw [ite_eq_left (Nat.lt_of_succ_le hj), ite_eq_left (Nat.lt_of_succ_le hj), ihj (Nat.le_of_succ_le hj)]
    have hevM_eq : forall m i, i <= k0 -> evalCoreBnm m cw i = evalCoreBnm m cw0 i := by
      intro m i; induction i with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        dsimp only [evalCoreBnm, cw]
        rw [ite_eq_left (Nat.lt_of_succ_le hj), ite_eq_left (Nat.lt_of_succ_le hj), ihj (Nat.le_of_succ_le hj)]
    refine Exists.intro cw (Exists.intro (Mat.flat Mprod)
      (And.intro (by rw [hwrap]; dsimp only [SemigroupElem.flat]; rw [ite_eq_left rfl])
        (And.intro (isBlockDiag_flat hdiagProd) (And.intro ?_ ?_))))
    . rw [block1_flat hdiagProd]
      dsimp only [Mprod, evalCoreBn1, cw]
      rw [ite_eq_right (Nat.lt_irrefl k0), ite_eq_right (Nat.lt_irrefl k0), hev1_eq k0 (Nat.le_refl k0),
        block1_mul hdiagL, block1_mul hdiag0, block1_evalMat_autBn, block1_evalMat_autBn, hb1_0]
    . intro m hm1 hmn
      have hpid_m := blocks_of_isPathIdem hdiagProd hpidM m hm1 hmn
      refine And.intro ?_ (And.intro (hbM_0 m hm1 hmn).2.1 (fun i hi => ?_))
      . rw [blockM_flat m hm1 hmn hdiagProd]
        dsimp only [Mprod, evalCoreBnm, cw]
        rw [ite_eq_right (Nat.lt_irrefl k0), ite_eq_right (Nat.lt_irrefl k0), hevM_eq m k0 (Nat.le_refl k0),
          blockM_mul m hm1 hmn hdiagL, blockM_mul m hm1 hmn hdiag0,
          blockM_evalMat_autBn, blockM_evalMat_autBn, (hbM_0 m hm1 hmn).1]
      . by_cases hik : i < k0
        . dsimp only [cw]
          rw [ite_eq_left hik, ite_eq_left hik, hevM_eq m i (Nat.le_of_lt hik)]
          exact (hbM_0 m hm1 hmn).2.2 i hik
        . have hieq : i = k0 := by omega
          rw [hieq]
          dsimp only [cw]
          rw [ite_eq_right (Nat.lt_irrefl k0), ite_eq_right (Nat.lt_irrefl k0), hevM_eq m k0 (Nat.le_refl k0)]
          rw [<- (hbM_0 m hm1 hmn).1, <- blockM_evalMat_autBn n m hm1 hmn wl,
            <- blockM_evalMat_autBn n m hm1 hmn wr, <- blockM_mul m hm1 hmn hdiag0,
            <- blockM_mul m hm1 hmn hdiagL]
          exact hpid_m

private theorem evalCoreBnm_props1236 {n k m : Nat} (hm1 : 1 <= m) (cw : CoreWords n)
    (hpid : forall i, i < k ->
      Mat.IsPathIdempotent (Mat.mul srOmega (evalWordBnm n m (cw.lefts i))
        (Mat.mul srOmega (evalCoreBnm m cw i) (evalWordBnm n m (cw.rights i)))))
    (hpid0 : Mat.IsPathIdempotent (evalWordBnm n m cw.w0)) :
    forall i, i <= k -> Props1236 (evalCoreBnm m cw i) := by
  intro i
  induction i with
  | zero =>
    intro _
    dsimp only [evalCoreBnm]
    exact props1236_of_bar (Mat.bar_stab_of_pathIdem hpid0).symm (props1236_word hm1 cw.w0)
  | succ j ihj =>
    intro hj
    dsimp only [evalCoreBnm]
    have hmul := props1236_mul (props1236_word hm1 (cw.lefts j))
      (props1236_mul (ihj (Nat.le_of_succ_le hj)) (props1236_word hm1 (cw.rights j)))
    exact props1236_of_bar (Mat.bar_flat_of_pathIdem (hpid j hj)).symm hmul

private theorem evalWordBnm_le_lt {n m : Nat} (hm1 : 1 <= m) (w : List (Fin n))
    (hsmall : forall a : Fin n, MemL a w -> a.val < m) :
    Not (evalWordBnm n m w f1 f1 = .negInf) /\
    ((exists a : Fin n, MemL a w /\ a.val = 0) -> evalWordBnm n m w f1 f1 = .one) := by
  induction w with
  | nil =>
    refine And.intro ?_ (fun h => by cases h with | intro a ha => cases ha.1)
    dsimp only [evalWordBnm, Mat.idMat, srOmega]; rw [ite_eq_left rfl]; intro h; cases h
  | cons b bs ih =>
    have hlt := hsmall b List.mem_cons_self
    have ih' := ih (fun c hc => hsmall c (List.mem_cons_of_mem b hc))
    have hb_eq : matBnm n m b = matA1 \/ matBnm n m b = matLt := by
      by_cases h0 : b.val = 0
      . exact Or.inl ((matBnm_eq_cases hm1 b).1 h0)
      . exact Or.inr ((matBnm_eq_cases hm1 b).2.1 (by omega) hlt)
    have hdiag_le : forall u : List (Fin n), (forall a : Fin n, MemL a u -> a.val < m) ->
        evalWordBnm n m u f1 f1 = .zero \/ evalWordBnm n m u f1 f1 = .one := by
      intro u; induction u with
      | nil =>
        intro _; left
        dsimp only [evalWordBnm, Mat.idMat, srOmega]; rw [ite_eq_left rfl]
      | cons c cs ihc =>
        intro hsu
        have hltc := hsu c List.mem_cons_self
        have ihc' := ihc (fun d hd => hsu d (List.mem_cons_of_mem c hd))
        have hc : matBnm n m c = matA1 \/ matBnm n m c = matLt := by
          by_cases h0 : c.val = 0
          . exact Or.inl ((matBnm_eq_cases hm1 c).1 h0)
          . exact Or.inr ((matBnm_eq_cases hm1 c).2.1 (by omega) hltc)
        have hstep : evalWordBnm n m (c :: cs) f1 f1 = Omega.add (matBnm n m c f1 f1) (evalWordBnm n m cs f1 f1) := by
          dsimp only [evalWordBnm]
          apply Omega.le_antisymm
          . refine finMax_le srOmega _ _ (fun r => ?_)
            cases r with
            | mk rv hrv =>
              match rv with
              | 0 =>
                cases hc with
                | inl h1 => rw [h1]; trivial
                | inr h2 => rw [h2]; trivial
              | 1 => exact Omega.le_refl _
              | 2 =>
                cases hc with
                | inl h1 => rw [h1]; trivial
                | inr h2 => rw [h2]; trivial
              | _ + 3 => omega
          . exact le_finMax srOmega (fun r => Omega.add (matBnm n m c f1 r) (evalWordBnm n m cs r f1)) f1
        rw [hstep]
        cases hc with
        | inl h1 =>
          rw [h1]; cases ihc' with
          | inl h3 => rw [h3]; right; rfl
          | inr h4 => rw [h4]; right; rfl
        | inr h2 =>
          rw [h2]; cases ihc' with
          | inl h3 => rw [h3]; left; rfl
          | inr h4 => rw [h4]; right; rfl
    have h11 : Not (evalWordBnm n m (b :: bs) f1 f1 = .negInf) := by
      cases hb_eq with
      | inl h1 => exact mul_entry_ne_negInf f1 f1 f1 (by rw [h1]; decide) ih'.1
      | inr h2 => exact mul_entry_ne_negInf f1 f1 f1 (by rw [h2]; decide) ih'.1
    refine And.intro h11 (fun hex => ?_)
    have hge1 : Omega.le .one (evalWordBnm n m (b :: bs) f1 f1) := by
      cases hex with | intro a ha =>
      cases List.mem_cons.mp ha.1 with
      | inl heq =>
        subst heq
        have hb1 : matBnm n m a f1 f1 = .one := by rw [(matBnm_eq_cases hm1 a).1 ha.2]; rfl
        have hle : Omega.le (Omega.add (matBnm n m a f1 f1) (evalWordBnm n m bs f1 f1))
            (evalWordBnm n m (a :: bs) f1 f1) :=
          Mat.add_le_mul srOmega (matBnm n m a) (evalWordBnm n m bs) f1 f1 f1
        rw [hb1] at hle
        cases hdiag_le bs (fun c hc => hsmall c (List.mem_cons_of_mem a hc)) with
        | inl h0 => rw [h0] at hle; exact hle
        | inr h1 => rw [h1] at hle; exact hle
      | inr hmem =>
        have hbs1 := ih'.2 (Exists.intro a (And.intro hmem ha.2))
        have hle : Omega.le (Omega.add (matBnm n m b f1 f1) (evalWordBnm n m bs f1 f1))
            (evalWordBnm n m (b :: bs) f1 f1) :=
          Mat.add_le_mul srOmega (matBnm n m b) (evalWordBnm n m bs) f1 f1 f1
        rw [hbs1] at hle
        cases hb_eq with
        | inl h1 => rw [h1] at hle; exact hle
        | inr h2 => rw [h2] at hle; exact hle
    cases hdiag_le (b :: bs) hsmall with
    | inl h0 => rw [h0] at hge1; cases hge1
    | inr h1 => exact h1

private theorem evalWordBnm_agree_below {n m1 m2 : Nat} (hm1 : 1 <= m1) (hm2 : 1 <= m2)
    (w : List (Fin n)) (hsmall : forall a : Fin n, MemL a w -> a.val < m1 /\ a.val < m2) :
    evalWordBnm n m1 w = evalWordBnm n m2 w := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    have ha := hsmall a List.mem_cons_self
    have hmat : matBnm n m1 a = matBnm n m2 a := by
      by_cases h0 : a.val = 0
      . rw [(matBnm_eq_cases hm1 a).1 h0, (matBnm_eq_cases hm2 a).1 h0]
      . rw [(matBnm_eq_cases hm1 a).2.1 (by omega) ha.1, (matBnm_eq_cases hm2 a).2.1 (by omega) ha.2]
    dsimp only [evalWordBnm]
    rw [hmat, ih (fun b hb => hsmall b (List.mem_cons_of_mem a hb))]

private theorem evalCoreBnm_agree_below {n m1 m2 : Nat} (hm1 : 1 <= m1) (hm2 : 1 <= m2)
    (cw : CoreWords n) (i : Nat)
    (h0 : forall a : Fin n, MemL a cw.w0 -> a.val < m1 /\ a.val < m2)
    (hstep : forall j, j < i ->
      (forall a : Fin n, MemL a (cw.lefts j) -> a.val < m1 /\ a.val < m2) /\
      (forall a : Fin n, MemL a (cw.rights j) -> a.val < m1 /\ a.val < m2)) :
    evalCoreBnm m1 cw i = evalCoreBnm m2 cw i := by
  induction i with
  | zero =>
    dsimp only [evalCoreBnm]
    rw [evalWordBnm_agree_below hm1 hm2 cw.w0 h0]
  | succ j ihj =>
    dsimp only [evalCoreBnm]
    have hjs := hstep j (Nat.lt_succ_self j)
    rw [evalWordBnm_agree_below hm1 hm2 _ hjs.1,
      evalWordBnm_agree_below hm1 hm2 _ hjs.2,
      ihj (fun t ht => hstep t (Nat.lt_trans ht (Nat.lt_succ_self j)))]

private theorem lem10_9 {n : Nat} (cw : CoreWords n) :
    forall m, 1 <= m ->
      (forall a : Fin n, MemL a cw.w0 -> a.val = 0) ->
      (forall j, j + 1 < m ->
        (forall a : Fin n, MemL a (cw.lefts j) -> a.val <= j + 1) /\
        (forall a : Fin n, MemL a (cw.rights j) -> a.val <= j + 1)) ->
      evalCoreBnm m cw (m - 1) f1 f1 = .infty := by
  intro m
  induction m with
  | zero => intro hm1; omega
  | succ m' ihm =>
    cases m' with
    | zero =>
      intro _ hw0 _
      change Mat.stab (evalWordBnm n 1 cw.w0) f1 f1 = .infty
      have hex : exists a : Fin n, MemL a cw.w0 /\ a.val = 0 := by
        cases h : cw.w0 with
        | nil => exact absurd h cw.hw0
        | cons a _ => exact Exists.intro a (And.intro List.mem_cons_self
            (hw0 a (by rw [h]; exact List.mem_cons_self)))
      have h1 := (evalWordBnm_le_lt (m := 1) (Nat.le_refl 1) cw.w0 (fun a ha => by have := hw0 a ha; omega)).2 hex
      dsimp only [Mat.stab]
      have hdiag1 : (fun i j => if i = j then Omega.stab (evalWordBnm n 1 cw.w0 i i)
          else evalWordBnm n 1 cw.w0 i j) f1 f1 = .infty := by
        dsimp only; rw [ite_eq_left rfl, h1]; rfl
      have hne1 : Not (evalWordBnm n 1 cw.w0 f1 f1 = .negInf) := by rw [h1]; intro h; cases h
      exact mul_entry_eq_infty f1 f1 f1
        (Or.inl (And.intro (mul_entry_eq_infty f1 f1 f1 (Or.inr (And.intro hne1 hdiag1))) hne1))
    | succ m'' =>
      intro _ hw0 hsteps
      let mPrev := m'' + 1
      have hmPrev1 : 1 <= mPrev := Nat.succ_pos m''
      have hprev := ihm hmPrev1 hw0 (fun j hj => hsteps j (by omega))
      have hagree : evalCoreBnm (m'' + 2) cw m'' = evalCoreBnm mPrev cw (mPrev - 1) := by
        refine evalCoreBnm_agree_below (by omega) hmPrev1 cw m''
          (fun a ha => by have := hw0 a ha; dsimp only [mPrev]; omega) (fun j hj => ?_)
        have hs := hsteps j (by omega)
        exact And.intro (fun a ha => by have := hs.1 a ha; dsimp only [mPrev]; omega)
          (fun a ha => by have := hs.2 a ha; dsimp only [mPrev]; omega)
      have hprevInf : evalCoreBnm (m'' + 2) cw m'' f1 f1 = .infty := by
        rw [hagree]; exact hprev
      have hlast := hsteps m'' (by omega)
      have hl11 := (evalWordBnm_le_lt (m := m'' + 2) (by omega) (cw.lefts m'')
        (fun a ha => by have := hlast.1 a ha; omega)).1
      have hr11 := (evalWordBnm_le_lt (m := m'' + 2) (by omega) (cw.rights m'')
        (fun a ha => by have := hlast.2 a ha; omega)).1
      have hqInf : Mat.mul srOmega (evalWordBnm n (m'' + 2) (cw.lefts m''))
          (Mat.mul srOmega (evalCoreBnm (m'' + 2) cw m'')
            (evalWordBnm n (m'' + 2) (cw.rights m''))) f1 f1 = .infty :=
        mul_entry_eq_infty f1 f1 f1 (Or.inr (And.intro hl11
          (mul_entry_eq_infty f1 f1 f1 (Or.inl (And.intro hprevInf hr11)))))
      have hqNe : Not (Mat.mul srOmega (evalWordBnm n (m'' + 2) (cw.lefts m''))
          (Mat.mul srOmega (evalCoreBnm (m'' + 2) cw m'')
            (evalWordBnm n (m'' + 2) (cw.rights m''))) f1 f1 = .negInf) := by
        rw [hqInf]; intro h; cases h
      have hq3 : Mat.mul srOmega
          (Mat.mul srOmega
            (Mat.mul srOmega (evalWordBnm n (m'' + 2) (cw.lefts m''))
              (Mat.mul srOmega (evalCoreBnm (m'' + 2) cw m'')
                (evalWordBnm n (m'' + 2) (cw.rights m''))))
            (Mat.mul srOmega (evalWordBnm n (m'' + 2) (cw.lefts m''))
              (Mat.mul srOmega (evalCoreBnm (m'' + 2) cw m'')
                (evalWordBnm n (m'' + 2) (cw.rights m'')))))
          (Mat.mul srOmega (evalWordBnm n (m'' + 2) (cw.lefts m''))
            (Mat.mul srOmega (evalCoreBnm (m'' + 2) cw m'')
              (evalWordBnm n (m'' + 2) (cw.rights m'')))) f1 f1 = .infty :=
        mul_entry_eq_infty f1 f1 f1 (Or.inl (And.intro
          (mul_entry_eq_infty f1 f1 f1 (Or.inl (And.intro hqInf hqNe))) hqNe))
      change Mat.flat _ f1 f1 = .infty
      exact flat_f11_eq_infty hqNe hq3

private theorem lem10_10 {n k m : Nat} (hm1 : 1 <= m) (hmk : m <= k) (cw : CoreWords n)
    (hpid0 : Mat.IsPathIdempotent (evalWordBnm n m cw.w0))
    (hpid : forall i, i < k ->
      Mat.IsPathIdempotent (Mat.mul srOmega (evalWordBnm n m (cw.lefts i))
        (Mat.mul srOmega (evalCoreBnm m cw i) (evalWordBnm n m (cw.rights i)))))
    (hw0 : forall a : Fin n, MemL a cw.w0 -> a.val = 0)
    (hprev : forall j, j + 1 < m ->
      (forall a : Fin n, MemL a (cw.lefts j) -> a.val <= j + 1) /\
      (forall a : Fin n, MemL a (cw.rights j) -> a.val <= j + 1))
    (hgt : exists a : Fin n, MemL a (cw.lefts (m - 1) ++ cw.rights (m - 1)) /\ m < a.val) :
    evalCoreBnm m cw k f1 f1 = .infty := by
  have go : forall t, t <= k -> m <= t -> CondC (evalCoreBnm m cw t) := by
    intro t
    induction t with
    | zero => intro _ hmt; omega
    | succ t' iht =>
      intro ht hmt
      by_cases heq : t' = m - 1
      . subst heq
        have hinf := lem10_9 cw m hm1 hw0 hprev
        have hpu := evalCoreBnm_props1236 hm1 cw hpid hpid0 (m - 1) (by omega)
        dsimp only [evalCoreBnm]
        exact lem10_12 hm1 _ _ _ hpu hinf hgt (hpid (m - 1) ht)
      . have hCprev := iht (Nat.le_of_succ_le ht) (by omega)
        dsimp only [evalCoreBnm]
        exact lem10_13 hm1 _ _ _ hCprev (hpid t' ht)
  exact (go k (Nat.le_refl k) hmk).2.2.2

private theorem evalCoreBn1_infty_of_gt {n : Nat} (cw : CoreWords n)
    (hgt : exists a : Fin n, MemL a cw.w0 /\ 0 < a.val) :
    forall i, evalCoreBn1 cw i = .infty := by
  intro i
  induction i with
  | zero =>
    dsimp only [evalCoreBn1]
    rw [evalWordBn1_eq_one_of_gt cw.w0 hgt]; rfl
  | succ j ihj =>
    dsimp only [evalCoreBn1]
    rw [ihj]
    have hl := evalWordBn1_ne_negInf n (cw.lefts j)
    have hr := evalWordBn1_ne_negInf n (cw.rights j)
    have hv : Omega.add (evalWordBn1 n (cw.lefts j))
        (Omega.add .infty (evalWordBn1 n (cw.rights j))) = .infty := by
      cases h1 : evalWordBn1 n (cw.lefts j) <;>
        cases h2 : evalWordBn1 n (cw.rights j) <;>
        simp_all [Omega.add]
    rw [hv]; rfl

private theorem find_first_violation {n : Nat} (k : Nat) (cw : CoreWords n) :
    (exists a : Fin n, MemL a cw.w0 /\ 0 < a.val) \/
    (exists m : Nat, 1 <= m /\ m <= k /\
      (forall a : Fin n, MemL a cw.w0 -> a.val = 0) /\
      (forall j, j + 1 < m ->
        (forall a : Fin n, MemL a (cw.lefts j) -> a.val <= j + 1) /\
        (forall a : Fin n, MemL a (cw.rights j) -> a.val <= j + 1)) /\
      (exists a : Fin n, MemL a (cw.lefts (m - 1) ++ cw.rights (m - 1)) /\ m < a.val)) \/
    ((forall a : Fin n, MemL a cw.w0 -> a.val = 0) /\
      (forall j, j < k ->
        (forall a : Fin n, MemL a (cw.lefts j) -> a.val <= j + 1) /\
        (forall a : Fin n, MemL a (cw.rights j) -> a.val <= j + 1))) := by
  by_cases h0 : exists a : Fin n, MemL a cw.w0 /\ 0 < a.val
  . exact Or.inl h0
  . have hw0 : forall a : Fin n, MemL a cw.w0 -> a.val = 0 := fun a ha =>
      Classical.byContradiction fun hne => h0 (Exists.intro a (And.intro ha (by omega)))
    have go : forall t,
        (exists m : Nat, 1 <= m /\ m <= t /\
          (forall j, j + 1 < m ->
            (forall a : Fin n, MemL a (cw.lefts j) -> a.val <= j + 1) /\
            (forall a : Fin n, MemL a (cw.rights j) -> a.val <= j + 1)) /\
          (exists a : Fin n, MemL a (cw.lefts (m - 1) ++ cw.rights (m - 1)) /\ m < a.val)) \/
        (forall j, j < t ->
          (forall a : Fin n, MemL a (cw.lefts j) -> a.val <= j + 1) /\
          (forall a : Fin n, MemL a (cw.rights j) -> a.val <= j + 1)) := by
      intro t
      induction t with
      | zero => exact Or.inr (fun _ hj => by omega)
      | succ t' iht =>
        cases iht with
        | inl hex =>
          cases hex with | intro m hm =>
          exact Or.inl (Exists.intro m (And.intro hm.1 (And.intro (Nat.le_trans hm.2.1 (Nat.le_succ t')) hm.2.2)))
        | inr hok =>
          by_cases hgt : exists a : Fin n, MemL a (cw.lefts t' ++ cw.rights t') /\ t' + 1 < a.val
          . refine Or.inl (Exists.intro (t' + 1) (And.intro (Nat.succ_pos t') (And.intro (Nat.le_refl _)
              (And.intro (fun j hj => hok j (by omega)) hgt))))
          . refine Or.inr (fun j hj => ?_)
            by_cases hjt : j < t'
            . exact hok j hjt
            . have heq : j = t' := by omega
              subst heq
              exact And.intro
                (fun a ha => Classical.byContradiction fun hle =>
                  hgt (Exists.intro a (And.intro (List.mem_append_left _ ha) (by omega))))
                (fun a ha => Classical.byContradiction fun hle =>
                  hgt (Exists.intro a (And.intro (List.mem_append_right _ ha) (by omega))))
    cases go k with
    | inl hex =>
      cases hex with | intro m hm =>
      exact Or.inr (Or.inl (Exists.intro m (And.intro hm.1 (And.intro hm.2.1
        (And.intro hw0 hm.2.2)))))
    | inr hall => exact Or.inr (Or.inr (And.intro hw0 hall))

/-- Proposition 10.8: there is no tractable witness of `#b`-height `n - 1` (i.e., `n - 2`
    flattenings) in `M_{A_n, B_n}` for `n >= 2`. -/
theorem prop10_8_no_tractable_witness_pred (n : Nat) (hn : 2 <= n)
    (g : SemigroupElem 1 (bnStates n) Omega)
    (hts : TractableShape (autAn n) (autBn n) (n - 2) g) :
    Not (IsWitness (autAn n) (autBn n) g) := by
  intro hw
  cases hts with | intro cur h1 => cases h1 with | intro l h2 => cases h2 with | intro r h3 =>
  cases h3 with | intro hc h4 => cases h4 with | intro hl h5 => cases h5 with | intro hr hg =>
  subst hg
  cases tractableCore_to_coreWords hc with | intro cw hcw => cases hcw with | intro Mcur hM =>
  cases hM with | intro hcur_eq hM2 => cases hM2 with | intro hdiagCur hM3 =>
  cases hM3 with | intro hb1Cur hbMCur =>
  let q0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
  cases optMulBarLR_autAnBn_word n l r hl hr Mcur with | intro wl hwl =>
  cases hwl with | intro wr hwrap0 =>
  let Ml := Mat.ofBar (Mat.barNMax ((autBn n).evalMat wl))
  let Mr := Mat.ofBar (Mat.barNMax ((autBn n).evalMat wr))
  let Mtot := Mat.mul srOmega Ml (Mat.mul srOmega Mcur Mr)
  have htot_eq : optMulBarL l (optMulBarR cur r) = .elem q0 .infty q0 Mtot := by
    rw [hcur_eq]; exact hwrap0
  have hdiagTot : IsBlockDiag n Mtot :=
    isBlockDiag_mul (isBlockDiag_evalMat_autBn n wl) (isBlockDiag_mul hdiagCur (isBlockDiag_evalMat_autBn n wr))
  rw [htot_eq] at hw
  have hlt := (evalWeightBarB_autBn_lt_infty_iff hdiagTot).mp hw.2.2.2.2
  cases find_first_violation (n - 2) cw with
  | inl hgt0 =>
    have hb1Inf := evalCoreBn1_infty_of_gt cw hgt0 (n - 2)
    have htot1 : block1 Mtot = .infty := by
      dsimp only [Mtot]
      rw [block1_mul (isBlockDiag_evalMat_autBn n wl), block1_mul hdiagCur,
        block1_evalMat_autBn, block1_evalMat_autBn, hb1Cur, hb1Inf]
      have hl' := evalWordBn1_ne_negInf n wl
      have hr' := evalWordBn1_ne_negInf n wr
      cases h1 : evalWordBn1 n wl <;> cases h2 : evalWordBn1 n wr <;> simp_all [Omega.add]
    have h1le := hlt.1; rw [htot1] at h1le; cases h1le
  | inr hrest =>
    cases hrest with
    | inl hmid =>
      cases hmid with | intro m hm =>
      cases hm with | intro hm1 h1 => cases h1 with | intro hmk h2 =>
      cases h2 with | intro hw0 h3 => cases h3 with | intro hprev hgt =>
      have hmn : m < n := by omega
      have hinf := lem10_10 hm1 hmk cw (hbMCur m hm1 hmn).2.1 (hbMCur m hm1 hmn).2.2 hw0 hprev hgt
      have hbmEq : blockM m hm1 hmn Mtot =
          Mat.mul srOmega (evalWordBnm n m wl) (Mat.mul srOmega (evalCoreBnm m cw (n - 2))
            (evalWordBnm n m wr)) := by
        dsimp only [Mtot]
        rw [blockM_mul m hm1 hmn (isBlockDiag_evalMat_autBn n wl),
          blockM_mul m hm1 hmn hdiagCur, blockM_evalMat_autBn, blockM_evalMat_autBn, (hbMCur m hm1 hmn).1]
      have h4 := lem10_11 hm1 wl wr (evalCoreBnm m cw (n - 2)) hinf
      have hleM := hlt.2 m hm1 hmn
      rw [hbmEq] at hleM
      dsimp only [f0, f1, f2] at h4
      rcases h4 with h | h | h | h
      . have hx := hleM.1; rw [h] at hx; cases hx
      . have hx := hleM.2.1; rw [h] at hx; cases hx
      . have hx := hleM.2.2.1; rw [h] at hx; cases hx
      . have hx := hleM.2.2.2; rw [h] at hx; cases hx
    | inr hnone =>
      cases hnone with | intro hw0 hall =>
      have hm1 : 1 <= n - 1 := by omega
      have hmn : n - 1 < n := by omega
      have hinf := lem10_9 cw (n - 1) hm1 hw0 (fun j hj => hall j (by omega))
      have hbmEq : blockM (n - 1) hm1 hmn Mtot =
          Mat.mul srOmega (evalWordBnm n (n - 1) wl)
            (Mat.mul srOmega (evalCoreBnm (n - 1) cw (n - 2))
              (evalWordBnm n (n - 1) wr)) := by
        dsimp only [Mtot]
        rw [blockM_mul (n - 1) hm1 hmn (isBlockDiag_evalMat_autBn n wl),
          blockM_mul (n - 1) hm1 hmn hdiagCur, blockM_evalMat_autBn, blockM_evalMat_autBn,
          (hbMCur (n - 1) hm1 hmn).1]
      have h4 := lem10_11 hm1 wl wr (evalCoreBnm (n - 1) cw (n - 2)) hinf
      have hleM := hlt.2 (n - 1) hm1 hmn
      rw [hbmEq] at hleM
      dsimp only [f0, f1, f2] at h4
      rcases h4 with h | h | h | h
      . have hx := hleM.1; rw [h] at hx; cases hx
      . have hx := hleM.2.1; rw [h] at hx; cases hx
      . have hx := hleM.2.2.1; rw [h] at hx; cases hx
      . have hx := hleM.2.2.2; rw [h] at hx; cases hx

private theorem tractableShape_autAnBn_wt_infty {n k : Nat} {g : SemigroupElem 1 (bnStates n) Omega}
    (hts : TractableShape (autAn n) (autBn n) k g) :
    exists M : Mat Omega (bnStates n) (bnStates n),
      g = .elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one) M := by
  cases hts with | intro cur h1 => cases h1 with | intro l h2 => cases h2 with | intro r h3 =>
  cases h3 with | intro hc h4 => cases h4 with | intro hl h5 => cases h5 with | intro hr hg =>
  subst hg
  cases tractableCore_to_coreWords hc with | intro _ hcw => cases hcw with | intro Mcur hM =>
  cases optMulBarLR_autAnBn_word n l r hl hr Mcur with | intro wl hwl =>
  cases hwl with | intro wr hwrap =>
  exact Exists.intro _ (by rw [hM.1]; exact hwrap)

/-- Theorem 10.6: For every `n >= 1`, the pair `(autAn n, autBn n)` has deterministic `A_n`,
    total `B_n`, a tractable witness of exact `#b`-height `n`, and no witness of `#b`-height
    strictly less than `n`. -/
theorem thm10_6_height_hierarchy (n : Nat) (hn : 1 <= n) :
    (autAn n).IsDeterministic /\
    (autBn n).IsTotal /\
    (exists s : SharpFlatExpr n 1,
      exprHeight s = n /\
      IsTractableWitness (autAn n) (autBn n) (evalExpr (autAn n) (autBn n) s)) /\
    (forall s : SharpFlatExpr n 1, exprHeight s < n ->
      Not (IsWitness (autAn n) (autBn n) (evalExpr (autAn n) (autBn n) s))) := by
  refine And.intro (autAn_isDeterministic n) (And.intro (autBn_isTotal n) (And.intro ?_ ?_))
  . have h7 := prop10_7_height_n_witness n hn
    exact Exists.intro (witnessExprAnBn n hn) (And.intro h7.1 h7.2.2)
  . intro s hlt hw
    cases Nat.eq_or_lt_of_le hn with
    | inl hn1 =>
      subst hn1
      have h0 : exprHeight s = 0 := by omega
      have hno : exists k g', k + 1 <= 0 /\ TractableShape (autAn 1) (autBn 1) k g' /\
          IsWitness (autAn 1) (autBn 1) g' :=
        prop10_4_tractable_of_height (autAn 1) (autBn 1) 0 s (Nat.le_of_eq h0) hw
      cases hno with | intro k hk => cases hk with | intro _ h => omega
    | inr hn2 =>
      cases prop10_4_tractable_of_height (autAn n) (autBn n) (n - 1) s (by omega) hw with
      | intro k hk => cases hk with | intro g' hg' =>
      have hnb : Not (g' = .bot) := by
        intro hb; rw [hb] at hg'; exact hg'.2.2.2
      cases tractableShape_pad_flat (n - 2 - k) hg'.2.1 hnb with
      | intro g'' hg'' =>
      have hsum : k + (n - 2 - k) = n - 2 := by omega
      rw [hsum] at hg''
      have hin'' := tractableShape_inMAsymAB hg''.1
      cases tractableShape_autAnBn_wt_infty hg''.1 with | intro M'' hM'' =>
      have hw'' : IsWitness (autAn n) (autBn n) g'' :=
        isWitness_of_entryLe (autAn n) (autBn n) hin'' hg''.2.1
          (Exists.intro (Fin.mk 0 Nat.zero_lt_one) (Exists.intro (Fin.mk 0 Nat.zero_lt_one)
            (Exists.intro M'' hM''))) hg'.2.2
      exact prop10_8_no_tractable_witness_pred n hn2 g'' hg''.1 hw''

end PNP.DaviaudPT25

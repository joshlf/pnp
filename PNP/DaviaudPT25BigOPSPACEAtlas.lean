/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25PSPACEHardnessCore
import PNP.DaviaudPT25HardnessTransducerCore
import PNP.DaviaudPT25HeightHierarchyCore

/-!
# Daviaud, Purser, and Tcheng (2025) Big-O for Max-Plus Automata: PSPACE-Completeness Atlas

Zero-Mathlib synthesis module (`import PNP.*` only, strictly `{propext, Classical.choice,
Quot.sound}`) completing the formalization of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Concrete Running Example (`Section 1`):**
   - Formalizes `runExA` and `runExB` (Figure 1, Running Example Parts 1-3, 7, 13), proves exact
     semantics `[[runExA]](w) = |w|` and `[[runExB]](w) = max(maxBlockA w, countB w)`, equivalence
     with `(autAn 2, autBn 2)`, `Not (BigO runExA runExB)`, `BigO runExB runExA`, the tight
     quadratic domination bound `[[runExA]](w) <= ([[runExB]](w) + 2) * [[runExB]](w)`, and the
     concrete counterexample `w = [a, b, a]` showing that the sharper `(m + 1) * m` bound fails.
2. **Polynomial-Time Hardness Transducer & `PSPACE`-Completeness (`Section 2`):**
   - Proves exact execution and quadratic-in-`S` step budgets for transition-matrix emission
     (`emitDelimRows`, `emitBadShapeRows`, `emitBadInitRows`, `emitNoAccRows`, `emitBadStepRows`,
     `emitHistLetterRows`, `emitTransMatM`), establishes `hardPairBits_polyTime` via `compile5_sound`,
     and derives `simplifiedBigOLang_isPSPACEHard`, `bigOLang_isPSPACEHard`,
     `thm3_2_simplified_bigO_isPSPACEComplete` (Theorem 3.2), and
     `thm3_1_bigO_isPSPACEComplete` (Theorem 3.1).
3. **Unified `PSPACE`-Completeness Atlas (`Section 3`):**
   - Packages Theorems 3.1, 3.2, 5.1, 5.3, 5.4, 6.1 (Kufleitner forest + word factorization tree),
     10.6, Propositions 3.3, 3.4, 7.1, 8.1, 9.1, 10.4, 10.7, 10.8, Lemma 3.5, Savitch's theorem,
     and the Running Example into `DaviaudPT25BigOPSPACEAtlas`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Concrete Running Example (`Figure 1`, Parts 1-3, 7, 13) -/

/-- Letter `a` (`0`) of the binary running-example alphabet `{a, b}`. -/
def runExLetterA : Fin 2 := Fin.mk 0 (by omega)

/-- Letter `b` (`1`) of the binary running-example alphabet `{a, b}`. -/
def runExLetterB : Fin 2 := Fin.mk 1 (by omega)

/-- Running Example automaton `A` (`Figure 1`): single state computing word length `|w|`. -/
def runExA : MaxPlusAutomaton 2 1 := NFA.lenAut 2

/-- Running Example automaton `B` (`Figure 1`): 4 states (`q1..q4` indexed `0..3`) computing the
    maximum between the longest consecutive block of `a`'s and the total number of `b`'s. -/
def runExB : MaxPlusAutomaton 2 4 where
  init q :=
    match q.val with
    | 0 => NMax.fin 0
    | 1 => NMax.fin 0
    | 3 => NMax.fin 0
    | _ => NMax.negInf
  trans a p q :=
    if a.val = 0 then
      match p.val, q.val with
      | 0, 0 => NMax.fin 0
      | 1, 1 => NMax.fin 1
      | 2, 2 => NMax.fin 0
      | 3, 3 => NMax.fin 0
      | _, _ => NMax.negInf
    else
      match p.val, q.val with
      | 0, 0 => NMax.fin 0
      | 0, 1 => NMax.fin 0
      | 1, 2 => NMax.fin 0
      | 2, 2 => NMax.fin 0
      | 3, 3 => NMax.fin 1
      | _, _ => NMax.negInf
  final q :=
    match q.val with
    | 1 => NMax.fin 0
    | 2 => NMax.fin 0
    | 3 => NMax.fin 0
    | _ => NMax.negInf

/-- Number of occurrences of letter `b` (`1`) in a binary word `w`. -/
def countB : List (Fin 2) -> Nat
  | [] => 0
  | a :: ws => (if a.val = 1 then 1 else 0) + countB ws

/-- Length of the leading contiguous run of letter `a` (`0`) at the start of `w`. -/
def leadRunA : List (Fin 2) -> Nat
  | [] => 0
  | a :: ws => if a.val = 0 then 1 + leadRunA ws else 0

/-- Length of the trailing contiguous run of letter `a` (`0`) at the end of `w`. -/
def trailRunA : List (Fin 2) -> Nat
  | [] => 0
  | a :: ws =>
      if countB ws = 0 then
        if a.val = 0 then 1 + trailRunA ws else trailRunA ws
      else trailRunA ws

/-- Longest interior contiguous block of `a`'s preceded and followed by `b` in `w`. -/
def midBlockA : List (Fin 2) -> Nat
  | [] => 0
  | a :: ws =>
      if a.val = 0 then midBlockA ws
      else Nat.max (midBlockA ws) (if countB ws = 0 then 0 else leadRunA ws)

/-- Length of the longest contiguous block of `a` (`0`) occurring anywhere in `w`. -/
def maxBlockA : List (Fin 2) -> Nat
  | [] => 0
  | a :: ws => Nat.max (leadRunA (a :: ws)) (maxBlockA ws)

private theorem leadRunA_eq_len_of_noB (w : List (Fin 2)) (h : countB w = 0) :
    leadRunA w = w.length /\ trailRunA w = w.length /\ midBlockA w = 0 := by
  induction w with
  | nil => exact And.intro rfl (And.intro rfl rfl)
  | cons a ws ih =>
    have ha0 : a.val = 0 := by
      dsimp only [countB] at h; have := a.isLt
      by_cases h1 : a.val = 1
      . rw [ite_eq_left h1] at h; omega
      . omega
    have hws : countB ws = 0 := by
      dsimp only [countB] at h; rw [ite_eq_right (by omega)] at h; omega
    have hr := ih hws
    refine And.intro ?_ (And.intro ?_ ?_)
    . dsimp only [leadRunA]; rw [ite_eq_left ha0, hr.1, List.length_cons]; omega
    . dsimp only [trailRunA]; rw [ite_eq_left hws, ite_eq_left ha0, hr.2.1, List.length_cons]; omega
    . dsimp only [midBlockA]; rw [ite_eq_left ha0]; exact hr.2.2

private theorem midBlockA_eq_zero_of_le_one (w : List (Fin 2)) (h : countB w <= 1) :
    midBlockA w = 0 := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    have ha : a.val = 0 \/ a.val = 1 := by have := a.isLt; omega
    cases ha with
    | inl ha0 =>
      dsimp only [midBlockA]; rw [ite_eq_left ha0]
      dsimp only [countB] at h; rw [ite_eq_right (by omega)] at h
      exact ih (by omega)
    | inr ha1 =>
      dsimp only [countB] at h; rw [ite_eq_left ha1] at h
      have hws : countB ws = 0 := by omega
      dsimp only [midBlockA]; rw [ite_eq_right (by omega), ite_eq_left hws, (leadRunA_eq_len_of_noB ws hws).2.2]
      rfl

private theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

private theorem maxBlockA_decomp (w : List (Fin 2)) :
    maxBlockA w = Nat.max (leadRunA w) (Nat.max (midBlockA w) (trailRunA w)) := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    have ha : a.val = 0 \/ a.val = 1 := by have := a.isLt; omega
    cases ha with
    | inl ha0 =>
      dsimp only [maxBlockA, leadRunA, midBlockA, trailRunA]
      rw [ite_eq_left ha0, ite_eq_left ha0, ih]
      by_cases hcb : countB ws = 0
      . rw [ite_eq_left hcb, ite_eq_left ha0]
        have h0 := leadRunA_eq_len_of_noB ws hcb
        rw [h0.1, h0.2.1, h0.2.2]
        simp only [nat_max_eq]; omega
      . rw [ite_eq_right hcb]
        simp only [nat_max_eq]; omega
    | inr ha1 =>
      dsimp only [maxBlockA, leadRunA, midBlockA, trailRunA]
      rw [ite_eq_right (by omega : Not (a.val = 0)), ite_eq_right (by omega : Not (a.val = 0)), ih]
      by_cases hcb : countB ws = 0
      . rw [ite_eq_left hcb, ite_eq_left hcb, ite_eq_right (by omega : Not (a.val = 0))]
        have h0 := leadRunA_eq_len_of_noB ws hcb
        rw [h0.1, h0.2.1, h0.2.2]
        simp only [nat_max_eq]; omega
      . rw [ite_eq_right hcb, ite_eq_right hcb]
        simp only [nat_max_eq]; omega

private theorem maxN_fin4 (f : Fin 4 -> NMax) :
    finMax 4 NMax.negInf NMax.max f =
      NMax.max (NMax.max (NMax.max (f (Fin.mk 0 (by omega))) (f (Fin.mk 1 (by omega))))
        (f (Fin.mk 2 (by omega)))) (f (Fin.mk 3 (by omega))) := by
  dsimp only [finMax, finFold, finFoldAux]; cases f (Fin.mk 0 (by omega)) <;> rfl

private theorem fin4_cases (x : Fin 4) :
    x = Fin.mk 0 (by omega) \/ x = Fin.mk 1 (by omega) \/
    x = Fin.mk 2 (by omega) \/ x = Fin.mk 3 (by omega) := by
  cases x with | mk v h =>
  match v with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl)) | _ + 4 => omega

private theorem nmax_max4_rot (x0 x1 x2 x3 : NMax) :
    NMax.max (NMax.max (NMax.max x1 x2) x3) x0 = NMax.max (NMax.max (NMax.max x0 x1) x2) x3 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;>
    simp only [NMax.max] <;> (try rfl) <;> apply congrArg NMax.fin <;> (simp only [nat_max_eq]; omega)

private theorem runExB_evalMat_closed (w : List (Fin 2)) :
    let q0 : Fin 4 := Fin.mk 0 (by omega); let q1 : Fin 4 := Fin.mk 1 (by omega)
    let q2 : Fin 4 := Fin.mk 2 (by omega); let q3 : Fin 4 := Fin.mk 3 (by omega)
    (runExB.evalMat w q0 q0 = NMax.fin 0 /\
     runExB.evalMat w q0 q1 = (if countB w = 0 then NMax.negInf else NMax.fin (trailRunA w)) /\
     runExB.evalMat w q0 q2 = (if countB w <= 1 then NMax.negInf else NMax.fin (midBlockA w)) /\
     runExB.evalMat w q0 q3 = NMax.negInf) /\
    (runExB.evalMat w q1 q0 = NMax.negInf /\
     runExB.evalMat w q1 q1 = (if countB w = 0 then NMax.fin w.length else NMax.negInf) /\
     runExB.evalMat w q1 q2 = (if countB w = 0 then NMax.negInf else NMax.fin (leadRunA w)) /\
     runExB.evalMat w q1 q3 = NMax.negInf) /\
    (runExB.evalMat w q2 q0 = NMax.negInf /\ runExB.evalMat w q2 q1 = NMax.negInf /\
     runExB.evalMat w q2 q2 = NMax.fin 0 /\ runExB.evalMat w q2 q3 = NMax.negInf) /\
    (runExB.evalMat w q3 q0 = NMax.negInf /\ runExB.evalMat w q3 q1 = NMax.negInf /\
     runExB.evalMat w q3 q2 = NMax.negInf /\ runExB.evalMat w q3 q3 = NMax.fin (countB w)) := by
  let q0 : Fin 4 := Fin.mk 0 (by omega); let q1 : Fin 4 := Fin.mk 1 (by omega)
  let q2 : Fin 4 := Fin.mk 2 (by omega); let q3 : Fin 4 := Fin.mk 3 (by omega)
  have hcons : forall (a : Fin 2) (ws : List (Fin 2)) (p q : Fin 4),
      runExB.evalMat (a :: ws) p q =
        NMax.max (NMax.max (NMax.max (NMax.add (runExB.trans a p q0) (runExB.evalMat ws q0 q))
          (NMax.add (runExB.trans a p q1) (runExB.evalMat ws q1 q)))
          (NMax.add (runExB.trans a p q2) (runExB.evalMat ws q2 q)))
          (NMax.add (runExB.trans a p q3) (runExB.evalMat ws q3 q)) :=
    fun a ws p q => maxN_fin4 (fun r => NMax.add (runExB.trans a p r) (runExB.evalMat ws r q))
  induction w with
  | nil =>
    exact And.intro (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
      (And.intro (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
        (And.intro (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
          (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
  | cons a ws ih =>
    have ha : a.val = 0 \/ a.val = 1 := by have := a.isLt; omega
    cases ha with
    | inl ha0 =>
      have hcb : countB (a :: ws) = countB ws := by dsimp only [countB]; rw [ite_eq_right (by omega), Nat.zero_add]
      have htrA : forall p q : Fin 4, runExB.trans a p q =
          match p.val, q.val with
          | 0, 0 => NMax.fin 0 | 1, 1 => NMax.fin 1
          | 2, 2 => NMax.fin 0 | 3, 3 => NMax.fin 0 | _, _ => NMax.negInf :=
        fun p q => ite_eq_left ha0
      refine And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
          (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      all_goals rw [hcons, htrA, htrA, htrA, htrA]
      . rw [ih.1.1]; rfl
      . rw [ih.1.2.1, hcb]; dsimp only [trailRunA, q0, q1, q2, q3]
        by_cases hz : countB ws = 0
        . rw [ite_eq_left hz, ite_eq_left hz]; rfl
        . rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]; simp only [NMax.add, NMax.max, Nat.zero_add]
      . rw [ih.1.2.2.1, hcb]; dsimp only [midBlockA, q0, q1, q2, q3]; rw [ite_eq_left ha0]
        by_cases h1 : countB ws <= 1
        . rw [ite_eq_left h1]; rfl
        . rw [ite_eq_right h1]; simp only [NMax.add, NMax.max, Nat.zero_add]
      . rw [ih.1.2.2.2]; rfl
      . rw [ih.2.1.1]; rfl
      . rw [ih.2.1.2.1, hcb]; dsimp only [q0, q1, q2, q3]
        by_cases hz : countB ws = 0
        . rw [ite_eq_left hz, ite_eq_left hz]; simp only [NMax.add, NMax.max, List.length_cons]
          exact congrArg NMax.fin (Nat.add_comm 1 ws.length)
        . rw [ite_eq_right hz, ite_eq_right hz]; rfl
      . rw [ih.2.1.2.2.1, hcb]; dsimp only [leadRunA, q0, q1, q2, q3]; rw [ite_eq_left ha0]
        by_cases hz : countB ws = 0 <;> simp only [hz, ite_true, ite_false] <;> rfl
      . rw [ih.2.1.2.2.2]; rfl
      . rw [ih.2.2.1.1]; rfl
      . rw [ih.2.2.1.2.1]; rfl
      . rw [ih.2.2.1.2.2.1]; rfl
      . rw [ih.2.2.1.2.2.2]; rfl
      . rw [ih.2.2.2.1]; rfl
      . rw [ih.2.2.2.2.1]; rfl
      . rw [ih.2.2.2.2.2.1]; rfl
      . rw [ih.2.2.2.2.2.2, hcb]; dsimp only [q0, q1, q2, q3]; simp only [NMax.add, NMax.max, Nat.zero_add]
    | inr ha1 =>
      have hcb : countB (a :: ws) = 1 + countB ws := by dsimp only [countB]; rw [ite_eq_left ha1]
      have htrB : forall p q : Fin 4, runExB.trans a p q =
          match p.val, q.val with
          | 0, 0 => NMax.fin 0 | 0, 1 => NMax.fin 0 | 1, 2 => NMax.fin 0
          | 2, 2 => NMax.fin 0 | 3, 3 => NMax.fin 1 | _, _ => NMax.negInf :=
        fun p q => ite_eq_right (by omega)
      refine And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
          (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      all_goals rw [hcons, htrB, htrB, htrB, htrB]
      . rw [ih.1.1, ih.2.1.1]; rfl
      . rw [ih.1.2.1, ih.2.1.2.1, hcb, ite_eq_right (by omega : Not (1 + countB ws = 0))]
        dsimp only [trailRunA, q0, q1, q2, q3]
        by_cases hz : countB ws = 0
        . rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz, ite_eq_right (by omega : Not (a.val = 0)),
              (leadRunA_eq_len_of_noB ws hz).2.1]; simp only [NMax.add, NMax.max, Nat.zero_add]
        . rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]; simp only [NMax.add, NMax.max, Nat.zero_add]
      . rw [ih.1.2.2.1, ih.2.1.2.2.1, hcb]; dsimp only [midBlockA, q0, q1, q2, q3]
        rw [ite_eq_right (by omega : Not (a.val = 0))]
        by_cases hz : countB ws = 0
        . rw [ite_eq_left (by omega : 1 + countB ws <= 1), ite_eq_left (by omega : countB ws <= 1), ite_eq_left hz]; rfl
        . rw [ite_eq_right (by omega : Not (1 + countB ws <= 1)), ite_eq_right hz, ite_eq_right hz]
          by_cases h1 : countB ws <= 1
          . rw [ite_eq_left h1, midBlockA_eq_zero_of_le_one ws h1]
            simp only [NMax.add, NMax.max, Nat.zero_add, Nat.zero_max]
          . rw [ite_eq_right h1]; simp only [NMax.add, NMax.max, Nat.zero_add]
      . rw [ih.1.2.2.2, ih.2.1.2.2.2]; rfl
      . rw [ih.2.2.1.1]; rfl
      . rw [ih.2.2.1.2.1, hcb, ite_eq_right (by omega : Not (1 + countB ws = 0))]; rfl
      . rw [ih.2.2.1.2.2.1, hcb, ite_eq_right (by omega : Not (1 + countB ws = 0))]
        dsimp only [leadRunA, q0, q1, q2, q3]; rw [ite_eq_right (by omega : Not (a.val = 0))]; rfl
      . rw [ih.2.2.1.2.2.2]; rfl
      . rw [ih.2.2.1.1]; rfl
      . rw [ih.2.2.1.2.1]; rfl
      . rw [ih.2.2.1.2.2.1]; rfl
      . rw [ih.2.2.1.2.2.2]; rfl
      . rw [ih.2.2.2.1]; rfl
      . rw [ih.2.2.2.2.1]; rfl
      . rw [ih.2.2.2.2.2.1]; rfl
      . rw [ih.2.2.2.2.2.2, hcb]; rfl

/-- Exact evaluation of `runExA`: `[[runExA]](w) = |w|`. -/
theorem runExA_eval (w : List (Fin 2)) : runExA.eval w = NMax.fin w.length :=
  NFA.lenAut_eval 2 w

/-- `runExA` is deterministic (`Running Example, Part 3`). -/
theorem runExA_isDeterministic : runExA.IsDeterministic := autAn_isDeterministic 2

/-- Exact evaluation of `runExB`: `[[runExB]](w) = max(maxBlockA w, countB w)`. -/
theorem runExB_eval (w : List (Fin 2)) :
    runExB.eval w = NMax.fin (Nat.max (maxBlockA w) (countB w)) := by
  have hm := runExB_evalMat_closed w
  change finMax 4 NMax.negInf NMax.max (fun p =>
    finMax 4 NMax.negInf NMax.max (fun q =>
      NMax.add (runExB.init p) (NMax.add (runExB.evalMat w p q) (runExB.final q)))) = _
  rw [maxN_fin4, maxN_fin4, maxN_fin4, maxN_fin4, maxN_fin4]
  rw [hm.1.1, hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2, hm.2.1.1, hm.2.1.2.1, hm.2.1.2.2.1, hm.2.1.2.2.2,
      hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, maxBlockA_decomp]
  dsimp only [runExB]
  by_cases hz : countB w = 0
  . rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz, ite_eq_left (by omega : countB w <= 1)]
    have h0 := leadRunA_eq_len_of_noB w hz; rw [h0.1, h0.2.1, h0.2.2, hz]
    simp only [NMax.add, NMax.max, Nat.zero_add, Nat.add_zero]; apply congrArg NMax.fin; simp only [nat_max_eq]; omega
  . rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]
    by_cases h1 : countB w <= 1
    . rw [ite_eq_left h1, midBlockA_eq_zero_of_le_one w h1]
      simp only [NMax.add, NMax.max, Nat.zero_add, Nat.add_zero]; apply congrArg NMax.fin; simp only [nat_max_eq]; omega
    . rw [ite_eq_right h1]
      simp only [NMax.add, NMax.max, Nat.zero_add, Nat.add_zero]; apply congrArg NMax.fin; simp only [nat_max_eq]; omega

/-- `runExB` is total (`Running Example, Part 3`). -/
theorem runExB_isTotal : runExB.IsTotal := by
  intro w; rw [runExB_eval]; intro h; cases h

private def permRunExToAutBn2 (q : Fin 4) : Fin (bnStates 2) :=
  match q.val with
  | 0 => Fin.mk 1 (by decide) | 1 => Fin.mk 2 (by decide)
  | 2 => Fin.mk 3 (by decide) | _ => Fin.mk 0 (by decide)

private theorem runExB_evalMat_eq_autBn2 (w : List (Fin 2)) :
    forall p q : Fin 4, runExB.evalMat w p q = (autBn 2).evalMat w (permRunExToAutBn2 p) (permRunExToAutBn2 q) := by
  have htr : forall (a : Fin 2) (p q : Fin 4),
      runExB.trans a p q = (autBn 2).trans a (permRunExToAutBn2 p) (permRunExToAutBn2 q) := by
    intro a p q
    have ha : a = Fin.mk 0 (by omega) \/ a = Fin.mk 1 (by omega) := by
      cases a with | mk av h => cases av with
      | zero => exact Or.inl rfl | succ k => cases k with | zero => exact Or.inr rfl | succ _ => omega
    rcases ha with rfl | rfl <;> rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases q with rfl | rfl | rfl | rfl <;> decide
  induction w with
  | nil =>
    intro p q
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> rcases fin4_cases q with rfl | rfl | rfl | rfl <;> decide
  | cons a ws ih =>
    intro p q
    change finMax 4 NMax.negInf NMax.max (fun r => NMax.add (runExB.trans a p r) (runExB.evalMat ws r q)) =
      finMax 4 NMax.negInf NMax.max
        (fun r => NMax.add ((autBn 2).trans a (permRunExToAutBn2 p) r) ((autBn 2).evalMat ws r (permRunExToAutBn2 q)))
    rw [maxN_fin4, maxN_fin4,
        htr a p (Fin.mk 0 (by omega)), htr a p (Fin.mk 1 (by omega)),
        htr a p (Fin.mk 2 (by omega)), htr a p (Fin.mk 3 (by omega)),
        ih (Fin.mk 0 (by omega)) q, ih (Fin.mk 1 (by omega)) q,
        ih (Fin.mk 2 (by omega)) q, ih (Fin.mk 3 (by omega)) q]
    exact nmax_max4_rot _ _ _ _

/-- Running Example Part 13: `runExB` computes the exact same function as `autBn 2`. -/
theorem runExB_eval_eq_autBn2 (w : List (Fin 2)) : runExB.eval w = (autBn 2).eval w := by
  have hi : forall p : Fin 4, runExB.init p = (autBn 2).init (permRunExToAutBn2 p) := fun p => by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hf : forall q : Fin 4, runExB.final q = (autBn 2).final (permRunExToAutBn2 q) := fun q => by
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> decide
  change finMax 4 NMax.negInf NMax.max (fun p =>
      finMax 4 NMax.negInf NMax.max (fun q =>
        NMax.add (runExB.init p) (NMax.add (runExB.evalMat w p q) (runExB.final q)))) =
    finMax 4 NMax.negInf NMax.max (fun p =>
      finMax 4 NMax.negInf NMax.max (fun q =>
        NMax.add ((autBn 2).init p) (NMax.add ((autBn 2).evalMat w p q) ((autBn 2).final q))))
  have hinner : forall p : Fin 4,
      finMax 4 NMax.negInf NMax.max (fun q =>
        NMax.add (runExB.init p) (NMax.add (runExB.evalMat w p q) (runExB.final q))) =
      finMax 4 NMax.negInf NMax.max (fun q =>
        NMax.add ((autBn 2).init (permRunExToAutBn2 p))
          (NMax.add ((autBn 2).evalMat w (permRunExToAutBn2 p) q) ((autBn 2).final q))) := fun p => by
    rw [maxN_fin4, maxN_fin4, hi p,
        hf (Fin.mk 0 (by omega)), hf (Fin.mk 1 (by omega)),
        hf (Fin.mk 2 (by omega)), hf (Fin.mk 3 (by omega)),
        runExB_evalMat_eq_autBn2 w p (Fin.mk 0 (by omega)),
        runExB_evalMat_eq_autBn2 w p (Fin.mk 1 (by omega)),
        runExB_evalMat_eq_autBn2 w p (Fin.mk 2 (by omega)),
        runExB_evalMat_eq_autBn2 w p (Fin.mk 3 (by omega))]
    exact nmax_max4_rot _ _ _ _
  rw [maxN_fin4 (fun p => finMax 4 NMax.negInf NMax.max (fun q =>
        NMax.add (runExB.init p) (NMax.add (runExB.evalMat w p q) (runExB.final q)))),
      maxN_fin4 (fun p => finMax 4 NMax.negInf NMax.max (fun q =>
        NMax.add ((autBn 2).init p) (NMax.add ((autBn 2).evalMat w p q) ((autBn 2).final q)))),
      hinner (Fin.mk 0 (by omega)), hinner (Fin.mk 1 (by omega)),
      hinner (Fin.mk 2 (by omega)), hinner (Fin.mk 3 (by omega))]
  exact nmax_max4_rot _ _ _ _

/-- Running Example Part 2 (non-big-O): `runExA` is not big-O of `runExB` (directly via
    `thm5_3_tractable_iff` and the height-2 tractable witness of `(autAn 2, autBn 2)`). -/
theorem runEx_not_bigO : Not (MaxPlusAutomaton.BigO runExA runExB) := by
  intro hbig
  have hbig2 : MaxPlusAutomaton.BigO (autAn 2) (autBn 2) := by
    cases hbig with | intro c hc =>
    refine Exists.intro c (And.intro hc.1 (fun w => ?_))
    have hw := hc.2 w
    rw [runExB_eval_eq_autBn2 w] at hw
    exact hw
  have h10 := thm10_6_height_hierarchy 2 (by omega)
  cases h10.2.2.1 with | intro s hs =>
  exact ((thm5_3_tractable_iff (autAn_isDeterministic 2) (autBn_isTotal 2)).2.mp hbig2)
    (Exists.intro (evalExpr (autAn 2) (autBn 2) s) hs.2)

/-- Running Example Part 2 (reverse big-O): `[[runExB]](w) <= [[runExA]](w)` for all `w`,
    so `runExB` is big-O of `runExA` with constant `c = 1`. -/
theorem runEx_reverse_bigO : MaxPlusAutomaton.BigO runExB runExA := by
  have hle : forall w : List (Fin 2), Nat.max (maxBlockA w) (countB w) <= w.length := by
    intro w
    have hcb : countB w <= w.length := by
      induction w with
      | nil => exact Nat.le_refl 0
      | cons a ws ih =>
        dsimp only [countB, List.length_cons]
        by_cases h1 : a.val = 1 <;> simp only [h1, ite_true, ite_false] <;> omega
    have hmb : maxBlockA w <= w.length := by
      have hl : forall u : List (Fin 2), leadRunA u <= u.length := by
        intro u; induction u with
        | nil => exact Nat.le_refl 0
        | cons a us ihu =>
          dsimp only [leadRunA, List.length_cons]
          by_cases h0 : a.val = 0
          . rw [ite_eq_left h0]; omega
          . rw [ite_eq_right h0]; omega
      clear hcb
      induction w with
      | nil => exact Nat.le_refl 0
      | cons a ws ih =>
        dsimp only [maxBlockA]
        exact Nat.max_le.mpr (And.intro (hl (a :: ws)) (Nat.le_trans ih (Nat.le_succ _)))
    exact Nat.max_le.mpr (And.intro hmb hcb)
  refine Exists.intro 1 (And.intro Nat.zero_lt_one (fun w => ?_))
  right
  refine Exists.intro (Nat.max (maxBlockA w) (countB w)) (Exists.intro w.length
    (And.intro (runExB_eval w) (And.intro (runExA_eval w) ?_)))
  have h := hle w; omega

/-- Running Example Part 2 (quadratic domination vs affine domination): `runExA` is quadratically
    dominated by `runExB` via `[[runExA]](w) <= ([[runExB]](w) + 2) * [[runExB]](w)` for every `w`,
    proving domination and big-O diverge for max-plus automata (unlike min-plus automata). -/
theorem runEx_quad_dominated (w : List (Fin 2)) :
    exists na nb : Nat,
      runExA.eval w = NMax.fin na /\
      runExB.eval w = NMax.fin nb /\
      na <= (nb + 2) * nb := by
  have hinv : forall u : List (Fin 2), u.length <= leadRunA u + countB u * (maxBlockA u + 1) := by
    intro u; induction u with
    | nil => exact Nat.le_refl 0
    | cons a us ih =>
      have ha : a.val = 0 \/ a.val = 1 := by have := a.isLt; omega
      cases ha with
      | inl ha0 =>
        have hcb : countB (a :: us) = countB us := by
          dsimp only [countB]; rw [ite_eq_right (by omega), Nat.zero_add]
        have hld : leadRunA (a :: us) = 1 + leadRunA us := by
          dsimp only [leadRunA]; rw [ite_eq_left ha0]
        have hmb : maxBlockA us <= maxBlockA (a :: us) := by
          dsimp only [maxBlockA]; exact Nat.le_max_right _ _
        have hmul : countB us * (maxBlockA us + 1) <= countB us * (maxBlockA (a :: us) + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ hmb)
        rw [hcb, hld, List.length_cons]; omega
      | inr ha1 =>
        have hcb : countB (a :: us) = countB us + 1 := by
          dsimp only [countB]; rw [ite_eq_left ha1, Nat.add_comm]
        have hld : leadRunA (a :: us) = 0 := by
          dsimp only [leadRunA]; rw [ite_eq_right (by omega)]
        have hmb : maxBlockA (a :: us) = maxBlockA us := by
          dsimp only [maxBlockA]; rw [hld]; exact Nat.zero_max _
        have hlu : leadRunA us <= maxBlockA us := by
          cases us with
          | nil => exact Nat.le_refl 0
          | cons _ _ => dsimp only [maxBlockA]; exact Nat.le_max_left _ _
        rw [hcb, hld, hmb, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  let nb := Nat.max (maxBlockA w) (countB w)
  refine Exists.intro w.length (Exists.intro nb (And.intro (runExA_eval w) (And.intro (runExB_eval w) ?_)))
  have h1 := hinv w
  have hlu : leadRunA w <= maxBlockA w := by
    cases w with
    | nil => exact Nat.le_refl 0
    | cons _ _ => dsimp only [maxBlockA]; exact Nat.le_max_left _ _
  have hm1 : maxBlockA w <= nb := Nat.le_max_left _ _
  have hm2 : countB w <= nb := Nat.le_max_right _ _
  have hmul : countB w * (maxBlockA w + 1) <= nb * (nb + 1) :=
    Nat.mul_le_mul hm2 (Nat.succ_le_succ hm1)
  have hring : nb + nb * (nb + 1) = (nb + 2) * nb := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.two_mul]; omega
  omega

/-- Concrete counterexample `w = [a, b, a]` showing that the paper's stated bound
    `[[A]](w) <= ([[B]](w) + 1) * [[B]](w)` misses the trailing `a`-block (`3 > (1 + 1) * 1`),
    whereas `(nb + 2) * nb` is tight (`3 = (1 + 2) * 1`). -/
theorem runEx_paper_bound_erratum :
    let w : List (Fin 2) := [runExLetterA, runExLetterB, runExLetterA]
    runExA.eval w = NMax.fin 3 /\ runExB.eval w = NMax.fin 1 /\
    Not (3 <= (1 + 1) * 1) /\ 3 <= (1 + 2) * 1 := by
  refine And.intro ?_ (And.intro ?_ (And.intro (by omega) (by omega)))
  . rw [runExA_eval]; rfl
  . rw [runExB_eval]; decide


private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl




/-! ## Section 2: Transition Matrix Emission and `PSPACE`-Completeness -/

private theorem encodeFinList_const (k : Nat) (pat : List Bool) :
    encodeFinList k (fun _ => pat) = repBits k pat := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [encodeFinList, repBits]; rw [ih]

private def matBudget (M : DetTM) (S : Nat) : Nat :=
  let Ap1 := cfgAlpha M.numStates M.alphaSize + 1
  (20 + 2 * stepConst M + S * (Ap1 + 4)) * (rowBudget M S + 8 * S + 30) + 100 * S + 100

private theorem runs5_emitDelimRows {M : DetTM} {Smax S : Nat} {x out : List Bool}
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (a : Fin (cfgAlpha M.numStates M.alphaSize + 2))
    (ha : Not (a.val < cfgAlpha M.numStates M.alphaSize + 1)) :
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let rows := encodeFinList (histNFASize M S) (fun r =>
      encodeNMaxVec (histNFASize M S + 1 + 1)
        (B.trans a (Fin.mk (2 + r.val) (by have := r.isLt; omega))))
    out.length + rows.length < Smax ->
    Runs5 (emitDelimRows M) Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ rows))
      (matBudget M S) := by
  intro B rows hout
  let A := cfgAlpha M.numStates M.alphaSize
  let Ap1 := A + 1
  let C := stepConst M
  have hC := stepConst_ge M
  have hEnt := hardAutB_entries M hS2 x
  have hSlt0 : S < Smax := by omega
  let row1 : List Bool := encodeNMaxVec (histNFASize M S + 1 + 1)
    (fun q => if q.val = 1 then .fin 1 else .negInf)
  let rowN : List Bool := encodeNMaxVec (histNFASize M S + 1 + 1) (fun _ => .negInf)
  have hRowEq : forall (r : Nat) (hr : r < histNFASize M S),
      encodeNMaxVec (histNFASize M S + 1 + 1) (B.trans a (Fin.mk (2 + r) (by omega))) =
        if (r < 4 + S /\ Not (r = 1)) \/ r = 6 + S \/ r = 7 + 2 * S \/ r = 10 + 2 * S
        then row1 else rowN := fun r hr => by
    have hfin : (invalidHistNFA M S hS2 x).final (Fin.mk r hr) =
        decide ((r < 4 + S /\ Not (r = 1)) \/ r = 6 + S \/ r = 7 + 2 * S \/ r = 10 + 2 * S) := by
      rw [invalidHistNFA_final_eval]; dsimp only [Fin.val_mk]
      by_cases h1 : r < 4 + S
      . rw [ite_eq_left h1]
        by_cases hr1 : r = 1
        . rw [decide_eq_false (by omega), decide_eq_false (by omega)]
        . rw [decide_eq_true (by omega), decide_eq_true (by omega)]
      . rw [ite_eq_right h1]
        by_cases h2 : r < 7 + 2 * S
        . rw [ite_eq_left h2]
          by_cases h6 : r = 6 + S
          . rw [decide_eq_true h6, decide_eq_true (by omega)]
          . rw [decide_eq_false h6, decide_eq_false (by omega)]
        . rw [ite_eq_right h2]
          by_cases h3 : r < 9 + 2 * S
          . rw [ite_eq_left h3]
            by_cases h7 : r = 7 + 2 * S
            . rw [decide_eq_true h7, decide_eq_true (by omega)]
            . rw [decide_eq_false h7, decide_eq_false (by omega)]
          . rw [ite_eq_right h3]
            by_cases h10 : r = 10 + 2 * S
            . rw [decide_eq_true h10, decide_eq_true (by omega)]
            . rw [decide_eq_false h10, decide_eq_false (by omega)]
    by_cases hp : (r < 4 + S /\ Not (r = 1)) \/ r = 6 + S \/ r = 7 + 2 * S \/ r = 10 + 2 * S
    . rw [ite_eq_left hp]; dsimp only [row1, encodeNMaxVec]
      exact encodeFinList_congr rfl _ _ (fun q hq => by
        rw [hEnt.2.2]; dsimp only [Fin.val_mk]
        rw [dite_right (by omega), dite_right (by omega), dite_right ha]
        have hfeq : (Fin.mk (2 + r - 2) (by omega) : Fin (histNFASize M S)) = Fin.mk r hr :=
          Fin.ext (by dsimp only [Fin.val_mk]; omega)
        rw [hfeq, hfin, decide_eq_true hp]; rfl)
    . rw [ite_eq_right hp]; dsimp only [rowN, encodeNMaxVec]
      exact encodeFinList_congr rfl _ _ (fun q hq => by
        rw [hEnt.2.2]; dsimp only [Fin.val_mk]
        rw [dite_right (by omega), dite_right (by omega), dite_right ha]
        have hfeq : (Fin.mk (2 + r - 2) (by omega) : Fin (histNFASize M S)) = Fin.mk r hr :=
          Fin.ext (by dsimp only [Fin.val_mk]; omega)
        rw [hfeq, hfin, decide_eq_false hp]
        by_cases hq1 : q = 1
        . rw [ite_eq_left hq1]; rfl
        . rw [ite_eq_right hq1])
  let b5 := encodeFinList S (fun _ => row1)
  let b9 := encodeFinList S (fun _ => rowN)
  let b14 := repBits (C - 2) rowN
  let b15 := encodeFinList S (fun _ => repBits Ap1 rowN)
  have hRowsEq : rows =
      row1 ++ rowN ++ row1 ++ row1 ++ b5 ++ rowN ++ rowN ++ row1 ++ b9 ++
      row1 ++ rowN ++ rowN ++ row1 ++ b14 ++ b15 := by
    dsimp only [rows]
    have h4 : histNFASize M S = ((4 + S) + (3 + S)) + (2 + (C + S * Ap1)) := rfl
    rw [encodeFinList_congr h4 _
      (fun r => encodeNMaxVec (histNFASize M S + 1 + 1) (B.trans a (Fin.mk (2 + r.val) (by omega))))
      (fun _ _ => rfl)]
    rw [encodeFinList_add ((4 + S) + (3 + S)) (2 + (C + S * Ap1)),
        encodeFinList_add (4 + S) (3 + S),
        encodeFinList_add 2 (C + S * Ap1)]
    have hC1 : encodeFinList (4 + S) (fun i =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + i.val) (by omega)))) =
        row1 ++ rowN ++ row1 ++ row1 ++ b5 := by
      rw [encodeFinList_add 4 S]
      have hhd : encodeFinList 4 (fun i =>
          encodeNMaxVec _ (B.trans a (Fin.mk (2 + i.val) (by omega)))) =
          row1 ++ rowN ++ row1 ++ row1 := by
        dsimp only [encodeFinList]; rw [List.append_nil]
        simp only [Fin.val_zero, Fin.val_succ, List.append_assoc]
        rw [hRowEq _ (by omega), hRowEq _ (by omega), hRowEq _ (by omega), hRowEq _ (by omega),
            ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), ite_eq_left (by omega)]
      have htl : encodeFinList S (fun j =>
          encodeNMaxVec _ (B.trans a (Fin.mk (2 + (4 + j.val)) (by omega)))) = b5 :=
        encodeFinList_congr rfl _ _ (fun j hj => by
          rw [hRowEq _ (by omega)]; exact ite_eq_left (by omega))
      rw [hhd, htl]
    have hC2 : encodeFinList (3 + S) (fun i =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + ((4 + S) + i.val)) (by omega)))) =
        rowN ++ rowN ++ row1 ++ b9 := by
      rw [encodeFinList_add 3 S]
      have hhd : encodeFinList 3 (fun i =>
          encodeNMaxVec _ (B.trans a (Fin.mk (2 + ((4 + S) + i.val)) (by omega)))) =
          rowN ++ rowN ++ row1 := by
        dsimp only [encodeFinList]; rw [List.append_nil]
        simp only [Fin.val_zero, Fin.val_succ, List.append_assoc]
        rw [hRowEq _ (by omega), hRowEq _ (by omega), hRowEq _ (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have htl : encodeFinList S (fun j =>
          encodeNMaxVec _ (B.trans a (Fin.mk (2 + ((4 + S) + (3 + j.val))) (by omega)))) = b9 :=
        encodeFinList_congr rfl _ _ (fun j hj => by
          rw [hRowEq _ (by omega)]; exact ite_eq_right (by omega))
      rw [hhd, htl]
    have hC3 : encodeFinList 2 (fun i =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + i.val)) (by omega)))) =
        row1 ++ rowN := by
      dsimp only [encodeFinList]; rw [List.append_nil]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [hRowEq _ (by omega), hRowEq _ (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega)]
    have hC4 : encodeFinList (C + S * Ap1) (fun i =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + (2 + i.val))) (by omega)))) =
        rowN ++ row1 ++ b14 ++ b15 := by
      rw [encodeFinList_add C (S * Ap1)]
      have hCsplit : C = 2 + (C - 2) := by omega
      have hP1 : encodeFinList C (fun i =>
          encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + (2 + i.val))) (by omega)))) =
          rowN ++ row1 ++ b14 := by
        rw [encodeFinList_congr hCsplit _ (fun i =>
          encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + (2 + i.val))) (by omega))))
          (fun _ _ => rfl), encodeFinList_add 2 (C - 2)]
        have hhd : encodeFinList 2 (fun i =>
            encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + (2 + i.val))) (by omega)))) =
            rowN ++ row1 := by
          dsimp only [encodeFinList]; rw [List.append_nil]
          simp only [Fin.val_zero, Fin.val_succ]
          rw [hRowEq _ (by omega), hRowEq _ (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
        have htl : encodeFinList (C - 2) (fun j =>
            encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + (2 + (2 + j.val)))) (by omega)))) =
            b14 := by
          dsimp only [b14]; rw [<- encodeFinList_const]
          exact encodeFinList_congr rfl _ _ (fun j hj => by
            rw [hRowEq _ (by omega)]; exact ite_eq_right (by omega))
        rw [hhd, htl]
      have hP2 : encodeFinList (S * Ap1) (fun i =>
          encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + (2 + (C + i.val)))) (by omega)))) =
          b15 := by
        rw [encodeFinList_mul]
        exact encodeFinList_congr rfl _ _ (fun j hj => by
          rw [<- encodeFinList_const]
          exact encodeFinList_congr rfl _ _ (fun e he => by
            have hm : (j + 1) * Ap1 <= S * Ap1 := Nat.mul_le_mul_right Ap1 (by omega)
            rw [Nat.succ_mul] at hm
            rw [hRowEq _ (by dsimp only [histNFASize, C, Ap1, A, Fin.val_mk] at hm |-; omega)]
            exact ite_eq_right (by dsimp only [C, Fin.val_mk]; omega)))
      rw [hP1, hP2]
    rw [hC1, hC2, hC3, hC4]; simp only [List.append_assoc]
  rw [hRowsEq] at hout |-
  have hPfxLen : forall (u v : List Bool), (u ++ v).length < Smax -> u.length < Smax :=
    fun u v h => by rw [List.length_append] at h; omega
  have hL15 : (out ++ row1 ++ rowN ++ row1 ++ row1 ++ b5 ++ rowN ++ rowN ++ row1 ++ b9 ++
      row1 ++ rowN ++ rowN ++ row1 ++ b14 ++ b15).length < Smax := by
    simp only [List.length_append] at hout |-; omega
  have hL14 := hPfxLen _ b15 hL15; have hL13 := hPfxLen _ b14 hL14
  have hL12 := hPfxLen _ row1 hL13; have hL11 := hPfxLen _ rowN hL12
  have hL10 := hPfxLen _ rowN hL11; have hL9 := hPfxLen _ row1 hL10
  have hL8 := hPfxLen _ b9 hL9; have hL7 := hPfxLen _ row1 hL8
  have hL6 := hPfxLen _ rowN hL7; have hL5 := hPfxLen _ rowN hL6
  have hL4 := hPfxLen _ b5 hL5; have hL3 := hPfxLen _ row1 hL4
  have hL2 := hPfxLen _ row1 hL3; have hL1 := hPfxLen _ rowN hL2
  have hR1 : forall (j rem : Nat) (acc : List Bool), j <= S -> rem <= S ->
      (acc ++ row1).length < Smax ->
      Runs5 (emitRowAtConst M 1 (.fin 1)) Smax (mkSt5 x 0 S j rem acc)
        (mkSt5 x 0 S j rem (acc ++ row1)) (rowBudget M S) := fun j rem acc hj hrem ha => by
    rw [List.length_append] at ha
    exact runs5_emitRowAtConst 1 (.fin 1) rfl (by omega) (by omega) (by omega) hx hSlt0 hj hrem
      _ (fun _ => rfl) ha
  have hRN : forall (j rem : Nat) (acc : List Bool), j <= S -> rem <= S ->
      (acc ++ rowN).length < Smax ->
      Runs5 (emitRowNegInf M) Smax (mkSt5 x 0 S j rem acc)
        (mkSt5 x 0 S j rem (acc ++ rowN)) (rowBudget M S) := fun j rem acc hj hrem ha => by
    rw [List.length_append] at ha
    exact runs5_emitRowNegInf (by omega) (by omega) hx hSlt0 hj hrem _ (fun _ => rfl) ha
  have h1 := hR1 0 0 out (by omega) (by omega) hL1
  have h2 := hRN 0 0 _ (by omega) (by omega) hL2
  have h3 := hR1 0 0 _ (by omega) (by omega) hL3
  have h4 := hR1 0 0 _ (by omega) (by omega) hL4
  have h5 := runs5_loopOverS5 (Smax := Smax) (S := S) (B := rowBudget M S) false
    (emitRowAtConst M 1 (.fin 1)) (fun _ => row1) hS2 hSlt hx
    (by rw [<- List.length_append]; exact hL5)
    (fun j acc ha => hR1 j.val (S - 1 - j.val) acc (by have := j.isLt; omega) (by omega)
      (by rw [List.length_append]; exact ha))
  have h6 := hRN 0 0 _ (by omega) (by omega) hL6
  have h7 := hRN 0 0 _ (by omega) (by omega) hL7
  have h8 := hR1 0 0 _ (by omega) (by omega) hL8
  have h9 := runs5_loopOverS5 (Smax := Smax) (S := S) (B := rowBudget M S) false
    (emitRowNegInf M) (fun _ => rowN) hS2 hSlt hx
    (by rw [<- List.length_append]; exact hL9)
    (fun j acc ha => hRN j.val (S - 1 - j.val) acc (by have := j.isLt; omega) (by omega)
      (by rw [List.length_append]; exact ha))
  have h10 := hR1 0 0 _ (by omega) (by omega) hL10
  have h11 := hRN 0 0 _ (by omega) (by omega) hL11
  have h12 := hRN 0 0 _ (by omega) (by omega) hL12
  have h13 := hR1 0 0 _ (by omega) (by omega) hL13
  have h14 := runs5_seqRep5_emit (Smax := Smax) (B := rowBudget M S) hx (by omega) (by omega)
    (by omega) (by omega) (emitRowNegInf M) rowN
    (fun acc ha => hRN 0 0 acc (by omega) (by omega) (by rw [List.length_append]; exact ha))
    (C - 2) _ (by have := hL14; dsimp only [b14] at this; rw [List.length_append, repBits_len] at this; exact this)
  have h15 := runs5_loopOverS5 (Smax := Smax) (S := S) (B := Ap1 * rowBudget M S) false
    (seqRep5 Ap1 (emitRowNegInf M)) (fun _ => repBits Ap1 rowN) hS2 hSlt hx
    (by rw [<- List.length_append]; exact hL15)
    (fun j acc ha => runs5_seqRep5_emit (Smax := Smax) (B := rowBudget M S) hx (by omega)
      (by omega) (by have := j.isLt; omega) (by omega) (emitRowNegInf M) rowN
      (fun a2 ha2 => hRN j.val (S - 1 - j.val) a2 (by have := j.isLt; omega) (by omega)
        (by rw [List.length_append]; exact ha2))
      Ap1 acc (by rw [repBits_len] at ha; exact ha))
  have hspE : (mkSt5 x 0 S 0 0 (out ++ row1 ++ rowN ++ row1 ++ row1 ++ b5 ++ rowN ++ rowN ++
      row1 ++ b9 ++ row1 ++ rowN ++ rowN ++ row1 ++ b14 ++ b15)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hL15
  have hAll := runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_seq h4 (runs5_seq h5
    (runs5_seq h6 (runs5_seq h7 (runs5_seq h8 (runs5_seq h9 (runs5_seq h10 (runs5_seq h11
      (runs5_seq h12 (runs5_seq h13 (runs5_seq h14 (runs5_seq h15 (runs5_nil hspE)))))))))))))))
  have hcat : out ++ row1 ++ rowN ++ row1 ++ row1 ++ b5 ++ rowN ++ rowN ++ row1 ++ b9 ++
      row1 ++ rowN ++ rowN ++ row1 ++ b14 ++ b15 =
      out ++ (row1 ++ rowN ++ row1 ++ row1 ++ b5 ++ rowN ++ rowN ++ row1 ++ b9 ++
      row1 ++ rowN ++ rowN ++ row1 ++ b14 ++ b15) := by simp only [List.append_assoc]
  rw [hcat] at hAll
  refine runs5_mono ?_ hAll
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hAll hspE hcat
    hL1 hL2 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15 hRowsEq hout hR1 hRN hRowEq
  dsimp only [matBudget]
  let R := rowBudget M S
  let W := R + 8 * S + 30
  have hM1 : (11 + (C - 2)) * R <= (20 + 2 * C) * W :=
    Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
  have hM2 : S * (R + 8 * S + 18) <= S * W := Nat.mul_le_mul_left S (by dsimp only [W]; omega)
  have hM3 : S * (Ap1 * R + 8 * S + 18) <= S * (Ap1 + 1) * W := by
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left S ?_
    have h1' : Ap1 * R + 8 * S + 18 <= Ap1 * W + W := by
      have := Nat.mul_le_mul_left Ap1 (by dsimp only [W]; omega : R <= W)
      dsimp only [W] at this |-; omega
    have h2' : (Ap1 + 1) * W = Ap1 * W + W := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hExp : (20 + 2 * C + S * (Ap1 + 4)) * W =
      (20 + 2 * C) * W + S * (Ap1 + 1) * W + S * W + S * W + S * W := by
    have h3 : S * (Ap1 + 4) = S * (Ap1 + 1) + S + S + S := by
      have h4 : Ap1 + 4 = (Ap1 + 1) + 3 := by omega
      rw [h4, Nat.mul_add]; omega
    rw [Nat.add_mul, h3, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  have hLinR : R + (R + (R + (R + (R + (R + (R + (R + (R + (R + (R + (C - 2) * R)))))))))) =
      (11 + (C - 2)) * R := by rw [Nat.add_mul]; omega
  dsimp only [A, Ap1, C, R, W] at hM1 hM2 hM3 hExp hLinR |-; omega

private theorem ite_bool_eq_of_eq {a : Type} {b1 b2 : Bool} {x y z : a}
    (h : b1 = b2) (hz : (if b2 = true then x else y) = z) :
    (if b1 = true then x else y) = z := by
  subst h; exact hz

private theorem decide_eq_congr {a : Type} [DecidableEq a] {x y1 y2 : a} (h : y1 = y2) :
    decide (x = y1) = decide (x = y2) := by
  subst h; rfl

private theorem ite_nat_eq_congr {a : Type} {x y1 y2 : Nat} {t f : a} (h : y1 = y2) :
    (if x = y1 then t else f) = (if x = y2 then t else f) := by
  subst h; rfl

private theorem hardAutB_trans_comp (M : DetTM) {S : Nat} (hS2 : 2 <= S) (x : List Bool)
    (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let a : Fin (cfgAlpha M.numStates M.alphaSize + 2) := Fin.mk a'.val (by have := a'.isLt; omega)
    (forall (p : Fin (4 + S)) (q : Fin (histNFASize M S + 1 + 1)),
      B.trans a (Fin.mk (2 + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)) q =
        if h : 2 <= q.val /\ q.val < 6 + S then
          if (badShapeNFA M S hS2).trans a' p (Fin.mk (q.val - 2) (by omega))
          then .fin 1 else .negInf
        else .negInf) /\
    (forall (p : Fin (3 + S)) (q : Fin (histNFASize M S + 1 + 1)),
      B.trans a (Fin.mk (6 + S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)) q =
        if h : 6 + S <= q.val /\ q.val < 9 + 2 * S then
          if (badInitNFA M S x).trans a' p (Fin.mk (q.val - (6 + S)) (by omega))
          then .fin 1 else .negInf
        else .negInf) /\
    (forall (p : Fin 2) (q : Fin (histNFASize M S + 1 + 1)),
      B.trans a (Fin.mk (9 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)) q =
        if h : 9 + 2 * S <= q.val /\ q.val < 11 + 2 * S then
          if (noAccNFA M).trans a' p (Fin.mk (q.val - (9 + 2 * S)) (by omega))
          then .fin 1 else .negInf
        else .negInf) /\
    (forall (p : Fin (stepConst M + S * (cfgAlpha M.numStates M.alphaSize + 1)))
        (q : Fin (histNFASize M S + 1 + 1)),
      B.trans a (Fin.mk (11 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)) q =
        if h : 11 + 2 * S <= q.val then
          if (badStepNFA M S).trans a' p
            (Fin.mk (q.val - (11 + 2 * S)) (by have := q.isLt; dsimp only [histNFASize] at *; omega))
          then .fin 1 else .negInf
        else .negInf) := by
  intro B a
  have hEnt := hardAutB_entries M hS2 x
  have haLt : a.val < cfgAlpha M.numStates M.alphaSize + 1 := a'.isLt
  have haEq : (Fin.mk a.val haLt : Fin (cfgAlpha M.numStates M.alphaSize + 1)) = a' := Fin.ext rfl
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro p q; rw [hEnt.2.2]; dsimp only [Fin.val_mk]
    rw [dite_right (by omega), dite_right (by omega), dite_left haLt, haEq]
    by_cases hq2 : 2 <= q.val
    . rw [dite_left hq2]
      by_cases hqL : q.val - 2 < (4 + S) + (3 + S)
      . by_cases hq1 : q.val - 2 < 4 + S
        . rw [dite_left (by omega : 2 <= q.val /\ q.val < 6 + S)]
          refine ite_bool_eq_of_eq ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_left (by have := p.isLt; omega), dite_left hqL,
              dite_left (by have := p.isLt; omega), dite_left hq1]
          have hpEq : (Fin.mk (2 + p.val - 2) (by have := p.isLt; omega) : Fin (4 + S)) = p :=
            Fin.ext (by dsimp only [Fin.val_mk]; omega)
          rw [hpEq]
        . rw [dite_right (by omega : Not (2 <= q.val /\ q.val < 6 + S))]
          refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_left (by have := p.isLt; omega), dite_left hqL,
              dite_left (by have := p.isLt; omega), dite_right hq1]
      . rw [dite_right (by omega : Not (2 <= q.val /\ q.val < 6 + S))]
        refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
        dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
        rw [dite_left (by have := p.isLt; omega), dite_right hqL]
    . rw [dite_right hq2, dite_right (by omega : Not (2 <= q.val /\ q.val < 6 + S))]
  . intro p q; rw [hEnt.2.2]; dsimp only [Fin.val_mk]
    rw [dite_right (by omega), dite_right (by omega), dite_left haLt, haEq]
    by_cases hq2 : 2 <= q.val
    . rw [dite_left hq2]
      by_cases hqL : q.val - 2 < (4 + S) + (3 + S)
      . by_cases hq1 : q.val - 2 < 4 + S
        . rw [dite_right (by omega : Not (6 + S <= q.val /\ q.val < 9 + 2 * S))]
          refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_left (by have := p.isLt; omega), dite_left hqL,
              dite_right (by omega), dite_left hq1]
        . rw [dite_left (by omega : 6 + S <= q.val /\ q.val < 9 + 2 * S)]
          refine ite_bool_eq_of_eq ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_left (by have := p.isLt; omega), dite_left hqL,
              dite_right (by omega), dite_right hq1]
          have hpEq : (Fin.mk (6 + S + p.val - 2 - (4 + S)) (by have := p.isLt; omega) : Fin (3 + S)) = p :=
            Fin.ext (by dsimp only [Fin.val_mk]; omega)
          have hqEq : (Fin.mk (q.val - 2 - (4 + S)) (by omega) : Fin (3 + S)) =
              Fin.mk (q.val - (6 + S)) (by omega) := Fin.ext (by dsimp only [Fin.val_mk]; omega)
          rw [hpEq, hqEq]
      . rw [dite_right (by omega : Not (6 + S <= q.val /\ q.val < 9 + 2 * S))]
        refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
        dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
        rw [dite_left (by have := p.isLt; omega), dite_right hqL]
    . rw [dite_right hq2, dite_right (by omega : Not (6 + S <= q.val /\ q.val < 9 + 2 * S))]
  . intro p q; rw [hEnt.2.2]; dsimp only [Fin.val_mk]
    rw [dite_right (by omega), dite_right (by omega), dite_left haLt, haEq]
    by_cases hq2 : 2 <= q.val
    . rw [dite_left hq2]
      by_cases hqL : q.val - 2 < (4 + S) + (3 + S)
      . rw [dite_right (by omega : Not (9 + 2 * S <= q.val /\ q.val < 11 + 2 * S))]
        refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
        dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
        rw [dite_right (by omega), dite_left hqL]
      . by_cases hq1 : q.val - 2 - ((4 + S) + (3 + S)) < 2
        . rw [dite_left (by omega : 9 + 2 * S <= q.val /\ q.val < 11 + 2 * S)]
          refine ite_bool_eq_of_eq ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_right (by omega), dite_right hqL,
              dite_left (by have := p.isLt; omega), dite_left hq1]
          have hpEq : (Fin.mk (9 + 2 * S + p.val - 2 - ((4 + S) + (3 + S))) (by have := p.isLt; omega) : Fin 2) = p :=
            Fin.ext (by dsimp only [Fin.val_mk]; omega)
          have hqEq : (Fin.mk (q.val - 2 - ((4 + S) + (3 + S))) (by omega) : Fin 2) =
              Fin.mk (q.val - (9 + 2 * S)) (by omega) := Fin.ext (by dsimp only [Fin.val_mk]; omega)
          rw [hpEq, hqEq]
        . rw [dite_right (by omega : Not (9 + 2 * S <= q.val /\ q.val < 11 + 2 * S))]
          refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_right (by omega), dite_right hqL,
              dite_left (by have := p.isLt; omega), dite_right hq1]
    . rw [dite_right hq2, dite_right (by omega : Not (9 + 2 * S <= q.val /\ q.val < 11 + 2 * S))]
  . intro p q; rw [hEnt.2.2]; dsimp only [Fin.val_mk]
    rw [dite_right (by omega), dite_right (by omega), dite_left haLt, haEq]
    by_cases hq2 : 2 <= q.val
    . rw [dite_left hq2]
      by_cases hqL : q.val - 2 < (4 + S) + (3 + S)
      . rw [dite_right (by omega : Not (11 + 2 * S <= q.val))]
        refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
        dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
        rw [dite_right (by omega), dite_left hqL]
      . by_cases hq1 : q.val - 2 - ((4 + S) + (3 + S)) < 2
        . rw [dite_right (by omega : Not (11 + 2 * S <= q.val))]
          refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_right (by omega), dite_right hqL, dite_right (by omega), dite_left hq1]
        . rw [dite_left (by omega : 11 + 2 * S <= q.val)]
          refine ite_bool_eq_of_eq ?_ rfl
          dsimp only [invalidHistNFA, NFA.union, Fin.val_mk]
          rw [dite_right (by omega), dite_right hqL, dite_right (by omega), dite_right hq1]
          have hpEq : (Fin.mk (11 + 2 * S + p.val - 2 - ((4 + S) + (3 + S)) - 2)
              (by have := p.isLt; omega) : Fin (stepConst M + S * (cfgAlpha M.numStates M.alphaSize + 1))) = p :=
            Fin.ext (by dsimp only [Fin.val_mk]; omega)
          have hqEq : (Fin.mk (q.val - 2 - ((4 + S) + (3 + S)) - 2)
              (by have := q.isLt; dsimp only [histNFASize] at *; omega) :
              Fin (stepConst M + S * (cfgAlpha M.numStates M.alphaSize + 1))) =
              Fin.mk (q.val - (11 + 2 * S))
                (by have := q.isLt; dsimp only [histNFASize] at *; omega) :=
            Fin.ext (by dsimp only [Fin.val_mk]; omega)
          rw [hpEq, hqEq]
    . rw [dite_right hq2, dite_right (by omega : Not (11 + 2 * S <= q.val))]

private theorem runs5_emitBadShapeRows {M : DetTM} {Smax S : Nat} {x out : List Bool}
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let a : Fin (cfgAlpha M.numStates M.alphaSize + 2) := Fin.mk a'.val (by have := a'.isLt; omega)
    let rows := encodeFinList (4 + S) (fun p =>
      encodeNMaxVec (histNFASize M S + 1 + 1)
        (B.trans a (Fin.mk (2 + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega))))
    out.length + rows.length < Smax ->
    Runs5 (emitBadShapeRows M a') Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ rows))
      (4 * rowBudget M S + S * (rowBudget M S + 2 + 8 * S + 18) + 16 * S + 10) := by
  intro B a rows hout
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  have hC := stepConst_ge M
  have hComp := (hardAutB_trans_comp M hS2 x a').1
  have hSlt0 : S < Smax := by omega
  have hrow : forall (p : Fin (4 + S)) (col : Fin (4 + S)),
      (forall q : Fin (4 + S), (badShapeNFA M S hS2).trans a' p q = decide (q = col)) ->
      forall q : Fin (histNFASize M S + 1 + 1),
        B.trans a (Fin.mk (2 + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)) q =
          if q.val = 2 + col.val then .fin 1 else .negInf := fun p col htr q => by
    rw [hComp p q]
    by_cases hq : 2 <= q.val /\ q.val < 6 + S
    . rw [dite_left hq, htr]
      by_cases heq : q.val = 2 + col.val
      . rw [ite_eq_left heq, decide_eq_true (Fin.ext (by dsimp only [Fin.val_mk]; omega))]; rfl
      . rw [ite_eq_right heq, decide_eq_false (fun h =>
          heq (by have hv := congrArg Fin.val h; dsimp only [Fin.val_mk] at hv; omega))]; rfl
    . rw [dite_right hq, ite_eq_right (by have := col.isLt; omega)]
  let rOf (p : Fin (4 + S)) : List Bool :=
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (2 + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)))
  let b0 := rOf (Fin.mk 0 (by omega)); let b1 := rOf (Fin.mk 1 (by omega))
  let b2 := rOf (Fin.mk 2 (by omega)); let b3 := rOf (Fin.mk 3 (by omega))
  let bS := encodeFinList S (fun j => rOf (Fin.mk (4 + j.val) (by have := j.isLt; omega)))
  have hRowsEq : rows = b0 ++ b1 ++ b2 ++ b3 ++ bS := by
    dsimp only [rows]; rw [encodeFinList_add 4 S]
    have h4 : encodeFinList 4 (fun i => rOf (Fin.mk i.val (by omega))) = b0 ++ b1 ++ b2 ++ b3 := by
      dsimp only [encodeFinList]; rw [List.append_nil]; simp only [List.append_assoc]; rfl
    rw [h4]
  rw [hRowsEq] at hout |-
  have hPfxLen : forall (u v : List Bool), (u ++ v).length < Smax -> u.length < Smax :=
    fun u v h => by rw [List.length_append] at h; omega
  have hL5 : (out ++ b0 ++ b1 ++ b2 ++ b3 ++ bS).length < Smax := by
    simp only [List.length_append] at hout |-; omega
  have hL4 := hPfxLen _ bS hL5; have hL3 := hPfxLen _ b3 hL4
  have hL2 := hPfxLen _ b2 hL3; have hL1 := hPfxLen _ b1 hL2
  have hRunC : forall (col : Fin (4 + S)) (p : Fin (4 + S)) (j rem : Nat) (acc : List Bool),
      col.val <= 5 -> j <= S -> rem <= S -> (acc ++ rOf p).length < Smax ->
      (forall q, (badShapeNFA M S hS2).trans a' p q = decide (q = col)) ->
      Runs5 (emitRowAtConst M (2 + col.val) (.fin 1)) Smax (mkSt5 x 0 S j rem acc)
        (mkSt5 x 0 S j rem (acc ++ rOf p)) (rowBudget M S) :=
    fun col p j rem acc hcol hj hrem ha htr => by
      rw [List.length_append] at ha
      exact runs5_emitRowAtConst (2 + col.val) (.fin 1) rfl (by omega) (by omega) (by omega) hx
        hSlt0 hj hrem _ (hrow p col htr) ha
  have h0 : Runs5 (if a' = histHash M then emitRowAtConst M 6 (.fin 1) else emitRowAtConst M 4 (.fin 1))
      Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ b0)) (rowBudget M S) := by
    by_cases ha : a' = histHash M
    . rw [ite_eq_left ha]; exact hRunC (Fin.mk 4 (by omega)) (Fin.mk 0 (by omega)) 0 0 out
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) hL1 (fun q => by
          dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_left rfl, ite_eq_left ha])
    . rw [ite_eq_right ha]; exact hRunC (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega)) 0 0 out
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) hL1 (fun q => by
          dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_left rfl, ite_eq_right ha])
  have h1 : Runs5 (if a' = histHash M then emitRowAtConst M 4 (.fin 1) else emitRowAtConst M 7 (.fin 1))
      Smax (mkSt5 x 0 S 0 0 (out ++ b0)) (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1)) (rowBudget M S) := by
    by_cases ha : a' = histHash M
    . rw [ite_eq_left ha]; exact hRunC (Fin.mk 2 (by omega)) (Fin.mk 1 (by omega)) 0 0 _
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) hL2 (fun q => by
          dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left ha])
    . rw [ite_eq_right ha]; exact hRunC (Fin.mk 5 (by omega)) (Fin.mk 1 (by omega)) 0 0 _
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) hL2 (fun q => by
          dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right ha])
  have h2 : Runs5 (emitRowAtConst M 4 (.fin 1)) Smax
      (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1)) (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2)) (rowBudget M S) :=
    hRunC (Fin.mk 2 (by omega)) (Fin.mk 2 (by omega)) 0 0 _
      (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) hL3
      (fun q => by
        dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
  have h3 : Runs5 (if a' = histHash M then emitRowAtConst M 3 (.fin 1) else emitRowAtConst M 4 (.fin 1))
      Smax (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2)) (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2 ++ b3))
      (rowBudget M S) := by
    by_cases ha : a' = histHash M
    . rw [ite_eq_left ha]; exact hRunC (Fin.mk 1 (by omega)) (Fin.mk 3 (by omega)) 0 0 _
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) hL4 (fun q => by
          dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left ha])
    . rw [ite_eq_right ha]; exact hRunC (Fin.mk 2 (by omega)) (Fin.mk 3 (by omega)) 0 0 _
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) hL4 (fun q => by
          dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right ha])
  have h4 : Runs5 (if a' = histHash M then loopOverS5 false (emitRowAtConst M 4 (.fin 1))
      else loopOverS5 false (ifSymEq5 tTmp5 0 (emitRowAtConst M 5 (.fin 1))
        (emitOneHot 7 0 0 1 0 0 (.fin 1) (4 + C) (A + 2) 0 0 0 1))) Smax
      (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2 ++ b3))
      (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2 ++ b3 ++ bS))
      (S * (rowBudget M S + 2 + 8 * S + 18) + 16 * S + 10) := by
    by_cases ha : a' = histHash M
    . rw [ite_eq_left ha]
      have hl := runs5_loopOverS5 (Smax := Smax) (S := S) (B := rowBudget M S) false
        (emitRowAtConst M 4 (.fin 1)) (fun j => rOf (Fin.mk (4 + j.val) (by have := j.isLt; omega)))
        hS2 hSlt hx (by rw [<- List.length_append]; exact hL5)
        (fun j acc ha2 => hRunC (Fin.mk 2 (by omega)) (Fin.mk (4 + j.val) (by have := j.isLt; omega))
          j.val (S - 1 - j.val) acc (by dsimp only [Fin.val_mk]; omega) (by have := j.isLt; omega) (by omega)
          (by rw [List.length_append]; exact ha2) (fun q => by
            dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left ha]))
      refine runs5_mono ?_ hl
      have := Nat.mul_le_mul_left S (by omega : rowBudget M S + 8 * S + 18 <= rowBudget M S + 2 + 8 * S + 18)
      omega
    . rw [ite_eq_right ha]
      refine runs5_loopOverS5 (Smax := Smax) (S := S) (B := rowBudget M S + 2) false _
        (fun j => rOf (Fin.mk (4 + j.val) (by have := j.isLt; omega)))
        hS2 hSlt hx (by rw [<- List.length_append]; exact hL5) (fun j acc ha2 => by
          have hjLt := j.isLt
          have hspA : (mkSt5 x 0 S j.val (S - 1 - j.val) acc).InSpace Smax :=
            mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by omega)
          have hspB : (mkSt5 x 0 S j.val (S - 1 - j.val)
              (acc ++ rOf (Fin.mk (4 + j.val) (by omega)))).InSpace Smax :=
            mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega)
              (by rw [List.length_append]; exact ha2)
          have hrd : (((mkSt5 x 0 S j.val (S - 1 - j.val) acc).read tTmp5).val = 0) <->
              S - 1 - j.val = 0 := by
            change (unaryTape (S - 1 - j.val) 0).val = 0 <-> S - 1 - j.val = 0
            by_cases hz : S - 1 - j.val = 0
            . rw [hz, unaryTape_ge (Nat.le_refl 0)]
            . rw [unaryTape_lt (by omega)]; dsimp only [Fin.val_mk]
              exact Iff.intro (fun h => by omega) (fun h => absurd h hz)
          have hbr := runs5_ifSymEq5 (t := tTmp5) (v := 0) (Smax := Smax)
            (TZ := rowBudget M S) (TP := rowBudget M S)
            (stZ := mkSt5 x 0 S j.val (S - 1 - j.val) (acc ++ rOf (Fin.mk (4 + j.val) (by omega))))
            (stP := mkSt5 x 0 S j.val (S - 1 - j.val) (acc ++ rOf (Fin.mk (4 + j.val) (by omega))))
            hspA
            (fun hz => And.intro (hRunC (Fin.mk 3 (by omega)) (Fin.mk (4 + j.val) (by omega))
              j.val (S - 1 - j.val) acc (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega)
              (by rw [List.length_append]; exact ha2) (fun q => by
                have hrem0 := hrd.mp hz
                dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right ha, dite_right (by omega)])) hspB)
            (fun hnz => by
              have hremP : Not (S - 1 - j.val = 0) := fun h => hnz (hrd.mpr h)
              have hltJ : 4 + j.val - 4 + 1 < S := by omega
              have hmul : (A + 3) * S = (A + 2) * S + S := by rw [Nat.succ_mul]
              exact runs5_emitOneHot 7 0 0 1 0 0 (4 + C) (A + 2) 0 0 0 1 (.fin 1) rfl
                (by omega) (Or.inl rfl) (Or.inl rfl) (by omega) hx hSlt0 (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) _
                (by rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
                    dsimp only [A, C] at hmul |-; omega)
                (fun q => by
                  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
                  have htr : forall s : Fin (4 + S),
                      (badShapeNFA M S hS2).trans a' (Fin.mk (4 + j.val) (by omega)) s =
                        decide (s = Fin.mk (4 + j.val + 1) (by omega)) := fun s => by
                    dsimp only [badShapeNFA, NFA.ofDFA]; refine decide_eq_congr ?_
                    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega), ite_eq_right ha, dite_left hltJ]
                  have h := hrow (Fin.mk (4 + j.val) (by omega)) (Fin.mk (4 + j.val + 1) (by omega)) htr q
                  dsimp only [Fin.val_mk] at h; rw [h]; exact ite_nat_eq_congr (by omega))
                ha2)
          have hiteEq : (if ((mkSt5 x 0 S j.val (S - 1 - j.val) acc).read tTmp5).val = 0 then
              mkSt5 x 0 S j.val (S - 1 - j.val) (acc ++ rOf (Fin.mk (4 + j.val) (by omega))) else
              mkSt5 x 0 S j.val (S - 1 - j.val) (acc ++ rOf (Fin.mk (4 + j.val) (by omega)))) =
              mkSt5 x 0 S j.val (S - 1 - j.val) (acc ++ rOf (Fin.mk (4 + j.val) (by omega))) := by
            by_cases hz : ((mkSt5 x 0 S j.val (S - 1 - j.val) acc).read tTmp5).val = 0
            . rw [ite_eq_left hz]
            . rw [ite_eq_right hz]
          rw [hiteEq, Nat.max_self] at hbr; exact hbr)
  have hspE : (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2 ++ b3 ++ bS)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hL5
  have hAll := runs5_seq h0 (runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_seq h4 (runs5_nil hspE)))))
  have hcat : out ++ b0 ++ b1 ++ b2 ++ b3 ++ bS = out ++ (b0 ++ b1 ++ b2 ++ b3 ++ bS) := by
    simp only [List.append_assoc]
  rw [hcat] at hAll; exact runs5_mono (by omega) hAll

private theorem runs5_emitBadInitRows {M : DetTM} {Smax S : Nat} {x out : List Bool}
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let a : Fin (cfgAlpha M.numStates M.alphaSize + 2) := Fin.mk a'.val (by have := a'.isLt; omega)
    let rows := encodeFinList (3 + S) (fun p =>
      encodeNMaxVec (histNFASize M S + 1 + 1)
        (B.trans a (Fin.mk (6 + S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega))))
    out.length + rows.length < Smax ->
    Runs5 (emitBadInitRows M a') Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ rows))
      (3 * rowBudget M S + S * (rowBudget M S + 8 + 8 * S + 18) + 16 * S + 10) := by
  intro B a rows hout
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  have hC := stepConst_ge M
  have hComp := (hardAutB_trans_comp M hS2 x a').2.1
  have hSlt0 : S < Smax := by omega
  have hrow : forall (p col : Fin (3 + S)),
      (forall q : Fin (3 + S), (badInitNFA M S x).trans a' p q = decide (q = col)) ->
      forall q : Fin (histNFASize M S + 1 + 1),
        B.trans a (Fin.mk (6 + S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)) q =
          if q.val = 6 + S + col.val then .fin 1 else .negInf := fun p col htr q => by
    rw [hComp p q]
    by_cases hq : 6 + S <= q.val /\ q.val < 9 + 2 * S
    . rw [dite_left hq, htr]
      by_cases heq : q.val = 6 + S + col.val
      . rw [ite_eq_left heq, decide_eq_true (Fin.ext (by dsimp only [Fin.val_mk]; omega))]; rfl
      . rw [ite_eq_right heq, decide_eq_false (fun h =>
          heq (by have hv := congrArg Fin.val h; dsimp only [Fin.val_mk] at hv; omega))]; rfl
    . rw [dite_right hq, ite_eq_right (by have := col.isLt; omega)]
  let rOf (p : Fin (3 + S)) : List Bool :=
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (6 + S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)))
  let b0 := rOf (Fin.mk 0 (by omega)); let b1 := rOf (Fin.mk 1 (by omega))
  let b2 := rOf (Fin.mk 2 (by omega))
  let bS := encodeFinList S (fun j => rOf (Fin.mk (3 + j.val) (by have := j.isLt; omega)))
  have hRowsEq : rows = b0 ++ b1 ++ b2 ++ bS := by
    dsimp only [rows]; rw [encodeFinList_add 3 S]
    have h3 : encodeFinList 3 (fun i => rOf (Fin.mk i.val (by omega))) = b0 ++ b1 ++ b2 := by
      dsimp only [encodeFinList]; rw [List.append_nil]; simp only [List.append_assoc]; rfl
    rw [h3]
  rw [hRowsEq] at hout |-
  have hPfxLen : forall (u v : List Bool), (u ++ v).length < Smax -> u.length < Smax :=
    fun u v h => by rw [List.length_append] at h; omega
  have hL4 : (out ++ b0 ++ b1 ++ b2 ++ bS).length < Smax := by
    simp only [List.length_append] at hout |-; omega
  have hL3 := hPfxLen _ bS hL4; have hL2 := hPfxLen _ b2 hL3; have hL1 := hPfxLen _ b1 hL2
  have hRunS1 : forall (col : Fin (3 + S)) (p : Fin (3 + S)) (inH j rem : Nat) (acc : List Bool),
      col.val <= 3 -> inH < Smax -> j <= S -> rem <= S -> (acc ++ rOf p).length < Smax ->
      (forall q, (badInitNFA M S x).trans a' p q = decide (q = col)) ->
      Runs5 (emitRowAtS1 M (6 + col.val) (.fin 1)) Smax (mkSt5 x inH S j rem acc)
        (mkSt5 x inH S j rem (acc ++ rOf p)) (rowBudget M S) :=
    fun col p inH j rem acc hcol hin hj hrem ha htr => by
      rw [List.length_append] at ha
      exact runs5_emitRowAtS1 (6 + col.val) (.fin 1) rfl (by omega) (by omega) hin hx hSlt0 hj hrem
        _ (fun q => by rw [hrow p col htr q]; exact ite_nat_eq_congr (by omega)) ha
  have h0 : Runs5 (if a' = histHash M then emitRowAtS1 M 9 (.fin 1) else emitRowAtS1 M 8 (.fin 1))
      Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ b0)) (rowBudget M S) := by
    by_cases ha : a' = histHash M
    . rw [ite_eq_left ha]; exact hRunS1 (Fin.mk 3 (by omega)) (Fin.mk 0 (by omega)) 0 0 0 out
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) (by omega) hL1 (fun q => by
          dsimp only [badInitNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_left rfl, ite_eq_left ha, dite_left (by omega)])
    . rw [ite_eq_right ha]; exact hRunS1 (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega)) 0 0 0 out
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) (by omega) hL1 (fun q => by
          dsimp only [badInitNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_left rfl, ite_eq_right ha])
  have h1 : Runs5 (emitRowAtS1 M 7 (.fin 1)) Smax
      (mkSt5 x 0 S 0 0 (out ++ b0)) (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1)) (rowBudget M S) :=
    hRunS1 (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) 0 0 0 _
      (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) (by omega) hL2 (fun q => by
        dsimp only [badInitNFA, NFA.ofDFA]; refine decide_eq_congr ?_
        rw [ite_eq_right (by omega), ite_eq_left rfl])
  have h2 : Runs5 (emitRowAtS1 M 8 (.fin 1)) Smax
      (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1)) (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2)) (rowBudget M S) :=
    hRunS1 (Fin.mk 2 (by omega)) (Fin.mk 2 (by omega)) 0 0 0 _
      (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) (by omega) hL3 (fun q => by
        dsimp only [badInitNFA, NFA.ofDFA]; refine decide_eq_congr ?_
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
  have hBranch : forall (j : Fin S) (acc : List Bool) (isZ : Bool) (symVal : Nat) (hSym : symVal < 3),
      (isZ = true <-> j.val = 0) -> (initTape 3 (Nat.le_refl 3) x j.val).val = symVal ->
      acc.length + (rOf (Fin.mk (3 + j.val) (by have := j.isLt; omega))).length < Smax ->
      Runs5 (emitInitBranch M a' isZ symVal hSym) Smax
        (mkSt5 x j.val S j.val (S - 1 - j.val) acc)
        (mkSt5 x j.val S j.val (S - 1 - j.val)
          (acc ++ rOf (Fin.mk (3 + j.val) (by have := j.isLt; omega))))
        (rowBudget M S + 2) := fun j acc isZ symVal hSym hZ hSv ha2 => by
    have hjLt := j.isLt
    let pJ : Fin (3 + S) := Fin.mk (3 + j.val) (by omega)
    let xFin : Fin M.alphaSize := Fin.mk symVal (by have := M.hAlpha; omega)
    let expSym : CfgSym M.numStates M.alphaSize := if isZ then .head M.start xFin else .cell xFin
    have hExpEq : (if j.val = 0 then CfgSym.head M.start
          (Fin.mk (initTape 3 (Nat.le_refl 3) x j.val).val
            (by have := M.hAlpha; have := (initTape 3 (Nat.le_refl 3) x j.val).isLt; omega))
        else CfgSym.cell
          (Fin.mk (initTape 3 (Nat.le_refl 3) x j.val).val
            (by have := M.hAlpha; have := (initTape 3 (Nat.le_refl 3) x j.val).isLt; omega))) =
        expSym := by
      have hfEq : Fin.mk (initTape 3 (Nat.le_refl 3) x j.val).val
          (by have := M.hAlpha; have := (initTape 3 (Nat.le_refl 3) x j.val).isLt; omega) = xFin :=
        Fin.ext hSv
      rw [hfEq]; dsimp only [expSym]; cases isZ with
      | false => rw [ite_eq_right (fun h => by have := hZ.mpr h; cases this)]; rfl
      | true => rw [ite_eq_left (hZ.mp rfl)]; rfl
    dsimp only [emitInitBranch]
    by_cases hEqA : a' = histSymOfCfg expSym
    . rw [ite_eq_left hEqA]
      have hspA : (mkSt5 x j.val S j.val (S - 1 - j.val) acc).InSpace Smax :=
        mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by omega)
      have hspB : (mkSt5 x j.val S j.val (S - 1 - j.val) (acc ++ rOf pJ)).InSpace Smax :=
        mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega)
          (by rw [List.length_append]; exact ha2)
      have hrd : (((mkSt5 x j.val S j.val (S - 1 - j.val) acc).read tTmp5).val = 0) <->
          S - 1 - j.val = 0 := by
        change (unaryTape (S - 1 - j.val) 0).val = 0 <-> S - 1 - j.val = 0
        by_cases hz : S - 1 - j.val = 0
        . rw [hz, unaryTape_ge (Nat.le_refl 0)]
        . rw [unaryTape_lt (by omega)]; dsimp only [Fin.val_mk]
          exact Iff.intro (fun h => by omega) (fun h => absurd h hz)
      have hbr := runs5_ifSymEq5 (t := tTmp5) (v := 0) (Smax := Smax)
        (TZ := rowBudget M S) (TP := rowBudget M S)
        (stZ := mkSt5 x j.val S j.val (S - 1 - j.val) (acc ++ rOf pJ))
        (stP := mkSt5 x j.val S j.val (S - 1 - j.val) (acc ++ rOf pJ)) hspA
        (fun hz => And.intro (hRunS1 (Fin.mk 1 (by omega)) pJ j.val j.val (S - 1 - j.val) acc
          (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) (by omega)
          (by rw [List.length_append]; exact ha2)
          (fun q => by
            have hrem0 := hrd.mp hz
            dsimp only [badInitNFA, NFA.ofDFA, pJ]; refine decide_eq_congr ?_
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have hsub : 3 + j.val - 3 = j.val := by omega
            simp only [hsub]; rw [hExpEq, ite_eq_left hEqA, dite_right (by omega)])) hspB)
        (fun hnz => by
          have hremP : Not (S - 1 - j.val = 0) := fun h => hnz (hrd.mpr h)
          have hmul : (A + 3) * S = (A + 1) * S + 2 * S := by
            have : A + 3 = (A + 1) + 2 := by omega
            rw [this, Nat.add_mul]
          exact runs5_emitOneHot 10 1 0 1 0 0 (1 + C) (A + 1) 0 0 0 1 (.fin 1) rfl
            (by omega) (Or.inl rfl) (Or.inl rfl) (by omega) hx hSlt0 (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) _
            (by rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
                dsimp only [A, C] at hmul |-; omega)
            (fun q => by
              simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
              have htr : forall s : Fin (3 + S),
                  (badInitNFA M S x).trans a' pJ s = decide (s = Fin.mk (3 + j.val + 1) (by omega)) :=
                fun s => by
                  dsimp only [badInitNFA, NFA.ofDFA, pJ]; refine decide_eq_congr ?_
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
                  have hsub : 3 + j.val - 3 = j.val := by omega
                  simp only [hsub]; rw [hExpEq, ite_eq_left hEqA, dite_left (by omega)]
              have h := hrow pJ (Fin.mk (3 + j.val + 1) (by omega)) htr q
              dsimp only [Fin.val_mk] at h; rw [h]; exact ite_nat_eq_congr (by omega))
            ha2)
      have hiteEq : (if ((mkSt5 x j.val S j.val (S - 1 - j.val) acc).read tTmp5).val = 0 then
          mkSt5 x j.val S j.val (S - 1 - j.val) (acc ++ rOf pJ) else
          mkSt5 x j.val S j.val (S - 1 - j.val) (acc ++ rOf pJ)) =
          mkSt5 x j.val S j.val (S - 1 - j.val) (acc ++ rOf pJ) := by
        by_cases hz : ((mkSt5 x j.val S j.val (S - 1 - j.val) acc).read tTmp5).val = 0
        . rw [ite_eq_left hz]
        . rw [ite_eq_right hz]
      rw [hiteEq, Nat.max_self] at hbr; exact hbr
    . rw [ite_eq_right hEqA]
      exact runs5_mono (by omega) (hRunS1 (Fin.mk 2 (by omega)) pJ j.val j.val (S - 1 - j.val) acc
        (by dsimp only [Fin.val_mk]; omega) (by omega) (by omega) (by omega)
        (by rw [List.length_append]; exact ha2)
        (fun q => by
          dsimp only [badInitNFA, NFA.ofDFA, pJ]; refine decide_eq_congr ?_
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hsub : 3 + j.val - 3 = j.val := by omega
          simp only [hsub]; rw [hExpEq, ite_eq_right hEqA]))
  have h3 := runs5_loopOverS5 (Smax := Smax) (S := S) (B := rowBudget M S + 8) true
    (ifSymEq5 tCtr5 0
      (ifSymEq5 tIn5 0 (emitInitBranch M a' true 0 (by omega))
        (ifSymEq5 tIn5 1 (emitInitBranch M a' true 1 (by omega))
          (emitInitBranch M a' true 2 (by omega))))
      (ifSymEq5 tIn5 0 (emitInitBranch M a' false 0 (by omega))
        (ifSymEq5 tIn5 1 (emitInitBranch M a' false 1 (by omega))
          (emitInitBranch M a' false 2 (by omega)))))
    (fun j => rOf (Fin.mk (3 + j.val) (by have := j.isLt; omega)))
    hS2 hSlt hx (by rw [<- List.length_append]; exact hL4) (fun j acc ha2 => by
      have hjLt := j.isLt
      let stA := mkSt5 x j.val S j.val (S - 1 - j.val) acc
      let stB := mkSt5 x j.val S j.val (S - 1 - j.val)
        (acc ++ rOf (Fin.mk (3 + j.val) (by omega)))
      have hspA : stA.InSpace Smax :=
        mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by omega)
      have hspB : stB.InSpace Smax :=
        mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega)
          (by rw [List.length_append]; exact ha2)
      have hInDispatch : forall (isZ : Bool), (isZ = true <-> j.val = 0) ->
          Runs5 (ifSymEq5 tIn5 0 (emitInitBranch M a' isZ 0 (by omega))
            (ifSymEq5 tIn5 1 (emitInitBranch M a' isZ 1 (by omega))
              (emitInitBranch M a' isZ 2 (by omega))))
            Smax stA stB (rowBudget M S + 6) := fun isZ hZ => by
        have hSymLt := (initTape 3 (Nat.le_refl 3) x j.val).isLt
        have h1' := runs5_ifSymEq5 (t := tIn5) (v := 0) (Smax := Smax)
          (TZ := rowBudget M S + 2) (TP := rowBudget M S + 4) (stZ := stB) (stP := stB) hspA
          (fun h0 => And.intro (hBranch j acc isZ 0 (by omega) hZ h0 ha2) hspB)
          (fun hn0 => by
            have h2' := runs5_ifSymEq5 (t := tIn5) (v := 1) (Smax := Smax)
              (TZ := rowBudget M S + 2) (TP := rowBudget M S + 2) (stZ := stB) (stP := stB) hspA
              (fun h1 => And.intro (hBranch j acc isZ 1 (by omega) hZ h1 ha2) hspB)
              (fun hn1 => hBranch j acc isZ 2 (by omega) hZ (by
                change (initTape 3 (Nat.le_refl 3) x j.val).val = 2
                change Not ((initTape 3 (Nat.le_refl 3) x j.val).val = 0) at hn0
                change Not ((initTape 3 (Nat.le_refl 3) x j.val).val = 1) at hn1; omega) ha2)
            have hi2 : (if (stA.read tIn5).val = 1 then stB else stB) = stB := by
              by_cases h : (stA.read tIn5).val = 1; rw [ite_eq_left h]; rw [ite_eq_right h]
            rw [hi2, Nat.max_self] at h2'; exact h2')
        have hi1 : (if (stA.read tIn5).val = 0 then stB else stB) = stB := by
          by_cases h : (stA.read tIn5).val = 0; rw [ite_eq_left h]; rw [ite_eq_right h]
        rw [hi1] at h1'
        exact runs5_mono (by
          have hmax : Nat.max (rowBudget M S + 2) (rowBudget M S + 4) <= rowBudget M S + 4 :=
            Nat.max_le.mpr (And.intro (by omega) (Nat.le_refl _))
          omega) h1'
      have hrdC : ((stA.read tCtr5).val = 0) <-> j.val = 0 := by
        change (unaryTape j.val 0).val = 0 <-> j.val = 0
        by_cases hz : j.val = 0
        . rw [hz, unaryTape_ge (Nat.le_refl 0)]
        . rw [unaryTape_lt (by omega)]; dsimp only [Fin.val_mk]
          exact Iff.intro (fun h => by omega) (fun h => absurd h hz)
      have hOuter := runs5_ifSymEq5 (t := tCtr5) (v := 0) (Smax := Smax)
        (TZ := rowBudget M S + 6) (TP := rowBudget M S + 6) (stZ := stB) (stP := stB) hspA
        (fun hz => And.intro (hInDispatch true (Iff.intro (fun _ => hrdC.mp hz) (fun _ => rfl))) hspB)
        (fun hnz => hInDispatch false (Iff.intro (fun h => by cases h) (fun h => absurd (hrdC.mpr h) hnz)))
      have hiO : (if (stA.read tCtr5).val = 0 then stB else stB) = stB := by
        by_cases h : (stA.read tCtr5).val = 0; rw [ite_eq_left h]; rw [ite_eq_right h]
      rw [hiO, Nat.max_self] at hOuter
      exact runs5_mono (by omega) hOuter)
  have hspE : (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2 ++ bS)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hL4
  have hAll := runs5_seq h0 (runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_nil hspE))))
  have hcat : out ++ b0 ++ b1 ++ b2 ++ bS = out ++ (b0 ++ b1 ++ b2 ++ bS) := by
    simp only [List.append_assoc]
  rw [hcat] at hAll; exact runs5_mono (by omega) hAll

private theorem runs5_emitNoAccRows {M : DetTM} {Smax S : Nat} {x out : List Bool}
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let a : Fin (cfgAlpha M.numStates M.alphaSize + 2) := Fin.mk a'.val (by have := a'.isLt; omega)
    let rows := encodeFinList 2 (fun p =>
      encodeNMaxVec (histNFASize M S + 1 + 1)
        (B.trans a (Fin.mk (9 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega))))
    out.length + rows.length < Smax ->
    Runs5 (emitNoAccRows M a') Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ rows))
      (2 * rowBudget M S) := by
  intro B a rows hout
  have hC := stepConst_ge M
  have hComp := (hardAutB_trans_comp M hS2 x a').2.2.1
  have hSlt0 : S < Smax := by omega
  have hrow : forall (p col : Fin 2),
      (forall q : Fin 2, (noAccNFA M).trans a' p q = decide (q = col)) ->
      forall q : Fin (histNFASize M S + 1 + 1),
        B.trans a (Fin.mk (9 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)) q =
          if q.val = 9 + col.val + 2 * S then .fin 1 else .negInf := fun p col htr q => by
    rw [hComp p q]
    by_cases hq : 9 + 2 * S <= q.val /\ q.val < 11 + 2 * S
    . rw [dite_left hq, htr]
      by_cases heq : q.val = 9 + col.val + 2 * S
      . rw [ite_eq_left heq, decide_eq_true (Fin.ext (by dsimp only [Fin.val_mk]; omega))]; rfl
      . rw [ite_eq_right heq, decide_eq_false (fun h =>
          heq (by have hv := congrArg Fin.val h; dsimp only [Fin.val_mk] at hv; omega))]; rfl
    . rw [dite_right hq, ite_eq_right (by have := col.isLt; omega)]
  let rOf (p : Fin 2) : List Bool :=
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (9 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega)))
  let b0 := rOf (Fin.mk 0 (by omega)); let b1 := rOf (Fin.mk 1 (by omega))
  have hRowsEq : rows = b0 ++ b1 := by
    dsimp only [rows, encodeFinList]; rw [List.append_nil]; rfl
  rw [hRowsEq] at hout |-
  have hL2 : (out ++ b0 ++ b1).length < Smax := by simp only [List.length_append] at hout |-; omega
  have hL1 : (out ++ b0).length < Smax := by rw [List.length_append] at hL2; omega
  have h0 : Runs5 (if isAcceptHistLetter M a' then emitRowAtS2 M 10 (.fin 1) else emitRowAtS2 M 9 (.fin 1))
      Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ b0)) (rowBudget M S) := by
    by_cases ha : isAcceptHistLetter M a' = true
    . rw [ite_eq_left ha]
      exact runs5_emitRowAtS2 10 (.fin 1) rfl (by omega) (by omega) (by omega) hx hSlt0 (by omega)
        (by omega) _ (hrow (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) (fun q => by
          dsimp only [noAccNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_left rfl, ite_eq_left ha]))
        (by rw [List.length_append] at hL1; exact hL1)
    . rw [ite_eq_right ha]
      exact runs5_emitRowAtS2 9 (.fin 1) rfl (by omega) (by omega) (by omega) hx hSlt0 (by omega)
        (by omega) _ (hrow (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) (fun q => by
          dsimp only [noAccNFA, NFA.ofDFA]; refine decide_eq_congr ?_
          rw [ite_eq_left rfl, ite_eq_right ha]))
        (by rw [List.length_append] at hL1; exact hL1)
  have h1 := runs5_emitRowAtS2 (M := M) (Smax := Smax) (S := S) (inH := 0) (j := 0) (rem := 0)
    (x := x) (out := out ++ b0) 10 (.fin 1) rfl (by omega) (by omega) (by omega) hx hSlt0
    (by omega) (by omega) _ (hrow (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) (fun q => by
      dsimp only [noAccNFA, NFA.ofDFA]; refine decide_eq_congr ?_
      rw [ite_eq_right (by omega)]))
    (by rw [List.length_append] at hL2; exact hL2)
  have hspE : (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hL2
  have hAll := runs5_seq h0 (runs5_seq h1 (runs5_nil hspE))
  rw [List.append_assoc] at hAll; exact runs5_mono (by omega) hAll

private theorem runs5_emitBadStepRows {M : DetTM} {Smax S : Nat} {x out : List Bool}
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    let A := cfgAlpha M.numStates M.alphaSize
    let Ap1 := A + 1
    let C := stepConst M
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let a : Fin (A + 2) := Fin.mk a'.val (by have := a'.isLt; omega)
    let rows := encodeFinList (C + S * Ap1) (fun p =>
      encodeNMaxVec (histNFASize M S + 1 + 1)
        (B.trans a (Fin.mk (11 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize, C, Ap1, A] at *; omega))))
    out.length + rows.length < Smax ->
    Runs5 (emitBadStepRows M a') Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ rows))
      (C * rowBudget M S + S * (Ap1 * rowBudget M S + 2 + 8 * S + 18) + 16 * S + 10) := by
  intro A Ap1 C B a rows hout
  have hC := stepConst_ge M
  have hComp := (hardAutB_trans_comp M hS2 x a').2.2.2
  have hSlt0 : S < Smax := by omega
  have hApos : 0 < M.alphaSize := by have := M.hAlpha; omega
  have hCfgPos : 0 < A := Nat.mul_pos (Nat.succ_pos _) hApos
  have ha'Lt := a'.isLt
  let rOf (p : Fin (C + S * Ap1)) : List Bool :=
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (11 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize, C, Ap1, A] at *; omega)))
  let b0 := rOf (Fin.mk 0 (by omega)); let b1 := rOf (Fin.mk 1 (by omega))
  let b2 := encodeFinList Ap1 (fun idxL =>
    rOf (Fin.mk (2 + idxL.val) (by have := idxL.isLt; dsimp only [C, stepConst, Ap1, A] at *; omega)))
  let b3 := encodeFinList (Ap1 * A) (fun off =>
    rOf (Fin.mk (2 + Ap1 + off.val) (by have := off.isLt; dsimp only [C, stepConst, Ap1, A] at *; omega)))
  let b4 := encodeFinList S (fun j => encodeFinList Ap1 (fun e =>
    rOf (Fin.mk (C + (j.val * Ap1 + e.val)) (by
      have := j.isLt; have := e.isLt
      have hm : (j.val + 1) * Ap1 <= S * Ap1 := Nat.mul_le_mul_right Ap1 (by omega)
      rw [Nat.succ_mul] at hm; omega))))
  have hRowsEq : rows = b0 ++ b1 ++ b2 ++ b3 ++ b4 := by
    dsimp only [rows]
    rw [encodeFinList_add C (S * Ap1)]
    have hCeq : C = 2 + (Ap1 + Ap1 * A) := by dsimp only [C, stepConst, Ap1, A]; omega
    have hLeft : encodeFinList C (fun i => rOf (Fin.mk i.val (by omega))) = b0 ++ b1 ++ b2 ++ b3 := by
      rw [encodeFinList_congr hCeq _ (fun i => rOf (Fin.mk i.val (by omega))) (fun _ _ => rfl),
          encodeFinList_add 2 (Ap1 + Ap1 * A), encodeFinList_add Ap1 (Ap1 * A)]
      have h2 : encodeFinList 2 (fun i => rOf (Fin.mk i.val (by omega))) = b0 ++ b1 := by
        dsimp only [encodeFinList]; rw [List.append_nil]; rfl
      have h3' : encodeFinList (Ap1 * A) (fun j => rOf (Fin.mk (2 + (Ap1 + j.val)) (by omega))) = b3 :=
        encodeFinList_congr rfl _ _ (fun j hj => by congr 1; exact Fin.ext (by dsimp only [Fin.val_mk]; omega))
      rw [h2, h3']; simp only [List.append_assoc]; rfl
    have hRight : encodeFinList (S * Ap1) (fun i => rOf (Fin.mk (C + i.val) (by omega))) = b4 := by
      rw [encodeFinList_mul]
    rw [hLeft, hRight]
  rw [hRowsEq] at hout |-
  have hPfxLen : forall (u v : List Bool), (u ++ v).length < Smax -> u.length < Smax :=
    fun u v h => by rw [List.length_append] at h; omega
  have hL5 : (out ++ b0 ++ b1 ++ b2 ++ b3 ++ b4).length < Smax := by
    simp only [List.length_append] at hout |-; omega
  have hL4 := hPfxLen _ b4 hL5; have hL3 := hPfxLen _ b3 hL4
  have hL2 := hPfxLen _ b2 hL3; have hL1 := hPfxLen _ b1 hL2
  have hStep0 : Runs5 (emitStepRow0 M a'.val) Smax (mkSt5 x 0 S 0 0 out)
      (mkSt5 x 0 S 0 0 (out ++ b0)) (rowBudget M S) :=
    runs5_emitStepRow0 a'.val ha'Lt (by omega) (by omega) hx hSlt0 (by omega) (by omega) _
      (fun q => by
        rw [hComp (Fin.mk 0 (by omega)) q]
        by_cases hq : 11 + 2 * S <= q.val
        . rw [dite_left hq]
          refine ite_bool_eq_of_eq (b2 := decide (q.val - (11 + 2 * S) = 0) ||
              decide (q.val - (11 + 2 * S) = 2 + a'.val)) ?_ ?_
          . dsimp only [badStepNFA, Fin.val_mk]; rw [ite_eq_left rfl]
          . by_cases heq : q.val = 11 + 2 * S \/ q.val = 13 + a'.val + 2 * S
            . have ht : (decide (q.val - (11 + 2 * S) = 0) || decide (q.val - (11 + 2 * S) = 2 + a'.val)) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              rw [ht, ite_eq_left rfl, ite_eq_left heq]
            . have hf : (decide (q.val - (11 + 2 * S) = 0) || decide (q.val - (11 + 2 * S) = 2 + a'.val)) = false := by
                rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
              rw [hf, ite_eq_right (by decide), ite_eq_right heq]
        . rw [dite_right hq, ite_eq_right (by omega)])
      (by rw [List.length_append] at hL1; exact hL1)
  have hStep1 : Runs5 (emitRowAtS2 M 12 (.fin 1)) Smax (mkSt5 x 0 S 0 0 (out ++ b0))
      (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1)) (rowBudget M S) :=
    runs5_emitRowAtS2 12 (.fin 1) rfl (by omega) (by omega) (by omega) hx hSlt0 (by omega) (by omega) _
      (fun q => by
        rw [hComp (Fin.mk 1 (by omega)) q]
        by_cases hq : 11 + 2 * S <= q.val
        . rw [dite_left hq]
          refine ite_bool_eq_of_eq (b2 := decide (q.val - (11 + 2 * S) = 1)) ?_ ?_
          . dsimp only [badStepNFA, Fin.val_mk]; rw [ite_eq_right (by omega), ite_eq_left rfl]
          . by_cases heq : q.val = 12 + 2 * S
            . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left heq]
            . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right heq]
        . rw [dite_right hq, ite_eq_right (by omega)])
      (by rw [List.length_append] at hL2; exact hL2)
  have hStep2 := runs5_seqFin5 (Smax := Smax) (B := rowBudget M S) (inH := 0) (S := S) (j := 0) (rem := 0)
    hx (by omega) (by omega) (by omega) (by omega) Ap1
    (fun idxL => if a'.val < A then emitRowAtS2 M (11 + (2 + Ap1 + idxL.val * A + a'.val)) (.fin 1)
      else emitRowNegInf M)
    (fun idxL => rOf (Fin.mk (2 + idxL.val) (by have := idxL.isLt; dsimp only [C, stepConst, Ap1, A] at *; omega)))
    (out ++ b0 ++ b1) (by rw [<- List.length_append]; exact hL3) (fun idxL acc ha2 => by
      have hiLt := idxL.isLt
      by_cases haA : a'.val < A
      . rw [ite_eq_left haA]
        have hcolLe : 2 + Ap1 + idxL.val * A + a'.val < C := by
          have hm : (idxL.val + 1) * A <= Ap1 * A := Nat.mul_le_mul_right A (by omega)
          rw [Nat.succ_mul] at hm; dsimp only [C, stepConst, Ap1, A] at hm |-; omega
        exact runs5_emitRowAtS2 (11 + (2 + Ap1 + idxL.val * A + a'.val)) (.fin 1) rfl
          (by dsimp only [C] at hcolLe; omega) (by omega) (by omega) hx hSlt0 (by omega) (by omega) _
          (fun q => by
            rw [hComp (Fin.mk (2 + idxL.val) _) q]
            by_cases hq : 11 + 2 * S <= q.val
            . rw [dite_left hq]
              refine ite_bool_eq_of_eq
                (b2 := decide (q.val - (11 + 2 * S) = 2 + Ap1 + idxL.val * A + a'.val)) ?_ ?_
              . dsimp only [badStepNFA, Fin.val_mk]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                    ite_eq_left haA]
                have hsub : 2 + idxL.val - 2 = idxL.val := by omega
                rw [hsub]
              . by_cases heq : q.val = 11 + (2 + Ap1 + idxL.val * A + a'.val) + 2 * S
                . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left heq]
                . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right heq]
            . rw [dite_right hq, ite_eq_right (by omega)]) ha2
      . rw [ite_eq_right haA]
        exact runs5_emitRowNegInf (by omega) (by omega) hx hSlt0 (by omega) (by omega) _
          (fun q => by
            rw [hComp (Fin.mk (2 + idxL.val) _) q]
            by_cases hq : 11 + 2 * S <= q.val
            . rw [dite_left hq]
              refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
              dsimp only [badStepNFA, Fin.val_mk]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                  ite_eq_right haA]
            . rw [dite_right hq]) ha2)
  have hStep3 := runs5_seqFin5 (Smax := Smax) (B := rowBudget M S) (inH := 0) (S := S) (j := 0) (rem := 0)
    hx (by omega) (by omega) (by omega) (by omega) (Ap1 * A)
    (fun off =>
      let lVal := off.val / A
      let cVal := off.val % A
      let lOpt := if h : lVal < A then some (CfgSym.ofFin hApos (Fin.mk lVal h)) else none
      let cSym := CfgSym.ofFin hApos (Fin.mk cVal (Nat.mod_lt _ hCfgPos))
      let expIdx := (optCfgIdx M (localNextCell M lOpt cSym (optCfgOfHist M a'))).val
      emitOneHot (11 + C + expIdx) 2 Ap1 0 0 0 (.fin 1) (A - expIdx) 0 0 0 0 0)
    (fun off => rOf (Fin.mk (2 + Ap1 + off.val) (by have := off.isLt; dsimp only [C, stepConst, Ap1, A] at *; omega)))
    (out ++ b0 ++ b1 ++ b2) (by rw [<- List.length_append]; exact hL4) (fun off acc ha2 => by
      have hoLt := off.isLt
      let lVal := off.val / A
      let cVal := off.val % A
      let lOpt := if h : lVal < A then some (CfgSym.ofFin hApos (Fin.mk lVal h)) else none
      let cSym := CfgSym.ofFin hApos (Fin.mk cVal (Nat.mod_lt _ hCfgPos))
      let expIdx := (optCfgIdx M (localNextCell M lOpt cSym (optCfgOfHist M a'))).val
      have hexpLt : expIdx < A + 1 := (optCfgIdx M _).isLt
      have hmul : (A + 3) * S = 2 * S + Ap1 * (S - 1) + Ap1 := by
        have h1 : Ap1 * (S - 1) + Ap1 = Ap1 * S := by
          have hS1 : S - 1 + 1 = S := by omega
          rw [<- Nat.mul_succ, Nat.succ_eq_add_one, hS1]
        have h2 : A + 3 = 2 + Ap1 := by dsimp only [Ap1]; omega
        rw [h2, Nat.add_mul, Nat.add_assoc, h1]
      exact runs5_emitOneHot (11 + C + expIdx) 2 Ap1 0 0 0 (A - expIdx) 0 0 0 0 0 (.fin 1) rfl
        (by omega) (Or.inl rfl) (Or.inl rfl) (by omega) hx hSlt0 (by omega) (by omega)
        (by dsimp only [C, A] at hexpLt |-; omega) (by omega)
        (by dsimp only [Ap1, A]; omega) (by omega) _
        (by rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero]
            dsimp only [A, Ap1, C] at hmul hexpLt |-; omega)
        (fun q => by
          simp only [Nat.zero_mul, Nat.add_zero]
          rw [hComp (Fin.mk (2 + Ap1 + off.val) (by dsimp only [stepConst, Ap1, A] at hoLt |-; omega)) q]
          by_cases hq : 11 + 2 * S <= q.val
          . rw [dite_left hq]
            refine ite_bool_eq_of_eq
              (b2 := decide (q.val - (11 + 2 * S) = C + (S - 1) * Ap1 + expIdx)) ?_ ?_
            . dsimp only [badStepNFA, Fin.val_mk]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by dsimp only [C, stepConst, Ap1, A] at hoLt |-; omega)]
              rw [ite_eq_left (by omega : 0 < S)]
              have hsub : 2 + Ap1 + off.val - (2 + (cfgAlpha M.numStates M.alphaSize + 1)) = off.val := by
                dsimp only [Ap1, A]; omega
              simp only [hsub]; rfl
            . have hcomm : (S - 1) * Ap1 = Ap1 * (S - 1) := Nat.mul_comm _ _
              by_cases heq : q.val = 11 + C + expIdx + 2 * S + Ap1 * (S - 1)
              . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left heq]
              . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right heq]
          . rw [dite_right hq, ite_eq_right (by omega)]) ha2)
  have hStep4 := runs5_loopOverS5 (Smax := Smax) (S := S) (B := Ap1 * rowBudget M S + 2) false _
    (fun j => encodeFinList Ap1 (fun e =>
      rOf (Fin.mk (C + (j.val * Ap1 + e.val)) (by
        have := j.isLt; have := e.isLt
        have hm : (j.val + 1) * Ap1 <= S * Ap1 := Nat.mul_le_mul_right Ap1 (by omega)
        rw [Nat.succ_mul] at hm; omega))))
    hS2 hSlt hx (by rw [<- List.length_append]; exact hL5) (fun j acc ha2 => by
      have hjLt := j.isLt
      let bitsJ (e : Fin Ap1) : List Bool := rOf (Fin.mk (C + (j.val * Ap1 + e.val)) (by
        have := e.isLt
        have hm : (j.val + 1) * Ap1 <= S * Ap1 := Nat.mul_le_mul_right Ap1 (by omega)
        rw [Nat.succ_mul] at hm; omega))
      let stA := mkSt5 x 0 S j.val (S - 1 - j.val) acc
      let stB := mkSt5 x 0 S j.val (S - 1 - j.val) (acc ++ encodeFinList Ap1 bitsJ)
      have hspA : stA.InSpace Smax :=
        mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by omega)
      have hspB : stB.InSpace Smax :=
        mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega)
          (by rw [List.length_append]; exact ha2)
      have hrdC : ((stA.read tCtr5).val = 0) <-> j.val = 0 := by
        change (unaryTape j.val 0).val = 0 <-> j.val = 0
        by_cases hz : j.val = 0
        . rw [hz, unaryTape_ge (Nat.le_refl 0)]
        . rw [unaryTape_lt (by omega)]; dsimp only [Fin.val_mk]
          exact Iff.intro (fun h => by omega) (fun h => absurd h hz)
      have hDivMod : forall (e : Fin Ap1),
          (j.val * Ap1 + e.val) / Ap1 = j.val /\ (j.val * Ap1 + e.val) % Ap1 = e.val := fun e => by
        have hpos : 0 < Ap1 := Nat.succ_pos A
        have heLt := e.isLt
        refine And.intro ?_ ?_
        . rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt heLt, Nat.zero_add]
        . rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt heLt]
      have hbr := runs5_ifSymEq5 (t := tCtr5) (v := 0) (Smax := Smax)
        (TZ := Ap1 * rowBudget M S) (TP := Ap1 * rowBudget M S) (stZ := stB) (stP := stB) hspA
        (fun hz => And.intro (runs5_seqFin5 hx (by omega) (by omega) (by omega) (by omega) Ap1
          (fun e => if e.val = a'.val then emitRowNegInf M else emitRowAtS2 M 12 (.fin 1))
          bitsJ acc ha2 (fun e a2 ha3 => by
            have hj0 := hrdC.mp hz
            have hdm := hDivMod e
            by_cases hea : e.val = a'.val
            . rw [ite_eq_left hea]
              exact runs5_emitRowNegInf (by omega) (by omega) hx hSlt0 (by omega) (by omega) _
                (fun q => by
                  rw [hComp _ q]
                  by_cases hq : 11 + 2 * S <= q.val
                  . rw [dite_left hq]
                    refine ite_bool_eq_of_eq (b2 := false) ?_ rfl
                    dsimp only [badStepNFA, Fin.val_mk]
                    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega)]
                    have hsub : C + (j.val * Ap1 + e.val) - C = j.val * Ap1 + e.val := by omega
                    rw [hsub, hdm.1, hdm.2, ite_eq_left hj0, decide_eq_false (by omega)]; rfl
                  . rw [dite_right hq]) ha3
            . rw [ite_eq_right hea]
              exact runs5_emitRowAtS2 12 (.fin 1) rfl (by omega) (by omega) (by omega) hx hSlt0
                (by omega) (by omega) _ (fun q => by
                  rw [hComp _ q]
                  by_cases hq : 11 + 2 * S <= q.val
                  . rw [dite_left hq]
                    refine ite_bool_eq_of_eq (b2 := decide (q.val - (11 + 2 * S) = 1)) ?_ ?_
                    . dsimp only [badStepNFA, Fin.val_mk]
                      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by omega)]
                      have hsub : C + (j.val * Ap1 + e.val) - C = j.val * Ap1 + e.val := by omega
                      rw [hsub, hdm.1, hdm.2, ite_eq_left hj0, decide_eq_true hea, Bool.true_and]
                    . by_cases heq : q.val = 12 + 2 * S
                      . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left heq]
                      . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right heq]
                  . rw [dite_right hq, ite_eq_right (by omega)]) ha3)) hspB)
        (fun hnz => runs5_seqFin5 hx (by omega) (by omega) (by omega) (by omega) Ap1
          (fun e => emitOneHot (11 + C + e.val) 2 0 0 Ap1 0 (.fin 1) (2 * A + 1 - e.val) 0 0 0 0 Ap1)
          bitsJ acc ha2 (fun e a2 ha3 => by
            have hjPos : 1 <= j.val := by
              have : Not (j.val = 0) := fun h => hnz (hrdC.mpr h); omega
            have hdm := hDivMod e
            have heLt := e.isLt
            have hmul : (A + 3) * S = 2 * S + Ap1 * (j.val - 1) + Ap1 * (S - 1 - j.val) + 2 * Ap1 := by
              have hS2' : (j.val - 1) + (S - 1 - j.val) + 2 = S := by omega
              have h1 : Ap1 * (j.val - 1) + Ap1 * (S - 1 - j.val) + 2 * Ap1 = Ap1 * S := by
                rw [Nat.mul_comm 2 Ap1, <- Nat.mul_add, <- Nat.mul_add, hS2']
              have h2 : A + 3 = 2 + Ap1 := by dsimp only [Ap1]; omega
              rw [h2, Nat.add_mul, Nat.add_assoc (2 * S), Nat.add_assoc (2 * S), h1]
            exact runs5_emitOneHot (11 + C + e.val) 2 0 0 Ap1 0 (2 * A + 1 - e.val) 0 0 0 0 Ap1
              (.fin 1) rfl (by omega) (Or.inr hjPos) (Or.inl rfl) (by omega) hx hSlt0 (by omega)
              (by omega) (by dsimp only [Ap1, A] at heLt |-; omega)
              (by dsimp only [C, A]; omega) (by dsimp only [Ap1, A]; omega)
              (by dsimp only [Ap1, A]; omega) _
              (by rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero]
                  dsimp only [A, Ap1, C] at hmul heLt |-; omega)
              (fun q => by
                simp only [Nat.zero_mul, Nat.add_zero]
                rw [hComp (Fin.mk (C + (j.val * Ap1 + e.val)) (by
                  have hm : (j.val + 1) * Ap1 <= S * Ap1 := Nat.mul_le_mul_right Ap1 (by omega)
                  rw [Nat.succ_mul] at hm; dsimp only [C, Ap1, A] at hm |-; omega)) q]
                by_cases hq : 11 + 2 * S <= q.val
                . rw [dite_left hq]
                  refine ite_bool_eq_of_eq
                    (b2 := decide (q.val - (11 + 2 * S) = C + (j.val - 1) * Ap1 + e.val)) ?_ ?_
                  . dsimp only [badStepNFA, Fin.val_mk]
                    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by omega)]
                    have hsub : C + (j.val * Ap1 + e.val) - C = j.val * Ap1 + e.val := by omega
                    rw [hsub, hdm.1, hdm.2, ite_eq_right (by omega)]
                  . have hcomm : (j.val - 1) * Ap1 = Ap1 * (j.val - 1) := Nat.mul_comm _ _
                    by_cases heq : q.val = 11 + C + e.val + 2 * S + Ap1 * (j.val - 1)
                    . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left heq]
                    . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right heq]
                . rw [dite_right hq, ite_eq_right (by omega)]) ha3))
      have hiO : (if (stA.read tCtr5).val = 0 then stB else stB) = stB := by
        by_cases h : (stA.read tCtr5).val = 0; rw [ite_eq_left h]; rw [ite_eq_right h]
      rw [hiO, Nat.max_self] at hbr; exact hbr)
  have hspE : (mkSt5 x 0 S 0 0 (out ++ b0 ++ b1 ++ b2 ++ b3 ++ b4)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hL5
  have hAll := runs5_seq hStep0 (runs5_seq hStep1 (runs5_seq hStep2
    (runs5_seq hStep3 (runs5_seq hStep4 (runs5_nil hspE)))))
  have hcat : out ++ b0 ++ b1 ++ b2 ++ b3 ++ b4 = out ++ (b0 ++ b1 ++ b2 ++ b3 ++ b4) := by
    simp only [List.append_assoc]
  rw [hcat] at hAll
  refine runs5_mono ?_ hAll
  have hCsum : rowBudget M S + (rowBudget M S + (Ap1 * rowBudget M S + Ap1 * A * rowBudget M S)) =
      C * rowBudget M S := by
    calc rowBudget M S + (rowBudget M S + (Ap1 * rowBudget M S + Ap1 * A * rowBudget M S))
        = 2 * rowBudget M S + Ap1 * rowBudget M S + Ap1 * A * rowBudget M S := by omega
      _ = (2 + Ap1) * rowBudget M S + Ap1 * A * rowBudget M S := by rw [<- Nat.add_mul 2 Ap1]
      _ = (2 + Ap1 + Ap1 * A) * rowBudget M S := by rw [<- Nat.add_mul (2 + Ap1)]
  clear hStep0 hStep1 hStep2 hStep3 hStep4 hAll hspE hcat hL1 hL2 hL3 hL4 hL5 hRowsEq hout hComp
  omega

private theorem runs5_emitHistLetterRows {M : DetTM} {Smax S : Nat} {x out : List Bool}
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let a : Fin (cfgAlpha M.numStates M.alphaSize + 2) := Fin.mk a'.val (by have := a'.isLt; omega)
    let rows := encodeFinList (histNFASize M S) (fun r =>
      encodeNMaxVec (histNFASize M S + 1 + 1)
        (B.trans a (Fin.mk (2 + r.val) (by have := r.isLt; omega))))
    out.length + rows.length < Smax ->
    Runs5 (emitHistLetterRows M a') Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ rows))
      (matBudget M S) := by
  intro B a rows hout
  let A := cfgAlpha M.numStates M.alphaSize
  let Ap1 := A + 1
  let C := stepConst M
  let b1 := encodeFinList (4 + S) (fun p =>
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (2 + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega))))
  let b2 := encodeFinList (3 + S) (fun p =>
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (6 + S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega))))
  let b3 := encodeFinList 2 (fun p =>
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (9 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize]; omega))))
  let b4 := encodeFinList (C + S * Ap1) (fun p =>
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (11 + 2 * S + p.val) (by have := p.isLt; dsimp only [histNFASize, C, Ap1, A] at *; omega))))
  have hRowsEq : rows = b1 ++ b2 ++ b3 ++ b4 := by
    dsimp only [rows]
    have h4 : histNFASize M S = ((4 + S) + (3 + S)) + (2 + (C + S * Ap1)) := rfl
    rw [encodeFinList_congr h4 _ (fun r => encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (2 + r.val) (by omega)))) (fun _ _ => rfl)]
    rw [encodeFinList_add ((4 + S) + (3 + S)) (2 + (C + S * Ap1)),
        encodeFinList_add (4 + S) (3 + S), encodeFinList_add 2 (C + S * Ap1)]
    have hc1 : encodeFinList (4 + S) (fun p =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + p.val) (by omega)))) = b1 := rfl
    have hc2 : encodeFinList (3 + S) (fun p =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + ((4 + S) + p.val)) (by omega)))) = b2 :=
      encodeFinList_congr rfl _ _ (fun i hi => by congr 2; apply Fin.ext; dsimp only [Fin.val_mk]; omega)
    have hc3 : encodeFinList 2 (fun p =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + p.val)) (by omega)))) = b3 :=
      encodeFinList_congr rfl _ _ (fun i hi => by congr 2; apply Fin.ext; dsimp only [Fin.val_mk]; omega)
    have hc4 : encodeFinList (C + S * Ap1) (fun p =>
        encodeNMaxVec _ (B.trans a (Fin.mk (2 + (((4 + S) + (3 + S)) + (2 + p.val))) (by omega)))) = b4 :=
      encodeFinList_congr rfl _ _ (fun i hi => by congr 2; apply Fin.ext; dsimp only [Fin.val_mk]; omega)
    rw [hc1, hc2, hc3, hc4]; simp only [List.append_assoc]
  rw [hRowsEq] at hout |-
  have hL4 : (out ++ b1 ++ b2 ++ b3 ++ b4).length < Smax := by
    simp only [List.length_append] at hout |-; omega
  have hL3 : (out ++ b1 ++ b2 ++ b3).length < Smax := by rw [List.length_append] at hL4; omega
  have hL2 : (out ++ b1 ++ b2).length < Smax := by rw [List.length_append] at hL3; omega
  have hL1 : (out ++ b1).length < Smax := by rw [List.length_append] at hL2; omega
  have h1 := runs5_emitBadShapeRows (Smax := Smax) (out := out) hS2 hSlt hx a'
    (by rw [List.length_append] at hL1; exact hL1)
  have h2 := runs5_emitBadInitRows (Smax := Smax) (out := out ++ b1) hS2 hSlt hx a'
    (by rw [List.length_append] at hL2; exact hL2)
  have h3 := runs5_emitNoAccRows (Smax := Smax) (out := out ++ b1 ++ b2) hS2 hSlt hx a'
    (by rw [List.length_append] at hL3; exact hL3)
  have h4 := runs5_emitBadStepRows (Smax := Smax) (out := out ++ b1 ++ b2 ++ b3) hS2 hSlt hx a'
    (by rw [List.length_append] at hL4; exact hL4)
  have hspE : (mkSt5 x 0 S 0 0 (out ++ b1 ++ b2 ++ b3 ++ b4)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hL4
  have hAll := runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_seq h4 (runs5_nil hspE))))
  have hcat : out ++ b1 ++ b2 ++ b3 ++ b4 = out ++ (b1 ++ b2 ++ b3 ++ b4) := by
    simp only [List.append_assoc]
  rw [hcat] at hAll; refine runs5_mono ?_ hAll
  clear h1 h2 h3 h4 hAll hspE hcat hL1 hL2 hL3 hL4 hRowsEq hout
  dsimp only [matBudget]
  let R := rowBudget M S
  let W := R + 8 * S + 30
  have hM1 : (9 + C) * R <= (20 + 2 * C) * W :=
    Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
  have hM2 : S * (R + 2 + 8 * S + 18) <= S * W := Nat.mul_le_mul_left S (by dsimp only [W]; omega)
  have hM3 : S * (R + 8 + 8 * S + 18) <= S * W := Nat.mul_le_mul_left S (by dsimp only [W]; omega)
  have hM4 : S * (Ap1 * R + 2 + 8 * S + 18) <= S * (Ap1 + 1) * W := by
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left S ?_
    have h1' : Ap1 * R + 2 + 8 * S + 18 <= Ap1 * W + W := by
      have := Nat.mul_le_mul_left Ap1 (by dsimp only [W]; omega : R <= W)
      dsimp only [W] at this |-; omega
    have h2' : (Ap1 + 1) * W = Ap1 * W + W := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hExp : (20 + 2 * C + S * (Ap1 + 4)) * W =
      (20 + 2 * C) * W + S * (Ap1 + 1) * W + S * W + S * W + S * W := by
    have h3 : S * (Ap1 + 4) = S * (Ap1 + 1) + S + S + S := by
      have h4 : Ap1 + 4 = (Ap1 + 1) + 3 := by omega
      rw [h4, Nat.mul_add]; omega
    rw [Nat.add_mul, h3, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  have hLinR : 4 * R + 3 * R + 2 * R + C * R = (9 + C) * R := by rw [Nat.add_mul]; omega
  dsimp only [A, Ap1, C, R, W] at hM1 hM2 hM3 hM4 hExp hLinR |-; omega

private theorem runs5_emitTransMatM {M : DetTM} {Smax S : Nat} {x out : List Bool}
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (a : Fin (cfgAlpha M.numStates M.alphaSize + 2)) :
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let mat := encodeNMaxMat (histNFASize M S + 1 + 1) (histNFASize M S + 1 + 1) (B.trans a)
    out.length + mat.length < Smax ->
    Runs5 (emitTransMatM M a) Smax (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ mat))
      (2 * rowBudget M S + matBudget M S) := by
  intro B mat hout
  have hC := stepConst_ge M
  have hEnt := hardAutB_entries M hS2 x
  have hSlt0 : S < Smax := by omega
  let r0 := encodeNMaxVec (histNFASize M S + 1 + 1) (B.trans a (Fin.mk 0 (by omega)))
  let r1 := encodeNMaxVec (histNFASize M S + 1 + 1) (B.trans a (Fin.mk 1 (by omega)))
  let rest := encodeFinList (histNFASize M S) (fun r =>
    encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk (2 + r.val) (by have := r.isLt; omega))))
  have hMatEq : mat = r0 ++ r1 ++ rest := by
    dsimp only [mat, encodeNMaxMat]
    have hsum : histNFASize M S + 1 + 1 = 2 + histNFASize M S := by omega
    rw [encodeFinList_congr hsum _ (fun i => encodeNMaxVec (histNFASize M S + 1 + 1)
      (B.trans a (Fin.mk i.val (by omega)))) (fun _ _ => rfl),
      encodeFinList_add 2 (histNFASize M S)]
    have h2 : encodeFinList 2 (fun i => encodeNMaxVec _ (B.trans a (Fin.mk i.val (by omega)))) =
        r0 ++ r1 := by dsimp only [encodeFinList]; rw [List.append_nil]; rfl
    rw [h2]
  rw [hMatEq] at hout |-
  have hL3 : (out ++ r0 ++ r1 ++ rest).length < Smax := by
    simp only [List.length_append] at hout |-; omega
  have hL2 : (out ++ r0 ++ r1).length < Smax := by rw [List.length_append] at hL3; omega
  have hL1 : (out ++ r0).length < Smax := by rw [List.length_append] at hL2; omega
  have h0 := runs5_emitRowAtConst (M := M) (Smax := Smax) (S := S) (inH := 0) (j := 0) (rem := 0)
    (x := x) (out := out) 0 (.fin 0) rfl (by omega) (by omega) (by omega) hx hSlt0 (by omega)
    (by omega) (B.trans a (Fin.mk 0 (by omega))) (fun q => by rw [hEnt.2.2]; rfl)
    (by rw [List.length_append] at hL1; exact hL1)
  have h1 := runs5_emitRowAtConst (M := M) (Smax := Smax) (S := S) (inH := 0) (j := 0) (rem := 0)
    (x := x) (out := out ++ r0) 1 (.fin 1) rfl (by omega) (by omega) (by omega) hx hSlt0 (by omega)
    (by omega) (B.trans a (Fin.mk 1 (by omega)))
    (fun q => by rw [hEnt.2.2]; dsimp only [Fin.val_mk]; rw [dite_right (by omega), dite_left rfl])
    (by rw [List.length_append] at hL2; exact hL2)
  have h2 : Runs5 (if ha : a.val < cfgAlpha M.numStates M.alphaSize + 1 then
      emitHistLetterRows M (Fin.mk a.val ha) else emitDelimRows M) Smax
      (mkSt5 x 0 S 0 0 (out ++ r0 ++ r1)) (mkSt5 x 0 S 0 0 (out ++ r0 ++ r1 ++ rest))
      (matBudget M S) := by
    by_cases ha : a.val < cfgAlpha M.numStates M.alphaSize + 1
    . rw [dite_left ha]
      have haEq : (Fin.mk (Fin.mk a.val ha).val (by omega) :
          Fin (cfgAlpha M.numStates M.alphaSize + 2)) = a := Fin.ext rfl
      have h := runs5_emitHistLetterRows (Smax := Smax) (out := out ++ r0 ++ r1) hS2 hSlt hx
        (Fin.mk a.val ha) (by dsimp only []; rw [haEq]; rw [List.length_append] at hL3; exact hL3)
      dsimp only [] at h; rw [haEq] at h; exact h
    . rw [dite_right ha]
      exact runs5_emitDelimRows (Smax := Smax) (out := out ++ r0 ++ r1) hS2 hSlt hx a ha
        (by rw [List.length_append] at hL3; exact hL3)
  have hspE : (mkSt5 x 0 S 0 0 (out ++ r0 ++ r1 ++ rest)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hL3
  have hAll := runs5_seq h0 (runs5_seq h1 (runs5_seq h2 (runs5_nil hspE)))
  have hcat : out ++ r0 ++ r1 ++ rest = out ++ (r0 ++ r1 ++ rest) := by
    simp only [List.append_assoc]
  rw [hcat] at hAll; exact runs5_mono (by omega) hAll

private theorem encodeUnary_length (k : Nat) : (encodeUnary k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [encodeUnary]; rw [List.length_cons, ih]

private theorem length_encodeFinList_eq (c : Nat) :
    forall (n : Nat) (f : Fin n -> List Bool),
    (forall i, (f i).length = c) -> (encodeFinList n f).length = n * c := by
  intro n; induction n with
  | zero => intro _ _; dsimp only [encodeFinList]; rw [List.length_nil, Nat.zero_mul]
  | succ n ih =>
    intro f hf; dsimp only [encodeFinList]
    rw [List.length_append, hf 0, ih (fun i => f i.succ) (fun i => hf i.succ), Nat.succ_mul]
    omega

private theorem encodeNMax_ite_len2 {p : Prop} [Decidable p] {a b : NMax}
    (ha : (encodeNMax a).length = 2) (hb : (encodeNMax b).length = 2) :
    (encodeNMax (if p then a else b)).length = 2 := by
  by_cases h : p
  . rw [ite_eq_left h]; exact ha
  . rw [ite_eq_right h]; exact hb

private theorem encodeNMax_dite_len2 {p : Prop} [Decidable p] {a : p -> NMax} {b : Not p -> NMax}
    (ha : forall hp, (encodeNMax (a hp)).length = 2)
    (hb : forall hnp, (encodeNMax (b hnp)).length = 2) :
    (encodeNMax (if h : p then a h else b h)).length = 2 := by
  by_cases h : p
  . rw [dite_left h]; exact ha h
  . rw [dite_right h]; exact hb h

private theorem hardPairBits_length_eq (M : DetTM) (c d : Nat) (x : List Bool) :
    let A := cfgAlpha M.numStates M.alphaSize
    let qB := histNFASize M (hardSpace c d x.length) + 1 + 1
    (hardPairBits M c d x).length =
      (A + 3) + 2 + (qB + 1) + 4 + (A + 2) * 2 + 4 * qB + (A + 2) * (qB * (qB * 2)) := by
  intro A qB
  let S := hardSpace c d x.length
  have hS2 : 2 <= S := (hardSpace_ge c d x.length).1
  let B := hardAutB M c d x
  have hEnt := hardAutB_entries M hS2 x
  have hBi : forall q : Fin qB, (encodeNMax (B.init q)).length = 2 := fun q => by
    dsimp only [B, hardAutB]; rw [hEnt.1]
    exact encodeNMax_dite_len2 (fun _ => rfl)
      (fun _ => encodeNMax_dite_len2 (fun _ => rfl) (fun _ => encodeNMax_ite_len2 rfl rfl))
  have hBf : forall q : Fin qB, (encodeNMax (B.final q)).length = 2 := fun q => by
    dsimp only [B, hardAutB]; rw [hEnt.2.1]
    exact encodeNMax_dite_len2 (fun _ => rfl)
      (fun _ => encodeNMax_dite_len2 (fun _ => rfl) (fun _ => encodeNMax_ite_len2 rfl rfl))
  have hBt : forall (a : Fin (A + 2)) (p q : Fin qB), (encodeNMax (B.trans a p q)).length = 2 :=
    fun a p q => by
      dsimp only [B, hardAutB]; rw [hEnt.2.2]
      exact encodeNMax_dite_len2 (fun _ => encodeNMax_ite_len2 rfl rfl)
        (fun _ => encodeNMax_dite_len2 (fun _ => encodeNMax_ite_len2 rfl rfl)
          (fun _ => encodeNMax_dite_len2
            (fun _ => encodeNMax_dite_len2 (fun _ => encodeNMax_ite_len2 rfl rfl) (fun _ => rfl))
            (fun _ => encodeNMax_ite_len2 (encodeNMax_ite_len2 rfl rfl) rfl)))
  have hAi : (encodeNMaxVec 1 (hardAutA M).init).length = 2 :=
    length_encodeFinList_eq 2 1 _ (fun _ => rfl)
  have hAf : (encodeNMaxVec 1 (hardAutA M).final).length = 2 :=
    length_encodeFinList_eq 2 1 _ (fun _ => rfl)
  have hAt : (encodeNMaxTrans (A + 2) 1 (hardAutA M).trans).length = (A + 2) * 2 :=
    length_encodeFinList_eq 2 (A + 2) _ (fun _ =>
      length_encodeFinList_eq 2 1 _ (fun _ => length_encodeFinList_eq 2 1 _ (fun _ => rfl)))
  have hBiv : (encodeNMaxVec qB B.init).length = qB * 2 :=
    length_encodeFinList_eq 2 qB _ hBi
  have hBfv : (encodeNMaxVec qB B.final).length = qB * 2 :=
    length_encodeFinList_eq 2 qB _ hBf
  have hBtv : (encodeNMaxTrans (A + 2) qB B.trans).length = (A + 2) * (qB * (qB * 2)) :=
    length_encodeFinList_eq (qB * (qB * 2)) (A + 2) _ (fun a =>
      length_encodeFinList_eq (qB * 2) qB _ (fun p =>
        length_encodeFinList_eq 2 qB _ (fun q => hBt a p q)))
  dsimp only [hardPairBits, encodeMaxPlusPair]
  simp only [List.length_append]
  rw [encodeUnary_length (A + 2), encodeUnary_length 1, encodeUnary_length qB,
      hAi, hAf, hAt, hBiv, hBfv, hBtv]
  omega

private def hardPairKq (A C : Nat) : Nat := 11 + C + A + 3

private def hardPairKy (A C : Nat) : Nat :=
  3 * A + 14 + 5 * hardPairKq A C + 2 * (A + 2) * (hardPairKq A C * hardPairKq A C)

private def hardPairKr (A C : Nat) : Nat :=
  4 * (11 + C + A + 2) + 8 * (A + 4) + 110

private def hardPairKm (A C : Nat) : Nat :=
  (20 + 2 * C + (A + 1) + 4) * (hardPairKr A C + 38) + 200

private def hardPairKt (A C c d : Nat) : Nat :=
  2 * (40 * Nat.max d 1 + 2 * c + 40) +
  (10 * (11 + C + A + 2) + 8 * (A + 4) + 240) +
  (A + 2) * (2 * hardPairKr A C + hardPairKm A C) + (2 * hardPairKy A C + 1)

private def hardPairPolyC (A C c d : Nat) : Nat :=
  (3 + hardPairKy A C + hardPairKt A C c d * (2 * hardPairKy A C + 6)) *
  ((2 * c + 2) * (2 * c + 2) * ((2 * c + 2) * (2 * c + 2)))

private theorem nat_mul_reassoc4 (a b x y : Nat) : (a * x) * (b * y) = (a * b) * (x * y) := by
  calc (a * x) * (b * y) = a * (x * (b * y)) := Nat.mul_assoc _ _ _
    _ = a * (b * (x * y)) := by rw [Nat.mul_left_comm x b y]
    _ = (a * b) * (x * y) := (Nat.mul_assoc _ _ _).symm

private theorem hardPairBits_poly_arith (A C c d nIn qB yLen R Bmat n : Nat)
    (hqBeq : qB = 11 + C + (A + 3) * hardSpace c d nIn)
    (hyEq : yLen = (A + 3) + 2 + (qB + 1) + 4 + (A + 2) * 2 + 4 * qB + (A + 2) * (qB * (qB * 2)))
    (hReq : R = 4 * (11 + C + A + 2) + hardSpace c d nIn * (8 * (A + 4) + 50) + 60)
    (hMeq : Bmat = (20 + 2 * C + hardSpace c d nIn * (A + 1 + 4)) * (R + 8 * hardSpace c d nIn + 30) +
      100 * hardSpace c d nIn + 100)
    (hnLe0 : n <= (40 * Nat.max d 1 + 2 * c + 40) * (hardSpace c d nIn * hardSpace c d nIn + 1) +
      ((10 * (11 + C + A + 2) + hardSpace c d nIn * (8 * (A + 4) + 120) + 120) +
        ((A + 2) * (2 * R + Bmat) + (2 * yLen + 1 + 0)))) :
    2 + n * (2 * (yLen + 1) + 4) + (yLen + 1) <=
      polyBound (hardPairPolyC A C c d) (4 * Nat.max d 1) nIn := by
  generalize hSdef : hardSpace c d nIn = S at hqBeq hReq hMeq hnLe0
  have hS1 : 1 <= S := by rw [<- hSdef]; have := (hardSpace_ge c d nIn).1; omega
  have hSsq1 : 1 <= S * S := Nat.mul_pos hS1 hS1
  have hSleSsq : S <= S * S := by
    have := Nat.mul_le_mul_left S hS1; rw [Nat.mul_one] at this; exact this
  have hqBLe : qB <= hardPairKq A C * S := by
    have h11 : 11 + C <= (11 + C) * S := by
      have := Nat.mul_le_mul_left (11 + C) hS1; rw [Nat.mul_one] at this; exact this
    have hsum : (11 + C) * S + (A + 3) * S = hardPairKq A C * S := by
      rw [<- Nat.add_mul]; rfl
    omega
  have hqBSq : qB * (qB * 2) <= 2 * (hardPairKq A C * hardPairKq A C) * (S * S) := by
    have hmul := Nat.mul_le_mul hqBLe hqBLe
    rw [nat_mul_reassoc4] at hmul
    have h2m : qB * (qB * 2) = 2 * (qB * qB) := by
      rw [Nat.mul_comm qB 2, <- Nat.mul_assoc, Nat.mul_comm qB 2, Nat.mul_assoc]
    rw [h2m, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hmul
  have hyLe : yLen <= hardPairKy A C * (S * S) := by
    have hc1 : (A + 3) + 2 + 1 + 4 + (A + 2) * 2 <= (3 * A + 14) * (S * S) := by
      have := Nat.mul_le_mul_left (3 * A + 14) hSsq1; rw [Nat.mul_one] at this; omega
    have hc2 : 5 * qB <= 5 * hardPairKq A C * (S * S) := by
      have h5q := Nat.mul_le_mul_left 5 hqBLe; rw [<- Nat.mul_assoc] at h5q
      exact Nat.le_trans h5q (Nat.mul_le_mul_left _ hSleSsq)
    have hc3 : (A + 2) * (qB * (qB * 2)) <=
        2 * (A + 2) * (hardPairKq A C * hardPairKq A C) * (S * S) := by
      have h := Nat.mul_le_mul_left (A + 2) hqBSq
      have hre : (A + 2) * (2 * (hardPairKq A C * hardPairKq A C) * (S * S)) =
          2 * (A + 2) * (hardPairKq A C * hardPairKq A C) * (S * S) := by
        calc (A + 2) * (2 * (hardPairKq A C * hardPairKq A C) * (S * S))
            = ((A + 2) * (2 * (hardPairKq A C * hardPairKq A C))) * (S * S) :=
              (Nat.mul_assoc _ _ _).symm
          _ = (2 * (A + 2) * (hardPairKq A C * hardPairKq A C)) * (S * S) := by
              rw [Nat.mul_left_comm (A + 2) 2, Nat.mul_assoc 2 (A + 2)]
      rw [<- hre]; exact h
    have hKyExp : hardPairKy A C * (S * S) =
        (3 * A + 14) * (S * S) + 5 * hardPairKq A C * (S * S) +
        2 * (A + 2) * (hardPairKq A C * hardPairKq A C) * (S * S) := by
      rw [hardPairKy, Nat.add_mul, Nat.add_mul]
    omega
  have hRowLe : R <= hardPairKr A C * S := by
    have h1' : 4 * (11 + C + A + 2) + 60 <= (4 * (11 + C + A + 2) + 60) * S := by
      have := Nat.mul_le_mul_left (4 * (11 + C + A + 2) + 60) hS1; rw [Nat.mul_one] at this; exact this
    have h2' : S * (8 * (A + 4) + 50) = (8 * (A + 4) + 50) * S := Nat.mul_comm _ _
    have h3' : (4 * (11 + C + A + 2) + 60) * S + (8 * (A + 4) + 50) * S = hardPairKr A C * S := by
      rw [<- Nat.add_mul]; congr 1; dsimp only [hardPairKr]; omega
    omega
  have hMatLe : Bmat <= hardPairKm A C * (S * S) := by
    have hf1 : 20 + 2 * C + S * (A + 1 + 4) <= (20 + 2 * C + (A + 1) + 4) * S := by
      have h1' : 20 + 2 * C <= (20 + 2 * C) * S := by
        have := Nat.mul_le_mul_left (20 + 2 * C) hS1; rw [Nat.mul_one] at this; exact this
      have h2' : S * (A + 1 + 4) = (A + 1 + 4) * S := Nat.mul_comm _ _
      have h3' : (20 + 2 * C) * S + (A + 1 + 4) * S = (20 + 2 * C + (A + 1) + 4) * S := by
        rw [<- Nat.add_mul]; exact congrArg (fun k => k * S) (by omega)
      omega
    have hf2 : R + 8 * S + 30 <= (hardPairKr A C + 38) * S := by
      have h30 : 30 <= 30 * S := by
        have := Nat.mul_le_mul_left 30 hS1; rw [Nat.mul_one] at this; exact this
      have hsum : hardPairKr A C * S + 8 * S + 30 * S = (hardPairKr A C + 38) * S := by
        rw [<- Nat.add_mul, <- Nat.add_mul]
      omega
    have hprod := Nat.mul_le_mul hf1 hf2
    rw [nat_mul_reassoc4] at hprod
    have htail : 100 * S + 100 <= 200 * (S * S) := by
      have h100a : 100 * S <= 100 * (S * S) := Nat.mul_le_mul_left 100 hSleSsq
      have h100b : 100 <= 100 * (S * S) := by
        have := Nat.mul_le_mul_left 100 hSsq1; rw [Nat.mul_one] at this; exact this
      have h200 : 100 * (S * S) + 100 * (S * S) = 200 * (S * S) := by rw [<- Nat.add_mul]
      omega
    have hKmExp : hardPairKm A C * (S * S) =
        (20 + 2 * C + (A + 1) + 4) * (hardPairKr A C + 38) * (S * S) + 200 * (S * S) := by
      rw [hardPairKm, Nat.add_mul]
    omega
  have hT1Le : (40 * Nat.max d 1 + 2 * c + 40) * (S * S + 1) <=
      2 * (40 * Nat.max d 1 + 2 * c + 40) * (S * S) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.two_mul ((40 * Nat.max d 1 + 2 * c + 40) * (S * S))]
    have h1' : 40 * Nat.max d 1 + 2 * c + 40 <= (40 * Nat.max d 1 + 2 * c + 40) * (S * S) := by
      have := Nat.mul_le_mul_left (40 * Nat.max d 1 + 2 * c + 40) hSsq1
      rw [Nat.mul_one] at this; exact this
    omega
  have hT2Le : 10 * (11 + C + A + 2) + S * (8 * (A + 4) + 120) + 120 <=
      (10 * (11 + C + A + 2) + 8 * (A + 4) + 240) * (S * S) := by
    have hc' : 10 * (11 + C + A + 2) + 120 <= (10 * (11 + C + A + 2) + 120) * (S * S) := by
      have := Nat.mul_le_mul_left (10 * (11 + C + A + 2) + 120) hSsq1
      rw [Nat.mul_one] at this; exact this
    have hs' : S * (8 * (A + 4) + 120) <= (8 * (A + 4) + 120) * (S * S) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hSleSsq
    have hsum : (10 * (11 + C + A + 2) + 120) * (S * S) + (8 * (A + 4) + 120) * (S * S) =
        (10 * (11 + C + A + 2) + 8 * (A + 4) + 240) * (S * S) := by
      rw [<- Nat.add_mul]; exact congrArg (fun k => k * (S * S)) (by omega)
    omega
  have hT3Le : (A + 2) * (2 * R + Bmat) <=
      (A + 2) * (2 * hardPairKr A C + hardPairKm A C) * (S * S) := by
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left (A + 2) ?_
    have h2r : 2 * R <= 2 * hardPairKr A C * (S * S) := by
      have := Nat.mul_le_mul_left 2 hRowLe; rw [<- Nat.mul_assoc] at this
      exact Nat.le_trans this (Nat.mul_le_mul_left _ hSleSsq)
    rw [Nat.add_mul]; omega
  have hT4Le : 2 * yLen + 1 <= (2 * hardPairKy A C + 1) * (S * S) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have := Nat.mul_le_mul_left 2 hyLe; omega
  have hnLe : n <= hardPairKt A C c d * (S * S) := by
    have hKtExp : hardPairKt A C c d * (S * S) =
        2 * (40 * Nat.max d 1 + 2 * c + 40) * (S * S) +
        (10 * (11 + C + A + 2) + 8 * (A + 4) + 240) * (S * S) +
        (A + 2) * (2 * hardPairKr A C + hardPairKm A C) * (S * S) +
        (2 * hardPairKy A C + 1) * (S * S) := by
      rw [hardPairKt, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  have h2Smax : 2 * (yLen + 1) + 4 <= (2 * hardPairKy A C + 6) * (S * S) := by
    have h6 : 6 <= 6 * (S * S) := by
      have := Nat.mul_le_mul_left 6 hSsq1; rw [Nat.mul_one] at this; exact this
    have h2y : 2 * yLen <= 2 * hardPairKy A C * (S * S) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hyLe
    rw [Nat.add_mul]; omega
  have hSsqLeS4 : S * S <= (S * S) * (S * S) := by
    have := Nat.mul_le_mul_left (S * S) hSsq1; rw [Nat.mul_one] at this; exact this
  have h1LeS4 : 1 <= (S * S) * (S * S) := Nat.le_trans hSsq1 hSsqLeS4
  have hProd := Nat.mul_le_mul hnLe h2Smax
  rw [nat_mul_reassoc4] at hProd
  have hFinal : 2 + n * (2 * (yLen + 1) + 4) + (yLen + 1) <=
      (3 + hardPairKy A C + hardPairKt A C c d * (2 * hardPairKy A C + 6)) * ((S * S) * (S * S)) := by
    have h3s : 3 <= 3 * ((S * S) * (S * S)) := by
      have := Nat.mul_le_mul_left 3 h1LeS4; rw [Nat.mul_one] at this; exact this
    have hys : yLen <= hardPairKy A C * ((S * S) * (S * S)) :=
      Nat.le_trans hyLe (Nat.mul_le_mul_left _ hSsqLeS4)
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hS4 : (S * S) * (S * S) =
      ((2 * c + 2) * (2 * c + 2) * ((2 * c + 2) * (2 * c + 2))) *
      (nIn + 1) ^ (4 * Nat.max d 1) := by
    rw [<- hSdef, hardSpace]
    have hsq : ((2 * c + 2) * (nIn + 1) ^ Nat.max d 1) * ((2 * c + 2) * (nIn + 1) ^ Nat.max d 1) =
        ((2 * c + 2) * (2 * c + 2)) * (nIn + 1) ^ (Nat.max d 1 + Nat.max d 1) := by
      rw [nat_mul_reassoc4, Nat.pow_add]
    have hd4 : (Nat.max d 1 + Nat.max d 1) + (Nat.max d 1 + Nat.max d 1) = 4 * Nat.max d 1 := by
      omega
    rw [hsq, nat_mul_reassoc4, <- Nat.pow_add, hd4]
  have hPoly : (3 + hardPairKy A C + hardPairKt A C c d * (2 * hardPairKy A C + 6)) *
      ((S * S) * (S * S)) <= polyBound (hardPairPolyC A C c d) (4 * Nat.max d 1) nIn := by
    rw [hS4, <- Nat.mul_assoc, <- hardPairPolyC]; dsimp only [polyBound]; omega
  exact Nat.le_trans hFinal hPoly

/-- Deterministic polynomial-time computability of the `[SM73]` -> `Lemma 3.5` -> `Proposition 3.4`
    reduction `hardPairBits M c d : List Bool -> List Bool`. -/
theorem hardPairBits_polyTime (M : DetTM) (c d : Nat) :
    PolyTimeComputable (hardPairBits M c d) := by
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  let body := seqList5 [
    computeHardSpace5 c d,
    emitHeaderAutAInitFinal M,
    seqFin5 (A + 2) (emitTransMatM M),
    rewind5 tOut5
  ]
  refine Exists.intro (compile5 (emitHardPairBitsProg M c d))
    (Exists.intro (hardPairPolyC A C c d) (Exists.intro (4 * Nat.max d 1) (fun x => ?_)))
  let S := hardSpace c d x.length
  let qB := histNFASize M S + 1 + 1
  let y := hardPairBits M c d x
  let Smax := y.length + 1
  have hSge := hardSpace_ge c d x.length
  have hS2 : 2 <= S := hSge.1
  have hxS : x.length + 1 <= S := hSge.2.1
  have hqBeq : qB = 11 + C + (A + 3) * S := histNFASize_eq M S
  have hyLen : y.length =
      (A + 3) + 2 + (qB + 1) + 4 + (A + 2) * 2 + 4 * qB + (A + 2) * (qB * (qB * 2)) :=
    hardPairBits_length_eq M c d x
  have hSltY : S + 1 < y.length := by
    have h1 : S <= (A + 3) * S := by
      have := Nat.mul_le_mul_right S (by omega : 1 <= A + 3); rw [Nat.one_mul] at this; exact this
    omega
  have hSltSmax : S + 1 < Smax := by omega
  have hxSmax : x.length <= Smax := by omega
  let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
  let pfx := encodeUnary (A + 2) ++ encodeUnary 1 ++ encodeUnary qB ++
    encodeNMaxVec 1 (hardAutA M).init ++ encodeNMaxVec 1 (hardAutA M).final ++
    encodeNMaxTrans (A + 2) 1 (hardAutA M).trans ++
    encodeNMaxVec qB B.init ++ encodeNMaxVec qB B.final
  let transBits := encodeFinList (A + 2) (fun a => encodeNMaxMat qB qB (B.trans a))
  have hySplit : y = pfx ++ transBits := by
    dsimp only [y, hardPairBits, encodeMaxPlusPair, encodeNMaxTrans, pfx, transBits, B, hardAutB]
  have hPfxLen : pfx.length < Smax := by
    have := congrArg List.length hySplit; rw [List.length_append] at this; omega
  have hTotLen : pfx.length + transBits.length < Smax := by
    have := congrArg List.length hySplit; rw [List.length_append] at this; omega
  have h1 := runs5_computeHardSpace5 (Smax := Smax) c d (x := x) (by omega)
  have h2 := runs5_emitHeaderAutAInitFinal (M := M) (Smax := Smax) (S := S) (x := x)
    hS2 (by omega) hxSmax hPfxLen
  have h3 := runs5_seqFin5 (Smax := Smax) (B := 2 * rowBudget M S + matBudget M S)
    (inH := 0) (S := S) (j := 0) (rem := 0) (x := x) hxSmax (by omega) (by omega) (by omega)
    (by omega) (A + 2) (emitTransMatM M) (fun a => encodeNMaxMat qB qB (B.trans a)) pfx hTotLen
    (fun a acc ha => runs5_emitTransMatM hS2 hSltSmax hxSmax a ha)
  rw [<- hySplit] at h3
  have hspY : (mkSt5 x 0 S 0 0 y).InSpace Smax :=
    mkSt5_inSpace (by omega) hxSmax (by omega) (by omega) (by omega) (by omega)
  have h4 := runs5_rewind5 (t := tOut5) (Smax := Smax) y.length (mkSt5 x 0 S 0 0 y) rfl hspY
  let stEnd := setHead5 (mkSt5 x 0 S 0 0 y) tOut5 0
  have hEndHeads : forall t : Fin 5, stEnd.heads t = 0 := fun t => by
    dsimp only [stEnd, setHead5, mkSt5, mk5]
    cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hEndOut : stEnd.tapes (Fin.mk 4 (by omega)) = initTape 3 (Nat.le_refl 3) y := rfl
  have hEndZero : forall (t : Fin 5) (i : Nat), y.length <= i -> (stEnd.tapes t i).val = 0 :=
    fun t i hi => by
      dsimp only [stEnd, setHead5, mkSt5, mk5]
      cases t with | mk tv htv => match tv with
      | 0 => exact initTape_of_ge (Nat.le_refl 3) x i (by omega)
      | 1 => change (unaryTape S i).val = 0; rw [unaryTape_ge (by omega)]
      | 2 => change (unaryTape 0 i).val = 0; rw [unaryTape_ge (Nat.zero_le i)]
      | 3 => change (unaryTape 0 i).val = 0; rw [unaryTape_ge (Nat.zero_le i)]
      | 4 => exact initTape_of_ge (Nat.le_refl 3) y i hi
      | _ + 5 => omega
  have hspEnd : stEnd.InSpace Smax :=
    And.intro (fun t => by rw [hEndHeads t]; omega) hspY.2
  have hAll : Runs5 body Smax (mkSt5 x 0 0 0 0 []) stEnd
      ((40 * Nat.max d 1 + 2 * c + 40) * (S * S + 1) +
        ((10 * (11 + C + A + 2) + S * (8 * (A + 4) + 120) + 120) +
          ((A + 2) * (2 * rowBudget M S + matBudget M S) + (2 * y.length + 1 + 0)))) :=
    runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_seq h4 (runs5_nil hspEnd))))
  cases exec5_append_done hAll with | intro n hn =>
  have hExec : Exec5 (emitHardPairBitsProg M c d) Smax n 0
      (initMState (k := 5) (by omega) (by omega) x) body.length stEnd := by
    rw [initMState_eq_mkSt5 x]; exact hn.2.1
  cases compile5_sound (emitHardPairBitsProg M c d) Smax n body.length x y stEnd
      (by omega) (by omega) hExec hn.2.2 hEndHeads hEndOut hEndZero with | intro t ht =>
  refine Exists.intro t (And.intro ?_ ht.2)
  exact Nat.le_trans ht.1
    (hardPairBits_poly_arith A C c d x.length qB y.length (rowBudget M S) (matBudget M S) n
      hqBeq hyLen rfl rfl hn.1)

/-- `SimplifiedBigOLang` is `PSPACE`-hard under deterministic polynomial-time many-one reductions. -/
theorem simplifiedBigOLang_isPSPACEHard : IsPSPACEHard SimplifiedBigOLang := by
  intro L hL
  cases inPSPACE_compl hL with | intro M hM =>
  cases hM with | intro c hc =>
  cases hc with | intro d hDec =>
  exact Exists.intro (hardPairBits M c d)
    (And.intro (hardPairBits_polyTime M c d) (fun x => (hardPairBits_iff M c d L hDec x).1))

/-- `BigOLang` is `PSPACE`-hard under deterministic polynomial-time many-one reductions. -/
theorem bigOLang_isPSPACEHard : IsPSPACEHard BigOLang := by
  intro L hL
  cases inPSPACE_compl hL with | intro M hM =>
  cases hM with | intro c hc =>
  cases hc with | intro d hDec =>
  exact Exists.intro (hardPairBits M c d)
    (And.intro (hardPairBits_polyTime M c d) (fun x => (hardPairBits_iff M c d L hDec x).2))

/-- Paper Theorem 3.2: the simplified Big-O problem (`A` deterministic, `B` total) is
    `PSPACE`-complete. -/
theorem thm3_2_simplified_bigO_isPSPACEComplete : IsPSPACEComplete SimplifiedBigOLang :=
  And.intro thm3_2_simplified_bigO_inPSPACE simplifiedBigOLang_isPSPACEHard

/-- Paper Theorem 3.1: the general Big-O problem for max-plus automata is `PSPACE`-complete. -/
theorem thm3_1_bigO_isPSPACEComplete : IsPSPACEComplete BigOLang :=
  And.intro thm3_1_bigO_inPSPACE bigOLang_isPSPACEHard

/-! ## Section 3: Unified `DaviaudPT25BigOPSPACEAtlas` Theorem -/

/-- Unified formalization atlas for Daviaud, Purser, and Tcheng (2025), *"The Big-O Problem for
    Max-Plus Automata is Decidable (PSPACE-Complete)"* (*LMCS* 21(3):3:1-3:35), packaging
    Theorems 3.1, 3.2, 5.1, 5.3, 5.4, 6.1 (Kufleitner forest + word factorization tree), and 10.6,
    Propositions 3.3, 3.4, 7.1, 8.1, 9.1, 10.4, 10.7, and 10.8, Lemma 3.5, Savitch's theorem
    (`NPSPACE <= PSPACE`), and the Section 1 Running Example (`Figure 1`). -/
theorem DaviaudPT25BigOPSPACEAtlas :
    IsPSPACEComplete BigOLang /\
    IsPSPACEComplete SimplifiedBigOLang /\
    (InPSPACE SimplifiedBigOLang -> InPSPACE BigOLang) /\
    (forall {sigmaSize qASize qBSize : Nat}
      (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
      let A' := clampAut (MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero (clampAut A)))
      let B' := MaxPlusAutomaton.detReduceB (qASize + 1) (MaxPlusAutomaton.totalizeZero (clampAut B))
      A'.IsDeterministic /\ B'.IsTotal /\
      (MaxPlusAutomaton.BigO A B <-> (MaxPlusAutomaton.DomSub A B /\ MaxPlusAutomaton.BigO A' B'))) /\
    (forall {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize),
      N.IsCofinite <-> MaxPlusAutomaton.BigO (NFA.lenAut sigmaSize) (NFA.countOrZeroAut N)) /\
    (forall {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize),
      (N.IsUniversal <-> N.univToCof.IsCofinite) /\
      (N.IsCofinite <-> forall w, 2 ^ qSize <= w.length -> N.accepts w = true)) /\
    (forall {sigmaSize qASize qBSize : Nat}
      (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize),
      let A' := MaxPlusAutomaton.detReduceA (MaxPlusAutomaton.totalizeZero A)
      let B' := MaxPlusAutomaton.detReduceB (qASize + 1) (MaxPlusAutomaton.totalizeZero B)
      (MaxPlusAutomaton.BigO A B <->
        (MaxPlusAutomaton.DomSub A B /\
         Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsTractableWitness A' B' g))) /\
      (MaxPlusAutomaton.BigO A B <->
        (MaxPlusAutomaton.DomSub A B /\
         Not (exists g : SemigroupElem (qASize + 2) (qBSize + 1) Omega, IsWitness A' B' g)))) /\
    (forall {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize},
      A.IsDeterministic -> B.IsTotal ->
      (MaxPlusAutomaton.BigO A B <->
        Not (exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g)) /\
      (MaxPlusAutomaton.BigO A B <->
        Not (exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g))) /\
    (forall {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize},
      A.IsDeterministic -> B.IsTotal ->
      let P1 := Not (MaxPlusAutomaton.BigO A B)
      let P2 := exists g : SemigroupElem qASize qBSize Omega, IsWitness A B g
      let P3 := exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g
      let P4 := exists (a : Fin sigmaSize) (as : List (Fin sigmaSize)) (t : WordFactTree sigmaSize qASize),
        ValidWordFactTree A B t /\ wordTreeWord t = a :: as /\
        Not (A.init (wordTreeSrc t) = NMax.negInf) /\
        Not (A.final (wordTreeDst t) = NMax.negInf) /\
        wordTreeHeight t <= 3 * mBarABCard A B /\
        HasFault B (rootContributors B (wordTreeMat B t)) t
      (P1 <-> P2) /\ (P2 <-> P3) /\ (P3 <-> P4) /\ (P1 <-> P4)) /\
    (forall {S : Type} (F : FinSemigroup S) (a : S) (as : List S),
      exists t : FactTree S, ValidTree F t (prodNE F a as) /\
        treeHeight t <= 3 * F.elems.length - 1 /\ treeYield t = a :: as) /\
    (forall {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} (B : MaxPlusAutomaton sigmaSize qBSize),
      A.IsDeterministic ->
      forall (a : Fin sigmaSize) (as : List (Fin sigmaSize)),
        Not (A.eval (a :: as) = NMax.negInf) ->
        exists t : WordFactTree sigmaSize qASize,
          ValidWordFactTree A B t /\
          wordTreeWord t = a :: as /\
          Not (A.init (wordTreeSrc t) = NMax.negInf) /\
          Not (A.final (wordTreeDst t) = NMax.negInf) /\
          A.eval (a :: as) =
            NMax.add (A.init (wordTreeSrc t))
              (NMax.add (NMax.fin (wordTreeValA t)) (A.final (wordTreeDst t))) /\
          wordTreeHeight t <= 3 * mBarABCard A B - 1) /\
    (forall {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize},
      A.IsDeterministic -> B.IsTotal ->
      (forall (a : Fin sigmaSize) (as : List (Fin sigmaSize)) (t : WordFactTree sigmaSize qASize),
        ValidWordFactTree A B t -> wordTreeWord t = a :: as ->
        Not (A.init (wordTreeSrc t) = NMax.negInf) ->
        Not (A.final (wordTreeDst t) = NMax.negInf) ->
        wordTreeHeight t <= 3 * mBarABCard A B - 1 ->
        Not (HasFault B (rootContributors B (wordTreeMat B t)) t)) ->
      MaxPlusAutomaton.BigO A B) /\
    (forall {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize},
      B.IsTotal ->
      forall {t : WordFactTree sigmaSize qASize},
        ValidWordFactTree A B t ->
        Not (A.init (wordTreeSrc t) = NMax.negInf) ->
        Not (A.final (wordTreeDst t) = NMax.negInf) ->
        wordTreeHeight t <= 3 * mBarABCard A B ->
        HasFault B (rootContributors B (wordTreeMat B t)) t ->
        exists g : SemigroupElem qASize qBSize Omega, IsTractableWitness A B g) /\
    (forall {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize},
      A.IsDeterministic -> B.IsTotal ->
      forall {g : SemigroupElem qASize qBSize Omega},
        IsWitness A B g -> Not (MaxPlusAutomaton.BigO A B)) /\
    (forall {sigmaSize qASize qBSize : Nat}
      (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
      (n : Nat) (s : SharpFlatExpr sigmaSize qASize),
      exprHeight s <= n -> IsWitness A B (evalExpr A B s) ->
      exists k : Nat, exists g' : SemigroupElem qASize qBSize Omega,
        k + 1 <= n /\ TractableShape A B k g' /\ IsWitness A B g') /\
    (forall (n : Nat), 1 <= n ->
      (autAn n).IsDeterministic /\ (autBn n).IsTotal /\
      (exists s : SharpFlatExpr n 1,
        exprHeight s = n /\
        IsTractableWitness (autAn n) (autBn n) (evalExpr (autAn n) (autBn n) s)) /\
      (forall s : SharpFlatExpr n 1, exprHeight s < n ->
        Not (IsWitness (autAn n) (autBn n) (evalExpr (autAn n) (autBn n) s)))) /\
    (forall (n : Nat) (hn : 1 <= n),
      exprHeight (witnessExprAnBn n hn) = n /\
      TractableShape (autAn n) (autBn n) (n - 1) (evalExpr (autAn n) (autBn n) (witnessExprAnBn n hn)) /\
      IsTractableWitness (autAn n) (autBn n) (evalExpr (autAn n) (autBn n) (witnessExprAnBn n hn))) /\
    (forall (n : Nat), 2 <= n ->
      forall (g : SemigroupElem 1 (bnStates n) Omega),
        TractableShape (autAn n) (autBn n) (n - 2) g -> Not (IsWitness (autAn n) (autBn n) g)) /\
    (forall (L : Lang), InNPSPACE L -> InPSPACE L) /\
    (runExA.IsDeterministic /\ runExB.IsTotal /\
      (forall w : List (Fin 2), runExA.eval w = NMax.fin w.length) /\
      (forall w : List (Fin 2), runExB.eval w = NMax.fin (Nat.max (maxBlockA w) (countB w))) /\
      (forall w : List (Fin 2), runExB.eval w = (autBn 2).eval w) /\
      Not (MaxPlusAutomaton.BigO runExA runExB) /\
      MaxPlusAutomaton.BigO runExB runExA /\
      (forall w : List (Fin 2),
        exists na nb : Nat,
          runExA.eval w = NMax.fin na /\ runExB.eval w = NMax.fin nb /\ na <= (nb + 2) * nb) /\
      (let w : List (Fin 2) := [runExLetterA, runExLetterB, runExLetterA]
       runExA.eval w = NMax.fin 3 /\ runExB.eval w = NMax.fin 1 /\
       Not (3 <= (1 + 1) * 1) /\ 3 <= (1 + 2) * 1)) :=
  And.intro thm3_1_bigO_isPSPACEComplete
  (And.intro thm3_2_simplified_bigO_isPSPACEComplete
  (And.intro prop3_3_pspace_reduction
  (And.intro (fun A B => prop3_3_clamp_equiv A B)
  (And.intro (fun N => prop3_4_bigO N)
  (And.intro (fun N => And.intro (lem3_5_cofinite N) (NFA.lem3_5_cofinite N))
  (And.intro (fun A B => thm5_1_unrestricted_bigO A B)
  (And.intro (fun hDet hB => thm5_3_tractable_iff hDet hB)
  (And.intro (fun hDet hB => thm5_4_equivalences hDet hB)
  (And.intro (fun F a as => kuf08_factorization_forest_exists F a as)
  (And.intro (fun B hDet a as hfin => thm6_1_word_factorization_tree hDet B a as hfin)
  (And.intro (fun hDet hB hnf => prop7_1_no_fault_bigO hDet hB hnf)
  (And.intro (fun {_ _ _ _ _} hB {_} hv hi hf hht hfault => prop8_1_fault_tractable_witness hB hv hi hf hht hfault)
  (And.intro (fun {_ _ _ _ _} hDet hB {_} hw => prop9_1_witness_not_bigO hDet hB hw)
  (And.intro (fun A B n s hh hw => prop10_4_tractable_of_height A B n s hh hw)
  (And.intro (fun n hn => thm10_6_height_hierarchy n hn)
  (And.intro (fun n hn => prop10_7_height_n_witness n hn)
  (And.intro (fun n hn g hts => prop10_8_no_tractable_witness_pred n hn g hts)
  (And.intro (fun _ hL => npspace_subset_pspace hL)
    (And.intro runExA_isDeterministic
    (And.intro runExB_isTotal
    (And.intro runExA_eval
    (And.intro runExB_eval
    (And.intro runExB_eval_eq_autBn2
    (And.intro runEx_not_bigO
    (And.intro runEx_reverse_bigO
    (And.intro runEx_quad_dominated runEx_paper_bound_erratum))))))))))))))))))))))))))

end PNP.DaviaudPT25

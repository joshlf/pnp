/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25SharpingCore

/-!
# Word Factorization Trees, Contributors, and Faults

This module develops Section 6 of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Deterministic Run Paths and Step Extraction (Section 1):**
   - `det_evalMat_unique`, `det_eval_eq_of_path`, `det_evalMat_append`, `exists_eval_path`,
     `RunStep`, `StepValid`, `ChainValid`, `AllStepsValid`, and `extract_runSteps_of_evalMat`.
2. **Word Factorization Trees and Kufleitner Lifting (Section 2):**
   - `WordFactTree` (`leaf`, `bin`, `idem c0 c1 c2 cs` enforcing arity `>= 3`),
     `ValidWordFactTree`, `wordTreeValB_eq_evalMat`, `validWordFactTree_evalMat_A`,
     `validWordFactTree_alpha_inMBarAB`, `liftFactTree`, and `thm6_1_word_factorization_tree`
     establishing height `<= 3 * mBarABCard A B - 1`.
3. **Contributors and Non-Emptiness (Section 3):**
   - `ContribMatrix`, `rootContributors`, `contribBinLeft`, `contribBinRight`, `contribIdemMid`,
     `ContribValid`, and constructive pigeonhole (`d = qBSize + 3`) proof
     `prop6_2_contributors_nonempty`.
4. **Middle-Child Splitting and Faults (Section 4):**
   - `splitMiddleAndLast`, `IsFaultNode`, and inductive `HasFault`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Deterministic Paths and Run-Step Extraction -/

/-- A single transition step `(letter, src, wt, dst)` along a path in `A`. -/
structure RunStep (sigmaSize qASize : Nat) : Type where
  -- Input alphabet letter read on this transition.
  letter : Fin sigmaSize
  -- Source state in `A`.
  src : Fin qASize
  -- Transition weight in `A`.
  wt : Nat
  -- Target state in `A`.
  dst : Fin qASize
  deriving DecidableEq

namespace MaxPlusAutomaton

private theorem evalMat_cons_entry {sigmaSize qSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qSize) (a : Fin sigmaSize) (w : List (Fin sigmaSize))
    (p q : Fin qSize) :
    A.evalMat (a :: w) p q =
      finMax qSize srNMax.bot srNMax.join
        (fun r => NMax.add (A.trans a p r) (A.evalMat w r q)) := rfl

private theorem nmax_add_ne_negInf {x y : NMax} (h : Not (NMax.add x y = NMax.negInf)) :
    Not (x = NMax.negInf) /\ Not (y = NMax.negInf) := by
  cases x with
  | negInf => exact False.elim (h rfl)
  | fin _ => cases y with
    | negInf => exact False.elim (h rfl)
    | fin _ => exact And.intro (fun hx => by cases hx) (fun hy => by cases hy)

/-- Uniqueness of target state in `A.evalMat w p q` when `A` is deterministic. -/
theorem det_evalMat_unique {sigmaSize qASize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    (w : List (Fin sigmaSize)) (p q1 q2 : Fin qASize)
    (h1 : Not (A.evalMat w p q1 = NMax.negInf))
    (h2 : Not (A.evalMat w p q2 = NMax.negInf)) : q1 = q2 := by
  induction w generalizing p with
  | nil =>
    dsimp only [evalMat, Mat.idMat, srNMax] at h1 h2
    by_cases hp1 : p = q1
    . by_cases hp2 : p = q2
      . exact hp1.symm.trans hp2
      . rw [ite_eq_right hp2] at h2; exact absurd rfl h2
    . rw [ite_eq_right hp1] at h1; exact absurd rfl h1
  | cons a w ih =>
    rw [evalMat_cons_entry] at h1 h2
    cases exists_eq_finMax srNMax p.pos
        (fun r => NMax.add (A.trans a p r) (A.evalMat w r q1)) with | intro r1 hr1 =>
    cases exists_eq_finMax srNMax p.pos
        (fun r => NMax.add (A.trans a p r) (A.evalMat w r q2)) with | intro r2 hr2 =>
    change finMax qASize srNMax.bot srNMax.join
      (fun r => NMax.add (A.trans a p r) (A.evalMat w r q1)) = _ at hr1
    change finMax qASize srNMax.bot srNMax.join
      (fun r => NMax.add (A.trans a p r) (A.evalMat w r q2)) = _ at hr2
    rw [hr1] at h1
    rw [hr2] at h2
    have h1p := nmax_add_ne_negInf h1
    have h2p := nmax_add_ne_negInf h2
    have hreq : r1 = r2 := hDet.2 a p r1 r2 h1p.1 h2p.1
    rw [hreq] at h1p
    exact ih r2 h1p.2 h2p.2

/-- Determinism pins `A.eval w` to the unique finite `(init p, evalMat w p q, final q)` path. -/
theorem det_eval_eq_of_path {sigmaSize qASize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    (w : List (Fin sigmaSize)) (p q : Fin qASize)
    (hp : Not (A.init p = NMax.negInf))
    (hw : Not (A.evalMat w p q = NMax.negInf)) :
    A.eval w = NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q)) := by
  dsimp only [eval]
  change finMax qASize srNMax.bot srNMax.join (fun p' => finMax qASize srNMax.bot srNMax.join
    (fun q' => NMax.add (A.init p') (NMax.add (A.evalMat w p' q') (A.final q')))) = _
  apply NMax.le_antisymm
  . refine finMax_le srNMax _ _ (fun p' => finMax_le srNMax _ _ (fun q' => ?_))
    by_cases hp' : p' = p
    . rw [hp']
      by_cases hq' : q' = q
      . rw [hq']; exact NMax.le_refl _
      . by_cases hnw : A.evalMat w p q' = NMax.negInf
        . rw [hnw]
          change NMax.le (NMax.add (A.init p) (NMax.add NMax.negInf (A.final q'))) _
          have hbot : NMax.add (A.init p) (NMax.add NMax.negInf (A.final q')) = NMax.negInf := by
            cases A.init p <;> cases A.final q' <;> rfl
          rw [hbot]; trivial
        . exact absurd (det_evalMat_unique hDet w p q' q hnw hw) hq'
    . by_cases hni : A.init p' = NMax.negInf
      . rw [hni]; trivial
      . exact absurd (hDet.1 p' p hni hp) hp'
  . refine NMax.le_trans ?_ (le_finMax srNMax _ p)
    exact le_finMax srNMax (fun q' => NMax.add (A.init p) (NMax.add (A.evalMat w p q') (A.final q'))) q

/-- Concatenation along a deterministic transition path adds the path weights. -/
theorem det_evalMat_append {sigmaSize qASize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    (u v : List (Fin sigmaSize)) (p r q : Fin qASize) (xu xv : Nat)
    (hu : A.evalMat u p r = NMax.fin xu) (hv : A.evalMat v r q = NMax.fin xv) :
    A.evalMat (u ++ v) p q = NMax.fin (xu + xv) := by
  rw [evalMat_append]
  apply NMax.le_antisymm
  . refine Mat.mul_le_entry srNMax _ _ p q _ (fun k => ?_)
    by_cases hk : k = r
    . rw [hk, hu, hv]; exact Nat.le_refl _
    . by_cases hnk : A.evalMat u p k = NMax.negInf
      . rw [hnk]; trivial
      . exact absurd (det_evalMat_unique hDet u p k r hnk (by rw [hu]; intro h; cases h)) hk
  . refine NMax.le_trans ?_ (Mat.add_le_mul srNMax (A.evalMat u) (A.evalMat v) p r q)
    rw [hu, hv]; exact Nat.le_refl _

/-- Any word with `A.eval w != NMax.negInf` admits an accepting `(p, q)` path attaining `A.eval w`. -/
theorem exists_eval_path {sigmaSize qASize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (w : List (Fin sigmaSize))
    (hfin : Not (A.eval w = NMax.negInf)) :
    exists p q : Fin qASize,
      Not (A.init p = NMax.negInf) /\
      Not (A.evalMat w p q = NMax.negInf) /\
      Not (A.final q = NMax.negInf) /\
      A.eval w = NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q)) := by
  have hqA : 0 < qASize := by
    cases hq : qASize with
    | zero =>
      exfalso; apply hfin
      subst hq; rfl
    | succ n => exact Nat.succ_pos n
  dsimp only [eval] at hfin |-
  change Not (finMax qASize srNMax.bot srNMax.join (fun p => finMax qASize srNMax.bot srNMax.join
    (fun q => NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q)))) = NMax.negInf) at hfin
  cases exists_eq_finMax srNMax hqA (fun p => finMax qASize srNMax.bot srNMax.join
      (fun q => NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q)))) with | intro p hp =>
  cases exists_eq_finMax srNMax hqA
      (fun q => NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q))) with | intro q hq =>
  have heq : finMax qASize srNMax.bot srNMax.join (fun p' => finMax qASize srNMax.bot srNMax.join
      (fun q' => NMax.add (A.init p') (NMax.add (A.evalMat w p' q') (A.final q')))) =
      NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q)) := hp.trans hq
  rw [heq] at hfin
  have h1 := nmax_add_ne_negInf hfin
  have h2 := nmax_add_ne_negInf h1.2
  exact Exists.intro p (Exists.intro q (And.intro h1.1 (And.intro h2.1 (And.intro h2.2 (hp.trans hq)))))

end MaxPlusAutomaton

/-- Validity of a single `RunStep` against transition matrix `A.trans`. -/
def StepValid {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (s : RunStep sigmaSize qASize) : Prop :=
  A.trans s.letter s.src s.dst = NMax.fin s.wt

/-- Pointwise validity across all steps in a list. -/
def AllStepsValid {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (steps : List (RunStep sigmaSize qASize)) : Prop :=
  forall s, MemL s steps -> StepValid A s

/-- Consecutive state-chaining invariant (`s1.dst = s2.src`) along a step list. -/
def ChainValid {sigmaSize qASize : Nat} : List (RunStep sigmaSize qASize) -> Prop
  | [] => True
  | [_] => True
  | s1 :: s2 :: rest => s1.dst = s2.src /\ ChainValid (s2 :: rest)

/-- Last element of a nonempty list `hd :: tl`. -/
def lastStep {alpha : Type} (hd : alpha) : List alpha -> alpha
  | [] => hd
  | x :: xs => lastStep x xs

/-- Sum of `RunStep.wt` across a list of steps. -/
def sumStepWt {sigmaSize qASize : Nat} : List (RunStep sigmaSize qASize) -> Nat
  | [] => 0
  | s :: ss => s.wt + sumStepWt ss

private theorem sumStepWt_append {sigmaSize qASize : Nat}
    (xs ys : List (RunStep sigmaSize qASize)) :
    sumStepWt (xs ++ ys) = sumStepWt xs + sumStepWt ys := by
  induction xs with
  | nil => simp [sumStepWt]
  | cons s xs ih => simp only [List.cons_append, sumStepWt, ih, Nat.add_assoc]

private theorem allStepsValid_append_iff {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (xs ys : List (RunStep sigmaSize qASize)) :
    AllStepsValid A (xs ++ ys) <-> AllStepsValid A xs /\ AllStepsValid A ys := by
  constructor
  . intro h
    exact And.intro (fun s hs => h s (List.mem_append.mpr (Or.inl hs)))
      (fun s hs => h s (List.mem_append.mpr (Or.inr hs)))
  . intro h s hs
    cases List.mem_append.mp hs with
    | inl hl => exact h.1 s hl
    | inr hr => exact h.2 s hr

private theorem chainValid_append_ne {sigmaSize qASize : Nat}
    {x y : RunStep sigmaSize qASize} {xs ys : List (RunStep sigmaSize qASize)}
    (h : ChainValid ((x :: xs) ++ (y :: ys))) :
    ChainValid (x :: xs) /\ ChainValid (y :: ys) /\ (lastStep x xs).dst = y.src := by
  induction xs generalizing x with
  | nil =>
    simp only [List.cons_append, List.nil_append] at h
    exact And.intro trivial (And.intro h.2 h.1)
  | cons x1 xs ih =>
    simp only [List.cons_append] at h
    have hsub := ih h.2
    exact And.intro (And.intro h.1 hsub.1) (And.intro hsub.2.1 hsub.2.2)

private theorem chainValid_of_split {sigmaSize qASize : Nat}
    (xs ys : List (RunStep sigmaSize qASize)) (h : ChainValid (xs ++ ys)) :
    ChainValid xs /\ ChainValid ys := by
  cases xs with
  | nil => exact And.intro trivial h
  | cons x xs' =>
    cases ys with
    | nil => rw [List.append_nil] at h; exact And.intro h trivial
    | cons y ys' =>
      have hc := chainValid_append_ne h
      exact And.intro hc.1 hc.2.1

private theorem lastStep_append_ne {alpha : Type} (x y : alpha) (xs ys : List alpha) :
    lastStep x (xs ++ y :: ys) = lastStep y ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons x1 xs ih => exact ih x1

private theorem lastStep_mem {alpha : Type} (hd : alpha) (tl : List alpha) :
    MemL (lastStep hd tl) (hd :: tl) := by
  induction tl generalizing hd with
  | nil => exact List.mem_cons_self
  | cons x xs ih => exact List.mem_cons_of_mem hd (ih x)

private theorem det_evalMat_of_steps {sigmaSize qASize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic) :
    forall (ss : List (RunStep sigmaSize qASize)) (s : RunStep sigmaSize qASize),
      AllStepsValid A (s :: ss) -> ChainValid (s :: ss) ->
      A.evalMat ((s :: ss).map RunStep.letter) s.src (lastStep s ss).dst =
        NMax.fin (sumStepWt (s :: ss)) := by
  intro ss
  induction ss with
  | nil =>
    intro s hv _
    dsimp only [List.map, lastStep, sumStepWt]
    rw [MaxPlusAutomaton.evalMat_singleton, Nat.add_zero]
    exact hv s List.mem_cons_self
  | cons s1 ss ih =>
    intro s hv hc
    have hs : StepValid A s := hv s List.mem_cons_self
    have hv1 : AllStepsValid A (s1 :: ss) := fun t ht => hv t (List.mem_cons_of_mem s ht)
    have hsub := ih s1 hv1 hc.2
    have hone : A.evalMat [s.letter] s.src s1.src = NMax.fin s.wt := by
      rw [MaxPlusAutomaton.evalMat_singleton, <- hc.1]
      exact hs
    have hcon := MaxPlusAutomaton.det_evalMat_append hDet [s.letter] ((s1 :: ss).map RunStep.letter)
      s.src s1.src (lastStep s1 ss).dst s.wt (sumStepWt (s1 :: ss)) hone hsub
    exact hcon

/-- Extracts an accepting chain of `RunStep`s witnessing a finite `A.evalMat (a :: as) p q`. -/
theorem extract_runSteps_of_evalMat {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (a : Fin sigmaSize) (as : List (Fin sigmaSize))
    (p q : Fin qASize) (hfin : Not (A.evalMat (a :: as) p q = NMax.negInf)) :
    exists s : RunStep sigmaSize qASize, exists ss : List (RunStep sigmaSize qASize),
      s.src = p /\ (lastStep s ss).dst = q /\
      (s :: ss).map RunStep.letter = a :: as /\
      AllStepsValid A (s :: ss) /\ ChainValid (s :: ss) /\
      NMax.fin (sumStepWt (s :: ss)) = A.evalMat (a :: as) p q := by
  induction as generalizing a p with
  | nil =>
    rw [MaxPlusAutomaton.evalMat_singleton] at hfin |-
    cases htr : A.trans a p q with
    | negInf => exact absurd htr hfin
    | fin wt =>
      let s : RunStep sigmaSize qASize := RunStep.mk a p wt q
      refine Exists.intro s (Exists.intro [] (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro ?_ (And.intro trivial ?_))))))
      . intro s' hs'
        cases List.mem_singleton.mp hs'
        exact htr
      . dsimp only [sumStepWt, s]; rw [Nat.add_zero]
  | cons b bs ih =>
    change Not (finMax qASize srNMax.bot srNMax.join
      (fun r => NMax.add (A.trans a p r) (A.evalMat (b :: bs) r q)) = NMax.negInf) at hfin
    cases exists_eq_finMax srNMax p.pos
        (fun r => NMax.add (A.trans a p r) (A.evalMat (b :: bs) r q)) with | intro r hr =>
    have hfin' := hfin
    rw [hr] at hfin'
    cases htr : A.trans a p r with
    | negInf => rw [htr] at hfin'; exact absurd rfl hfin'
    | fin wt =>
      have hrest : Not (A.evalMat (b :: bs) r q = NMax.negInf) := by
        intro h0; rw [htr, h0] at hfin'; exact hfin' rfl
      cases ih b r hrest with | intro s1 hs1 => cases hs1 with | intro ss1 hs2 =>
      let s0 : RunStep sigmaSize qASize := RunStep.mk a p wt r
      refine Exists.intro s0 (Exists.intro (s1 :: ss1) (And.intro rfl (And.intro hs2.2.1
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
      . simp only [List.map_cons, hs2.2.2.1]; rfl
      . intro s' hs'
        cases List.mem_cons.mp hs' with
        | inl heq => rw [heq]; exact htr
        | inr htail => exact hs2.2.2.2.1 s' htail
      . exact And.intro hs2.1.symm hs2.2.2.2.2.1
      . change NMax.fin (wt + sumStepWt (s1 :: ss1)) = _
        have hwt : NMax.fin (wt + sumStepWt (s1 :: ss1)) =
            NMax.add (NMax.fin wt) (NMax.fin (sumStepWt (s1 :: ss1))) := rfl
        rw [hwt, hs2.2.2.2.2.2, <- htr]
        exact hr.symm

/-! ## Section 2: Word Factorization Trees and Kufleitner Lifting (`Theorem 6.1`) -/

/-- Ordered factorization tree over `RunStep` leaves with binary and `>= 3`-ary idempotent nodes. -/
inductive WordFactTree (sigmaSize qASize : Nat) : Type where
  | leaf (step : RunStep sigmaSize qASize)
  | bin (l r : WordFactTree sigmaSize qASize)
  | idem (c0 c1 c2 : WordFactTree sigmaSize qASize) (cs : List (WordFactTree sigmaSize qASize))

mutual
  /-- Height of a `WordFactTree` (`leaf` has height `0`). -/
  def wordTreeHeight {sigmaSize qASize : Nat} : WordFactTree sigmaSize qASize -> Nat
    | .leaf _ => 0
    | .bin l r => Nat.max (wordTreeHeight l) (wordTreeHeight r) + 1
    | .idem c0 c1 c2 cs =>
        Nat.max (wordTreeHeight c0)
          (Nat.max (wordTreeHeight c1)
            (Nat.max (wordTreeHeight c2) (wordTreeListMaxHeight cs))) + 1

  /-- Maximum height over a list of `WordFactTree` subtrees. -/
  def wordTreeListMaxHeight {sigmaSize qASize : Nat} :
      List (WordFactTree sigmaSize qASize) -> Nat
    | [] => 0
    | c :: cs => Nat.max (wordTreeHeight c) (wordTreeListMaxHeight cs)
end

mutual
  /-- Leaf `RunStep` sequence yielded by a `WordFactTree`. -/
  def wordTreeSteps {sigmaSize qASize : Nat} :
      WordFactTree sigmaSize qASize -> List (RunStep sigmaSize qASize)
    | .leaf s => [s]
    | .bin l r => wordTreeSteps l ++ wordTreeSteps r
    | .idem c0 c1 c2 cs =>
        wordTreeSteps c0 ++ wordTreeSteps c1 ++ wordTreeSteps c2 ++ wordTreeListSteps cs

  /-- Concatenated `RunStep` sequences across a list of `WordFactTree` children. -/
  def wordTreeListSteps {sigmaSize qASize : Nat} :
      List (WordFactTree sigmaSize qASize) -> List (RunStep sigmaSize qASize)
    | [] => []
    | c :: cs => wordTreeSteps c ++ wordTreeListSteps cs
end

/-- Input word yielded by a `WordFactTree`. -/
def wordTreeWord {sigmaSize qASize : Nat} (t : WordFactTree sigmaSize qASize) :
    List (Fin sigmaSize) :=
  (wordTreeSteps t).map RunStep.letter

/-- Total path weight in `A` accumulated over the leaves of `t`. -/
def wordTreeValA {sigmaSize qASize : Nat} (t : WordFactTree sigmaSize qASize) : Nat :=
  sumStepWt (wordTreeSteps t)

/-- Leftmost source state in `A` of a `WordFactTree`. -/
def wordTreeSrc {sigmaSize qASize : Nat} : WordFactTree sigmaSize qASize -> Fin qASize
  | .leaf s => s.src
  | .bin l _ => wordTreeSrc l
  | .idem c0 _ _ _ => wordTreeSrc c0

mutual
  /-- Rightmost target state in `A` of a `WordFactTree`. -/
  def wordTreeDst {sigmaSize qASize : Nat} : WordFactTree sigmaSize qASize -> Fin qASize
    | .leaf s => s.dst
    | .bin _ r => wordTreeDst r
    | .idem _ _ c2 cs => Option.elim (wordTreeListDst cs) (wordTreeDst c2) id

  /-- Target state of the last tree in a list, or `none` if empty. -/
  def wordTreeListDst {sigmaSize qASize : Nat} :
      List (WordFactTree sigmaSize qASize) -> Option (Fin qASize)
    | [] => none
    | d :: ds => some (Option.elim (wordTreeListDst ds) (wordTreeDst d) id)
end

private theorem wordTreeListDst_eq_lastStep {sigmaSize qASize : Nat}
    (cur : WordFactTree sigmaSize qASize) (ds : List (WordFactTree sigmaSize qASize)) :
    Option.elim (wordTreeListDst ds) (wordTreeDst cur) id = wordTreeDst (lastStep cur ds) := by
  induction ds generalizing cur with
  | nil => rfl
  | cons d ds ih => exact ih d

mutual
  /-- Transition matrix in `B` computed structurally over a `WordFactTree`. -/
  def wordTreeValB {sigmaSize qASize qBSize : Nat}
      (B : MaxPlusAutomaton sigmaSize qBSize) :
      WordFactTree sigmaSize qASize -> Mat NMax qBSize qBSize
    | .leaf s => B.trans s.letter
    | .bin l r => Mat.mul srNMax (wordTreeValB B l) (wordTreeValB B r)
    | .idem c0 c1 c2 cs =>
        wordTreeListValB B
          (Mat.mul srNMax (Mat.mul srNMax (wordTreeValB B c0) (wordTreeValB B c1))
            (wordTreeValB B c2)) cs

  /-- Left-associated matrix product across trailing idempotent children. -/
  def wordTreeListValB {sigmaSize qASize qBSize : Nat}
      (B : MaxPlusAutomaton sigmaSize qBSize) (acc : Mat NMax qBSize qBSize) :
      List (WordFactTree sigmaSize qASize) -> Mat NMax qBSize qBSize
    | [] => acc
    | c :: cs => wordTreeListValB B (Mat.mul srNMax acc (wordTreeValB B c)) cs
end

private theorem wordTreeListValB_eq_evalMat {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (u : List (Fin sigmaSize))
    (cs : List (WordFactTree sigmaSize qASize))
    (hsub : forall c, MemL c cs -> wordTreeValB B c = B.evalMat (wordTreeWord c)) :
    wordTreeListValB B (B.evalMat u) cs = B.evalMat (u ++ (wordTreeListSteps cs).map RunStep.letter) := by
  induction cs generalizing u with
  | nil => simp [wordTreeListValB, wordTreeListSteps]
  | cons c cs ih =>
    simp only [wordTreeListValB, wordTreeListSteps, List.map_append]
    rw [hsub c List.mem_cons_self, <- MaxPlusAutomaton.evalMat_append]
    rw [ih (u ++ wordTreeWord c) (fun c' hm => hsub c' (List.mem_cons_of_mem c hm))]
    simp only [wordTreeWord, List.append_assoc]

/-- Structural `wordTreeValB B t` equals `B.evalMat (wordTreeWord t)`. -/
theorem wordTreeValB_eq_evalMat {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (t : WordFactTree sigmaSize qASize) :
    wordTreeValB B t = B.evalMat (wordTreeWord t) := by
  match t with
  | .leaf s => exact (MaxPlusAutomaton.evalMat_singleton B s.letter).symm
  | .bin l r =>
    dsimp only [wordTreeValB]
    rw [wordTreeValB_eq_evalMat B l, wordTreeValB_eq_evalMat B r, <- MaxPlusAutomaton.evalMat_append]
    simp only [wordTreeWord, wordTreeSteps, List.map_append]
  | .idem c0 c1 c2 cs =>
    dsimp only [wordTreeValB]
    rw [wordTreeValB_eq_evalMat B c0, wordTreeValB_eq_evalMat B c1, wordTreeValB_eq_evalMat B c2]
    rw [<- MaxPlusAutomaton.evalMat_append, <- MaxPlusAutomaton.evalMat_append]
    rw [wordTreeListValB_eq_evalMat B _ cs (fun c _ => wordTreeValB_eq_evalMat B c)]
    simp only [wordTreeWord, wordTreeSteps, List.map_append, List.append_assoc]

/-- Projected `OmegaBar` matrix `bar (Val_B(t))` of a `WordFactTree`. -/
def wordTreeMat {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (t : WordFactTree sigmaSize qASize) :
    Mat OmegaBar qBSize qBSize :=
  Mat.barNMax (wordTreeValB B t)

/-- `OmegaBar` semigroup element `genStepBar` associated with a single `RunStep`. -/
def stepAlpha {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (s : RunStep sigmaSize qASize) :
    SemigroupElem qASize qBSize OmegaBar :=
  SemigroupElem.elem s.src (NMax.bar (.fin s.wt)) s.dst (Mat.barNMax (B.trans s.letter))

/-- `stepAlpha B s` coincides with `genStepBar A B s.letter s.src s.dst` when `StepValid A s`. -/
theorem stepAlpha_eq_genStepBar {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (B : MaxPlusAutomaton sigmaSize qBSize)
    {s : RunStep sigmaSize qASize} (hs : StepValid A s) :
    stepAlpha B s = genStepBar A B s.letter s.src s.dst := by
  dsimp only [genStepBar, genStepNMax]
  rw [hs]
  rfl

mutual
  /-- Projected `OmegaBar` semigroup label `alpha(t)` of a `WordFactTree`. -/
  def wordTreeAlpha {sigmaSize qASize qBSize : Nat}
      (B : MaxPlusAutomaton sigmaSize qBSize) :
      WordFactTree sigmaSize qASize -> SemigroupElem qASize qBSize OmegaBar
    | .leaf s => stepAlpha B s
    | .bin l r => (wordTreeAlpha B l).mul srOmegaBar (wordTreeAlpha B r)
    | .idem c0 c1 c2 cs =>
        wordTreeListAlpha B
          (((wordTreeAlpha B c0).mul srOmegaBar (wordTreeAlpha B c1)).mul srOmegaBar
            (wordTreeAlpha B c2)) cs

  /-- Left-associated product of `wordTreeAlpha` across trailing idempotent children. -/
  def wordTreeListAlpha {sigmaSize qASize qBSize : Nat}
      (B : MaxPlusAutomaton sigmaSize qBSize) (acc : SemigroupElem qASize qBSize OmegaBar) :
      List (WordFactTree sigmaSize qASize) -> SemigroupElem qASize qBSize OmegaBar
    | [] => acc
    | c :: cs => wordTreeListAlpha B (acc.mul srOmegaBar (wordTreeAlpha B c)) cs
end

private theorem wordTreeListAlpha_idem {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (e : SemigroupElem qASize qBSize OmegaBar)
    (hid : e.IsIdempotent) (cs : List (WordFactTree sigmaSize qASize))
    (hcs : forall c, MemL c cs -> wordTreeAlpha B c = e) :
    wordTreeListAlpha B e cs = e := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [wordTreeListAlpha]
    rw [hcs c List.mem_cons_self, hid]
    exact ih (fun c' hm => hcs c' (List.mem_cons_of_mem c hm))

/-- Semantic validity of a `WordFactTree` over deterministic `A` and `B`. -/
inductive ValidWordFactTree {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    WordFactTree sigmaSize qASize -> Prop where
  | leaf (s : RunStep sigmaSize qASize) :
      StepValid A s -> ValidWordFactTree A B (.leaf s)
  | bin {l r : WordFactTree sigmaSize qASize} :
      ValidWordFactTree A B l -> ValidWordFactTree A B r ->
      wordTreeDst l = wordTreeSrc r ->
      ValidWordFactTree A B (.bin l r)
  | idem {c0 c1 c2 : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)} :
      ValidWordFactTree A B c0 -> ValidWordFactTree A B c1 -> ValidWordFactTree A B c2 ->
      (forall c, MemL c cs -> ValidWordFactTree A B c) ->
      (wordTreeAlpha B c0).IsIdempotent ->
      wordTreeAlpha B c1 = wordTreeAlpha B c0 ->
      wordTreeAlpha B c2 = wordTreeAlpha B c0 ->
      (forall c, MemL c cs -> wordTreeAlpha B c = wordTreeAlpha B c0) ->
      ValidWordFactTree A B (.idem c0 c1 c2 cs)

private theorem validWordFactTree_endpoints {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {t : WordFactTree sigmaSize qASize} (hv : ValidWordFactTree A B t) :
    exists xbar : OmegaBar, exists Mbar : Mat OmegaBar qBSize qBSize,
      wordTreeAlpha B t = SemigroupElem.elem (wordTreeSrc t) xbar (wordTreeDst t) Mbar := by
  induction hv with
  | leaf s _ => exact Exists.intro _ (Exists.intro _ rfl)
  | bin _ _ hch ihl ihr =>
    cases ihl with | intro xb1 hb1 => cases hb1 with | intro Mb1 he1 =>
    cases ihr with | intro xb2 hb2 => cases hb2 with | intro Mb2 he2 =>
    dsimp only [wordTreeAlpha, wordTreeSrc, wordTreeDst]
    rw [he1, he2]
    dsimp only [SemigroupElem.mul]
    rw [ite_eq_left hch]
    exact Exists.intro _ (Exists.intro _ rfl)
  | @idem d0 d1 d2 ds hvd0 hvd1 hvd2 hvds hdid hdc1 hdc2 hdcs ihd0 ihd1 ihd2 ihds =>
    cases ihd0 with | intro xb0 hb0 => cases hb0 with | intro Mb0 he0 =>
    have hlast_mem : MemL (lastStep d1 (d2 :: ds)) (d1 :: d2 :: ds) := lastStep_mem d1 (d2 :: ds)
    have hlast_a : wordTreeAlpha B (lastStep d1 (d2 :: ds)) = wordTreeAlpha B d0 := by
      cases List.mem_cons.mp hlast_mem with
      | inl h => rw [h]; exact hdc1
      | inr h => cases List.mem_cons.mp h with
        | inl h2 => rw [h2]; exact hdc2
        | inr h3 => exact hdcs _ h3
    have ilast : exists xbl Mbl, wordTreeAlpha B (lastStep d1 (d2 :: ds)) =
        SemigroupElem.elem (wordTreeSrc (lastStep d1 (d2 :: ds))) xbl
          (wordTreeDst (lastStep d1 (d2 :: ds))) Mbl := by
      cases List.mem_cons.mp hlast_mem with
      | inl h => rw [h]; exact ihd1
      | inr h => cases List.mem_cons.mp h with
        | inl h2 => rw [h2]; exact ihd2
        | inr h3 => exact ihds _ h3
    cases ilast with | intro xbl hbl => cases hbl with | intro Mbl hel =>
    have hid' := hdid
    dsimp only [SemigroupElem.IsIdempotent] at hid'
    rw [he0] at hid'
    dsimp only [SemigroupElem.mul] at hid'
    by_cases hpq : wordTreeDst d0 = wordTreeSrc d0
    . rw [ite_eq_left hpq] at hid'
      have heql := hlast_a.trans he0
      rw [hel] at heql
      injection heql with _ _ hdl _
      have hdst : wordTreeDst (.idem d0 d1 d2 ds) = wordTreeSrc d0 := by
        dsimp only [wordTreeDst]; rw [wordTreeListDst_eq_lastStep]; exact hdl.trans hpq
      dsimp only [wordTreeAlpha, wordTreeSrc]
      rw [hdc1, hdid, hdc2, hdid, wordTreeListAlpha_idem B (wordTreeAlpha B d0) hdid ds hdcs, he0, hpq, hdst]
      exact Exists.intro xb0 (Exists.intro Mb0 rfl)
    . rw [ite_eq_right hpq] at hid'; cases hid'

private theorem wordTreeListSteps_valid {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {t : WordFactTree sigmaSize qASize} (hv : ValidWordFactTree A B t) :
    (exists hd tl, wordTreeSteps t = hd :: tl /\
      hd.src = wordTreeSrc t /\ (lastStep hd tl).dst = wordTreeDst t) /\
    AllStepsValid A (wordTreeSteps t) /\ ChainValid (wordTreeSteps t) := by
  induction hv with
  | leaf s hs =>
    refine And.intro (Exists.intro s (Exists.intro [] (And.intro rfl (And.intro rfl rfl))))
      (And.intro ?_ trivial)
    intro s' hs'; cases List.mem_singleton.mp hs'; exact hs
  | @bin l r _ _ hchain ihl ihr =>
    cases ihl.1 with | intro sl hsl => cases hsl with | intro tll htl =>
    cases ihr.1 with | intro sr hsr => cases hsr with | intro tlr htr =>
    refine And.intro (Exists.intro sl (Exists.intro (tll ++ sr :: tlr) (And.intro ?_ (And.intro htl.2.1 ?_))))
      (And.intro ?_ ?_)
    . simp only [wordTreeSteps, htl.1, htr.1, List.cons_append]
    . rw [lastStep_append_ne]; exact htr.2.2
    . dsimp only [wordTreeSteps]; exact (allStepsValid_append_iff A _ _).mpr (And.intro ihl.2.1 ihr.2.1)
    . dsimp only [wordTreeSteps]; rw [htl.1, htr.1]
      have hlink : (lastStep sl tll).dst = sr.src := by rw [htl.2.2, htr.2.1, hchain]
      have go : forall (x : RunStep sigmaSize qASize) (xs : List (RunStep sigmaSize qASize)),
          ChainValid (x :: xs) -> (lastStep x xs).dst = sr.src ->
          ChainValid (sr :: tlr) -> ChainValid ((x :: xs) ++ (sr :: tlr)) := by
        intro x xs hcx hlk hcy
        induction xs generalizing x with
        | nil => exact And.intro hlk hcy
        | cons x1 xs ih => exact And.intro hcx.1 (ih x1 hcx.2 hlk)
      exact go sl tll (by rw [<- htl.1]; exact ihl.2.2) hlink (by rw [<- htr.1]; exact ihr.2.2)
  | @idem c0 c1 c2 cs hvc0 hvc1 hvc2 hvcs hid hc1 hc2 hcs ihc0 ihc1 ihc2 ihcs =>
    have extract_src_dst : forall {c : WordFactTree sigmaSize qASize},
        ValidWordFactTree A B c -> wordTreeAlpha B c = wordTreeAlpha B c0 ->
        (wordTreeSrc c = wordTreeSrc c0 /\ wordTreeDst c = wordTreeSrc c0) := by
      intro c hvc hca
      have he0 := validWordFactTree_endpoints hvc0
      have hec := validWordFactTree_endpoints hvc
      cases he0 with | intro xb0 hb0 => cases hb0 with | intro Mb0 heq0 =>
      cases hec with | intro xbc hbc => cases hbc with | intro Mbc heqc =>
      have hid' := hid
      dsimp only [SemigroupElem.IsIdempotent] at hid'
      rw [heq0] at hid'
      dsimp only [SemigroupElem.mul] at hid'
      by_cases hpq : wordTreeDst c0 = wordTreeSrc c0
      . rw [ite_eq_left hpq] at hid'
        have heq := heqc.symm.trans (hca.trans heq0)
        injection heq with hs _ hd _
        exact And.intro hs (hd.trans hpq)
      . rw [ite_eq_right hpq] at hid'; cases hid'
    have hcons_list : forall (ds : List (WordFactTree sigmaSize qASize))
        (acc : WordFactTree sigmaSize qASize),
        (exists hd tl, wordTreeSteps acc = hd :: tl /\
          hd.src = wordTreeSrc c0 /\ (lastStep hd tl).dst = wordTreeSrc c0) ->
        AllStepsValid A (wordTreeSteps acc) -> ChainValid (wordTreeSteps acc) ->
        (forall c, MemL c ds -> ValidWordFactTree A B c /\ wordTreeAlpha B c = wordTreeAlpha B c0) ->
        (forall c, MemL c ds -> (exists hd tl, wordTreeSteps c = hd :: tl /\
          hd.src = wordTreeSrc c /\ (lastStep hd tl).dst = wordTreeDst c) /\
          AllStepsValid A (wordTreeSteps c) /\ ChainValid (wordTreeSteps c)) ->
        (exists hd tl, wordTreeSteps acc ++ wordTreeListSteps ds = hd :: tl /\
          hd.src = wordTreeSrc c0 /\ (lastStep hd tl).dst = wordTreeSrc c0) /\
        AllStepsValid A (wordTreeSteps acc ++ wordTreeListSteps ds) /\
        ChainValid (wordTreeSteps acc ++ wordTreeListSteps ds) := by
      intro ds
      induction ds with
      | nil =>
        intro acc hne hva hca _ _
        simp only [wordTreeListSteps, List.append_nil]
        exact And.intro hne (And.intro hva hca)
      | cons d ds ih =>
        intro acc hne hva hca hinfo hih
        have hd_info := hinfo d List.mem_cons_self
        have hd_ih := hih d List.mem_cons_self
        have hde := extract_src_dst hd_info.1 hd_info.2
        cases hne with | intro ha hha => cases hha with | intro ta hta =>
        cases hd_ih.1 with | intro hd hhd => cases hhd with | intro td htd =>
        have hne' : exists h t, wordTreeSteps acc ++ wordTreeSteps d = h :: t /\
            h.src = wordTreeSrc c0 /\ (lastStep h t).dst = wordTreeSrc c0 := by
          refine Exists.intro ha (Exists.intro (ta ++ hd :: td) (And.intro ?_ (And.intro hta.2.1 ?_)))
          . rw [hta.1, htd.1]; rfl
          . rw [lastStep_append_ne, htd.2.2, hde.2]
        have hva' : AllStepsValid A (wordTreeSteps acc ++ wordTreeSteps d) :=
          (allStepsValid_append_iff A _ _).mpr (And.intro hva hd_ih.2.1)
        have hca' : ChainValid (wordTreeSteps acc ++ wordTreeSteps d) := by
          rw [hta.1, htd.1]
          have hlk : (lastStep ha ta).dst = hd.src := by rw [hta.2.2, htd.2.1, hde.1]
          have go : forall (x : RunStep sigmaSize qASize) (xs : List (RunStep sigmaSize qASize)),
              ChainValid (x :: xs) -> (lastStep x xs).dst = hd.src ->
              ChainValid (hd :: td) -> ChainValid ((x :: xs) ++ (hd :: td)) := by
            intro x xs hcx hlink hcy
            induction xs generalizing x with
            | nil => exact And.intro hlink hcy
            | cons x1 xs ih' => exact And.intro hcx.1 (ih' x1 hcx.2 hlink)
          exact go ha ta (by rw [<- hta.1]; exact hca) hlk (by rw [<- htd.1]; exact hd_ih.2.2)
        have hsub := ih (.bin acc d) hne' hva' hca'
          (fun c hm => hinfo c (List.mem_cons_of_mem d hm))
          (fun c hm => hih c (List.mem_cons_of_mem d hm))
        have hseq : wordTreeSteps acc ++ wordTreeListSteps (d :: ds) =
            (wordTreeSteps acc ++ wordTreeSteps d) ++ wordTreeListSteps ds := by
          simp only [wordTreeListSteps, List.append_assoc]
        rw [hseq]
        exact hsub
    have h0e := extract_src_dst hvc0 rfl
    cases ihc0.1 with | intro h0 hh0 => cases hh0 with | intro t0 ht0 =>
    have h0ne : exists hd tl, wordTreeSteps c0 = hd :: tl /\
        hd.src = wordTreeSrc c0 /\ (lastStep hd tl).dst = wordTreeSrc c0 :=
      Exists.intro h0 (Exists.intro t0 (And.intro ht0.1 (And.intro ht0.2.1 (ht0.2.2.trans h0e.2))))
    have hall_ds : forall c, MemL c (c1 :: c2 :: cs) ->
        ValidWordFactTree A B c /\ wordTreeAlpha B c = wordTreeAlpha B c0 := by
      intro c hm; cases List.mem_cons.mp hm with
      | inl h1 => rw [h1]; exact And.intro hvc1 hc1
      | inr hm1 => cases List.mem_cons.mp hm1 with
        | inl h2 => rw [h2]; exact And.intro hvc2 hc2
        | inr h3 => exact And.intro (hvcs c h3) (hcs c h3)
    have hall_ih : forall c, MemL c (c1 :: c2 :: cs) ->
        (exists hd tl, wordTreeSteps c = hd :: tl /\
          hd.src = wordTreeSrc c /\ (lastStep hd tl).dst = wordTreeDst c) /\
        AllStepsValid A (wordTreeSteps c) /\ ChainValid (wordTreeSteps c) := by
      intro c hm; cases List.mem_cons.mp hm with
      | inl h1 => rw [h1]; exact ihc1
      | inr hm1 => cases List.mem_cons.mp hm1 with
        | inl h2 => rw [h2]; exact ihc2
        | inr h3 => exact ihcs c h3
    have hres := hcons_list (c1 :: c2 :: cs) c0 h0ne ihc0.2.1 ihc0.2.2 hall_ds hall_ih
    have hlast_mem : MemL (lastStep c1 (c2 :: cs)) (c1 :: c2 :: cs) := lastStep_mem c1 (c2 :: cs)
    have hlast_e := extract_src_dst (hall_ds _ hlast_mem).1 (hall_ds _ hlast_mem).2
    have hsteps_idem : wordTreeSteps (.idem c0 c1 c2 cs) =
        wordTreeSteps c0 ++ wordTreeListSteps (c1 :: c2 :: cs) := by
      simp only [wordTreeSteps, wordTreeListSteps, List.append_assoc]
    rw [hsteps_idem]
    refine And.intro ?_ (And.intro hres.2.1 hres.2.2)
    cases hres.1 with | intro hd hhd => cases hhd with | intro tl htl =>
    refine Exists.intro hd (Exists.intro tl (And.intro htl.1 (And.intro htl.2.1 ?_)))
    dsimp only [wordTreeDst]; rw [wordTreeListDst_eq_lastStep, htl.2.2]
    exact hlast_e.2.symm

/-- Computes the exact `OmegaBar` form of `wordTreeAlpha B t` on any `ValidWordFactTree`. -/
theorem validWordFactTree_alpha_eq {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {t : WordFactTree sigmaSize qASize} (hv : ValidWordFactTree A B t) :
    wordTreeAlpha B t =
      SemigroupElem.elem (wordTreeSrc t) (NMax.bar (.fin (wordTreeValA t)))
        (wordTreeDst t) (wordTreeMat B t) := by
  induction hv with
  | leaf s _ =>
    dsimp only [wordTreeAlpha, stepAlpha, wordTreeSrc, wordTreeDst, wordTreeValA,
      wordTreeSteps, sumStepWt, wordTreeMat, wordTreeValB]
    rw [Nat.add_zero]
  | @bin l r _ _ hchain ihl ihr =>
    dsimp only [wordTreeAlpha, wordTreeSrc, wordTreeDst]
    rw [ihl, ihr]
    dsimp only [SemigroupElem.mul]
    rw [ite_eq_left hchain]
    have hval : wordTreeValA (.bin l r) = wordTreeValA l + wordTreeValA r := by
      dsimp only [wordTreeValA, wordTreeSteps]
      exact sumStepWt_append _ _
    have hbarx : srOmegaBar.add (NMax.bar (.fin (wordTreeValA l))) (NMax.bar (.fin (wordTreeValA r))) =
        NMax.bar (.fin (wordTreeValA (.bin l r))) := by
      change OmegaBar.add (NMax.bar (.fin (wordTreeValA l))) (NMax.bar (.fin (wordTreeValA r))) = _
      rw [<- lem4_2_add, hval]; rfl
    have hbarm : Mat.mul srOmegaBar (wordTreeMat B l) (wordTreeMat B r) =
        wordTreeMat B (.bin l r) := by
      dsimp only [wordTreeMat, wordTreeValB]; rw [<- Mat.barNMax_mul]
    rw [hbarx, hbarm]
  | @idem c0 c1 c2 cs hvc0 hvc1 hvc2 hvcs hid hc1 hc2 hcs ihc0 ihc1 ihc2 ihcs =>
    have halpha : wordTreeAlpha B (.idem c0 c1 c2 cs) = wordTreeAlpha B c0 := by
      dsimp only [wordTreeAlpha]
      rw [hc1, hid, hc2, hid]
      exact wordTreeListAlpha_idem B (wordTreeAlpha B c0) hid cs hcs
    have hm_ne_bot : forall {c : WordFactTree sigmaSize qASize},
        wordTreeAlpha B c = wordTreeAlpha B c0 ->
        wordTreeAlpha B c =
          SemigroupElem.elem (wordTreeSrc c) (NMax.bar (.fin (wordTreeValA c)))
            (wordTreeDst c) (wordTreeMat B c) ->
        wordTreeSrc c = wordTreeSrc c0 /\ wordTreeDst c = wordTreeSrc c0 := by
      intro c hc ihc
      have he0 : (wordTreeAlpha B c0).mul srOmegaBar (wordTreeAlpha B c0) = wordTreeAlpha B c0 := hid
      rw [ihc0] at he0
      dsimp only [SemigroupElem.mul] at he0
      by_cases hpq : wordTreeDst c0 = wordTreeSrc c0
      . rw [ite_eq_left hpq] at he0
        have heq := hc.trans ihc0
        rw [ihc] at heq
        injection heq with hs _ hd _
        exact And.intro hs (hd.trans hpq)
      . rw [ite_eq_right hpq] at he0; cases he0
    have hc0_dst : wordTreeDst c0 = wordTreeSrc c0 := (hm_ne_bot rfl ihc0).2
    have hlast_mem : MemL (lastStep c1 (c2 :: cs)) (c1 :: c2 :: cs) := lastStep_mem c1 (c2 :: cs)
    have hlast_alpha : wordTreeAlpha B (lastStep c1 (c2 :: cs)) = wordTreeAlpha B c0 := by
      cases List.mem_cons.mp hlast_mem with
      | inl h => rw [h]; exact hc1
      | inr h => cases List.mem_cons.mp h with
        | inl h2 => rw [h2]; exact hc2
        | inr h3 => exact hcs _ h3
    have hlast_ih : wordTreeAlpha B (lastStep c1 (c2 :: cs)) =
        SemigroupElem.elem (wordTreeSrc (lastStep c1 (c2 :: cs)))
          (NMax.bar (.fin (wordTreeValA (lastStep c1 (c2 :: cs)))))
          (wordTreeDst (lastStep c1 (c2 :: cs))) (wordTreeMat B (lastStep c1 (c2 :: cs))) := by
      cases List.mem_cons.mp hlast_mem with
      | inl h => rw [h]; exact ihc1
      | inr h => cases List.mem_cons.mp h with
        | inl h2 => rw [h2]; exact ihc2
        | inr h3 => exact ihcs _ h3
    have hlast_eq : wordTreeDst (.idem c0 c1 c2 cs) = wordTreeSrc c0 := by
      dsimp only [wordTreeDst]; rw [wordTreeListDst_eq_lastStep]
      exact (hm_ne_bot hlast_alpha hlast_ih).2
    have hprod_bar : forall (ds : List (WordFactTree sigmaSize qASize)),
        (forall c, MemL c ds ->
          wordTreeAlpha B c = wordTreeAlpha B c0 /\
          wordTreeAlpha B c = SemigroupElem.elem (wordTreeSrc c) (NMax.bar (.fin (wordTreeValA c)))
            (wordTreeDst c) (wordTreeMat B c)) ->
        forall (stepsAcc : List (RunStep sigmaSize qASize)) (matAcc : Mat NMax qBSize qBSize),
        NMax.bar (.fin (sumStepWt stepsAcc)) = NMax.bar (.fin (wordTreeValA c0)) ->
        Mat.barNMax matAcc = wordTreeMat B c0 ->
        NMax.bar (.fin (sumStepWt (stepsAcc ++ wordTreeListSteps ds))) =
          NMax.bar (.fin (wordTreeValA c0)) /\
        Mat.barNMax (wordTreeListValB B matAcc ds) = wordTreeMat B c0 := by
      intro ds hds
      induction ds with
      | nil =>
        intro stepsAcc matAcc hx hm
        simp only [List.append_nil, wordTreeListSteps, wordTreeListValB]
        exact And.intro hx hm
      | cons d ds ih =>
        intro stepsAcc matAcc hx hm
        have hd_info := hds d List.mem_cons_self
        have heq_d := hd_info.1.trans ihc0
        rw [hd_info.2] at heq_d
        injection heq_d with _ hdx _ hdm
        have he0 : (wordTreeAlpha B c0).mul srOmegaBar (wordTreeAlpha B c0) = wordTreeAlpha B c0 := hid
        rw [ihc0] at he0
        dsimp only [SemigroupElem.mul] at he0
        by_cases hpq : wordTreeDst c0 = wordTreeSrc c0
        . rw [ite_eq_left hpq] at he0
          injection he0 with _ hxx _ hmm
          have hx' : NMax.bar (.fin (sumStepWt (stepsAcc ++ wordTreeSteps d))) =
              NMax.bar (.fin (wordTreeValA c0)) := by
            rw [sumStepWt_append]
            change NMax.bar (NMax.add (.fin (sumStepWt stepsAcc)) (.fin (wordTreeValA d))) = _
            rw [lem4_2_add, hx, hdx]
            exact hxx
          have hm' : Mat.barNMax (Mat.mul srNMax matAcc (wordTreeValB B d)) = wordTreeMat B c0 := by
            rw [Mat.barNMax_mul, hm]
            change Mat.mul srOmegaBar (wordTreeMat B c0) (wordTreeMat B d) = _
            rw [hdm]
            exact hmm
          have hsub := ih (fun c hc => hds c (List.mem_cons_of_mem d hc))
            (stepsAcc ++ wordTreeSteps d) (Mat.mul srNMax matAcc (wordTreeValB B d)) hx' hm'
          simp only [wordTreeListSteps, List.append_assoc, wordTreeListValB] at hsub |-
          exact hsub
        . rw [ite_eq_right hpq] at he0; cases he0
    have hall_cs : forall c, MemL c (c1 :: c2 :: cs) ->
        wordTreeAlpha B c = wordTreeAlpha B c0 /\
        wordTreeAlpha B c = SemigroupElem.elem (wordTreeSrc c) (NMax.bar (.fin (wordTreeValA c)))
          (wordTreeDst c) (wordTreeMat B c) := by
      intro c hm
      cases List.mem_cons.mp hm with
      | inl h1 => rw [h1]; exact And.intro hc1 ihc1
      | inr h2 => cases List.mem_cons.mp h2 with
        | inl h2' => rw [h2']; exact And.intro hc2 ihc2
        | inr h3 => exact And.intro (hcs c h3) (ihcs c h3)
    have hfin := hprod_bar (c1 :: c2 :: cs) hall_cs (wordTreeSteps c0) (wordTreeValB B c0) rfl rfl
    have hsteps_idem : wordTreeSteps (.idem c0 c1 c2 cs) =
        wordTreeSteps c0 ++ wordTreeListSteps (c1 :: c2 :: cs) := by
      simp only [wordTreeSteps, wordTreeListSteps, List.append_assoc]
    have hvalb_idem : wordTreeValB B (.idem c0 c1 c2 cs) =
        wordTreeListValB B (wordTreeValB B c0) (c1 :: c2 :: cs) := rfl
    have hdst_f : wordTreeDst c0 = wordTreeDst (.idem c0 c1 c2 cs) := hc0_dst.trans hlast_eq.symm
    have hsrc_f : wordTreeSrc c0 = wordTreeSrc (.idem c0 c1 c2 cs) := rfl
    have hx_f : NMax.bar (.fin (wordTreeValA c0)) = NMax.bar (.fin (wordTreeValA (.idem c0 c1 c2 cs))) := by
      dsimp only [wordTreeValA]; rw [hsteps_idem]; exact hfin.1.symm
    have hm_f : wordTreeMat B c0 = wordTreeMat B (.idem c0 c1 c2 cs) := by
      dsimp only [wordTreeMat]; rw [hvalb_idem]; exact hfin.2.symm
    rw [halpha, ihc0, hsrc_f, hdst_f, hx_f, hm_f]

/-- In `ValidWordFactTree A B (.idem c0 c1 c2 cs)`, all children share the same idempotent `wordTreeMat`. -/
theorem validWordFactTree_idem_children_eq {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {c0 c1 c2 : WordFactTree sigmaSize qASize} {cs : List (WordFactTree sigmaSize qASize)}
    (hv : ValidWordFactTree A B (.idem c0 c1 c2 cs)) :
    wordTreeMat B (.idem c0 c1 c2 cs) = wordTreeMat B c0 /\
    (forall c, MemL c (c0 :: c1 :: c2 :: cs) -> wordTreeMat B c = wordTreeMat B c0) /\
    Mat.IsIdempotent (wordTreeMat B c0) := by
  have ha_idem := validWordFactTree_alpha_eq hv
  cases hv with | idem hvc0 hvc1 hvc2 hvcs hid hc1 hc2 hcs =>
  have hc0_eq := validWordFactTree_alpha_eq hvc0
  have halpha : wordTreeAlpha B (.idem c0 c1 c2 cs) = wordTreeAlpha B c0 := by
    dsimp only [wordTreeAlpha]
    rw [hc1, hid, hc2, hid]
    exact wordTreeListAlpha_idem B (wordTreeAlpha B c0) hid cs hcs
  have h1 := ha_idem.symm.trans (halpha.trans hc0_eq)
  injection h1 with _ _ _ hm_idem
  refine And.intro hm_idem (And.intro (fun c hm => ?_) ?_)
  . cases List.mem_cons.mp hm with
    | inl h0 => rw [h0]
    | inr hm1 =>
      have hsub_v : ValidWordFactTree A B c := by
        cases List.mem_cons.mp hm1 with
        | inl h1 => rw [h1]; exact hvc1
        | inr hm2 => cases List.mem_cons.mp hm2 with
          | inl h2 => rw [h2]; exact hvc2
          | inr h3 => exact hvcs c h3
      have hsub_a : wordTreeAlpha B c = wordTreeAlpha B c0 := by
        cases List.mem_cons.mp hm1 with
        | inl h1 => rw [h1]; exact hc1
        | inr hm2 => cases List.mem_cons.mp hm2 with
          | inl h2 => rw [h2]; exact hc2
          | inr h3 => exact hcs c h3
      have hsub_eq := (validWordFactTree_alpha_eq hsub_v).symm.trans (hsub_a.trans hc0_eq)
      injection hsub_eq
  . have hid' := hid
    dsimp only [SemigroupElem.IsIdempotent] at hid'
    rw [hc0_eq] at hid'
    dsimp only [SemigroupElem.mul] at hid'
    by_cases hpq : wordTreeDst c0 = wordTreeSrc c0
    . rw [ite_eq_left hpq] at hid'
      injection hid'
    . rw [ite_eq_right hpq] at hid'; cases hid'

/-- Every `ValidWordFactTree A B t` yields a path in deterministic `A` with exact weight `wordTreeValA t`. -/
theorem validWordFactTree_evalMat_A {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (hDet : A.IsDeterministic)
    {B : MaxPlusAutomaton sigmaSize qBSize}
    {t : WordFactTree sigmaSize qASize} (hv : ValidWordFactTree A B t) :
    A.evalMat (wordTreeWord t) (wordTreeSrc t) (wordTreeDst t) = NMax.fin (wordTreeValA t) := by
  have hst := wordTreeListSteps_valid hv
  cases hst.1 with | intro hd hhd => cases hhd with | intro tl htl =>
  have hev := det_evalMat_of_steps hDet tl hd (by rw [<- htl.1]; exact hst.2.1)
    (by rw [<- htl.1]; exact hst.2.2)
  dsimp only [wordTreeWord, wordTreeValA]
  rw [htl.1, <- htl.2.1, <- htl.2.2]
  exact hev

/-- Every `ValidWordFactTree A B t` has `wordTreeAlpha B t` inside `barM_{A,B}`. -/
theorem validWordFactTree_alpha_inMBarAB {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {t : WordFactTree sigmaSize qASize} (hv : ValidWordFactTree A B t) :
    InMBarAB A B (wordTreeAlpha B t) := by
  induction hv with
  | leaf s hs =>
    dsimp only [wordTreeAlpha]
    rw [stepAlpha_eq_genStepBar B hs]
    exact InMBarAB.gen s.letter s.src s.dst
  | bin _ _ _ ihl ihr =>
    exact InMBarAB.mul ihl ihr
  | @idem c0 c1 c2 cs _ _ _ _ hid hc1 hc2 hcs ihc0 _ _ _ =>
    dsimp only [wordTreeAlpha]
    rw [hc1, hid, hc2, hid, wordTreeListAlpha_idem B (wordTreeAlpha B c0) hid cs hcs]
    exact ihc0

private def leafCount {S : Type} : FactTree S -> Nat
  | .leaf _ => 1
  | .bin l r => leafCount l + leafCount r
  | .idem cs => leafListCount cs
where
  leafListCount {S : Type} : List (FactTree S) -> Nat
    | [] => 0
    | c :: cs => leafCount c + leafListCount cs

private theorem leafCount_eq_yield_length {S : Type} :
    (t : FactTree S) -> leafCount t = (treeYield t).length
  | .leaf _ => rfl
  | .bin l r => by
    simp only [leafCount, treeYield, List.length_append,
      leafCount_eq_yield_length l, leafCount_eq_yield_length r]
  | .idem cs => by
    simp only [leafCount, treeYield]
    exact leafListCount_eq cs
where
  leafListCount_eq {S : Type} :
      (cs : List (FactTree S)) -> leafCount.leafListCount cs = (treeListYield cs).length
    | [] => rfl
    | c :: cs => by
      simp only [leafCount.leafListCount, treeListYield, List.length_append,
        leafCount_eq_yield_length c, leafListCount_eq cs]

private def mkIdemFromList {sigmaSize qASize : Nat} (dflt : RunStep sigmaSize qASize) :
    List (WordFactTree sigmaSize qASize) -> WordFactTree sigmaSize qASize
  | c0 :: c1 :: c2 :: cs => .idem c0 c1 c2 cs
  | _ => .leaf dflt

mutual
  /-- Lifts a Kufleitner `FactTree (MBarABElem A B)` along aligned `RunStep`s to a `WordFactTree`. -/
  def liftFactTree {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
      (dflt : RunStep sigmaSize qASize) :
      FactTree (MBarABElem A B) -> List (RunStep sigmaSize qASize) -> WordFactTree sigmaSize qASize
    | .leaf _, [] => .leaf dflt
    | .leaf _, s :: _ => .leaf s
    | .bin l r, steps =>
        .bin (liftFactTree dflt l (steps.take (leafCount l)))
          (liftFactTree dflt r (steps.drop (leafCount l)))
    | .idem cs, steps => mkIdemFromList dflt (liftFactTreeList dflt cs steps)

  /-- Lifts a list of child `FactTree`s by slicing `steps` according to `leafCount`. -/
  def liftFactTreeList {sigmaSize qASize qBSize : Nat}
      {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
      (dflt : RunStep sigmaSize qASize) :
      List (FactTree (MBarABElem A B)) -> List (RunStep sigmaSize qASize) ->
      List (WordFactTree sigmaSize qASize)
    | [], _ => []
    | c :: cs, steps =>
        liftFactTree dflt c (steps.take (leafCount c)) ::
          liftFactTreeList dflt cs (steps.drop (leafCount c))
end

private theorem stepAlpha_mbar_eq {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    (s : RunStep sigmaSize qASize) (hs : StepValid A s) :
    (Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst) :
      MBarABElem A B).1 = stepAlpha B s :=
  (stepAlpha_eq_genStepBar B hs).symm

private theorem liftFactTree_spec {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    (dflt : RunStep sigmaSize qASize) :
    forall (t : FactTree (MBarABElem A B)) (v : MBarABElem A B)
      (steps : List (RunStep sigmaSize qASize)),
      ValidTree (mBarABFinSemigroup A B) t v ->
      treeYield t = steps.map (fun s =>
        Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)) ->
      AllStepsValid A steps -> ChainValid steps ->
      let wt := liftFactTree dflt t steps
      ValidWordFactTree A B wt /\
      wordTreeHeight wt = treeHeight t /\
      wordTreeSteps wt = steps /\
      wordTreeAlpha B wt = v.1 := by
  intro t
  have goList : forall (ds : List (FactTree (MBarABElem A B)))
      (v : MBarABElem A B) (steps : List (RunStep sigmaSize qASize)),
      (forall c, MemL c ds -> ValidTree (mBarABFinSemigroup A B) c v) ->
      treeListYield ds = steps.map (fun s =>
        Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)) ->
      AllStepsValid A steps -> ChainValid steps ->
      (forall c, MemL c ds -> forall v' st',
        ValidTree (mBarABFinSemigroup A B) c v' ->
        treeYield c = st'.map (fun s =>
          Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)) ->
        AllStepsValid A st' -> ChainValid st' ->
        let wt := liftFactTree dflt c st'
        ValidWordFactTree A B wt /\
        wordTreeHeight wt = treeHeight c /\
        wordTreeSteps wt = st' /\
        wordTreeAlpha B wt = v'.1) ->
      (liftFactTreeList dflt ds steps).length = ds.length /\
      wordTreeListMaxHeight (liftFactTreeList dflt ds steps) = treeListMaxHeight ds /\
      wordTreeListSteps (liftFactTreeList dflt ds steps) = steps /\
      (forall w, MemL w (liftFactTreeList dflt ds steps) ->
        ValidWordFactTree A B w /\ wordTreeAlpha B w = v.1) := by
    intro ds v steps hvds hyield hvs hcs ihds
    induction ds generalizing steps with
    | nil =>
      simp only [treeListYield] at hyield
      cases steps with
      | nil => refine And.intro rfl (And.intro rfl (And.intro rfl (fun w hw => by cases hw)))
      | cons _ _ => simp at hyield
    | cons d ds ih =>
      simp only [treeListYield] at hyield
      have hlen_y : (treeYield d).length = leafCount d := (leafCount_eq_yield_length d).symm
      have hlen_s : (treeYield d).length + (treeListYield ds).length = steps.length := by
        have h1 := congrArg List.length hyield
        simp only [List.length_append, List.length_map] at h1
        exact h1
      have htake : (steps.take (leafCount d)).map (fun s =>
          Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)) =
          treeYield d := by
        rw [List.map_take, <- hlen_y, <- hyield, List.take_left]
      have hdrop : (steps.drop (leafCount d)).map (fun s =>
          Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)) =
          treeListYield ds := by
        rw [List.map_drop, <- hlen_y, <- hyield, List.drop_left]
      have hsplit : steps.take (leafCount d) ++ steps.drop (leafCount d) = steps := List.take_append_drop _ _
      have hv_split : AllStepsValid A (steps.take (leafCount d)) /\ AllStepsValid A (steps.drop (leafCount d)) :=
        (allStepsValid_append_iff A _ _).mp (by rw [hsplit]; exact hvs)
      have hc_split : ChainValid (steps.take (leafCount d)) /\ ChainValid (steps.drop (leafCount d)) :=
        chainValid_of_split _ _ (by rw [hsplit]; exact hcs)
      have hd_res := ihds d List.mem_cons_self v (steps.take (leafCount d))
        (hvds d List.mem_cons_self) htake.symm hv_split.1 hc_split.1
      have htail := ih (steps.drop (leafCount d)) (fun c hm => hvds c (List.mem_cons_of_mem d hm))
        hdrop.symm hv_split.2 hc_split.2 (fun c hm => ihds c (List.mem_cons_of_mem d hm))
      simp only [liftFactTreeList, List.length_cons, wordTreeListMaxHeight, treeListMaxHeight,
        wordTreeListSteps]
      refine And.intro (congrArg Nat.succ htail.1)
        (And.intro ?_ (And.intro ?_ (fun w hw => ?_)))
      . rw [hd_res.2.1, htail.2.1]
      . rw [hd_res.2.2.1, htail.2.2.1, hsplit]
      . cases List.mem_cons.mp hw with
        | inl heqw => rw [heqw]; exact And.intro hd_res.1 hd_res.2.2.2
        | inr htailw => exact htail.2.2.2 w htailw
  match t with
  | .leaf a =>
    intro v steps hv hyield hvs _
    cases hv
    dsimp only [treeYield] at hyield
    cases steps with
    | nil => cases hyield
    | cons s ss =>
      cases ss with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hyield
        have hs : StepValid A s := hvs s List.mem_cons_self
        refine And.intro (ValidWordFactTree.leaf s hs) (And.intro rfl (And.intro rfl ?_))
        dsimp only [liftFactTree, wordTreeAlpha]
        have ha_eq : a.1 = genStepBar A B s.letter s.src s.dst := congrArg Subtype.val hyield.1
        rw [ha_eq]
        exact (stepAlpha_eq_genStepBar B hs)
      | cons _ _ => cases hyield
  | .bin l r =>
    intro v steps hv hyield hvs hcs
    cases hv with | @bin _ _ vl vr hvl hvr =>
    simp only [treeYield] at hyield
    have hlen_l : (treeYield l).length = leafCount l := (leafCount_eq_yield_length l).symm
    have htake : (steps.take (leafCount l)).map (fun s =>
        Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)) =
        treeYield l := by
      rw [List.map_take, <- hlen_l, <- hyield, List.take_left]
    have hdrop : (steps.drop (leafCount l)).map (fun s =>
        Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)) =
        treeYield r := by
      rw [List.map_drop, <- hlen_l, <- hyield, List.drop_left]
    have hsplit : steps.take (leafCount l) ++ steps.drop (leafCount l) = steps := List.take_append_drop _ _
    have hv_split : AllStepsValid A (steps.take (leafCount l)) /\ AllStepsValid A (steps.drop (leafCount l)) :=
      (allStepsValid_append_iff A _ _).mp (by rw [hsplit]; exact hvs)
    have hc_split : ChainValid (steps.take (leafCount l)) /\ ChainValid (steps.drop (leafCount l)) :=
      chainValid_of_split _ _ (by rw [hsplit]; exact hcs)
    have ihl := liftFactTree_spec dflt l vl (steps.take (leafCount l)) hvl htake.symm hv_split.1 hc_split.1
    have ihr := liftFactTree_spec dflt r vr (steps.drop (leafCount l)) hvr hdrop.symm hv_split.2 hc_split.2
    have hsl_ne : steps.take (leafCount l) = [] -> False := by
      intro hnil
      have hl_y := validTree_yield_prod (mBarABFinSemigroup A B) l vl hvl
      cases hl_y with | intro hl1 htl1 => cases htl1 with | intro tl1 htl1' =>
      rw [hnil, List.map_nil] at htake
      rw [htl1'.1] at htake; cases htake
    have hsr_ne : steps.drop (leafCount l) = [] -> False := by
      intro hnil
      have hr_y := validTree_yield_prod (mBarABFinSemigroup A B) r vr hvr
      cases hr_y with | intro hr1 htr1 => cases htr1 with | intro tr1 htr1' =>
      rw [hnil, List.map_nil] at hdrop
      rw [htr1'.1] at hdrop; cases hdrop
    have hchain_lr : wordTreeDst (liftFactTree dflt l (steps.take (leafCount l))) =
        wordTreeSrc (liftFactTree dflt r (steps.drop (leafCount l))) := by
      have hstl := wordTreeListSteps_valid ihl.1
      have hstr := wordTreeListSteps_valid ihr.1
      cases hstl.1 with | intro sl hsl => cases hsl with | intro tll htl =>
      cases hstr.1 with | intro sr hsr => cases hsr with | intro tlr htr =>
      have hcs' := hcs
      rw [<- hsplit, ihl.2.2.1.symm, ihr.2.2.1.symm, htl.1, htr.1] at hcs'
      have hc_app := chainValid_append_ne hcs'
      rw [<- htl.2.2, <- htr.2.1]
      exact hc_app.2.2
    refine And.intro (ValidWordFactTree.bin ihl.1 ihr.1 hchain_lr) (And.intro ?_ (And.intro ?_ ?_))
    . dsimp only [liftFactTree, wordTreeHeight, treeHeight]
      rw [ihl.2.1, ihr.2.1]
    . dsimp only [liftFactTree, wordTreeSteps]
      rw [ihl.2.2.1, ihr.2.2.1, hsplit]
    . dsimp only [liftFactTree, wordTreeAlpha]
      rw [ihl.2.2.2, ihr.2.2.2]
      rfl
  | .idem cs =>
    intro v steps hv hyield hvs hcs
    cases hv with | idem hlen hid hcs_v =>
    have hgl := goList cs v steps hcs_v hyield hvs hcs
      (fun c _ v' st' => liftFactTree_spec dflt c v' st')
    cases hlifted : liftFactTreeList dflt cs steps with
    | nil => have hl := hgl.1; rw [hlifted] at hl; simp at hl; omega
    | cons wc0 wcs1 => cases wcs1 with
      | nil => have hl := hgl.1; rw [hlifted] at hl; simp at hl; omega
      | cons wc1 wcs2 => cases wcs2 with
        | nil => have hl := hgl.1; rw [hlifted] at hl; simp at hl; omega
        | cons wc2 wcs =>
          have hmem_all := hgl.2.2.2
          rw [hlifted] at hmem_all
          have hw0 := hmem_all wc0 List.mem_cons_self
          have hw1 := hmem_all wc1 (List.mem_cons_of_mem wc0 List.mem_cons_self)
          have hw2 := hmem_all wc2 (List.mem_cons_of_mem wc0 (List.mem_cons_of_mem wc1 List.mem_cons_self))
          have hws : forall c, MemL c wcs -> ValidWordFactTree A B c /\ wordTreeAlpha B c = v.1 :=
            fun c hm => hmem_all c (List.mem_cons_of_mem wc0
              (List.mem_cons_of_mem wc1 (List.mem_cons_of_mem wc2 hm)))
          have hid' : (wordTreeAlpha B wc0).IsIdempotent := by
            rw [hw0.2]; exact congrArg Subtype.val hid
          have hc1 : wordTreeAlpha B wc1 = wordTreeAlpha B wc0 := hw1.2.trans hw0.2.symm
          have hc2 : wordTreeAlpha B wc2 = wordTreeAlpha B wc0 := hw2.2.trans hw0.2.symm
          have hcs_a : forall c, MemL c wcs -> wordTreeAlpha B c = wordTreeAlpha B wc0 :=
            fun c hm => (hws c hm).2.trans hw0.2.symm
          have hvalid := ValidWordFactTree.idem hw0.1 hw1.1 hw2.1 (fun c hm => (hws c hm).1) hid' hc1 hc2 hcs_a
          have htree_eq : liftFactTree dflt (.idem cs) steps = .idem wc0 wc1 wc2 wcs := by
            dsimp only [liftFactTree]; rw [hlifted]; rfl
          rw [htree_eq]
          refine And.intro hvalid (And.intro ?_ (And.intro ?_ ?_))
          . have hh := hgl.2.1
            rw [hlifted] at hh
            dsimp only [wordTreeHeight, treeHeight, wordTreeListMaxHeight] at hh |-
            rw [hh]
          . have hs := hgl.2.2.1
            rw [hlifted] at hs
            simp only [wordTreeSteps, List.append_assoc]
            simp only [wordTreeListSteps] at hs
            exact hs
          . dsimp only [wordTreeAlpha]
            rw [hc1, hid', hc2, hid', wordTreeListAlpha_idem B (wordTreeAlpha B wc0) hid' wcs hcs_a, hw0.2]

/-- Theorem 6.1: every accepting nonempty word `a :: as` in deterministic `A` admits a
    valid `WordFactTree` of height at most `3 * mBarABCard A B - 1`. -/
theorem thm6_1_word_factorization_tree {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (_hDet : A.IsDeterministic)
    (B : MaxPlusAutomaton sigmaSize qBSize)
    (a : Fin sigmaSize) (as : List (Fin sigmaSize))
    (hfin : Not (A.eval (a :: as) = NMax.negInf)) :
    exists t : WordFactTree sigmaSize qASize,
      ValidWordFactTree A B t /\
      wordTreeWord t = a :: as /\
      Not (A.init (wordTreeSrc t) = NMax.negInf) /\
      Not (A.final (wordTreeDst t) = NMax.negInf) /\
      A.eval (a :: as) =
        NMax.add (A.init (wordTreeSrc t))
          (NMax.add (NMax.fin (wordTreeValA t)) (A.final (wordTreeDst t))) /\
      wordTreeHeight t <= 3 * mBarABCard A B - 1 := by
  cases MaxPlusAutomaton.exists_eval_path (a :: as) hfin with | intro p hp =>
  cases hp with | intro q hq =>
  cases extract_runSteps_of_evalMat A a as p q hq.2.1 with | intro s0 hs0 =>
  cases hs0 with | intro ss hss =>
  let toElem : RunStep sigmaSize qASize -> MBarABElem A B := fun s =>
    Subtype.mk (genStepBar A B s.letter s.src s.dst) (InMBarAB.gen s.letter s.src s.dst)
  let m0 := toElem s0
  let ms := ss.map toElem
  have hk := kuf08_mBarAB A B m0 ms
  let ft := kuf08_factorization_tree (mBarABFinSemigroup A B) m0 ms
  let wt := liftFactTree s0 ft (s0 :: ss)
  have hspec := liftFactTree_spec s0 ft (prodNE (mBarABFinSemigroup A B) m0 ms) (s0 :: ss)
    hk.1 hk.2.2 hss.2.2.2.1 hss.2.2.2.2.1
  have hsteps_eq : wordTreeSteps wt = s0 :: ss := hspec.2.2.1
  have hword_eq : wordTreeWord wt = a :: as := by
    dsimp only [wordTreeWord]; rw [hsteps_eq]; exact hss.2.2.1
  have hsrc_dst := wordTreeListSteps_valid hspec.1
  cases hsrc_dst.1 with | intro hd hhd => cases hhd with | intro tl htl =>
  have heq_cons := hsteps_eq.symm.trans htl.1
  injection heq_cons with hhd_eq htl_eq
  have hsrc_eq : wordTreeSrc wt = p := by
    rw [<- htl.2.1, <- hhd_eq]; exact hss.1
  have hdst_eq : wordTreeDst wt = q := by
    rw [<- htl.2.2, <- hhd_eq, <- htl_eq]; exact hss.2.1
  have hvala_eq : NMax.fin (wordTreeValA wt) = A.evalMat (a :: as) p q := by
    dsimp only [wordTreeValA]; rw [hsteps_eq]; exact hss.2.2.2.2.2
  refine Exists.intro wt (And.intro hspec.1 (And.intro hword_eq (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  . rw [hsrc_eq]; exact hq.1
  . rw [hdst_eq]; exact hq.2.2.1
  . rw [hsrc_eq, hdst_eq, hvala_eq]; exact hq.2.2.2
  . rw [hspec.2.1]; exact hk.2.1

/-! ## Section 3: Contributors and Non-Emptiness (`Proposition 6.2`) -/

/-- Boolean matrix representing the contributor pair set `C_nu subseteq Q_B x Q_B`. -/
abbrev ContribMatrix (qBSize : Nat) : Type := Fin qBSize -> Fin qBSize -> Bool

/-- Contributors at the root of a factorization tree: `(i, j)` with initial `i`, final `j`,
    and finite `M_{i,j} != -infty`. -/
def rootContributors {sigmaSize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (M : Mat OmegaBar qBSize qBSize) :
    ContribMatrix qBSize :=
  fun i j =>
    decide (Not (B.init i = NMax.negInf) /\ Not (B.final j = NMax.negInf) /\
      Not (M i j = OmegaBar.negInf))

/-- Membership characterization for `rootContributors`. -/
theorem mem_rootContributors_iff {sigmaSize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (M : Mat OmegaBar qBSize qBSize) (i j : Fin qBSize) :
    rootContributors B M i j = true <->
      (Not (B.init i = NMax.negInf) /\ Not (B.final j = NMax.negInf) /\
        Not (M i j = OmegaBar.negInf)) :=
  decide_eq_true_iff

/-- Contributors for the left child (and leftmost child of an idempotent node). -/
def contribBinLeft {qBSize : Nat} (ML MR : Mat OmegaBar qBSize qBSize)
    (C : ContribMatrix qBSize) : ContribMatrix qBSize :=
  fun i l => (allFin qBSize).any fun j =>
    C i j && decide (Not (ML i l = OmegaBar.negInf)) && decide (Not (MR l j = OmegaBar.negInf))

/-- Membership characterization for `contribBinLeft`. -/
theorem mem_contribBinLeft_iff {qBSize : Nat} (ML MR : Mat OmegaBar qBSize qBSize)
    (C : ContribMatrix qBSize) (i l : Fin qBSize) :
    contribBinLeft ML MR C i l = true <->
      exists j : Fin qBSize, C i j = true /\
        Not (ML i l = OmegaBar.negInf) /\ Not (MR l j = OmegaBar.negInf) := by
  dsimp only [contribBinLeft]
  rw [List.any_eq_true]
  constructor
  . intro h; cases h with | intro j hj =>
    have h1 := (Bool.and_eq_true _ _).mp hj.2
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    exact Exists.intro j (And.intro h2.1 (And.intro (of_decide_eq_true h2.2) (of_decide_eq_true h1.2)))
  . intro h; cases h with | intro j hj =>
    refine Exists.intro j (And.intro (mem_allFin j) ?_)
    exact (Bool.and_eq_true _ _).mpr (And.intro ((Bool.and_eq_true _ _).mpr
      (And.intro hj.1 (decide_eq_true hj.2.1))) (decide_eq_true hj.2.2))

/-- Contributors for the right child (and rightmost child of an idempotent node). -/
def contribBinRight {qBSize : Nat} (ML MR : Mat OmegaBar qBSize qBSize)
    (C : ContribMatrix qBSize) : ContribMatrix qBSize :=
  fun l j => (allFin qBSize).any fun i =>
    C i j && decide (Not (ML i l = OmegaBar.negInf)) && decide (Not (MR l j = OmegaBar.negInf))

/-- Membership characterization for `contribBinRight`. -/
theorem mem_contribBinRight_iff {qBSize : Nat} (ML MR : Mat OmegaBar qBSize qBSize)
    (C : ContribMatrix qBSize) (l j : Fin qBSize) :
    contribBinRight ML MR C l j = true <->
      exists i : Fin qBSize, C i j = true /\
        Not (ML i l = OmegaBar.negInf) /\ Not (MR l j = OmegaBar.negInf) := by
  dsimp only [contribBinRight]
  rw [List.any_eq_true]
  constructor
  . intro h; cases h with | intro i hi =>
    have h1 := (Bool.and_eq_true _ _).mp hi.2
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    exact Exists.intro i (And.intro h2.1 (And.intro (of_decide_eq_true h2.2) (of_decide_eq_true h1.2)))
  . intro h; cases h with | intro i hi =>
    refine Exists.intro i (And.intro (mem_allFin i) ?_)
    exact (Bool.and_eq_true _ _).mpr (And.intro ((Bool.and_eq_true _ _).mpr
      (And.intro hi.1 (decide_eq_true hi.2.1))) (decide_eq_true hi.2.2))

/-- Contributors for every middle child of an idempotent node. -/
def contribIdemMid {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize)
    (C : ContribMatrix qBSize) : ContribMatrix qBSize :=
  fun l k => (allFin qBSize).any fun i => (allFin qBSize).any fun j =>
    C i j && decide (Not (M i l = OmegaBar.negInf)) &&
      decide (Not (M k j = OmegaBar.negInf)) &&
      decide (Not (M l k = OmegaBar.negInf)) &&
      decide (Not (M k l = OmegaBar.negInf))

/-- Membership characterization for `contribIdemMid`. -/
theorem mem_contribIdemMid_iff {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize)
    (C : ContribMatrix qBSize) (l k : Fin qBSize) :
    contribIdemMid M C l k = true <->
      exists i j : Fin qBSize, C i j = true /\
        Not (M i l = OmegaBar.negInf) /\ Not (M k j = OmegaBar.negInf) /\
        Not (M l k = OmegaBar.negInf) /\ Not (M k l = OmegaBar.negInf) := by
  dsimp only [contribIdemMid]
  simp only [List.any_eq_true]
  constructor
  . intro h; cases h with | intro i hi => cases hi.2 with | intro j hj =>
    have h1 := (Bool.and_eq_true _ _).mp hj.2
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    have h4 := (Bool.and_eq_true _ _).mp h3.1
    exact Exists.intro i (Exists.intro j (And.intro h4.1
      (And.intro (of_decide_eq_true h4.2) (And.intro (of_decide_eq_true h3.2)
        (And.intro (of_decide_eq_true h2.2) (of_decide_eq_true h1.2))))))
  . intro h; cases h with | intro i hi => cases hi with | intro j hj =>
    refine Exists.intro i (And.intro (mem_allFin i)
      (Exists.intro j (And.intro (mem_allFin j) ?_)))
    exact (Bool.and_eq_true _ _).mpr (And.intro ((Bool.and_eq_true _ _).mpr (And.intro
      ((Bool.and_eq_true _ _).mpr (And.intro ((Bool.and_eq_true _ _).mpr
        (And.intro hj.1 (decide_eq_true hj.2.1))) (decide_eq_true hj.2.2.1)))
      (decide_eq_true hj.2.2.2.1))) (decide_eq_true hj.2.2.2.2))

/-- Validity of contributor set `C` for matrix `M`: every entry in `C` is non-`-infty`, and `C` is nonempty. -/
def ContribValid {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize) (C : ContribMatrix qBSize) : Prop :=
  (forall i j : Fin qBSize, C i j = true -> Not (M i j = OmegaBar.negInf)) /\
  (exists i j : Fin qBSize, C i j = true)

private theorem omegaBar_add_ne_negInf {x y : OmegaBar} (h : Not (OmegaBar.add x y = OmegaBar.negInf)) :
    Not (x = OmegaBar.negInf) /\ Not (y = OmegaBar.negInf) := by
  cases x with
  | negInf => exact False.elim (h rfl)
  | zero | one => cases y with
    | negInf => exact False.elim (h rfl)
    | zero | one => exact And.intro (fun hx => by cases hx) (fun hy => by cases hy)

/-- Root contributors are valid and nonempty whenever `B.eval w != NMax.negInf`. -/
theorem contribValid_root {sigmaSize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (w : List (Fin sigmaSize))
    (hB : Not (B.eval w = NMax.negInf)) :
    ContribValid (Mat.barNMax (B.evalMat w)) (rootContributors B (Mat.barNMax (B.evalMat w))) := by
  refine And.intro ?_ ?_
  . intro i j hij
    exact ((mem_rootContributors_iff B _ i j).mp hij).2.2
  . cases MaxPlusAutomaton.exists_eval_path w hB with | intro i hi =>
    cases hi with | intro j hj =>
    have hM : Not (Mat.barNMax (B.evalMat w) i j = OmegaBar.negInf) := by
      intro h0
      exact hj.2.1 ((nmax_bar_eq_negInf_iff (B.evalMat w i j)).mp h0)
    exact Exists.intro i (Exists.intro j
      ((mem_rootContributors_iff B _ i j).mpr (And.intro hj.1 (And.intro hj.2.2.1 hM))))

/-- Left-child contributors preserve `ContribValid`. -/
theorem contribValid_binLeft {qBSize : Nat} {M ML MR : Mat OmegaBar qBSize qBSize}
    {C : ContribMatrix qBSize} (hmul : M = Mat.mul srOmegaBar ML MR) (hc : ContribValid M C) :
    ContribValid ML (contribBinLeft ML MR C) := by
  refine And.intro ?_ ?_
  . intro i l hil
    cases (mem_contribBinLeft_iff ML MR C i l).mp hil with | intro j hj =>
    exact hj.2.1
  . cases hc.2 with | intro i hi => cases hi with | intro j hij =>
    have hM := hc.1 i j hij
    rw [hmul] at hM
    cases Mat.exists_eq_mul srOmegaBar i.pos ML MR i j with | intro l hl =>
    change Mat.mul srOmegaBar ML MR i j = OmegaBar.add (ML i l) (MR l j) at hl
    rw [hl] at hM
    have hne := omegaBar_add_ne_negInf hM
    exact Exists.intro i (Exists.intro l
      ((mem_contribBinLeft_iff ML MR C i l).mpr (Exists.intro j (And.intro hij hne))))

/-- Right-child contributors preserve `ContribValid`. -/
theorem contribValid_binRight {qBSize : Nat} {M ML MR : Mat OmegaBar qBSize qBSize}
    {C : ContribMatrix qBSize} (hmul : M = Mat.mul srOmegaBar ML MR) (hc : ContribValid M C) :
    ContribValid MR (contribBinRight ML MR C) := by
  refine And.intro ?_ ?_
  . intro l j hlj
    cases (mem_contribBinRight_iff ML MR C l j).mp hlj with | intro i hi =>
    exact hi.2.2
  . cases hc.2 with | intro i hi => cases hi with | intro j hij =>
    have hM := hc.1 i j hij
    rw [hmul] at hM
    cases Mat.exists_eq_mul srOmegaBar i.pos ML MR i j with | intro l hl =>
    change Mat.mul srOmegaBar ML MR i j = OmegaBar.add (ML i l) (MR l j) at hl
    rw [hl] at hM
    have hne := omegaBar_add_ne_negInf hM
    exact Exists.intro l (Exists.intro j
      ((mem_contribBinRight_iff ML MR C l j).mpr (Exists.intro i (And.intro hij hne))))

private def powMat1 {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize) :
    Nat -> Mat OmegaBar qBSize qBSize
  | 0 => M
  | k + 1 => Mat.mul srOmegaBar M (powMat1 M k)

private theorem powMat1_eq_self {qBSize : Nat} {M : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent M) (k : Nat) : powMat1 M k = M := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [powMat1]; rw [ih]; exact hid

private theorem exists_path_of_powMat1 {qBSize : Nat} (M : Mat OmegaBar qBSize qBSize) :
    forall (k : Nat) (i j : Fin qBSize),
      Not (powMat1 M k i j = OmegaBar.negInf) ->
      exists f : Nat -> Fin qBSize,
        f 0 = i /\ f (k + 1) = j /\
        forall r : Nat, r <= k -> Not (M (f r) (f (r + 1)) = OmegaBar.negInf) := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    refine Exists.intro (fun n => if n = 0 then i else j) (And.intro rfl (And.intro rfl ?_))
    intro r hr
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    exact hij
  | succ k ih =>
    intro i j hij
    dsimp only [powMat1] at hij
    cases Mat.exists_eq_mul srOmegaBar i.pos M (powMat1 M k) i j with | intro v hv =>
    change Mat.mul srOmegaBar M (powMat1 M k) i j = OmegaBar.add (M i v) (powMat1 M k v j) at hv
    rw [hv] at hij
    have hne := omegaBar_add_ne_negInf hij
    cases ih v j hne.2 with | intro g hg =>
    refine Exists.intro (fun n => if n = 0 then i else g (n - 1))
      (And.intro rfl (And.intro ?_ ?_))
    . exact hg.2.1
    . intro r hr
      cases r with
      | zero => dsimp only; rw [hg.1]; exact hne.1
      | succ r' =>
        have hr' : r' <= k := Nat.le_of_succ_le_succ hr
        exact hg.2.2 r' hr'

private theorem mat_ne_negInf_of_path {qBSize : Nat} {M : Mat OmegaBar qBSize qBSize}
    (hid : Mat.IsIdempotent M) (f : Nat -> Fin qBSize) :
    forall (d a : Nat), (forall r : Nat, a <= r -> r <= a + d -> Not (M (f r) (f (r + 1)) = OmegaBar.negInf)) ->
      Not (M (f a) (f (a + d + 1)) = OmegaBar.negInf) := by
  intro d
  induction d with
  | zero =>
    intro a hf
    exact hf a (Nat.le_refl a) (Nat.le_refl a)
  | succ d ih =>
    intro a hf
    have h1 := ih a (fun r hr1 hr2 => hf r hr1 (Nat.le_trans hr2 (Nat.le_succ _)))
    have h2 := hf (a + d + 1) (by omega) (Nat.le_refl _)
    have hle := Mat.add_le_mul srOmegaBar M M (f a) (f (a + d + 1)) (f (a + d + 2))
    rw [hid] at hle
    intro h0
    have h0' : M (f a) (f (a + d + 2)) = OmegaBar.negInf := h0
    rw [h0'] at hle
    cases ha : M (f a) (f (a + d + 1)) with
    | negInf => exact h1 ha
    | zero | one => cases hb : M (f (a + d + 1)) (f (a + d + 2)) with
      | negInf => exact h2 hb
      | zero | one => rw [ha, hb] at hle; cases hle

private theorem noDup_map_inj {alpha beta : Type} (g : alpha -> beta) (xs : List alpha)
    (hnd : NoDup xs) (hinj : forall x y, MemL x xs -> MemL y xs -> g x = g y -> x = y) :
    NoDup (xs.map g) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hx hrest ih =>
    refine NoDup.cons ?_ (ih (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb)))
    intro hm
    cases List.mem_map.mp hm with | intro y hy =>
    have heq := hinj y x (List.mem_cons_of_mem x hy.1) List.mem_cons_self hy.2
    subst heq; exact hx hy.1

/-- Middle-child contributors of an idempotent node preserve `ContribValid` via constructive
    pigeonhole at path length `d = qBSize + 3` (`Proposition 6.2`). -/
theorem contribValid_idemMid {qBSize : Nat} {M : Mat OmegaBar qBSize qBSize}
    {C : ContribMatrix qBSize} (hid : Mat.IsIdempotent M) (hc : ContribValid M C) :
    ContribValid M (contribIdemMid M C) := by
  refine And.intro ?_ ?_
  . intro l k hlk
    cases (mem_contribIdemMid_iff M C l k).mp hlk with | intro i hi =>
    cases hi with | intro j hj =>
    exact hj.2.2.2.1
  . cases hc.2 with | intro i hi => cases hi with | intro j hij =>
    have hM := hc.1 i j hij
    have hpow : Not (powMat1 M (qBSize + 2) i j = OmegaBar.negInf) := by
      rw [powMat1_eq_self hid]; exact hM
    cases exists_path_of_powMat1 M (qBSize + 2) i j hpow with | intro f hf =>
    let g : Fin (qBSize + 1) -> Fin qBSize := fun t => f (t.val + 1)
    have hdup : exists x y : Fin (qBSize + 1), x.val < y.val /\ g x = g y :=
      Classical.byContradiction fun hnodup => by
        have hinj : forall x y : Fin (qBSize + 1), g x = g y -> x = y := by
          intro x y hxy
          rcases Nat.lt_trichotomy x.val y.val with hlt | heq | hgt
          . exact False.elim (hnodup (Exists.intro x (Exists.intro y (And.intro hlt hxy))))
          . exact Fin.ext heq
          . exact False.elim (hnodup (Exists.intro y (Exists.intro x (And.intro hgt hxy.symm))))
        have hnd : NoDup ((allFin (qBSize + 1)).map g) :=
          noDup_map_inj g (allFin (qBSize + 1)) (noDup_allFin _) (fun x y _ _ => hinj x y)
        have hle := noDup_length_le ((allFin (qBSize + 1)).map g) (allFin qBSize) hnd
          (fun z _ => mem_allFin z)
        rw [List.length_map, length_allFin, length_allFin] at hle
        omega
    cases hdup with | intro x hx => cases hx with | intro y hxy =>
    let v := f (x.val + 1)
    have hiv : Not (M i v = OmegaBar.negInf) := by
      have hp := mat_ne_negInf_of_path hid f x.val 0 (fun r hr1 hr2 => hf.2.2 r (by omega))
      rw [hf.1, Nat.zero_add] at hp
      exact hp
    have hvj : Not (M v j = OmegaBar.negInf) := by
      have hp := mat_ne_negInf_of_path hid f (qBSize + 1 - y.val) (y.val + 1)
        (fun r hr1 hr2 => hf.2.2 r (by omega))
      have hidx : y.val + 1 + (qBSize + 1 - y.val) + 1 = qBSize + 3 := by omega
      rw [hidx, hf.2.1] at hp
      have hfv : f (y.val + 1) = v := hxy.2.symm
      rw [<- hfv]; exact hp
    have hvv : Not (M v v = OmegaBar.negInf) := by
      have hp := mat_ne_negInf_of_path hid f (y.val - x.val - 1) (x.val + 1)
        (fun r hr1 hr2 => hf.2.2 r (by omega))
      have hidx : x.val + 1 + (y.val - x.val - 1) + 1 = y.val + 1 := by omega
      rw [hidx] at hp
      have hfv : g x = g y := hxy.2
      dsimp only [g] at hfv
      rw [<- hfv] at hp
      exact hp
    exact Exists.intro v (Exists.intro v ((mem_contribIdemMid_iff M C v v).mpr
      (Exists.intro i (Exists.intro j (And.intro hij (And.intro hiv (And.intro hvj (And.intro hvv hvv))))))))

/-! ## Section 4: Middle-Child Splitting and Faults (`Section 6.3`) -/

/-- Splits `x :: y :: zs` into `(middleChildren, lastChild)` with nonempty `middleChildren`. -/
def splitMiddleAndLast {alpha : Type} (x y : alpha) : List alpha -> Prod (List alpha) alpha
  | [] => ([x], y)
  | z :: zs =>
      let p := splitMiddleAndLast y z zs
      (x :: p.1, p.2)

/-- The middle-children list produced by `splitMiddleAndLast` is always nonempty. -/
theorem splitMiddleAndLast_nonempty {alpha : Type} (x y : alpha) (zs : List alpha) :
    1 <= (splitMiddleAndLast x y zs).1.length := by
  induction zs generalizing x y with
  | nil => simp [splitMiddleAndLast]
  | cons z zs _ => simp [splitMiddleAndLast]

/-- Concatenating `middleChildren` and `[lastChild]` reconstructs `x :: y :: zs`. -/
theorem splitMiddleAndLast_append {alpha : Type} (x y : alpha) (zs : List alpha) :
    (splitMiddleAndLast x y zs).1 ++ [(splitMiddleAndLast x y zs).2] = x :: y :: zs := by
  induction zs generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    simp only [splitMiddleAndLast, List.cons_append]
    exact congrArg (List.cons x) (ih y z)

/-- The right-most element returned by `splitMiddleAndLast` coincides with `lastStep x (y :: zs)`. -/
theorem splitMiddleAndLast_last_eq {alpha : Type} (x y : alpha) (zs : List alpha) :
    (splitMiddleAndLast x y zs).2 = lastStep x (y :: zs) := by
  induction zs generalizing x y with
  | nil => rfl
  | cons z zs ih => exact ih y z

/-- Every element in `(splitMiddleAndLast x y zs).1` belongs to `x :: y :: zs`. -/
theorem mem_splitMiddleAndLast_fst {alpha : Type} {m x y : alpha} {zs : List alpha}
    (hm : MemL m (splitMiddleAndLast x y zs).1) : MemL m (x :: y :: zs) := by
  rw [<- splitMiddleAndLast_append x y zs]
  exact List.mem_append.mpr (Or.inl hm)

/-- Proposition 6.2: every descendant node `(nu, Cnu)` of a valid `WordFactTree` on a word
    with `B.eval w != NMax.negInf` has a valid, nonempty contributor set `Cnu`. -/
inductive SubtreeAt {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) :
    ContribMatrix qBSize -> WordFactTree sigmaSize qASize ->
    ContribMatrix qBSize -> WordFactTree sigmaSize qASize -> Prop where
  | here (C : ContribMatrix qBSize) (t : WordFactTree sigmaSize qASize) :
      SubtreeAt B C t C t
  | binL {C : ContribMatrix qBSize} {l r : WordFactTree sigmaSize qASize}
      {Cnu : ContribMatrix qBSize} {nu : WordFactTree sigmaSize qASize} :
      SubtreeAt B (contribBinLeft (wordTreeMat B l) (wordTreeMat B r) C) l Cnu nu ->
      SubtreeAt B C (.bin l r) Cnu nu
  | binR {C : ContribMatrix qBSize} {l r : WordFactTree sigmaSize qASize}
      {Cnu : ContribMatrix qBSize} {nu : WordFactTree sigmaSize qASize} :
      SubtreeAt B (contribBinRight (wordTreeMat B l) (wordTreeMat B r) C) r Cnu nu ->
      SubtreeAt B C (.bin l r) Cnu nu
  | idemFirst {C : ContribMatrix qBSize} {c0 c1 c2 : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)}
      {Cnu : ContribMatrix qBSize} {nu : WordFactTree sigmaSize qASize} :
      SubtreeAt B (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) c0 Cnu nu ->
      SubtreeAt B C (.idem c0 c1 c2 cs) Cnu nu
  | idemMid {C : ContribMatrix qBSize} {c0 c1 c2 m : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)}
      {Cnu : ContribMatrix qBSize} {nu : WordFactTree sigmaSize qASize} :
      MemL m (splitMiddleAndLast c1 c2 cs).1 ->
      SubtreeAt B (contribIdemMid (wordTreeMat B c0) C) m Cnu nu ->
      SubtreeAt B C (.idem c0 c1 c2 cs) Cnu nu
  | idemLast {C : ContribMatrix qBSize} {c0 c1 c2 : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)}
      {Cnu : ContribMatrix qBSize} {nu : WordFactTree sigmaSize qASize} :
      SubtreeAt B (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C)
        (splitMiddleAndLast c1 c2 cs).2 Cnu nu ->
      SubtreeAt B C (.idem c0 c1 c2 cs) Cnu nu

private theorem subtreeAt_contribValid {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {C : ContribMatrix qBSize} {t : WordFactTree sigmaSize qASize}
    {Cnu : ContribMatrix qBSize} {nu : WordFactTree sigmaSize qASize}
    (hsub : SubtreeAt B C t Cnu nu) (hv : ValidWordFactTree A B t)
    (hc : ContribValid (wordTreeMat B t) C) :
    ValidWordFactTree A B nu /\ ContribValid (wordTreeMat B nu) Cnu := by
  induction hsub with
  | here _ _ => exact And.intro hv hc
  | @binL _ l r _ _ _ ih =>
    cases hv with | bin hvl hvr _ =>
    have hm : wordTreeMat B (.bin l r) = Mat.mul srOmegaBar (wordTreeMat B l) (wordTreeMat B r) := by
      dsimp only [wordTreeMat, wordTreeValB]; exact Mat.barNMax_mul _ _
    exact ih hvl (contribValid_binLeft hm hc)
  | @binR _ l r _ _ _ ih =>
    cases hv with | bin hvl hvr _ =>
    have hm : wordTreeMat B (.bin l r) = Mat.mul srOmegaBar (wordTreeMat B l) (wordTreeMat B r) := by
      dsimp only [wordTreeMat, wordTreeValB]; exact Mat.barNMax_mul _ _
    exact ih hvr (contribValid_binRight hm hc)
  | @idemFirst C c0 c1 c2 cs _ _ _ ih =>
    have hi := validWordFactTree_idem_children_eq hv
    cases hv with | idem hvc0 _ _ _ _ _ _ _ =>
    have hc' : ContribValid (wordTreeMat B c0) (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) := by
      rw [hi.1] at hc
      exact contribValid_binLeft hi.2.2.symm hc
    exact ih hvc0 hc'
  | @idemMid C c0 c1 c2 m cs _ _ hm _ ih =>
    have hi := validWordFactTree_idem_children_eq hv
    cases hv with | idem hvc0 hvc1 hvc2 hvcs _ _ _ _ =>
    have hm_all := mem_splitMiddleAndLast_fst hm
    have hvm : ValidWordFactTree A B m := by
      cases List.mem_cons.mp hm_all with
      | inl h1 => rw [h1]; exact hvc1
      | inr h1 => cases List.mem_cons.mp h1 with
        | inl h2 => rw [h2]; exact hvc2
        | inr h3 => exact hvcs m h3
    have hm_eq := hi.2.1 m (List.mem_cons_of_mem c0 hm_all)
    have hc_mid : ContribValid (wordTreeMat B m) (contribIdemMid (wordTreeMat B c0) C) := by
      rw [hi.1] at hc
      rw [hm_eq]
      exact contribValid_idemMid hi.2.2 hc
    exact ih hvm hc_mid
  | @idemLast C c0 c1 c2 cs _ _ _ ih =>
    have hi := validWordFactTree_idem_children_eq hv
    cases hv with | idem hvc0 hvc1 hvc2 hvcs _ _ _ _ =>
    have hlast_mem : MemL (splitMiddleAndLast c1 c2 cs).2 (c1 :: c2 :: cs) := by
      rw [splitMiddleAndLast_last_eq]; exact lastStep_mem _ _
    have hvl : ValidWordFactTree A B (splitMiddleAndLast c1 c2 cs).2 := by
      cases List.mem_cons.mp hlast_mem with
      | inl h1 => rw [h1]; exact hvc1
      | inr h1 => cases List.mem_cons.mp h1 with
        | inl h2 => rw [h2]; exact hvc2
        | inr h3 => exact hvcs _ h3
    have hl_eq := hi.2.1 _ (List.mem_cons_of_mem c0 hlast_mem)
    have hc_last : ContribValid (wordTreeMat B (splitMiddleAndLast c1 c2 cs).2)
        (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C) := by
      rw [hi.1] at hc
      rw [hl_eq]
      exact contribValid_binRight hi.2.2.symm hc
    exact ih hvl hc_last

/-- Proposition 6.2: every node `(nu, Cnu)` reachable from the root of a valid `WordFactTree`
    on a word with `B.eval w != NMax.negInf` has a valid and nonempty contributor set. -/
theorem prop6_2_contributors_nonempty {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} (B : MaxPlusAutomaton sigmaSize qBSize)
    {t : WordFactTree sigmaSize qASize} (hv : ValidWordFactTree A B t)
    (hB : Not (B.eval (wordTreeWord t) = NMax.negInf))
    {Cnu : ContribMatrix qBSize} {nu : WordFactTree sigmaSize qASize}
    (hsub : SubtreeAt B (rootContributors B (wordTreeMat B t)) t Cnu nu) :
    ContribValid (wordTreeMat B nu) Cnu := by
  have hroot : ContribValid (wordTreeMat B t) (rootContributors B (wordTreeMat B t)) := by
    have heq : wordTreeMat B t = Mat.barNMax (B.evalMat (wordTreeWord t)) := by
      dsimp only [wordTreeMat]; rw [wordTreeValB_eq_evalMat]
    rw [heq]
    exact contribValid_root B (wordTreeWord t) hB
  exact (subtreeAt_contribValid hsub hv hroot).2

/-- Fault criterion on a middle child of an idempotent node (Definition 6.3): positive weight in `A`
    (`x = 1`) and zero projected weight on all contributing pairs in `C`. -/
def IsFaultNode {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (C : ContribMatrix qBSize)
    (t : WordFactTree sigmaSize qASize) : Prop :=
  NMax.bar (.fin (wordTreeValA t)) = OmegaBar.one /\
  forall i j : Fin qBSize, C i j = true -> wordTreeMat B t i j = OmegaBar.zero

/-- Equivalent semigroup-level characterization of `IsFaultNode`. -/
theorem isFaultNode_iff_alpha {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {C : ContribMatrix qBSize} {t : WordFactTree sigmaSize qASize}
    (hv : ValidWordFactTree A B t) :
    IsFaultNode B C t <->
      exists p q M, wordTreeAlpha B t = SemigroupElem.elem p OmegaBar.one q M /\
        forall i j : Fin qBSize, C i j = true -> M i j = OmegaBar.zero := by
  have ha := validWordFactTree_alpha_eq hv
  constructor
  . intro hf
    refine Exists.intro (wordTreeSrc t) (Exists.intro (wordTreeDst t) (Exists.intro (wordTreeMat B t)
      (And.intro ?_ hf.2)))
    rw [ha, hf.1]
  . intro hf
    cases hf with | intro p hp => cases hp with | intro q hq => cases hq with | intro M hm =>
    have heq := ha.symm.trans hm.1
    injection heq with _ hx _ hmat
    refine And.intro hx (fun i j hij => by rw [hmat]; exact hm.2 i j hij)

/-- Inductive predicate asserting that a `WordFactTree` (evaluated under top-down contributor
    matrix `C`) contains a fault middle child at some idempotent node. -/
inductive HasFault {sigmaSize qASize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) :
    ContribMatrix qBSize -> WordFactTree sigmaSize qASize -> Prop where
  | binL {C : ContribMatrix qBSize} {l r : WordFactTree sigmaSize qASize} :
      HasFault B (contribBinLeft (wordTreeMat B l) (wordTreeMat B r) C) l ->
      HasFault B C (.bin l r)
  | binR {C : ContribMatrix qBSize} {l r : WordFactTree sigmaSize qASize} :
      HasFault B (contribBinRight (wordTreeMat B l) (wordTreeMat B r) C) r ->
      HasFault B C (.bin l r)
  | idemMidFault {C : ContribMatrix qBSize}
      {c0 c1 c2 m : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)} :
      MemL m (splitMiddleAndLast c1 c2 cs).1 ->
      IsFaultNode B (contribIdemMid (wordTreeMat B c0) C) m ->
      HasFault B C (.idem c0 c1 c2 cs)
  | idemFirst {C : ContribMatrix qBSize}
      {c0 c1 c2 : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)} :
      HasFault B (contribBinLeft (wordTreeMat B c0) (wordTreeMat B c0) C) c0 ->
      HasFault B C (.idem c0 c1 c2 cs)
  | idemMidSub {C : ContribMatrix qBSize}
      {c0 c1 c2 m : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)} :
      MemL m (splitMiddleAndLast c1 c2 cs).1 ->
      HasFault B (contribIdemMid (wordTreeMat B c0) C) m ->
      HasFault B C (.idem c0 c1 c2 cs)
  | idemLast {C : ContribMatrix qBSize}
      {c0 c1 c2 : WordFactTree sigmaSize qASize}
      {cs : List (WordFactTree sigmaSize qASize)} :
      HasFault B (contribBinRight (wordTreeMat B c0) (wordTreeMat B c0) C)
        (splitMiddleAndLast c1 c2 cs).2 ->
      HasFault B C (.idem c0 c1 c2 cs)

end PNP.DaviaudPT25

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25WitnessAndEquivalenceCore

/-!
# Section 10a: Sharp-Flat Expressions, `(A_n, B_n)` Family, and Height-`n` Witnesses

This module formalizes Sections 10.1-10.2 (`Definitions 10.1-10.3`, `Proposition 10.4`, and
`Proposition 10.7`) of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Sharp-Flat Expressions and Tractable Height Reduction (Section 1 / Paper Prop 10.4):**
   - `SharpFlatExpr`, `evalExpr`, `exprHeight`, and `prop10_4_tractable_of_height`.
   - Strengthens the inductive invariant to `SemigroupElem.entryLe g' g /\ g'.bar = g.bar` and
     outputs `g'^b` in the `stab` branch with `wt = infty` via `SemigroupElem.flat_entryLe_stab`.
2. **Automata Family `(A_n, B_n)` and Block-Diagonal Algebra (Section 2 / Paper Sec 10.1):**
   - `autAn`, `autBn1`, `autBnm`, `autBn` (`1 + 3 * (n - 1)` states for `n >= 1`), and block
     projections `block1` / `blockM` commuting with `Mat.mul`, `Mat.bar`, `Mat.stab`, `Mat.flat`.
3. **Existence of Height-`n` Tractable Witnesses (Section 3 / Paper Prop 10.7):**
   - Explicit middle-out expression `witnessExprAnBn` of exact height `n` realizing a tractable
     witness in `M_{A_n, B_n}` (`prop10_7_height_n_witness`).
-/


set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Sharp-Flat Expressions and `Proposition 10.4` -/

/-- Decidability of `Mat.IsPathIdempotent` on finite `Omega` matrices. -/
instance instDecidableMatIsPathIdempotent {d : Nat} (M : Mat Omega d d) :
    Decidable (Mat.IsPathIdempotent M) :=
  inferInstanceAs (Decidable (Mat.mul srOmegaBar (Mat.bar M) (Mat.bar M) = Mat.bar M))

/-- Decidability of `SemigroupElem.IsPathIdempotent`. -/
instance instDecidableSemigroupElemIsPathIdempotent {qSize d : Nat}
    (e : SemigroupElem qSize d Omega) : Decidable (e.IsPathIdempotent) := by
  cases e with
  | bot => exact isFalse (fun h => h)
  | elem p _ q M =>
    exact inferInstanceAs (Decidable (p = q /\ Mat.IsPathIdempotent M))

/-- Syntax tree of sharp-flat expressions over single-letter generators of `M_{A,B}`
    (`Definition 10.1`). -/
inductive SharpFlatExpr (sigmaSize qASize : Nat) : Type where
  | gen (a : Fin sigmaSize) (p q : Fin qASize) : SharpFlatExpr sigmaSize qASize
  | mul (s t : SharpFlatExpr sigmaSize qASize) : SharpFlatExpr sigmaSize qASize
  | stab (s : SharpFlatExpr sigmaSize qASize) : SharpFlatExpr sigmaSize qASize
  | flat (s : SharpFlatExpr sigmaSize qASize) : SharpFlatExpr sigmaSize qASize
  deriving DecidableEq

/-- Projection `pi` evaluating a `SharpFlatExpr` in `M_{A,B} union {bot}` (`Definition 10.1`). -/
def evalExpr {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    SharpFlatExpr sigmaSize qASize -> SemigroupElem qASize qBSize Omega
  | .gen a p q => (genStepBar A B a p q).ofBar
  | .mul s t => (evalExpr A B s).mul srOmega (evalExpr A B t)
  | .stab s =>
      let v := evalExpr A B s
      if v.IsPathIdempotent then v.stab else .bot
  | .flat s =>
      let v := evalExpr A B s
      if v.IsPathIdempotent then v.flat else .bot

/-- Nesting height of `#` and `b` operations in a `SharpFlatExpr` (`Definition 10.2`). -/
def exprHeight {sigmaSize qASize : Nat} : SharpFlatExpr sigmaSize qASize -> Nat
  | .gen _ _ _ => 0
  | .mul s t => Nat.max (exprHeight s) (exprHeight t)
  | .stab s => exprHeight s + 1
  | .flat s => exprHeight s + 1

/-- Every non-`bot` evaluation of a `SharpFlatExpr` lies in `InMAsymAB A B`. -/
theorem evalExpr_inMAsymAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (s : SharpFlatExpr sigmaSize qASize) (hnb : Not (evalExpr A B s = .bot)) :
    InMAsymAB A B (evalExpr A B s) := by
  induction s with
  | gen a p q => exact InMAsymAB.gen a p q
  | mul s1 s2 ih1 ih2 =>
    dsimp only [evalExpr] at hnb
    dsimp only [evalExpr]
    have hnb1 : Not (evalExpr A B s1 = .bot) := fun h => by rw [h] at hnb; exact hnb rfl
    have hnb2 : Not (evalExpr A B s2 = .bot) := fun h => by
      cases h1 : evalExpr A B s1 with
      | bot => exact hnb1 h1
      | elem _ _ _ _ => rw [h1, h] at hnb; exact hnb rfl
    exact InMAsymAB.mul (ih1 hnb1) (ih2 hnb2)
  | stab s1 ih1 =>
    dsimp only [evalExpr] at hnb
    dsimp only [evalExpr]
    by_cases hpid : (evalExpr A B s1).IsPathIdempotent
    . rw [ite_eq_left hpid]
      have hnb1 : Not (evalExpr A B s1 = .bot) := fun h => by rw [h] at hpid; cases hpid
      exact InMAsymAB.stab (ih1 hnb1) hpid
    . rw [ite_eq_right hpid] at hnb; exact absurd rfl hnb
  | flat s1 ih1 =>
    dsimp only [evalExpr] at hnb
    dsimp only [evalExpr]
    by_cases hpid : (evalExpr A B s1).IsPathIdempotent
    . rw [ite_eq_left hpid]
      have hnb1 : Not (evalExpr A B s1 = .bot) := fun h => by rw [h] at hpid; cases hpid
      exact InMAsymAB.flat (ih1 hnb1) hpid
    . rw [ite_eq_right hpid] at hnb; exact absurd rfl hnb

/-- Every element of `InMAsymAB A B` is realized by some `SharpFlatExpr`. -/
theorem inMAsymAB_exists_expr {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {g : SemigroupElem qASize qBSize Omega} (hg : InMAsymAB A B g) :
    exists s : SharpFlatExpr sigmaSize qASize, evalExpr A B s = g := by
  induction hg with
  | gen a p q => exact Exists.intro (.gen a p q) rfl
  | mul _ _ ih1 ih2 =>
    cases ih1 with | intro s1 hs1 => cases ih2 with | intro s2 hs2 =>
    exact Exists.intro (.mul s1 s2) (by dsimp only [evalExpr]; rw [hs1, hs2])
  | stab _ hpid ih =>
    cases ih with | intro s1 hs1 =>
    exact Exists.intro (.stab s1) (by dsimp only [evalExpr]; rw [hs1, ite_eq_left hpid])
  | flat _ hpid ih =>
    cases ih with | intro s1 hs1 =>
    exact Exists.intro (.flat s1) (by dsimp only [evalExpr]; rw [hs1, ite_eq_left hpid])

private theorem mat_stab_mono {d : Nat} {M1 M2 : Mat Omega d d}
    (hle : Mat.le srOmega M1 M2) : Mat.le srOmega (Mat.stab M1) (Mat.stab M2) := by
  dsimp only [Mat.stab]
  have hd : Mat.le srOmega (fun i j => if i = j then Omega.stab (M1 i i) else M1 i j)
      (fun i j => if i = j then Omega.stab (M2 i i) else M2 i j) := by
    intro i j
    dsimp only [srOmega]
    by_cases hij : i = j
    . subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      have h := hle i i
      dsimp only [srOmega] at h
      cases h1 : M1 i i <;> cases h2 : M2 i i <;> rw [h1, h2] at h <;>
        first | trivial | cases h
    . rw [ite_eq_right hij, ite_eq_right hij]; exact hle i j
  exact Mat.mul_le_mul srOmega (Mat.mul_le_mul srOmega hle hd) hle

private theorem omega_add_eq_infty_cases {x y : Omega} (h : Omega.add x y = .infty) :
    (x = .infty /\ Not (y = .negInf)) \/ (Not (x = .negInf) /\ y = .infty) := by
  cases x <;> cases y <;> simp_all [Omega.add]

private theorem omega_add_infty_ofBar {y : Omega} (hy : Not (y = .negInf)) :
    Omega.add .infty (Omega.ofBar (Omega.bar y)) = .infty := by
  cases y with
  | negInf => exact absurd rfl hy
  | zero => rfl
  | one => rfl
  | infty => rfl

private theorem omega_add_ofBar_infty {x : Omega} (hx : Not (x = .negInf)) :
    Omega.add (Omega.ofBar (Omega.bar x)) .infty = .infty := by
  cases x with
  | negInf => exact absurd rfl hx
  | zero => rfl
  | one => rfl
  | infty => rfl

private theorem prop10_4_ind {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (s : SharpFlatExpr sigmaSize qASize) :
    forall p q M, evalExpr A B s = .elem p .infty q M ->
      exists k : Nat, exists M' : Mat Omega qBSize qBSize,
        k + 1 <= exprHeight s /\
        TractableShape A B k (.elem p .infty q M') /\
        Mat.le srOmega M' M /\
        Mat.bar M' = Mat.bar M := by
  induction s with
  | gen a p0 q0 =>
    intro p q M hev
    dsimp only [evalExpr, genStepBar, genStepNMax, SemigroupElem.barNMax, SemigroupElem.ofBar] at hev
    cases htr : A.trans a p0 q0 with
    | negInf => rw [htr] at hev; cases hev
    | fin n =>
      rw [htr] at hev
      dsimp only [SemigroupElem.barNMax, SemigroupElem.ofBar] at hev
      injection hev with _ hwt _ _
      cases n <;> cases hwt
  | mul s1 s2 ih1 ih2 =>
    intro p q M hev
    dsimp only [evalExpr] at hev
    cases hv1 : evalExpr A B s1 with
    | bot => rw [hv1] at hev; cases hev
    | elem p1 x1 r1 M1 =>
      cases hv2 : evalExpr A B s2 with
      | bot => rw [hv1, hv2] at hev; cases hev
      | elem p2 x2 q2 M2 =>
        rw [hv1, hv2] at hev
        dsimp only [SemigroupElem.mul] at hev
        by_cases hr : r1 = p2
        . rw [ite_eq_left hr] at hev
          injection hev with hp hwt hq hM
          subst hr; subst hp; subst hq; subst hM
          have hin1 : InMAsymAB A B (.elem p1 x1 r1 M1) := by
            rw [<- hv1]; exact evalExpr_inMAsymAB A B s1 (by rw [hv1]; intro h; cases h)
          have hin2 : InMAsymAB A B (.elem r1 x2 q2 M2) := by
            rw [<- hv2]; exact evalExpr_inMAsymAB A B s2 (by rw [hv2]; intro h; cases h)
          cases omega_add_eq_infty_cases hwt with
          | inl hx1 =>
            cases hx1 with | intro hx1eq hx2ne =>
            subst hx1eq
            cases ih1 p1 r1 M1 hv1 with | intro k hk => cases hk with | intro M1' h1 =>
            cases h1 with | intro hkh h12 => cases h12 with | intro hts h13 =>
            cases h13 with | intro hle1 hbar1 =>
            have he2 : InMBarAB A B (SemigroupElem.elem r1 x2 q2 M2).bar :=
              inMAsymAB_bar_inMBarAB A B hin2
            have hts' := tractableShape_mulR hts he2
            dsimp only [SemigroupElem.bar, SemigroupElem.ofBar, SemigroupElem.mul, srOmega] at hts'
            rw [ite_eq_left rfl, omega_add_infty_ofBar hx2ne] at hts'
            refine Exists.intro k (Exists.intro (Mat.mul srOmega M1' (Mat.ofBar (Mat.bar M2)))
              (And.intro (Nat.le_trans hkh (Nat.le_max_left _ _)) (And.intro hts' (And.intro ?_ ?_))))
            . exact Mat.mul_le_mul srOmega hle1 (Mat.ofBar_bar_le M2)
            . rw [Mat.bar_mul, Mat.bar_mul, hbar1, Mat.bar_ofBar]
          | inr hx2 =>
            cases hx2 with | intro hx1ne hx2eq =>
            subst hx2eq
            cases ih2 r1 q2 M2 hv2 with | intro k hk => cases hk with | intro M2' h2 =>
            cases h2 with | intro hkh h22 => cases h22 with | intro hts h23 =>
            cases h23 with | intro hle2 hbar2 =>
            have he1 : InMBarAB A B (SemigroupElem.elem p1 x1 r1 M1).bar :=
              inMAsymAB_bar_inMBarAB A B hin1
            have hts' := tractableShape_mulL hts he1
            dsimp only [SemigroupElem.bar, SemigroupElem.ofBar, SemigroupElem.mul, srOmega] at hts'
            rw [ite_eq_left rfl, omega_add_ofBar_infty hx1ne] at hts'
            refine Exists.intro k (Exists.intro (Mat.mul srOmega (Mat.ofBar (Mat.bar M1)) M2')
              (And.intro (Nat.le_trans hkh (Nat.le_max_right _ _)) (And.intro hts' (And.intro ?_ ?_))))
            . exact Mat.mul_le_mul srOmega (Mat.ofBar_bar_le M1) hle2
            . rw [Mat.bar_mul, Mat.bar_mul, Mat.bar_ofBar, hbar2]
        . rw [ite_eq_right hr] at hev; cases hev
  | stab s1 ih1 =>
    intro p q M hev
    dsimp only [evalExpr] at hev
    by_cases hpid : (evalExpr A B s1).IsPathIdempotent
    . rw [ite_eq_left hpid] at hev
      cases hv1 : evalExpr A B s1 with
      | bot => rw [hv1] at hpid; cases hpid
      | elem p1 x1 q1 M1 =>
        rw [hv1] at hpid hev
        cases hpid with | intro hpq1 hMp1 =>
        subst hpq1
        dsimp only [SemigroupElem.stab] at hev
        rw [ite_eq_left rfl] at hev
        injection hev with hp hwt hq hM
        subst hp; subst hq; subst hM
        have hin1 : InMAsymAB A B (.elem p1 x1 p1 M1) := by
          rw [<- hv1]; exact evalExpr_inMAsymAB A B s1 (by rw [hv1]; intro h; cases h)
        cases x1 with
        | negInf => cases hwt
        | zero => cases hwt
        | one =>
          have he : InMBarAB A B (SemigroupElem.elem p1 .one p1 M1).bar :=
            inMAsymAB_bar_inMBarAB A B hin1
          have hid : (SemigroupElem.elem p1 .one p1 M1).bar.IsIdempotent := by
            dsimp only [SemigroupElem.IsIdempotent, SemigroupElem.bar, SemigroupElem.mul]
            rw [ite_eq_left rfl]
            dsimp only [Omega.bar]
            have hadd : srOmegaBar.add OmegaBar.one OmegaBar.one = OmegaBar.one := rfl
            rw [hadd, hMp1]
          have hnb : Not ((SemigroupElem.elem p1 .one p1 M1).bar = .bot) := by
            intro h; cases h
          have hcore := TractableCore.base (SemigroupElem.elem p1 .one p1 M1).bar he hid hnb
          have hts : TractableShape A B 0 (SemigroupElem.elem p1 .one p1 M1).bar.ofBar.stab :=
            Exists.intro _ (Exists.intro none (Exists.intro none
              (And.intro hcore (And.intro (fun _ h => by cases h) (And.intro (fun _ h => by cases h) rfl)))))
          dsimp only [SemigroupElem.bar, SemigroupElem.ofBar, SemigroupElem.stab, Omega.bar, Omega.ofBar,
            Omega.stab] at hts
          rw [ite_eq_left rfl] at hts
          refine Exists.intro 0 (Exists.intro (Mat.stab (Mat.ofBar (Mat.bar M1)))
            (And.intro (by dsimp only [exprHeight]; omega) (And.intro hts (And.intro ?_ ?_))))
          . exact mat_stab_mono (Mat.ofBar_bar_le M1)
          . have hpid_bar : Mat.IsPathIdempotent (Mat.ofBar (Mat.bar M1)) := by
              dsimp only [Mat.IsPathIdempotent]; rw [Mat.bar_ofBar]; exact hMp1
            rw [Mat.bar_stab_of_pathIdem hpid_bar, Mat.bar_ofBar, Mat.bar_stab_of_pathIdem hMp1]
        | infty =>
          cases ih1 p1 p1 M1 hv1 with | intro k hk => cases hk with | intro M1' h1 =>
          cases h1 with | intro hkh h12 => cases h12 with | intro hts h13 =>
          cases h13 with | intro hle1 hbar1 =>
          have hMp1' : Mat.IsPathIdempotent M1' := by
            dsimp only [Mat.IsPathIdempotent]; rw [hbar1]; exact hMp1
          have hpid' : (SemigroupElem.elem p1 .infty p1 M1').IsPathIdempotent :=
            And.intro rfl hMp1'
          have hts' := tractableShape_flat hts hpid'
          dsimp only [SemigroupElem.flat] at hts'
          rw [ite_eq_left rfl] at hts'
          have hflat_le : SemigroupElem.entryLe (SemigroupElem.elem p1 .infty p1 M1').flat
              (SemigroupElem.elem p1 .infty p1 M1).flat :=
            SemigroupElem.flat_entryLe_flat hpid' (And.intro rfl hMp1)
              (And.intro rfl (And.intro rfl (And.intro trivial hle1)))
          have hflat_stab : SemigroupElem.entryLe (SemigroupElem.elem p1 .infty p1 M1).flat
              (SemigroupElem.elem p1 .infty p1 M1).stab :=
            SemigroupElem.flat_entryLe_stab (And.intro rfl hMp1)
          have hle_all := SemigroupElem.entryLe_trans hflat_le hflat_stab
          dsimp only [SemigroupElem.flat, SemigroupElem.stab] at hle_all
          rw [ite_eq_left rfl, ite_eq_left rfl] at hle_all
          dsimp only [SemigroupElem.entryLe] at hle_all
          refine Exists.intro (k + 1) (Exists.intro (Mat.flat M1')
            (And.intro (by dsimp only [exprHeight]; omega) (And.intro hts' (And.intro hle_all.2.2.2 ?_))))
          rw [Mat.bar_flat_of_pathIdem hMp1', hbar1, Mat.bar_stab_of_pathIdem hMp1]
    . rw [ite_eq_right hpid] at hev; cases hev
  | flat s1 ih1 =>
    intro p q M hev
    dsimp only [evalExpr] at hev
    by_cases hpid : (evalExpr A B s1).IsPathIdempotent
    . rw [ite_eq_left hpid] at hev
      cases hv1 : evalExpr A B s1 with
      | bot => rw [hv1] at hpid; cases hpid
      | elem p1 x1 q1 M1 =>
        rw [hv1] at hpid hev
        cases hpid with | intro hpq1 hMp1 =>
        subst hpq1
        dsimp only [SemigroupElem.flat] at hev
        rw [ite_eq_left rfl] at hev
        injection hev with hp hwt hq hM
        subst hp; subst hwt; subst hq; subst hM
        cases ih1 p1 p1 M1 hv1 with | intro k hk => cases hk with | intro M1' h1 =>
        cases h1 with | intro hkh h12 => cases h12 with | intro hts h13 =>
        cases h13 with | intro hle1 hbar1 =>
        have hMp1' : Mat.IsPathIdempotent M1' := by
          dsimp only [Mat.IsPathIdempotent]; rw [hbar1]; exact hMp1
        have hpid' : (SemigroupElem.elem p1 .infty p1 M1').IsPathIdempotent :=
          And.intro rfl hMp1'
        have hts' := tractableShape_flat hts hpid'
        dsimp only [SemigroupElem.flat] at hts'
        rw [ite_eq_left rfl] at hts'
        have hflat_le : SemigroupElem.entryLe (SemigroupElem.elem p1 .infty p1 M1').flat
            (SemigroupElem.elem p1 .infty p1 M1).flat :=
          SemigroupElem.flat_entryLe_flat hpid' (And.intro rfl hMp1)
            (And.intro rfl (And.intro rfl (And.intro trivial hle1)))
        dsimp only [SemigroupElem.flat] at hflat_le
        rw [ite_eq_left rfl, ite_eq_left rfl] at hflat_le
        dsimp only [SemigroupElem.entryLe] at hflat_le
        refine Exists.intro (k + 1) (Exists.intro (Mat.flat M1')
          (And.intro (by dsimp only [exprHeight]; omega) (And.intro hts' (And.intro hflat_le.2.2.2 ?_))))
        rw [Mat.bar_flat_of_pathIdem hMp1', hbar1, Mat.bar_flat_of_pathIdem hMp1]
    . rw [ite_eq_right hpid] at hev; cases hev

/-- Proposition 10.4: if a witness of non-domination is given by a `#b`-expression of height
    at most `n`, then there exists a tractable witness shape of height `k + 1 <= n`. -/
theorem prop10_4_tractable_of_height {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (n : Nat) (s : SharpFlatExpr sigmaSize qASize)
    (hh : exprHeight s <= n) (hw : IsWitness A B (evalExpr A B s)) :
    exists k : Nat, exists g' : SemigroupElem qASize qBSize Omega,
      k + 1 <= n /\ TractableShape A B k g' /\ IsWitness A B g' := by
  have hwc := (isWitness_iff A B (evalExpr A B s)).mp hw
  cases hwc.2 with | intro p h1 => cases h1 with | intro q h2 => cases h2 with | intro M h3 =>
  cases prop10_4_ind A B s p q M h3.1 with | intro k hk => cases hk with | intro M' h4 =>
  cases h4 with | intro hkh h42 => cases h42 with | intro hts h43 =>
  cases h43 with | intro hle _ =>
  have hin' : InMAsymAB A B (.elem p .infty q M') := tractableShape_inMAsymAB hts
  have hle' : SemigroupElem.entryLe (.elem p .infty q M') (evalExpr A B s) := by
    rw [h3.1]; exact And.intro rfl (And.intro rfl (And.intro trivial hle))
  have hw' : IsWitness A B (.elem p .infty q M') :=
    isWitness_of_entryLe A B hin' hle' (Exists.intro p (Exists.intro q (Exists.intro M' rfl))) hw
  exact Exists.intro k (Exists.intro (.elem p .infty q M')
    (And.intro (Nat.le_trans hkh hh) (And.intro hts hw')))

/-! ## Section 2: Automata Family `(A_n, B_n)` and Block-Diagonal Algebra -/

/-- Automaton `A_n` over `Fin n`: single-state deterministic length automaton (`Section 10.1`). -/
def autAn (n : Nat) : MaxPlusAutomaton n 1 := NFA.lenAut n

/-- `autAn n` is deterministic. -/
theorem autAn_isDeterministic (n : Nat) : (autAn n).IsDeterministic := by
  refine And.intro (fun p1 p2 _ _ => Subsingleton.elim p1 p2)
    (fun _ _ q1 q2 _ _ => Subsingleton.elim q1 q2)

/-- First component automaton `B_{n,1}`: single state giving `0` on `a_1` and `1` on `a_2..a_n`. -/
def autBn1 (n : Nat) : MaxPlusAutomaton n 1 where
  init _ := NMax.fin 0
  trans a _ _ := if a.val = 0 then NMax.fin 0 else NMax.fin 1
  final _ := NMax.fin 0

/-- Three-state component automaton `B_{n,m}` (0-indexed `1 <= m < n`) from `Section 10.1`. -/
def autBnm (n m : Nat) : MaxPlusAutomaton n 3 where
  init i := if i.val = 2 then NMax.negInf else NMax.fin 0
  trans a i j :=
    match i.val, j.val with
    | 0, 0 => NMax.fin 0
    | 0, 1 => if a.val = m then NMax.fin 0 else NMax.negInf
    | 1, 0 => if m < a.val then NMax.fin 0 else NMax.negInf
    | 1, 1 =>
        if a.val = 0 then NMax.fin 1
        else if a.val = m then NMax.negInf
        else NMax.fin 0
    | 1, 2 => if a.val = m then NMax.fin 0 else NMax.negInf
    | 2, 0 => if m < a.val then NMax.fin 0 else NMax.negInf
    | 2, 1 => if m < a.val then NMax.fin 0 else NMax.negInf
    | 2, 2 => if a.val <= m then NMax.fin 0 else NMax.negInf
    | _, _ => NMax.negInf
  final j := if j.val = 0 then NMax.negInf else NMax.fin 0

/-- State count `1 + 3 * (n - 1)` of `B_n` (equals `3 * n - 2` for `n >= 1`). -/
def bnStates (n : Nat) : Nat := 1 + 3 * (n - 1)

/-- Embed state `0` of `B_{n,1}` into `Fin (bnStates n)`. -/
def stateB1 (n : Nat) : Fin (bnStates n) := Fin.mk 0 (by dsimp only [bnStates]; omega)

/-- Embed state `r : Fin 3` of component `B_{n,m}` (`1 <= m < n`) into `Fin (bnStates n)`. -/
def stateBm (n m : Nat) (hm1 : 1 <= m) (hmn : m < n) (r : Fin 3) : Fin (bnStates n) :=
  Fin.mk (1 + 3 * (m - 1) + r.val) (by dsimp only [bnStates]; have := r.isLt; omega)

private def blockOf (s : Nat) : Nat :=
  if s = 0 then 0 else (s - 1) / 3 + 1

private def localOf (s : Nat) : Fin 3 :=
  Fin.mk ((s - 1) % 3) (Nat.mod_lt _ (by omega))

private theorem blockOf_stateB1 (n : Nat) : blockOf (stateB1 n).val = 0 := rfl

private theorem blockOf_stateBm (n m : Nat) (hm1 : 1 <= m) (hmn : m < n) (r : Fin 3) :
    blockOf (stateBm n m hm1 hmn r).val = m := by
  dsimp only [blockOf, stateBm]
  have hne : Not (1 + 3 * (m - 1) + r.val = 0) := by omega
  rw [ite_eq_right hne]
  have hr := r.isLt
  omega

private theorem localOf_stateBm (n m : Nat) (hm1 : 1 <= m) (hmn : m < n) (r : Fin 3) :
    localOf (stateBm n m hm1 hmn r).val = r := by
  apply Fin.ext
  dsimp only [localOf, stateBm]
  have hr := r.isLt
  omega

private theorem state_of_block_zero {n : Nat} {s : Fin (bnStates n)} (h : blockOf s.val = 0) :
    s = stateB1 n := by
  apply Fin.ext
  dsimp only [blockOf] at h
  by_cases hs : s.val = 0
  . exact hs
  . rw [ite_eq_right hs] at h; omega

private theorem state_of_block_pos {n : Nat} {s : Fin (bnStates n)} (hs : Not (s.val = 0)) :
    exists hm1 : 1 <= blockOf s.val, exists hmn : blockOf s.val < n,
      s = stateBm n (blockOf s.val) hm1 hmn (localOf s.val) := by
  have hlt := s.isLt
  dsimp only [bnStates] at hlt
  have hb1 : 1 <= blockOf s.val := by dsimp only [blockOf]; rw [ite_eq_right hs]; omega
  have hbn : blockOf s.val < n := by dsimp only [blockOf]; rw [ite_eq_right hs]; omega
  refine Exists.intro hb1 (Exists.intro hbn ?_)
  apply Fin.ext
  dsimp only [stateBm, blockOf, localOf]
  rw [ite_eq_right hs]
  omega

/-- Disjoint-union automaton `B_n = max(B_{n,1}, B_{n,2}, ..., B_{n,n})` (`Section 10.1`). -/
def autBn (n : Nat) : MaxPlusAutomaton n (bnStates n) where
  init s :=
    if s.val = 0 then (autBn1 n).init (Fin.mk 0 Nat.zero_lt_one)
    else (autBnm n (blockOf s.val)).init (localOf s.val)
  trans a s t :=
    if s.val = 0 then
      if t.val = 0 then (autBn1 n).trans a (Fin.mk 0 Nat.zero_lt_one) (Fin.mk 0 Nat.zero_lt_one)
      else NMax.negInf
    else
      if blockOf s.val = blockOf t.val then
        (autBnm n (blockOf s.val)).trans a (localOf s.val) (localOf t.val)
      else NMax.negInf
  final s :=
    if s.val = 0 then (autBn1 n).final (Fin.mk 0 Nat.zero_lt_one)
    else (autBnm n (blockOf s.val)).final (localOf s.val)

/-- `autBn n` is total (`B_n` always has an accepting run in `B_{n,1}`). -/
theorem autBn_isTotal (n : Nat) : (autBn n).IsTotal := by
  intro w
  have h0 : forall u : List (Fin n), Not ((autBn n).evalMat u (stateB1 n) (stateB1 n) = NMax.negInf) := by
    intro u
    induction u with
    | nil =>
      dsimp only [MaxPlusAutomaton.evalMat, Mat.idMat, srNMax]
      rw [ite_eq_left rfl]; intro h; cases h
    | cons a us ih =>
      intro hneg
      have hle := Mat.add_le_mul srNMax ((autBn n).trans a) ((autBn n).evalMat us)
        (stateB1 n) (stateB1 n) (stateB1 n)
      change NMax.le (NMax.add ((autBn n).trans a (stateB1 n) (stateB1 n))
        ((autBn n).evalMat us (stateB1 n) (stateB1 n))) ((autBn n).evalMat (a :: us) (stateB1 n) (stateB1 n)) at hle
      rw [hneg] at hle
      have htr : (autBn n).trans a (stateB1 n) (stateB1 n) =
          if a.val = 0 then NMax.fin 0 else NMax.fin 1 := rfl
      rw [htr] at hle
      cases hev : (autBn n).evalMat us (stateB1 n) (stateB1 n) with
      | negInf => exact ih hev
      | fin k =>
        rw [hev] at hle
        by_cases ha : a.val = 0 <;> simp [ha, NMax.add, NMax.le] at hle
  intro hev
  have hle1 : NMax.le (finMax (bnStates n) NMax.negInf NMax.max fun q =>
      NMax.add ((autBn n).init (stateB1 n)) (NMax.add ((autBn n).evalMat w (stateB1 n) q) ((autBn n).final q)))
      ((autBn n).eval w) :=
    le_finMax srNMax (fun p => finMax (bnStates n) NMax.negInf NMax.max fun q =>
      NMax.add ((autBn n).init p) (NMax.add ((autBn n).evalMat w p q) ((autBn n).final q))) (stateB1 n)
  have hle2 : NMax.le (NMax.add ((autBn n).init (stateB1 n))
      (NMax.add ((autBn n).evalMat w (stateB1 n) (stateB1 n)) ((autBn n).final (stateB1 n))))
      (finMax (bnStates n) NMax.negInf NMax.max fun q =>
        NMax.add ((autBn n).init (stateB1 n)) (NMax.add ((autBn n).evalMat w (stateB1 n) q) ((autBn n).final q))) :=
    le_finMax srNMax (fun q =>
      NMax.add ((autBn n).init (stateB1 n)) (NMax.add ((autBn n).evalMat w (stateB1 n) q) ((autBn n).final q)))
      (stateB1 n)
  have hle := NMax.le_trans hle2 hle1
  rw [hev] at hle
  have hi : (autBn n).init (stateB1 n) = NMax.fin 0 := rfl
  have hf : (autBn n).final (stateB1 n) = NMax.fin 0 := rfl
  rw [hi, hf] at hle
  cases hw : (autBn n).evalMat w (stateB1 n) (stateB1 n) with
  | negInf => exact h0 w hw
  | fin k => rw [hw] at hle; cases hle

/-- Block-diagonal predicate on `Mat Omega (bnStates n) (bnStates n)`. -/
def IsBlockDiag (n : Nat) (M : Mat Omega (bnStates n) (bnStates n)) : Prop :=
  forall s t : Fin (bnStates n), Not (blockOf s.val = blockOf t.val) -> M s t = .negInf

/-- Extract the `1 x 1` entry of block `B_{n,1}` from a `bnStates n` matrix. -/
def block1 {n : Nat} (M : Mat Omega (bnStates n) (bnStates n)) : Omega :=
  M (stateB1 n) (stateB1 n)

/-- Extract the `3 x 3` block for `B_{n,m}` (`1 <= m < n`) from a `bnStates n` matrix. -/
def blockM {n : Nat} (m : Nat) (hm1 : 1 <= m) (hmn : m < n)
    (M : Mat Omega (bnStates n) (bnStates n)) : Mat Omega 3 3 :=
  fun i j => M (stateBm n m hm1 hmn i) (stateBm n m hm1 hmn j)

/-- `Omega` matrix of a single letter `a` in component `B_{n,m}`. -/
def matBnm (n m : Nat) (a : Fin n) : Mat Omega 3 3 :=
  Mat.ofBar (Mat.barNMax ((autBnm n m).trans a))

/-- `Omega` weight of a single letter `a` in component `B_{n,1}`. -/
def valBn1 {n : Nat} (a : Fin n) : Omega :=
  if a.val = 0 then .zero else .one

/-- Single-letter transition matrix of `autBn n` is block-diagonal. -/
theorem isBlockDiag_gen {n : Nat} (a : Fin n) :
    IsBlockDiag n (Mat.ofBar (Mat.barNMax ((autBn n).trans a))) := by
  intro s t hne
  dsimp only [Mat.ofBar, Mat.barNMax, autBn]
  by_cases hs : s.val = 0
  . rw [ite_eq_left hs]
    have ht : Not (t.val = 0) := by
      intro ht0; apply hne; dsimp only [blockOf]; rw [ite_eq_left hs, ite_eq_left ht0]
    rw [ite_eq_right ht]; rfl
  . rw [ite_eq_right hs, ite_eq_right hne]; rfl

/-- Block-1 entry of a single-letter transition matrix in `autBn n`. -/
theorem block1_gen {n : Nat} (a : Fin n) :
    block1 (Mat.ofBar (Mat.barNMax ((autBn n).trans a))) = valBn1 a := by
  dsimp only [block1, Mat.ofBar, Mat.barNMax, autBn, autBn1, stateB1, valBn1]
  by_cases ha : a.val = 0 <;> simp [ha, NMax.bar, Omega.ofBar]

/-- Block-`m` matrix of a single-letter transition matrix in `autBn n`. -/
theorem blockM_gen {n : Nat} (m : Nat) (hm1 : 1 <= m) (hmn : m < n) (a : Fin n) :
    blockM m hm1 hmn (Mat.ofBar (Mat.barNMax ((autBn n).trans a))) = matBnm n m a := by
  funext i j
  dsimp only [blockM, matBnm, Mat.ofBar, Mat.barNMax, autBn]
  have hs : Not ((stateBm n m hm1 hmn i).val = 0) := by dsimp only [stateBm]; omega
  rw [ite_eq_right hs, blockOf_stateBm, blockOf_stateBm, ite_eq_left rfl,
    localOf_stateBm, localOf_stateBm]

/-- Matrix multiplication preserves `IsBlockDiag`. -/
theorem isBlockDiag_mul {n : Nat} {M1 M2 : Mat Omega (bnStates n) (bnStates n)}
    (h1 : IsBlockDiag n M1) (h2 : IsBlockDiag n M2) :
    IsBlockDiag n (Mat.mul srOmega M1 M2) := by
  intro s t hne
  have hle : Omega.le (Mat.mul srOmega M1 M2 s t) .negInf := by
    refine finMax_le srOmega _ .negInf (fun k => ?_)
    by_cases hsk : blockOf s.val = blockOf k.val
    . have hkt : Not (blockOf k.val = blockOf t.val) := fun h => hne (hsk.trans h)
      rw [h2 k t hkt]; cases M1 s k <;> trivial
    . rw [h1 s k hsk]; trivial
  cases hm : Mat.mul srOmega M1 M2 s t <;> rw [hm] at hle <;> first | rfl | cases hle

private theorem isBlockDiag_ofBar_bar {n : Nat} {M : Mat Omega (bnStates n) (bnStates n)}
    (h : IsBlockDiag n M) : IsBlockDiag n (Mat.ofBar (Mat.bar M)) := by
  intro s t hne
  dsimp only [Mat.ofBar, Mat.bar]; rw [h s t hne]; rfl

/-- Matrix stabilization preserves `IsBlockDiag`. -/
theorem isBlockDiag_stab {n : Nat} {M : Mat Omega (bnStates n) (bnStates n)}
    (h : IsBlockDiag n M) : IsBlockDiag n (Mat.stab M) := by
  dsimp only [Mat.stab]
  have hd : IsBlockDiag n (fun i j => if i = j then Omega.stab (M i i) else M i j) := by
    intro s t hne
    have hneq : Not (s = t) := fun heq => hne (by rw [heq])
    dsimp only; rw [ite_eq_right hneq]; exact h s t hne
  exact isBlockDiag_mul (isBlockDiag_mul h hd) h

/-- Matrix flattening preserves `IsBlockDiag`. -/
theorem isBlockDiag_flat {n : Nat} {M : Mat Omega (bnStates n) (bnStates n)}
    (h : IsBlockDiag n M) : IsBlockDiag n (Mat.flat M) := by
  dsimp only [Mat.flat]
  have h3 := isBlockDiag_mul (isBlockDiag_mul h h) h
  have hb := isBlockDiag_ofBar_bar h
  have hd : IsBlockDiag n (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega M M) M)) := by
    intro s t hne
    have hneq : Not (s = t) := fun heq => hne (by rw [heq])
    dsimp only [Mat.bracketDiag]; rw [ite_eq_right hneq, h3 s t hne]; rfl
  exact isBlockDiag_mul (isBlockDiag_mul hb hd) hb

/-- Block-1 projection commutes with matrix multiplication on block-diagonal matrices. -/
theorem block1_mul {n : Nat} {M1 M2 : Mat Omega (bnStates n) (bnStates n)}
    (h1 : IsBlockDiag n M1) :
    block1 (Mat.mul srOmega M1 M2) = Omega.add (block1 M1) (block1 M2) := by
  apply Omega.le_antisymm
  . refine finMax_le srOmega _ _ (fun k => ?_)
    by_cases hk : blockOf k.val = 0
    . have heq := state_of_block_zero hk; rw [heq]; exact Omega.le_refl _
    . have hne : Not (blockOf (stateB1 n).val = blockOf k.val) := by rw [blockOf_stateB1]; exact Ne.symm hk
      rw [h1 (stateB1 n) k hne]; trivial
  . exact le_finMax srOmega (fun k => Omega.add (M1 (stateB1 n) k) (M2 k (stateB1 n))) (stateB1 n)

/-- Block-`m` projection commutes with matrix multiplication on block-diagonal matrices. -/
theorem blockM_mul {n : Nat} (m : Nat) (hm1 : 1 <= m) (hmn : m < n)
    {M1 M2 : Mat Omega (bnStates n) (bnStates n)} (h1 : IsBlockDiag n M1) :
    blockM m hm1 hmn (Mat.mul srOmega M1 M2) =
      Mat.mul srOmega (blockM m hm1 hmn M1) (blockM m hm1 hmn M2) := by
  funext i j
  apply Omega.le_antisymm
  . refine finMax_le srOmega _ _ (fun k => ?_)
    by_cases hk : blockOf (stateBm n m hm1 hmn i).val = blockOf k.val
    . rw [blockOf_stateBm] at hk
      have hknz : Not (k.val = 0) := by
        intro h0; dsimp only [blockOf] at hk; rw [ite_eq_left h0] at hk; omega
      cases state_of_block_pos hknz with | intro hk1 hrest => cases hrest with | intro hkn hkeq =>
      have hk_eq_m : stateBm n (blockOf k.val) hk1 hkn (localOf k.val) =
          stateBm n m hm1 hmn (localOf k.val) := by
        apply Fin.ext; dsimp only [stateBm]; rw [<- hk]
      have hkeq2 : k = stateBm n m hm1 hmn (localOf k.val) := hkeq.trans hk_eq_m
      rw [hkeq2]
      exact le_finMax srOmega (fun r : Fin 3 =>
        Omega.add (blockM m hm1 hmn M1 i r) (blockM m hm1 hmn M2 r j)) (localOf k.val)
    . rw [h1 _ k hk]; trivial
  . refine finMax_le srOmega _ _ (fun r => ?_)
    exact le_finMax srOmega (fun k => Omega.add (M1 (stateBm n m hm1 hmn i) k)
      (M2 k (stateBm n m hm1 hmn j))) (stateBm n m hm1 hmn r)

private theorem block1_ofBar_bar {n : Nat} (M : Mat Omega (bnStates n) (bnStates n)) :
    block1 (Mat.ofBar (Mat.bar M)) = Omega.ofBar (Omega.bar (block1 M)) := rfl

private theorem blockM_ofBar_bar {n : Nat} (m : Nat) (hm1 : 1 <= m) (hmn : m < n)
    (M : Mat Omega (bnStates n) (bnStates n)) :
    blockM m hm1 hmn (Mat.ofBar (Mat.bar M)) = Mat.ofBar (Mat.bar (blockM m hm1 hmn M)) := rfl

/-- Block-1 projection commutes with matrix stabilization on block-diagonal matrices. -/
theorem block1_stab {n : Nat} {M : Mat Omega (bnStates n) (bnStates n)}
    (h : IsBlockDiag n M) :
    block1 (Mat.stab M) = Omega.add (Omega.add (block1 M) (Omega.stab (block1 M))) (block1 M) := by
  dsimp only [Mat.stab]
  have hd : IsBlockDiag n (fun i j => if i = j then Omega.stab (M i i) else M i j) := by
    intro s t hne
    have hneq : Not (s = t) := fun heq => hne (by rw [heq])
    dsimp only; rw [ite_eq_right hneq]; exact h s t hne
  rw [block1_mul (isBlockDiag_mul h hd), block1_mul h]
  have h1 : block1 (fun i j => if i = j then Omega.stab (M i i) else M i j) = Omega.stab (block1 M) := by
    dsimp only [block1]; rw [ite_eq_left rfl]
  rw [h1]

/-- Block-`m` projection commutes with matrix stabilization on block-diagonal matrices. -/
theorem blockM_stab {n : Nat} (m : Nat) (hm1 : 1 <= m) (hmn : m < n)
    {M : Mat Omega (bnStates n) (bnStates n)} (h : IsBlockDiag n M) :
    blockM m hm1 hmn (Mat.stab M) = Mat.stab (blockM m hm1 hmn M) := by
  dsimp only [Mat.stab]
  have hd : IsBlockDiag n (fun i j => if i = j then Omega.stab (M i i) else M i j) := by
    intro s t hne
    have hneq : Not (s = t) := fun heq => hne (by rw [heq])
    dsimp only; rw [ite_eq_right hneq]; exact h s t hne
  rw [blockM_mul m hm1 hmn (isBlockDiag_mul h hd), blockM_mul m hm1 hmn h]
  have hdiag : blockM m hm1 hmn (fun i j => if i = j then Omega.stab (M i i) else M i j) =
      (fun i j => if i = j then Omega.stab (blockM m hm1 hmn M i i) else blockM m hm1 hmn M i j) := by
    funext i j; dsimp only [blockM]
    by_cases hij : i = j
    . subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
    . have hneq : Not (stateBm n m hm1 hmn i = stateBm n m hm1 hmn j) := fun heq => by
        have hval := congrArg Fin.val heq; dsimp only [stateBm] at hval; exact hij (Fin.ext (by omega))
      rw [ite_eq_right hneq, ite_eq_right hij]
  rw [hdiag]

/-- Block-1 projection commutes with matrix flattening on block-diagonal matrices. -/
theorem block1_flat {n : Nat} {M : Mat Omega (bnStates n) (bnStates n)}
    (h : IsBlockDiag n M) :
    block1 (Mat.flat M) = Omega.add
      (Omega.add (Omega.ofBar (Omega.bar (block1 M)))
        (Omega.add (Omega.add (block1 M) (block1 M)) (block1 M)))
      (Omega.ofBar (Omega.bar (block1 M))) := by
  dsimp only [Mat.flat]
  have h3 := isBlockDiag_mul (isBlockDiag_mul h h) h
  have hb := isBlockDiag_ofBar_bar h
  have hd : IsBlockDiag n (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega M M) M)) := by
    intro s t hne
    have hneq : Not (s = t) := fun heq => hne (by rw [heq])
    dsimp only [Mat.bracketDiag]; rw [ite_eq_right hneq, h3 s t hne]; rfl
  rw [block1_mul (isBlockDiag_mul hb hd), block1_mul hb]
  have hbr : block1 (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega M M) M)) =
      Omega.add (Omega.add (block1 M) (block1 M)) (block1 M) := by
    have hstep : block1 (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega M M) M)) =
        block1 (Mat.mul srOmega (Mat.mul srOmega M M) M) := by
      dsimp only [block1, Mat.bracketDiag]; rw [ite_eq_left rfl]
    rw [hstep, block1_mul (isBlockDiag_mul h h), block1_mul h]
  rw [hbr, block1_ofBar_bar]

/-- Block-`m` projection commutes with matrix flattening on block-diagonal matrices. -/
theorem blockM_flat {n : Nat} (m : Nat) (hm1 : 1 <= m) (hmn : m < n)
    {M : Mat Omega (bnStates n) (bnStates n)} (h : IsBlockDiag n M) :
    blockM m hm1 hmn (Mat.flat M) = Mat.flat (blockM m hm1 hmn M) := by
  dsimp only [Mat.flat]
  have h3 := isBlockDiag_mul (isBlockDiag_mul h h) h
  have hb := isBlockDiag_ofBar_bar h
  have hd : IsBlockDiag n (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega M M) M)) := by
    intro s t hne
    have hneq : Not (s = t) := fun heq => hne (by rw [heq])
    dsimp only [Mat.bracketDiag]; rw [ite_eq_right hneq, h3 s t hne]; rfl
  rw [blockM_mul m hm1 hmn (isBlockDiag_mul hb hd), blockM_mul m hm1 hmn hb]
  have hbr : blockM m hm1 hmn (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega M M) M)) =
      Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega (blockM m hm1 hmn M) (blockM m hm1 hmn M))
        (blockM m hm1 hmn M)) := by
    funext i j; dsimp only [blockM, Mat.bracketDiag]
    have h3eq : blockM m hm1 hmn (Mat.mul srOmega (Mat.mul srOmega M M) M) =
        Mat.mul srOmega (Mat.mul srOmega (blockM m hm1 hmn M) (blockM m hm1 hmn M))
          (blockM m hm1 hmn M) := by
      rw [blockM_mul m hm1 hmn (isBlockDiag_mul h h), blockM_mul m hm1 hmn h]
    have hent : Mat.mul srOmega (Mat.mul srOmega M M) M (stateBm n m hm1 hmn i) (stateBm n m hm1 hmn j) =
        Mat.mul srOmega (Mat.mul srOmega (blockM m hm1 hmn M) (blockM m hm1 hmn M))
          (blockM m hm1 hmn M) i j := congrFun (congrFun h3eq i) j
    by_cases hij : i = j
    . subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, hent]
    . have hneq : Not (stateBm n m hm1 hmn i = stateBm n m hm1 hmn j) := fun heq => by
        have hval := congrArg Fin.val heq; dsimp only [stateBm] at hval; exact hij (Fin.ext (by omega))
      rw [ite_eq_right hneq, ite_eq_right hij, hent]
  rw [hbr, blockM_ofBar_bar]

private theorem isPathIdem_of_blocks {n : Nat} {M : Mat Omega (bnStates n) (bnStates n)}
    (hdiag : IsBlockDiag n M)
    (h1 : OmegaBar.add (Omega.bar (block1 M)) (Omega.bar (block1 M)) = Omega.bar (block1 M))
    (hM : forall m (hm1 : 1 <= m) (hmn : m < n), Mat.IsPathIdempotent (blockM m hm1 hmn M)) :
    Mat.IsPathIdempotent M := by
  dsimp only [Mat.IsPathIdempotent]
  funext s t
  rw [<- Mat.bar_mul]
  by_cases hst : blockOf s.val = blockOf t.val
  . by_cases hs0 : s.val = 0
    . have hs : s = stateB1 n := Fin.ext hs0
      have ht : t = stateB1 n := state_of_block_zero (by rw [<- hst, hs, blockOf_stateB1])
      subst hs; subst ht
      change Omega.bar (block1 (Mat.mul srOmega M M)) = Omega.bar (block1 M)
      rw [block1_mul hdiag, Omega.bar_add]; exact h1
    . have ht0 : Not (t.val = 0) := by
        intro h0; dsimp only [blockOf] at hst; rw [ite_eq_right hs0, ite_eq_left h0] at hst; omega
      cases state_of_block_pos hs0 with | intro hm1 hrest => cases hrest with | intro hmn hseq =>
      cases state_of_block_pos ht0 with | intro ht1 hrest2 => cases hrest2 with | intro htn hteq =>
      have hteq2 : t = stateBm n (blockOf s.val) hm1 hmn (localOf t.val) := by
        have hv := congrArg Fin.val hteq
        apply Fin.ext; dsimp only [stateBm] at hv; dsimp only [stateBm]; rw [hst]; exact hv
      have hsub : forall (s' t' : Fin (bnStates n)), s' = stateBm n (blockOf s.val) hm1 hmn (localOf s.val) ->
          t' = stateBm n (blockOf s.val) hm1 hmn (localOf t.val) ->
          Mat.bar (Mat.mul srOmega M M) s' t' = Mat.bar M s' t' := by
        intro s' t' hs' ht'; subst hs'; subst ht'
        change Omega.bar (blockM (blockOf s.val) hm1 hmn (Mat.mul srOmega M M) (localOf s.val) (localOf t.val)) =
          Omega.bar (blockM (blockOf s.val) hm1 hmn M (localOf s.val) (localOf t.val))
        rw [blockM_mul (blockOf s.val) hm1 hmn hdiag]
        have hid := hM (blockOf s.val) hm1 hmn
        dsimp only [Mat.IsPathIdempotent] at hid
        have := congrFun (congrFun hid (localOf s.val)) (localOf t.val)
        rw [<- Mat.bar_mul] at this
        exact this
      exact hsub s t hseq hteq2
  . dsimp only [Mat.bar]; rw [isBlockDiag_mul hdiag hdiag s t hst, hdiag s t hst]

/-- Path-idempotency of a block-diagonal `autBn n` matrix restricts to every block `m`. -/
theorem blocks_of_isPathIdem {n : Nat} {M : Mat Omega (bnStates n) (bnStates n)}
    (hdiag : IsBlockDiag n M) (hpid : Mat.IsPathIdempotent M) :
    forall m (hm1 : 1 <= m) (hmn : m < n), Mat.IsPathIdempotent (blockM m hm1 hmn M) := by
  intro m hm1 hmn
  dsimp only [Mat.IsPathIdempotent] at hpid
  dsimp only [Mat.IsPathIdempotent]
  funext i j
  rw [<- Mat.bar_mul, <- blockM_mul m hm1 hmn hdiag]
  have := congrFun (congrFun hpid (stateBm n m hm1 hmn i)) (stateBm n m hm1 hmn j)
  rw [<- Mat.bar_mul] at this
  exact this

/-- Witness non-infinity characterization on block-diagonal `autBn n` matrices. -/
theorem evalWeightBarB_autBn_lt_infty_iff {n : Nat}
    {M : Mat Omega (bnStates n) (bnStates n)} (hdiag : IsBlockDiag n M) :
    Not (evalWeightBarB (autBn n) M = .infty) <->
      (Omega.le (block1 M) .one /\
        forall m (hm1 : 1 <= m) (hmn : m < n),
          Omega.le (blockM m hm1 hmn M (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))) .one /\
          Omega.le (blockM m hm1 hmn M (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))) .one /\
          Omega.le (blockM m hm1 hmn M (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega))) .one /\
          Omega.le (blockM m hm1 hmn M (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega))) .one) := by
  rw [evalWeightBarB_lt_infty_iff]
  constructor
  . intro hall
    refine And.intro (hall (stateB1 n) (stateB1 n) (by intro h; cases h) (by intro h; cases h))
      (fun m hm1 hmn => ?_)
    have hinit : forall r : Fin 3, r.val < 2 -> Not ((autBn n).init (stateBm n m hm1 hmn r) = NMax.negInf) := by
      intro r hr; dsimp only [autBn]
      have hne : Not ((stateBm n m hm1 hmn r).val = 0) := by dsimp only [stateBm]; omega
      rw [ite_eq_right hne, localOf_stateBm]; dsimp only [autBnm]
      rw [ite_eq_right (by omega)]; intro h; cases h
    have hfin : forall r : Fin 3, 0 < r.val -> Not ((autBn n).final (stateBm n m hm1 hmn r) = NMax.negInf) := by
      intro r hr; dsimp only [autBn]
      have hne : Not ((stateBm n m hm1 hmn r).val = 0) := by dsimp only [stateBm]; omega
      rw [ite_eq_right hne, localOf_stateBm]; dsimp only [autBnm]
      rw [ite_eq_right (by omega)]; intro h; cases h
    have hi0 := hinit (Fin.mk 0 (by omega)) (show 0 < 2 by omega)
    have hi1 := hinit (Fin.mk 1 (by omega)) (show 1 < 2 by omega)
    have hf1 := hfin (Fin.mk 1 (by omega)) (show 0 < 1 by omega)
    have hf2 := hfin (Fin.mk 2 (by omega)) (show 0 < 2 by omega)
    exact And.intro (hall _ _ hi0 hf1)
      (And.intro (hall _ _ hi0 hf2) (And.intro (hall _ _ hi1 hf1) (hall _ _ hi1 hf2)))
  . intro h s t hi hf
    by_cases hst : blockOf s.val = blockOf t.val
    . by_cases hs0 : s.val = 0
      . have hs : s = stateB1 n := Fin.ext hs0
        have ht : t = stateB1 n := state_of_block_zero (by rw [<- hst, hs, blockOf_stateB1])
        rw [hs, ht]; exact h.1
      . have ht0 : Not (t.val = 0) := by
          intro h0; dsimp only [blockOf] at hst; rw [ite_eq_right hs0, ite_eq_left h0] at hst; omega
        cases state_of_block_pos hs0 with | intro hm1 hrest => cases hrest with | intro hmn hseq =>
        cases state_of_block_pos ht0 with | intro ht1 hrest2 => cases hrest2 with | intro htn hteq =>
        have hteq2 : t = stateBm n (blockOf s.val) hm1 hmn (localOf t.val) := by
          have hv := congrArg Fin.val hteq
          apply Fin.ext; dsimp only [stateBm] at hv; dsimp only [stateBm]; rw [hst]; exact hv
        have hls : (localOf s.val).val < 2 := by
          dsimp only [autBn] at hi; rw [ite_eq_right hs0] at hi; dsimp only [autBnm] at hi
          have hlt := (localOf s.val).isLt
          by_cases h2 : (localOf s.val).val = 2
          . rw [ite_eq_left h2] at hi; exact absurd rfl hi
          . omega
        have hlt_r : 0 < (localOf t.val).val := by
          dsimp only [autBn] at hf; rw [ite_eq_right ht0] at hf; dsimp only [autBnm] at hf
          by_cases h0 : (localOf t.val).val = 0
          . rw [ite_eq_left h0] at hf; exact absurd rfl hf
          . omega
        have hbm := h.2 (blockOf s.val) hm1 hmn
        rw [hseq, hteq2]
        have hs_cases : localOf s.val = Fin.mk 0 (by omega) \/ localOf s.val = Fin.mk 1 (by omega) := by
          cases hvs : (localOf s.val).val with
          | zero => left; exact Fin.ext hvs
          | succ k =>
            cases k with
            | zero => right; exact Fin.ext hvs
            | succ _ => omega
        have ht_cases : localOf t.val = Fin.mk 1 (by omega) \/ localOf t.val = Fin.mk 2 (by omega) := by
          have hlt := (localOf t.val).isLt
          cases hvt : (localOf t.val).val with
          | zero => omega
          | succ k =>
            cases k with
            | zero => left; exact Fin.ext hvt
            | succ k' =>
              cases k' with
              | zero => right; exact Fin.ext hvt
              | succ _ => omega
        rcases hs_cases with hs1 | hs1 <;> rcases ht_cases with ht1 | ht1 <;> rw [hs1, ht1]
        . exact hbm.1
        . exact hbm.2.1
        . exact hbm.2.2.1
        . exact hbm.2.2.2
    . rw [hdiag s t hst]; trivial

/-! ## Section 3: Existence of Height-`n` Tractable Witnesses (`Proposition 10.7`) -/

/-- Recursive middle-out `#b`-expression `w_k` of height `k + 1` over `Fin n` (`Prop 10.7`). -/
def witnessExprAux (n : Nat) : (k : Nat) -> k < n -> SharpFlatExpr n 1
  | 0, hk => .stab (.gen (Fin.mk 0 hk) (Fin.mk 0 Nat.zero_lt_one) (Fin.mk 0 Nat.zero_lt_one))
  | k + 1, hk =>
      let a := SharpFlatExpr.gen (Fin.mk (k + 1) hk) (Fin.mk 0 Nat.zero_lt_one) (Fin.mk 0 Nat.zero_lt_one)
      .flat (.mul a (.mul (witnessExprAux n k (Nat.lt_of_succ_lt hk)) a))

/-- Height-`n` tractable witness `#b`-expression for `(A_n, B_n)` (`n >= 1`, `Prop 10.7`). -/
def witnessExprAnBn (n : Nat) (hn : 1 <= n) : SharpFlatExpr n 1 :=
  witnessExprAux n (n - 1) (by omega)

/-- Exact height of `witnessExprAux n k hk` is `k + 1`. -/
theorem exprHeight_witnessExprAux (n : Nat) (k : Nat) (hk : k < n) :
    exprHeight (witnessExprAux n k hk) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [witnessExprAux, exprHeight]
    rw [ih (Nat.lt_of_succ_lt hk)]
    simp only [Nat.max_def]
    split <;> split <;> omega

/-- Exact height of `witnessExprAnBn n hn` is `n`. -/
theorem exprHeight_witnessExprAnBn (n : Nat) (hn : 1 <= n) :
    exprHeight (witnessExprAnBn n hn) = n := by
  dsimp only [witnessExprAnBn]; rw [exprHeight_witnessExprAux]; omega

/-- Explicit `3 x 3` `Omega` matrix constructor. -/
def mk3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Omega) : Mat Omega 3 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22
    | _, _ => .negInf

/-- Block-`m` matrix for letter `a_1` (`a.val = 0`). -/
def matA1 : Mat Omega 3 3 := mk3 .zero .negInf .negInf .negInf .one .negInf .negInf .negInf .zero
/-- Block-`m` matrix for letters `a_i` with `0 < a.val < m`. -/
def matLt : Mat Omega 3 3 := mk3 .zero .negInf .negInf .negInf .zero .negInf .negInf .negInf .zero
/-- Block-`m` matrix for letter `a_m` (`a.val = m`). -/
def matEq : Mat Omega 3 3 := mk3 .zero .zero .negInf .negInf .negInf .zero .negInf .negInf .zero
/-- Block-`m` matrix for letters `a_j` with `m < a.val`. -/
def matGt : Mat Omega 3 3 := mk3 .zero .negInf .negInf .zero .zero .negInf .zero .zero .negInf
private def matDiagInf : Mat Omega 3 3 := mk3 .zero .negInf .negInf .negInf .infty .negInf .negInf .negInf .zero
private def matMid : Mat Omega 3 3 := mk3 .zero .zero .one .negInf .negInf .zero .negInf .negInf .zero
private def matAllOne : Mat Omega 3 3 := mk3 .one .one .negInf .one .one .negInf .one .one .negInf

/-- Exhaustive case split on `Fin 3` without Mathlib `fin_cases`. -/
theorem fin3_forall {P : Fin 3 -> Prop}
    (h0 : P (Fin.mk 0 (by omega))) (h1 : P (Fin.mk 1 (by omega))) (h2 : P (Fin.mk 2 (by omega)))
    (i : Fin 3) : P i := by
  cases i with
  | mk v hv =>
    match v with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | n + 3 => omega

private theorem mat3_eq_entries {M1 M2 : Mat Omega 3 3}
    (h00 : M1 (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) = M2 (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)))
    (h01 : M1 (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) = M2 (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)))
    (h02 : M1 (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega)) = M2 (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega)))
    (h10 : M1 (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) = M2 (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)))
    (h11 : M1 (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) = M2 (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)))
    (h12 : M1 (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) = M2 (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)))
    (h20 : M1 (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega)) = M2 (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega)))
    (h21 : M1 (Fin.mk 2 (by omega)) (Fin.mk 1 (by omega)) = M2 (Fin.mk 2 (by omega)) (Fin.mk 1 (by omega)))
    (h22 : M1 (Fin.mk 2 (by omega)) (Fin.mk 2 (by omega)) = M2 (Fin.mk 2 (by omega)) (Fin.mk 2 (by omega))) :
    M1 = M2 := by
  funext i j
  cases i with
  | mk iv hiv =>
    cases j with
    | mk jv hjv =>
      match iv, jv with
      | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02
      | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12
      | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22
      | _ + 3, _ => omega | _, _ + 3 => omega

/-- Case split for `matBnm n m a` across `a.val = 0`, `< m`, `= m`, `> m`. -/
theorem matBnm_eq_cases {n m : Nat} (hm1 : 1 <= m) (a : Fin n) :
    (a.val = 0 -> matBnm n m a = matA1) /\
    (0 < a.val -> a.val < m -> matBnm n m a = matLt) /\
    (a.val = m -> matBnm n m a = matEq) /\
    (m < a.val -> matBnm n m a = matGt) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro h0
    have hnm : Not (0 = m) := by omega
    have hml : Not (m < 0) := by omega
    refine mat3_eq_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [matBnm, Mat.ofBar, Mat.barNMax, autBnm, matA1, mk3, h0, hnm, hml, NMax.bar, Omega.ofBar]
  . intro hpos hlt
    have h0 : Not (a.val = 0) := by omega
    have hnm : Not (a.val = m) := by omega
    have hml : Not (m < a.val) := by omega
    have hle : a.val <= m := by omega
    refine mat3_eq_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [matBnm, Mat.ofBar, Mat.barNMax, autBnm, matLt, mk3, h0, hnm, hml, hle, NMax.bar, Omega.ofBar]
  . intro heq
    have h0 : Not (m = 0) := by omega
    have hml : Not (m < m) := by omega
    refine mat3_eq_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [matBnm, Mat.ofBar, Mat.barNMax, autBnm, matEq, mk3, heq, h0, hml, NMax.bar, Omega.ofBar]
  . intro hgt
    have h0 : Not (a.val = 0) := by omega
    have hnm : Not (a.val = m) := by omega
    have hle : Not (a.val <= m) := by omega
    refine mat3_eq_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [matBnm, Mat.ofBar, Mat.barNMax, autBnm, matGt, mk3, h0, hnm, hgt, hle, NMax.bar, Omega.ofBar]

private theorem mat_ext3 {M1 M2 : Mat Omega 3 3}
    (h : forall i j : Fin 3, M1 i j = M2 i j) : M1 = M2 :=
  funext (fun i => funext (fun j => h i j))

private theorem matBar_ext3 {M1 M2 : Mat OmegaBar 3 3}
    (h : forall i j : Fin 3, M1 i j = M2 i j) : M1 = M2 :=
  funext (fun i => funext (fun j => h i j))

private theorem matA1_pathIdem : Mat.IsPathIdempotent matA1 :=
  matBar_ext3 (by decide)

private theorem matA1_stab : Mat.stab matA1 = matDiagInf :=
  mat_ext3 (by decide)

private theorem matLt_diagInf_pathIdem :
    Mat.IsPathIdempotent (Mat.mul srOmega matLt (Mat.mul srOmega matDiagInf matLt)) :=
  matBar_ext3 (by decide)

private theorem matLt_diagInf_flat :
    Mat.flat (Mat.mul srOmega matLt (Mat.mul srOmega matDiagInf matLt)) = matDiagInf :=
  mat_ext3 (by decide)

private theorem matEq_diagInf_pathIdem :
    Mat.IsPathIdempotent (Mat.mul srOmega matEq (Mat.mul srOmega matDiagInf matEq)) :=
  matBar_ext3 (by decide)

private theorem matEq_diagInf_flat :
    Mat.flat (Mat.mul srOmega matEq (Mat.mul srOmega matDiagInf matEq)) = matMid :=
  mat_ext3 (by decide)

private theorem matGt_mid_pathIdem :
    Mat.IsPathIdempotent (Mat.mul srOmega matGt (Mat.mul srOmega matMid matGt)) :=
  matBar_ext3 (by decide)

private theorem matGt_mid_flat :
    Mat.flat (Mat.mul srOmega matGt (Mat.mul srOmega matMid matGt)) = matAllOne :=
  mat_ext3 (by decide)

private theorem matGt_allOne_pathIdem :
    Mat.IsPathIdempotent (Mat.mul srOmega matGt (Mat.mul srOmega matAllOne matGt)) :=
  matBar_ext3 (by decide)

private theorem matGt_allOne_flat :
    Mat.flat (Mat.mul srOmega matGt (Mat.mul srOmega matAllOne matGt)) = matAllOne :=
  mat_ext3 (by decide)

private theorem witnessExprAux_eval (n : Nat) (k : Nat) (hk : k < n) :
    exists M : Mat Omega (bnStates n) (bnStates n),
      evalExpr (autAn n) (autBn n) (witnessExprAux n k hk) =
        .elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one) M /\
      TractableCore (autAn n) (autBn n) k
        (.elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one) M) /\
      IsBlockDiag n M /\
      block1 M = (if k = 0 then .zero else .one) /\
      (forall m (hm1 : 1 <= m) (hmn : m < n),
        (k < m -> blockM m hm1 hmn M = matDiagInf) /\
        (k = m -> blockM m hm1 hmn M = matMid) /\
        (m < k -> blockM m hm1 hmn M = matAllOne)) := by
  induction k with
  | zero =>
    let a0 : Fin n := Fin.mk 0 hk
    let q0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
    let e0 : SemigroupElem 1 (bnStates n) OmegaBar := genStepBar (autAn n) (autBn n) a0 q0 q0
    have he0_eq : e0.ofBar = .elem q0 .one q0 (Mat.ofBar (Mat.barNMax ((autBn n).trans a0))) := rfl
    have hdiag0 : IsBlockDiag n (Mat.ofBar (Mat.barNMax ((autBn n).trans a0))) := isBlockDiag_gen a0
    have hpidM0 : Mat.IsPathIdempotent (Mat.ofBar (Mat.barNMax ((autBn n).trans a0))) := by
      refine isPathIdem_of_blocks hdiag0 ?_ ?_
      . rw [block1_gen]; rfl
      . intro m hm1 hmn; rw [blockM_gen, (matBnm_eq_cases hm1 a0).1 rfl]; exact matA1_pathIdem
    have hpid0 : e0.ofBar.IsPathIdempotent := by rw [he0_eq]; exact And.intro rfl hpidM0
    have hid0 : e0.IsIdempotent := ((SemigroupElem.isPathIdem_ofBar_iff e0).mp hpid0).1
    have hnb0 : Not (e0 = .bot) := ((SemigroupElem.isPathIdem_ofBar_iff e0).mp hpid0).2
    have hcore0 : TractableCore (autAn n) (autBn n) 0 e0.ofBar.stab :=
      TractableCore.base e0 (InMBarAB.gen a0 q0 q0) hid0 hnb0
    have hev0 : evalExpr (autAn n) (autBn n) (witnessExprAux n 0 hk) = e0.ofBar.stab := by
      change (if e0.ofBar.IsPathIdempotent then e0.ofBar.stab else .bot) = e0.ofBar.stab
      rw [ite_eq_left hpid0]
    have hstab_eq : e0.ofBar.stab = .elem q0 .infty q0 (Mat.stab (Mat.ofBar (Mat.barNMax ((autBn n).trans a0)))) := by
      rw [he0_eq]; dsimp only [SemigroupElem.stab]; rw [ite_eq_left rfl]; rfl
    refine Exists.intro (Mat.stab (Mat.ofBar (Mat.barNMax ((autBn n).trans a0))))
      (And.intro (hev0.trans hstab_eq) (And.intro (by rw [<- hstab_eq]; exact hcore0)
        (And.intro (isBlockDiag_stab hdiag0) (And.intro ?_ ?_))))
    . rw [block1_stab hdiag0, block1_gen]; rfl
    . intro m hm1 hmn
      refine And.intro ?_ (And.intro (fun h => by omega) (fun h => by omega))
      intro _; rw [blockM_stab m hm1 hmn hdiag0, blockM_gen, (matBnm_eq_cases hm1 a0).1 rfl]
      exact matA1_stab
  | succ k ih =>
    cases ih (Nat.lt_of_succ_lt hk) with | intro Mprev hprev =>
    cases hprev with | intro hevP h1 => cases h1 with | intro hcoreP h2 =>
    cases h2 with | intro hdiagP h3 => cases h3 with | intro hb1P hbMP =>
    let ak : Fin n := Fin.mk (k + 1) hk
    let q0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
    let ea : SemigroupElem 1 (bnStates n) OmegaBar := genStepBar (autAn n) (autBn n) ak q0 q0
    let Ma : Mat Omega (bnStates n) (bnStates n) := Mat.ofBar (Mat.barNMax ((autBn n).trans ak))
    have hea_eq : ea.ofBar = .elem q0 .one q0 Ma := rfl
    have hdiagA : IsBlockDiag n Ma := isBlockDiag_gen ak
    let Mprod : Mat Omega (bnStates n) (bnStates n) := Mat.mul srOmega Ma (Mat.mul srOmega Mprev Ma)
    have hdiagProd : IsBlockDiag n Mprod := isBlockDiag_mul hdiagA (isBlockDiag_mul hdiagP hdiagA)
    have hb1A : block1 Ma = .one := by rw [block1_gen]; dsimp only [valBn1, ak]; rfl
    have hb1Prod : block1 Mprod = .one := by
      dsimp only [Mprod]; rw [block1_mul hdiagA, block1_mul hdiagP, hb1A, hb1P]
      by_cases hk0 : k = 0 <;> simp [hk0, Omega.add]
    have hpidProd : Mat.IsPathIdempotent Mprod := by
      refine isPathIdem_of_blocks hdiagProd (by rw [hb1Prod]; rfl) (fun m hm1 hmn => ?_)
      dsimp only [Mprod]
      rw [blockM_mul m hm1 hmn hdiagA, blockM_mul m hm1 hmn hdiagP, blockM_gen]
      rcases Nat.lt_trichotomy (k + 1) m with hlt | heq | hgt
      . rw [(matBnm_eq_cases hm1 ak).2.1 (Nat.succ_pos k) hlt,
          (hbMP m hm1 hmn).1 (by omega)]
        exact matLt_diagInf_pathIdem
      . rw [(matBnm_eq_cases hm1 ak).2.2.1 heq, (hbMP m hm1 hmn).1 (by omega)]
        exact matEq_diagInf_pathIdem
      . rw [(matBnm_eq_cases hm1 ak).2.2.2 hgt]
        by_cases hkm : k = m
        . rw [(hbMP m hm1 hmn).2.1 hkm]; exact matGt_mid_pathIdem
        . rw [(hbMP m hm1 hmn).2.2 (by omega)]; exact matGt_allOne_pathIdem
    have hwrap : optMulBarL (some ea) (optMulBarR (.elem q0 .infty q0 Mprev) (some ea)) =
        .elem q0 .infty q0 Mprod := by
      dsimp only [optMulBarL, optMulBarR, Option.elim]
      rw [hea_eq]
      dsimp only [SemigroupElem.mul]
      rw [ite_eq_left rfl]
      dsimp only [SemigroupElem.mul]
      rw [ite_eq_left rfl]; rfl
    have hpidW : (optMulBarL (some ea) (optMulBarR (.elem q0 .infty q0 Mprev) (some ea))).IsPathIdempotent := by
      rw [hwrap]; exact And.intro rfl hpidProd
    have hcoreNext := TractableCore.flatStep (some ea) (some ea) hcoreP
      (fun g hg => by injection hg with hg'; rw [<- hg']; exact InMBarAB.gen ak q0 q0)
      (fun g hg => by injection hg with hg'; rw [<- hg']; exact InMBarAB.gen ak q0 q0) hpidW
    have hflat_eq : (optMulBarL (some ea) (optMulBarR (.elem q0 .infty q0 Mprev) (some ea))).flat =
        .elem q0 .infty q0 (Mat.flat Mprod) := by
      rw [hwrap]; dsimp only [SemigroupElem.flat]; rw [ite_eq_left rfl]
    have hevNext : evalExpr (autAn n) (autBn n) (witnessExprAux n (k + 1) hk) =
        .elem q0 .infty q0 (Mat.flat Mprod) := by
      let innerE : SharpFlatExpr n 1 :=
        .mul (.gen ak q0 q0) (.mul (witnessExprAux n k (Nat.lt_of_succ_lt hk)) (.gen ak q0 q0))
      have hmul_eq : evalExpr (autAn n) (autBn n) innerE = .elem q0 .infty q0 Mprod := by
        dsimp only [innerE, evalExpr]; rw [hevP]; exact hwrap
      change (if (evalExpr (autAn n) (autBn n) innerE).IsPathIdempotent
        then (evalExpr (autAn n) (autBn n) innerE).flat
        else .bot) = _
      have hpidE : (evalExpr (autAn n) (autBn n) innerE).IsPathIdempotent := by
        rw [hmul_eq]; exact And.intro rfl hpidProd
      rw [ite_eq_left hpidE, hmul_eq]
      dsimp only [SemigroupElem.flat]; rw [ite_eq_left rfl]
    refine Exists.intro (Mat.flat Mprod)
      (And.intro hevNext (And.intro (by rw [<- hflat_eq]; exact hcoreNext)
        (And.intro (isBlockDiag_flat hdiagProd) (And.intro ?_ ?_))))
    . rw [block1_flat hdiagProd, hb1Prod]; rfl
    . intro m hm1 hmn
      rw [blockM_flat m hm1 hmn hdiagProd]
      dsimp only [Mprod]
      rw [blockM_mul m hm1 hmn hdiagA, blockM_mul m hm1 hmn hdiagP, blockM_gen]
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro hlt
        rw [(matBnm_eq_cases hm1 ak).2.1 (Nat.succ_pos k) hlt, (hbMP m hm1 hmn).1 (by omega)]
        exact matLt_diagInf_flat
      . intro heq
        rw [(matBnm_eq_cases hm1 ak).2.2.1 heq, (hbMP m hm1 hmn).1 (by omega)]
        exact matEq_diagInf_flat
      . intro hgt
        rw [(matBnm_eq_cases hm1 ak).2.2.2 hgt]
        by_cases hkm : k = m
        . rw [(hbMP m hm1 hmn).2.1 hkm]; exact matGt_mid_flat
        . rw [(hbMP m hm1 hmn).2.2 (by omega)]; exact matGt_allOne_flat

private theorem mBarABCard_autAnBn_ge (n : Nat) : n <= mBarABCard (autAn n) (autBn n) := by
  let q0 : Fin 1 := Fin.mk 0 Nat.zero_lt_one
  let f : Fin n -> SemigroupElem 1 (bnStates n) OmegaBar := fun a => genStepBar (autAn n) (autBn n) a q0 q0
  have hinj : forall a b : Fin n, f a = f b -> a = b := by
    intro a b hab
    apply Fin.ext
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    . exfalso
      have hb1 : 1 <= b.val := by omega
      have hbn : b.val < n := b.isLt
      have hM : Mat.barNMax ((autBn n).trans a) = Mat.barNMax ((autBn n).trans b) := by
        dsimp only [f, genStepBar, genStepNMax, SemigroupElem.barNMax] at hab
        injection hab with _ _ _ hM
      have hBM : blockM b.val hb1 hbn (Mat.ofBar (Mat.barNMax ((autBn n).trans a))) =
          blockM b.val hb1 hbn (Mat.ofBar (Mat.barNMax ((autBn n).trans b))) := by rw [hM]
      rw [blockM_gen, blockM_gen] at hBM
      have hent := congrFun (congrFun hBM (Fin.mk 0 (by omega))) (Fin.mk 1 (by omega))
      rw [(matBnm_eq_cases hb1 b).2.2.1 rfl] at hent
      by_cases ha0 : a.val = 0
      . rw [(matBnm_eq_cases hb1 a).1 ha0] at hent; cases hent
      . rw [(matBnm_eq_cases hb1 a).2.1 (by omega) hlt] at hent; cases hent
    . exact heq
    . exfalso
      have ha1 : 1 <= a.val := by omega
      have han : a.val < n := a.isLt
      have hM : Mat.barNMax ((autBn n).trans a) = Mat.barNMax ((autBn n).trans b) := by
        dsimp only [f, genStepBar, genStepNMax, SemigroupElem.barNMax] at hab
        injection hab with _ _ _ hM
      have hBM : blockM a.val ha1 han (Mat.ofBar (Mat.barNMax ((autBn n).trans a))) =
          blockM a.val ha1 han (Mat.ofBar (Mat.barNMax ((autBn n).trans b))) := by rw [hM]
      rw [blockM_gen, blockM_gen] at hBM
      have hent := congrFun (congrFun hBM (Fin.mk 0 (by omega))) (Fin.mk 1 (by omega))
      rw [(matBnm_eq_cases ha1 a).2.2.1 rfl] at hent
      by_cases hb0 : b.val = 0
      . rw [(matBnm_eq_cases ha1 b).1 hb0] at hent; cases hent
      . rw [(matBnm_eq_cases ha1 b).2.1 (by omega) hgt] at hent; cases hent
  have hnd : NoDup ((allFin n).map f) := by
    have go : forall xs : List (Fin n), NoDup xs -> NoDup (xs.map f) := by
      intro xs hnd'; induction hnd' with
      | nil => exact NoDup.nil
      | @cons x xs hx _ ih =>
        refine NoDup.cons ?_ ih
        intro hm; cases List.mem_map.mp hm with | intro y hy =>
        have hxy := hinj y x hy.2; subst hxy; exact hx hy.1
    exact go (allFin n) (noDup_allFin n)
  have hsub : forall e, MemL e ((allFin n).map f) -> MemL e (mBarABList (autAn n) (autBn n)) := by
    intro e he; cases List.mem_map.mp he with | intro a ha =>
    rw [<- ha.2]; exact (mem_mBarABList_iff _ _ _).mpr (InMBarAB.gen a q0 q0)
  have hle := noDup_length_le _ _ hnd hsub
  rw [List.length_map, length_allFin] at hle
  exact hle

/-- Proposition 10.7: `witnessExprAnBn n hn` evaluates to a tractable witness of non-domination
    in `M_{A_n, B_n}` of exact `#b`-height `n` (`n >= 1`). -/
theorem prop10_7_height_n_witness (n : Nat) (hn : 1 <= n) :
    exprHeight (witnessExprAnBn n hn) = n /\
    TractableShape (autAn n) (autBn n) (n - 1) (evalExpr (autAn n) (autBn n) (witnessExprAnBn n hn)) /\
    IsTractableWitness (autAn n) (autBn n) (evalExpr (autAn n) (autBn n) (witnessExprAnBn n hn)) := by
  refine And.intro (exprHeight_witnessExprAnBn n hn) ?_
  cases witnessExprAux_eval n (n - 1) (by omega) with | intro M hM =>
  cases hM with | intro hev h1 => cases h1 with | intro hcore h2 =>
  cases h2 with | intro hdiag h3 => cases h3 with | intro hb1 hbM =>
  dsimp only [witnessExprAnBn]
  rw [hev]
  have hts : TractableShape (autAn n) (autBn n) (n - 1)
      (.elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one) M) :=
    Exists.intro _ (Exists.intro none (Exists.intro none
      (And.intro hcore (And.intro (fun _ h => by cases h) (And.intro (fun _ h => by cases h) rfl)))))
  have hw : IsWitness (autAn n) (autBn n)
      (.elem (Fin.mk 0 Nat.zero_lt_one) .infty (Fin.mk 0 Nat.zero_lt_one) M) := by
    refine And.intro (tractableShape_inMAsymAB hts)
      (And.intro (by intro h; cases h) (And.intro (by intro h; cases h) (And.intro rfl ?_)))
    refine (evalWeightBarB_autBn_lt_infty_iff hdiag).mpr (And.intro ?_ ?_)
    . rw [hb1]; by_cases h0 : n - 1 = 0 <;> simp [h0, Omega.le]
    . intro m hm1 hmn
      by_cases hmeq : n - 1 = m
      . rw [(hbM m hm1 hmn).2.1 hmeq]; exact And.intro trivial (And.intro trivial (And.intro trivial trivial))
      . rw [(hbM m hm1 hmn).2.2 (by omega)]; exact And.intro trivial (And.intro trivial (And.intro trivial trivial))
  have hcard := mBarABCard_autAnBn_ge n
  exact And.intro hts (Exists.intro (n - 1) (And.intro (by omega) (And.intro hts hw)))

end PNP.DaviaudPT25

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25MaxPlusAutomataCore
import PNP.DaviaudPT25KufleitnerTheorem

/-!
# Asymptotic Semigroup Closure, Finite Sharping, and Tractable Witnesses

This module develops Section 5 of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Asymptotic Semigroup `M_{A,B}` and Projection Closure (Section 1):**
   - `SemigroupElem.ofBar`, `SemigroupElem.entryLe`, `SemigroupElem.flat_entryLe_stab`,
     `mat_stab_ofBar_flat_le`, and the inductive asymptotic semigroup `InMAsymAB A B` closed
     under product, stabilisation (`stab`), and flattening (`flat`).
   - Exact correspondence `bar(M_{A,B}) = barM_{A,B}` (`inMAsymAB_bar_inMBarAB` and
     `inMBarAB_ofBar_inMAsymAB`), establishing closure of projected elements under `stab`/`flat`.
2. **Finite Enumeration and `FinSemigroup` on `barM_{A,B}` (Section 2):**
   - Constructive saturation `mBarABList A B`, equivalence `mem_mBarABList_iff`, decidability
     `instDecidableInMBarAB`, the exact `FinSemigroup (MBarABElem A B)` instance, and
     `kuf08_mBarAB` applying `kuf08_factorization_forest` (`H <= 3|barM_{A,B}| - 1`).
3. **Witnesses and Tractable Witnesses (Section 3):**
   - `evalWeightBarB`, `IsWitness`, `TractableCore`, `TractableShape`, `IsTractableWitness`,
     and structural product, flattening, and inner-padding properties.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Asymptotic Semigroup `M_{A,B}`, Orderings, and Projection Closure -/

namespace SemigroupElem

/-- Lifts an `OmegaBar` semigroup element into `Omega`. -/
def ofBar {qSize d : Nat} : SemigroupElem qSize d OmegaBar -> SemigroupElem qSize d Omega
  | .bot => .bot
  | .elem p x q M => .elem p (Omega.ofBar x) q (Mat.ofBar M)

/-- `ofBar` preserves semigroup multiplication. -/
theorem ofBar_mul {qSize d : Nat} (a b : SemigroupElem qSize d OmegaBar) :
    (a.mul srOmegaBar b).ofBar = a.ofBar.mul srOmega b.ofBar := by
  cases a with | bot => rfl | elem p1 x1 q1 M1 => cases b with | bot => rfl | elem p2 x2 q2 M2 =>
    dsimp only [mul, ofBar]
    by_cases h : q1 = p2
    . rw [ite_eq_left h, ite_eq_left h]
      dsimp only [ofBar]
      change SemigroupElem.elem p1 (Omega.ofBar (OmegaBar.add x1 x2)) q2
          (Mat.ofBar (Mat.mul srOmegaBar M1 M2)) =
        SemigroupElem.elem p1 (Omega.add (Omega.ofBar x1) (Omega.ofBar x2)) q2
          (Mat.mul srOmega (Mat.ofBar M1) (Mat.ofBar M2))
      rw [Omega.ofBar_add, Mat.ofBar_mul]
    . rw [ite_eq_right h, ite_eq_right h]

/-- `bar (ofBar e) = e`. -/
theorem bar_ofBar {qSize d : Nat} (e : SemigroupElem qSize d OmegaBar) : e.ofBar.bar = e := by
  cases e with | bot => rfl | elem p x q M =>
    dsimp only [ofBar, bar]
    rw [Omega.bar_ofBar, Mat.bar_ofBar]

/-- `ofBar e` is path-idempotent iff `e` is a non-`bot` idempotent in `OmegaBar`. -/
theorem isPathIdem_ofBar_iff {qSize d : Nat} (e : SemigroupElem qSize d OmegaBar) :
    e.ofBar.IsPathIdempotent <-> (e.IsIdempotent /\ Not (e = .bot)) := by
  cases e with
  | bot =>
    constructor
    . intro h; cases h
    . intro h; exact False.elim (h.2 rfl)
  | elem p x q M =>
    constructor
    . intro h
      cases h with | intro hpq hid =>
      subst hpq
      refine And.intro ?_ (fun hb => by cases hb)
      dsimp only [IsIdempotent, mul]
      rw [ite_eq_left rfl]
      have hx : srOmegaBar.add x x = x := by cases x <;> rfl
      have hM : Mat.mul srOmegaBar M M = M := by
        dsimp only [Mat.IsPathIdempotent, Mat.IsIdempotent] at hid
        rw [Mat.bar_ofBar] at hid
        exact hid
      rw [hx, hM]
    . intro h
      have hid := h.1
      dsimp only [IsIdempotent, mul] at hid
      by_cases hpq : q = p
      . rw [ite_eq_left hpq] at hid
        injection hid with _ _ _ h4
        refine And.intro hpq.symm ?_
        dsimp only [Mat.IsPathIdempotent, Mat.IsIdempotent]
        rw [Mat.bar_ofBar]
        exact h4
      . rw [ite_eq_right hpq] at hid
        cases hid

/-- `stab` preserves path-idempotency on `SemigroupElem qSize d Omega`. -/
theorem stab_pathIdem {qSize d : Nat} {e : SemigroupElem qSize d Omega}
    (h : e.IsPathIdempotent) : e.stab.IsPathIdempotent := by
  cases e with | bot => cases h | elem p x q M =>
    cases h with | intro hpq hid =>
      subst hpq
      dsimp only [stab]; rw [ite_eq_left rfl]
      exact And.intro rfl (Mat.stab_pathIdem hid)

/-- `flat` preserves path-idempotency on `SemigroupElem qSize d Omega`. -/
theorem flat_pathIdem {qSize d : Nat} {e : SemigroupElem qSize d Omega}
    (h : e.IsPathIdempotent) : e.flat.IsPathIdempotent := by
  cases e with | bot => cases h | elem p x q M =>
    cases h with | intro hpq hid =>
      subst hpq
      dsimp only [flat]; rw [ite_eq_left rfl]
      exact And.intro rfl (Mat.flat_pathIdem hid)

/-- Componentwise ordering on non-`bot` `Omega` semigroup elements with matching endpoints. -/
def entryLe {qSize d : Nat} : SemigroupElem qSize d Omega -> SemigroupElem qSize d Omega -> Prop
  | .elem p1 x1 q1 M1, .elem p2 x2 q2 M2 =>
      p1 = p2 /\ q1 = q2 /\ Omega.le x1 x2 /\ Mat.le srOmega M1 M2
  | _, _ => False

/-- Predicate asserting two `Omega` semigroup elements are non-`bot` with matching inner states. -/
def ChainPair {qSize d : Nat} : SemigroupElem qSize d Omega -> SemigroupElem qSize d Omega -> Prop
  | .elem _ _ q _, .elem p _ _ _ => q = p
  | _, _ => False

/-- Reflexivity of `entryLe` on non-`bot` elements. -/
theorem entryLe_refl {qSize d : Nat} {p q : Fin qSize} {x : Omega} {M : Mat Omega d d} :
    entryLe (.elem p x q M) (.elem p x q M) :=
  And.intro rfl (And.intro rfl (And.intro (Omega.le_refl x) (fun _ _ => Omega.le_refl _)))

/-- Transitivity of `entryLe`. -/
theorem entryLe_trans {qSize d : Nat} {a b c : SemigroupElem qSize d Omega}
    (hab : entryLe a b) (hbc : entryLe b c) : entryLe a c := by
  cases a with | bot => cases hab | elem p1 x1 q1 M1 =>
    cases b with | bot => cases hab | elem p2 x2 q2 M2 =>
      cases c with | bot => cases hbc | elem p3 x3 q3 M3 =>
        refine And.intro (hab.1.trans hbc.1) (And.intro (hab.2.1.trans hbc.2.1) (And.intro ?_ ?_))
        . exact Omega.le_trans hab.2.2.1 hbc.2.2.1
        . exact fun i j => Omega.le_trans (hab.2.2.2 i j) (hbc.2.2.2 i j)

/-- Congruence of `entryLe` under `mul srOmega` when endpoints align. -/
theorem mul_entryLe_mul {qSize d : Nat} {a a' b b' : SemigroupElem qSize d Omega}
    (ha : entryLe a a') (hb : entryLe b b') (hmatch : ChainPair a b) :
    entryLe (a.mul srOmega b) (a'.mul srOmega b') := by
  cases a with | bot => cases ha | elem p1 x1 q1 M1 =>
    cases a' with | bot => cases ha | elem p1' x1' q1' M1' =>
      cases b with | bot => cases hb | elem p2 x2 q2 M2 =>
        cases b' with | bot => cases hb | elem p2' x2' q2' M2' =>
          have hq : q1 = p2 := hmatch
          have hq' : q1' = p2' := by rw [<- ha.2.1, <- hb.1, hq]
          dsimp only [mul]
          rw [ite_eq_left hq, ite_eq_left hq']
          refine And.intro ha.1 (And.intro hb.2.1 (And.intro ?_ ?_))
          . exact Omega.add_le_add ha.2.2.1 hb.2.2.1
          . exact Mat.mul_le_mul srOmega ha.2.2.2 hb.2.2.2

/-- `flat` preserves `entryLe` on path-idempotent elements. -/
theorem flat_entryLe_flat {qSize d : Nat} {a b : SemigroupElem qSize d Omega}
    (ha : a.IsPathIdempotent) (hb : b.IsPathIdempotent) (hle : entryLe a b) :
    entryLe a.flat b.flat := by
  cases a with | bot => cases ha | elem p1 x1 q1 M1 =>
    cases b with | bot => cases hb | elem p2 x2 q2 M2 =>
      dsimp only [flat]
      rw [ite_eq_left ha.1, ite_eq_left hb.1]
      exact And.intro hle.1 (And.intro hle.2.1 (And.intro hle.2.2.1 (Mat.flat_le_flat hle.2.2.2)))

/-- Unconditional flattening-below-stabilisation bound `e.flat <= e.stab` on path-idempotents. -/
theorem flat_entryLe_stab {qSize d : Nat} {e : SemigroupElem qSize d Omega}
    (he : e.IsPathIdempotent) : entryLe e.flat e.stab := by
  cases e with | bot => cases he | elem p x q M =>
    dsimp only [flat, stab]
    rw [ite_eq_left he.1, ite_eq_left he.1]
    refine And.intro rfl (And.intro rfl (And.intro ?_ (Mat.flat_le_stab he.2)))
    cases x <;> trivial

/-- Lifting `OmegaBar` elements via `ofBar` produces entries bounded by `.one`. -/
theorem bar_ofBar_le_one {qSize d : Nat} (e : SemigroupElem qSize d OmegaBar) :
    forall p x q M, e.ofBar = .elem p x q M -> forall i j, Omega.le (M i j) .one := by
  intro p x q M he i j
  cases e with
  | bot => cases he
  | elem p' x' q' M' =>
    cases he
    dsimp only [Mat.ofBar]
    cases M' i j <;> trivial

/-- `entryLe` preserves `bar` order. -/
theorem entryLe_bar {qSize d : Nat} {a b : SemigroupElem qSize d Omega} (hle : entryLe a b) :
    exists p q x1 x2 M1 M2,
      a.bar = .elem p x1 q M1 /\ b.bar = .elem p x2 q M2 /\
      OmegaBar.le x1 x2 /\ Mat.le srOmegaBar M1 M2 := by
  cases a with | bot => cases hle | elem p1 x1 q1 M1 =>
    cases b with | bot => cases hle | elem p2 x2 q2 M2 =>
      cases hle with | intro hp hrest => cases hrest with | intro hq hrest2 =>
      cases hrest2 with | intro hx hM =>
      subst hp; subst hq
      exact Exists.intro p1 (Exists.intro q1 (Exists.intro (Omega.bar x1) (Exists.intro (Omega.bar x2)
        (Exists.intro (Mat.bar M1) (Exists.intro (Mat.bar M2)
          (And.intro rfl (And.intro rfl (And.intro (Omega.bar_mono hx) (Mat.bar_mono hM)))))))))

private theorem omega_add3_eq_infty (x y z : Omega)
    (h : Omega.add (Omega.add x y) z = Omega.infty) :
    Not (x = Omega.negInf) /\ Not (y = Omega.negInf) /\ Not (z = Omega.negInf) /\
    (x = Omega.infty \/ y = Omega.infty \/ z = Omega.infty) := by
  cases x <;> cases y <;> cases z <;> simp_all [Omega.add]

private theorem omega_add_eq_infty_of_right_le_one (x y : Omega)
    (hy : Omega.le y .one) (h : Omega.add x y = Omega.infty) :
    x = Omega.infty /\ Not (y = Omega.negInf) := by
  cases x <;> cases y <;> simp_all [Omega.add, Omega.le]

private theorem omega_add_eq_infty_of_left_le_one (x y : Omega)
    (hx : Omega.le x .one) (h : Omega.add x y = Omega.infty) :
    Not (x = Omega.negInf) /\ y = Omega.infty := by
  cases x <;> cases y <;> simp_all [Omega.add, Omega.le]

private theorem omega_ofBar_le_one (x : OmegaBar) : Omega.le (Omega.ofBar x) .one := by
  cases x <;> trivial

private theorem omega_ofBar_ne_negInf (x : OmegaBar) (hx : Not (x = OmegaBar.negInf)) :
    Not (Omega.ofBar x = Omega.negInf) := by
  cases x with | negInf => exact absurd rfl hx | zero => intro h; cases h | one => intro h; cases h

private theorem omega_infty_le_eq (z : Omega) (h : Omega.le .infty z) : z = .infty := by
  cases z <;> simp_all [Omega.le]

private theorem mat_stab_bar_entry_infty_witness {d : Nat} (M0 : Mat OmegaBar d d)
    (i j : Fin d) (hs : Mat.stab (Mat.ofBar M0) i j = Omega.infty) :
    exists t : Fin d, Not (M0 i t = OmegaBar.negInf) /\ M0 t t = OmegaBar.one /\ Not (M0 t j = OmegaBar.negInf) := by
  have hd : 0 < d := i.pos
  dsimp only [Mat.stab] at hs
  cases Mat.exists_eq_mul srOmega hd
      (Mat.mul srOmega (Mat.ofBar M0) (fun a b => if a = b then Omega.stab (Mat.ofBar M0 a a) else Mat.ofBar M0 a b))
      (Mat.ofBar M0) i j with | intro b hb =>
  cases Mat.exists_eq_mul srOmega hd (Mat.ofBar M0)
      (fun a b => if a = b then Omega.stab (Mat.ofBar M0 a a) else Mat.ofBar M0 a b) i b with | intro a ha =>
  change Mat.mul srOmega _ (Mat.ofBar M0) i j = srOmega.add _ (Mat.ofBar M0 b j) at hb
  change Mat.mul srOmega (Mat.ofBar M0) _ i b = srOmega.add (Mat.ofBar M0 i a) _ at ha
  rw [hs, ha] at hb
  have hb' : Omega.add (Omega.add (Omega.ofBar (M0 i a))
      (if a = b then Omega.stab (Omega.ofBar (M0 a a)) else Omega.ofBar (M0 a b)))
      (Omega.ofBar (M0 b j)) = Omega.infty := hb.symm
  have h1 := omega_add_eq_infty_of_right_le_one _ _ (omega_ofBar_le_one (M0 b j)) hb'
  have h2 := omega_add_eq_infty_of_left_le_one _ _ (omega_ofBar_le_one (M0 i a)) h1.1
  have hmid_inf := h2.2
  by_cases hab : a = b
  . subst hab; rw [ite_eq_left rfl] at hmid_inf
    have hm_ia : Not (M0 i a = OmegaBar.negInf) := by
      intro h0; apply h2.1; rw [h0]; rfl
    have hm_aj : Not (M0 a j = OmegaBar.negInf) := by
      intro h0; apply h1.2; rw [h0]; rfl
    have hm_aa : M0 a a = OmegaBar.one := by
      cases h0 : M0 a a with
      | negInf => rw [h0] at hmid_inf; cases hmid_inf
      | zero => rw [h0] at hmid_inf; cases hmid_inf
      | one => rfl
    exact Exists.intro a (And.intro hm_ia (And.intro hm_aa hm_aj))
  . rw [ite_eq_right hab] at hmid_inf
    exfalso; cases h0 : M0 a b <;> rw [h0] at hmid_inf <;> cases hmid_inf

private theorem mat_stab_ofBar_flat_le {d : Nat} (M0 : Mat OmegaBar d d) (hid : Mat.IsIdempotent M0) :
    Mat.le srOmega (Mat.flat (Mat.stab (Mat.ofBar M0))) (Mat.stab (Mat.ofBar M0)) := by
  intro i j
  cases d with
  | zero => exact Fin.elim0 i
  | succ d' =>
    have hd : 0 < d' + 1 := Nat.succ_pos d'
    let M := Mat.ofBar M0
    let N := Mat.stab M
    have hM_pid : Mat.IsPathIdempotent M := by
      dsimp only [Mat.IsPathIdempotent, M]; rw [Mat.bar_ofBar]; exact hid
    have hN_bar : Mat.bar N = M0 := by
      dsimp only [N]; rw [Mat.bar_stab_of_pathIdem hM_pid]; dsimp only [M]; exact Mat.bar_ofBar M0
    have hbar3 : Mat.bar (Mat.mul srOmega (Mat.mul srOmega N N) N) = M0 := by
      rw [Mat.bar_mul, Mat.bar_mul, hN_bar, hid, hid]
    dsimp only [Mat.flat]
    refine Mat.mul_le_entry srOmega _ _ i j _ (fun k => ?_)
    cases Mat.exists_eq_mul srOmega hd (Mat.ofBar (Mat.bar N))
        (Mat.bracketDiag (Mat.mul srOmega (Mat.mul srOmega N N) N)) i k with | intro l hl =>
    rw [hl]
    have hvia : forall (x : OmegaBar),
        OmegaBar.le (OmegaBar.add (OmegaBar.add (M0 i l) x) (M0 k j)) (M0 i j) ->
        Omega.le (Omega.add (Omega.add (Mat.ofBar (Mat.bar N) i l) (Omega.ofBar x)) (Mat.ofBar (Mat.bar N) k j))
          (Mat.stab M i j) := by
      intro x hx
      rw [hN_bar]
      have h1 : Omega.le (Omega.ofBar (OmegaBar.add (OmegaBar.add (M0 i l) x) (M0 k j))) (Omega.ofBar (M0 i j)) :=
        Omega.ofBar_mono hx
      rw [Omega.ofBar_add, Omega.ofBar_add] at h1
      have h2 : Omega.le (Omega.ofBar (M0 i j)) (Mat.stab M i j) := by
        have hbar_ij : M0 i j = Mat.bar (Mat.stab M) i j := congrFun (congrFun hN_bar.symm i) j
        rw [hbar_ij]; exact Omega.ofBar_bar_le (Mat.stab M i j)
      exact Omega.le_trans h1 h2
    by_cases hlk : l = k
    . subst hlk
      dsimp only [Mat.bracketDiag]; rw [ite_eq_left rfl]
      cases Mat.exists_eq_mul srOmega hd (Mat.mul srOmega N N) N l l with | intro b hb =>
      cases Mat.exists_eq_mul srOmega hd N N l b with | intro a ha =>
      change Omega.le (Omega.add (Omega.add (Mat.ofBar (Mat.bar N) i l)
          (Mat.mul srOmega (Mat.mul srOmega N N) N l l)) (Mat.ofBar (Mat.bar N) l j)) (Mat.stab M i j)
      change Mat.mul srOmega (Mat.mul srOmega N N) N l l = Omega.add (Mat.mul srOmega N N l b) (N b l) at hb
      change Mat.mul srOmega N N l b = Omega.add (N l a) (N a b) at ha
      rw [hb, ha]
      have hbar_sum : OmegaBar.le (Omega.bar (Omega.add (Omega.add (N l a) (N a b)) (N b l))) (M0 l l) := by
        rw [<- ha, <- hb, <- hbar3]; exact OmegaBar.le_refl _
      cases hsum : Omega.add (Omega.add (N l a) (N a b)) (N b l) with
      | negInf =>
        have h_le_z : forall x y : Omega, Omega.le (Omega.add (Omega.add x .negInf) y) (Mat.stab M i j) := by
          intro x y; cases x <;> cases y <;> trivial
        exact h_le_z _ _
      | zero =>
        refine hvia .zero ?_
        rw [hsum] at hbar_sum
        have h_mul3 : OmegaBar.le (OmegaBar.add (Mat.mul srOmegaBar M0 M0 i l) (M0 l j)) (M0 i j) := by
          have h := Mat.add_le_mul srOmegaBar (Mat.mul srOmegaBar M0 M0) M0 i l j
          have hid3 : Mat.mul srOmegaBar (Mat.mul srOmegaBar M0 M0) M0 = M0 := by rw [hid, hid]
          have h2 := congrFun (congrFun hid3 i) j
          exact OmegaBar.le_trans h (by rw [h2]; exact OmegaBar.le_refl _)
        exact OmegaBar.le_trans (OmegaBar.add_le_add (OmegaBar.add_le_add (OmegaBar.le_refl _) hbar_sum)
          (OmegaBar.le_refl _)) (OmegaBar.le_trans (OmegaBar.add_le_add (Mat.add_le_mul srOmegaBar M0 M0 i l l)
          (OmegaBar.le_refl _)) h_mul3)
      | one =>
        refine hvia .one ?_
        rw [hsum] at hbar_sum
        have h_mul3 : OmegaBar.le (OmegaBar.add (Mat.mul srOmegaBar M0 M0 i l) (M0 l j)) (M0 i j) := by
          have h := Mat.add_le_mul srOmegaBar (Mat.mul srOmegaBar M0 M0) M0 i l j
          have hid3 : Mat.mul srOmegaBar (Mat.mul srOmegaBar M0 M0) M0 = M0 := by rw [hid, hid]
          have h2 := congrFun (congrFun hid3 i) j
          exact OmegaBar.le_trans h (by rw [h2]; exact OmegaBar.le_refl _)
        exact OmegaBar.le_trans (OmegaBar.add_le_add (OmegaBar.add_le_add (OmegaBar.le_refl _) hbar_sum)
          (OmegaBar.le_refl _)) (OmegaBar.le_trans (OmegaBar.add_le_add (Mat.add_le_mul srOmegaBar M0 M0 i l l)
          (OmegaBar.le_refl _)) h_mul3)
      | infty =>
        cases hnil : Mat.ofBar (Mat.bar N) i l with
        | negInf => cases Mat.ofBar (Mat.bar N) l j <;> trivial
        | zero | one | infty =>
          cases hnlj : Mat.ofBar (Mat.bar N) l j with
          | negInf =>
            have h_le_z2 : forall x : Omega, Omega.le (Omega.add (Omega.add x .infty) .negInf) (Mat.stab M i j) := by
              intro x; cases x <;> trivial
            exact h_le_z2 _
          | zero | one | infty =>
            have hm_il : Not (M0 i l = OmegaBar.negInf) := by
              intro h0; rw [hN_bar] at hnil; dsimp only [Mat.ofBar] at hnil; rw [h0] at hnil; cases hnil
            have hm_lj : Not (M0 l j = OmegaBar.negInf) := by
              intro h0; rw [hN_bar] at hnlj; dsimp only [Mat.ofBar] at hnlj; rw [h0] at hnlj; cases hnlj
            have h3p := omega_add3_eq_infty (N l a) (N a b) (N b l) hsum
            have hbar_ne : forall x y, Not (N x y = Omega.negInf) -> Not (M0 x y = OmegaBar.negInf) := by
              intro x y hne h0
              have hbx : Mat.bar N x y = OmegaBar.negInf := by rw [hN_bar]; exact h0
              cases hx : N x y with
              | negInf => exact hne hx
              | zero => simp [Mat.bar, hx, Omega.bar] at hbx
              | one => simp [Mat.bar, hx, Omega.bar] at hbx
              | infty => simp [Mat.bar, hx, Omega.bar] at hbx
            have h1m := hbar_ne l a h3p.1
            have h2m := hbar_ne a b h3p.2.1
            have h3m := hbar_ne b l h3p.2.2.1
            have h_ab_l : Not (M0 a l = OmegaBar.negInf) := by
              intro h0
              have hle := Mat.add_le_mul srOmegaBar M0 M0 a b l
              rw [hid, h0] at hle
              cases h2 : M0 a b <;> cases h3 : M0 b l <;>
                first | exact h2m h2 | exact h3m h3 | (rw [h2, h3] at hle; cases hle)
            have h_l_b : Not (M0 l b = OmegaBar.negInf) := by
              intro h0
              have hle := Mat.add_le_mul srOmegaBar M0 M0 l a b
              rw [hid, h0] at hle
              cases h1 : M0 l a <;> cases h2 : M0 a b <;>
                first | exact h1m h1 | exact h2m h2 | (rw [h1, h2] at hle; cases hle)
            have h_inf_witness : exists u v : Fin (d' + 1),
                Not (M0 l u = OmegaBar.negInf) /\ N u v = Omega.infty /\ Not (M0 v l = OmegaBar.negInf) := by
              rcases h3p.2.2.2 with h1 | h2 | h3
              . refine Exists.intro l (Exists.intro a (And.intro ?_ (And.intro h1 h_ab_l)))
                intro h0; have hle2 := Mat.add_le_mul srOmegaBar M0 M0 l a l
                rw [hid, h0] at hle2; cases h1m' : M0 l a <;> cases h2m' : M0 a l <;>
                  first | exact h1m h1m' | exact h_ab_l h2m' | (rw [h1m', h2m'] at hle2; cases hle2)
              . exact Exists.intro a (Exists.intro b (And.intro h1m (And.intro h2 h3m)))
              . refine Exists.intro b (Exists.intro l (And.intro h_l_b (And.intro h3 ?_)))
                intro h0; have hle2 := Mat.add_le_mul srOmegaBar M0 M0 l a l
                rw [hid, h0] at hle2; cases hx1 : M0 l a <;> cases hx2 : M0 a l <;>
                  first | exact h1m hx1 | exact h_ab_l hx2 | (rw [hx1, hx2] at hle2; cases hle2)
            cases h_inf_witness with | intro u h_u => cases h_u with | intro v h_v =>
            cases h_v with | intro hlu h_v2 => cases h_v2 with | intro huv_inf hvl =>
            cases mat_stab_bar_entry_infty_witness M0 u v huv_inf with | intro t h_t =>
            cases h_t with | intro hut h_t2 => cases h_t2 with | intro htt htv =>
            have h_it : Not (M0 i t = OmegaBar.negInf) := by
              have h_lt : Not (M0 l t = OmegaBar.negInf) := by
                intro h0; have hle := Mat.add_le_mul srOmegaBar M0 M0 l u t
                rw [hid, h0] at hle; cases hx1 : M0 l u <;> cases hx2 : M0 u t <;>
                  first | exact hlu hx1 | exact hut hx2 | (rw [hx1, hx2] at hle; cases hle)
              intro h0; have hle := Mat.add_le_mul srOmegaBar M0 M0 i l t
              rw [hid, h0] at hle; cases hx1 : M0 i l <;> cases hx2 : M0 l t <;>
                first | exact hm_il hx1 | exact h_lt hx2 | (rw [hx1, hx2] at hle; cases hle)
            have h_tj : Not (M0 t j = OmegaBar.negInf) := by
              have h_tl : Not (M0 t l = OmegaBar.negInf) := by
                intro h0; have hle := Mat.add_le_mul srOmegaBar M0 M0 t v l
                rw [hid, h0] at hle; cases hx1 : M0 t v <;> cases hx2 : M0 v l <;>
                  first | exact htv hx1 | exact hvl hx2 | (rw [hx1, hx2] at hle; cases hle)
              intro h0; have hle := Mat.add_le_mul srOmegaBar M0 M0 t l j
              rw [hid, h0] at hle; cases hx1 : M0 t l <;> cases hx2 : M0 l j <;>
                first | exact h_tl hx1 | exact hm_lj hx2 | (rw [hx1, hx2] at hle; cases hle)
            have hstab_inf : Mat.stab M i j = Omega.infty := by
              dsimp only [Mat.stab]
              have hle := Mat.add_le_mul srOmega (Mat.mul srOmega M (fun a b =>
                if a = b then Omega.stab (M a a) else M a b)) M i t j
              have hle1 := Mat.add_le_mul srOmega M (fun a b =>
                if a = b then Omega.stab (M a a) else M a b) i t t
              have hstep := Omega.le_trans (Omega.add_le_add hle1 (Omega.le_refl _)) hle
              have hstab_t : (if t = t then Omega.stab (M t t) else M t t) = Omega.infty := by
                rw [ite_eq_left rfl]; dsimp only [M, Mat.ofBar]; rw [htt]; rfl
              rw [hstab_t] at hstep
              have hm_it' := omega_ofBar_ne_negInf (M0 i t) h_it
              have hm_tj' := omega_ofBar_ne_negInf (M0 t j) h_tj
              have hprod_inf : Omega.add (Omega.add (M i t) .infty) (M t j) = Omega.infty := by
                change Omega.add (Omega.add (Omega.ofBar (M0 i t)) .infty) (Omega.ofBar (M0 t j)) = Omega.infty
                cases h1 : M0 i t <;> cases h2 : M0 t j <;>
                  first | exact absurd h1 h_it | exact absurd h2 h_tj | rfl
              change Omega.le (Omega.add (Omega.add (M i t) .infty) (M t j)) (Mat.stab M i j) at hstep
              rw [hprod_inf] at hstep
              exact omega_infty_le_eq (Mat.stab M i j) hstep
            rw [hstab_inf]
            have h_le_inf : forall x : Omega, Omega.le x .infty := fun x => by cases x <;> trivial
            exact h_le_inf _
    . dsimp only [Mat.bracketDiag]; rw [ite_eq_right hlk]
      refine hvia (Mat.bar (Mat.mul srOmega (Mat.mul srOmega N N) N) l k) ?_
      rw [hbar3]
      have h_mul3 : OmegaBar.le (OmegaBar.add (Mat.mul srOmegaBar M0 M0 i k) (M0 k j)) (M0 i j) := by
        have h := Mat.add_le_mul srOmegaBar (Mat.mul srOmegaBar M0 M0) M0 i k j
        have hid3 : Mat.mul srOmegaBar (Mat.mul srOmegaBar M0 M0) M0 = M0 := by rw [hid, hid]
        have h2 := congrFun (congrFun hid3 i) j
        exact OmegaBar.le_trans h (by rw [h2]; exact OmegaBar.le_refl _)
      exact OmegaBar.le_trans (OmegaBar.add_le_add (Mat.add_le_mul srOmegaBar M0 M0 i l k) (OmegaBar.le_refl _)) h_mul3

end SemigroupElem

/-- Asymptotic semigroup `M_{A,B}` over `Omega`, closed under product, stabilisation, and flattening. -/
inductive InMAsymAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    SemigroupElem qASize qBSize Omega -> Prop where
  | gen (a : Fin sigmaSize) (p q : Fin qASize) :
      InMAsymAB A B (genStepBar A B a p q).ofBar
  | mul {x y : SemigroupElem qASize qBSize Omega} :
      InMAsymAB A B x -> InMAsymAB A B y -> InMAsymAB A B (x.mul srOmega y)
  | stab {x : SemigroupElem qASize qBSize Omega} :
      InMAsymAB A B x -> x.IsPathIdempotent -> InMAsymAB A B x.stab
  | flat {x : SemigroupElem qASize qBSize Omega} :
      InMAsymAB A B x -> x.IsPathIdempotent -> InMAsymAB A B x.flat

/-- Every element of `barM_{A,B}` embeds into `M_{A,B}` via `ofBar`. -/
theorem inMBarAB_ofBar_inMAsymAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {e : SemigroupElem qASize qBSize OmegaBar} (he : InMBarAB A B e) :
    InMAsymAB A B e.ofBar := by
  induction he with
  | gen a p q => exact InMAsymAB.gen a p q
  | mul _ _ ihx ihy =>
    rw [SemigroupElem.ofBar_mul]
    exact InMAsymAB.mul ihx ihy

/-- Projection `bar` maps `M_{A,B}` into `barM_{A,B}`, witnessing `stab`/`flat` closure. -/
theorem inMAsymAB_bar_inMBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {e : SemigroupElem qASize qBSize Omega} (he : InMAsymAB A B e) :
    InMBarAB A B e.bar := by
  induction he with
  | gen a p q =>
    rw [SemigroupElem.bar_ofBar]
    exact InMBarAB.gen a p q
  | mul _ _ ihx ihy =>
    rw [SemigroupElem.bar_mul]
    exact InMBarAB.mul ihx ihy
  | stab _ hid ih =>
    rw [SemigroupElem.bar_stab_of_pathIdem hid]
    exact ih
  | flat _ hid ih =>
    rw [SemigroupElem.bar_flat_of_pathIdem hid]
    exact ih

/-- `barM_{A,B}` is invariant under `bar o stab` for path-idempotents in `M_{A,B}`. -/
theorem inMBarAB_bar_stab {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {e : SemigroupElem qASize qBSize Omega} (he : InMAsymAB A B e) (hid : e.IsPathIdempotent) :
    InMBarAB A B e.stab.bar :=
  inMAsymAB_bar_inMBarAB A B (InMAsymAB.stab he hid)

/-- `barM_{A,B}` is invariant under `bar o flat` for path-idempotents in `M_{A,B}`. -/
theorem inMBarAB_bar_flat {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {e : SemigroupElem qASize qBSize Omega} (he : InMAsymAB A B e) (hid : e.IsPathIdempotent) :
    InMBarAB A B e.flat.bar :=
  inMAsymAB_bar_inMBarAB A B (InMAsymAB.flat he hid)

/-! ## Section 2: Finite Enumeration, Decidability, and `FinSemigroup` on `barM_{A,B}` -/

/-- Duplicate-free ambient list of all `SemigroupElem qASize qBSize OmegaBar`. -/
def allElemBarClean (qASize qBSize : Nat) : List (SemigroupElem qASize qBSize OmegaBar) :=
  dedup (SemigroupElem.allSemigroupElemBar qASize qBSize)

/-- `allElemBarClean` has no duplicates. -/
theorem noDup_allElemBarClean (qASize qBSize : Nat) : NoDup (allElemBarClean qASize qBSize) :=
  noDup_dedup _

/-- Every `e : SemigroupElem qASize qBSize OmegaBar` lies in `allElemBarClean qASize qBSize`. -/
theorem mem_allElemBarClean (qASize qBSize : Nat) (e : SemigroupElem qASize qBSize OmegaBar) :
    MemL e (allElemBarClean qASize qBSize) :=
  (mem_dedup_iff _ e).mpr (SemigroupElem.mem_allSemigroupElemBar qASize qBSize e)

/-- Duplicate-free list of single-letter generators of `barM_{A,B}`. -/
def genBarList {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    List (SemigroupElem qASize qBSize OmegaBar) :=
  dedup ((allFin sigmaSize).flatMap fun a =>
    (allFin qASize).flatMap fun p =>
      (allFin qASize).map fun q => genStepBar A B a p q)

private theorem noDup_genBarList {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    NoDup (genBarList A B) :=
  noDup_dedup _

private theorem mem_genBarList_iff {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (e : SemigroupElem qASize qBSize OmegaBar) :
    MemL e (genBarList A B) <->
      exists a : Fin sigmaSize, exists p q : Fin qASize, e = genStepBar A B a p q := by
  dsimp only [genBarList]
  rw [mem_dedup_iff]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  . intro h
    cases h with | intro a ha => cases ha with | intro _ ha2 =>
    cases ha2 with | intro p hp => cases hp with | intro _ hp2 =>
    cases hp2 with | intro q hq =>
    exact Exists.intro a (Exists.intro p (Exists.intro q hq.2.symm))
  . intro h
    cases h with | intro a ha => cases ha with | intro p hp => cases hp with | intro q he =>
    exact Exists.intro a (And.intro (mem_allFin a)
      (Exists.intro p (And.intro (mem_allFin p)
        (Exists.intro q (And.intro (mem_allFin q) he.symm)))))

private def mBarStep {qASize qBSize : Nat}
    (gens cur : List (SemigroupElem qASize qBSize OmegaBar)) :
    List (SemigroupElem qASize qBSize OmegaBar) :=
  dedup (cur ++ cur.flatMap fun x => gens.map fun g => x.mul srOmegaBar g)

private def mBarIter {qASize qBSize : Nat}
    (gens : List (SemigroupElem qASize qBSize OmegaBar)) :
    Nat -> List (SemigroupElem qASize qBSize OmegaBar)
  | 0 => gens
  | k + 1 => mBarStep gens (mBarIter gens k)

private theorem noDup_mBarIter {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (k : Nat) : NoDup (mBarIter (genBarList A B) k) := by
  cases k with
  | zero => exact noDup_genBarList A B
  | succ _ => exact noDup_dedup _

private theorem mem_mBarStep_of_mem {qASize qBSize : Nat}
    (gens cur : List (SemigroupElem qASize qBSize OmegaBar))
    {x : SemigroupElem qASize qBSize OmegaBar} (hx : MemL x cur) :
    MemL x (mBarStep gens cur) :=
  (mem_dedup_iff _ x).mpr (List.mem_append.mpr (Or.inl hx))

private theorem mem_mBarStep_mul {qASize qBSize : Nat}
    (gens cur : List (SemigroupElem qASize qBSize OmegaBar))
    {x g : SemigroupElem qASize qBSize OmegaBar} (hx : MemL x cur) (hg : MemL g gens) :
    MemL (x.mul srOmegaBar g) (mBarStep gens cur) := by
  refine (mem_dedup_iff _ _).mpr (List.mem_append.mpr (Or.inr ?_))
  exact List.mem_flatMap.mpr (Exists.intro x (And.intro hx
    (List.mem_map.mpr (Exists.intro g (And.intro hg rfl)))))

private theorem mBarIter_inMBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    forall (k : Nat) (e : SemigroupElem qASize qBSize OmegaBar),
      MemL e (mBarIter (genBarList A B) k) -> InMBarAB A B e := by
  intro k
  induction k with
  | zero =>
    intro e he
    cases (mem_genBarList_iff A B e).mp he with | intro a ha =>
    cases ha with | intro p hp => cases hp with | intro q h =>
    rw [h]; exact InMBarAB.gen a p q
  | succ k ih =>
    intro e he
    have he' := (mem_dedup_iff _ e).mp he
    cases List.mem_append.mp he' with
    | inl h => exact ih e h
    | inr h =>
      cases List.mem_flatMap.mp h with | intro x hx1 => cases hx1 with | intro hx hm =>
      cases List.mem_map.mp hm with | intro g hg1 => cases hg1 with | intro hg hmul =>
      rw [<- hmul]
      cases (mem_genBarList_iff A B g).mp hg with | intro a ha =>
      cases ha with | intro p hp => cases hp with | intro q hga =>
      rw [hga]
      exact InMBarAB.mul (ih x hx) (InMBarAB.gen a p q)

private theorem mBarIter_mono {qASize qBSize : Nat}
    (gens : List (SemigroupElem qASize qBSize OmegaBar)) :
    forall (k n : Nat), k <= n ->
      forall x, MemL x (mBarIter gens k) -> MemL x (mBarIter gens n) := by
  intro k n hkn
  induction n with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp hkn
    subst hk; intro x hx; exact hx
  | succ n ih =>
    intro x hx
    by_cases hkn' : k <= n
    . exact mem_mBarStep_of_mem gens _ (ih hkn' x hx)
    . have heq : k = n + 1 := by omega
      subst heq; exact hx

private theorem subset_eq_of_length_ge {alpha : Type} [DecidableEq alpha]
    (xs ys : List alpha) (hnd_x : NoDup xs) (_hnd_y : NoDup ys)
    (hsub : forall z, MemL z xs -> MemL z ys) (hlen : ys.length <= xs.length) :
    forall z, MemL z ys -> MemL z xs := by
  intro z hz
  exact Classical.byContradiction fun hnot => by
    have hle := noDup_length_le (z :: xs) ys (NoDup.cons hnot hnd_x)
      (fun w hw => by
        cases List.mem_cons.mp hw with
        | inl heq => rw [heq]; exact hz
        | inr hw' => exact hsub w hw')
    simp only [List.length_cons] at hle
    omega

private theorem mBarIter_closed_of_eq_len {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (k : Nat) (heq : (mBarIter (genBarList A B) (k + 1)).length <= (mBarIter (genBarList A B) k).length) :
    forall x g, MemL x (mBarIter (genBarList A B) k) -> MemL g (genBarList A B) ->
      MemL (x.mul srOmegaBar g) (mBarIter (genBarList A B) k) := by
  intro x g hx hg
  exact subset_eq_of_length_ge _ _ (noDup_mBarIter A B k) (noDup_mBarIter A B (k + 1))
    (fun z hz => mem_mBarStep_of_mem _ _ hz) heq _ (mem_mBarStep_mul _ _ hx hg)

private theorem mBarIter_stable_from {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (k : Nat) (hclosed : forall x g, MemL x (mBarIter (genBarList A B) k) -> MemL g (genBarList A B) ->
      MemL (x.mul srOmegaBar g) (mBarIter (genBarList A B) k)) :
    forall n : Nat, k <= n ->
      forall z, MemL z (mBarIter (genBarList A B) n) -> MemL z (mBarIter (genBarList A B) k) := by
  intro n hkn
  induction n with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp hkn
    subst hk; intro z hz; exact hz
  | succ n ih =>
    intro z hz
    by_cases hle : k <= n
    . have hz' := (mem_dedup_iff _ z).mp hz
      cases List.mem_append.mp hz' with
      | inl h => exact ih hle z h
      | inr h =>
        cases List.mem_flatMap.mp h with | intro x hx1 => cases hx1 with | intro hx hm =>
        cases List.mem_map.mp hm with | intro g hg1 => cases hg1 with | intro hg hmul =>
        rw [<- hmul]
        exact hclosed x g (ih hle x hx) hg
    . have heq : k = n + 1 := by omega
      subst heq; exact hz

/-- Complete duplicate-free list of all elements in `barM_{A,B}`. -/
def mBarABList {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    List (SemigroupElem qASize qBSize OmegaBar) :=
  mBarIter (genBarList A B) (allElemBarClean qASize qBSize).length

/-- `mBarABList A B` has no duplicates. -/
theorem noDup_mBarABList {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    NoDup (mBarABList A B) :=
  noDup_mBarIter A B _

private theorem mBarABList_closed_gen {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    forall x g, MemL x (mBarABList A B) -> MemL g (genBarList A B) ->
      MemL (x.mul srOmegaBar g) (mBarABList A B) := by
  intro x g hx hg
  by_cases hnil : (genBarList A B).length = 0
  . cases hgen : genBarList A B with
    | nil => rw [hgen] at hg; cases hg
    | cons _ _ => rw [hgen] at hnil; cases hnil
  . let N := (allElemBarClean qASize qBSize).length
    have hpos : 1 <= (mBarIter (genBarList A B) 0).length := by
      change 1 <= (genBarList A B).length; omega
    have hbound : forall m, (mBarIter (genBarList A B) m).length <= N := fun m =>
      noDup_length_le _ (allElemBarClean qASize qBSize) (noDup_mBarIter A B m)
        (fun z _ => mem_allElemBarClean qASize qBSize z)
    have hex : exists k : Nat, k < N /\
        (mBarIter (genBarList A B) (k + 1)).length <= (mBarIter (genBarList A B) k).length :=
      Classical.byContradiction fun hnone => by
        have hgrow : forall m : Nat, m <= N ->
            (mBarIter (genBarList A B) 0).length + m <= (mBarIter (genBarList A B) m).length := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            have hm_lt : m < N := hm
            have hlt : (mBarIter (genBarList A B) m).length <
                (mBarIter (genBarList A B) (m + 1)).length :=
              Classical.byContradiction fun hle =>
                hnone (Exists.intro m (And.intro hm_lt (Nat.le_of_not_lt hle)))
            have ih' := ih (Nat.le_of_succ_le hm)
            omega
        have hN := hgrow N (Nat.le_refl N)
        have hleN := hbound N
        omega
    cases hex with | intro k hk1 => cases hk1 with | intro hkN hkeq =>
    have hclosed_k := mBarIter_closed_of_eq_len A B k hkeq
    have hstab := mBarIter_stable_from A B k hclosed_k N (Nat.le_of_lt hkN)
    have hx' : MemL x (mBarIter (genBarList A B) k) := hstab x hx
    exact mBarIter_mono (genBarList A B) k N (Nat.le_of_lt hkN) _ (hclosed_k x g hx' hg)

/-- `MemL e (mBarABList A B)` holds if and only if `InMBarAB A B e`. -/
theorem mem_mBarABList_iff {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (e : SemigroupElem qASize qBSize OmegaBar) :
    MemL e (mBarABList A B) <-> InMBarAB A B e := by
  constructor
  . intro hm; exact mBarIter_inMBarAB A B _ e hm
  . intro hin
    have hmul_right : forall y, InMBarAB A B y ->
        forall x, MemL x (mBarABList A B) -> MemL (x.mul srOmegaBar y) (mBarABList A B) := by
      intro y hy
      induction hy with
      | gen a p q =>
        intro x hx
        exact mBarABList_closed_gen A B x (genStepBar A B a p q) hx
          ((mem_genBarList_iff A B _).mpr (Exists.intro a (Exists.intro p (Exists.intro q rfl))))
      | mul _ _ ihy1 ihy2 =>
        intro x hx
        rw [<- SemigroupElem.mul_assoc]
        exact ihy2 (x.mul srOmegaBar _) (ihy1 x hx)
    induction hin with
    | gen a p q =>
      exact mBarIter_mono (genBarList A B) 0 _ (Nat.zero_le _) _
        ((mem_genBarList_iff A B _).mpr (Exists.intro a (Exists.intro p (Exists.intro q rfl))))
    | mul _ hy ihx _ =>
      exact hmul_right _ hy _ ihx

/-- Constructive decidability of membership in `barM_{A,B}`. -/
instance instDecidableInMBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (e : SemigroupElem qASize qBSize OmegaBar) : Decidable (InMBarAB A B e) :=
  if h : MemL e (mBarABList A B) then isTrue ((mem_mBarABList_iff A B e).mp h)
  else isFalse (fun hm => h ((mem_mBarABList_iff A B e).mpr hm))

/-- Subtype of elements belonging to `barM_{A,B}`. -/
abbrev MBarABElem {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) : Type :=
  Subtype (InMBarAB A B)

/-- Exact cardinality `|barM_{A,B}|`. -/
def mBarABCard {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) : Nat :=
  (mBarABList A B).length

private def attachMBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (xs : List (SemigroupElem qASize qBSize OmegaBar))
    (hxs : forall e, MemL e xs -> InMBarAB A B e) : List (MBarABElem A B) :=
  match xs with
  | [] => []
  | x :: xs' => Subtype.mk x (hxs x List.mem_cons_self) ::
      attachMBarAB A B xs' (fun e he => hxs e (List.mem_cons_of_mem x he))

private theorem length_attachMBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (xs : List (SemigroupElem qASize qBSize OmegaBar))
    (hxs : forall e, MemL e xs -> InMBarAB A B e) :
    (attachMBarAB A B xs hxs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [attachMBarAB, List.length_cons, ih]

private theorem mem_attachMBarAB_iff {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (xs : List (SemigroupElem qASize qBSize OmegaBar))
    (hxs : forall e, MemL e xs -> InMBarAB A B e) (z : MBarABElem A B) :
    MemL z (attachMBarAB A B xs hxs) <-> MemL z.1 xs := by
  induction xs with
  | nil => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    simp only [attachMBarAB, MemL, List.mem_cons]
    constructor
    . intro h; cases h with
      | inl heq => left; exact congrArg Subtype.val heq
      | inr hrest => right; exact (ih _).mp hrest
    . intro h; cases h with
      | inl heq => left; exact Subtype.ext heq
      | inr hrest => right; exact (ih _).mpr hrest

private theorem noDup_attachMBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (xs : List (SemigroupElem qASize qBSize OmegaBar)) (hnd : NoDup xs)
    (hxs : forall e, MemL e xs -> InMBarAB A B e) :
    NoDup (attachMBarAB A B xs hxs) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hx hrest ih =>
    refine NoDup.cons ?_ (ih _)
    intro hm
    exact hx ((mem_attachMBarAB_iff A B xs _ (Subtype.mk x (hxs x List.mem_cons_self))).mp hm)

/-- Explicit `FinSemigroup` structure on `barM_{A,B}` with `elems.length = mBarABCard A B`. -/
def mBarABFinSemigroup {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    FinSemigroup (MBarABElem A B) where
  decEq := inferInstance
  mul a b := Subtype.mk (a.1.mul srOmegaBar b.1) (InMBarAB.mul a.2 b.2)
  mul_assoc a b c := Subtype.ext (SemigroupElem.mul_assoc srOmegaBar a.1 b.1 c.1)
  elems := attachMBarAB A B (mBarABList A B) (fun e he => (mem_mBarABList_iff A B e).mp he)
  noDup := noDup_attachMBarAB A B (mBarABList A B) (noDup_mBarABList A B) _
  complete z := (mem_attachMBarAB_iff A B (mBarABList A B) _ z).mpr
    ((mem_mBarABList_iff A B z.1).mpr z.2)

/-- Exact length of `(mBarABFinSemigroup A B).elems` equals `mBarABCard A B`. -/
theorem mBarABFinSemigroup_elems_length {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    (mBarABFinSemigroup A B).elems.length = mBarABCard A B :=
  length_attachMBarAB A B (mBarABList A B) _

/-- `kuf08_factorization_forest` specialized to `barM_{A,B}` giving height `<= 3 * mBarABCard A B - 1`. -/
theorem kuf08_mBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (a : MBarABElem A B) (as : List (MBarABElem A B)) :
    let F := mBarABFinSemigroup A B
    let t := kuf08_factorization_tree F a as
    ValidTree F t (prodNE F a as) /\
    treeHeight t <= 3 * mBarABCard A B - 1 /\
    treeYield t = a :: as := by
  have hk := kuf08_factorization_forest (mBarABFinSemigroup A B) a as
  rw [mBarABFinSemigroup_elems_length] at hk
  exact hk

/-- When `sigmaSize > 0` and `qASize > 0`, `mBarABCard A B` is strictly positive. -/
theorem mBarABCard_pos {sigmaSize qASize qBSize : Nat}
    (hSig : 0 < sigmaSize) (hqA : 0 < qASize)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    0 < mBarABCard A B := by
  have hmem : MemL (genStepBar A B (Fin.mk 0 hSig) (Fin.mk 0 hqA) (Fin.mk 0 hqA)) (mBarABList A B) :=
    (mem_mBarABList_iff A B _).mpr (InMBarAB.gen (Fin.mk 0 hSig) (Fin.mk 0 hqA) (Fin.mk 0 hqA))
  cases hm : mBarABList A B with
  | nil => rw [hm] at hmem; cases hmem
  | cons _ _ => simp only [mBarABCard, hm, List.length_cons]; exact Nat.succ_pos _

/-! ## Section 3: Witnesses and Tractable Witnesses -/

/-- Evaluates `bar(I_B) otimes M otimes bar(F_B)` in `Omega`. -/
def evalWeightBarB {sigmaSize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (M : Mat Omega qBSize qBSize) : Omega :=
  finMax qBSize Omega.negInf Omega.max fun i =>
    finMax qBSize Omega.negInf Omega.max fun j =>
      Omega.add (Omega.ofBar (NMax.bar (B.init i)))
        (Omega.add (M i j) (Omega.ofBar (NMax.bar (B.final j))))

/-- `evalWeightBarB B M < infty` iff every initial-to-final entry of `M` is at most `1`. -/
theorem evalWeightBarB_lt_infty_iff {sigmaSize qBSize : Nat}
    (B : MaxPlusAutomaton sigmaSize qBSize) (M : Mat Omega qBSize qBSize) :
    Not (evalWeightBarB B M = Omega.infty) <->
      (forall i j : Fin qBSize,
        Not (B.init i = NMax.negInf) -> Not (B.final j = NMax.negInf) -> Omega.le (M i j) .one) := by
  have hrow : forall i j : Fin qBSize,
      Omega.le (Omega.add (Omega.ofBar (NMax.bar (B.init i)))
        (Omega.add (M i j) (Omega.ofBar (NMax.bar (B.final j))))) (evalWeightBarB B M) := by
    intro i j
    refine Omega.le_trans ?_ (le_finMax srOmega (fun i' => finMax qBSize Omega.negInf Omega.max fun j' =>
      Omega.add (Omega.ofBar (NMax.bar (B.init i')))
        (Omega.add (M i' j') (Omega.ofBar (NMax.bar (B.final j'))))) i)
    exact le_finMax srOmega (fun j' =>
      Omega.add (Omega.ofBar (NMax.bar (B.init i)))
        (Omega.add (M i j') (Omega.ofBar (NMax.bar (B.final j'))))) j
  constructor
  . intro hlt i j hi hj
    have hle := hrow i j
    have hbi : Omega.ofBar (NMax.bar (B.init i)) = .zero \/ Omega.ofBar (NMax.bar (B.init i)) = .one := by
      cases hx : B.init i with
      | negInf => exact absurd hx hi
      | fin n => cases n with
        | zero => left; rfl
        | succ _ => right; rfl
    have hbj : Omega.ofBar (NMax.bar (B.final j)) = .zero \/ Omega.ofBar (NMax.bar (B.final j)) = .one := by
      cases hx : B.final j with
      | negInf => exact absurd hx hj
      | fin n => cases n with
        | zero => left; rfl
        | succ _ => right; rfl
    cases hm : M i j with
    | negInf => trivial
    | zero => trivial
    | one => trivial
    | infty =>
      exfalso
      rcases hbi with hbi0 | hbi0 <;> rcases hbj with hbj0 | hbj0 <;>
        (rw [hm, hbi0, hbj0] at hle; cases hw : evalWeightBarB B M <;>
          simp only [hw, Omega.add, Omega.le] at hle <;> exact hlt hw)
  . intro hle
    have hbound : Omega.le (evalWeightBarB B M) .one := by
      refine finMax_le srOmega _ .one (fun i => finMax_le srOmega _ .one (fun j => ?_))
      by_cases hi : B.init i = NMax.negInf
      . rw [hi]; simp only [NMax.bar, Omega.ofBar, Omega.add]; trivial
      . by_cases hj : B.final j = NMax.negInf
        . rw [hj]
          change Omega.le (Omega.add (Omega.ofBar (NMax.bar (B.init i))) (Omega.add (M i j) .negInf)) .one
          have h1 : Omega.add (M i j) .negInf = .negInf := by cases M i j <;> rfl
          rw [h1]
          cases Omega.ofBar (NMax.bar (B.init i)) <;> trivial
        . have hm := hle i j hi hj
          have hbi : Omega.le (Omega.ofBar (NMax.bar (B.init i))) .one := by
            cases h0 : B.init i with
            | negInf => exact absurd h0 hi
            | fin n => cases n <;> trivial
          have hbj : Omega.le (Omega.ofBar (NMax.bar (B.final j))) .one := by
            cases h0 : B.final j with
            | negInf => exact absurd h0 hj
            | fin n => cases n <;> trivial
          exact Omega.add_le_add hbi (Omega.add_le_add hm hbj)
    intro heq
    rw [heq] at hbound
    exact hbound

/-- Witness of non-domination in `M_{A,B}` (Definition 5.1). -/
def IsWitness {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (g : SemigroupElem qASize qBSize Omega) : Prop :=
  InMAsymAB A B g /\
    match g with
    | .bot => False
    | .elem p x q M =>
        Not (A.init p = NMax.negInf) /\ Not (A.final q = NMax.negInf) /\
        x = Omega.infty /\ Not (evalWeightBarB B M = Omega.infty)

/-- Componentwise characterization of `IsWitness`. -/
theorem isWitness_iff {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (g : SemigroupElem qASize qBSize Omega) :
    IsWitness A B g <->
      (InMAsymAB A B g /\
        exists p q M, g = .elem p .infty q M /\
          Not (A.init p = NMax.negInf) /\ Not (A.final q = NMax.negInf) /\
          (forall i j : Fin qBSize,
            Not (B.init i = NMax.negInf) -> Not (B.final j = NMax.negInf) -> Omega.le (M i j) .one)) := by
  constructor
  . intro hw
    refine And.intro hw.1 ?_
    cases g with
    | bot => cases hw.2
    | elem p x q M =>
      cases hw.2 with | intro hp h2 => cases h2 with | intro hq h3 =>
      cases h3 with | intro hx hlt =>
      subst hx
      exact Exists.intro p (Exists.intro q (Exists.intro M (And.intro rfl
        (And.intro hp (And.intro hq ((evalWeightBarB_lt_infty_iff B M).mp hlt))))))
  . intro h
    refine And.intro h.1 ?_
    cases h.2 with | intro p h1 => cases h1 with | intro q h2 =>
    cases h2 with | intro M h3 => cases h3 with | intro hg h4 =>
    cases h4 with | intro hp h5 => cases h5 with | intro hq hle =>
    rw [hg]
    exact And.intro hp (And.intro hq (And.intro rfl ((evalWeightBarB_lt_infty_iff B M).mpr hle)))

/-- Monotonicity of witness property under `entryLe` when `x = infty`. -/
theorem isWitness_of_entryLe {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {g' g : SemigroupElem qASize qBSize Omega}
    (hin' : InMAsymAB A B g') (hle : SemigroupElem.entryLe g' g)
    (hx' : exists p q M', g' = .elem p .infty q M') (hw : IsWitness A B g) :
    IsWitness A B g' := by
  cases hx' with | intro p hp1 => cases hp1 with | intro q hq1 => cases hq1 with | intro M' hg' =>
  have hw_c := (isWitness_iff A B g).mp hw
  cases hw_c.2 with | intro p2 hp2_1 => cases hp2_1 with | intro q2 hq2_1 =>
  cases hq2_1 with | intro M2 hm2 => cases hm2 with | intro hg2 hrest =>
  cases hrest with | intro hp2 hrest2 => cases hrest2 with | intro hq2 hle2 =>
  rw [hg'] at hle
  rw [hg2] at hle
  cases hle with | intro hp_eq hrest3 => cases hrest3 with | intro hq_eq hrest4 =>
  cases hrest4 with | intro _ hM_le =>
  subst hp_eq; subst hq_eq
  refine (isWitness_iff A B g').mpr (And.intro hin' (Exists.intro p (Exists.intro q (Exists.intro M'
    (And.intro hg' (And.intro hp2 (And.intro hq2 (fun i j hi hj =>
      Omega.le_trans (hM_le i j) (hle2 i j hi hj)))))))))

/-- Left multiplication by an optional `barM_{A,B}` element (identity when `none`). -/
def optMulBarL {qASize qBSize : Nat}
    (l : Option (SemigroupElem qASize qBSize OmegaBar))
    (x : SemigroupElem qASize qBSize Omega) : SemigroupElem qASize qBSize Omega :=
  Option.elim l x (fun g => g.ofBar.mul srOmega x)

/-- Right multiplication by an optional `barM_{A,B}` element (identity when `none`). -/
def optMulBarR {qASize qBSize : Nat}
    (x : SemigroupElem qASize qBSize Omega)
    (r : Option (SemigroupElem qASize qBSize OmegaBar)) : SemigroupElem qASize qBSize Omega :=
  Option.elim r x (fun g => x.mul srOmega g.ofBar)

/-- Core of a tractable witness after `1` stabilisation and `k` nested flattenings. -/
inductive TractableCore {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    Nat -> SemigroupElem qASize qBSize Omega -> Prop where
  | base (e : SemigroupElem qASize qBSize OmegaBar) :
      InMBarAB A B e -> e.IsIdempotent -> Not (e = .bot) ->
      TractableCore A B 0 e.ofBar.stab
  | flatStep {k : Nat} {cur : SemigroupElem qASize qBSize Omega}
      (l r : Option (SemigroupElem qASize qBSize OmegaBar)) :
      TractableCore A B k cur ->
      (forall g, l = some g -> InMBarAB A B g) ->
      (forall g, r = some g -> InMBarAB A B g) ->
      (optMulBarL l (optMulBarR cur r)).IsPathIdempotent ->
      TractableCore A B (k + 1) (optMulBarL l (optMulBarR cur r)).flat

/-- Outer wrapper of a tractable witness with `k` nested flattenings (height `k + 1`). -/
def TractableShape {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (k : Nat) (g : SemigroupElem qASize qBSize Omega) : Prop :=
  exists cur : SemigroupElem qASize qBSize Omega,
  exists l r : Option (SemigroupElem qASize qBSize OmegaBar),
    TractableCore A B k cur /\
    (forall x, l = some x -> InMBarAB A B x) /\
    (forall x, r = some x -> InMBarAB A B x) /\
    g = optMulBarL l (optMulBarR cur r)

/-- Tractable witness of non-domination with `k <= 3 * |barM_{A,B}|` flattenings (Definition 5.2). -/
def IsTractableWitness {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (g : SemigroupElem qASize qBSize Omega) : Prop :=
  exists k : Nat, k <= 3 * mBarABCard A B /\ TractableShape A B k g /\ IsWitness A B g

/-- Every `TractableCore` element belongs to `M_{A,B}`. -/
theorem tractableCore_inMAsymAB {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {k : Nat} {g : SemigroupElem qASize qBSize Omega} (ht : TractableCore A B k g) :
    InMAsymAB A B g := by
  induction ht with
  | base e he hid hnb =>
    exact InMAsymAB.stab (inMBarAB_ofBar_inMAsymAB A B he)
      ((SemigroupElem.isPathIdem_ofBar_iff e).mpr (And.intro hid hnb))
  | @flatStep k0 cur0 l r _ hl hr hpid ih =>
    have hR : InMAsymAB A B (optMulBarR cur0 r) := by
      cases r with
      | none => exact ih
      | some gr => exact InMAsymAB.mul ih (inMBarAB_ofBar_inMAsymAB A B (hr gr rfl))
    have hLR : InMAsymAB A B (optMulBarL l (optMulBarR cur0 r)) := by
      cases l with
      | none => exact hR
      | some gl => exact InMAsymAB.mul (inMBarAB_ofBar_inMAsymAB A B (hl gl rfl)) hR
    exact InMAsymAB.flat hLR hpid

/-- Every `TractableCore` element is path-idempotent. -/
theorem tractableCore_isPathIdem {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {k : Nat} {g : SemigroupElem qASize qBSize Omega} (ht : TractableCore A B k g) :
    g.IsPathIdempotent := by
  cases ht with
  | base e _ hid hnb =>
    exact SemigroupElem.stab_pathIdem ((SemigroupElem.isPathIdem_ofBar_iff e).mpr (And.intro hid hnb))
  | flatStep l r _ _ _ hpid =>
    exact SemigroupElem.flat_pathIdem hpid

/-- Every `TractableShape` element belongs to `M_{A,B}`. -/
theorem tractableShape_inMAsymAB {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {k : Nat} {g : SemigroupElem qASize qBSize Omega} (ht : TractableShape A B k g) :
    InMAsymAB A B g := by
  cases ht with | intro cur h1 => cases h1 with | intro l h2 => cases h2 with | intro r h3 =>
  cases h3 with | intro hc h4 => cases h4 with | intro hl h5 => cases h5 with | intro hr hg =>
  subst hg
  have hcur := tractableCore_inMAsymAB hc
  have hR : InMAsymAB A B (optMulBarR cur r) := by
    cases r with
    | none => exact hcur
    | some gr => exact InMAsymAB.mul hcur (inMBarAB_ofBar_inMAsymAB A B (hr gr rfl))
  cases l with
  | none => exact hR
  | some gl => exact InMAsymAB.mul (inMBarAB_ofBar_inMAsymAB A B (hl gl rfl)) hR

/-- Every tractable witness is a witness of non-domination (`Theorem 5.4 (3) -> (2)`). -/
theorem tractableWitness_isWitness {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {g : SemigroupElem qASize qBSize Omega} (ht : IsTractableWitness A B g) :
    IsWitness A B g := by
  cases ht with | intro _ h1 => cases h1 with | intro _ h2 => cases h2 with | intro _ hw =>
  exact hw

/-- Left multiplication by an element of `barM_{A,B}` preserves `TractableShape A B k`. -/
theorem tractableShape_mulL {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {k : Nat} {g : SemigroupElem qASize qBSize Omega} {e : SemigroupElem qASize qBSize OmegaBar}
    (ht : TractableShape A B k g) (he : InMBarAB A B e) :
    TractableShape A B k (e.ofBar.mul srOmega g) := by
  cases ht with | intro cur h1 => cases h1 with | intro l h2 => cases h2 with | intro r h3 =>
  cases h3 with | intro hc h4 => cases h4 with | intro hl h5 => cases h5 with | intro hr hg =>
  subst hg
  refine Exists.intro cur (Exists.intro (some (Option.elim l e (fun gl => e.mul srOmegaBar gl)))
    (Exists.intro r (And.intro hc (And.intro ?_ (And.intro hr ?_)))))
  . intro x hx; injection hx with hx'
    cases l with
    | none => dsimp only [Option.elim] at hx'; rw [<- hx']; exact he
    | some gl => dsimp only [Option.elim] at hx'; rw [<- hx']; exact InMBarAB.mul he (hl gl rfl)
  . cases l with
    | none => rfl
    | some gl =>
      dsimp only [optMulBarL, Option.elim]
      rw [SemigroupElem.ofBar_mul, SemigroupElem.mul_assoc]

/-- Right multiplication by an element of `barM_{A,B}` preserves `TractableShape A B k`. -/
theorem tractableShape_mulR {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {k : Nat} {g : SemigroupElem qASize qBSize Omega} {e : SemigroupElem qASize qBSize OmegaBar}
    (ht : TractableShape A B k g) (he : InMBarAB A B e) :
    TractableShape A B k (g.mul srOmega e.ofBar) := by
  cases ht with | intro cur h1 => cases h1 with | intro l h2 => cases h2 with | intro r h3 =>
  cases h3 with | intro hc h4 => cases h4 with | intro hl h5 => cases h5 with | intro hr hg =>
  subst hg
  have hassoc : (optMulBarL l (optMulBarR cur r)).mul srOmega e.ofBar =
      optMulBarL l (optMulBarR cur (some (Option.elim r e (fun gr => gr.mul srOmegaBar e)))) := by
    cases l with
    | none =>
      cases r with
      | none => rfl
      | some gr =>
        dsimp only [optMulBarL, optMulBarR, Option.elim]
        rw [SemigroupElem.ofBar_mul, SemigroupElem.mul_assoc]
    | some gl =>
      cases r with
      | none => dsimp only [optMulBarL, optMulBarR, Option.elim]; rw [SemigroupElem.mul_assoc]
      | some gr =>
        dsimp only [optMulBarL, optMulBarR, Option.elim]
        rw [SemigroupElem.ofBar_mul, SemigroupElem.mul_assoc, SemigroupElem.mul_assoc]
  refine Exists.intro cur (Exists.intro l
    (Exists.intro (some (Option.elim r e (fun gr => gr.mul srOmegaBar e)))
      (And.intro hc (And.intro hl (And.intro ?_ hassoc)))))
  intro x hx; injection hx with hx'
  cases r with
  | none => dsimp only [Option.elim] at hx'; rw [<- hx']; exact he
  | some gr => dsimp only [Option.elim] at hx'; rw [<- hx']; exact InMBarAB.mul (hr gr rfl) he

/-- Flattening a path-idempotent `TractableShape A B k g` produces `TractableShape A B (k + 1) g.flat`. -/
theorem tractableShape_flat {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    {k : Nat} {g : SemigroupElem qASize qBSize Omega}
    (ht : TractableShape A B k g) (hpid : g.IsPathIdempotent) :
    TractableShape A B (k + 1) g.flat := by
  cases ht with | intro cur h1 => cases h1 with | intro l h2 => cases h2 with | intro r h3 =>
  cases h3 with | intro hc h4 => cases h4 with | intro hl h5 => cases h5 with | intro hr hg =>
  subst hg
  refine Exists.intro (optMulBarL l (optMulBarR cur r)).flat (Exists.intro none (Exists.intro none
    (And.intro (TractableCore.flatStep l r hc hl hr hpid) (And.intro (fun _ h => by cases h)
      (And.intro (fun _ h => by cases h) rfl)))))

private def iterFlat {qSize d : Nat} : Nat -> SemigroupElem qSize d Omega -> SemigroupElem qSize d Omega
  | 0, x => x
  | k + 1, x => (iterFlat k x).flat

private theorem iterFlat_pathIdem {qSize d : Nat} (k : Nat) {x : SemigroupElem qSize d Omega}
    (hx : x.IsPathIdempotent) : (iterFlat k x).IsPathIdempotent := by
  induction k with
  | zero => exact hx
  | succ k ih => exact SemigroupElem.flat_pathIdem ih

private theorem iterFlat_bar {qSize d : Nat} (k : Nat) {x : SemigroupElem qSize d Omega}
    (hx : x.IsPathIdempotent) : (iterFlat k x).bar = x.bar := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [iterFlat]
    rw [SemigroupElem.bar_flat_of_pathIdem (iterFlat_pathIdem k hx), ih]

private theorem flat_ofBar_stab_entryLe_stab {qSize d : Nat} (e : SemigroupElem qSize d OmegaBar)
    (hid : e.IsIdempotent) (hnb : Not (e = .bot)) :
    SemigroupElem.entryLe e.ofBar.stab.flat e.ofBar.stab := by
  cases e with
  | bot => exact absurd rfl hnb
  | elem p x q M =>
    have hpid : (SemigroupElem.elem p x q M).ofBar.IsPathIdempotent :=
      (SemigroupElem.isPathIdem_ofBar_iff _).mpr (And.intro hid hnb)
    cases hpid with | intro hpq hMp =>
    dsimp only [Mat.IsPathIdempotent] at hMp; rw [Mat.bar_ofBar] at hMp
    subst hpq
    dsimp only [SemigroupElem.ofBar, SemigroupElem.stab]
    rw [ite_eq_left rfl]
    dsimp only [SemigroupElem.flat]
    rw [ite_eq_left rfl]
    refine And.intro rfl (And.intro rfl (And.intro ?_ (SemigroupElem.mat_stab_ofBar_flat_le M hMp)))
    cases x <;> trivial

private theorem iterFlat_entryLe_stab_ofBar {qSize d : Nat} (k : Nat)
    (e : SemigroupElem qSize d OmegaBar) (hid : e.IsIdempotent) (hnb : Not (e = .bot)) :
    SemigroupElem.entryLe (iterFlat k e.ofBar.stab) e.ofBar.stab := by
  have hpid0 := (SemigroupElem.isPathIdem_ofBar_iff e).mpr (And.intro hid hnb)
  have hs := SemigroupElem.stab_pathIdem hpid0
  induction k with
  | zero =>
    cases hx' : e.ofBar.stab with
    | bot => rw [hx'] at hs; cases hs
    | elem p y q M => exact SemigroupElem.entryLe_refl
  | succ k ih =>
    dsimp only [iterFlat]
    exact SemigroupElem.entryLe_trans
      (SemigroupElem.flat_entryLe_flat (iterFlat_pathIdem k hs) hs ih)
      (flat_ofBar_stab_entryLe_stab e hid hnb)

private theorem tractableCore_iterFlat {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    (d : Nat) (e : SemigroupElem qASize qBSize OmegaBar)
    (he : InMBarAB A B e) (hid : e.IsIdempotent) (hnb : Not (e = .bot)) :
    TractableCore A B d (iterFlat d e.ofBar.stab) := by
  induction d with
  | zero => exact TractableCore.base e he hid hnb
  | succ d ih =>
    have hpid := iterFlat_pathIdem d
      (SemigroupElem.stab_pathIdem ((SemigroupElem.isPathIdem_ofBar_iff e).mpr (And.intro hid hnb)))
    exact TractableCore.flatStep none none ih (fun _ h => by cases h) (fun _ h => by cases h) hpid

private theorem entryLe_refl_of_ne_bot {qSize d : Nat} {a : SemigroupElem qSize d Omega}
    (ha : Not (a = .bot)) : SemigroupElem.entryLe a a := by
  cases a with | bot => exact absurd rfl ha | elem _ _ _ _ => exact SemigroupElem.entryLe_refl

private theorem mul_bot_right {qSize d : Nat} (a : SemigroupElem qSize d Omega) :
    a.mul srOmega .bot = .bot := by
  cases a <;> rfl

private theorem optMulBarLR_entryLe {qASize qBSize : Nat}
    {l r : Option (SemigroupElem qASize qBSize OmegaBar)} {a b : SemigroupElem qASize qBSize Omega}
    (hle : SemigroupElem.entryLe a b)
    (hl_match : forall gl, l = some gl -> SemigroupElem.ChainPair gl.ofBar a)
    (hr_match : forall gr, r = some gr -> SemigroupElem.ChainPair a gr.ofBar) :
    SemigroupElem.entryLe (optMulBarL l (optMulBarR a r)) (optMulBarL l (optMulBarR b r)) := by
  have hR : SemigroupElem.entryLe (optMulBarR a r) (optMulBarR b r) := by
    cases r with
    | none => exact hle
    | some gr =>
      dsimp only [optMulBarR, Option.elim]
      have hnb_gr : Not (gr.ofBar = .bot) := by
        intro hb; have hm := hr_match gr rfl; rw [hb] at hm; cases a <;> cases hm
      exact SemigroupElem.mul_entryLe_mul hle (entryLe_refl_of_ne_bot hnb_gr) (hr_match gr rfl)
  cases l with
  | none => exact hR
  | some gl =>
    dsimp only [optMulBarL, Option.elim]
    have hnb_gl : Not (gl.ofBar = .bot) := by
      intro hb; have hm := hl_match gl rfl; rw [hb] at hm; cases a <;> cases hm
    refine SemigroupElem.mul_entryLe_mul (entryLe_refl_of_ne_bot hnb_gl) hR ?_
    have hm := hl_match gl rfl
    cases ha : a with
    | bot => rw [ha] at hle; cases hle
    | elem pa xa qa Ma =>
      cases hgl : gl.ofBar with
      | bot => rw [hgl, ha] at hm; cases hm
      | elem pl xl ql Ml =>
        rw [hgl, ha] at hm
        cases r with
        | none => exact hm
        | some gr =>
          dsimp only [optMulBarR, Option.elim]
          have hmr := hr_match gr rfl; rw [ha] at hmr
          cases hgr : gr.ofBar with
          | bot => rw [hgr] at hmr; cases hmr
          | elem pr xr qr Mr =>
            rw [hgr] at hmr; dsimp only [SemigroupElem.ChainPair] at hmr
            dsimp only [SemigroupElem.mul]; rw [ite_eq_left hmr]; exact hm

private theorem optMulBarLR_bar_congr {qASize qBSize : Nat}
    (l r : Option (SemigroupElem qASize qBSize OmegaBar))
    {a b : SemigroupElem qASize qBSize Omega} (hbar : a.bar = b.bar) :
    (optMulBarL l (optMulBarR a r)).bar = (optMulBarL l (optMulBarR b r)).bar := by
  have hR : (optMulBarR a r).bar = (optMulBarR b r).bar := by
    cases r with
    | none => exact hbar
    | some gr => dsimp only [optMulBarR, Option.elim]; rw [SemigroupElem.bar_mul, SemigroupElem.bar_mul, hbar]
  cases l with
  | none => exact hR
  | some gl => dsimp only [optMulBarL, Option.elim]; rw [SemigroupElem.bar_mul, SemigroupElem.bar_mul, hR]

private theorem optMulBarLR_chainPairs {qASize qBSize : Nat}
    (l r : Option (SemigroupElem qASize qBSize OmegaBar)) {cur cur' : SemigroupElem qASize qBSize Omega}
    (hle : SemigroupElem.entryLe cur' cur)
    (hnb : Not (optMulBarL l (optMulBarR cur r) = .bot)) :
    (forall gl, l = some gl -> SemigroupElem.ChainPair gl.ofBar cur') /\
    (forall gr, r = some gr -> SemigroupElem.ChainPair cur' gr.ofBar) := by
  cases cur' with
  | bot => cases hle
  | elem p' x' q' M' =>
    cases cur with
    | bot => cases hle
    | elem p0 x0 q0 M0 =>
      have hr_m : forall gr, r = some gr -> SemigroupElem.ChainPair (.elem p' x' q' M') gr.ofBar := by
        intro gr hgr; subst hgr
        cases hgr' : gr.ofBar with
        | bot =>
          exfalso; apply hnb
          cases l with
          | none => dsimp only [optMulBarL, optMulBarR, Option.elim]; rw [hgr', mul_bot_right]
          | some gl => dsimp only [optMulBarL, optMulBarR, Option.elim]; rw [hgr', mul_bot_right, mul_bot_right]
        | elem pr xr qr Mr =>
          have hw := hnb; dsimp only [optMulBarR, Option.elim] at hw; rw [hgr'] at hw
          dsimp only [SemigroupElem.mul] at hw
          by_cases hmr : q0 = pr
          . dsimp only [SemigroupElem.ChainPair]; rw [hle.2.1]; exact hmr
          . rw [ite_eq_right hmr] at hw
            cases l with
            | none => exact absurd rfl hw
            | some gl => dsimp only [optMulBarL, Option.elim] at hw; rw [mul_bot_right] at hw; exact absurd rfl hw
      have hl_m : forall gl, l = some gl -> SemigroupElem.ChainPair gl.ofBar (.elem p' x' q' M') := by
        intro gl hgl; subst hgl
        cases hgl' : gl.ofBar with
        | bot =>
          exfalso; apply hnb
          dsimp only [optMulBarL, Option.elim]; rw [hgl']; rfl
        | elem pl xl ql Ml =>
          have hw := hnb; dsimp only [optMulBarL, Option.elim] at hw; rw [hgl'] at hw
          cases r with
          | none =>
            dsimp only [optMulBarR, Option.elim, SemigroupElem.mul] at hw
            by_cases hml : ql = p0
            . dsimp only [SemigroupElem.ChainPair]; rw [hle.1]; exact hml
            . rw [ite_eq_right hml] at hw; exact absurd rfl hw
          | some gr =>
            have hmr := hr_m gr rfl; dsimp only [SemigroupElem.ChainPair] at hmr
            dsimp only [optMulBarR, Option.elim] at hw
            cases hgr : gr.ofBar with
            | bot => rw [hgr] at hmr; cases hmr
            | elem pr xr qr Mr =>
              rw [hgr] at hmr hw
              have hq0r : q0 = pr := by rw [<- hle.2.1]; exact hmr
              dsimp only [SemigroupElem.mul] at hw; rw [ite_eq_left hq0r] at hw
              dsimp only [SemigroupElem.mul] at hw
              by_cases hml : ql = p0
              . dsimp only [SemigroupElem.ChainPair]; rw [hle.1]; exact hml
              . rw [ite_eq_right hml] at hw; exact absurd rfl hw
      exact And.intro hl_m hr_m

private theorem tractableCore_pad_flat {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    (d : Nat) {k : Nat} {cur : SemigroupElem qASize qBSize Omega}
    (hc : TractableCore A B k cur) :
    exists cur' : SemigroupElem qASize qBSize Omega,
      TractableCore A B (d + k) cur' /\
      SemigroupElem.entryLe cur' cur /\ cur'.bar = cur.bar := by
  induction hc with
  | base e he hid hnb =>
    refine Exists.intro (iterFlat d e.ofBar.stab) (And.intro (tractableCore_iterFlat d e he hid hnb)
      (And.intro (iterFlat_entryLe_stab_ofBar d e hid hnb) ?_))
    exact iterFlat_bar d (SemigroupElem.stab_pathIdem
      ((SemigroupElem.isPathIdem_ofBar_iff e).mpr (And.intro hid hnb)))
  | @flatStep k0 cur0 l r hc0 hl hr hpid ih =>
    cases ih with | intro cur0' h1 => cases h1 with | intro hc0' h2 =>
    cases h2 with | intro hle0 hbar0 =>
    have hnb_w : Not (optMulBarL l (optMulBarR cur0 r) = .bot) := by
      intro hb; rw [hb] at hpid; cases hpid
    have hcp := optMulBarLR_chainPairs l r hle0 hnb_w
    have hle_w := optMulBarLR_entryLe hle0 hcp.1 hcp.2
    have hbar_w := optMulBarLR_bar_congr l r hbar0
    have hpid' : (optMulBarL l (optMulBarR cur0' r)).IsPathIdempotent := by
      have hsame : (optMulBarL l (optMulBarR cur0' r)).bar = (optMulBarL l (optMulBarR cur0 r)).bar := hbar_w
      cases hw' : optMulBarL l (optMulBarR cur0' r) with
      | bot => rw [hw'] at hle_w; cases hle_w
      | elem pw' xw' qw' Mw' =>
        cases hw : optMulBarL l (optMulBarR cur0 r) with
        | bot => rw [hw] at hnb_w; exact absurd rfl hnb_w
        | elem pw xw qw Mw =>
          rw [hw] at hpid
          rw [hw', hw] at hsame
          dsimp only [SemigroupElem.bar] at hsame
          injection hsame with hpw _ hqw hMw
          refine And.intro (hpw.trans (hpid.1.trans hqw.symm)) ?_
          dsimp only [Mat.IsPathIdempotent]; rw [hMw]; exact hpid.2
    have hflat_le := SemigroupElem.flat_entryLe_flat hpid' hpid hle_w
    have hflat_bar : (optMulBarL l (optMulBarR cur0' r)).flat.bar =
        (optMulBarL l (optMulBarR cur0 r)).flat.bar := by
      rw [SemigroupElem.bar_flat_of_pathIdem hpid', SemigroupElem.bar_flat_of_pathIdem hpid, hbar_w]
    have hstep := TractableCore.flatStep l r hc0' hl hr hpid'
    have hadd : d + (k0 + 1) = (d + k0) + 1 := by omega
    rw [hadd]
    exact Exists.intro _ (And.intro hstep (And.intro hflat_le hflat_bar))

/-- Padding a non-`bot` `TractableShape A B k g` by `d` flattenings preserves `entryLe` and `bar`. -/
theorem tractableShape_pad_flat {sigmaSize qASize qBSize : Nat}
    {A : MaxPlusAutomaton sigmaSize qASize} {B : MaxPlusAutomaton sigmaSize qBSize}
    (d : Nat) {k : Nat} {g : SemigroupElem qASize qBSize Omega}
    (ht : TractableShape A B k g) (hnb : Not (g = .bot)) :
    exists g' : SemigroupElem qASize qBSize Omega,
      TractableShape A B (k + d) g' /\
      SemigroupElem.entryLe g' g /\ g'.bar = g.bar := by
  cases ht with | intro cur h1 => cases h1 with | intro l h2 => cases h2 with | intro r h3 =>
  cases h3 with | intro hc h4 => cases h4 with | intro hl h5 => cases h5 with | intro hr hg =>
  subst hg
  cases tractableCore_pad_flat d hc with | intro cur' h1 => cases h1 with | intro hc' h2 =>
  cases h2 with | intro hle0 hbar0 =>
  have hcp := optMulBarLR_chainPairs l r hle0 hnb
  have hcomm : k + d = d + k := Nat.add_comm k d
  rw [hcomm]
  exact Exists.intro (optMulBarL l (optMulBarR cur' r))
    (And.intro (Exists.intro cur' (Exists.intro l (Exists.intro r
      (And.intro hc' (And.intro hl (And.intro hr rfl))))))
      (And.intro (optMulBarLR_entryLe hle0 hcp.1 hcp.2) (optMulBarLR_bar_congr l r hbar0)))


end PNP.DaviaudPT25

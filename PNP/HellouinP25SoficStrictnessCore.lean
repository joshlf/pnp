/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HellouinP25PlaneWalkingCore

/-!
# Strict Inclusion of Alternating Plane-Walking Automata in Two-Dimensional Sofic Subshifts

This module formalizes Section 3.2 (Theorem 8, Definition 9, and Lemma 10) of
Benjamin Hellouin de Menibus and Pacome Perrotin, *"Subshifts Defined by Nondeterministic
and Alternating Plane-Walking Automata"*, STACS 2025, LIPIcs Vol. 327, Article 48,
pp. 48:1-48:15 (`doi:10.4230/LIPIcs.STACS.2025.48`).

## Contents

1. **One-Dimensional Lifts and Sofic Subshifts (Definition 9):**
   - Vertical lift `lift1D`, lifted two-dimensional subshift `LiftSubshift`, and
     one-dimensional sofic subshifts `IsSofic1D`.
2. **Lemma 10 (`lemma10_lift_alt_implies_sofic1d`):**
   - If the vertical lift `LiftSubshift X` is accepted by an alternating plane-walking
     automaton over `Fin k`, then `X` is one-dimensional sofic. The proof reuses the
     repaired local powerset cross predicate `prop7LocalOk` from
     `PNP.HellouinP25PlaneWalkingCore` on vertically constant three-cell triples, avoiding
     any external two-way alternating automaton conversion.
3. **Thirteen-Symbol Nearest-Neighbor Equal-Block Witness (`Tile13`):**
   - An explicit 13-symbol nearest-neighbor two-dimensional SFT `Tile13` projecting to
     `Fin 3` whose vertical edges preserve the projected symbol, so its image is the
     vertical lift of a one-dimensional subshift `EqBlocks1D`.
   - Every finite word `0^inf 1^a 2^a 0^inf` (`a >= 1`) belongs to `EqBlocks1D` via an
     explicit diagonal-phase and parity tiling, while any `0^inf 1^a 2^b 0^inf` in
     `EqBlocks1D` must satisfy `a = b` by exact strip parity-flip period rigidity.
   - Finite pigeonhole on `m + 1` bi-infinite walks yields `eqBlocks1D_not_isSofic1D`.
4. **Theorem 8 (`theorem8_alt_strict_sub_sofic`):**
   - Strict inclusion `Alt < Sofic` in dimension two.
-/

namespace PNP.HellouinP25SoficStrictnessCore

open PNP.HellouinP25PlaneWalkingCore

/-! ## Section 1: One-Dimensional Lifts, Sofic Subshifts, and Lemma 10 -/

/-- Lift a one-dimensional configuration `x : Int -> Sigma` to a vertically constant
two-dimensional configuration `(i, j) |-> x i`. -/
def lift1D {Sigma : Type} (x : Config1D Sigma) : Config2D Sigma :=
  fun p => x p.1

/-- The vertical lift `X^up` of a one-dimensional subshift `X` (Definition 9). -/
def LiftSubshift {Sigma : Type} (X : Config1D Sigma -> Prop) : Config2D Sigma -> Prop :=
  fun y => exists x : Config1D Sigma, X x /\ forall p : Pos, y p = x p.1

/-- A lifted configuration `lift1D x` belongs to `LiftSubshift X` if and only if `X x`. -/
theorem liftSubshift_lift1D_iff {Sigma : Type} (X : Config1D Sigma -> Prop) (x : Config1D Sigma) :
    LiftSubshift X (lift1D x) <-> X x := by
  constructor
  . intro h
    cases h with | intro x' hx' =>
    have heq : x' = x := funext (fun i => (hx'.2 (i, 0)).symm)
    rw [heq] at hx'
    exact hx'.1
  . intro hx
    exact Exists.intro x (And.intro hx (fun _ => rfl))

/-- Vertical shifts leave `lift1D x` unchanged. -/
theorem shift2D_vert_lift1D {Sigma : Type} (x : Config1D Sigma) (j : Int) :
    shift2D (0, j) (lift1D x) = lift1D x := by
  apply funext
  intro p
  cases p with | mk i y =>
  simp only [shift2D, lift1D, posAdd]
  have h0 : (0 : Int) + i = i := by omega
  rw [h0]

/-- Acceptance of an alternating PWA on a vertically constant configuration `lift1D x` is
independent of the vertical coordinate. -/
theorem acceptFrom_lift1D_vert {Sigma : Type} (A : AltPWA Sigma) (x : Config1D Sigma)
    (i j : Int) (v : Fin A.numStates) :
    AcceptFrom A (lift1D x) (i, j) v <-> AcceptFrom A (lift1D x) (i, 0) v := by
  have h1 := acceptFrom_shift2D A (lift1D x) (0, j) (i, 0) v
  rw [shift2D_vert_lift1D] at h1
  have hpos : posAdd (0, j) (i, 0) = (i, j) := by
    simp only [posAdd, Prod.mk.injEq]
    omega
  rw [hpos] at h1
  exact h1.symm

/-- A one-dimensional subshift `X` is sofic if it is the vertex-label projection of the
bi-infinite walks on a finite directed graph. -/
def IsSofic1D {Sigma : Type} (X : Config1D Sigma -> Prop) : Prop :=
  exists (m : Nat) (hOk : Fin m -> Fin m -> Bool) (pi : Fin m -> Sigma),
    forall x : Config1D Sigma, X x <->
      exists r : Config1D (Fin m),
        (forall i : Int, hOk (r i) (r (i + 1)) = true) /\
        (forall i : Int, pi (r i) = x i)

/-- A horizontal triple `(center, left, right)` of powerset cells used in Lemma 10. -/
abbrev PowTriple (k n : Nat) := Prod (PowCell k n) (Prod (PowCell k n) (PowCell k n))

/-- Embed a horizontal powerset triple into a vertically constant five-cell cross. -/
def toVertCross {k n : Nat} (t : PowTriple k n) : PowCross k n :=
  (t.1, (t.2.1, (t.2.2, (t.1, t.1))))

/-- Finite bijection encoding `PowTriple k n` into `Fin M`. -/
def powTripleBij (k n : Nat) : FinBij (PowTriple k n) :=
  let cellBij : FinBij (PowCell k n) := FinBij.prod (FinBij.fin k) (FinBij.finFun FinBij.bool n)
  FinBij.prod cellBij (FinBij.prod cellBij cellBij)

/-- Lookup in a vertically constant cross indexed by horizontal neighbors agrees with
shifting the horizontal coordinate by `d.vec.1`. -/
theorem powCrossAt_toVertCross_lookup {k n : Nat} (f : Int -> PowCell k n) (p : Pos) (d : Dir5) :
    powCrossAt (toVertCross (f p.1, (f (p.1 - 1), f (p.1 + 1)))) d = f (posAdd p d.vec).1 := by
  cases p with | mk i j =>
  cases d <;> simp only [powCrossAt, toVertCross, Dir5.vec, posAdd] <;> congr 1 <;> omega

/-- Lemma 10 (Hellouin de Menibus and Perrotin, STACS 2025): if the vertical lift of a
one-dimensional subshift `X` over `Fin k` is accepted by an alternating plane-walking
automaton, then `X` is one-dimensional sofic. -/
theorem lemma10_lift_alt_implies_sofic1d {k : Nat} (X : Config1D (Fin k) -> Prop)
    (hAlt : InAlt (LiftSubshift X)) : IsSofic1D X := by
  cases hAlt with | intro A hA =>
  let bij := powTripleBij k A.numStates
  let hOk : Fin bij.card -> Fin bij.card -> Bool := fun u v =>
    let cu := bij.ofFin u
    let cv := bij.ofFin v
    prop7LocalOk A (toVertCross cu) &&
    prop7LocalOk A (toVertCross cv) &&
    powCellEq cu.2.2 cv.1 &&
    powCellEq cv.2.1 cu.1
  let pi : Fin bij.card -> Fin k := fun u => (bij.ofFin u).1.1
  refine Exists.intro bij.card (Exists.intro hOk (Exists.intro pi ?_))
  intro x
  constructor
  . intro hx
    have hacc : Accepts A (lift1D x) := (hA (lift1D x)).mp ((liftSubshift_lift1D_iff X x).mpr hx)
    let cellAt : Int -> PowCell k A.numStates :=
      fun i => (x i, fun v => @decide (AcceptFrom A (lift1D x) (i, 0) v) (Classical.propDecidable _))
    let r : Config1D (Fin bij.card) :=
      fun i => bij.toFin (cellAt i, (cellAt (i - 1), cellAt (i + 1)))
    have hlocal : forall i : Int,
        prop7LocalOk A (toVertCross (cellAt i, (cellAt (i - 1), cellAt (i + 1)))) = true := by
      intro i
      rw [prop7LocalOk_iff]
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro v hv
        have haccv : AcceptFrom A (lift1D x) (i, 0) v :=
          @of_decide_eq_true _ (Classical.propDecidable _) hv
        exact ((acceptFrom_iff A (lift1D x) (i, 0) v).mp haccv).1
      . exact @decide_eq_true _ (Classical.propDecidable _) (hacc (i, 0))
      . intro v hv
        have haccv : AcceptFrom A (lift1D x) (i, 0) v :=
          @of_decide_eq_true _ (Classical.propDecidable _) hv
        have hstep := ((acceptFrom_iff A (lift1D x) (i, 0) v).mp haccv).2
        cases hqv : A.quant v
        . rw [hqv] at hstep
          cases hstep with | intro v' hv' => cases hv' with | intro d hd =>
          refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
          rw [powCrossAt_toVertCross_lookup cellAt (i, 0) d]
          have hvert := (acceptFrom_lift1D_vert A x (posAdd (i, 0) d.vec).1
            (posAdd (i, 0) d.vec).2 v').mp hd.2
          exact @decide_eq_true _ (Classical.propDecidable _) hvert
        . rw [hqv] at hstep
          refine And.intro ?_ ?_
          . cases hstep.1 with | intro v' hv' => cases hv' with | intro d hd =>
            refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
            rw [powCrossAt_toVertCross_lookup cellAt (i, 0) d]
            exact hd.2
          . intro v' d hedge hlab
            rw [powCrossAt_toVertCross_lookup cellAt (i, 0) d] at hlab |-
            have hacc' : AcceptFrom A (lift1D x) (posAdd (i, 0) d.vec) v' :=
              hstep.2 v' d hedge hlab
            have hvert := (acceptFrom_lift1D_vert A x (posAdd (i, 0) d.vec).1
              (posAdd (i, 0) d.vec).2 v').mp hacc'
            exact @decide_eq_true _ (Classical.propDecidable _) hvert
    refine Exists.intro r (And.intro ?_ ?_)
    . intro i
      dsimp only [hOk, r]
      rw [bij.left_inv, bij.left_inv]
      simp only [Bool.and_eq_true]
      have hsub : (i + 1) - 1 = i := by omega
      refine And.intro (And.intro (And.intro (hlocal i) (hlocal (i + 1))) ?_) ?_
      . exact (powCellEq_iff _ _).mpr rfl
      . rw [hsub]; exact (powCellEq_iff _ _).mpr rfl
    . intro i
      dsimp only [pi, r]
      rw [bij.left_inv]
  . intro hrun
    cases hrun with | intro r hr =>
    let c : Int -> PowTriple k A.numStates := fun i => bij.ofFin (r i)
    have hloc : forall i : Int, prop7LocalOk A (toVertCross (c i)) = true := by
      intro i
      have hi := hr.1 i
      dsimp only [hOk] at hi
      simp only [Bool.and_eq_true] at hi
      exact hi.1.1.1
    have hright : forall i : Int, (c i).2.2 = (c (i + 1)).1 := by
      intro i
      have hi := hr.1 i
      dsimp only [hOk] at hi
      simp only [Bool.and_eq_true] at hi
      exact (powCellEq_iff _ _).mp hi.1.2
    have hleft : forall i : Int, (c i).2.1 = (c (i - 1)).1 := by
      intro i
      have hi := hr.1 (i - 1)
      dsimp only [hOk] at hi
      simp only [Bool.and_eq_true] at hi
      have hadd : (i - 1) + 1 = i := by omega
      have heq := (powCellEq_iff _ _).mp hi.2
      dsimp only [c]
      rw [hadd] at heq
      exact heq
    have hcross : forall i : Int,
        toVertCross (c i) = toVertCross ((c i).1, ((c (i - 1)).1, (c (i + 1)).1)) := by
      intro i
      simp only [toVertCross, hleft i, hright i]
    have hsym : forall i : Int, (c i).1.1 = x i := fun i => hr.2 i
    let S : Pos -> Fin A.numStates -> Prop := fun p v => (c p.1).1.2 v = true
    have hsc : StepClosed A (lift1D x) S := by
      intro p v hv
      have hiff := (prop7LocalOk_iff A (toVertCross (c p.1))).mp (hloc p.1)
      have hlab : A.label v = lift1D x p := by
        dsimp only [lift1D]
        rw [<- hsym p.1]
        exact hiff.1 v hv
      refine And.intro hlab ?_
      have hq := hiff.2.2 v hv
      cases hqv : A.quant v
      . rw [hqv] at hq
        cases hq with | intro v' hv' => cases hv' with | intro d hd =>
        refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
        have hpat := hd.2
        rw [hcross p.1, powCrossAt_toVertCross_lookup (fun i => (c i).1) p d] at hpat
        exact hpat
      . rw [hqv] at hq
        refine And.intro ?_ ?_
        . cases hq.1 with | intro v' hv' => cases hv' with | intro d hd =>
          refine Exists.intro v' (Exists.intro d (And.intro hd.1 ?_))
          have hpl := hd.2
          rw [hcross p.1, powCrossAt_toVertCross_lookup (fun i => (c i).1) p d] at hpl
          dsimp only [lift1D]
          rw [<- hsym (posAdd p d.vec).1]
          exact hpl
        . intro v' d hedge hlab'
          have hpl : A.label v' = (powCrossAt (toVertCross (c p.1)) d).1 := by
            rw [hcross p.1, powCrossAt_toVertCross_lookup (fun i => (c i).1) p d]
            rw [hsym (posAdd p d.vec).1]
            exact hlab'
          have hres := hq.2 v' d hedge hpl
          rw [hcross p.1, powCrossAt_toVertCross_lookup (fun i => (c i).1) p d] at hres
          exact hres
    have hacc : Accepts A (lift1D x) := by
      intro p
      apply acceptFrom_coind S hsc
      have hiff := (prop7LocalOk_iff A (toVertCross (c p.1))).mp (hloc p.1)
      dsimp only [S, lift1D]
      rw [<- hsym p.1]
      exact hiff.2.1
    exact (liftSubshift_lift1D_iff X x).mp ((hA (lift1D x)).mpr hacc)

/-! ## Section 2: Thirteen-Symbol Nearest-Neighbor Equal-Block SFT -/

/-- Three diagonal-signal phases inside a vertical block strip: above the diagonal (`up`),
on the diagonal (`diag`), or below the diagonal (`down`). -/
inductive Phase3 where
  -- Cell strictly to the left of (above) the slope-1 diagonal inside the current period.
  | up
  -- Cell lying on the slope-1 diagonal inside the current period.
  | diag
  -- Cell strictly to the right of (below) the slope-1 diagonal inside the current period.
  | down
  deriving DecidableEq, Repr

/-- Thirteen-symbol tile alphabet for the pure nearest-neighbor equal-block SFT: one
background symbol `zero` and twelve block symbols `(isTwo, phase, parity)`. -/
inductive Tile13 where
  -- Background symbol projecting to `0`.
  | zero
  -- Block symbol projecting to `1` (`isTwo = false`) or `2` (`isTwo = true`).
  | blk (isTwo : Bool) (ph : Phase3) (par : Bool)
  deriving DecidableEq, Repr

/-- One-block projection from `Tile13` to `Fin 3`. -/
def proj13 : Tile13 -> Fin 3
  | Tile13.zero => Fin.mk 0 (by omega)
  | Tile13.blk false _ _ => Fin.mk 1 (by omega)
  | Tile13.blk true _ _ => Fin.mk 2 (by omega)

/-- Finite bijection encoding `Phase3` into `Fin 3`. -/
def phase3Bij : FinBij Phase3 where
  card := 3
  toFin := fun ph => match ph with
    | Phase3.up => Fin.mk 0 (by omega)
    | Phase3.diag => Fin.mk 1 (by omega)
    | Phase3.down => Fin.mk 2 (by omega)
  ofFin := fun i =>
    if i.1 = 0 then Phase3.up
    else if i.1 = 1 then Phase3.diag
    else Phase3.down
  left_inv := fun ph => by cases ph <;> rfl
  right_inv := fun i => by
    cases i with | mk v hv =>
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

/-- Finite bijection encoding `Tile13` into `Fin 13`. -/
def tile13Bij : FinBij Tile13 :=
  let blkBij : FinBij (Prod Bool (Prod Phase3 Bool)) :=
    FinBij.prod FinBij.bool (FinBij.prod phase3Bij FinBij.bool)
  { card := blkBij.card + 1
    toFin := fun t => match t with
      | Tile13.zero => Fin.mk 0 (by omega)
      | Tile13.blk c ph par =>
          let j := blkBij.toFin (c, (ph, par))
          Fin.mk (j.1 + 1) (by omega)
    ofFin := fun i => match i with
      | Fin.mk 0 _ => Tile13.zero
      | Fin.mk (k + 1) hk =>
          let d := blkBij.ofFin (Fin.mk k (by omega))
          Tile13.blk d.1 d.2.1 d.2.2
    left_inv := fun t => by
      cases t with
      | zero => rfl
      | blk c ph par =>
        dsimp only
        have h := blkBij.left_inv (c, (ph, par))
        rw [h]
    right_inv := fun i => by
      cases i with | mk v hv =>
      cases v with
      | zero => rfl
      | succ k =>
        dsimp only
        have h := blkBij.right_inv (Fin.mk k (by omega))
        have hpair :
            ((blkBij.ofFin (Fin.mk k (by omega))).1,
             ((blkBij.ofFin (Fin.mk k (by omega))).2.1,
              (blkBij.ofFin (Fin.mk k (by omega))).2.2)) =
            blkBij.ofFin (Fin.mk k (by omega)) := rfl
        apply Fin.ext
        dsimp only
        rw [hpair, h] }

/-- Horizontal phase transition predicate within a single color strip. -/
def hPhaseOk : Phase3 -> Phase3 -> Bool
  | Phase3.up, Phase3.up => true
  | Phase3.up, Phase3.diag => true
  | Phase3.diag, Phase3.down => true
  | Phase3.down, Phase3.down => true
  | _, _ => false

/-- Left-edge phase predicate (`up` or `diag`). -/
def isUpOrDiag : Phase3 -> Bool
  | Phase3.up => true
  | Phase3.diag => true
  | Phase3.down => false

/-- Right-edge phase predicate (`diag` or `down`). -/
def isDiagOrDown : Phase3 -> Bool
  | Phase3.up => false
  | Phase3.diag => true
  | Phase3.down => true

/-- Horizontal nearest-neighbor adjacency predicate for `Tile13`. -/
def hOk13 : Tile13 -> Tile13 -> Bool
  | Tile13.zero, Tile13.zero => true
  | Tile13.zero, Tile13.blk false ph2 _ => isUpOrDiag ph2
  | Tile13.blk false ph1 p1, Tile13.blk false ph2 p2 => (p1 == p2) && hPhaseOk ph1 ph2
  | Tile13.blk false ph1 p1, Tile13.blk true ph2 p2 =>
      (p1 == p2) && isDiagOrDown ph1 && isUpOrDiag ph2
  | Tile13.blk true ph1 p1, Tile13.blk true ph2 p2 => (p1 == p2) && hPhaseOk ph1 ph2
  | Tile13.blk true ph1 _, Tile13.zero => isDiagOrDown ph1
  | _, _ => false

/-- Vertical phase transition predicate when parity stays constant. -/
def vPhaseSameOk : Phase3 -> Phase3 -> Bool
  | Phase3.up, Phase3.up => true
  | Phase3.diag, Phase3.up => true
  | Phase3.down, Phase3.diag => true
  | Phase3.down, Phase3.down => true
  | _, _ => false

/-- Vertical phase transition predicate when parity flips. -/
def vPhaseFlipOk : Phase3 -> Phase3 -> Bool
  | Phase3.up, Phase3.diag => true
  | Phase3.up, Phase3.down => true
  | Phase3.diag, Phase3.down => true
  | Phase3.diag, Phase3.diag => true
  | _, _ => false

/-- Vertical nearest-neighbor adjacency predicate for `Tile13`. Notice that every allowed
vertical edge preserves `proj13`. -/
def vOk13 : Tile13 -> Tile13 -> Bool
  | Tile13.zero, Tile13.zero => true
  | Tile13.blk c1 ph1 p1, Tile13.blk c2 ph2 p2 =>
      (c1 == c2) && (if p1 == p2 then vPhaseSameOk ph1 ph2 else vPhaseFlipOk ph1 ph2)
  | _, _ => false

/-- Every valid vertical edge of `Tile13` preserves the projected symbol in `Fin 3`. -/
theorem vOk13_preserves_proj13 (t1 t2 : Tile13) (hv : vOk13 t1 t2 = true) :
    proj13 t1 = proj13 t2 := by
  cases t1 with
  | zero =>
    cases t2 with
    | zero => rfl
    | blk _ _ _ => cases hv
  | blk c1 ph1 p1 =>
    cases t2 with
    | zero => cases hv
    | blk c2 ph2 p2 =>
      simp only [vOk13, Bool.and_eq_true, beq_iff_eq] at hv
      rw [hv.1]
      cases c2 <;> rfl

/-- Validity of a two-dimensional configuration over `Tile13`. -/
def IsValidTile13 (y : Config2D Tile13) : Prop :=
  forall p : Pos,
    hOk13 (y p) (y (posAdd p (1, 0))) = true /\
    vOk13 (y p) (y (posAdd p (0, 1))) = true

/-- In any valid `Tile13` tiling, the projection `proj13` is vertically constant. -/
theorem validTile13_proj13_vert (y : Config2D Tile13) (hy : IsValidTile13 y) (i j : Int) :
    proj13 (y (i, j)) = proj13 (y (i, 0)) := by
  have hstep : forall y0 : Int, proj13 (y (i, y0)) = proj13 (y (i, y0 + 1)) := by
    intro y0
    have hv := (hy (i, y0)).2
    have hp : posAdd (i, y0) (0, 1) = (i, y0 + 1) := by
      apply Prod.ext <;> dsimp only [posAdd] <;> omega
    rw [hp] at hv
    exact vOk13_preserves_proj13 _ _ hv
  have hpos : forall n : Nat, proj13 (y (i, (n : Int))) = proj13 (y (i, 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 : proj13 (y (i, (n : Int))) = proj13 (y (i, (n : Int) + 1)) := hstep (n : Int)
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, <- h1]
      exact ih
  have hneg : forall n : Nat, proj13 (y (i, -((n : Int)))) = proj13 (y (i, 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 := hstep (-(((n + 1 : Nat) : Int)))
      have hcast : -(((n + 1 : Nat) : Int)) + 1 = -((n : Int)) := by omega
      rw [hcast] at h1
      rw [h1]
      exact ih
  by_cases hj : 0 <= j
  . have heq : j = (j.natAbs : Int) := by omega
    rw [heq]; exact hpos j.natAbs
  . have heq : j = -((j.natAbs : Int)) := by omega
    rw [heq]; exact hneg j.natAbs

/-- One-dimensional subshift `EqBlocks1D` obtained as the horizontal trace of `Tile13`. -/
def EqBlocks1D (x : Config1D (Fin 3)) : Prop :=
  exists y : Config2D Tile13, IsValidTile13 y /\ forall p : Pos, proj13 (y p) = x p.1

/-- The vertical lift of `EqBlocks1D` is two-dimensional sofic. -/
theorem lift_eqBlocks1D_isSofic2D : IsSofic2D (LiftSubshift EqBlocks1D) := by
  let bij := tile13Bij
  let hOk : Fin bij.card -> Fin bij.card -> Bool := fun u v => hOk13 (bij.ofFin u) (bij.ofFin v)
  let vOk : Fin bij.card -> Fin bij.card -> Bool := fun u v => vOk13 (bij.ofFin u) (bij.ofFin v)
  let pi : Fin bij.card -> Fin 3 := fun u => proj13 (bij.ofFin u)
  refine Exists.intro bij.card (Exists.intro hOk (Exists.intro vOk (Exists.intro pi ?_)))
  intro z
  constructor
  . intro hz
    cases hz with | intro x hx =>
    cases hx.1 with | intro y hy =>
    refine Exists.intro (fun p => bij.toFin (y p)) (And.intro ?_ ?_)
    . intro p
      dsimp only [hOk, vOk]
      rw [bij.left_inv, bij.left_inv, bij.left_inv]
      exact hy.1 p
    . intro p
      dsimp only [pi]
      rw [bij.left_inv, hy.2 p, hx.2 p]
  . intro hs
    cases hs with | intro y' hy' =>
    let y : Config2D Tile13 := fun p => bij.ofFin (y' p)
    have hval : IsValidTile13 y := fun p => hy'.1 p
    let x : Config1D (Fin 3) := fun i => proj13 (y (i, 0))
    have hproj : forall p : Pos, proj13 (y p) = x p.1 := by
      intro p
      cases p with | mk i j =>
      exact validTile13_proj13_vert y hval i j
    refine Exists.intro x (And.intro (Exists.intro y (And.intro hval hproj)) ?_)
    intro p
    rw [<- hproj p]
    exact (hy'.2 p).symm

/-- Bi-infinite one-dimensional word `0^inf 1^a 2^b 0^inf` over `Fin 3`. -/
def wordAB (a b : Nat) : Config1D (Fin 3) :=
  fun i =>
    if 0 <= i && i < (a : Int) then Fin.mk 1 (by omega)
    else if (a : Int) <= i && i < ((a + b : Nat) : Int) then Fin.mk 2 (by omega)
    else Fin.mk 0 (by omega)

/-- Phase assignment for offset `u` relative to diagonal position `r` inside a block. -/
def diagPhase (u r : Int) : Phase3 :=
  if u < r then Phase3.up
  else if u = r then Phase3.diag
  else Phase3.down

/-- Explicit valid `Tile13` tiling for `wordAB a a` when `a >= 1`. -/
def tilingAA (a : Nat) (p : Pos) : Tile13 :=
  let i := p.1
  let j := p.2
  let r : Int := j % (a : Int)
  let q : Int := j / (a : Int)
  let par : Bool := q % 2 == 0
  if 0 <= i && i < (a : Int) then
    Tile13.blk false (diagPhase i r) par
  else if (a : Int) <= i && i < ((a + a : Nat) : Int) then
    Tile13.blk true (diagPhase (i - (a : Int)) r) par
  else
    Tile13.zero

/-- Helper: horizontal adjacency between consecutive positions `u` and `u + 1` in `diagPhase`. -/
theorem hPhaseOk_diagPhase (u r : Int) :
    hPhaseOk (diagPhase u r) (diagPhase (u + 1) r) = true := by
  unfold diagPhase
  by_cases h1 : u < r
  . simp only [h1, ite_true]
    by_cases h2 : u + 1 < r
    . simp only [h2, ite_true]; rfl
    . have heq : u + 1 = r := by omega
      simp only [h2, ite_false]
      simp only [heq, ite_true]; rfl
  . simp only [h1, ite_false]
    by_cases h2 : u = r
    . have hlt : Not (u + 1 < r) := by omega
      have hne : Not (u + 1 = r) := by omega
      simp only [hlt, hne, ite_false]
      simp only [h2, ite_true]; rfl
    . have hlt : Not (u + 1 < r) := by omega
      have hne : Not (u + 1 = r) := by omega
      simp only [h2, hlt, hne, ite_false]; rfl

/-- Helper: vertical same-parity adjacency between `r` and `r + 1` in `diagPhase`. -/
theorem vPhaseSameOk_diagPhase (u r : Int) :
    vPhaseSameOk (diagPhase u r) (diagPhase u (r + 1)) = true := by
  unfold diagPhase
  by_cases h1 : u < r
  . have h2 : u < r + 1 := by omega
    simp only [h1, h2, ite_true]; rfl
  . simp only [h1, ite_false]
    by_cases h2 : u = r
    . have h3 : u < r + 1 := by omega
      simp only [h3, ite_true]
      simp only [h2, ite_true]; rfl
    . simp only [h2, ite_false]
      by_cases h3 : u = r + 1
      . have hlt : Not (u < r + 1) := by omega
        simp only [hlt, ite_false]
        simp only [h3, ite_true]; rfl
      . have hlt : Not (u < r + 1) := by omega
        simp only [hlt, h3, ite_false]; rfl

/-- Helper: vertical parity-flip adjacency from `r = a - 1` to `r' = 0` in `diagPhase`. -/
theorem vPhaseFlipOk_diagPhase (u a : Int) (hu0 : 0 <= u) (hua : u < a) :
    vPhaseFlipOk (diagPhase u (a - 1)) (diagPhase u 0) = true := by
  unfold diagPhase
  have hlt0 : Not (u < 0) := by omega
  simp only [hlt0, ite_false]
  by_cases h1 : u < a - 1
  . simp only [h1, ite_true]
    by_cases hz : u = 0
    . simp only [hz, ite_true]; rfl
    . simp only [hz, ite_false]; rfl
  . have heq : u = a - 1 := by omega
    simp only [h1, ite_false]
    simp only [heq, ite_true]
    by_cases hz : a - 1 = 0
    . simp only [hz, ite_true]; rfl
    . simp only [hz, ite_false]; rfl

/-- Every equal-block word `wordAB a a` (`a >= 1`) belongs to `EqBlocks1D`. -/
theorem eqBlocks1D_wordAB_self (a : Nat) (ha : 1 <= a) : EqBlocks1D (wordAB a a) := by
  refine Exists.intro (tilingAA a) (And.intro ?_ ?_)
  . intro p
    cases p with | mk i j =>
    have ha_pos : (0 : Int) < (a : Int) := by omega
    have hr0 : 0 <= j % (a : Int) := Int.emod_nonneg j (by omega)
    have hra : j % (a : Int) < (a : Int) := Int.emod_lt_of_pos j ha_pos
    constructor
    . have hpos : posAdd (i, j) (1, 0) = (i + 1, j) := by
        apply Prod.ext <;> dsimp only [posAdd] <;> omega
      rw [hpos]
      dsimp only [tilingAA]
      by_cases h1 : 0 <= i /\ i < (a : Int)
      . have hc1 : (decide (0 <= i) && decide (i < (a : Int))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1
        rw [hc1]
        by_cases h2 : i + 1 < (a : Int)
        . have hc2 : (decide (0 <= i + 1) && decide (i + 1 < (a : Int))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [hc2]
          simp only [ite_true, hOk13, Bool.and_eq_true, beq_self_eq_true, true_and]
          exact hPhaseOk_diagPhase i (j % (a : Int))
        . have hia : i + 1 = (a : Int) := by omega
          have hc2 : (decide (0 <= i + 1) && decide (i + 1 < (a : Int))) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          have hc3 : (decide ((a : Int) <= i + 1) &&
              decide (i + 1 < ((a + a : Nat) : Int))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [hc2, hc3]
          simp only [ite_true, Bool.false_eq_true, ite_false, hOk13,
            Bool.and_eq_true, beq_self_eq_true, true_and]
          constructor
          . unfold diagPhase
            have hlt : Not (i < j % (a : Int)) := by omega
            simp only [hlt, ite_false]
            by_cases heq : i = j % (a : Int)
            . simp only [heq, ite_true]; rfl
            . simp only [heq, ite_false]; rfl
          . have hsub : i + 1 - (a : Int) = 0 := by omega
            rw [hsub]; unfold diagPhase
            by_cases hlt : 0 < j % (a : Int)
            . simp only [hlt, ite_true]; rfl
            . have heq : 0 = j % (a : Int) := by omega
              simp only [hlt, ite_false]
              simp only [heq, ite_true]; rfl
      . have hc1 : (decide (0 <= i) && decide (i < (a : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hc1]
        by_cases h2 : (a : Int) <= i /\ i < ((a + a : Nat) : Int)
        . have hc2 : (decide ((a : Int) <= i) &&
              decide (i < ((a + a : Nat) : Int))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
          rw [hc2]
          have hc3 : (decide (0 <= i + 1) && decide (i + 1 < (a : Int))) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          rw [hc3]
          by_cases h3 : i + 1 < ((a + a : Nat) : Int)
          . have hc4 : (decide ((a : Int) <= i + 1) &&
                decide (i + 1 < ((a + a : Nat) : Int))) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            rw [hc4]
            simp only [ite_true, Bool.false_eq_true, ite_false, hOk13,
              Bool.and_eq_true, beq_self_eq_true, true_and]
            have hshift : i + 1 - (a : Int) = (i - (a : Int)) + 1 := by omega
            rw [hshift]
            exact hPhaseOk_diagPhase (i - (a : Int)) (j % (a : Int))
          . have hc4 : (decide ((a : Int) <= i + 1) &&
                decide (i + 1 < ((a + a : Nat) : Int))) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            rw [hc4]
            simp only [ite_true, Bool.false_eq_true, ite_false, hOk13]
            unfold diagPhase
            have hlt : Not (i - (a : Int) < j % (a : Int)) := by omega
            simp only [hlt, ite_false]
            by_cases heq : i - (a : Int) = j % (a : Int)
            . simp only [heq, ite_true]; rfl
            . simp only [heq, ite_false]; rfl
        . have hc2 : (decide ((a : Int) <= i) &&
              decide (i < ((a + a : Nat) : Int))) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          rw [hc2]
          by_cases h3 : i + 1 = 0
          . have hc3 : (decide (0 <= i + 1) && decide (i + 1 < (a : Int))) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            rw [hc3, h3]
            simp only [ite_true, Bool.false_eq_true, ite_false, hOk13]
            unfold diagPhase
            by_cases hlt : 0 < j % (a : Int)
            . simp only [hlt, ite_true]; rfl
            . have heq : 0 = j % (a : Int) := by omega
              simp only [hlt, ite_false]
              simp only [heq, ite_true]; rfl
          . have hc3 : (decide (0 <= i + 1) && decide (i + 1 < (a : Int))) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            have hc4 : (decide ((a : Int) <= i + 1) &&
                decide (i + 1 < ((a + a : Nat) : Int))) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            rw [hc3, hc4]
            simp only [Bool.false_eq_true, ite_false, hOk13]
    . have hpos : posAdd (i, j) (0, 1) = (i, j + 1) := by
        apply Prod.ext <;> dsimp only [posAdd] <;> omega
      rw [hpos]
      dsimp only [tilingAA]
      have hdivmod : forall u : Int, 0 <= u -> u < (a : Int) ->
          (if ((j / (a : Int) % 2 == 0) == ((j + 1) / (a : Int) % 2 == 0)) then
            vPhaseSameOk (diagPhase u (j % (a : Int))) (diagPhase u ((j + 1) % (a : Int)))
          else
            vPhaseFlipOk (diagPhase u (j % (a : Int))) (diagPhase u ((j + 1) % (a : Int)))) = true := by
        intro u hu0 hua
        have hdecomp : j = (a : Int) * (j / (a : Int)) + j % (a : Int) :=
          (Int.mul_ediv_add_emod j (a : Int)).symm
        by_cases hr : j % (a : Int) < (a : Int) - 1
        . have hq_eq : (j + 1) / (a : Int) = j / (a : Int) := by
            have h1 : j + 1 = (a : Int) * (j / (a : Int)) + (j % (a : Int) + 1) := by omega
            have h2 := Int.mul_ediv_add_emod (j + 1) (a : Int)
            have h3 := Int.emod_nonneg (j + 1) (by omega : Not ((a : Int) = 0))
            have h4 := Int.emod_lt_of_pos (j + 1) ha_pos
            have hd : (a : Int) * ((j + 1) / (a : Int) - j / (a : Int)) =
                (j % (a : Int) + 1) - (j + 1) % (a : Int) := by
              have hmul : (a : Int) * ((j + 1) / (a : Int) - j / (a : Int)) =
                  (a : Int) * ((j + 1) / (a : Int)) - (a : Int) * (j / (a : Int)) :=
                Int.mul_sub _ _ _
              omega
            by_cases hgt : (j + 1) / (a : Int) - j / (a : Int) >= 1
            . have hge : (a : Int) * ((j + 1) / (a : Int) - j / (a : Int)) >= (a : Int) := by
                have := Int.mul_le_mul_of_nonneg_left hgt (by omega : (0 : Int) <= (a : Int))
                omega
              omega
            . by_cases hlt : (j + 1) / (a : Int) - j / (a : Int) <= -1
              . have hle : (a : Int) * ((j + 1) / (a : Int) - j / (a : Int)) <= -(a : Int) := by
                  have := Int.mul_le_mul_of_nonneg_left hlt (by omega : (0 : Int) <= (a : Int))
                  omega
                omega
              . omega
          have hr_eq : (j + 1) % (a : Int) = j % (a : Int) + 1 := by
            have h2 := Int.mul_ediv_add_emod (j + 1) (a : Int)
            rw [hq_eq] at h2
            omega
          rw [hq_eq, hr_eq]
          simp only [beq_self_eq_true, ite_true]
          exact vPhaseSameOk_diagPhase u (j % (a : Int))
        . have hrmax : j % (a : Int) = (a : Int) - 1 := by omega
          have hq_eq : (j + 1) / (a : Int) = j / (a : Int) + 1 := by
            have h1 : j + 1 = (a : Int) * (j / (a : Int) + 1) := by
              rw [Int.mul_add, Int.mul_one]; omega
            rw [h1, Int.mul_ediv_cancel_left _ (by omega : Not ((a : Int) = 0))]
          have hr_eq : (j + 1) % (a : Int) = 0 := by
            have h1 : j + 1 = (a : Int) * (j / (a : Int) + 1) := by
              rw [Int.mul_add, Int.mul_one]; omega
            rw [h1, Int.mul_emod_right]
          rw [hq_eq, hr_eq, hrmax]
          have hpar_neq :
              ((j / (a : Int) % 2 == 0) == ((j / (a : Int) + 1) % 2 == 0)) = false := by
            have hmod : j / (a : Int) % 2 = 0 \/ j / (a : Int) % 2 = 1 := by omega
            cases hmod with
            | inl h0 =>
              have h1 : (j / (a : Int) + 1) % 2 = 1 := by omega
              rw [h0, h1]; rfl
            | inr h1 =>
              have h0 : (j / (a : Int) + 1) % 2 = 0 := by omega
              rw [h1, h0]; rfl
          rw [hpar_neq]
          exact vPhaseFlipOk_diagPhase u (a : Int) hu0 hua
      by_cases h1 : 0 <= i /\ i < (a : Int)
      . have hc1 : (decide (0 <= i) && decide (i < (a : Int))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1
        rw [hc1]
        simp only [ite_true, vOk13, Bool.and_eq_true, beq_self_eq_true, true_and]
        exact hdivmod i h1.1 h1.2
      . have hc1 : (decide (0 <= i) && decide (i < (a : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hc1]
        by_cases h2 : (a : Int) <= i /\ i < ((a + a : Nat) : Int)
        . have hc2 : (decide ((a : Int) <= i) &&
              decide (i < ((a + a : Nat) : Int))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
          rw [hc2]
          simp only [ite_true, Bool.false_eq_true, ite_false, vOk13,
            Bool.and_eq_true, beq_self_eq_true, true_and]
          exact hdivmod (i - (a : Int)) (by omega) (by omega)
        . have hc2 : (decide ((a : Int) <= i) &&
              decide (i < ((a + a : Nat) : Int))) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          rw [hc2]
          simp only [Bool.false_eq_true, ite_false, vOk13]
  . intro p
    cases p with | mk i j =>
    dsimp only [tilingAA, wordAB]
    by_cases h1 : 0 <= i /\ i < (a : Int)
    . have hc1 : (decide (0 <= i) && decide (i < (a : Int))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1
      rw [hc1]; rfl
    . have hc1 : (decide (0 <= i) && decide (i < (a : Int))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hc1]
      by_cases h2 : (a : Int) <= i /\ i < ((a + a : Nat) : Int)
      . have hc2 : (decide ((a : Int) <= i) &&
            decide (i < ((a + a : Nat) : Int))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
        rw [hc2]; rfl
      . have hc2 : (decide ((a : Int) <= i) &&
            decide (i < ((a + a : Nat) : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hc2]; rfl

/-! ## Section 3: Strip Parity-Flip Period Rigidity and Theorem 8 -/

/-- Extract the phase component of a `Tile13` (defaulting to `up` on `zero`). -/
def tilePhase : Tile13 -> Phase3
  | Tile13.zero => Phase3.up
  | Tile13.blk _ ph _ => ph

/-- Extract the parity component of a `Tile13` (defaulting to `false` on `zero`). -/
def tilePar : Tile13 -> Bool
  | Tile13.zero => false
  | Tile13.blk _ _ par => par

/-- Extract the color flag of a block tile from `proj13`. -/
theorem tile13_of_proj_eq {t : Tile13} {c : Bool}
    (hp : proj13 t = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega)) :
    t = Tile13.blk c (tilePhase t) (tilePar t) := by
  cases t with
  | zero =>
    cases c
    . simp only [proj13, Bool.false_eq_true, ite_false] at hp; cases hp
    . simp only [proj13, ite_true] at hp; cases hp
  | blk b ph par =>
    cases b <;> cases c
    . rfl
    . simp only [proj13, ite_true] at hp; cases hp
    . simp only [proj13, Bool.false_eq_true, ite_false] at hp; cases hp
    . rfl

/-- Along any horizontal segment of uniform block color `c`, parity is constant and phases
follow `hPhaseOk`. -/
theorem strip_row_step {y : Config2D Tile13} (hy : IsValidTile13 y) {c : Bool}
    {i j : Int}
    (h1 : proj13 (y (i, j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (h2 : proj13 (y (i + 1, j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega)) :
    tilePar (y (i, j)) = tilePar (y (i + 1, j)) /\
    hPhaseOk (tilePhase (y (i, j))) (tilePhase (y (i + 1, j))) = true := by
  have ht1 := tile13_of_proj_eq h1
  have ht2 := tile13_of_proj_eq h2
  have hh := (hy (i, j)).1
  have hpos : posAdd (i, j) (1, 0) = (i + 1, j) := by
    apply Prod.ext <;> dsimp only [posAdd] <;> omega
  rw [hpos, ht1, ht2] at hh
  cases c <;> simp only [hOk13, Bool.and_eq_true, beq_iff_eq] at hh <;> exact hh

/-- Across a vertical step inside a block color `c`, the phases satisfy `vPhaseSameOk` when
parity is preserved and `vPhaseFlipOk` when parity flips. -/
theorem strip_col_step {y : Config2D Tile13} (hy : IsValidTile13 y) {c : Bool}
    {i j : Int}
    (h1 : proj13 (y (i, j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (h2 : proj13 (y (i, j + 1)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega)) :
    (tilePar (y (i, j)) = tilePar (y (i, j + 1)) ->
      vPhaseSameOk (tilePhase (y (i, j))) (tilePhase (y (i, j + 1))) = true) /\
    (Not (tilePar (y (i, j)) = tilePar (y (i, j + 1))) ->
      vPhaseFlipOk (tilePhase (y (i, j))) (tilePhase (y (i, j + 1))) = true) := by
  have ht1 := tile13_of_proj_eq h1
  have ht2 := tile13_of_proj_eq h2
  have hv := (hy (i, j)).2
  have hpos : posAdd (i, j) (0, 1) = (i, j + 1) := by
    apply Prod.ext <;> dsimp only [posAdd] <;> omega
  rw [hpos, ht1, ht2] at hv
  simp only [vOk13, Bool.and_eq_true, beq_self_eq_true, true_and] at hv
  constructor
  . intro heq
    have hb : (tilePar (y (i, j)) == tilePar (y (i, j + 1))) = true := beq_iff_eq.mpr heq
    rw [hb] at hv; exact hv
  . intro hne
    have hb : (tilePar (y (i, j)) == tilePar (y (i, j + 1))) = false := by
      cases hp1 : tilePar (y (i, j)) <;> cases hp2 : tilePar (y (i, j + 1)) <;>
        first | rfl | exact False.elim (hne (by rw [hp1, hp2]))
    rw [hb] at hv; exact hv

/-- Horizontal parity is constant across a uniform-color strip `[x0, x0 + w)`. -/
theorem strip_row_par_const {y : Config2D Tile13} (hy : IsValidTile13 y) {c : Bool}
    {x0 j : Int} {w : Nat}
    (hstrip : forall u : Nat, u < w ->
      proj13 (y (x0 + (u : Int), j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (u : Nat) (hu : u < w) :
    tilePar (y (x0 + (u : Int), j)) = tilePar (y (x0, j)) := by
  induction u with
  | zero =>
    have h0 : x0 + ((0 : Nat) : Int) = x0 := by omega
    rw [h0]
  | succ u ih =>
    have hprev := ih (by omega)
    have hstep := strip_row_step hy (hstrip u (by omega)) (by
      have hcast : x0 + ((u + 1 : Nat) : Int) = (x0 + (u : Int)) + 1 := by omega
      rw [<- hcast]; exact hstrip (u + 1) hu)
    have hcast : x0 + ((u + 1 : Nat) : Int) = (x0 + (u : Int)) + 1 := by omega
    rw [hcast, <- hstep.1, hprev]

/-- In any row of a bounded strip `[x0, x0 + w)` (`w >= 1`) whose left endpoint is in
`{up, diag}` and right endpoint is in `{diag, down}`, there is a unique diagonal index
`k < w` where the phase equals `diag`, with `up` strictly left of `k` and `down` strictly
right of `k`. -/
theorem strip_row_diag_unique {y : Config2D Tile13} (hy : IsValidTile13 y) {c : Bool}
    {x0 j : Int} {w : Nat} (hw : 1 <= w)
    (hstrip : forall u : Nat, u < w ->
      proj13 (y (x0 + (u : Int), j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (hleft : isUpOrDiag (tilePhase (y (x0, j))) = true)
    (hright : isDiagOrDown (tilePhase (y (x0 + ((w - 1 : Nat) : Int), j))) = true) :
    exists k : Nat, k < w /\
      (forall u : Nat, u < w ->
        (u < k -> tilePhase (y (x0 + (u : Int), j)) = Phase3.up) /\
        (u = k -> tilePhase (y (x0 + (u : Int), j)) = Phase3.diag) /\
        (k < u -> tilePhase (y (x0 + (u : Int), j)) = Phase3.down)) := by
  have hstep : forall u : Nat, u + 1 < w ->
      hPhaseOk (tilePhase (y (x0 + (u : Int), j)))
               (tilePhase (y (x0 + ((u + 1 : Nat) : Int), j))) = true := by
    intro u hu
    have hcast : x0 + ((u + 1 : Nat) : Int) = (x0 + (u : Int)) + 1 := by omega
    rw [hcast]
    exact (strip_row_step hy (hstrip u (by omega)) (by rw [<- hcast]; exact hstrip (u + 1) hu)).2
  have hex : exists t : Nat, t <= w - 1 /\ Not (tilePhase (y (x0 + (t : Int), j)) = Phase3.up) := by
    refine Exists.intro (w - 1) (And.intro (Nat.le_refl _) ?_)
    intro hup
    rw [hup] at hright; cases hright
  have hleast := exists_least_nat_le
    (fun t => Not (tilePhase (y (x0 + (t : Int), j)) = Phase3.up)) (w - 1) hex
  cases hleast with | intro k hk =>
  have hk_lt : k < w := by omega
  have hbefore : forall u : Nat, u < k -> tilePhase (y (x0 + (u : Int), j)) = Phase3.up := by
    intro u hu
    have hnot := hk.2.2 u hu
    cases hp : tilePhase (y (x0 + (u : Int), j))
    . rfl
    . exact False.elim (hnot (fun heq => by rw [hp] at heq; cases heq))
    . exact False.elim (hnot (fun heq => by rw [hp] at heq; cases heq))
  have hdiag : tilePhase (y (x0 + (k : Int), j)) = Phase3.diag := by
    cases k with
    | zero =>
      have h0 : x0 + ((0 : Nat) : Int) = x0 := by omega
      have hne := hk.2.1
      rw [h0] at hne |-
      cases hp : tilePhase (y (x0, j))
      . exact False.elim (hne hp)
      . rfl
      . rw [hp] at hleft; cases hleft
    | succ k' =>
      have hprev := hbefore k' (by omega)
      have hs := hstep k' (by omega)
      rw [hprev] at hs
      have hne := hk.2.1
      cases hp : tilePhase (y (x0 + ((k' + 1 : Nat) : Int), j))
      . exact False.elim (hne hp)
      . rfl
      . rw [hp] at hs; cases hs
  have hafter : forall d : Nat, k + 1 + d < w ->
      tilePhase (y (x0 + ((k + 1 + d : Nat) : Int), j)) = Phase3.down := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hs := hstep k (by omega)
      rw [hdiag] at hs
      have hadd : k + 1 + 0 = k + 1 := by omega
      rw [hadd]
      cases hp : tilePhase (y (x0 + ((k + 1 : Nat) : Int), j))
      . rw [hp] at hs; cases hs
      . rw [hp] at hs; cases hs
      . rfl
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hs := hstep (k + 1 + d) (by omega)
      rw [hprev] at hs
      have hadd : k + 1 + (d + 1) = (k + 1 + d) + 1 := by omega
      rw [hadd]
      cases hp : tilePhase (y (x0 + (((k + 1 + d) + 1 : Nat) : Int), j))
      . rw [hp] at hs; cases hs
      . rw [hp] at hs; cases hs
      . rfl
  refine Exists.intro k (And.intro hk_lt ?_)
  intro u hu
  refine And.intro (hbefore u) (And.intro (fun heq => by rw [heq]; exact hdiag) ?_)
  intro hgt
  have hrepr : u = k + 1 + (u - (k + 1)) := by omega
  rw [hrepr]
  exact hafter (u - (k + 1)) (by omega)

/-- Exact vertical transition law for the diagonal index `k(j)` and row parity `P(j)`
inside a bounded uniform-color strip of width `w >= 1`. -/
theorem strip_diag_step {y : Config2D Tile13} (hy : IsValidTile13 y) {c : Bool}
    {x0 j : Int} {w k1 k2 : Nat} (hw : 1 <= w) (hk1 : k1 < w) (hk2 : k2 < w)
    (hstrip1 : forall u : Nat, u < w ->
      proj13 (y (x0 + (u : Int), j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (hstrip2 : forall u : Nat, u < w ->
      proj13 (y (x0 + (u : Int), j + 1)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (hrow1 : forall u : Nat, u < w ->
      (u < k1 -> tilePhase (y (x0 + (u : Int), j)) = Phase3.up) /\
      (u = k1 -> tilePhase (y (x0 + (u : Int), j)) = Phase3.diag) /\
      (k1 < u -> tilePhase (y (x0 + (u : Int), j)) = Phase3.down))
    (hrow2 : forall u : Nat, u < w ->
      (u < k2 -> tilePhase (y (x0 + (u : Int), j + 1)) = Phase3.up) /\
      (u = k2 -> tilePhase (y (x0 + (u : Int), j + 1)) = Phase3.diag) /\
      (k2 < u -> tilePhase (y (x0 + (u : Int), j + 1)) = Phase3.down)) :
    (tilePar (y (x0, j)) = tilePar (y (x0, j + 1)) -> k1 + 1 < w /\ k2 = k1 + 1) /\
    (Not (tilePar (y (x0, j)) = tilePar (y (x0, j + 1))) -> k1 = w - 1 /\ k2 = 0) := by
  have hcol : forall u : Nat, u < w ->
      (tilePar (y (x0, j)) = tilePar (y (x0, j + 1)) ->
        vPhaseSameOk (tilePhase (y (x0 + (u : Int), j)))
                     (tilePhase (y (x0 + (u : Int), j + 1))) = true) /\
      (Not (tilePar (y (x0, j)) = tilePar (y (x0, j + 1))) ->
        vPhaseFlipOk (tilePhase (y (x0 + (u : Int), j)))
                     (tilePhase (y (x0 + (u : Int), j + 1))) = true) := by
    intro u hu
    have hpar1 := strip_row_par_const hy hstrip1 u hu
    have hpar2 := strip_row_par_const hy hstrip2 u hu
    have hs := strip_col_step hy (hstrip1 u hu) (hstrip2 u hu)
    rw [hpar1, hpar2] at hs
    exact hs
  constructor
  . intro hsame
    have h1 := (hcol k1 hk1).1 hsame
    rw [(hrow1 k1 hk1).2.1 rfl] at h1
    have hlt : k1 < k2 := by
      by_cases hcmp : k1 < k2
      . exact hcmp
      . by_cases heq : k1 = k2
        . rw [(hrow2 k1 hk1).2.1 heq] at h1; cases h1
        . rw [(hrow2 k1 hk1).2.2 (by omega)] at h1; cases h1
    have hk1_lt : k1 + 1 < w := by omega
    have heq : k2 = k1 + 1 := by
      by_cases hgt : k1 + 1 < k2
      . have h2 := (hcol (k1 + 1) hk1_lt).1 hsame
        rw [(hrow1 (k1 + 1) hk1_lt).2.2 (by omega), (hrow2 (k1 + 1) hk1_lt).1 hgt] at h2
        cases h2
      . omega
    exact And.intro hk1_lt heq
  . intro hflip
    have hk1_max : k1 = w - 1 := by
      by_cases hlt : k1 + 1 < w
      . have h2 := (hcol (k1 + 1) hlt).2 hflip
        rw [(hrow1 (k1 + 1) hlt).2.2 (by omega)] at h2
        cases hp : tilePhase (y (x0 + ((k1 + 1 : Nat) : Int), j + 1)) <;>
          rw [hp] at h2 <;> cases h2
      . omega
    have hk2_zero : k2 = 0 := by
      by_cases hgt : 0 < k2
      . have h0 := (hcol 0 (by omega)).2 hflip
        rw [(hrow2 0 (by omega)).1 hgt] at h0
        cases hp : tilePhase (y (x0 + ((0 : Nat) : Int), j)) <;>
          rw [hp] at h0 <;> cases h0
      . omega
    exact And.intro hk1_max hk2_zero

/-- Starting from a row `j0` where a bounded strip of width `w >= 1` has diagonal index
`0`, the first vertical parity flip occurs at exact offset `w - 1`. -/
theorem strip_first_flip_at_width {y : Config2D Tile13} (hy : IsValidTile13 y) {c : Bool}
    {x0 j0 : Int} {w : Nat} (hw : 1 <= w)
    (hstrip : forall (j : Int) (u : Nat), u < w ->
      proj13 (y (x0 + (u : Int), j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (hleft : forall j : Int, isUpOrDiag (tilePhase (y (x0, j))) = true)
    (hright : forall j : Int, isDiagOrDown (tilePhase (y (x0 + ((w - 1 : Nat) : Int), j))) = true)
    (hzero : tilePhase (y (x0, j0)) = Phase3.diag) :
    (forall t : Nat, t + 1 < w ->
      tilePar (y (x0, j0 + (t : Int))) = tilePar (y (x0, j0 + (t : Int) + 1))) /\
    Not (tilePar (y (x0, j0 + ((w - 1 : Nat) : Int))) =
         tilePar (y (x0, j0 + ((w - 1 : Nat) : Int) + 1))) := by
  let diagOf : Int -> Nat := fun j =>
    Classical.choose (strip_row_diag_unique hy hw (hstrip j) (hleft j) (hright j))
  have hdiagSpec : forall j : Int,
      diagOf j < w /\
      (forall u : Nat, u < w ->
        (u < diagOf j -> tilePhase (y (x0 + (u : Int), j)) = Phase3.up) /\
        (u = diagOf j -> tilePhase (y (x0 + (u : Int), j)) = Phase3.diag) /\
        (diagOf j < u -> tilePhase (y (x0 + (u : Int), j)) = Phase3.down)) := fun j =>
    Classical.choose_spec (strip_row_diag_unique hy hw (hstrip j) (hleft j) (hright j))
  have hd0 : diagOf j0 = 0 := by
    by_cases hpos : 0 < diagOf j0
    . have hup := ((hdiagSpec j0).2 0 (by omega)).1 hpos
      have h0 : x0 + ((0 : Nat) : Int) = x0 := by omega
      rw [h0, hzero] at hup; cases hup
    . omega
  have hind : forall t : Nat, t < w -> diagOf (j0 + (t : Int)) = t := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : j0 + ((0 : Nat) : Int) = j0 := by omega
      rw [h0]; exact hd0
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hst := strip_diag_step hy hw (hdiagSpec (j0 + (t : Int))).1
        (hdiagSpec (j0 + (t : Int) + 1)).1 (hstrip _) (hstrip _)
        (hdiagSpec _).2 (hdiagSpec _).2
      have hcast : j0 + ((t + 1 : Nat) : Int) = j0 + (t : Int) + 1 := by omega
      rw [hcast]
      by_cases hpar : tilePar (y (x0, j0 + (t : Int))) = tilePar (y (x0, j0 + (t : Int) + 1))
      . rw [(hst.1 hpar).2, hprev]
      . have hmax := (hst.2 hpar).1
        rw [hprev] at hmax
        omega
  constructor
  . intro t ht
    have hst := strip_diag_step hy hw (hdiagSpec (j0 + (t : Int))).1
      (hdiagSpec (j0 + (t : Int) + 1)).1 (hstrip _) (hstrip _)
      (hdiagSpec _).2 (hdiagSpec _).2
    by_cases hpar : tilePar (y (x0, j0 + (t : Int))) = tilePar (y (x0, j0 + (t : Int) + 1))
    . exact hpar
    . have hmax := (hst.2 hpar).1
      rw [hind t (by omega)] at hmax
      omega
  . intro hpar
    have hst := strip_diag_step hy hw (hdiagSpec (j0 + ((w - 1 : Nat) : Int))).1
      (hdiagSpec (j0 + ((w - 1 : Nat) : Int) + 1)).1 (hstrip _) (hstrip _)
      (hdiagSpec _).2 (hdiagSpec _).2
    have hlt := (hst.1 hpar).1
    rw [hind (w - 1) (by omega)] at hlt
    omega

/-- Every bounded strip of width `w >= 1` experiences a parity flip at some row `j0 - 1 -> j0`
where row `j0` begins with phase `diag`. -/
theorem strip_exists_flip_row {y : Config2D Tile13} (hy : IsValidTile13 y) {c : Bool}
    {x0 : Int} {w : Nat} (hw : 1 <= w)
    (hstrip : forall (j : Int) (u : Nat), u < w ->
      proj13 (y (x0 + (u : Int), j)) = if c then Fin.mk 2 (by omega) else Fin.mk 1 (by omega))
    (hleft : forall j : Int, isUpOrDiag (tilePhase (y (x0, j))) = true)
    (hright : forall j : Int, isDiagOrDown (tilePhase (y (x0 + ((w - 1 : Nat) : Int), j))) = true) :
    exists j0 : Int,
      Not (tilePar (y (x0, j0 - 1)) = tilePar (y (x0, j0))) /\
      tilePhase (y (x0, j0)) = Phase3.diag := by
  let diagOf : Int -> Nat := fun j =>
    Classical.choose (strip_row_diag_unique hy hw (hstrip j) (hleft j) (hright j))
  have hdiagSpec : forall j : Int,
      diagOf j < w /\
      (forall u : Nat, u < w ->
        (u < diagOf j -> tilePhase (y (x0 + (u : Int), j)) = Phase3.up) /\
        (u = diagOf j -> tilePhase (y (x0 + (u : Int), j)) = Phase3.diag) /\
        (diagOf j < u -> tilePhase (y (x0 + (u : Int), j)) = Phase3.down)) := fun j =>
    Classical.choose_spec (strip_row_diag_unique hy hw (hstrip j) (hleft j) (hright j))
  let k0 := diagOf 0
  have hk0 : k0 < w := (hdiagSpec 0).1
  have hind : forall t : Nat, k0 + t < w -> diagOf (t : Int) = k0 + t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hst := strip_diag_step hy hw (hdiagSpec (t : Int)).1 (hdiagSpec ((t : Int) + 1)).1
        (hstrip _) (hstrip _) (hdiagSpec _).2 (hdiagSpec _).2
      have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      rw [hcast]
      by_cases hpar : tilePar (y (x0, (t : Int))) = tilePar (y (x0, (t : Int) + 1))
      . rw [(hst.1 hpar).2, hprev]; omega
      . have hmax := (hst.2 hpar).1
        rw [hprev] at hmax
        omega
  let jpre : Int := ((w - 1 - k0 : Nat) : Int)
  have hdpre : diagOf jpre = w - 1 := by
    have hlt : k0 + (w - 1 - k0) < w := by omega
    have heq := hind (w - 1 - k0) hlt
    dsimp only [jpre]
    rw [heq]
    omega
  have hst := strip_diag_step hy hw (hdiagSpec jpre).1 (hdiagSpec (jpre + 1)).1
    (hstrip _) (hstrip _) (hdiagSpec _).2 (hdiagSpec _).2
  have hflip : Not (tilePar (y (x0, jpre)) = tilePar (y (x0, jpre + 1))) := by
    intro hpar
    have hlt := (hst.1 hpar).1
    rw [hdpre] at hlt
    omega
  have hdnext : diagOf (jpre + 1) = 0 := (hst.2 hflip).2
  have hdiag0 := ((hdiagSpec (jpre + 1)).2 0 (by omega)).2.1 hdnext.symm
  have h0 : x0 + ((0 : Nat) : Int) = x0 := by omega
  rw [h0] at hdiag0
  refine Exists.intro (jpre + 1) (And.intro ?_ hdiag0)
  have hsub : (jpre + 1) - 1 = jpre := by omega
  rw [hsub]
  exact hflip

/-- If `wordAB a b` (`a >= 1, b >= 1`) belongs to `EqBlocks1D`, then `a = b`. -/
theorem eqBlocks1D_wordAB_eq (a b : Nat) (ha : 1 <= a) (hb : 1 <= b)
    (hmem : EqBlocks1D (wordAB a b)) : a = b := by
  cases hmem with | intro y hy =>
  have hval := hy.1
  have hproj := hy.2
  have hstrip1 : forall (j : Int) (u : Nat), u < a ->
      proj13 (y (0 + (u : Int), j)) = if false then Fin.mk 2 (by omega) else Fin.mk 1 (by omega) := by
    intro j u hu
    rw [hproj (0 + (u : Int), j)]
    dsimp only [wordAB]
    have hc : (decide (0 <= (0 : Int) + (u : Int)) &&
        decide ((0 : Int) + (u : Int) < (a : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hc]; rfl
  have hstrip2 : forall (j : Int) (u : Nat), u < b ->
      proj13 (y ((a : Int) + (u : Int), j)) =
        if true then Fin.mk 2 (by omega) else Fin.mk 1 (by omega) := by
    intro j u hu
    rw [hproj ((a : Int) + (u : Int), j)]
    dsimp only [wordAB]
    have hc1 : (decide (0 <= (a : Int) + (u : Int)) &&
        decide ((a : Int) + (u : Int) < (a : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc2 : (decide ((a : Int) <= (a : Int) + (u : Int)) &&
        decide ((a : Int) + (u : Int) < ((a + b : Nat) : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hc1, hc2]; rfl
  have hzero_left : forall j : Int, y (-1, j) = Tile13.zero := by
    intro j
    have hp := hproj (-1, j)
    dsimp only [wordAB] at hp
    have hc1 : (decide ((0 : Int) <= -1) && decide ((-1 : Int) < (a : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc2 : (decide ((a : Int) <= -1) &&
        decide ((-1 : Int) < ((a + b : Nat) : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hc1, hc2] at hp
    cases ht : y (-1, j) with
    | zero => rfl
    | blk c ph par =>
      rw [ht] at hp
      cases c <;> simp only [proj13] at hp <;> cases hp
  have hzero_right : forall j : Int, y (((a + b : Nat) : Int), j) = Tile13.zero := by
    intro j
    have hp := hproj (((a + b : Nat) : Int), j)
    dsimp only [wordAB] at hp
    have hc1 : (decide (0 <= ((a + b : Nat) : Int)) &&
        decide (((a + b : Nat) : Int) < (a : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc2 : (decide ((a : Int) <= ((a + b : Nat) : Int)) &&
        decide (((a + b : Nat) : Int) < ((a + b : Nat) : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hc1, hc2] at hp
    cases ht : y (((a + b : Nat) : Int), j) with
    | zero => rfl
    | blk c ph par =>
      rw [ht] at hp
      cases c <;> simp only [proj13] at hp <;> cases hp
  have hleft1 : forall j : Int, isUpOrDiag (tilePhase (y (0, j))) = true := by
    intro j
    have hh := (hval (-1, j)).1
    have hpos : posAdd (-1, j) (1, 0) = (0, j) := by
      simp only [posAdd, Prod.mk.injEq]; exact And.intro (by omega) (by omega)
    have ht1 : y (0, j) = Tile13.blk false (tilePhase (y (0, j))) (tilePar (y (0, j))) := by
      have h0 := hstrip1 j 0 (by omega)
      have hz : (0 : Int) + ((0 : Nat) : Int) = 0 := by omega
      rw [hz] at h0
      exact tile13_of_proj_eq h0
    rw [hpos, hzero_left j, ht1] at hh
    exact hh
  have hmid : forall j : Int,
      tilePar (y (0 + ((a - 1 : Nat) : Int), j)) = tilePar (y ((a : Int), j)) /\
      isDiagOrDown (tilePhase (y (0 + ((a - 1 : Nat) : Int), j))) = true /\
      isUpOrDiag (tilePhase (y ((a : Int), j))) = true := by
    intro j
    have hh := (hval (0 + ((a - 1 : Nat) : Int), j)).1
    have hpos : posAdd (0 + ((a - 1 : Nat) : Int), j) (1, 0) = ((a : Int), j) := by
      simp only [posAdd, Prod.mk.injEq]; exact And.intro (by omega) (by omega)
    have ht1 := tile13_of_proj_eq (hstrip1 j (a - 1) (by omega))
    have ht2 : y ((a : Int), j) =
        Tile13.blk true (tilePhase (y ((a : Int), j))) (tilePar (y ((a : Int), j))) := by
      have h0 := hstrip2 j 0 (by omega)
      have hz : (a : Int) + ((0 : Nat) : Int) = (a : Int) := by omega
      rw [hz] at h0
      exact tile13_of_proj_eq h0
    rw [hpos, ht1, ht2] at hh
    simp only [hOk13, Bool.and_eq_true, beq_iff_eq] at hh
    exact And.intro hh.1.1 (And.intro hh.1.2 hh.2)
  have hright1 : forall j : Int,
      isDiagOrDown (tilePhase (y (0 + ((a - 1 : Nat) : Int), j))) = true :=
    fun j => (hmid j).2.1
  have hleft2 : forall j : Int, isUpOrDiag (tilePhase (y ((a : Int), j))) = true :=
    fun j => (hmid j).2.2
  have hright2 : forall j : Int,
      isDiagOrDown (tilePhase (y ((a : Int) + ((b - 1 : Nat) : Int), j))) = true := by
    intro j
    have hh := (hval ((a : Int) + ((b - 1 : Nat) : Int), j)).1
    have hpos : posAdd ((a : Int) + ((b - 1 : Nat) : Int), j) (1, 0) = (((a + b : Nat) : Int), j) := by
      simp only [posAdd, Prod.mk.injEq]; exact And.intro (by omega) (by omega)
    have ht1 := tile13_of_proj_eq (hstrip2 j (b - 1) (by omega))
    rw [hpos, ht1, hzero_right j] at hh
    exact hh
  have hpar_eq : forall j : Int, tilePar (y (0, j)) = tilePar (y ((a : Int), j)) := by
    intro j
    have h1 := strip_row_par_const hval (hstrip1 j) (a - 1) (by omega)
    rw [<- h1]
    exact (hmid j).1
  have hex1 := strip_exists_flip_row hval ha hstrip1 hleft1 hright1
  cases hex1 with | intro j0 hj0 =>
  have hflip2 : Not (tilePar (y ((a : Int), j0 - 1)) = tilePar (y ((a : Int), j0))) := by
    rw [<- hpar_eq (j0 - 1), <- hpar_eq j0]
    exact hj0.1
  have hdiag2_pre :=
    strip_row_diag_unique hval hb (hstrip2 (j0 - 1)) (hleft2 (j0 - 1)) (hright2 (j0 - 1))
  have hdiag2_cur :=
    strip_row_diag_unique hval hb (hstrip2 j0) (hleft2 j0) (hright2 j0)
  cases hdiag2_pre with | intro k2p hk2p =>
  cases hdiag2_cur with | intro k2c hk2c =>
  have hadd : (j0 - 1) + 1 = j0 := by omega
  have hst2 := strip_diag_step hval hb hk2p.1 hk2c.1 (hstrip2 (j0 - 1))
    (by rw [hadd]; exact hstrip2 j0) hk2p.2 (by rw [hadd]; exact hk2c.2)
  rw [hadd] at hst2
  have hk2_zero : k2c = 0 := (hst2.2 hflip2).2
  have hzero2 : tilePhase (y ((a : Int), j0)) = Phase3.diag := by
    have h0 := (hk2c.2 0 (by omega)).2.1 hk2_zero.symm
    have hz : (a : Int) + ((0 : Nat) : Int) = (a : Int) := by omega
    rw [hz] at h0
    exact h0
  have hp1 := strip_first_flip_at_width hval ha hstrip1 hleft1 hright1 hj0.2
  have hp2 := strip_first_flip_at_width hval hb hstrip2 hleft2 hright2 hzero2
  by_cases hlt : a < b
  . have hsame := hp2.1 (a - 1) (by omega)
    rw [<- hpar_eq, <- hpar_eq] at hsame
    exact False.elim (hp1.2 hsame)
  . by_cases hgt : b < a
    . have hsame := hp1.1 (b - 1) (by omega)
      rw [hpar_eq, hpar_eq] at hsame
      exact False.elim (hp2.2 hsame)
    . omega

/-- `EqBlocks1D` is not a one-dimensional sofic subshift (pumping on `m + 1` equal-block
walks). -/
theorem eqBlocks1D_not_isSofic1D : Not (IsSofic1D EqBlocks1D) := by
  intro hsof
  cases hsof with | intro m hm =>
  cases hm with | intro hOk hhOk =>
  cases hhOk with | intro pi hpi =>
  have hex : forall t : Fin (m + 1),
      exists r : Config1D (Fin m),
        (forall i : Int, hOk (r i) (r (i + 1)) = true) /\
        (forall i : Int, pi (r i) = wordAB (t.1 + 1) (t.1 + 1) i) := fun t =>
    (hpi (wordAB (t.1 + 1) (t.1 + 1))).mp (eqBlocks1D_wordAB_self (t.1 + 1) (by omega))
  let walkOf : Fin (m + 1) -> Config1D (Fin m) := fun t => Classical.choose (hex t)
  have hwalkOk : forall t : Fin (m + 1), forall i : Int,
      hOk (walkOf t i) (walkOf t (i + 1)) = true := fun t => (Classical.choose_spec (hex t)).1
  have hwalkLab : forall t : Fin (m + 1), forall i : Int,
      pi (walkOf t i) = wordAB (t.1 + 1) (t.1 + 1) i := fun t => (Classical.choose_spec (hex t)).2
  let midState : Fin (m + 1) -> Fin m := fun t => walkOf t ((t.1 + 1 : Nat) : Int)
  have hpig := fin_pigeonhole m midState
  cases hpig with | intro s hs => cases hs with | intro t hst =>
  let a : Nat := s.1 + 1
  let b : Nat := t.1 + 1
  have hab : a < b := by omega
  have hmid : walkOf s (a : Int) = walkOf t (b : Int) := hst.2
  let rmix : Config1D (Fin m) := fun i =>
    if i < (a : Int) then walkOf s i else walkOf t (i - (a : Int) + (b : Int))
  have hmix_ok : forall i : Int, hOk (rmix i) (rmix (i + 1)) = true := by
    intro i
    dsimp only [rmix]
    by_cases h1 : i < (a : Int)
    . simp only [h1, ite_true]
      by_cases h2 : i + 1 < (a : Int)
      . simp only [h2, ite_true]
        exact hwalkOk s i
      . have heq : i + 1 = (a : Int) := by omega
        have hsub : (i + 1) - (a : Int) + (b : Int) = (b : Int) := by omega
        simp only [h2, ite_false, hsub]
        rw [<- hmid, <- heq]
        exact hwalkOk s i
    . have h2 : Not (i + 1 < (a : Int)) := by omega
      simp only [h1, h2, ite_false]
      have hsh : (i + 1) - (a : Int) + (b : Int) = (i - (a : Int) + (b : Int)) + 1 := by omega
      rw [hsh]
      exact hwalkOk t (i - (a : Int) + (b : Int))
  have hmix_lab : forall i : Int, pi (rmix i) = wordAB a b i := by
    intro i
    dsimp only [rmix]
    by_cases h1 : i < (a : Int)
    . simp only [h1, ite_true, hwalkLab s i]
      dsimp only [wordAB]
      by_cases h0 : 0 <= i
      . have hc : (decide (0 <= i) && decide (i < (a : Int))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro h0 h1
        rw [hc]; simp only [ite_true]
      . have hc1 : (decide (0 <= i) && decide (i < (a : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hc2 : (decide ((a : Int) <= i) && decide (i < ((a + a : Nat) : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hc3 : (decide ((a : Int) <= i) && decide (i < ((a + b : Nat) : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hc1, hc2, hc3]
    . simp only [h1, ite_false, hwalkLab t (i - (a : Int) + (b : Int))]
      dsimp only [wordAB]
      have hc1 : (decide (0 <= i - (a : Int) + (b : Int)) &&
          decide (i - (a : Int) + (b : Int) < (b : Int))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      have hc2 : (decide (0 <= i) && decide (i < (a : Int))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hc1, hc2]
      by_cases h2 : i < ((a + b : Nat) : Int)
      . have hc3 : (decide ((b : Int) <= i - (a : Int) + (b : Int)) &&
            decide (i - (a : Int) + (b : Int) < ((b + b : Nat) : Int))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        have hc4 : (decide ((a : Int) <= i) && decide (i < ((a + b : Nat) : Int))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [hc3, hc4]
      . have hc3 : (decide ((b : Int) <= i - (a : Int) + (b : Int)) &&
            decide (i - (a : Int) + (b : Int) < ((b + b : Nat) : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hc4 : (decide ((a : Int) <= i) && decide (i < ((a + b : Nat) : Int))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hc3, hc4]
  have hmem : EqBlocks1D (wordAB a b) :=
    (hpi (wordAB a b)).mpr (Exists.intro rmix (And.intro hmix_ok hmix_lab))
  have heq : a = b := eqBlocks1D_wordAB_eq a b (by omega) (by omega) hmem
  omega

/-- Theorem 8 (Hellouin de Menibus and Perrotin, STACS 2025): alternating plane-walking
automata define a strict subclass of two-dimensional sofic subshifts (`Alt < Sofic`). -/
theorem theorem8_alt_strict_sub_sofic :
    (forall {k : Nat} (X : Config2D (Fin k) -> Prop), InAlt X -> IsSofic2D X) /\
    (exists X : Config2D (Fin 3) -> Prop, IsSofic2D X /\ Not (InAlt X)) := by
  constructor
  . intro k X hAlt
    cases hAlt with | intro A hA =>
    have hsof := prop7_alt_subset_sofic A
    cases hsof with | intro m hm =>
    cases hm with | intro hOk hhOk =>
    cases hhOk with | intro vOk hvOk =>
    cases hvOk with | intro pi hpi =>
    refine Exists.intro m (Exists.intro hOk (Exists.intro vOk (Exists.intro pi ?_)))
    intro x
    exact Iff.trans (hA x) (hpi x)
  . refine Exists.intro (LiftSubshift EqBlocks1D) (And.intro lift_eqBlocks1D_isSofic2D ?_)
    intro hAlt
    exact eqBlocks1D_not_isSofic1D (lemma10_lift_alt_implies_sofic1d EqBlocks1D hAlt)

end PNP.HellouinP25SoficStrictnessCore

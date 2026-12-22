/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HellouinP25PlaneWalkingCore

/-!
# Sunny Side Up Separation (`X_ssu in Pi_1 \ Sigma_1`)

This module formalizes Section 4.2 (Definition 16, Proposition 17, and Proposition 18) of
Benjamin Hellouin de Menibus and Pacome Perrotin, *"Subshifts Defined by Nondeterministic
and Alternating Plane-Walking Automata"*, STACS 2025, LIPIcs Vol. 327, Article 48,
pp. 48:1-48:15 (`doi:10.4230/LIPIcs.STACS.2025.48`).

## Contents

1. **Sunny Side Up Subshift and Repaired Universal Automaton (Definition 16, Proposition 17):**
   - `X_ssu`: two-dimensional binary configurations with at most one symbol `1`.
   - `fig2PWA`: 11-state universal (`Pi_1`) plane-walking automaton repairing the four missing
     perpendicular transitions into the rejecting `1`-sink in Figure 2 of STACS 2025, together
     with the full equivalence `prop17_xssu_in_pi1`.
   - `fig2LiteralPWA` and `fig2_literal_defect_witness`: formal negative control showing that
     omitting the four perpendicular sink transitions causes the literal Figure 2 diagram to
     erroneously accept the two-ones diagonal configuration `{(0, 0), (-1, 1)}`.
2. **Pure-Integer Band Geometry and Coordinate-Monotone Pumping:**
   - Exact integer positive-ray bands `InPosBand` and full line bands `InLineBand`, algebraic
     determinant bounds, and finite-band avoidance by explicit integer coordinates.
   - Coordinate-monotone pumping for existential infinite branches on the single-one
     configuration `cfgOne` using `discrete_ivt_last` and `fin_pigeonhole`.
3. **Zero-Walk Cycle Excision and Proposition 18 (`prop18_xssu_not_in_sigma1`):**
   - Bounded-length cycle excision on `cfgZero` walks showing that when all bounded `S_0`
     cycle vectors are colinear to a direction `v0`, every `S_0` walk stays within a fixed
     integer band around `v0`.
   - Two-case proof (colinear `P_0` versus two non-colinear vectors `va, vb` in `P_0`)
     producing a two-ones configuration `cfgTwo p` accepted by any `Sigma_1` automaton that
     accepts `X_ssu`.
-/

namespace PNP.HellouinP25SunnySideUpSeparationCore

open PNP.HellouinP25PlaneWalkingCore

/-! ## Section 1: Definition 16, Repaired Figure 2, and Proposition 17 -/

/-- The sunny side up subshift `X_ssu`: binary two-dimensional configurations containing at
most one position labeled `1` (Definition 16). -/
def X_ssu (x : Config2D (Fin 2)) : Prop :=
  forall p q : Pos, x p = Fin.mk 1 (by omega) -> x q = Fin.mk 1 (by omega) -> p = q

/-- Eleven states of the Figure 2 universal automaton for `X_ssu`. -/
inductive Fig2State where
  -- Initial state for symbol `0` (accepting self-loop).
  | init0
  -- Initial state for symbol `1` (universal split into four quadrants and four neighbors).
  | init1
  -- Middle row: marching west along `y = 0, x < 0`, branching north.
  | midL
  -- Middle row: marching south along `x = 0, y < 0`, branching west.
  | midD
  -- Middle row: marching east along `y = 0, x > 0`, branching south.
  | midR
  -- Middle row: marching north along `x = 0, y > 0`, branching east.
  | midU
  -- Bottom row: marching north in quadrant `x < 0, y > 0`.
  | botLU
  -- Bottom row: marching west in quadrant `x < 0, y < 0`.
  | botDL
  -- Bottom row: marching south in quadrant `x > 0, y < 0`.
  | botRD
  -- Bottom row: marching east in quadrant `x > 0, y > 0`.
  | botUR
  -- Central rejecting dead-end sink labeled `1` with no outgoing edges.
  | sink
  deriving DecidableEq, Repr

/-- Finite bijection encoding `Fig2State` into `Fin 11`. -/
def fig2StateBij : FinBij Fig2State where
  card := 11
  toFin := fun s => match s with
    | Fig2State.init0 => Fin.mk 0 (by omega)
    | Fig2State.init1 => Fin.mk 1 (by omega)
    | Fig2State.midL  => Fin.mk 2 (by omega)
    | Fig2State.midD  => Fin.mk 3 (by omega)
    | Fig2State.midR  => Fin.mk 4 (by omega)
    | Fig2State.midU  => Fin.mk 5 (by omega)
    | Fig2State.botLU => Fin.mk 6 (by omega)
    | Fig2State.botDL => Fin.mk 7 (by omega)
    | Fig2State.botRD => Fin.mk 8 (by omega)
    | Fig2State.botUR => Fin.mk 9 (by omega)
    | Fig2State.sink  => Fin.mk 10 (by omega)
  ofFin := fun i => match i.1 with
    | 0 => Fig2State.init0
    | 1 => Fig2State.init1
    | 2 => Fig2State.midL
    | 3 => Fig2State.midD
    | 4 => Fig2State.midR
    | 5 => Fig2State.midU
    | 6 => Fig2State.botLU
    | 7 => Fig2State.botDL
    | 8 => Fig2State.botRD
    | 9 => Fig2State.botUR
    | _ => Fig2State.sink
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun i => by
    cases i with | mk v hv =>
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
    | 10, _ => rfl

/-- Symbol label of each `Fig2State`. -/
def fig2Label : Fig2State -> Fin 2
  | Fig2State.init1 => Fin.mk 1 (by omega)
  | Fig2State.sink  => Fin.mk 1 (by omega)
  | _               => Fin.mk 0 (by omega)

/-- Initial `Fig2State` for each binary symbol. -/
def fig2Init (a : Fin 2) : Fig2State :=
  if a.1 = 0 then Fig2State.init0 else Fig2State.init1

/-- Label consistency for `fig2Init`. -/
theorem fig2Init_label (a : Fin 2) : fig2Label (fig2Init a) = a := by
  cases a with | mk v hv =>
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl

/-- Transition table of the repaired Figure 2 automaton, including the four perpendicular
edges into `sink`: `(midL, sink, up)`, `(midD, sink, left)`, `(midR, sink, down)`, and
`(midU, sink, right)`. -/
def fig2Edge (u v : Fig2State) (d : Dir5) : Bool :=
  match u, v, d with
  | Fig2State.init0, Fig2State.init0, Dir5.stay  => true
  | Fig2State.init1, Fig2State.midL,  Dir5.left  => true
  | Fig2State.init1, Fig2State.midD,  Dir5.down  => true
  | Fig2State.init1, Fig2State.midR,  Dir5.right => true
  | Fig2State.init1, Fig2State.midU,  Dir5.up    => true
  | Fig2State.init1, Fig2State.sink,  Dir5.left  => true
  | Fig2State.init1, Fig2State.sink,  Dir5.down  => true
  | Fig2State.init1, Fig2State.sink,  Dir5.right => true
  | Fig2State.init1, Fig2State.sink,  Dir5.up    => true
  | Fig2State.midL,  Fig2State.midL,  Dir5.left  => true
  | Fig2State.midL,  Fig2State.botLU, Dir5.up    => true
  | Fig2State.midL,  Fig2State.sink,  Dir5.left  => true
  | Fig2State.midL,  Fig2State.sink,  Dir5.up    => true
  | Fig2State.midD,  Fig2State.midD,  Dir5.down  => true
  | Fig2State.midD,  Fig2State.botDL, Dir5.left  => true
  | Fig2State.midD,  Fig2State.sink,  Dir5.down  => true
  | Fig2State.midD,  Fig2State.sink,  Dir5.left  => true
  | Fig2State.midR,  Fig2State.midR,  Dir5.right => true
  | Fig2State.midR,  Fig2State.botRD, Dir5.down  => true
  | Fig2State.midR,  Fig2State.sink,  Dir5.right => true
  | Fig2State.midR,  Fig2State.sink,  Dir5.down  => true
  | Fig2State.midU,  Fig2State.midU,  Dir5.up    => true
  | Fig2State.midU,  Fig2State.botUR, Dir5.right => true
  | Fig2State.midU,  Fig2State.sink,  Dir5.up    => true
  | Fig2State.midU,  Fig2State.sink,  Dir5.right => true
  | Fig2State.botLU, Fig2State.botLU, Dir5.up    => true
  | Fig2State.botLU, Fig2State.sink,  Dir5.up    => true
  | Fig2State.botDL, Fig2State.botDL, Dir5.left  => true
  | Fig2State.botDL, Fig2State.sink,  Dir5.left  => true
  | Fig2State.botRD, Fig2State.botRD, Dir5.down  => true
  | Fig2State.botRD, Fig2State.sink,  Dir5.down  => true
  | Fig2State.botUR, Fig2State.botUR, Dir5.right => true
  | Fig2State.botUR, Fig2State.sink,  Dir5.right => true
  | _, _, _ => false

/-- Repaired 11-state universal (`Pi_1`) plane-walking automaton recognizing `X_ssu`. -/
def fig2PWA : AltPWA (Fin 2) :=
  AltPWA.ofFinBij fig2StateBij fig2Label (fun _ => Quant.fa) fig2Init fig2Init_label fig2Edge

/-- `fig2PWA` is a `Pi_1` (purely universal) plane-walking automaton. -/
theorem fig2PWA_isPi1 : IsPi1PWA fig2PWA := fun _ => rfl

/-- Helper: every `Fin 2` value not equal to `1` equals `0`. -/
theorem fin2_eq_zero_of_ne_one {a : Fin 2} (h : Not (a = Fin.mk 1 (by omega))) :
    a = Fin.mk 0 (by omega) := by
  cases a with | mk v hv =>
  match v, hv with
  | 0, _ => rfl
  | 1, _ => exact False.elim (h rfl)

/-- Helper: strict quadrant invariant guaranteeing that `fig2PWA` never hits `sink` when
`x` has at most one `1` (at `p0`). -/
def fig2Inv (p0 : Pos) (q : Pos) (s : Fig2State) : Prop :=
  match s with
  | Fig2State.init0 => False
  | Fig2State.init1 => q = p0
  | Fig2State.midL  => q.1 < p0.1 /\ q.2 = p0.2
  | Fig2State.midD  => q.1 = p0.1 /\ q.2 < p0.2
  | Fig2State.midR  => p0.1 < q.1 /\ q.2 = p0.2
  | Fig2State.midU  => q.1 = p0.1 /\ p0.2 < q.2
  | Fig2State.botLU => q.1 < p0.1 /\ p0.2 < q.2
  | Fig2State.botDL => q.1 < p0.1 /\ q.2 < p0.2
  | Fig2State.botRD => p0.1 < q.1 /\ q.2 < p0.2
  | Fig2State.botUR => p0.1 < q.1 /\ p0.2 < q.2
  | Fig2State.sink  => False

/-- Every position in `X_ssu` is accepted by `fig2PWA`. -/
theorem fig2PWA_accepts_of_xssu {x : Config2D (Fin 2)} (hx : X_ssu x) : Accepts fig2PWA x := by
  intro p
  cases hxp : x p with | mk v hv =>
  match v, hv with
  | 0, _ =>
    let S : Pos -> Fin fig2PWA.numStates -> Prop :=
      fun q u => u = fig2StateBij.toFin Fig2State.init0 /\ x q = Fin.mk 0 (by omega)
    apply acceptFrom_coind S _ (And.intro (by
      dsimp only [fig2PWA, AltPWA.ofFinBij]; rfl) hxp)
    intro q u hu
    rw [hu.1]
    have hlab : fig2PWA.label (fig2StateBij.toFin Fig2State.init0) = x q := by
      dsimp only [fig2PWA, AltPWA.ofFinBij]
      rw [fig2StateBij.left_inv, hu.2]; rfl
    refine And.intro hlab ?_
    dsimp only [fig2PWA, AltPWA.ofFinBij]
    refine And.intro ?_ ?_
    . refine Exists.intro (fig2StateBij.toFin Fig2State.init0) (Exists.intro Dir5.stay ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      dsimp only [Dir5.vec]; rw [posAdd_zero, hu.2]; rfl
    . intro u' d hedge hlab'
      rw [fig2StateBij.left_inv] at hedge
      cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge <;>
        simp only [fig2Edge] at hedge <;> try cases hedge
      have hu' : u' = fig2StateBij.toFin Fig2State.init0 := by
        rw [<- hs', fig2StateBij.right_inv]
      refine And.intro hu' ?_
      dsimp only [Dir5.vec]; rw [posAdd_zero]; exact hu.2
  | 1, _ =>
    have hzero : forall q : Pos, Not (q = p) -> x q = Fin.mk 0 (by omega) := by
      intro q hne
      apply fin2_eq_zero_of_ne_one
      intro h1
      exact hne (hx q p h1 hxp)
    let S : Pos -> Fin fig2PWA.numStates -> Prop :=
      fun q u => fig2Inv p q (fig2StateBij.ofFin u)
    have hinit : S p (fig2PWA.init (Fin.mk 1 (by omega))) := by
      dsimp only [S, fig2PWA, AltPWA.ofFinBij]
      rw [fig2StateBij.left_inv]
      rfl
    apply acceptFrom_coind S _ hinit
    intro q u hu
    have hinv : fig2Inv p q (fig2StateBij.ofFin u) := hu
    have hlab : fig2PWA.label u = x q := by
      dsimp only [fig2PWA, AltPWA.ofFinBij]
      cases hs : fig2StateBij.ofFin u <;> rw [hs] at hinv <;> dsimp only [fig2Inv] at hinv <;>
        try exact False.elim hinv
      . rw [hinv, hxp]; rfl
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
      . exact (hzero q (fun h => by rw [h] at hinv; omega)).symm
    refine And.intro hlab ?_
    dsimp only [fig2PWA, AltPWA.ofFinBij]
    have hstep_all : forall (u' : Fin fig2PWA.numStates) (d : Dir5),
        fig2Edge (fig2StateBij.ofFin u) (fig2StateBij.ofFin u') d = true ->
        fig2Label (fig2StateBij.ofFin u') = x (posAdd q d.vec) ->
        fig2Inv p (posAdd q d.vec) (fig2StateBij.ofFin u') := by
      intro u' d hedge hlab'
      cases hs : fig2StateBij.ofFin u <;> rw [hs] at hinv hedge <;> dsimp only [fig2Inv] at hinv <;>
        try exact False.elim hinv
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; rw [hinv]; omega
        . simp only [fig2Inv, posAdd, Dir5.vec]; rw [hinv]; omega
        . simp only [fig2Inv, posAdd, Dir5.vec]; rw [hinv]; omega
        . simp only [fig2Inv, posAdd, Dir5.vec]; rw [hinv]; omega
        . have h0 := hzero (posAdd q Dir5.right.vec) (by
            intro heq; rw [hinv] at heq
            have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
        . have h0 := hzero (posAdd q Dir5.left.vec) (by
            intro heq; rw [hinv] at heq
            have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
        . have h0 := hzero (posAdd q Dir5.up.vec) (by
            intro heq; rw [hinv] at heq
            have h1 := congrArg Prod.snd heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
        . have h0 := hzero (posAdd q Dir5.down.vec) (by
            intro heq; rw [hinv] at heq
            have h1 := congrArg Prod.snd heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.left.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
        . have h0 := hzero (posAdd q Dir5.up.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.left.vec) (by
            intro heq; have h1 := congrArg Prod.snd heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
        . have h0 := hzero (posAdd q Dir5.down.vec) (by
            intro heq; have h1 := congrArg Prod.snd heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.right.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
        . have h0 := hzero (posAdd q Dir5.down.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.right.vec) (by
            intro heq; have h1 := congrArg Prod.snd heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
        . have h0 := hzero (posAdd q Dir5.up.vec) (by
            intro heq; have h1 := congrArg Prod.snd heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.up.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.left.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.down.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2Edge] at hedge <;> try cases hedge
        . simp only [fig2Inv, posAdd, Dir5.vec]; omega
        . have h0 := hzero (posAdd q Dir5.right.vec) (by
            intro heq; have h1 := congrArg Prod.fst heq
            simp only [posAdd, Dir5.vec] at h1; omega)
          rw [h0] at hlab'; cases hlab'
    refine And.intro ?_ hstep_all
    cases hs : fig2StateBij.ofFin u <;> rw [hs] at hinv <;> dsimp only [fig2Inv] at hinv <;>
      try exact False.elim hinv
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midL) (Exists.intro Dir5.left ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.left.vec) (by
        intro heq; rw [hinv] at heq; have h1 := congrArg Prod.fst heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midL) (Exists.intro Dir5.left ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.left.vec) (by
        intro heq; have h1 := congrArg Prod.fst heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midD) (Exists.intro Dir5.down ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.down.vec) (by
        intro heq; have h1 := congrArg Prod.snd heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midR) (Exists.intro Dir5.right ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.right.vec) (by
        intro heq; have h1 := congrArg Prod.fst heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midU) (Exists.intro Dir5.up ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.up.vec) (by
        intro heq; have h1 := congrArg Prod.snd heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botLU) (Exists.intro Dir5.up ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.up.vec) (by
        intro heq; have h1 := congrArg Prod.fst heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botDL) (Exists.intro Dir5.left ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.left.vec) (by
        intro heq; have h1 := congrArg Prod.fst heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botRD) (Exists.intro Dir5.down ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.down.vec) (by
        intro heq; have h1 := congrArg Prod.fst heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botUR) (Exists.intro Dir5.right ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hzero (posAdd q Dir5.right.vec) (by
        intro heq; have h1 := congrArg Prod.fst heq
        simp only [posAdd, Dir5.vec] at h1; omega)).symm

/-- Helper: marching along a single direction `d` in a state `s` with a `0`-self-loop and a
`1`-sink transition rejects whenever a `1` lies at step `k >= 1` along `d`. -/
theorem fig2_ray_reject {x : Config2D (Fin 2)} {s : Fig2State} {d : Dir5}
    (hlab0 : fig2Label s = Fin.mk 0 (by omega))
    (hloop : fig2Edge s s d = true)
    (hsink : fig2Edge s Fig2State.sink d = true) :
    forall (k : Nat) (p : Pos),
      x p = Fin.mk 0 (by omega) ->
      x (posAdd p (posScale ((k + 1 : Nat) : Int) d.vec)) = Fin.mk 1 (by omega) ->
      Not (AcceptFrom fig2PWA x p (fig2StateBij.toFin s)) := by
  intro k
  induction k with
  | zero =>
    intro p _ h1 hacc
    have hstep := ((acceptFrom_iff fig2PWA x p (fig2StateBij.toFin s)).mp hacc).2
    dsimp only [fig2PWA, AltPWA.ofFinBij] at hstep
    have hnext := hstep.2 (fig2StateBij.toFin Fig2State.sink) d
      (by rw [fig2StateBij.left_inv, fig2StateBij.left_inv]; exact hsink)
      (by
        rw [fig2StateBij.left_inv]
        have hpos : posAdd p d.vec = posAdd p (posScale ((1 : Nat) : Int) d.vec) := by
          apply Prod.ext <;> simp only [posAdd, posScale] <;> omega
        rw [hpos, h1]; rfl)
    have hdead := ((acceptFrom_iff fig2PWA x _ _).mp hnext).2
    dsimp only [fig2PWA, AltPWA.ofFinBij] at hdead
    cases hdead.1 with | intro u' hu' => cases hu' with | intro d' hd' =>
    rw [fig2StateBij.left_inv] at hd'
    cases fig2StateBij.ofFin u' <;> cases d' <;> cases hd'.1
  | succ k ih =>
    intro p _ h1 hacc
    have hstep := ((acceptFrom_iff fig2PWA x p (fig2StateBij.toFin s)).mp hacc).2
    dsimp only [fig2PWA, AltPWA.ofFinBij] at hstep
    cases hx1 : x (posAdd p d.vec) with | mk v hv =>
    match v, hv with
    | 1, _ =>
      have hnext := hstep.2 (fig2StateBij.toFin Fig2State.sink) d
        (by rw [fig2StateBij.left_inv, fig2StateBij.left_inv]; exact hsink)
        (by rw [fig2StateBij.left_inv, hx1]; rfl)
      have hdead := ((acceptFrom_iff fig2PWA x _ _).mp hnext).2
      dsimp only [fig2PWA, AltPWA.ofFinBij] at hdead
      cases hdead.1 with | intro u' hu' => cases hu' with | intro d' hd' =>
      rw [fig2StateBij.left_inv] at hd'
      cases fig2StateBij.ofFin u' <;> cases d' <;> cases hd'.1
    | 0, _ =>
      have hnext := hstep.2 (fig2StateBij.toFin s) d
        (by rw [fig2StateBij.left_inv]; exact hloop)
        (by rw [fig2StateBij.left_inv, hx1]; exact hlab0)
      have hpos : posAdd (posAdd p d.vec) (posScale ((k + 1 : Nat) : Int) d.vec) =
          posAdd p (posScale ((k + 2 : Nat) : Int) d.vec) := by
        cases d <;> apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
      rw [<- hpos] at h1
      exact ih (posAdd p d.vec) hx1 h1 hnext

/-- Helper: marching `a` steps along `d1` in `midS` and then `b` steps along `d2` in `botS`
rejects whenever a `1` lies at offset `a * d1 + b * d2` (`a >= 1` or `b >= 1` with `a >= 1`). -/
theorem fig2_quad_reject {x : Config2D (Fin 2)} {midS botS : Fig2State} {d1 d2 : Dir5}
    (hlabM : fig2Label midS = Fin.mk 0 (by omega))
    (hlabB : fig2Label botS = Fin.mk 0 (by omega))
    (hinitM : fig2Edge Fig2State.init1 midS d1 = true)
    (hinitS : fig2Edge Fig2State.init1 Fig2State.sink d1 = true)
    (hloopM : fig2Edge midS midS d1 = true)
    (hmidS1 : fig2Edge midS Fig2State.sink d1 = true)
    (hturn : fig2Edge midS botS d2 = true)
    (hmidS2 : fig2Edge midS Fig2State.sink d2 = true)
    (hloopB : fig2Edge botS botS d2 = true)
    (hbotS : fig2Edge botS Fig2State.sink d2 = true)
    {p : Pos} (_hp1 : x p = Fin.mk 1 (by omega)) (a b : Nat) (ha : 1 <= a)
    (hq1 : x (posAdd p (posAdd (posScale (a : Int) d1.vec) (posScale (b : Int) d2.vec))) =
      Fin.mk 1 (by omega)) :
    Not (AcceptFrom fig2PWA x p (fig2StateBij.toFin Fig2State.init1)) := by
  have hmid_reject : forall (m : Nat) (q : Pos),
      x q = Fin.mk 0 (by omega) ->
      x (posAdd q (posAdd (posScale (m : Int) d1.vec) (posScale (b : Int) d2.vec))) =
        Fin.mk 1 (by omega) ->
      Not (AcceptFrom fig2PWA x q (fig2StateBij.toFin midS)) := by
    intro m
    induction m with
    | zero =>
      intro q hq0 h1 hacc
      cases b with
      | zero =>
        have hpos : posAdd q (posAdd (posScale ((0 : Nat) : Int) d1.vec)
            (posScale ((0 : Nat) : Int) d2.vec)) = q := by
          apply Prod.ext <;> simp only [posAdd, posScale] <;> omega
        rw [hpos, hq0] at h1; cases h1
      | succ b' =>
        have hstep := ((acceptFrom_iff fig2PWA x q (fig2StateBij.toFin midS)).mp hacc).2
        dsimp only [fig2PWA, AltPWA.ofFinBij] at hstep
        cases hx2 : x (posAdd q d2.vec) with | mk v hv =>
        match v, hv with
        | 1, _ =>
          have hnext := hstep.2 (fig2StateBij.toFin Fig2State.sink) d2
            (by rw [fig2StateBij.left_inv, fig2StateBij.left_inv]; exact hmidS2)
            (by rw [fig2StateBij.left_inv, hx2]; rfl)
          have hdead := ((acceptFrom_iff fig2PWA x _ _).mp hnext).2
          dsimp only [fig2PWA, AltPWA.ofFinBij] at hdead
          cases hdead.1 with | intro u' hu' => cases hu' with | intro d' hd' =>
          rw [fig2StateBij.left_inv] at hd'
          cases fig2StateBij.ofFin u' <;> cases d' <;> cases hd'.1
        | 0, _ =>
          cases b' with
          | zero =>
            have hpos : posAdd q (posAdd (posScale ((0 : Nat) : Int) d1.vec)
                (posScale ((1 : Nat) : Int) d2.vec)) = posAdd q d2.vec := by
              apply Prod.ext <;> simp only [posAdd, posScale] <;> omega
            rw [hpos, hx2] at h1; cases h1
          | succ b'' =>
            have hnext := hstep.2 (fig2StateBij.toFin botS) d2
              (by rw [fig2StateBij.left_inv, fig2StateBij.left_inv]; exact hturn)
              (by rw [fig2StateBij.left_inv, hx2]; exact hlabB)
            have hpos : posAdd (posAdd q d2.vec) (posScale ((b'' + 1 : Nat) : Int) d2.vec) =
                posAdd q (posAdd (posScale ((0 : Nat) : Int) d1.vec)
                  (posScale ((b'' + 2 : Nat) : Int) d2.vec)) := by
              cases d1 <;> cases d2 <;> apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
            rw [<- hpos] at h1
            exact fig2_ray_reject hlabB hloopB hbotS b'' (posAdd q d2.vec) hx2 h1 hnext
    | succ m ih =>
      intro q hq0 h1 hacc
      have hstep := ((acceptFrom_iff fig2PWA x q (fig2StateBij.toFin midS)).mp hacc).2
      dsimp only [fig2PWA, AltPWA.ofFinBij] at hstep
      cases hx1 : x (posAdd q d1.vec) with | mk v hv =>
      match v, hv with
      | 1, _ =>
        have hnext := hstep.2 (fig2StateBij.toFin Fig2State.sink) d1
          (by rw [fig2StateBij.left_inv, fig2StateBij.left_inv]; exact hmidS1)
          (by rw [fig2StateBij.left_inv, hx1]; rfl)
        have hdead := ((acceptFrom_iff fig2PWA x _ _).mp hnext).2
        dsimp only [fig2PWA, AltPWA.ofFinBij] at hdead
        cases hdead.1 with | intro u' hu' => cases hu' with | intro d' hd' =>
        rw [fig2StateBij.left_inv] at hd'
        cases fig2StateBij.ofFin u' <;> cases d' <;> cases hd'.1
      | 0, _ =>
        have hnext := hstep.2 (fig2StateBij.toFin midS) d1
          (by rw [fig2StateBij.left_inv]; exact hloopM)
          (by rw [fig2StateBij.left_inv, hx1]; exact hlabM)
        have hpos : posAdd (posAdd q d1.vec) (posAdd (posScale (m : Int) d1.vec)
            (posScale (b : Int) d2.vec)) =
            posAdd q (posAdd (posScale ((m + 1 : Nat) : Int) d1.vec)
              (posScale (b : Int) d2.vec)) := by
          cases d1 <;> cases d2 <;> apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
        rw [<- hpos] at h1
        exact ih (posAdd q d1.vec) hx1 h1 hnext
  intro hacc
  have hstep := ((acceptFrom_iff fig2PWA x p (fig2StateBij.toFin Fig2State.init1)).mp hacc).2
  dsimp only [fig2PWA, AltPWA.ofFinBij] at hstep
  cases hx1 : x (posAdd p d1.vec) with | mk v hv =>
  match v, hv with
  | 1, _ =>
    have hnext := hstep.2 (fig2StateBij.toFin Fig2State.sink) d1
      (by rw [fig2StateBij.left_inv, fig2StateBij.left_inv]; exact hinitS)
      (by rw [fig2StateBij.left_inv, hx1]; rfl)
    have hdead := ((acceptFrom_iff fig2PWA x _ _).mp hnext).2
    dsimp only [fig2PWA, AltPWA.ofFinBij] at hdead
    cases hdead.1 with | intro u' hu' => cases hu' with | intro d' hd' =>
    rw [fig2StateBij.left_inv] at hd'
    cases fig2StateBij.ofFin u' <;> cases d' <;> cases hd'.1
  | 0, _ =>
    have hnext := hstep.2 (fig2StateBij.toFin midS) d1
      (by rw [fig2StateBij.left_inv, fig2StateBij.left_inv]; exact hinitM)
      (by rw [fig2StateBij.left_inv, hx1]; exact hlabM)
    have hpos : posAdd (posAdd p d1.vec) (posAdd (posScale ((a - 1 : Nat) : Int) d1.vec)
        (posScale (b : Int) d2.vec)) =
        posAdd p (posAdd (posScale (a : Int) d1.vec) (posScale (b : Int) d2.vec)) := by
      cases d1 <;> cases d2 <;> apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
    rw [<- hpos] at hq1
    exact hmid_reject (a - 1) (posAdd p d1.vec) hx1 hq1 hnext

/-- Any configuration accepted by `fig2PWA` belongs to `X_ssu`. -/
theorem xssu_of_fig2PWA_accepts {x : Config2D (Fin 2)} (hacc : Accepts fig2PWA x) : X_ssu x := by
  intro p q hp1 hq1
  apply Classical.byContradiction
  intro hne
  have haccp : AcceptFrom fig2PWA x p (fig2StateBij.toFin Fig2State.init1) := by
    have h0 := hacc p
    dsimp only [fig2PWA, AltPWA.ofFinBij] at h0
    rw [hp1] at h0
    exact h0
  by_cases hq2 : q.1 < p.1 /\ p.2 <= q.2
  . let a : Nat := (p.1 - q.1).natAbs
    let b : Nat := (q.2 - p.2).natAbs
    have hpos : posAdd p (posAdd (posScale (a : Int) Dir5.left.vec)
        (posScale (b : Int) Dir5.up.vec)) = q := by
      apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
    rw [<- hpos] at hq1
    exact @fig2_quad_reject x Fig2State.midL Fig2State.botLU Dir5.left Dir5.up
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl p hp1 a b (by omega) hq1 haccp
  . by_cases hq3 : q.1 <= p.1 /\ q.2 < p.2
    . let a : Nat := (p.2 - q.2).natAbs
      let b : Nat := (p.1 - q.1).natAbs
      have hpos : posAdd p (posAdd (posScale (a : Int) Dir5.down.vec)
          (posScale (b : Int) Dir5.left.vec)) = q := by
        apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
      rw [<- hpos] at hq1
      exact @fig2_quad_reject x Fig2State.midD Fig2State.botDL Dir5.down Dir5.left
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl p hp1 a b (by omega) hq1 haccp
    . by_cases hq4 : p.1 < q.1 /\ q.2 <= p.2
      . let a : Nat := (q.1 - p.1).natAbs
        let b : Nat := (p.2 - q.2).natAbs
        have hpos : posAdd p (posAdd (posScale (a : Int) Dir5.right.vec)
            (posScale (b : Int) Dir5.down.vec)) = q := by
          apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
        rw [<- hpos] at hq1
        exact @fig2_quad_reject x Fig2State.midR Fig2State.botRD Dir5.right Dir5.down
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl p hp1 a b (by omega) hq1 haccp
      . have hq1_cond : p.1 <= q.1 /\ p.2 < q.2 := by
          cases p with | mk px py => cases q with | mk qx qy =>
          have hpair : Not (px = qx /\ py = qy) := fun h => hne (Prod.ext h.1 h.2)
          dsimp only at hq2 hq3 hq4 |-
          omega
        let a : Nat := (q.2 - p.2).natAbs
        let b : Nat := (q.1 - p.1).natAbs
        have hpos : posAdd p (posAdd (posScale (a : Int) Dir5.up.vec)
            (posScale (b : Int) Dir5.right.vec)) = q := by
          apply Prod.ext <;> simp only [posAdd, posScale, Dir5.vec] <;> omega
        rw [<- hpos] at hq1
        exact @fig2_quad_reject x Fig2State.midU Fig2State.botUR Dir5.up Dir5.right
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl p hp1 a b (by omega) hq1 haccp

/-- Proposition 17 (Hellouin de Menibus and Perrotin, STACS 2025, with repaired Figure 2):
the sunny side up subshift `X_ssu` is accepted by a universal (`Pi_1`) PWA. -/
theorem prop17_xssu_in_pi1 : InPi1 X_ssu :=
  Exists.intro fig2PWA (And.intro fig2PWA_isPi1
    (fun _ => Iff.intro fig2PWA_accepts_of_xssu xssu_of_fig2PWA_accepts))

/-- Literal Figure 2 transition table omitting the four perpendicular edges
`(midL, sink, up)`, `(midD, sink, left)`, `(midR, sink, down)`, and `(midU, sink, right)`. -/
def fig2LiteralEdge (u v : Fig2State) (d : Dir5) : Bool :=
  match u, v, d with
  | Fig2State.midL, Fig2State.sink, Dir5.up    => false
  | Fig2State.midD, Fig2State.sink, Dir5.left  => false
  | Fig2State.midR, Fig2State.sink, Dir5.down  => false
  | Fig2State.midU, Fig2State.sink, Dir5.right => false
  | _, _, _ => fig2Edge u v d

/-- Literal Figure 2 automaton without the four perpendicular sink edges. -/
def fig2LiteralPWA : AltPWA (Fin 2) :=
  AltPWA.ofFinBij fig2StateBij fig2Label (fun _ => Quant.fa) fig2Init fig2Init_label fig2LiteralEdge

/-- Two-ones diagonal configuration with `1` at `(0, 0)` and `(-1, 1)` and `0` elsewhere. -/
def twoOnesDiag : Config2D (Fin 2) :=
  fun q => if q = (0, 0) \/ q = (-1, 1) then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)

/-- Formal negative control: the literal Figure 2 automaton (missing the four perpendicular
sink transitions) accepts `twoOnesDiag`, which does not belong to `X_ssu`. -/
theorem fig2_literal_defect_witness :
    Not (X_ssu twoOnesDiag) /\ Accepts fig2LiteralPWA twoOnesDiag := by
  constructor
  . intro hssu
    have h1 : twoOnesDiag (0, 0) = Fin.mk 1 (by omega) := by
      unfold twoOnesDiag; simp only [true_or, ite_true]
    have h2 : twoOnesDiag (-1, 1) = Fin.mk 1 (by omega) := by
      unfold twoOnesDiag; simp only [or_true, ite_true]
    have heq := hssu (0, 0) (-1, 1) h1 h2
    have hf := congrArg Prod.fst heq
    dsimp only at hf; omega
  . intro p
    have hval0 : forall q : Pos, Not (q = (0, 0)) -> Not (q = (-1, 1)) ->
        twoOnesDiag q = Fin.mk 0 (by omega) := by
      intro q h1 h2
      unfold twoOnesDiag
      have hnot : Not (q = (0, 0) \/ q = (-1, 1)) := fun h => h.elim h1 h2
      simp only [hnot, ite_false]
    let invLit : Pos -> Pos -> Fig2State -> Prop := fun p0 q s =>
      match s with
      | Fig2State.init0 => twoOnesDiag q = Fin.mk 0 (by omega)
      | Fig2State.init1 => q = p0 /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.midL  => q.1 < p0.1 /\ q.2 = p0.2 /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.midD  => q.1 = p0.1 /\ q.2 < p0.2 /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.midR  => p0.1 < q.1 /\ q.2 = p0.2 /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.midU  => q.1 = p0.1 /\ p0.2 < q.2 /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.botLU =>
          q.1 < p0.1 /\ p0.2 < q.2 /\ Not (q = (-1, 1)) /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.botDL => q.1 < p0.1 /\ q.2 < p0.2 /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.botRD =>
          p0.1 < q.1 /\ q.2 < p0.2 /\ Not (q = (0, 0)) /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.botUR => q.1 > p0.1 /\ q.2 > p0.2 /\ (p0 = (0, 0) \/ p0 = (-1, 1))
      | Fig2State.sink  => False
    have hnot1_of_inv : forall q s,
        invLit p q s -> Not (s = Fig2State.init1) -> twoOnesDiag q = Fin.mk 0 (by omega) := by
      intro q s hinv hne
      cases s with
      | init0 => exact hinv
      | init1 => exact False.elim (hne rfl)
      | midL =>
        apply hval0 <;> intro h <;> rw [h] at hinv <;> cases hinv.2.2 with
          | inl hp => rw [hp] at hinv; omega
          | inr hp => rw [hp] at hinv; omega
      | midD =>
        apply hval0 <;> intro h <;> rw [h] at hinv <;> cases hinv.2.2 with
          | inl hp => rw [hp] at hinv; omega
          | inr hp => rw [hp] at hinv; omega
      | midR =>
        apply hval0 <;> intro h <;> rw [h] at hinv <;> cases hinv.2.2 with
          | inl hp => rw [hp] at hinv; omega
          | inr hp => rw [hp] at hinv; omega
      | midU =>
        apply hval0 <;> intro h <;> rw [h] at hinv <;> cases hinv.2.2 with
          | inl hp => rw [hp] at hinv; omega
          | inr hp => rw [hp] at hinv; omega
      | botLU =>
        apply hval0
        . intro h; rw [h] at hinv; cases hinv.2.2.2 with
            | inl hp => rw [hp] at hinv; omega
            | inr hp => rw [hp] at hinv; omega
        . exact hinv.2.2.1
      | botDL =>
        apply hval0 <;> intro h <;> rw [h] at hinv <;> cases hinv.2.2 with
          | inl hp => rw [hp] at hinv; omega
          | inr hp => rw [hp] at hinv; omega
      | botRD =>
        apply hval0
        . exact hinv.2.2.1
        . intro h; rw [h] at hinv; cases hinv.2.2.2 with
            | inl hp => rw [hp] at hinv; omega
            | inr hp => rw [hp] at hinv; omega
      | botUR =>
        apply hval0 <;> intro h <;> rw [h] at hinv <;> cases hinv.2.2 with
          | inl hp => rw [hp] at hinv; omega
          | inr hp => rw [hp] at hinv; omega
      | sink => cases hinv
    let S : Pos -> Fin fig2LiteralPWA.numStates -> Prop :=
      fun q u => invLit p q (fig2StateBij.ofFin u)
    have hinit : S p (fig2LiteralPWA.init (twoOnesDiag p)) := by
      dsimp only [S, fig2LiteralPWA, AltPWA.ofFinBij]
      rw [fig2StateBij.left_inv]
      by_cases hp : p = (0, 0) \/ p = (-1, 1)
      . have hv : twoOnesDiag p = Fin.mk 1 (by omega) := by
          unfold twoOnesDiag; simp only [hp, ite_true]
        rw [hv]; exact And.intro rfl hp
      . have hv : twoOnesDiag p = Fin.mk 0 (by omega) := by
          unfold twoOnesDiag; simp only [hp, ite_false]
        rw [hv]; exact hv
    apply acceptFrom_coind S _ hinit
    intro q u hu
    have hinv : invLit p q (fig2StateBij.ofFin u) := hu
    have hlab : fig2LiteralPWA.label u = twoOnesDiag q := by
      dsimp only [fig2LiteralPWA, AltPWA.ofFinBij]
      cases hs : fig2StateBij.ofFin u with
      | init1 =>
        rw [hs] at hinv
        rw [hinv.1]; unfold twoOnesDiag; simp only [hinv.2, ite_true]; rfl
      | sink => rw [hs] at hinv; cases hinv
      | _ =>
        have h0 := hnot1_of_inv q (fig2StateBij.ofFin u) hinv (by rw [hs]; intro h; cases h)
        rw [h0]; rfl
    refine And.intro hlab ?_
    dsimp only [fig2LiteralPWA, AltPWA.ofFinBij]
    have hall : forall (u' : Fin fig2LiteralPWA.numStates) (d : Dir5),
        fig2LiteralEdge (fig2StateBij.ofFin u) (fig2StateBij.ofFin u') d = true ->
        fig2Label (fig2StateBij.ofFin u') = twoOnesDiag (posAdd q d.vec) ->
        invLit p (posAdd q d.vec) (fig2StateBij.ofFin u') := by
      intro u' d hedge hlab'
      cases hs : fig2StateBij.ofFin u <;> rw [hs] at hinv hedge
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        dsimp only [Dir5.vec]; rw [posAdd_zero]; exact hinv
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]; rw [hinv.1]; exact And.intro (by omega) (And.intro (by omega) hinv.2)
        . simp only [invLit, posAdd, Dir5.vec]; rw [hinv.1]; exact And.intro (by omega) (And.intro (by omega) hinv.2)
        . simp only [invLit, posAdd, Dir5.vec]; rw [hinv.1]; exact And.intro (by omega) (And.intro (by omega) hinv.2)
        . simp only [invLit, posAdd, Dir5.vec]; rw [hinv.1]; exact And.intro (by omega) (And.intro (by omega) hinv.2)
        . have h0 : twoOnesDiag (posAdd q Dir5.right.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> rw [hinv.1] at h <;> cases hinv.2 with
              | inl hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
        . have h0 : twoOnesDiag (posAdd q Dir5.left.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> rw [hinv.1] at h <;> cases hinv.2 with
              | inl hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
        . have h0 : twoOnesDiag (posAdd q Dir5.up.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> rw [hinv.1] at h <;> cases hinv.2 with
              | inl hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
        . have h0 : twoOnesDiag (posAdd q Dir5.down.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> rw [hinv.1] at h <;> cases hinv.2 with
              | inl hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . simp only [invLit, posAdd, Dir5.vec]
          refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ hinv.2.2))
          intro heq
          have h1 : twoOnesDiag (posAdd q Dir5.up.vec) = Fin.mk 1 (by omega) := by
            simp only [posAdd, Dir5.vec]; rw [heq]; unfold twoOnesDiag
            simp only [or_true, ite_true]
          rw [h1] at hlab'; cases hlab'
        . have h0 : twoOnesDiag (posAdd q Dir5.left.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . have h0 : twoOnesDiag (posAdd q Dir5.down.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . simp only [invLit, posAdd, Dir5.vec]
          refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ hinv.2.2))
          intro heq
          have h1 : twoOnesDiag (posAdd q Dir5.down.vec) = Fin.mk 1 (by omega) := by
            simp only [posAdd, Dir5.vec]; rw [heq]; unfold twoOnesDiag
            simp only [true_or, ite_true]
          rw [h1] at hlab'; cases hlab'
        . have h0 : twoOnesDiag (posAdd q Dir5.right.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . have h0 : twoOnesDiag (posAdd q Dir5.up.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]
          refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ hinv.2.2.2))
          intro heq
          cases hinv.2.2.2 with
          | inl hp => rw [hp] at hinv; simp only [Prod.mk.injEq] at heq; omega
          | inr hp => rw [hp] at hinv; simp only [Prod.mk.injEq] at heq; omega
        . have h0 : twoOnesDiag (posAdd q Dir5.up.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . have h0 : twoOnesDiag (posAdd q Dir5.left.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]
          refine And.intro (by omega) (And.intro (by omega) (And.intro ?_ hinv.2.2.2))
          intro heq
          cases hinv.2.2.2 with
          | inl hp => rw [hp] at hinv; simp only [Prod.mk.injEq] at heq; omega
          | inr hp => rw [hp] at hinv; simp only [Prod.mk.injEq] at heq; omega
        . have h0 : twoOnesDiag (posAdd q Dir5.down.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hs' : fig2StateBij.ofFin u' <;> cases d <;> rw [hs'] at hedge hlab' <;>
          simp only [fig2LiteralEdge, fig2Edge] at hedge <;> try cases hedge
        . simp only [invLit, posAdd, Dir5.vec]; exact And.intro (by omega) (And.intro (by omega) hinv.2.2)
        . have h0 : twoOnesDiag (posAdd q Dir5.right.vec) = Fin.mk 0 (by omega) := by
            apply hval0 <;> intro h <;> cases hinv.2.2 with
              | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
              | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
          rw [h0] at hlab'; cases hlab'
      . cases hinv
    refine And.intro ?_ hall
    cases hs : fig2StateBij.ofFin u <;> rw [hs] at hinv
    . refine Exists.intro (fig2StateBij.toFin Fig2State.init0) (Exists.intro Dir5.stay ?_)
      dsimp only [Dir5.vec]; rw [fig2StateBij.left_inv, posAdd_zero]; exact And.intro rfl hinv.symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midL) (Exists.intro Dir5.left ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.left.vec)
        (by intro h; rw [hinv.1] at h; cases hinv.2 with
            | inl hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; rw [hinv.1] at h; cases hinv.2 with
            | inl hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at h; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midL) (Exists.intro Dir5.left ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.left.vec)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midD) (Exists.intro Dir5.down ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.down.vec)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midR) (Exists.intro Dir5.right ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.right.vec)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.midU) (Exists.intro Dir5.up ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.up.vec)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botLU) (Exists.intro Dir5.up ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.up.vec)
        (by intro h; cases hinv.2.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botDL) (Exists.intro Dir5.left ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.left.vec)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botRD) (Exists.intro Dir5.down ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.down.vec)
        (by intro h; cases hinv.2.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . refine Exists.intro (fig2StateBij.toFin Fig2State.botUR) (Exists.intro Dir5.right ?_)
      rw [fig2StateBij.left_inv]
      refine And.intro rfl ?_
      exact (hval0 (posAdd q Dir5.right.vec)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)
        (by intro h; cases hinv.2.2 with
            | inl hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega
            | inr hp => rw [hp] at hinv; simp only [posAdd, Dir5.vec, Prod.mk.injEq] at h; omega)).symm
    . cases hinv

/-! ## Section 2: Pure-Integer Band Geometry and Coordinate-Monotone Pumping -/

/-- All-zero binary configuration `x` (`X_ssu cfgZero` holds). -/
def cfgZero : Config2D (Fin 2) := fun _ => Fin.mk 0 (by omega)

/-- Single-one binary configuration `y` with `1` only at `(0, 0)` (`X_ssu cfgOne` holds). -/
def cfgOne : Config2D (Fin 2) := fun q =>
  if q = (0, 0) then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)

/-- Two-ones binary configuration `z^p` with `1` at `(0, 0)` and `p`. -/
def cfgTwo (p : Pos) : Config2D (Fin 2) := fun q =>
  if q = (0, 0) \/ q = p then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)

/-- `cfgZero` belongs to `X_ssu`. -/
theorem cfgZero_in_xssu : X_ssu cfgZero := by
  intro _ _ h1 _; cases h1

/-- `cfgOne` belongs to `X_ssu`. -/
theorem cfgOne_in_xssu : X_ssu cfgOne := by
  intro p q hp hq
  unfold cfgOne at hp hq
  by_cases hp0 : p = (0, 0)
  . by_cases hq0 : q = (0, 0)
    . rw [hp0, hq0]
    . simp only [hq0, ite_false] at hq; cases hq
  . simp only [hp0, ite_false] at hp; cases hp

/-- When `p != (0, 0)`, `cfgTwo p` does not belong to `X_ssu`. -/
theorem cfgTwo_not_in_xssu {p : Pos} (hp : Not (p = (0, 0))) : Not (X_ssu (cfgTwo p)) := by
  intro hssu
  have h1 : cfgTwo p (0, 0) = Fin.mk 1 (by omega) := by
    unfold cfgTwo; simp only [true_or, ite_true]
  have h2 : cfgTwo p p = Fin.mk 1 (by omega) := by
    unfold cfgTwo; simp only [or_true, ite_true]
  exact hp (hssu p (0, 0) h2 h1)

/-- Transfer an infinite branch on `cfgZero` that avoids `(0, 0)` and `p` to `cfgTwo p`. -/
theorem branch_cfgZero_to_cfgTwo {A : AltPWA (Fin 2)} {k p : Pos} {v : Fin A.numStates}
    {seq : Nat -> Prod Pos (Fin A.numStates)}
    (hbr : IsInfiniteBranch A cfgZero k v seq)
    (h0 : forall t, Not ((seq t).1 = (0, 0)))
    (hp : forall t, Not ((seq t).1 = p)) :
    IsInfiniteBranch A (cfgTwo p) k v seq := by
  refine And.intro hbr.1 (And.intro ?_ hbr.2.2)
  intro t
  have hnot : Not ((seq t).1 = (0, 0) \/ (seq t).1 = p) := fun h => h.elim (h0 t) (hp t)
  unfold cfgTwo
  simp only [hnot, ite_false]
  exact hbr.2.1 t

/-- Transfer an infinite branch on `cfgOne` that avoids `p` to `cfgTwo p`. -/
theorem branch_cfgOne_to_cfgTwo {A : AltPWA (Fin 2)} {k p : Pos} {v : Fin A.numStates}
    {seq : Nat -> Prod Pos (Fin A.numStates)}
    (hbr : IsInfiniteBranch A cfgOne k v seq)
    (hp : forall t, Not ((seq t).1 = p)) :
    IsInfiniteBranch A (cfgTwo p) k v seq := by
  refine And.intro hbr.1 (And.intro ?_ hbr.2.2)
  intro t
  have hl := hbr.2.1 t
  unfold cfgOne at hl
  unfold cfgTwo
  by_cases h0 : (seq t).1 = (0, 0)
  . simp only [h0, ite_true] at hl
    simp only [Or.inl h0, ite_true]
    exact hl
  . simp only [h0, ite_false] at hl
    have hnot : Not ((seq t).1 = (0, 0) \/ (seq t).1 = p) := fun h => h.elim h0 (hp t)
    simp only [hnot, ite_false]
    exact hl

/-- Transfer an infinite branch on `cfgOne` starting from `posSub k p` that avoids `posNeg p`
into an infinite branch on `cfgTwo p` starting from `k` by translating every position by `p`. -/
theorem branch_shift_cfgOne_to_cfgTwo {A : AltPWA (Fin 2)} {k p : Pos} {v : Fin A.numStates}
    {seq : Nat -> Prod Pos (Fin A.numStates)}
    (hbr : IsInfiniteBranch A cfgOne (posSub k p) v seq)
    (hneg : forall t, Not ((seq t).1 = posNeg p)) :
    IsInfiniteBranch A (cfgTwo p) k v (fun t => (posAdd (seq t).1 p, (seq t).2)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . have h0 := hbr.1
    apply Prod.ext
    . dsimp only; rw [h0]; exact posAdd_posSub k p
    . dsimp only; rw [h0]
  . intro t
    have hl := hbr.2.1 t
    unfold cfgOne at hl
    unfold cfgTwo
    dsimp only
    by_cases h0 : (seq t).1 = (0, 0)
    . simp only [h0, ite_true] at hl
      have heq : posAdd (seq t).1 p = p := by rw [h0]; exact zero_posAdd p
      simp only [Or.inr heq, ite_true]
      exact hl
    . simp only [h0, ite_false] at hl
      have hnot : Not (posAdd (seq t).1 p = (0, 0) \/ posAdd (seq t).1 p = p) := by
        intro hor
        cases hor with
        | inl hz =>
          apply hneg t
          cases hst : (seq t).1 with | mk sx sy =>
          cases p with | mk px py =>
          rw [hst] at hz
          simp only [posAdd, posNeg, Prod.mk.injEq] at hz |-
          exact And.intro (by omega) (by omega)
        | inr hp' =>
          apply h0
          cases hst : (seq t).1 with | mk sx sy =>
          cases p with | mk px py =>
          rw [hst] at hp'
          simp only [posAdd, Prod.mk.injEq] at hp' |-
          exact And.intro (by omega) (by omega)
      simp only [hnot, ite_false]
      exact hl
  . intro t
    cases hbr.2.2 t with | intro d hd =>
    refine Exists.intro d (And.intro hd.1 ?_)
    dsimp only
    rw [hd.2, posAdd_assoc, posAdd_comm d.vec p, <- posAdd_assoc]

/-- Exact integer determinant bound `|det2 q v| <= norm1 q * norm1 v`. -/
theorem natAbs_det2_le (q v : Pos) : (det2 q v).natAbs <= norm1 q * norm1 v := by
  cases q with | mk qx qy =>
  cases v with | mk vx vy =>
  simp only [det2, norm1]
  have h1 : (qx * vy - qy * vx).natAbs <= (qx * vy).natAbs + (qy * vx).natAbs := by omega
  have h2 : (qx * vy).natAbs = qx.natAbs * vy.natAbs := Int.natAbs_mul qx vy
  have h3 : (qy * vx).natAbs = qy.natAbs * vx.natAbs := Int.natAbs_mul qy vx
  have h4 : qx.natAbs * vy.natAbs + qy.natAbs * vx.natAbs <=
      (qx.natAbs + qy.natAbs) * (vx.natAbs + vy.natAbs) := by
    have heq : (qx.natAbs + qy.natAbs) * (vx.natAbs + vy.natAbs) =
        qx.natAbs * vx.natAbs + qx.natAbs * vy.natAbs +
        (qy.natAbs * vx.natAbs + qy.natAbs * vy.natAbs) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- Bilinearity of `det2` in its first argument (`posAdd`). -/
theorem det2_posAdd_left (a b v : Pos) : det2 (posAdd a b) v = det2 a v + det2 b v := by
  cases a with | mk ax ay =>
  cases b with | mk bx by_ =>
  cases v with | mk vx vy =>
  simp only [det2, posAdd]
  rw [Int.add_mul, Int.add_mul]; omega

/-- Bilinearity of `det2` in its first argument (`posSub`). -/
theorem det2_posSub_left (a b v : Pos) : det2 (posSub a b) v = det2 a v - det2 b v := by
  cases a with | mk ax ay =>
  cases b with | mk bx by_ =>
  cases v with | mk vx vy =>
  simp only [det2, posSub]
  rw [Int.sub_mul, Int.sub_mul]; omega

/-- Antisymmetry of `det2`. -/
theorem det2_swap (a b : Pos) : det2 a b = -(det2 b a) := by
  cases a with | mk ax ay => cases b with | mk bx by_ =>
  simp only [det2, Int.mul_comm bx ay, Int.mul_comm by_ ax]; omega

/-- Self-determinant vanishes: `det2 v v = 0`. -/
theorem det2_self (v : Pos) : det2 v v = 0 := by
  cases v with | mk vx vy =>
  simp only [det2, Int.mul_comm vx vy]; omega

/-- Scalar extraction in the first argument of `det2`. -/
theorem det2_posScale_left (m : Int) (a v : Pos) : det2 (posScale m a) v = m * det2 a v := by
  cases a with | mk ax ay =>
  cases v with | mk vx vy =>
  simp only [det2, posScale]
  rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]

/-- Negation in the first argument of `det2`. -/
theorem det2_posNeg_left (a v : Pos) : det2 (posNeg a) v = -(det2 a v) := by
  cases a with | mk ax ay =>
  cases v with | mk vx vy =>
  simp only [det2, posNeg, Int.neg_mul]; omega

/-- If `det2 va vb != 0` and `v1 != (0, 0)` satisfies `det2 va v1 = 0`, then `det2 vb v1 != 0`. -/
theorem det2_noncolinear_aux {va vb v1 : Pos}
    (hnc : Not (det2 va vb = 0)) (hv1 : Not (v1 = (0, 0))) (hcol : det2 va v1 = 0) :
    Not (det2 vb v1 = 0) := by
  intro hzb
  cases va with | mk ax ay =>
  cases vb with | mk bx by_ =>
  cases v1 with | mk x y =>
  simp only [det2] at hnc hcol hzb
  have hx : det2 (ax, ay) (bx, by_) * x = 0 := by
    have h1 : (ax * by_ - ay * bx) * x = ax * (by_ * x - bx * y) + bx * (ax * y - ay * x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha1 : ax * by_ * x = ax * (by_ * x) := Int.mul_assoc ax by_ x
      have hc1 : ax * (bx * y) = bx * (ax * y) := by
        rw [<- Int.mul_assoc, <- Int.mul_assoc, Int.mul_comm ax bx]
      have hc2 : ay * bx * x = bx * (ay * x) := by
        rw [Int.mul_comm ay bx, Int.mul_assoc]
      omega
    simp only [det2]
    rw [h1]
    have hzb' : by_ * x - bx * y = 0 := by
      have : bx * y = by_ * x := by omega
      omega
    rw [hzb', hcol, Int.mul_zero, Int.mul_zero]; omega
  have hy : det2 (ax, ay) (bx, by_) * y = 0 := by
    have h1 : (ax * by_ - ay * bx) * y = ay * (by_ * x - bx * y) + by_ * (ax * y - ay * x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc1 : ax * by_ * y = by_ * (ax * y) := by
        rw [Int.mul_comm ax by_, Int.mul_assoc]
      have hc2 : ay * (by_ * x) = by_ * (ay * x) := by
        rw [<- Int.mul_assoc, <- Int.mul_assoc, Int.mul_comm ay by_]
      have hc3 : ay * bx * y = ay * (bx * y) := Int.mul_assoc ay bx y
      omega
    simp only [det2]
    rw [h1]
    have hzb' : by_ * x - bx * y = 0 := by omega
    rw [hzb', hcol, Int.mul_zero, Int.mul_zero]; omega
  have hx0 : x = 0 := by
    cases Int.mul_eq_zero.mp hx with
    | inl h => exact False.elim (hnc h)
    | inr h => exact h
  have hy0 : y = 0 := by
    cases Int.mul_eq_zero.mp hy with
    | inl h => exact False.elim (hnc h)
    | inr h => exact h
  exact hv1 (Prod.ext hx0 hy0)

/-- Exact integer positive-ray band `B^+(v, W)`: positions `u + n * v` with `norm1 u <= W`
and `n : Nat`. -/
def InPosBand (v : Pos) (W : Nat) (q : Pos) : Prop :=
  exists (u : Pos) (n : Nat), norm1 u <= W /\ q = posAdd u (posScale (n : Int) v)

/-- Full integer line band around `v` of width `W`: for `v = (0, 0)` this is the ball
`norm1 q <= W`; for `v != (0, 0)` this is `|det2 q v| <= W * norm1 v`. -/
def InLineBand (v : Pos) (W : Nat) (q : Pos) : Prop :=
  if v = (0, 0) then norm1 q <= W else (det2 q v).natAbs <= W * norm1 v

/-- When `det2 va vb != 0`, the intersection of `InPosBand va W` and `InPosBand vb W` lies
inside the ball of radius `W + 2 * W * norm1 vb * norm1 va`. -/
theorem inPosBand_inter_bounded {va vb : Pos} (hnc : Not (det2 va vb = 0))
    {W : Nat} {q : Pos} (ha : InPosBand va W q) (hb : InPosBand vb W q) :
    norm1 q <= W + 2 * W * norm1 vb * norm1 va := by
  cases ha with | intro ua hua => cases hua with | intro na hna =>
  cases hb with | intro ub hub => cases hub with | intro nb hnb =>
  have heq : posAdd ua (posScale (na : Int) va) = posAdd ub (posScale (nb : Int) vb) := by
    rw [<- hna.2, <- hnb.2]
  have hdet : det2 (posAdd ua (posScale (na : Int) va)) vb =
      det2 (posAdd ub (posScale (nb : Int) vb)) vb := congrArg (fun z => det2 z vb) heq
  rw [det2_posAdd_left, det2_posScale_left, det2_posAdd_left, det2_posScale_left,
    det2_self, Int.mul_zero, Int.add_zero] at hdet
  have hdiff : (na : Int) * det2 va vb = det2 (posSub ub ua) vb := by
    rw [det2_posSub_left]; omega
  have habs : na * (det2 va vb).natAbs = (det2 (posSub ub ua) vb).natAbs := by
    have h1 := congrArg Int.natAbs hdiff
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hnc_pos : 1 <= (det2 va vb).natAbs := by
    have : Not ((det2 va vb).natAbs = 0) := fun h => hnc (Int.natAbs_eq_zero.mp h)
    omega
  have hsub_le : norm1 (posSub ub ua) <= 2 * W := by
    have h1 : posSub ub ua = posAdd ub (posNeg ua) := by
      cases ub; cases ua; apply Prod.ext <;> simp only [posSub, posAdd, posNeg] <;> omega
    rw [h1]
    have h2 := norm1_posAdd_le ub (posNeg ua)
    rw [norm1_posNeg] at h2
    omega
  have hbound : (det2 (posSub ub ua) vb).natAbs <= 2 * W * norm1 vb :=
    Nat.le_trans (natAbs_det2_le (posSub ub ua) vb) (Nat.mul_le_mul_right (norm1 vb) hsub_le)
  have hna_le : na <= 2 * W * norm1 vb := by
    have h1 : na <= na * (det2 va vb).natAbs := Nat.le_mul_of_pos_right na hnc_pos
    omega
  rw [hna.2]
  have htri := norm1_posAdd_le ua (posScale (na : Int) va)
  rw [norm1_posScale, Int.natAbs_natCast] at htri
  have hmul : na * norm1 va <= (2 * W * norm1 vb) * norm1 va :=
    Nat.mul_le_mul_right (norm1 va) hna_le
  omega

/-- Closed-form point `p = (px, py)` avoiding `Ball(0, W)` and `InLineBand v W` for every
vector `v` in a finite list `L`. -/
theorem exists_point_avoiding_bands (W : Nat) (L : List Pos) :
    exists p : Pos,
      W < norm1 p /\
      (forall v : Pos, Membership.mem L v -> Not (v = (0, 0)) ->
        W * norm1 v < (det2 p v).natAbs) := by
  let px : Nat := W + 1
  let py : Nat := 1 + L.foldl (fun acc v => max acc (px * v.2.natAbs + W * norm1 v)) 0
  have hfold_ge : forall (ls : List Pos) (init : Nat),
      init <= ls.foldl (fun acc v => max acc (px * v.2.natAbs + W * norm1 v)) init := by
    intro ls
    induction ls with
    | nil => intro init; exact Nat.le_refl init
    | cons a tl ih =>
      intro init
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hfold_mem : forall (ls : List Pos) (init : Nat) (v : Pos),
      Membership.mem ls v ->
      px * v.2.natAbs + W * norm1 v <=
        ls.foldl (fun acc w => max acc (px * w.2.natAbs + W * norm1 w)) init := by
    intro ls
    induction ls with
    | nil => intro _ _ h; cases h
    | cons a tl ih =>
      intro init v hv
      cases hv with
      | head => exact Nat.le_trans (Nat.le_max_right _ _) (hfold_ge tl _)
      | tail _ htl => exact ih _ v htl
  refine Exists.intro ((px : Int), (py : Int)) (And.intro ?_ ?_)
  . simp only [norm1, Int.natAbs_natCast]; omega
  . intro v hv hne
    by_cases hv1 : v.1 = 0
    . have hv2 : Not (v.2 = 0) := fun h => hne (Prod.ext hv1 h)
      have hv2_pos : 1 <= v.2.natAbs := by
        have : Not (v.2.natAbs = 0) := fun h => hv2 (Int.natAbs_eq_zero.mp h)
        omega
      have hdet : det2 ((px : Int), (py : Int)) v = (px : Int) * v.2 := by
        simp only [det2, hv1, Int.mul_zero, Int.sub_zero]
      rw [hdet, Int.natAbs_mul, Int.natAbs_natCast]
      have hnv : norm1 v = v.2.natAbs := by simp only [norm1, hv1]; exact Nat.zero_add _
      rw [hnv]
      have hlt : W * v.2.natAbs < (W + 1) * v.2.natAbs := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact hlt
    . have hv1_pos : 1 <= v.1.natAbs := by
        have : Not (v.1.natAbs = 0) := fun h => hv1 (Int.natAbs_eq_zero.mp h)
        omega
      have hpy_ge : px * v.2.natAbs + W * norm1 v < py := by
        have hm := hfold_mem L 0 v hv
        omega
      have hprod1 : ((px : Int) * v.2).natAbs = px * v.2.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hprod2 : ((py : Int) * v.1).natAbs = py * v.1.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hge2 : py <= py * v.1.natAbs := Nat.le_mul_of_pos_right py hv1_pos
      simp only [det2]
      have htri : ((py : Int) * v.1).natAbs <=
          ((px : Int) * v.2 - (py : Int) * v.1).natAbs + ((px : Int) * v.2).natAbs := by omega
      omega

/-- Signed cardinal coordinate extraction indexed by `Fin 4` (`x, -x, y, -y`). -/
def signedCoord (dir : Fin 4) (p : Pos) : Int :=
  match dir.1 with
  | 0 => p.1
  | 1 => -p.1
  | 2 => p.2
  | _ => -p.2

/-- Every single `Dir5` step changes any signed coordinate by at most `+1`. -/
theorem signedCoord_step_le (dir : Fin 4) (p : Pos) (d : Dir5) :
    signedCoord dir (posAdd p d.vec) <= signedCoord dir p + 1 := by
  cases dir with | mk idx hidx =>
  match idx, hidx with
  | 0, _ => cases d <;> simp only [signedCoord, posAdd, Dir5.vec] <;> omega
  | 1, _ => cases d <;> simp only [signedCoord, posAdd, Dir5.vec] <;> omega
  | 2, _ => cases d <;> simp only [signedCoord, posAdd, Dir5.vec] <;> omega
  | 3, _ => cases d <;> simp only [signedCoord, posAdd, Dir5.vec] <;> omega

/-- Linearity of `signedCoord` under `posAdd` and `posScale`. -/
theorem signedCoord_posAdd (dir : Fin 4) (p q : Pos) :
    signedCoord dir (posAdd p q) = signedCoord dir p + signedCoord dir q := by
  cases dir with | mk idx hidx =>
  match idx, hidx with
  | 0, _ => simp only [signedCoord, posAdd]
  | 1, _ => simp only [signedCoord, posAdd]; omega
  | 2, _ => simp only [signedCoord, posAdd]
  | 3, _ => simp only [signedCoord, posAdd]; omega

/-- Linearity of `signedCoord` under `posScale`. -/
theorem signedCoord_posScale (dir : Fin 4) (m : Int) (p : Pos) :
    signedCoord dir (posScale m p) = m * signedCoord dir p := by
  cases dir with | mk idx hidx =>
  match idx, hidx with
  | 0, _ => simp only [signedCoord, posScale]
  | 1, _ => simp only [signedCoord, posScale, Int.mul_neg]
  | 2, _ => simp only [signedCoord, posScale]
  | 3, _ => simp only [signedCoord, posScale, Int.mul_neg]

/-- Upper bound `signedCoord dir p <= norm1 p`. -/
theorem signedCoord_le_norm1 (dir : Fin 4) (p : Pos) :
    signedCoord dir p <= (norm1 p : Int) := by
  cases dir with | mk idx hidx =>
  match idx, hidx with
  | 0, _ => simp only [signedCoord, norm1]; omega
  | 1, _ => simp only [signedCoord, norm1]; omega
  | 2, _ => simp only [signedCoord, norm1]; omega
  | 3, _ => simp only [signedCoord, norm1]; omega

/-- If `norm1 p > 2 * B`, at least one of the four signed coordinates exceeds `B`. -/
theorem exists_signedCoord_gt (p : Pos) (B : Int) (h : 2 * B < (norm1 p : Int)) :
    exists dir : Fin 4, B < signedCoord dir p := by
  cases p with | mk px py =>
  simp only [norm1] at h
  by_cases h1 : B < px
  . exact Exists.intro (Fin.mk 0 (by omega)) (by simp only [signedCoord]; exact h1)
  . by_cases h2 : B < -px
    . exact Exists.intro (Fin.mk 1 (by omega)) (by simp only [signedCoord]; exact h2)
    . by_cases h3 : B < py
      . exact Exists.intro (Fin.mk 2 (by omega)) (by simp only [signedCoord]; exact h3)
      . refine Exists.intro (Fin.mk 3 (by omega)) ?_
        simp only [signedCoord]; omega

/-- Coordinate-monotone pumping for any existential infinite branch on `cfgOne`:
either the branch is bounded (stays in a ball), or it can be pumped into an infinite branch
on `cfgOne` that remains inside a fixed integer line band `InLineBand v R` (`v != (0, 0)`). -/
theorem pump_cfgOne_branch {A : AltPWA (Fin 2)} {k : Pos} {s : Fin A.numStates}
    {seq : Nat -> Prod Pos (Fin A.numStates)}
    (hbr : IsInfiniteBranch A cfgOne k s seq) :
    exists (R : Nat) (v : Pos) (seq' : Nat -> Prod Pos (Fin A.numStates)),
      IsInfiniteBranch A cfgOne k s seq' /\
      (forall t : Nat, InLineBand v R (seq' t).1) := by
  by_cases hbdd : exists R : Nat, forall t : Nat, norm1 (seq t).1 <= R
  . cases hbdd with | intro R hR =>
    refine Exists.intro R (Exists.intro (0, 0) (Exists.intro seq (And.intro hbr ?_)))
    intro t
    unfold InLineBand
    simp only [ite_true]
    exact hR t
  . let C := A.numStates
    let M0 : Nat := max 1 (norm1 k)
    have hunb : exists T : Nat, 2 * ((M0 + C + 1 : Nat) : Int) < (norm1 (seq T).1 : Int) := by
      apply Classical.byContradiction
      intro hno
      apply hbdd
      refine Exists.intro (2 * (M0 + C + 1)) ?_
      intro t
      have hnt : Not (2 * ((M0 + C + 1 : Nat) : Int) < (norm1 (seq t).1 : Int)) :=
        fun h => hno (Exists.intro t h)
      omega
    cases hunb with | intro T hT =>
    have hdir := exists_signedCoord_gt (seq T).1 ((M0 + C + 1 : Nat) : Int) hT
    cases hdir with | intro dir hdirT =>
    let f : Nat -> Int := fun t => signedCoord dir (seq t).1
    have hfstep : forall t : Nat, f (t + 1) <= f t + 1 := by
      intro t
      cases hbr.2.2 t with | intro d hd =>
      dsimp only [f]
      rw [hd.2]
      exact signedCoord_step_le dir (seq t).1 d
    have hf0 : f 0 <= (M0 : Int) := by
      dsimp only [f, M0]
      rw [hbr.1]
      dsimp only
      have h1 := signedCoord_le_norm1 dir k
      have hm : norm1 k <= max 1 (norm1 k) := Nat.le_max_right 1 (norm1 k)
      omega
    have hhit : forall j : Fin (C + 1),
        exists t : Nat, t < T /\ f t = (M0 : Int) + (j.1 : Int) /\
          (forall u : Nat, t < u -> u <= T -> (M0 : Int) + (j.1 : Int) < f u) := by
      intro j
      have hj : j.1 < C + 1 := j.2
      have hT' : ((M0 + C + 1 : Nat) : Int) < f T := hdirT
      exact discrete_ivt_last f hfstep ((M0 : Int) + (j.1 : Int)) T (by omega) (by omega)
    let tOf : Fin (C + 1) -> Nat := fun j => Classical.choose (hhit j)
    have htSpec : forall j : Fin (C + 1),
        tOf j < T /\ f (tOf j) = (M0 : Int) + (j.1 : Int) /\
        (forall u : Nat, tOf j < u -> u <= T -> (M0 : Int) + (j.1 : Int) < f u) :=
      fun j => Classical.choose_spec (hhit j)
    have htMono : forall j1 j2 : Fin (C + 1), j1.1 < j2.1 -> tOf j1 < tOf j2 := by
      intro j1 j2 hlt
      by_cases hcmp : tOf j1 < tOf j2
      . exact hcmp
      . by_cases heq : tOf j1 = tOf j2
        . have h1 := (htSpec j1).2.1
          have h2 := (htSpec j2).2.1
          rw [heq] at h1
          omega
        . have hgt := (htSpec j2).2.2 (tOf j1) (by omega) (Nat.le_of_lt (htSpec j1).1)
          have h1 := (htSpec j1).2.1
          omega
    have hpig := fin_pigeonhole C (fun j => (seq (tOf j)).2)
    cases hpig with | intro j1 hj1 => cases hj1 with | intro j2 hj2 =>
    let a : Nat := tOf j1
    let b : Nat := tOf j2
    have hab : a < b := htMono j1 j2 hj2.1
    have hst : (seq a).2 = (seq b).2 := hj2.2
    let L : Nat := b - a
    have hL : 1 <= L := by omega
    let v : Pos := posSub (seq b).1 (seq a).1
    have hfv : 1 <= signedCoord dir v := by
      have h1 : signedCoord dir (seq b).1 = signedCoord dir (seq a).1 + signedCoord dir v := by
        have hadd : (seq b).1 = posAdd (seq a).1 v := by
          rw [posAdd_comm]; exact (posAdd_posSub (seq b).1 (seq a).1).symm
        rw [hadd, signedCoord_posAdd]
      have ha_eq := (htSpec j1).2.1
      have hb_eq := (htSpec j2).2.1
      dsimp only [f] at ha_eq hb_eq
      dsimp only [a, b] at h1
      have hlt := hj2.1
      omega
    have hv_ne : Not (v = (0, 0)) := by
      intro hz
      have h0 : signedCoord dir v = 0 := by
        rw [hz]
        cases dir with | mk idx hidx =>
        match idx, hidx with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      omega
    let seq' : Nat -> Prod Pos (Fin A.numStates) := fun t =>
      if t < a then seq t
      else
        let q := (t - a) / L
        let r := (t - a) % L
        (posAdd (seq (a + r)).1 (posScale (q : Int) v), (seq (a + r)).2)
    have hpos_ge1 : forall (r q : Nat), r < L ->
        1 <= signedCoord dir (posAdd (seq (a + r)).1 (posScale (q : Int) v)) := by
      intro r q hr
      rw [signedCoord_posAdd, signedCoord_posScale]
      have h1 : (M0 : Int) + (j1.1 : Int) <= signedCoord dir (seq (a + r)).1 := by
        by_cases hr0 : r = 0
        . have hsum : a + r = a := by omega
          rw [hsum]
          have ha_eq := (htSpec j1).2.1
          dsimp only [f] at ha_eq; dsimp only [a]; omega
        . have hgt := (htSpec j1).2.2 (a + r) (by omega) (by have := (htSpec j2).1; omega)
          dsimp only [f] at hgt; omega
      have h2 : (0 : Int) <= (q : Int) * signedCoord dir v :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    have hbr' : IsInfiniteBranch A cfgOne k s seq' := by
      refine And.intro ?_ (And.intro ?_ ?_)
      . dsimp only [seq']
        by_cases ha0 : 0 < a
        . simp only [ha0, ite_true]; exact hbr.1
        . have haz : a = 0 := by omega
          simp only [ha0, ite_false]
          simp only [haz, Nat.sub_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
          have h0 : posScale ((0 : Nat) : Int) v = (0, 0) := by
            cases v; apply Prod.ext <;> simp only [posScale] <;> omega
          rw [h0, posAdd_zero]
          exact hbr.1
      . intro t
        dsimp only [seq']
        by_cases ht : t < a
        . simp only [ht, ite_true]; exact hbr.2.1 t
        . simp only [ht, ite_false]
          let q := (t - a) / L
          let r := (t - a) % L
          have hr : r < L := Nat.mod_lt _ (by omega)
          have hl := hbr.2.1 (a + r)
          have hne1 : Not ((seq (a + r)).1 = (0, 0)) := by
            intro hz
            have hge := hpos_ge1 r 0 hr
            have h0 : posScale ((0 : Nat) : Int) v = (0, 0) := by
              cases v; apply Prod.ext <;> simp only [posScale] <;> omega
            rw [hz, h0, posAdd_zero] at hge
            have hc0 : signedCoord dir (0, 0) = 0 := by
              cases dir with | mk idx hidx =>
              match idx, hidx with
              | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
            omega
          have hne2 : Not (posAdd (seq (a + r)).1 (posScale (q : Int) v) = (0, 0)) := by
            intro hz
            have hge := hpos_ge1 r q hr
            rw [hz] at hge
            have hc0 : signedCoord dir (0, 0) = 0 := by
              cases dir with | mk idx hidx =>
              match idx, hidx with
              | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
            omega
          dsimp only [q, r] at hne1 hne2 hl
          unfold cfgOne at hl |-
          simp only [hne1, ite_false] at hl
          simp only [hne2, ite_false]
          exact hl
      . intro t
        dsimp only [seq']
        by_cases ht1 : t + 1 < a
        . have ht : t < a := by omega
          simp only [ht, ht1, ite_true]
          exact hbr.2.2 t
        . by_cases ht : t < a
          . have heq : t + 1 = a := by omega
            simp only [ht, ht1, ite_true, ite_false]
            simp only [heq, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
            cases hbr.2.2 t with | intro d hd =>
            refine Exists.intro d ?_
            have h0 : posScale ((0 : Nat) : Int) v = (0, 0) := by
              cases v; apply Prod.ext <;> simp only [posScale] <;> omega
            rw [h0, posAdd_zero, <- heq]
            exact hd
          . simp only [ht, ht1, ite_false]
            let q := (t - a) / L
            let r := (t - a) % L
            have hr : r < L := Nat.mod_lt _ (by omega)
            have hdm : t - a = L * q + r := (Nat.div_add_mod (t - a) L).symm
            have hstep_sub : t + 1 - a = (t - a) + 1 := by omega
            cases hbr.2.2 (a + r) with | intro d hd =>
            refine Exists.intro d ?_
            by_cases hrmax : r + 1 < L
            . have hq' : (t + 1 - a) / L = q := by
                rw [hstep_sub, hdm, Nat.add_assoc, Nat.mul_add_div (by omega : 0 < L),
                  Nat.div_eq_of_lt hrmax, Nat.add_zero]
              have hr' : (t + 1 - a) % L = r + 1 := by
                rw [hstep_sub, hdm, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hrmax]
              rw [hq', hr']
              have hidx : a + (r + 1) = (a + r) + 1 := by omega
              rw [hidx]
              refine And.intro hd.1 ?_
              rw [hd.2, posAdd_assoc, posAdd_comm d.vec (posScale (q : Int) v), <- posAdd_assoc]
            . have hreq : r + 1 = L := by omega
              have hq' : (t + 1 - a) / L = q + 1 := by
                rw [hstep_sub, hdm, Nat.add_assoc, hreq]
                have hmul : L * q + L = L * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
                rw [hmul, Nat.mul_div_right _ (by omega : 0 < L)]
              have hr' : (t + 1 - a) % L = 0 := by
                rw [hstep_sub, hdm, Nat.add_assoc, hreq]
                have hmul : L * q + L = L * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
                rw [hmul, Nat.mul_mod_right]
              rw [hq', hr', Nat.add_zero]
              have hidx : (a + r) + 1 = b := by omega
              rw [hidx] at hd
              refine And.intro (by rw [hst]; exact hd.1) ?_
              have hpos : posAdd (seq a).1 (posScale ((q + 1 : Nat) : Int) v) =
                  posAdd (posAdd (seq b).1 (posScale (q : Int) v)) (0, 0) := by
                apply Prod.ext <;> simp only [posAdd, posScale, posSub, v]
                . rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
                . rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
              rw [posAdd_zero] at hpos
              rw [hpos, hd.2, posAdd_assoc, posAdd_comm d.vec (posScale (q : Int) v), <- posAdd_assoc]
    let R : Nat := finMax (b + 1) (fun i => norm1 (seq i.1).1)
    refine Exists.intro R (Exists.intro v (Exists.intro seq' (And.intro hbr' ?_)))
    intro t
    unfold InLineBand
    simp only [hv_ne, ite_false]
    dsimp only [seq']
    by_cases ht : t < a
    . simp only [ht, ite_true]
      have hle : norm1 (seq t).1 <= R := le_finMax (b + 1) (fun i => norm1 (seq i.1).1)
        (Fin.mk t (by omega))
      exact Nat.le_trans (natAbs_det2_le (seq t).1 v) (Nat.mul_le_mul_right (norm1 v) hle)
    . simp only [ht, ite_false]
      have hr : (t - a) % L < L := Nat.mod_lt _ (by omega)
      rw [det2_posAdd_left, det2_posScale_left, det2_self, Int.mul_zero, Int.add_zero]
      have hle : norm1 (seq (a + (t - a) % L)).1 <= R :=
        le_finMax (b + 1) (fun i => norm1 (seq i.1).1) (Fin.mk (a + (t - a) % L) (by omega))
      exact Nat.le_trans (natAbs_det2_le _ v) (Nat.mul_le_mul_right (norm1 v) hle)

/-! ## Section 3: Zero-Walk Cycle Excision and Proposition 18 -/

/-- Shifting every position in a `cfgZero`-walk by `off` yields a valid `cfgZero`-walk. -/
theorem zeroWalk_shift {A : AltPWA (Fin 2)} (off : Pos) {p1 p2 : Pos} {v1 v2 : Fin A.numStates}
    {w : List (Prod Pos (Fin A.numStates))} (h : FiniteWalk A cfgZero p1 v1 p2 v2 w) :
    FiniteWalk A cfgZero (posAdd off p1) v1 (posAdd off p2) v2
      (w.map fun pv => (posAdd off pv.1, pv.2)) := by
  induction h with
  | nil p v hl => exact FiniteWalk.nil (posAdd off p) v hl
  | cons p v v' d q u w' hl hedge hrest ih =>
    have hpos : posAdd off (posAdd p d.vec) = posAdd (posAdd off p) d.vec :=
      (posAdd_assoc off p d.vec).symm
    rw [hpos] at ih
    exact FiniteWalk.cons (posAdd off p) v v' d (posAdd off q) u _ hl hedge ih

/-- Concatenating two matching `cfgZero`-walks produces a valid `cfgZero`-walk whose length is
`w1.length + w2.length - 1`. -/
theorem zeroWalk_append {A : AltPWA (Fin 2)} {p1 p2 p3 : Pos} {v1 v2 v3 : Fin A.numStates}
    {w1 w2 : List (Prod Pos (Fin A.numStates))}
    (h1 : FiniteWalk A cfgZero p1 v1 p2 v2 w1)
    (h2 : FiniteWalk A cfgZero p2 v2 p3 v3 w2) :
    exists w : List (Prod Pos (Fin A.numStates)),
      FiniteWalk A cfgZero p1 v1 p3 v3 w /\ w.length + 1 = w1.length + w2.length := by
  induction h1 with
  | nil p v _ => exact Exists.intro w2 (And.intro h2 (by simp [Nat.add_comm]))
  | cons p v v' d q u w' hl hedge hrest ih =>
    cases ih h2 with | intro w hw =>
    refine Exists.intro ((p, v) :: w) (And.intro (FiniteWalk.cons p v v' d p3 v3 w hl hedge hw.1) ?_)
    simp only [List.length_cons]
    have := hw.2
    omega

/-- Basic length and displacement bounds for a `cfgZero`-walk. -/
theorem zeroWalk_bounds {A : AltPWA (Fin 2)} {p1 p2 : Pos} {v1 v2 : Fin A.numStates}
    {w : List (Prod Pos (Fin A.numStates))} (h : FiniteWalk A cfgZero p1 v1 p2 v2 w) :
    1 <= w.length /\ norm1 (posSub p2 p1) <= w.length - 1 := by
  induction h with
  | nil p v _ =>
    refine And.intro (by simp) ?_
    have h0 : posSub p p = (0, 0) := by cases p; apply Prod.ext <;> simp only [posSub] <;> omega
    rw [h0]; simp [norm1]
  | cons p v v' d q u w' _ _ _ ih =>
    refine And.intro (by simp) ?_
    have hsub : posSub q p = posAdd (posSub q (posAdd p d.vec)) d.vec := by
      cases p; cases q; cases d.vec; apply Prod.ext <;> simp only [posSub, posAdd] <;> omega
    rw [hsub]
    have htri := norm1_posAdd_le (posSub q (posAdd p d.vec)) d.vec
    have hd := Dir5.norm1_vec_le_one d
    simp only [List.length_cons]
    omega

/-- Indexing characterization of a `FiniteWalk` on `cfgZero`. -/
theorem zeroWalk_indexed {A : AltPWA (Fin 2)} {p1 p2 : Pos} {v1 v2 : Fin A.numStates}
    {w : List (Prod Pos (Fin A.numStates))} (h : FiniteWalk A cfgZero p1 v1 p2 v2 w) :
    (forall (i : Nat) (hi : i < w.length),
      A.label (w[i]).2 = cfgZero (w[i]).1 /\ norm1 (posSub (w[i]).1 p1) <= i) /\
    (forall (h0 : 0 < w.length), w[0] = (p1, v1)) /\
    (forall (hl : w.length - 1 < w.length), w[w.length - 1] = (p2, v2)) /\
    (forall (i : Nat) (hi : i + 1 < w.length), exists d : Dir5,
      A.edge (w[i]).2 (w[i + 1]).2 d = true /\
      (w[i + 1]).1 = posAdd (w[i]).1 d.vec) := by
  induction h with
  | nil p v hl =>
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro i hi
      have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst hi0
      refine And.intro hl ?_
      have h0 : posSub p p = (0, 0) := by cases p; apply Prod.ext <;> simp only [posSub] <;> omega
      simp only [List.getElem_cons_zero, h0, norm1]; omega
    . intro _; rfl
    . intro _; rfl
    . intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  | cons p v v' d q u w' hl hedge hrest ih =>
    have hw' := (zeroWalk_bounds hrest).1
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro i hi
      cases i with
      | zero =>
        refine And.intro hl ?_
        have h0 : posSub p p = (0, 0) := by cases p; apply Prod.ext <;> simp only [posSub] <;> omega
        simp only [List.getElem_cons_zero, h0, norm1]; omega
      | succ k =>
        have hk : k < w'.length := by simp only [List.length_cons] at hi; omega
        have hih := ih.1 k hk
        simp only [List.getElem_cons_succ]
        refine And.intro hih.1 ?_
        have hsub : posSub (w'[k]).1 p = posAdd (posSub (w'[k]).1 (posAdd p d.vec)) d.vec := by
          cases p; cases d.vec; cases (w'[k]).1
          apply Prod.ext <;> simp only [posSub, posAdd] <;> omega
        rw [hsub]
        have htri := norm1_posAdd_le (posSub (w'[k]).1 (posAdd p d.vec)) d.vec
        have hd := Dir5.norm1_vec_le_one d
        omega
    . intro _; rfl
    . intro _
      have hlen : ((p, v) :: w').length - 1 = (w'.length - 1) + 1 := by
        simp only [List.length_cons]; omega
      simp only [hlen, List.getElem_cons_succ]
      exact ih.2.2.1 (by omega)
    . intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [ih.2.1 (by omega)]
        exact Exists.intro d (And.intro hedge rfl)
      | succ k =>
        simp only [List.getElem_cons_succ]
        exact ih.2.2.2 k (by simp only [List.length_cons] at hi; omega)

/-- Split a `cfgZero`-walk at any valid vertex index `idx < w.length`, preserving prefix
elements verbatim. -/
theorem zeroWalk_split {A : AltPWA (Fin 2)} {p1 p2 : Pos} {v1 v2 : Fin A.numStates}
    {w : List (Prod Pos (Fin A.numStates))} (h : FiniteWalk A cfgZero p1 v1 p2 v2 w) :
    forall (idx : Nat) (hidx : idx < w.length),
      exists (w1 w2 : List (Prod Pos (Fin A.numStates))),
        FiniteWalk A cfgZero p1 v1 (w[idx]).1 (w[idx]).2 w1 /\
        FiniteWalk A cfgZero (w[idx]).1 (w[idx]).2 p2 v2 w2 /\
        w1.length = idx + 1 /\ w1.length + w2.length = w.length + 1 /\
        (forall (m : Nat) (hm1 : m < w1.length) (hm2 : m < w.length), w1[m]'hm1 = w[m]'hm2) := by
  induction h with
  | nil p v hl =>
    intro idx hidx
    have hz : idx = 0 := by simp only [List.length_cons, List.length_nil] at hidx; omega
    subst hz
    refine Exists.intro [(p, v)] (Exists.intro [(p, v)]
      (And.intro (FiniteWalk.nil p v hl) (And.intro (FiniteWalk.nil p v hl)
        (And.intro rfl (And.intro rfl ?_)))))
    intro m hm1 _
    have hm0 : m = 0 := by simp only [List.length_cons, List.length_nil] at hm1; omega
    subst hm0; rfl
  | cons p v v' d q u w' hl hedge hrest ih =>
    intro idx hidx
    cases idx with
    | zero =>
      refine Exists.intro [(p, v)] (Exists.intro ((p, v) :: w')
        (And.intro (FiniteWalk.nil p v hl)
          (And.intro (FiniteWalk.cons p v v' d q u w' hl hedge hrest)
            (And.intro rfl (And.intro (by simp only [List.length_cons, List.length_nil]; omega) ?_)))))
      intro m hm1 _
      have hm0 : m = 0 := by simp only [List.length_cons, List.length_nil] at hm1; omega
      subst hm0; rfl
    | succ k =>
      have hk : k < w'.length := by simp only [List.length_cons] at hidx; omega
      cases ih k hk with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
      refine Exists.intro ((p, v) :: w1) (Exists.intro w2
        (And.intro (FiniteWalk.cons p v v' d _ _ w1 hl hedge hw2.1)
          (And.intro hw2.2.1 (And.intro (by simp only [List.length_cons]; omega)
            (And.intro (by simp only [List.length_cons]; omega) ?_)))))
      intro m hm1 hm2
      cases m with
      | zero => rfl
      | succ m' =>
        simp only [List.getElem_cons_succ]
        exact hw2.2.2.2.2 m' (by simp only [List.length_cons] at hm1; omega)
          (by simp only [List.length_cons] at hm2; omega)

/-- States reachable from `(0, 0)` and `A.init 0` along a `cfgZero`-walk (`S_0`). -/
def ZeroReachable (A : AltPWA (Fin 2)) (v : Fin A.numStates) : Prop :=
  exists (p : Pos) (w : List (Prod Pos (Fin A.numStates))),
    FiniteWalk A cfgZero (0, 0) (A.init (Fin.mk 0 (by omega))) p v w

/-- Bounded-length `S_0` cycle displacements (`P_0`): displacement `dv` of any nonempty
`cfgZero`-cycle of length `2 <= w.length <= A.numStates + 1` based at a `ZeroReachable` state. -/
def InP0 (A : AltPWA (Fin 2)) (dv : Pos) : Prop :=
  exists (v : Fin A.numStates) (w : List (Prod Pos (Fin A.numStates))),
    ZeroReachable A v /\ 2 <= w.length /\ w.length <= A.numStates + 1 /\
    FiniteWalk A cfgZero (0, 0) v dv v w

/-- Single-step cycle excision: any `cfgZero`-walk starting at a `ZeroReachable` state with
length `>= C + 2` has a bounded `P_0`-cycle whose excision produces a strictly shorter walk
with endpoint shifted by `-dv`. -/
theorem zeroWalk_excise_cycle {A : AltPWA (Fin 2)} {p1 p2 : Pos} {v1 v2 : Fin A.numStates}
    {w : List (Prod Pos (Fin A.numStates))} (hreach : ZeroReachable A v1)
    (h : FiniteWalk A cfgZero p1 v1 p2 v2 w) (hlen : A.numStates + 2 <= w.length) :
    exists (dv : Pos) (w' : List (Prod Pos (Fin A.numStates))),
      InP0 A dv /\ w'.length < w.length /\
      FiniteWalk A cfgZero p1 v1 (posSub p2 dv) v2 w' := by
  let C := A.numStates
  let stateAt : Fin (C + 1) -> Fin C := fun i => (w[i.1]'(by omega)).2
  have hpig := fin_pigeonhole C stateAt
  cases hpig with | intro i hi => cases hi with | intro j hij =>
  have hi_lt : i.1 < w.length := by omega
  have hj_lt : j.1 < w.length := by omega
  have hsp2 := zeroWalk_split h j.1 hj_lt
  cases hsp2 with | intro w0j hw0j => cases hw0j with | intro wjend hwjend =>
  have hi_lt' : i.1 < w0j.length := by omega
  have hsp1 := zeroWalk_split hwjend.1 i.1 hi_lt'
  cases hsp1 with | intro w0i hw0i => cases hw0i with | intro wij hwij =>
  have hget : w0j[i.1]'hi_lt' = w[i.1]'hi_lt := hwjend.2.2.2.2 i.1 hi_lt' hi_lt
  let pi : Pos := (w0j[i.1]'hi_lt').1
  let pj : Pos := (w[j.1]'hj_lt).1
  let vm : Fin C := (w[j.1]'hj_lt).2
  have hvm : (w0j[i.1]'hi_lt').2 = vm := by
    rw [hget]; exact hij.2
  let dv : Pos := posSub pj pi
  have hreach_vm : ZeroReachable A vm := by
    cases hreach with | intro p0 hp0 => cases hp0 with | intro w0 hw0 =>
    have hw0i_sh := zeroWalk_shift (posSub p0 p1) hwij.1
    have hstart : posAdd (posSub p0 p1) p1 = p0 := posAdd_posSub p0 p1
    rw [hstart, hvm] at hw0i_sh
    cases zeroWalk_append hw0 hw0i_sh with | intro wt hwt =>
    exact Exists.intro (posAdd (posSub p0 p1) pi) (Exists.intro wt hwt.1)
  have hp0 : InP0 A dv := by
    have hcyc := zeroWalk_shift (posNeg pi) hwij.2.1
    have hs1 : posAdd (posNeg pi) pi = (0, 0) := by
      rw [posAdd_comm]; exact posAdd_posNeg pi
    have hs2 : posAdd (posNeg pi) pj = dv := by
      dsimp only [dv]
      cases pj; cases pi; apply Prod.ext <;> simp only [posAdd, posNeg, posSub] <;> omega
    rw [hvm] at hcyc
    change FiniteWalk A cfgZero (posAdd (posNeg pi) pi) vm (posAdd (posNeg pi) pj) vm _ at hcyc
    rw [hs1, hs2] at hcyc
    refine Exists.intro vm (Exists.intro _ (And.intro hreach_vm (And.intro ?_ (And.intro ?_ hcyc))))
    . simp only [List.length_map]; omega
    . simp only [List.length_map]; omega
  have htail := zeroWalk_shift (posNeg dv) hwjend.2.1
  have ht1 : posAdd (posNeg dv) pj = pi := by
    dsimp only [dv]
    cases pj; cases pi; apply Prod.ext <;> simp only [posAdd, posNeg, posSub] <;> omega
  have ht2 : posAdd (posNeg dv) p2 = posSub p2 dv := by
    cases p2; cases dv; apply Prod.ext <;> simp only [posAdd, posNeg, posSub] <;> omega
  change FiniteWalk A cfgZero (posAdd (posNeg dv) pj) vm (posAdd (posNeg dv) p2) v2 _ at htail
  rw [ht1, ht2] at htail
  have hhead : FiniteWalk A cfgZero p1 v1 pi vm w0i := by
    have h1 := hwij.1
    rw [hvm] at h1
    exact h1
  cases zeroWalk_append hhead htail with | intro w' hw' =>
  refine Exists.intro dv (Exists.intro w' (And.intro hp0 (And.intro ?_ hw'.1)))
  have hlen_tail : (wjend.map fun pv => (posAdd (posNeg dv) pv.1, pv.2)).length = wjend.length :=
    List.length_map _
  have hsum := hw'.2
  rw [hlen_tail] at hsum
  omega

/-- If every bounded `S_0`-cycle vector in `P_0` is colinear to `v0`, then every `cfgZero`-walk
starting from any `ZeroReachable` state has displacement inside `InLineBand v0 A.numStates`. -/
theorem zeroWalk_in_band_of_colinear {A : AltPWA (Fin 2)} {v0 : Pos}
    (hcol : forall dv : Pos, InP0 A dv ->
      (v0 = (0, 0) -> dv = (0, 0)) /\ (Not (v0 = (0, 0)) -> det2 dv v0 = 0)) :
    forall (n : Nat) (p1 p2 : Pos) (v1 v2 : Fin A.numStates)
      (w : List (Prod Pos (Fin A.numStates))),
      w.length <= n -> ZeroReachable A v1 ->
      FiniteWalk A cfgZero p1 v1 p2 v2 w ->
      InLineBand v0 A.numStates (posSub p2 p1) := by
  intro n
  induction n with
  | zero =>
    intro p1 p2 v1 v2 w hlen _ hwalk
    have hpos := (zeroWalk_bounds hwalk).1
    omega
  | succ n ih =>
    intro p1 p2 v1 v2 w hlen hreach hwalk
    by_cases hshort : w.length <= A.numStates + 1
    . have hnorm : norm1 (posSub p2 p1) <= A.numStates := by
        have hb := (zeroWalk_bounds hwalk).2; omega
      unfold InLineBand
      by_cases hv0 : v0 = (0, 0)
      . simp only [hv0, ite_true]; exact hnorm
      . simp only [hv0, ite_false]
        exact Nat.le_trans (natAbs_det2_le (posSub p2 p1) v0)
          (Nat.mul_le_mul_right (norm1 v0) hnorm)
    . have hex := zeroWalk_excise_cycle hreach hwalk (by omega)
      cases hex with | intro dv hdv => cases hdv with | intro w' hw' =>
      have hband := ih p1 (posSub p2 dv) v1 v2 w' (by omega) hreach hw'.2.2
      have hdv_col := hcol dv hw'.1
      unfold InLineBand at hband |-
      by_cases hv0 : v0 = (0, 0)
      . simp only [hv0, ite_true] at hband |-
        have hdv0 : dv = (0, 0) := hdv_col.1 hv0
        have heq : posSub (posSub p2 dv) p1 = posSub p2 p1 := by
          rw [hdv0]; cases p2; cases p1; apply Prod.ext <;> simp only [posSub] <;> omega
        rw [<- heq]; exact hband
      . simp only [hv0, ite_false] at hband |-
        have hdet0 : det2 dv v0 = 0 := hdv_col.2 hv0
        have hdecomp : posSub p2 p1 = posAdd (posSub (posSub p2 dv) p1) dv := by
          cases p2; cases p1; cases dv; apply Prod.ext <;> simp only [posSub, posAdd] <;> omega
        rw [hdecomp, det2_posAdd_left, hdet0, Int.add_zero]
        exact hband

/-- Every `ZeroReachable` state is reachable from `(0, 0)` and `A.init 0` by a `cfgZero`-walk
of length at most `A.numStates + 1`. -/
theorem zeroReachable_short {A : AltPWA (Fin 2)} {v : Fin A.numStates}
    (hreach : ZeroReachable A v) :
    exists (p : Pos) (w : List (Prod Pos (Fin A.numStates))),
      FiniteWalk A cfgZero (0, 0) (A.init (Fin.mk 0 (by omega))) p v w /\
      w.length <= A.numStates + 1 := by
  cases hreach with | intro p0 hp0 => cases hp0 with | intro w0 hw0 =>
  let P : Nat -> Prop := fun len =>
    exists (p : Pos) (w : List (Prod Pos (Fin A.numStates))),
      w.length = len /\ FiniteWalk A cfgZero (0, 0) (A.init (Fin.mk 0 (by omega))) p v w
  have hex : exists t, t <= w0.length /\ P t :=
    Exists.intro w0.length (And.intro (Nat.le_refl _) (Exists.intro p0 (Exists.intro w0 (And.intro rfl hw0))))
  have hmin := exists_least_nat_le P w0.length hex
  cases hmin with | intro len hlen =>
  cases hlen.2.1 with | intro p hp => cases hp with | intro w hw =>
  refine Exists.intro p (Exists.intro w (And.intro hw.2 ?_))
  apply Classical.byContradiction
  intro hgt
  have hr0 : ZeroReachable A (A.init (Fin.mk 0 (by omega))) :=
    Exists.intro (0, 0) (Exists.intro [((0, 0), A.init (Fin.mk 0 (by omega)))]
      (FiniteWalk.nil (0, 0) (A.init (Fin.mk 0 (by omega))) (A.init_label _)))
  have hex2 := zeroWalk_excise_cycle hr0 hw.2 (by omega)
  cases hex2 with | intro dv hdv => cases hdv with | intro w' hw' =>
  exact hlen.2.2 w'.length (by omega)
    (Exists.intro (posSub p dv) (Exists.intro w' (And.intro rfl hw'.2.2)))

/-- Every bounded `S_0`-cycle vector `dv` in `P_0` generates an infinite `cfgZero`-branch
from `(k, A.init 0)` whose displacements from `k` remain inside `InPosBand dv (2 * C)`. -/
theorem inP0_to_branch {A : AltPWA (Fin 2)} {dv : Pos} (hp0 : InP0 A dv) (k : Pos) :
    exists seq : Nat -> Prod Pos (Fin A.numStates),
      IsInfiniteBranch A cfgZero k (A.init (Fin.mk 0 (by omega))) seq /\
      (forall t : Nat, InPosBand dv (2 * A.numStates) (posSub (seq t).1 k)) := by
  cases hp0 with | intro v hv => cases hv with | intro w2 hw2 =>
  have hr := zeroReachable_short hw2.1
  cases hr with | intro p0 hp0 => cases hp0 with | intro w1 hw1 =>
  have hw1_b := zeroWalk_bounds hw1.1
  have hw1_i := zeroWalk_indexed hw1.1
  have hw2_i := zeroWalk_indexed hw2.2.2.2
  let L1 : Nat := w1.length - 1
  let L2 : Nat := w2.length - 1
  have hL2 : 1 <= L2 := by omega
  let seq : Nat -> Prod Pos (Fin A.numStates) := fun t =>
    if ht : t < L1 then
      let pv := w1[t]'(by omega)
      (posAdd k pv.1, pv.2)
    else
      let q := (t - L1) / L2
      let r := (t - L1) % L2
      let pv := w2[r]'(by have := Nat.mod_lt (t - L1) (by omega : 0 < L2); omega)
      (posAdd k (posAdd (posAdd p0 pv.1) (posScale (q : Int) dv)), pv.2)
  have hbr : IsInfiniteBranch A cfgZero k (A.init (Fin.mk 0 (by omega))) seq := by
    refine And.intro ?_ (And.intro ?_ ?_)
    . dsimp only [seq]
      by_cases h0 : 0 < L1
      . simp only [h0, dite_true]
        rw [hw1_i.2.1 (by omega)]
        exact Prod.ext (posAdd_zero k) rfl
      . have hL1z : L1 = 0 := by omega
        have hp0_eq : (p0, v) = ((0, 0), A.init (Fin.mk 0 (by omega))) := by
          have h1 := hw1_i.2.1 (by omega)
          have h2 := hw1_i.2.2.1 (by omega)
          have heq_el : w1[w1.length - 1]'(by omega) = w1[0]'(by omega) := by congr 1
          rw [<- h2, heq_el, h1]
        simp only [h0, dite_false]
        simp only [hL1z, Nat.sub_zero, Nat.zero_div, Nat.zero_mod]
        rw [hw2_i.2.1 (by omega)]
        have hp0_1 : p0 = (0, 0) := congrArg Prod.fst hp0_eq
        have hp0_2 : v = A.init (Fin.mk 0 (by omega)) := congrArg Prod.snd hp0_eq
        apply Prod.ext
        . dsimp only
          have hs0 : posScale ((0 : Nat) : Int) dv = (0, 0) := by
            cases dv; apply Prod.ext <;> simp only [posScale] <;> omega
          rw [hp0_1, posAdd_zero, hs0, posAdd_zero, posAdd_zero]
        . exact hp0_2
    . intro t
      dsimp only [seq]
      by_cases ht : t < L1
      . simp only [ht, dite_true]
        exact (hw1_i.1 t (by omega)).1
      . simp only [ht, dite_false]
        exact (hw2_i.1 ((t - L1) % L2) (by have := Nat.mod_lt (t - L1) (by omega : 0 < L2); omega)).1
    . intro t
      dsimp only [seq]
      by_cases ht1 : t + 1 < L1
      . have ht : t < L1 := by omega
        simp only [ht, ht1, dite_true]
        cases hw1_i.2.2.2 t (by omega) with | intro d hd =>
        refine Exists.intro d (And.intro hd.1 ?_)
        rw [hd.2, posAdd_assoc]
      . by_cases ht : t < L1
        . have heq : t + 1 = L1 := by omega
          simp only [ht, ht1, dite_true, dite_false]
          simp only [heq, Nat.sub_self, Nat.zero_div, Nat.zero_mod]
          cases hw1_i.2.2.2 t (by omega) with | intro d hd =>
          have hlast := hw1_i.2.2.1 (by omega)
          have hstep1 : w1[t + 1]'(by omega) = (p0, v) := by
            have hconv : w1[t + 1]'(by omega) = w1[w1.length - 1]'(by omega) := by congr 1
            rw [hconv]; exact hlast
          rw [hstep1] at hd
          dsimp only at hd
          rw [hw2_i.2.1 (by omega)]
          refine Exists.intro d (And.intro hd.1 ?_)
          dsimp only
          have hs0 : posScale ((0 : Nat) : Int) dv = (0, 0) := by
            cases dv; apply Prod.ext <;> simp only [posScale] <;> omega
          have hd2 : p0 = posAdd (w1[t]'(by omega)).1 d.vec := hd.2
          rw [posAdd_zero, hs0, posAdd_zero]
          exact Eq.trans (congrArg (posAdd k) hd2) (posAdd_assoc k (w1[t]'(by omega)).1 d.vec).symm
        . simp only [ht, ht1, dite_false]
          let q := (t - L1) / L2
          let r := (t - L1) % L2
          have hr : r < L2 := Nat.mod_lt (t - L1) (by omega)
          have hdm : t - L1 = L2 * q + r := (Nat.div_add_mod (t - L1) L2).symm
          have hstep_sub : t + 1 - L1 = (t - L1) + 1 := by omega
          cases hw2_i.2.2.2 r (by omega) with | intro d hd =>
          by_cases hrmax : r + 1 < L2
          . have hq' : (t + 1 - L1) / L2 = q := by
              rw [hstep_sub, hdm, Nat.add_assoc, Nat.mul_add_div (by omega : 0 < L2),
                Nat.div_eq_of_lt hrmax, Nat.add_zero]
            have hr' : (t + 1 - L1) % L2 = r + 1 := by
              rw [hstep_sub, hdm, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hrmax]
            refine Exists.intro d ?_
            simp only [hq', hr']
            refine And.intro hd.1 ?_
            rw [hd.2]
            dsimp only [q, r]
            cases k; cases p0; cases (w2[(t - L1) % L2]'(by omega)).1; cases dv; cases d.vec
            apply Prod.ext <;> simp only [posAdd, posScale] <;> omega
          . have hreq : r + 1 = L2 := by omega
            have hq' : (t + 1 - L1) / L2 = q + 1 := by
              rw [hstep_sub, hdm, Nat.add_assoc, hreq]
              have hmul : L2 * q + L2 = L2 * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
              rw [hmul, Nat.mul_div_right _ (by omega : 0 < L2)]
            have hr' : (t + 1 - L1) % L2 = 0 := by
              rw [hstep_sub, hdm, Nat.add_assoc, hreq]
              have hmul : L2 * q + L2 = L2 * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
              rw [hmul, Nat.mul_mod_right]
            have hlast := hw2_i.2.2.1 (by omega)
            have hconv : w2[r + 1]'(by omega) = (dv, v) := by
              have hc : w2[r + 1]'(by omega) = w2[w2.length - 1]'(by omega) := by congr 1
              rw [hc]; exact hlast
            rw [hconv] at hd
            refine Exists.intro d ?_
            simp only [hq', hr']
            rw [hw2_i.2.1 (by omega)]
            refine And.intro hd.1 ?_
            dsimp only
            rw [posAdd_zero]
            have hstep : posScale ((q + 1 : Nat) : Int) dv =
                posAdd (posScale (q : Int) dv) dv := by
              cases dv
              apply Prod.ext <;> simp only [posScale, posAdd]
              . rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
              . rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
            rw [hstep]
            have hdv : dv = posAdd (w2[r]'(by omega)).1 d.vec := hd.2
            dsimp only [q, r] at hdv |-
            generalize (posScale (((t - L1) / L2 : Nat) : Int) dv) = sc
            have hassoc : forall a b c e f : Pos,
                posAdd a (posAdd b (posAdd c (posAdd e f))) =
                posAdd (posAdd a (posAdd (posAdd b e) c)) f := by
              intro a b c e f
              cases a; cases b; cases c; cases e; cases f
              apply Prod.ext <;> simp only [posAdd] <;> omega
            exact Eq.trans (congrArg (fun z => posAdd k (posAdd p0 (posAdd sc z))) hdv)
              (hassoc k p0 sc (w2[(t - L1) % L2]'(by omega)).1 d.vec)
  refine Exists.intro seq (And.intro hbr ?_)
  intro t
  dsimp only [seq]
  by_cases ht : t < L1
  . simp only [ht, dite_true]
    refine Exists.intro (w1[t]'(by omega)).1 (Exists.intro 0 (And.intro ?_ ?_))
    . have hn := (hw1_i.1 t (by omega)).2
      have hs : posSub (w1[t]'(by omega)).1 (0, 0) = (w1[t]'(by omega)).1 := by
        cases (w1[t]'(by omega)).1; apply Prod.ext <;> simp only [posSub] <;> omega
      rw [hs] at hn; omega
    . cases k; cases (w1[t]'(by omega)).1; cases dv
      apply Prod.ext <;> simp only [posSub, posAdd, posScale] <;> omega
  . simp only [ht, dite_false]
    let q := (t - L1) / L2
    let r := (t - L1) % L2
    have hr : r < L2 := Nat.mod_lt (t - L1) (by omega)
    refine Exists.intro (posAdd p0 (w2[r]'(by omega)).1) (Exists.intro q (And.intro ?_ ?_))
    . have hn1 : norm1 p0 <= A.numStates := by
        have hb := hw1_b.2
        have hs : posSub p0 (0, 0) = p0 := by cases p0; apply Prod.ext <;> simp only [posSub] <;> omega
        rw [hs] at hb; omega
      have hn2 : norm1 (w2[r]'(by omega)).1 <= A.numStates := by
        have hn := (hw2_i.1 r (by omega)).2
        have hs : posSub (w2[r]'(by omega)).1 (0, 0) = (w2[r]'(by omega)).1 := by
          cases (w2[r]'(by omega)).1; apply Prod.ext <;> simp only [posSub] <;> omega
        rw [hs] at hn; omega
      have htri := norm1_posAdd_le p0 (w2[r]'(by omega)).1
      omega
    . dsimp only [q, r]
      cases k; cases p0; cases (w2[(t - L1) % L2]'(by omega)).1; cases dv
      apply Prod.ext <;> simp only [posSub, posAdd, posScale] <;> omega

/-- A prefix of a `cfgOne`-branch that stays away from `(0, 0)` forms a valid `cfgZero`-walk. -/
theorem branch_prefix_zeroWalk {A : AltPWA (Fin 2)} {k : Pos} {v : Fin A.numStates}
    {seq : Nat -> Prod Pos (Fin A.numStates)} (hbr : IsInfiniteBranch A cfgOne k v seq) :
    forall (N : Nat), (forall u : Nat, u <= N -> Not ((seq u).1 = (0, 0))) ->
      exists w : List (Prod Pos (Fin A.numStates)),
        FiniteWalk A cfgZero k v (seq N).1 (seq N).2 w := by
  intro N
  induction N with
  | zero =>
    intro hne
    have hl := hbr.2.1 0
    have h0 := hne 0 (Nat.le_refl 0)
    unfold cfgOne at hl
    simp only [h0, ite_false] at hl
    rw [hbr.1] at hl |-
    exact Exists.intro [(k, v)] (FiniteWalk.nil k v hl)
  | succ N ih =>
    intro hne
    cases ih (fun u hu => hne u (by omega)) with | intro w1 hw1 =>
    cases hbr.2.2 N with | intro d hd =>
    have hlN := hbr.2.1 N
    have hlN1 := hbr.2.1 (N + 1)
    have hneN := hne N (by omega)
    have hneN1 := hne (N + 1) (Nat.le_refl _)
    unfold cfgOne at hlN hlN1
    simp only [hneN, ite_false] at hlN
    simp only [hneN1, ite_false] at hlN1
    have hstep : FiniteWalk A cfgZero (seq N).1 (seq N).2 (seq (N + 1)).1 (seq (N + 1)).2
        [(seq N), (seq (N + 1))] := by
      have hnil : FiniteWalk A cfgZero (posAdd (seq N).1 d.vec) (seq (N + 1)).2
          (seq (N + 1)).1 (seq (N + 1)).2 [(seq (N + 1))] := by
        rw [<- hd.2]; exact FiniteWalk.nil _ _ (by rw [hd.2]; exact hlN1)
      exact FiniteWalk.cons (seq N).1 (seq N).2 (seq (N + 1)).2 d
        (seq (N + 1)).1 (seq (N + 1)).2 [(seq (N + 1))] hlN hd.1 hnil
    cases zeroWalk_append hw1 hstep with | intro w hw =>
    exact Exists.intro w hw.1

/-- Splice two infinite branches `seq1` and `seq2` on `x` at step `t0` where `seq1 t0 = (q, u)`. -/
theorem branch_splice {Sigma : Type} {A : AltPWA Sigma} {x : Config2D Sigma}
    {k q : Pos} {v u : Fin A.numStates} {t0 : Nat}
    {seq1 seq2 : Nat -> Prod Pos (Fin A.numStates)}
    (h1 : IsInfiniteBranch A x k v seq1) (h2 : IsInfiniteBranch A x q u seq2)
    (hmid : seq1 t0 = (q, u)) :
    IsInfiniteBranch A x k v (fun t => if t < t0 then seq1 t else seq2 (t - t0)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . by_cases h0 : 0 < t0
    . simp only [h0, ite_true]; exact h1.1
    . have hz : t0 = 0 := by omega
      simp only [h0, ite_false]
      simp only [hz, Nat.sub_zero]
      rw [h2.1, <- hmid, hz]; exact h1.1
  . intro t
    by_cases ht : t < t0
    . simp only [ht, ite_true]; exact h1.2.1 t
    . simp only [ht, ite_false]; exact h2.2.1 (t - t0)
  . intro t
    by_cases ht1 : t + 1 < t0
    . have ht : t < t0 := by omega
      simp only [ht, ht1, ite_true]; exact h1.2.2 t
    . by_cases ht : t < t0
      . have heq : t + 1 = t0 := by omega
        simp only [ht, ht1, ite_true, ite_false]
        simp only [heq, Nat.sub_self]
        rw [h2.1, <- hmid, <- heq]
        exact h1.2.2 t
      . simp only [ht, ht1, ite_false]
        have hsub : t + 1 - t0 = (t - t0) + 1 := by omega
        rw [hsub]; exact h2.2.2 (t - t0)

/-- Finite list enumerating all lattice points in `[-r, r] x [-r, r]` (covering `Ball(0, r)`). -/
def ballList (r : Nat) : List Pos :=
  (List.finRange (2 * r + 1)).flatMap fun a =>
    (List.finRange (2 * r + 1)).map fun b =>
      ((a.1 : Int) - (r : Int), (b.1 : Int) - (r : Int))

/-- Every lattice position with `norm1 p <= r` belongs to `ballList r`. -/
theorem mem_ballList_of_norm1_le {r : Nat} {p : Pos} (h : norm1 p <= r) :
    Membership.mem (ballList r) p := by
  cases p with | mk px py =>
  simp only [norm1] at h
  let a : Fin (2 * r + 1) := Fin.mk (px + (r : Int)).toNat (by omega)
  let b : Fin (2 * r + 1) := Fin.mk (py + (r : Int)).toNat (by omega)
  unfold ballList
  rw [List.mem_flatMap]
  refine Exists.intro a (And.intro (List.mem_finRange a) ?_)
  rw [List.mem_map]
  refine Exists.intro b (And.intro (List.mem_finRange b) ?_)
  apply Prod.ext <;> dsimp only [a, b] <;> omega

/-- Helper: maximum of a `Nat`-valued function over a list, computed via `List.foldl`. -/
def listMax {alpha : Type} (f : alpha -> Nat) (init : Nat) (ls : List alpha) : Nat :=
  ls.foldl (fun acc x => max acc (f x)) init

/-- `listMax` is at least its initial value. -/
theorem le_listMax_init {alpha : Type} (f : alpha -> Nat) (init : Nat) (ls : List alpha) :
    init <= listMax f init ls := by
  induction ls generalizing init with
  | nil => exact Nat.le_refl init
  | cons a tl ih =>
    unfold listMax
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init (f a)))

/-- `listMax` dominates `f x` for every `x` in the list. -/
theorem le_listMax_mem {alpha : Type} (f : alpha -> Nat) (init : Nat) (ls : List alpha)
    {x : alpha} (hx : Membership.mem ls x) : f x <= listMax f init ls := by
  induction ls generalizing init with
  | nil => cases hx
  | cons a tl ih =>
    cases hx with
    | head =>
      unfold listMax
      exact Nat.le_trans (Nat.le_max_right _ _) (le_listMax_init f (max init (f x)) tl)
    | tail _ htl =>
      exact ih (max init (f a)) htl

/-- Helper: `InLineBand v R` is invariant under negation of the point. -/
theorem inLineBand_posNeg_iff (v : Pos) (R : Nat) (p : Pos) :
    InLineBand v R (posNeg p) <-> InLineBand v R p := by
  unfold InLineBand
  by_cases hv : v = (0, 0)
  . simp only [hv, ite_true, norm1_posNeg]
  . simp only [hv, ite_false, det2_posNeg_left, Int.natAbs_neg]

/-- Proposition 18 (Hellouin de Menibus and Perrotin, STACS 2025): the sunny side up
subshift `X_ssu` is not accepted by any existential (`Sigma_1`) plane-walking automaton. -/
theorem prop18_xssu_not_in_sigma1 : Not (InSigma1 X_ssu) := by
  intro hSig
  cases hSig with | intro A hA =>
  have hEx : IsSigma1PWA A := hA.1
  have hAccIff : forall x, X_ssu x <-> Accepts A x := hA.2
  have hAccOne : Accepts A cfgOne := (hAccIff cfgOne).mp cfgOne_in_xssu
  let C : Nat := A.numStates
  have hreach0 : ZeroReachable A (A.init (Fin.mk 0 (by omega))) :=
    Exists.intro (0, 0) (Exists.intro [((0, 0), A.init (Fin.mk 0 (by omega)))]
      (FiniteWalk.nil (0, 0) (A.init (Fin.mk 0 (by omega))) (A.init_label _)))
  by_cases hCase2 : exists va vb : Pos, InP0 A va /\ InP0 A vb /\ Not (det2 va vb = 0)
  . -- Case 2: there exist two non-colinear bounded S_0-cycle vectors `va`, `vb`.
    cases hCase2 with | intro va hva => cases hva with | intro vb hvb =>
    have hP0a : InP0 A va := hvb.1
    have hP0b : InP0 A vb := hvb.2.1
    have hnc : Not (det2 va vb = 0) := hvb.2.2
    have hva_ne : Not (va = (0, 0)) := by
      intro hz; apply hnc; rw [hz]; cases vb; simp [det2]
    have hvb_ne : Not (vb = (0, 0)) := by
      intro hz; apply hnc; rw [hz]; cases va; simp [det2]
    have hna_pos : 1 <= norm1 va := by
      have h0 : Not (norm1 va = 0) := fun h => hva_ne ((norm1_eq_zero_iff va).mp h)
      omega
    have hnb_pos : 1 <= norm1 vb := by
      have h0 : Not (norm1 vb = 0) := fun h => hvb_ne ((norm1_eq_zero_iff vb).mp h)
      omega
    let W0 : Nat := 2 * C
    let r : Nat := W0 + 2 * W0 * norm1 vb * norm1 va
    have hpump_q : forall q : Pos,
        exists (R : Nat) (v : Pos) (seq : Nat -> Prod Pos (Fin C)),
          IsInfiniteBranch A cfgOne q (A.init (cfgOne q)) seq /\
          (forall t : Nat, InLineBand v R (seq t).1) := by
      intro q
      have hbr := (acceptFrom_iff_exists_branch A hEx cfgOne q (A.init (cfgOne q))).mp (hAccOne q)
      cases hbr with | intro seq hseq =>
      exact pump_cfgOne_branch hseq
    let Rof : Pos -> Nat := fun q => Classical.choose (hpump_q q)
    let vof : Pos -> Pos := fun q => Classical.choose (Classical.choose_spec (hpump_q q))
    let seqof : Pos -> (Nat -> Prod Pos (Fin C)) :=
      fun q => Classical.choose (Classical.choose_spec (Classical.choose_spec (hpump_q q)))
    have hspec_q : forall q : Pos,
        IsInfiniteBranch A cfgOne q (A.init (cfgOne q)) (seqof q) /\
        (forall t : Nat, InLineBand (vof q) (Rof q) (seqof q t).1) :=
      fun q => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpump_q q)))
    let bl : List Pos := ballList r
    let Rmax : Nat := listMax Rof (r + 1) bl
    let Mnorm : Nat := listMax (fun q => norm1 (vof q)) 0 bl
    let beta : Nat := 2 * W0 * norm1 va + Rmax * Mnorm + 1
    let alpha : Nat :=
      2 * W0 * norm1 vb + Rmax * norm1 vb + beta * norm1 vb * Mnorm + Rmax * Mnorm + 1
    let p : Pos := posAdd (posScale (alpha : Int) va) (posScale (beta : Int) vb)
    have hnc_pos : 1 <= (det2 va vb).natAbs := by
      have h0 : Not ((det2 va vb).natAbs = 0) := fun h => hnc (Int.natAbs_eq_zero.mp h)
      omega
    have hdet_p_vb : det2 p vb = (alpha : Int) * det2 va vb := by
      dsimp only [p]
      rw [det2_posAdd_left, det2_posScale_left, det2_posScale_left,
        det2_self, Int.mul_zero, Int.add_zero]
    have hdet_p_va : det2 p va = (beta : Int) * det2 vb va := by
      dsimp only [p]
      rw [det2_posAdd_left, det2_posScale_left, det2_posScale_left,
        det2_self, Int.mul_zero, Int.zero_add]
    have hnorm_p : Rmax < norm1 p := by
      have h1 : alpha <= (det2 p vb).natAbs := by
        rw [hdet_p_vb, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right alpha hnc_pos
      have h2 := natAbs_det2_le p vb
      have h3 : Rmax * norm1 vb < norm1 p * norm1 vb := by omega
      apply Classical.byContradiction
      intro hle
      have h4 : norm1 p * norm1 vb <= Rmax * norm1 vb :=
        Nat.mul_le_mul_right (norm1 vb) (by omega)
      omega
    have hp_ne : Not (p = (0, 0)) := by
      intro hz; rw [hz] at hnorm_p; simp only [norm1] at hnorm_p; omega
    have hp_avoid : forall q : Pos, Membership.mem bl q ->
        Not (InLineBand (vof q) (Rof q) p) /\ Not (InLineBand (vof q) (Rof q) (posNeg p)) := by
      intro q hq
      have hR : Rof q <= Rmax := le_listMax_mem Rof (r + 1) bl hq
      have hM : norm1 (vof q) <= Mnorm := le_listMax_mem (fun z => norm1 (vof z)) 0 bl hq
      have hmain : Not (InLineBand (vof q) (Rof q) p) := by
        unfold InLineBand
        by_cases hv : vof q = (0, 0)
        . simp only [hv, ite_true]; omega
        . simp only [hv, ite_false]
          have hgt : Rmax * norm1 (vof q) < (det2 p (vof q)).natAbs := by
            dsimp only [p]
            rw [det2_posAdd_left, det2_posScale_left, det2_posScale_left]
            by_cases hza : det2 va (vof q) = 0
            . rw [hza, Int.mul_zero, Int.zero_add, Int.natAbs_mul, Int.natAbs_natCast]
              have hzb : Not (det2 vb (vof q) = 0) := det2_noncolinear_aux hnc hv hza
              have hzb_pos : 1 <= (det2 vb (vof q)).natAbs := by
                have h0 : Not ((det2 vb (vof q)).natAbs = 0) :=
                  fun h => hzb (Int.natAbs_eq_zero.mp h)
                omega
              have h1 : beta <= beta * (det2 vb (vof q)).natAbs :=
                Nat.le_mul_of_pos_right beta hzb_pos
              have h2 : Rmax * norm1 (vof q) <= Rmax * Mnorm :=
                Nat.mul_le_mul_left Rmax hM
              omega
            . have hza_pos : 1 <= (det2 va (vof q)).natAbs := by
                have h0 : Not ((det2 va (vof q)).natAbs = 0) :=
                  fun h => hza (Int.natAbs_eq_zero.mp h)
                omega
              have h1 : alpha <= ((alpha : Int) * det2 va (vof q)).natAbs := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.le_mul_of_pos_right alpha hza_pos
              have h2 : ((beta : Int) * det2 vb (vof q)).natAbs <= beta * norm1 vb * Mnorm := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                have h3 : (det2 vb (vof q)).natAbs <= norm1 vb * Mnorm :=
                  Nat.le_trans (natAbs_det2_le vb (vof q)) (Nat.mul_le_mul_left (norm1 vb) hM)
                have h4 := Nat.mul_le_mul_left beta h3
                rw [Nat.mul_assoc]
                exact h4
              have h3 : Rmax * norm1 (vof q) <= Rmax * Mnorm :=
                Nat.mul_le_mul_left Rmax hM
              have htri : ((alpha : Int) * det2 va (vof q)).natAbs <=
                  ((alpha : Int) * det2 va (vof q) + (beta : Int) * det2 vb (vof q)).natAbs +
                  ((beta : Int) * det2 vb (vof q)).natAbs := by omega
              omega
          have hle : Rof q * norm1 (vof q) <= Rmax * norm1 (vof q) :=
            Nat.mul_le_mul_right (norm1 (vof q)) hR
          omega
      exact And.intro hmain (fun hneg => hmain ((inLineBand_posNeg_iff _ _ _).mp hneg))
    have hAccTwo : Accepts A (cfgTwo p) := by
      intro k
      rw [acceptFrom_iff_exists_branch A hEx (cfgTwo p) k (A.init (cfgTwo p k))]
      by_cases hk0 : norm1 k <= r
      . have hmem : Membership.mem bl k := mem_ballList_of_norm1_le hk0
        have hRge : r + 1 <= Rmax := le_listMax_init Rof (r + 1) bl
        have hcfg : cfgTwo p k = cfgOne k := by
          unfold cfgTwo cfgOne
          have hne : Not (k = p) := by intro heq; rw [heq] at hk0; omega
          by_cases hz : k = (0, 0)
          . rw [hz]; simp only [true_or, ite_true]
          . have hnot : Not (k = (0, 0) \/ k = p) := fun h => h.elim hz hne
            simp only [hnot, ite_false]; simp only [hz, ite_false]
        rw [hcfg]
        refine Exists.intro (seqof k) (branch_cfgOne_to_cfgTwo (hspec_q k).1 ?_)
        intro t heq
        have hb := (hspec_q k).2 t
        rw [heq] at hb
        exact (hp_avoid k hmem).1 hb
      . by_cases hkp : norm1 (posSub k p) <= r
        . have hmem : Membership.mem bl (posSub k p) := mem_ballList_of_norm1_le hkp
          have hcfg : cfgTwo p k = cfgOne (posSub k p) := by
            unfold cfgTwo cfgOne
            have hne0 : Not (k = (0, 0)) := by
              intro hz; rw [hz] at hk0; simp only [norm1] at hk0; omega
            by_cases heqp : k = p
            . have hsub0 : posSub k p = (0, 0) := by
                rw [heqp]; cases p; apply Prod.ext <;> simp only [posSub] <;> omega
              simp only [Or.inr heqp, hsub0, ite_true]
            . have hsubne : Not (posSub k p = (0, 0)) := by
                intro hz; apply heqp
                have := posAdd_posSub k p; rw [hz, zero_posAdd] at this; exact this.symm
              have hnot : Not (k = (0, 0) \/ k = p) := fun h => h.elim hne0 heqp
              simp only [hnot, hsubne, ite_false]
          rw [hcfg]
          refine Exists.intro (fun t => (posAdd (seqof (posSub k p) t).1 p, (seqof (posSub k p) t).2))
            (branch_shift_cfgOne_to_cfgTwo (hspec_q (posSub k p)).1 ?_)
          intro t heq
          have hb := (hspec_q (posSub k p)).2 t
          rw [heq] at hb
          exact (hp_avoid (posSub k p) hmem).2 hb
        . have hcfg : cfgTwo p k = Fin.mk 0 (by omega) := by
            unfold cfgTwo
            have hne0 : Not (k = (0, 0)) := by
              intro hz; rw [hz] at hk0; simp only [norm1] at hk0; omega
            have hnep : Not (k = p) := by
              intro hz; rw [hz] at hkp
              have h0 : posSub p p = (0, 0) := by
                cases p; apply Prod.ext <;> simp only [posSub] <;> omega
              rw [h0] at hkp; simp only [norm1] at hkp; omega
            have hnot : Not (k = (0, 0) \/ k = p) := fun h => h.elim hne0 hnep
            simp only [hnot, ite_false]
          rw [hcfg]
          have hdisj :
              (Not (InPosBand va W0 (posSub (0, 0) k)) /\ Not (InPosBand va W0 (posSub p k))) \/
              (Not (InPosBand vb W0 (posSub (0, 0) k)) /\ Not (InPosBand vb W0 (posSub p k))) := by
            apply Classical.byContradiction
            intro hboth
            have hA_hit : InPosBand va W0 (posSub (0, 0) k) \/ InPosBand va W0 (posSub p k) := by
              apply Classical.byContradiction
              intro hno
              exact hboth (Or.inl (And.intro (fun h => hno (Or.inl h)) (fun h => hno (Or.inr h))))
            have hB_hit : InPosBand vb W0 (posSub (0, 0) k) \/ InPosBand vb W0 (posSub p k) := by
              apply Classical.byContradiction
              intro hno
              exact hboth (Or.inr (And.intro (fun h => hno (Or.inl h)) (fun h => hno (Or.inr h))))
            cases hA_hit with
            | inl ha0 =>
              cases hB_hit with
              | inl hb0 =>
                have hle := inPosBand_inter_bounded hnc ha0 hb0
                have hneg : posSub (0, 0) k = posNeg k := by
                  cases k; apply Prod.ext <;> simp only [posSub, posNeg] <;> omega
                rw [hneg, norm1_posNeg] at hle
                exact hk0 hle
              | inr hbp =>
                cases ha0 with | intro ua hua => cases hua with | intro na hna =>
                cases hbp with | intro ub hub => cases hub with | intro nb hnb =>
                have hp_eq : p = posAdd (posSub ub ua)
                    (posSub (posScale (nb : Int) vb) (posScale (na : Int) va)) := by
                  have h1 : p = posSub (posSub p k) (posSub (0, 0) k) := by
                    cases p; cases k; apply Prod.ext <;> simp only [posSub] <;> omega
                  rw [h1, hna.2, hnb.2]
                  cases ua; cases ub; cases va; cases vb
                  apply Prod.ext <;> simp only [posSub, posAdd, posScale] <;> omega
                have hdet := congrArg (fun z => det2 z vb) hp_eq
                rw [hdet_p_vb, det2_posAdd_left, det2_posSub_left, det2_posSub_left,
                  det2_posScale_left, det2_posScale_left, det2_self, Int.mul_zero, Int.zero_sub] at hdet
                rw [<- det2_posSub_left] at hdet
                have hsum : ((alpha + na : Nat) : Int) * det2 va vb = det2 (posSub ub ua) vb := by
                  rw [Int.natCast_add, Int.add_mul]; omega
                have habs : (alpha + na) * (det2 va vb).natAbs = (det2 (posSub ub ua) vb).natAbs := by
                  have h1 := congrArg Int.natAbs hsum
                  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
                  exact h1
                have hsub_le : norm1 (posSub ub ua) <= 2 * W0 := by
                  have h1 : posSub ub ua = posAdd ub (posNeg ua) := by
                    cases ub; cases ua; apply Prod.ext <;> simp only [posSub, posAdd, posNeg] <;> omega
                  rw [h1]
                  have h2 := norm1_posAdd_le ub (posNeg ua)
                  rw [norm1_posNeg] at h2; omega
                have hbd : (det2 (posSub ub ua) vb).natAbs <= 2 * W0 * norm1 vb :=
                  Nat.le_trans (natAbs_det2_le _ vb) (Nat.mul_le_mul_right (norm1 vb) hsub_le)
                have hge : alpha + na <= (alpha + na) * (det2 va vb).natAbs :=
                  Nat.le_mul_of_pos_right _ hnc_pos
                omega
            | inr hap =>
              cases hB_hit with
              | inl hb0 =>
                cases hap with | intro ua hua => cases hua with | intro na hna =>
                cases hb0 with | intro ub hub => cases hub with | intro nb hnb =>
                have hp_eq : p = posAdd (posSub ua ub)
                    (posSub (posScale (na : Int) va) (posScale (nb : Int) vb)) := by
                  have h1 : p = posSub (posSub p k) (posSub (0, 0) k) := by
                    cases p; cases k; apply Prod.ext <;> simp only [posSub] <;> omega
                  rw [h1, hna.2, hnb.2]
                  cases ua; cases ub; cases va; cases vb
                  apply Prod.ext <;> simp only [posSub, posAdd, posScale] <;> omega
                have hdet := congrArg (fun z => det2 z va) hp_eq
                rw [hdet_p_va, det2_posAdd_left, det2_posSub_left, det2_posSub_left,
                  det2_posScale_left, det2_posScale_left, det2_self, Int.mul_zero, Int.zero_sub] at hdet
                rw [<- det2_posSub_left] at hdet
                have hsum : ((beta + nb : Nat) : Int) * det2 vb va = det2 (posSub ua ub) va := by
                  rw [Int.natCast_add, Int.add_mul]; omega
                have hnc_ba : 1 <= (det2 vb va).natAbs := by
                  rw [det2_swap, Int.natAbs_neg]; exact hnc_pos
                have habs : (beta + nb) * (det2 vb va).natAbs = (det2 (posSub ua ub) va).natAbs := by
                  have h1 := congrArg Int.natAbs hsum
                  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
                  exact h1
                have hsub_le : norm1 (posSub ua ub) <= 2 * W0 := by
                  have h1 : posSub ua ub = posAdd ua (posNeg ub) := by
                    cases ua; cases ub; apply Prod.ext <;> simp only [posSub, posAdd, posNeg] <;> omega
                  rw [h1]
                  have h2 := norm1_posAdd_le ua (posNeg ub)
                  rw [norm1_posNeg] at h2; omega
                have hbd : (det2 (posSub ua ub) va).natAbs <= 2 * W0 * norm1 va :=
                  Nat.le_trans (natAbs_det2_le _ va) (Nat.mul_le_mul_right (norm1 va) hsub_le)
                have hge : beta + nb <= (beta + nb) * (det2 vb va).natAbs :=
                  Nat.le_mul_of_pos_right _ hnc_ba
                omega
              | inr hbp =>
                have hle := inPosBand_inter_bounded hnc hap hbp
                have hneg : posSub p k = posNeg (posSub k p) := by
                  cases p; cases k; apply Prod.ext <;> simp only [posSub, posNeg] <;> omega
                rw [hneg, norm1_posNeg] at hle
                exact hkp hle
          cases hdisj with
          | inl hgoodA =>
            cases inP0_to_branch hP0a k with | intro seq hseq =>
            refine Exists.intro seq (branch_cfgZero_to_cfgTwo hseq.1 ?_ ?_)
            . intro t heq; apply hgoodA.1; rw [<- heq]; exact hseq.2 t
            . intro t heq; apply hgoodA.2; rw [<- heq]; exact hseq.2 t
          | inr hgoodB =>
            cases inP0_to_branch hP0b k with | intro seq hseq =>
            refine Exists.intro seq (branch_cfgZero_to_cfgTwo hseq.1 ?_ ?_)
            . intro t heq; apply hgoodB.1; rw [<- heq]; exact hseq.2 t
            . intro t heq; apply hgoodB.2; rw [<- heq]; exact hseq.2 t
    exact cfgTwo_not_in_xssu hp_ne ((hAccIff (cfgTwo p)).mpr hAccTwo)
  . -- Case 1: all bounded S_0-cycle vectors in P_0 are colinear to a single `v0`.
    have hpair0 : forall va vb : Pos, InP0 A va -> InP0 A vb -> det2 va vb = 0 := by
      intro va vb ha hb
      apply Classical.byContradiction
      intro hne
      exact hCase2 (Exists.intro va (Exists.intro vb (And.intro ha (And.intro hb hne))))
    have hex_v0 : exists v0 : Pos, forall dv : Pos, InP0 A dv ->
        (v0 = (0, 0) -> dv = (0, 0)) /\ (Not (v0 = (0, 0)) -> det2 dv v0 = 0) := by
      by_cases hnz : exists v0 : Pos, InP0 A v0 /\ Not (v0 = (0, 0))
      . cases hnz with | intro v0 hv0 =>
        refine Exists.intro v0 ?_
        intro dv hdv
        exact And.intro (fun hz => False.elim (hv0.2 hz)) (fun _ => hpair0 dv v0 hdv hv0.1)
      . refine Exists.intro (0, 0) ?_
        intro dv hdv
        refine And.intro (fun _ => ?_) (fun hne => False.elim (hne rfl))
        apply Classical.byContradiction
        intro hne
        exact hnz (Exists.intro dv (And.intro hdv hne))
    cases hex_v0 with | intro v0 hv0_col =>
    have hpump_s : forall s : Fin C,
        exists (R : Nat) (v : Pos),
          AcceptFrom A cfgOne (0, 0) s ->
          exists seq : Nat -> Prod Pos (Fin C),
            IsInfiniteBranch A cfgOne (0, 0) s seq /\
            (forall t : Nat, InLineBand v R (seq t).1) := by
      intro s
      by_cases hacc : AcceptFrom A cfgOne (0, 0) s
      . have hbr := (acceptFrom_iff_exists_branch A hEx cfgOne (0, 0) s).mp hacc
        cases hbr with | intro seq hseq =>
        cases pump_cfgOne_branch hseq with | intro R hR =>
        cases hR with | intro v hv =>
        cases hv with | intro seq' hseq' =>
        exact Exists.intro R (Exists.intro v (fun _ => Exists.intro seq' hseq'))
      . exact Exists.intro 0 (Exists.intro (0, 0) (fun h => False.elim (hacc h)))
    let Rof : Fin C -> Nat := fun s => Classical.choose (hpump_s s)
    let vof : Fin C -> Pos := fun s => Classical.choose (Classical.choose_spec (hpump_s s))
    have hspec_s : forall s : Fin C, AcceptFrom A cfgOne (0, 0) s ->
        exists seq : Nat -> Prod Pos (Fin C),
          IsInfiniteBranch A cfgOne (0, 0) s seq /\
          (forall t : Nat, InLineBand (vof s) (Rof s) (seq t).1) :=
      fun s => Classical.choose_spec (Classical.choose_spec (hpump_s s))
    let Rmax : Nat := listMax Rof (2 * C + 1) (List.finRange C)
    let Lrays : List Pos := v0 :: (List.finRange C).map vof
    have hpt := exists_point_avoiding_bands Rmax Lrays
    cases hpt with | intro p hp =>
    have hp_norm : Rmax < norm1 p := hp.1
    have hp_ne : Not (p = (0, 0)) := by
      intro hz; rw [hz] at hp_norm; simp only [norm1] at hp_norm; omega
    have hRmax_ge : 2 * C + 1 <= Rmax := le_listMax_init Rof (2 * C + 1) (List.finRange C)
    have hp_not_v0 : Not (InLineBand v0 (2 * C) p) := by
      unfold InLineBand
      by_cases hv : v0 = (0, 0)
      . simp only [hv, ite_true]; omega
      . simp only [hv, ite_false]
        have hgt := hp.2 v0 (List.Mem.head _) hv
        have hle : (2 * C) * norm1 v0 <= Rmax * norm1 v0 :=
          Nat.mul_le_mul_right (norm1 v0) (by omega)
        omega
    have hbuild_avoid : forall (k target : Pos),
        Not (InLineBand v0 C (posSub target k)) ->
        Rmax < norm1 target ->
        (forall v : Pos, Membership.mem Lrays v -> Not (v = (0, 0)) ->
          Rmax * norm1 v < (det2 target v).natAbs) ->
        exists seq : Nat -> Prod Pos (Fin C),
          IsInfiniteBranch A cfgOne k (A.init (cfgOne k)) seq /\
          (forall t : Nat, Not ((seq t).1 = target)) := by
      intro k target hnotband htnorm htrays
      have hbr := (acceptFrom_iff_exists_branch A hEx cfgOne k (A.init (cfgOne k))).mp (hAccOne k)
      cases hbr with | intro seq hseq =>
      by_cases hhit : exists t : Nat, (seq t).1 = (0, 0)
      . cases hhit with | intro T hT =>
        have hleast := exists_least_nat_le (fun t => (seq t).1 = (0, 0)) T
          (Exists.intro T (And.intro (Nat.le_refl T) hT))
        cases hleast with | intro t0 ht0 =>
        let s0 : Fin C := (seq t0).2
        have hs0_acc : AcceptFrom A cfgOne (0, 0) s0 := by
          rw [acceptFrom_iff_exists_branch A hEx cfgOne (0, 0) s0]
          refine Exists.intro (fun u => seq (t0 + u)) (And.intro ?_ (And.intro ?_ ?_))
          . dsimp only; rw [Nat.add_zero]; exact Prod.ext ht0.2.1 rfl
          . intro u; exact hseq.2.1 (t0 + u)
          . intro u
            dsimp only
            have hadd : t0 + (u + 1) = (t0 + u) + 1 := by omega
            rw [hadd]; exact hseq.2.2 (t0 + u)
        cases hspec_s s0 hs0_acc with | intro seq2 hseq2 =>
        refine Exists.intro (fun t => if t < t0 then seq t else seq2 (t - t0))
          (And.intro (branch_splice hseq hseq2.1 (Prod.ext ht0.2.1 rfl)) ?_)
        intro t heq
        by_cases ht : t < t0
        . simp only [ht, ite_true] at heq
          have hno0 : forall u : Nat, u <= t -> Not ((seq u).1 = (0, 0)) :=
            fun u hu => ht0.2.2 u (by omega)
          have hk0 : Not (k = (0, 0)) := by
            have h0 := hno0 0 (Nat.zero_le t); rw [hseq.1] at h0; exact h0
          have hcfg0 : cfgOne k = Fin.mk 0 (by omega) := by
            unfold cfgOne; simp only [hk0, ite_false]
          have hwalk := branch_prefix_zeroWalk hseq t hno0
          cases hwalk with | intro w hw =>
          rw [hcfg0] at hw
          have hbd := zeroWalk_in_band_of_colinear hv0_col w.length k (seq t).1
            (A.init (Fin.mk 0 (by omega))) (seq t).2 w (Nat.le_refl _) hreach0 hw
          rw [heq] at hbd
          exact hnotband hbd
        . simp only [ht, ite_false] at heq
          have hb := hseq2.2 (t - t0)
          rw [heq] at hb
          unfold InLineBand at hb
          have hRs : Rof s0 <= Rmax := le_listMax_mem Rof (2 * C + 1) (List.finRange C) (List.mem_finRange s0)
          by_cases hvs : vof s0 = (0, 0)
          . simp only [hvs, ite_true] at hb; omega
          . simp only [hvs, ite_false] at hb
            have hmem : Membership.mem Lrays (vof s0) :=
              List.Mem.tail v0 (List.mem_map.mpr (Exists.intro s0 (And.intro (List.mem_finRange s0) rfl)))
            have hgt := htrays (vof s0) hmem hvs
            have hle : Rof s0 * norm1 (vof s0) <= Rmax * norm1 (vof s0) :=
              Nat.mul_le_mul_right (norm1 (vof s0)) hRs
            omega
      . refine Exists.intro seq (And.intro hseq ?_)
        intro t heq
        have hno0 : forall u : Nat, u <= t -> Not ((seq u).1 = (0, 0)) :=
          fun u _ hz => hhit (Exists.intro u hz)
        have hk0 : Not (k = (0, 0)) := by
          have h0 := hno0 0 (Nat.zero_le t); rw [hseq.1] at h0; exact h0
        have hcfg0 : cfgOne k = Fin.mk 0 (by omega) := by
          unfold cfgOne; simp only [hk0, ite_false]
        have hwalk := branch_prefix_zeroWalk hseq t hno0
        cases hwalk with | intro w hw =>
        rw [hcfg0] at hw
        have hbd := zeroWalk_in_band_of_colinear hv0_col w.length k (seq t).1
          (A.init (Fin.mk 0 (by omega))) (seq t).2 w (Nat.le_refl _) hreach0 hw
        rw [heq] at hbd
        exact hnotband hbd
    have hAccTwo : Accepts A (cfgTwo p) := by
      intro k
      rw [acceptFrom_iff_exists_branch A hEx (cfgTwo p) k (A.init (cfgTwo p k))]
      by_cases hband : InLineBand v0 C (posSub p k)
      . have hnot_other : Not (InLineBand v0 C (posSub (posNeg p) (posSub k p))) := by
          intro h2
          have heq1 : posSub (posNeg p) (posSub k p) = posNeg k := by
            cases p; cases k; apply Prod.ext <;> simp only [posSub, posNeg] <;> omega
          rw [heq1] at h2
          apply hp_not_v0
          have hp_eq : p = posSub (posSub p k) (posNeg k) := by
            cases p; cases k; apply Prod.ext <;> simp only [posSub, posNeg] <;> omega
          unfold InLineBand at hband h2 |-
          by_cases hv : v0 = (0, 0)
          . simp only [hv, ite_true] at hband h2 |-
            have hadd : p = posAdd (posSub p k) k := (posAdd_posSub p k).symm
            rw [hadd]
            have htri := norm1_posAdd_le (posSub p k) k
            rw [norm1_posNeg] at h2
            omega
          . simp only [hv, ite_false] at hband h2 |-
            rw [hp_eq, det2_posSub_left]
            have htri : (det2 (posSub p k) v0 - det2 (posNeg k) v0).natAbs <=
                (det2 (posSub p k) v0).natAbs + (det2 (posNeg k) v0).natAbs := by omega
            have hmul : (2 * C) * norm1 v0 = C * norm1 v0 + C * norm1 v0 := by
              rw [Nat.mul_comm 2 C, Nat.mul_two, Nat.add_mul]
            omega
        have hcfg : cfgTwo p k = cfgOne (posSub k p) := by
          unfold cfgTwo cfgOne
          have hne0 : Not (k = (0, 0)) := by
            intro hz
            rw [hz] at hband
            have hsub0 : posSub p (0, 0) = p := by
              cases p; apply Prod.ext <;> simp only [posSub] <;> omega
            rw [hsub0] at hband
            apply hp_not_v0
            unfold InLineBand at hband |-
            by_cases hv : v0 = (0, 0)
            . simp only [hv, ite_true] at hband |-; omega
            . simp only [hv, ite_false] at hband |-
              have hle : C * norm1 v0 <= (2 * C) * norm1 v0 :=
                Nat.mul_le_mul_right (norm1 v0) (by omega)
              omega
          by_cases heqp : k = p
          . have hsub0 : posSub k p = (0, 0) := by
              rw [heqp]; cases p; apply Prod.ext <;> simp only [posSub] <;> omega
            simp only [Or.inr heqp, hsub0, ite_true]
          . have hsubne : Not (posSub k p = (0, 0)) := by
              intro hz; apply heqp
              have := posAdd_posSub k p; rw [hz, zero_posAdd] at this; exact this.symm
            have hnot : Not (k = (0, 0) \/ k = p) := fun h => h.elim hne0 heqp
            simp only [hnot, hsubne, ite_false]
        rw [hcfg]
        have hneg_norm : Rmax < norm1 (posNeg p) := by rw [norm1_posNeg]; exact hp_norm
        have hneg_rays : forall v : Pos, Membership.mem Lrays v -> Not (v = (0, 0)) ->
            Rmax * norm1 v < (det2 (posNeg p) v).natAbs := by
          intro v hv hne; rw [det2_posNeg_left, Int.natAbs_neg]; exact hp.2 v hv hne
        cases hbuild_avoid (posSub k p) (posNeg p) hnot_other hneg_norm hneg_rays with
        | intro seq hseq =>
          exact Exists.intro (fun t => (posAdd (seq t).1 p, (seq t).2))
            (branch_shift_cfgOne_to_cfgTwo hseq.1 hseq.2)
      . have hcfg : cfgTwo p k = cfgOne k := by
          unfold cfgTwo cfgOne
          have hnep : Not (k = p) := by
            intro heq; apply hband; rw [heq]
            have h0 : posSub p p = (0, 0) := by
              cases p; apply Prod.ext <;> simp only [posSub] <;> omega
            rw [h0]; unfold InLineBand
            by_cases hv : v0 = (0, 0)
            . simp only [hv, ite_true, norm1]; omega
            . simp only [hv, ite_false]; cases v0; simp only [det2]; omega
          by_cases hz : k = (0, 0)
          . rw [hz]; simp only [true_or, ite_true]
          . have hnot : Not (k = (0, 0) \/ k = p) := fun h => h.elim hz hnep
            simp only [hnot, ite_false]; simp only [hz, ite_false]
        rw [hcfg]
        cases hbuild_avoid k p hband hp_norm hp.2 with | intro seq hseq =>
        exact Exists.intro seq (branch_cfgOne_to_cfgTwo hseq.1 hseq.2)
    exact cfgTwo_not_in_xssu hp_ne ((hAccIff (cfgTwo p)).mpr hAccTwo)

end PNP.HellouinP25SunnySideUpSeparationCore

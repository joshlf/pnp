/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Std

/-!
# Goldberg (2015) Wire-Grid Core: `2D-Discrete-Brouwer`, `2D-Sperner`, & `[GOL15-E1..E2]` Lattice

This module establishes the discrete combinatorial foundations for Paul W. Goldberg,
*"The Complexity of the Path-following Solutions of Two-dimensional Sperner/Brouwer Functions"*
(`https://arxiv.org/abs/1506.04882v1`, `https://doi.org/10.48550/arXiv.1506.04882`):

1. **Discrete `2D-Discrete-Brouwer` (`Def 1.3`, `Def 1.6`) & `EndOfLine` Pairing:**
   Defines 3-colorings (`Color := Fin 3`) on `[0, N)^2` (`2 ≤ N`), the boundary condition (`(0, y) ↦ 1`,
   `(x, 0)` with `x > 0 ↦ 2`, remaining outer edges `↦ 0`), trichromatic unit squares
   `IsBrouwerSol`, the natural path-following transition (`brouwerStep` / `brouwerFollow`) with
   right-turn tie-breaking on `{1, 2, 1, 2}` checkerboards, non-exit from `[0, N - 1)^2`
   (`brouwer_no_boundary_exit`), and the explicit `EndOfLine` (`Def 1.5`) paired graph.
2. **Discrete `2D-Sperner` (`Def 1.4`, `Def 1.7`):**
   Defines 3-colorings on the integer simplex `x + y < M` (`2 ≤ M`) with Sperner boundary
   conditions (`x = 0` avoids `0`, `y = 0` avoids `1`, `x + y = M - 1` avoids `2`), the canonical
   anti-diagonal triangulation (`TriCoord` + left boundary extension `ExtTri`), trichromatic
   triangles `IsSpernerSol`, and the natural `Def 1.7` path-following step (`spernerStep` /
   `spernerFollow`).
3. **Orthogonal Wires (`Def 2.1`) & `[GOL15-E2]` `90°` Corner Coloring Templates:**
   Defines local unit-square wire specs (`(d_in, d_out) : Dir × Dir`, `d_out ≠ d_in.opp`) and
   explicit vertex colorings `localCornerColor` assigning `2` on outer corners of left turns and `1`
   on outer corners of right turns, proving edge-matching across adjacent squares, interior
   non-trichromaticity, checkerboard-freedom, and `0`-exterior corner safety by exhaustive finite
   kernel verification (`decide`).
4. **`[GOL15-E1]` Explicit Closed-Form Integer Lattice Coordinates:**
   Defines exact integer lattice dimensions `boxW k = 44 * 2^k - 32`, `boxH k = 8 * k + 4`,
   `yMid n = 8 * n + 8`, `gridPow n = 2^(n + 6)`, and recursive/closed-form box left-edge offsets
   `boxXLeft n x`, proving strict containment, `≥ 16`-square inter-sibling gaps, `≥ 4`-square wire
   separation (`≥ 4`-square wire separation, `≥ 2`-cell `0`-padding), and `≥ 2`-cell outer boundary padding inside
   `{0 .. 2^(n+6) - 1}^2`.
5. **Planar `WirePath` Execution & Combinators:**
   Defines single-step and iterated planar execution (`wireStep`, `wireFollow`, `wireTrace`), the
   certified path predicate `WirePath`, vertical-reflection (`Dir.vflip`, `wirePath_vflip`), shift
   (`wirePath_shift`), pointwise restriction (`wirePath_map`), concatenation (`wirePath_trans`), and
   generic straight-segment walks (`walkDir_path`).
-/

set_option autoImplicit false

namespace PNP.Goldberg15WireGridCore

/-! ## Section 1: Colors, Directions, and `2D-Discrete-Brouwer` (`Def 1.3`, `Def 1.6`) -/

/-- Three discrete vertex colors `{0, 1, 2}` used by `2D-Discrete-Brouwer` and `2D-Sperner`. -/
abbrev Color := Fin 3

/-- Cardinal grid directions (`E`, `N`, `W`, `S`) ordered counterclockwise. -/
inductive Dir where
  | E : Dir
  | N : Dir
  | W : Dir
  | S : Dir
  deriving DecidableEq, Repr

/-- Decidable universal quantification over the four cardinal directions. -/
instance (P : Dir → Prop) [DecidablePred P] : Decidable (∀ d : Dir, P d) :=
  decidable_of_iff (P .E ∧ P .N ∧ P .W ∧ P .S)
    ⟨fun ⟨hE, hN, hW, hS⟩ d => by cases d <;> assumption,
     fun h => ⟨h .E, h .N, h .W, h .S⟩⟩

namespace Dir

/-- Finite enumeration of the four cardinal directions. -/
def all : List Dir := [.E, .N, .W, .S]

/-- Counterclockwise `90°` left turn. -/
def turnLeft : Dir → Dir
  | .E => .N
  | .N => .W
  | .W => .S
  | .S => .E

/-- Clockwise `90°` right turn. -/
def turnRight : Dir → Dir
  | .E => .S
  | .S => .W
  | .W => .N
  | .N => .E

/-- Opposite `180°` direction. -/
def opp : Dir → Dir
  | .E => .W
  | .N => .S
  | .W => .E
  | .S => .N

/-- Turning right undoes turning left. -/
@[simp] theorem turnRight_turnLeft (d : Dir) : d.turnLeft.turnRight = d := by
  cases d <;> rfl

/-- Turning left undoes turning right. -/
@[simp] theorem turnLeft_turnRight (d : Dir) : d.turnRight.turnLeft = d := by
  cases d <;> rfl

/-- Opposite is an involution. -/
@[simp] theorem opp_opp (d : Dir) : d.opp.opp = d := by
  cases d <;> rfl

/-- Step a unit-square coordinate `(sx, sy)` by one grid cell in direction `d`. -/
def stepSq : Dir → Nat × Nat → Nat × Nat
  | .E, (sx, sy) => (sx + 1, sy)
  | .N, (sx, sy) => (sx, sy + 1)
  | .W, (sx, sy) => (sx - 1, sy)
  | .S, (sx, sy) => (sx, sy - 1)

/-- Stepping in `d` and then in `d.opp` returns to `(sx, sy)` whenever no underflow occurs. -/
theorem stepSq_opp {d : Dir} {sx sy : Nat}
    (hw : d = .W → 1 ≤ sx) (hs : d = .S → 1 ≤ sy) :
    stepSq d.opp (stepSq d (sx, sy)) = (sx, sy) := by
  cases d <;> simp only [stepSq, opp]
  · simp
  · simp
  · have := hw rfl; simp only [Prod.mk.injEq, and_true]; omega
  · have := hs rfl; simp only [Prod.mk.injEq, true_and]; omega

end Dir

/-- Four corner colors `(A = SW, B = SE, C = NE, D = NW)` of the unit square `[sx, sx+1] × [sy, sy+1]`. -/
def squareVerts (c : Nat → Nat → Color) (sx sy : Nat) : Color × Color × Color × Color :=
  (c sx sy, c (sx + 1) sy, c (sx + 1) (sy + 1), c sx (sy + 1))

/-- True iff all three colors `{0, 1, 2}` occur among the four vertices `(a, b, c, d)`. -/
def isTrichromatic4 (a b c d : Color) : Bool :=
  (a == 0 || b == 0 || c == 0 || d == 0) &&
  (a == 1 || b == 1 || c == 1 || d == 1) &&
  (a == 2 || b == 2 || c == 2 || d == 2)

/-- True iff `(a, b, c, d)` forms an alternating `{1, 2, 1, 2}` or `{2, 1, 2, 1}` checkerboard. -/
def isCheckerboard4 (a b c d : Color) : Bool :=
  (a == 1 && b == 2 && c == 1 && d == 2) ||
  (a == 2 && b == 1 && c == 2 && d == 1)

/-- Directed edge colors `(v₁, v₂)` ordered so `v₁` is to the left of `v₂` when viewed from inside
the unit square looking toward direction `d` (clockwise traversal `(C,B), (D,C), (A,D), (B,A)`). -/
def squareEdge (a b c d : Color) : Dir → Color × Color
  | .E => (c, b)
  | .N => (d, c)
  | .W => (a, d)
  | .S => (b, a)

/-- Outgoing `(1, 2)` doors of a unit square with corner colors `(a, b, c, d)`. -/
def outDoors4 (a b c d : Color) : List Dir :=
  Dir.all.filter fun dir =>
    let e := squareEdge a b c d dir
    e.1 == 1 && e.2 == 2

/-- Incoming `(2, 1)` doors of a unit square with corner colors `(a, b, c, d)`. -/
def inDoors4 (a b c d : Color) : List Dir :=
  Dir.all.filter fun dir =>
    let e := squareEdge a b c d dir
    e.1 == 2 && e.2 == 1

/-- Every non-checkerboard square without `0` that has an incoming `(2, 1)` door has a unique
outgoing `(1, 2)` door; every checkerboard square has two opposite outgoing doors including `dIn.turnRight`. -/
theorem non_trichromatic_doors_spec :
    ∀ (a b c d : Color) (dIn : Dir),
      isTrichromatic4 a b c d = false →
      squareEdge a b c d dIn.opp = (2, 1) →
      (isCheckerboard4 a b c d = false → (outDoors4 a b c d).length = 1) ∧
      (isCheckerboard4 a b c d = true →
        (outDoors4 a b c d).length = 2 ∧ dIn.turnRight ∈ outDoors4 a b c d) := by
  decide

/-- A `2D-Discrete-Brouwer` instance (`Def 1.3`) on `{0 .. N - 1}^2` (`2 ≤ N`). -/
structure BrouwerInst (N : Nat) where
  -- Minimum grid dimension `2 ≤ N` ensuring at least one unit square exists.
  hn : 2 ≤ N
  -- Vertex color map on `{0 .. N - 1}^2`.
  color : Nat → Nat → Color
  -- Left boundary condition: every `(0, y)` (`y < N`) has color `1`.
  left_bdy : ∀ y, y < N → color 0 y = 1
  -- Bottom boundary condition: every `(x, 0)` (`0 < x < N`) has color `2`.
  bottom_bdy : ∀ x, 0 < x → x < N → color x 0 = 2
  -- Top/right boundary condition: remaining `(x, N - 1)` or `(N - 1, y)` (`x, y ≠ 0`) have color `0`.
  top_right_bdy : ∀ x y, x < N → y < N → (x = N - 1 ∨ y = N - 1) → x ≠ 0 → y ≠ 0 → color x y = 0

/-- A unit square `(sx, sy)` is a valid `2D-Discrete-Brouwer` solution in `I` iff it lies in
bounds (`sx + 1 < N, sy + 1 < N`) and its four vertices display all three colors `{0, 1, 2}`. -/
def IsBrouwerSol {N : Nat} (I : BrouwerInst N) (sx sy : Nat) : Bool :=
  decide (sx + 1 < N ∧ sy + 1 < N) &&
    let v := squareVerts I.color sx sy
    isTrichromatic4 v.1 v.2.1 v.2.2.1 v.2.2.2

/-- A `BrouwerInst` is checkerboard-free when no in-bounds unit square has alternating
`{1, 2, 1, 2}` or `{2, 1, 2, 1}` corners. -/
def NoCheckerboard {N : Nat} (I : BrouwerInst N) : Prop :=
  ∀ sx sy, sx + 1 < N → sy + 1 < N →
    let v := squareVerts I.color sx sy
    isCheckerboard4 v.1 v.2.1 v.2.2.1 v.2.2.2 = false

/-- Next outgoing direction chosen by `Def 1.6` at `(sx, sy)` given optional previous move `prev`. -/
def brouwerNextDir {N : Nat} (I : BrouwerInst N) (sx sy : Nat) (prev : Option Dir) : Option Dir :=
  let v := squareVerts I.color sx sy
  if isTrichromatic4 v.1 v.2.1 v.2.2.1 v.2.2.2 then none
  else
    let outs := outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2
    match outs with
    | [d] => some d
    | [d₁, d₂] =>
        match prev with
        | some p =>
            let rt := p.turnRight
            if rt == d₁ then some d₁ else if rt == d₂ then some d₂ else none
        | none => none
    | _ => none

/-- Boundary non-exit lemma (`Def 1.3` / `Def 1.6`): no in-bounds square `(sx, sy)` has an outgoing
`(1, 2)` door crossing outside `[0, N - 2]^2`. -/
theorem brouwer_no_boundary_exit {N : Nat} (I : BrouwerInst N) {sx sy : Nat}
    (hx : sx + 1 < N) (hy : sy + 1 < N) {d : Dir} :
    let v := squareVerts I.color sx sy
    d ∈ outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2 →
    (d = .E → sx + 2 < N) ∧
    (d = .N → sy + 2 < N) ∧
    (d = .W → 1 ≤ sx) ∧
    (d = .S → 1 ≤ sy) := by
  intro v hd
  simp only [outDoors4, List.mem_filter, Dir.all, List.mem_cons, List.not_mem_nil, or_false,
    Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨_, h1, h2⟩ := hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he; subst he
    if hlt : sx + 2 < N then exact hlt
    else
      have htop : sx + 1 = N - 1 := by omega
      have hc : I.color (sx + 1) (sy + 1) = 0 :=
        I.top_right_bdy (sx + 1) (sy + 1) hx hy (Or.inl htop) (by omega) (by omega)
      simp [v, squareVerts, squareEdge, hc] at h1
  · intro hn; subst hn
    if hlt : sy + 2 < N then exact hlt
    else
      have htop : sy + 1 = N - 1 := by omega
      have hc : I.color (sx + 1) (sy + 1) = 0 :=
        I.top_right_bdy (sx + 1) (sy + 1) hx hy (Or.inr htop) (by omega) (by omega)
      simp [v, squareVerts, squareEdge, hc] at h2
  · intro hw; subst hw
    if hle : 1 ≤ sx then exact hle
    else
      have hsx : sx = 0 := by omega
      subst hsx
      have hc0 := I.left_bdy sy (by omega)
      have hc1 := I.left_bdy (sy + 1) (by omega)
      simp [v, squareVerts, squareEdge, hc0, hc1] at h2
  · intro hs; subst hs
    if hle : 1 ≤ sy then exact hle
    else
      have hsy : sy = 0 := by omega
      subst hsy
      have hcR := I.bottom_bdy (sx + 1) (by omega) hx
      simp [v, squareVerts, squareEdge, hcR] at h1

private theorem brouwer_origin_aux :
    ∀ c11 : Color,
      isCheckerboard4 1 2 c11 1 = false ∧
      (isTrichromatic4 1 2 c11 1 = false → (outDoors4 1 2 c11 1).length = 1) := by
  decide

/-- At the bottom-left starting square `(0, 0)`, no `(1, 2, 1, 2)` checkerboard can occur, and
when `(0, 0)` is non-solution it has a unique outgoing door (`E` or `N`). -/
theorem brouwer_origin_unique_exit {N : Nat} (I : BrouwerInst N) :
    let v := squareVerts I.color 0 0
    isCheckerboard4 v.1 v.2.1 v.2.2.1 v.2.2.2 = false ∧
    (isTrichromatic4 v.1 v.2.1 v.2.2.1 v.2.2.2 = false →
      (outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2).length = 1) := by
  have hn := I.hn
  have hc00 := I.left_bdy 0 (by omega)
  have hc01 := I.left_bdy 1 (by omega)
  have hc10 := I.bottom_bdy 1 (by decide) (by omega)
  simp only [squareVerts, hc00, hc01, hc10]
  exact brouwer_origin_aux (I.color 1 1)

/-- Single step of the natural `Def 1.6` path-following algorithm for `2D-Discrete-Brouwer`.
Returns `none` upon halting at a trichromatic solution (or invalid state). -/
def brouwerStep {N : Nat} (I : BrouwerInst N) (st : Nat × Nat × Option Dir) :
    Option (Nat × Nat × Option Dir) :=
  match brouwerNextDir I st.1 st.2.1 st.2.2 with
  | none => none
  | some d =>
      let nxt := Dir.stepSq d (st.1, st.2.1)
      some (nxt.1, nxt.2, some d)

/-- Execute up to `fuel` steps of `brouwerFollow` from state `st`, returning the final square
and step direction (halting early as soon as `brouwerStep` returns `none`). -/
def brouwerFollowFrom {N : Nat} (I : BrouwerInst N) :
    Nat → Nat × Nat × Option Dir → Nat × Nat × Option Dir
  | 0, st => st
  | fuel + 1, st =>
      match brouwerStep I st with
      | none => st
      | some st' => brouwerFollowFrom I fuel st'

/-- Natural `Def 1.6` path-following algorithm started at the bottom-left square `(0, 0)`. -/
def brouwerFollow {N : Nat} (I : BrouwerInst N) (fuel : Nat) : Nat × Nat :=
  let fin := brouwerFollowFrom I fuel (0, 0, none)
  (fin.1, fin.2.1)

/-- Splitting a `brouwerFollowFrom` execution across `k₁ + k₂` steps. -/
theorem brouwerFollowFrom_add {N : Nat} (I : BrouwerInst N) (k₁ k₂ : Nat)
    (st : Nat × Nat × Option Dir) :
    brouwerFollowFrom I (k₁ + k₂) st =
      brouwerFollowFrom I k₂ (brouwerFollowFrom I k₁ st) := by
  induction k₁ generalizing st with
  | zero => simp [brouwerFollowFrom]
  | succ k ih =>
      rw [Nat.succ_add]
      dsimp only [brouwerFollowFrom]
      cases h : brouwerStep I st with
      | none =>
          clear ih
          induction k₂ with
          | zero => rfl
          | succ k₂ _ => simp only [brouwerFollowFrom, h]
      | some st' => exact ih st'

/-! ### Explicit `EndOfLine` Pairing for `Def 1.6` (`Def 1.5`) -/

/-- Node of the explicit `EndOfLine` graph (`Def 1.5` / `Def 1.6`) associated with `BrouwerInst N`:
each square `(sx, sy) ∈ [0, N - 1)^2` carries two slots (`slot = false` for non-checkerboard
squares and the vertical `N`/`S` traversal of a checkerboard, `slot = true` for `E`/`W`). -/
abbrev BrouwerEOLNode := Nat × Nat × Bool

/-- Maps `(sx, sy, dIn)` to its canonical `EndOfLine` node: slot `false` unless `(sx, sy)` is a
checkerboard entered horizontally (`E` or `W`). -/
def eolNodeOfMove {N : Nat} (I : BrouwerInst N) (sx sy : Nat) (prev : Option Dir) :
    BrouwerEOLNode :=
  let v := squareVerts I.color sx sy
  if isCheckerboard4 v.1 v.2.1 v.2.2.1 v.2.2.2 then
    match prev with
    | some .E | some .W => (sx, sy, true)
    | _ => (sx, sy, false)
  else (sx, sy, false)

/-- `EndOfLine` successor pointer `S(u)` for `2D-Discrete-Brouwer` (`Def 1.6`); returns `u` (no
outgoing arc) at solutions or inactive slots. -/
def brouwerEOLSucc {N : Nat} (I : BrouwerInst N) (u : BrouwerEOLNode) : BrouwerEOLNode :=
  let (sx, sy, slot) := u
  if !(decide (sx + 1 < N ∧ sy + 1 < N)) then u
  else
    let v := squareVerts I.color sx sy
    if isTrichromatic4 v.1 v.2.1 v.2.2.1 v.2.2.2 then u
    else if isCheckerboard4 v.1 v.2.1 v.2.2.1 v.2.2.2 then
      let prev : Dir :=
        if slot then (if v.1 == 2 then .E else .W)
        else (if v.1 == 1 then .N else .S)
      let d := prev.turnRight
      let nxt := Dir.stepSq d (sx, sy)
      eolNodeOfMove I nxt.1 nxt.2 (some d)
    else if slot then u
    else
      match outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2 with
      | [d] =>
          let nxt := Dir.stepSq d (sx, sy)
          eolNodeOfMove I nxt.1 nxt.2 (some d)
      | _ => u

/-- `EndOfLine` predecessor pointer `P(u)` for `2D-Discrete-Brouwer` (`Def 1.6`); returns `u`
at the origin `(0, 0, false)`, at source endpoints, or at inactive slots. -/
def brouwerEOLPred {N : Nat} (I : BrouwerInst N) (u : BrouwerEOLNode) : BrouwerEOLNode :=
  if u == (0, 0, false) then u
  else
    let (sx, sy, slot) := u
    if !(decide (sx + 1 < N ∧ sy + 1 < N)) then u
    else
      let v := squareVerts I.color sx sy
      if isCheckerboard4 v.1 v.2.1 v.2.2.1 v.2.2.2 then
        let entryEdge : Dir :=
          if slot then (if v.1 == 2 then .W else .E)
          else (if v.1 == 1 then .S else .N)
        let prevSq := Dir.stepSq entryEdge (sx, sy)
        let dIn := entryEdge.opp
        let vp := squareVerts I.color prevSq.1 prevSq.2
        if isCheckerboard4 vp.1 vp.2.1 vp.2.2.1 vp.2.2.2 then
          match dIn with
          | .N | .S => (prevSq.1, prevSq.2, true)
          | .E | .W => (prevSq.1, prevSq.2, false)
        else (prevSq.1, prevSq.2, false)
      else if slot then u
      else
        match inDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2 with
        | [entryEdge] =>
            let prevSq := Dir.stepSq entryEdge (sx, sy)
            let dIn := entryEdge.opp
            let vp := squareVerts I.color prevSq.1 prevSq.2
            if isCheckerboard4 vp.1 vp.2.1 vp.2.2.1 vp.2.2.2 then
              match dIn with
              | .N | .S => (prevSq.1, prevSq.2, true)
              | .E | .W => (prevSq.1, prevSq.2, false)
            else (prevSq.1, prevSq.2, false)
        | _ => u

/-- On any checkerboard-free `BrouwerInst`, `brouwerFollowFrom` matches `brouwerEOLSucc` at every
step, and halting in `brouwerFollow` is equivalent to reaching a `IsBrouwerSol` sink. -/
theorem brouwerFollow_matches_eol_of_noCheckerboard {N : Nat} (I : BrouwerInst N)
    (hnc : NoCheckerboard I) {sx sy : Nat} (hx : sx + 1 < N) (hy : sy + 1 < N)
    (prev : Option Dir) (hst : prev ≠ none ∨ (sx = 0 ∧ sy = 0)) :
    let v := squareVerts I.color sx sy
    (isTrichromatic4 v.1 v.2.1 v.2.2.1 v.2.2.2 = true →
      brouwerStep I (sx, sy, prev) = none ∧ brouwerEOLSucc I (sx, sy, false) = (sx, sy, false)) ∧
    (isTrichromatic4 v.1 v.2.1 v.2.2.1 v.2.2.2 = false →
      (∀ dIn, prev = some dIn → squareEdge v.1 v.2.1 v.2.2.1 v.2.2.2 dIn.opp = (2, 1)) →
      ∃ d sx' sy',
        brouwerStep I (sx, sy, prev) = some (sx', sy', some d) ∧
        brouwerEOLSucc I (sx, sy, false) = (sx', sy', false) ∧
        sx' + 1 < N ∧ sy' + 1 < N ∧
        squareEdge (I.color sx' sy') (I.color (sx' + 1) sy')
          (I.color (sx' + 1) (sy' + 1)) (I.color sx' (sy' + 1)) d.opp = (2, 1)) := by
  intro v
  have hnc_xy := hnc sx sy hx hy
  refine ⟨fun htri => ?_, fun hntri hdIn => ?_⟩
  · simp [brouwerStep, brouwerNextDir, htri, brouwerEOLSucc, hx, hy, v]
  · have hlen1 : (outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2).length = 1 := by
      rcases hst with hne | ⟨rfl, rfl⟩
      · cases hprev : prev with
        | none => exact absurd hprev hne
        | some d0 =>
            exact (non_trichromatic_doors_spec v.1 v.2.1 v.2.2.1 v.2.2.2 d0 hntri
              (hdIn d0 hprev)).1 hnc_xy
      · exact (brouwer_origin_unique_exit I).2 hntri
    obtain ⟨d, hd_eq⟩ := List.length_eq_one_iff.mp hlen1
    have hd_mem : d ∈ outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
      rw [hd_eq]; exact List.mem_singleton_self d
    have hbdy := brouwer_no_boundary_exit I hx hy hd_mem
    let nxt := Dir.stepSq d (sx, sy)
    have hnx : nxt.1 + 1 < N := by
      cases d <;> simp only [nxt, Dir.stepSq]
      · exact hbdy.1 rfl
      · exact hx
      · have := hbdy.2.2.1 rfl; omega
      · exact hx
    have hny : nxt.2 + 1 < N := by
      cases d <;> simp only [nxt, Dir.stepSq]
      · exact hy
      · exact hbdy.2.1 rfl
      · exact hy
      · have := hbdy.2.2.2 rfl; omega
    have heol_next : eolNodeOfMove I nxt.1 nxt.2 (some d) = (nxt.1, nxt.2, false) := by
      simp [eolNodeOfMove, hnc nxt.1 nxt.2 hnx hny]
    have hstep : brouwerStep I (sx, sy, prev) = some (nxt.1, nxt.2, some d) := by
      simp [brouwerStep, brouwerNextDir, v, hntri, hd_eq, nxt]
    have heol : brouwerEOLSucc I (sx, sy, false) = (nxt.1, nxt.2, false) := by
      simp [brouwerEOLSucc, hx, hy, v, hntri, hnc_xy, hd_eq, nxt, heol_next]
    refine ⟨d, nxt.1, nxt.2, hstep, heol, hnx, hny, ?_⟩
    simp only [outDoors4, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hd_mem
    have hedge := hd_mem.2
    have h1sx := hbdy.2.2.1
    have h1sy := hbdy.2.2.2
    cases d <;> simp only [nxt, Dir.stepSq, Dir.opp, squareEdge, v, squareVerts] at hedge ⊢
    · exact Prod.ext hedge.2 hedge.1
    · exact Prod.ext hedge.2 hedge.1
    · have hsx1 : sx - 1 + 1 = sx := by have := h1sx rfl; omega
      rw [hsx1]; exact Prod.ext hedge.2 hedge.1
    · have hsy1 : sy - 1 + 1 = sy := by have := h1sy rfl; omega
      rw [hsy1]; exact Prod.ext hedge.2 hedge.1

/-! ## Section 2: `2D-Sperner` (`Def 1.4`, `Def 1.7`) -/

/-- A `2D-Sperner` instance (`Def 1.4`) on the integer simplex `{ (x, y) | x + y < M }` (`2 ≤ M`). -/
structure SpernerInst (M : Nat) where
  -- Minimum grid parameter `2 ≤ M` (`M = 2^n` with `n ≥ 1`).
  hm : 2 ≤ M
  -- Vertex color map on `x + y < M`.
  color : Nat → Nat → Color
  -- Left boundary condition: no point with `x = 0` gets color `0`.
  x0_bdy : ∀ y, y < M → color 0 y ≠ 0
  -- Bottom boundary condition: no point with `y = 0` gets color `1`.
  y0_bdy : ∀ x, x < M → color x 0 ≠ 1
  -- Hypotenuse boundary condition: no point with `x + y = M - 1` gets color `2`.
  diag_bdy : ∀ x y, x + y = M - 1 → color x y ≠ 2

/-- Interior triangle coordinate `(ux, uy, upper)`: `false` is lower-left
`{(ux, uy), (ux+1, uy), (ux, uy+1)}` and `true` is upper-right
`{(ux+1, uy), (ux+1, uy+1), (ux, uy+1)}`. -/
abbrev TriCoord := Nat × Nat × Bool

/-- Extended triangulation (`Def 1.7`): interior triangles `inl t` plus left boundary extension
triangles `inr y` representing `{p, (0, y), (0, y+1)}` where `p` has color `1`. -/
abbrev ExtTri := Sum TriCoord Nat

/-- Whether an interior triangle `t` lies inside the simplex `ux + uy < M`. -/
def TriCoord.inBounds (M : Nat) (t : TriCoord) : Bool :=
  if t.2.2 then decide (t.1 + t.2.1 + 2 < M) else decide (t.1 + t.2.1 + 1 < M)

/-- The three vertices of an interior triangle `t` in counterclockwise order `(v₀, v₁, v₂)`. -/
def triVerts (t : TriCoord) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) :=
  let (ux, uy, upper) := t
  if upper then ((ux + 1, uy), (ux + 1, uy + 1), (ux, uy + 1))
  else ((ux, uy), (ux + 1, uy), (ux, uy + 1))

/-- True iff all three colors `{0, 1, 2}` appear on the three vertices of `t`. -/
def isTrichromatic3 (c₀ c₁ c₂ : Color) : Bool :=
  (c₀ == 0 || c₁ == 0 || c₂ == 0) &&
  (c₀ == 1 || c₁ == 1 || c₂ == 1) &&
  (c₀ == 2 || c₁ == 2 || c₂ == 2)

/-- True iff `t` is an in-bounds trichromatic triangle of `SpernerInst M`. -/
def IsSpernerSol {M : Nat} (S : SpernerInst M) (t : TriCoord) : Bool :=
  t.inBounds M &&
    let vs := triVerts t
    isTrichromatic3 (S.color vs.1.1 vs.1.2) (S.color vs.2.1.1 vs.2.1.2) (S.color vs.2.2.1 vs.2.2.2)

/-- Outgoing neighbor triangles of an extended triangle `e : ExtTri` under `Def 1.7` (crossing
an edge with `1` on the left and `2` on the right viewed from inside `e`). -/
def spernerOutTris {M : Nat} (S : SpernerInst M) : ExtTri → List ExtTri
  | .inr y =>
      let cy := S.color 0 y
      let cy1 := S.color 0 (y + 1)
      let l1 := if cy1 == 1 && cy == 2 then [Sum.inl (0, y, false)] else []
      let l2 := if cy1 == 2 && y + 2 < M then [Sum.inr (y + 1)] else []
      l1 ++ l2
  | .inl (ux, uy, false) =>
      let c0 := S.color ux uy
      let c1 := S.color (ux + 1) uy
      let c2 := S.color ux (uy + 1)
      let sEdge := if c1 == 1 && c0 == 2 && 1 ≤ uy then [Sum.inl (ux, uy - 1, true)] else []
      let dEdge := if c2 == 1 && c1 == 2 && ux + uy + 2 < M then [Sum.inl (ux, uy, true)] else []
      let wEdge :=
        if c0 == 1 && c2 == 2 then
          if 1 ≤ ux then [Sum.inl (ux - 1, uy, true)] else [Sum.inr uy]
        else []
      sEdge ++ dEdge ++ wEdge
  | .inl (ux, uy, true) =>
      let c0 := S.color (ux + 1) uy
      let c1 := S.color (ux + 1) (uy + 1)
      let c2 := S.color ux (uy + 1)
      let eEdge := if c1 == 1 && c0 == 2 then [Sum.inl (ux + 1, uy, false)] else []
      let nEdge := if c2 == 1 && c1 == 2 then [Sum.inl (ux, uy + 1, false)] else []
      let dEdge := if c0 == 1 && c2 == 2 then [Sum.inl (ux, uy, false)] else []
      eEdge ++ nEdge ++ dEdge

/-- Single step of `Def 1.7` on `ExtTri`: halts (`none`) at any trichromatic interior triangle. -/
def spernerStep {M : Nat} (S : SpernerInst M) : ExtTri → Option ExtTri
  | .inr y =>
      match spernerOutTris S (.inr y) with
      | [nxt] => some nxt
      | _ => none
  | .inl t =>
      if IsSpernerSol S t then none
      else
        match spernerOutTris S (.inl t) with
        | [nxt] => some nxt
        | _ => none

/-- Execute up to `fuel` steps of `spernerStep` starting from `e : ExtTri`. -/
def spernerFollowFrom {M : Nat} (S : SpernerInst M) : Nat → ExtTri → ExtTri
  | 0, e => e
  | fuel + 1, e =>
      match spernerStep S e with
      | none => e
      | some e' => spernerFollowFrom S fuel e'

/-- Natural `Def 1.7` path-following algorithm starting from `{p, (0, 0), (0, 1)}` (`inr 0`). -/
def spernerFollow {M : Nat} (S : SpernerInst M) (fuel : Nat) : ExtTri :=
  spernerFollowFrom S fuel (.inr 0)

/-- Splitting `spernerFollowFrom` across `k₁ + k₂` steps. -/
theorem spernerFollowFrom_add {M : Nat} (S : SpernerInst M) (k₁ k₂ : Nat) (e : ExtTri) :
    spernerFollowFrom S (k₁ + k₂) e = spernerFollowFrom S k₂ (spernerFollowFrom S k₁ e) := by
  induction k₁ generalizing e with
  | zero => simp [spernerFollowFrom]
  | succ k ih =>
      rw [Nat.succ_add]
      dsimp only [spernerFollowFrom]
      cases h : spernerStep S e with
      | none =>
          clear ih
          induction k₂ with
          | zero => rfl
          | succ k₂ _ => simp only [spernerFollowFrom, h]
      | some e' => exact ih e'

/-- When `S.color 0 0 = 2` and `S.color 0 1 = 1` (true for every `2x` reduced Brouwer instance),
`Def 1.7` enters `(0, 0, false)` in exactly one step from `inr 0`. -/
theorem spernerStep_inr_zero {M : Nat} (S : SpernerInst M)
    (h00 : S.color 0 0 = 2) (h01 : S.color 0 1 = 1) :
    spernerStep S (.inr 0) = some (.inl (0, 0, false)) := by
  simp [spernerStep, spernerOutTris, h00, h01]

/-! ## Section 3: Orthogonal Wires (`Def 2.1`) and `[GOL15-E2]` `90°` Corner Templates -/

/-- Whether local vertex offset `(ox, oy) : Fin 2 × Fin 2` lies on the left side of a wire
moving in direction `d`. -/
def isLeftOfDir (d : Dir) (ox oy : Fin 2) : Bool :=
  match d with
  | .E => oy == 1
  | .N => ox == 0
  | .W => oy == 0
  | .S => ox == 1

/-- `[GOL15-E2]` Explicit local vertex color for a unit square traversed from `dIn` to `dOut`
(`dOut ≠ dIn.opp`):
- Straight (`dOut = dIn`): `1` on the left two vertices, `2` on the right two vertices.
- Right turn (`dOut = dIn.turnRight`): inside corner (`!left(dIn) ∧ !left(dOut)`) gets `2`, other
  three vertices (including the outer `90°` corner) get `1`.
- Left turn (`dOut = dIn.turnLeft`): inside corner (`left(dIn) ∧ left(dOut)`) gets `1`, other
  three vertices (including the outer `90°` corner) get `2`. -/
def localCornerColor (dIn dOut : Dir) (ox oy : Fin 2) : Color :=
  if dOut == dIn then
    if isLeftOfDir dIn ox oy then 1 else 2
  else if dOut == dIn.turnRight then
    if !isLeftOfDir dIn ox oy && !isLeftOfDir dOut ox oy then 2 else 1
  else
    if isLeftOfDir dIn ox oy && isLeftOfDir dOut ox oy then 1 else 2

/-- Four corners `(SW, SE, NE, NW)` produced by `localCornerColor dIn dOut`. -/
def localSquareVerts (dIn dOut : Dir) : Color × Color × Color × Color :=
  (localCornerColor dIn dOut 0 0, localCornerColor dIn dOut 1 0,
   localCornerColor dIn dOut 1 1, localCornerColor dIn dOut 0 1)

/-- For every valid wire square `(dIn, dOut)` (`dOut ≠ dIn.opp`), `localCornerColor` never assigns
`0`, never produces a checkerboard, has unique outgoing door `dOut`, unique incoming door
`dIn.opp`, and matches `[GOL15-E2]` outer-corner rules (`1` on right turns, `2` on left turns). -/
theorem localCornerColor_valid_wire_spec :
    ∀ (dIn dOut : Dir), dOut ≠ dIn.opp →
      let v := localSquareVerts dIn dOut
      (∀ ox oy : Fin 2, localCornerColor dIn dOut ox oy ≠ 0) ∧
      isTrichromatic4 v.1 v.2.1 v.2.2.1 v.2.2.2 = false ∧
      isCheckerboard4 v.1 v.2.1 v.2.2.1 v.2.2.2 = false ∧
      outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2 = [dOut] ∧
      inDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2 = [dIn.opp] ∧
      squareEdge v.1 v.2.1 v.2.2.1 v.2.2.2 dOut = (1, 2) ∧
      squareEdge v.1 v.2.1 v.2.2.1 v.2.2.2 dIn.opp = (2, 1) := by
  decide

/-- Shared-edge vertex agreement: for any two consecutive wire squares `s₁ (dIn₁, dOut₁)` and
`s₂ (dIn₂, dOut₂)` where `dIn₂ = dOut₁` and `s₂` steps from `s₁` in direction `dOut₁`, both
squares assign identical colors to both vertices of their shared edge. -/
theorem localCornerColor_shared_edge_agree :
    ∀ (dIn₁ dOut₁ dOut₂ : Dir),
      dOut₁ ≠ dIn₁.opp → dOut₂ ≠ dOut₁.opp →
      let v₁ := localSquareVerts dIn₁ dOut₁
      let v₂ := localSquareVerts dOut₁ dOut₂
      squareEdge v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2 dOut₁ =
        let e := squareEdge v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2 dOut₁.opp
        (e.2, e.1) := by
  decide

/-- Relative grid offset from `s` to `Dir.stepSq d s` as `(dx, dy) ∈ {-1, 0, 1}^2`. -/
private def dirDelta : Dir → Int × Int
  | .E => (1, 0)
  | .N => (0, 1)
  | .W => (-1, 0)
  | .S => (0, -1)

/-- Corner vertex consistency across a `90°` bend: for any `3`-step wire fragment `s₀ -> s₁ -> s₂`
where `s₁` is at relative offset `d₀` from `s₀` and `s₂` is at relative offset `d₀ + d₁` from
`s₀`, whenever `s₀` and `s₂` share a vertex `(vx, vy)` (`0 ≤ vx ≤ 1, 0 ≤ vy ≤ 1` in `s₀`'s frame),
they assign the exact same color to `(vx, vy)`. -/
theorem localCornerColor_turn_corner_agree :
    ∀ (dIn₀ d₀ d₁ dOut₂ : Dir),
      d₀ ≠ dIn₀.opp → d₁ ≠ d₀.opp → dOut₂ ≠ d₁.opp →
      let p₂ := ((dirDelta d₀).1 + (dirDelta d₁).1, (dirDelta d₀).2 + (dirDelta d₁).2)
      ∀ ox₀ oy₀ : Fin 2,
        let vx : Int := (ox₀.val : Int)
        let vy : Int := (oy₀.val : Int)
        let ox₂ : Int := vx - p₂.1
        let oy₂ : Int := vy - p₂.2
        (h : 0 ≤ ox₂ ∧ ox₂ ≤ 1 ∧ 0 ≤ oy₂ ∧ oy₂ ≤ 1) →
        localCornerColor dIn₀ d₀ ox₀ oy₀ =
          localCornerColor d₁ dOut₂ ⟨ox₂.toNat, by omega⟩ ⟨oy₂.toNat, by omega⟩ := by
  decide

private def toFin2 (k : Int) (_hk0 : 0 ≤ k) (_hk1 : k ≤ 1) : Fin 2 :=
  if k = 0 then 0 else 1

private def turnColorAt (dIn₀ d₀ d₁ dOut₂ : Dir) (vx vy : Int) : Option Color :=
  let p₁ := dirDelta d₀
  let p₂ := (p₁.1 + (dirDelta d₁).1, p₁.2 + (dirDelta d₁).2)
  let dx₀ := vx; let dy₀ := vy
  let dx₁ := vx - p₁.1; let dy₁ := vy - p₁.2
  let dx₂ := vx - p₂.1; let dy₂ := vy - p₂.2
  if h₁ : 0 ≤ dx₁ ∧ dx₁ ≤ 1 ∧ 0 ≤ dy₁ ∧ dy₁ ≤ 1 then
    some (localCornerColor d₀ d₁ (toFin2 dx₁ h₁.1 h₁.2.1) (toFin2 dy₁ h₁.2.2.1 h₁.2.2.2))
  else if h₀ : 0 ≤ dx₀ ∧ dx₀ ≤ 1 ∧ 0 ≤ dy₀ ∧ dy₀ ≤ 1 then
    some (localCornerColor dIn₀ d₀ (toFin2 dx₀ h₀.1 h₀.2.1) (toFin2 dy₀ h₀.2.2.1 h₀.2.2.2))
  else if h₂ : 0 ≤ dx₂ ∧ dx₂ ≤ 1 ∧ 0 ≤ dy₂ ∧ dy₂ ≤ 1 then
    some (localCornerColor d₁ dOut₂ (toFin2 dx₂ h₂.1 h₂.2.1) (toFin2 dy₂ h₂.2.2.1 h₂.2.2.2))
  else none

private def outerCornerSafeCheck : Bool :=
  Dir.all.all fun dIn₀ =>
    Dir.all.all fun d₀ =>
      Dir.all.all fun d₁ =>
        Dir.all.all fun dOut₂ =>
          if d₀ == dIn₀.opp || d₁ == d₀.opp || dOut₂ == d₁.opp then true
          else
            let p₀ : Int × Int := (0, 0)
            let p₁ : Int × Int := dirDelta d₀
            let p₂ : Int × Int := (p₁.1 + (dirDelta d₁).1, p₁.2 + (dirDelta d₁).2)
            let pre : Int × Int := (-(dirDelta dIn₀).1, -(dirDelta dIn₀).2)
            let post : Int × Int := (p₂.1 + (dirDelta dOut₂).1, p₂.2 + (dirDelta dOut₂).2)
            (List.finRange 4).all fun kqx =>
              (List.finRange 4).all fun kqy =>
                let qx : Int := (kqx.val : Int) - 1
                let qy : Int := (kqy.val : Int) - 1
                if (qx, qy) == p₀ || (qx, qy) == p₁ || (qx, qy) == p₂ ||
                   (qx, qy) == pre || (qx, qy) == post ||
                   !(Int.natAbs (qx - p₁.1) ≤ 1 && Int.natAbs (qy - p₁.2) ≤ 1) then true
                else
                  (List.finRange 2).all fun oxA =>
                    (List.finRange 2).all fun oyA =>
                      (List.finRange 2).all fun oxB =>
                        (List.finRange 2).all fun oyB =>
                          match turnColorAt dIn₀ d₀ d₁ dOut₂ (qx + oxA.val) (qy + oyA.val),
                                turnColorAt dIn₀ d₀ d₁ dOut₂ (qx + oxB.val) (qy + oyB.val) with
                          | some cA, some cB => cA == cB
                          | _, _ => true

private theorem outerCornerSafeCheck_eq_true : outerCornerSafeCheck = true := by
  decide

/-- Corner exterior safety (`[GOL15-E2]`): around any isolated `3`-square wire turn `(s₀ -> s₁ -> s₂)`
(`d₀ ≠ dIn₀.opp`, `d₁ ≠ d₀.opp`, `dOut₂ ≠ d₁.opp`), every exterior square `q` adjacent (`L∞ ≤ 1`)
to `s₁` and not facing an open start/end sees at most one non-zero color among `{1, 2}` on its
incident vertices (never forming `{0, 1, 2}`). -/
theorem localCornerColor_outer_corner_safe
    (dIn₀ d₀ d₁ dOut₂ : Dir) (qx qy : Int)
    (h0 : d₀ ≠ dIn₀.opp) (h1 : d₁ ≠ d₀.opp) (h2 : dOut₂ ≠ d₁.opp)
    (hqx0 : -1 ≤ qx) (hqx1 : qx ≤ 2) (hqy0 : -1 ≤ qy) (hqy1 : qy ≤ 2)
    (hp0 : (qx, qy) ≠ (0, 0))
    (hp1 : (qx, qy) ≠ dirDelta d₀)
    (hp2 : (qx, qy) ≠ ((dirDelta d₀).1 + (dirDelta d₁).1, (dirDelta d₀).2 + (dirDelta d₁).2))
    (hadj : Int.natAbs (qx - (dirDelta d₀).1) ≤ 1 ∧ Int.natAbs (qy - (dirDelta d₀).2) ≤ 1)
    (hns : (qx, qy) ≠ (-(dirDelta dIn₀).1, -(dirDelta dIn₀).2))
    (hne : (qx, qy) ≠ ((dirDelta d₀).1 + (dirDelta d₁).1 + (dirDelta dOut₂).1,
                        (dirDelta d₀).2 + (dirDelta d₁).2 + (dirDelta dOut₂).2))
    (oxA oyA oxB oyB : Fin 2) :
    ∀ cA cB, turnColorAt dIn₀ d₀ d₁ dOut₂ (qx + oxA.val) (qy + oyA.val) = some cA →
      turnColorAt dIn₀ d₀ d₁ dOut₂ (qx + oxB.val) (qy + oyB.val) = some cB → cA = cB := by
  have hall := outerCornerSafeCheck_eq_true
  unfold outerCornerSafeCheck at hall
  have hdIn₀ : dIn₀ ∈ Dir.all := by cases dIn₀ <;> decide
  have hd₀ : d₀ ∈ Dir.all := by cases d₀ <;> decide
  have hd₁ : d₁ ∈ Dir.all := by cases d₁ <;> decide
  have hdOut₂ : dOut₂ ∈ Dir.all := by cases dOut₂ <;> decide
  have hA := List.all_eq_true.mp hall dIn₀ hdIn₀
  have hB := List.all_eq_true.mp hA d₀ hd₀
  have hC := List.all_eq_true.mp hB d₁ hd₁
  have hD := List.all_eq_true.mp hC dOut₂ hdOut₂
  have hneq : (d₀ == dIn₀.opp || d₁ == d₀.opp || dOut₂ == d₁.opp) = false := by
    simp [h0, h1, h2]
  simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hD
  let kqx : Fin 4 := ⟨(qx + 1).toNat, by omega⟩
  let kqy : Fin 4 := ⟨(qy + 1).toNat, by omega⟩
  have h5 := List.all_eq_true.mp hD kqx (List.mem_finRange _)
  have h6 := List.all_eq_true.mp h5 kqy (List.mem_finRange _)
  have hqx_eq : (kqx.val : Int) - 1 = qx := by simp only [kqx]; omega
  have hqy_eq : (kqy.val : Int) - 1 = qy := by simp only [kqy]; omega
  simp only [hqx_eq, hqy_eq] at h6
  have hskip :
      ((qx, qy) == (0, 0) || (qx, qy) == dirDelta d₀ ||
       (qx, qy) == ((dirDelta d₀).1 + (dirDelta d₁).1, (dirDelta d₀).2 + (dirDelta d₁).2) ||
       (qx, qy) == (-(dirDelta dIn₀).1, -(dirDelta dIn₀).2) ||
       (qx, qy) == ((dirDelta d₀).1 + (dirDelta d₁).1 + (dirDelta dOut₂).1,
                    (dirDelta d₀).2 + (dirDelta d₁).2 + (dirDelta dOut₂).2) ||
       !(Int.natAbs (qx - (dirDelta d₀).1) ≤ 1 &&
         Int.natAbs (qy - (dirDelta d₀).2) ≤ 1)) = false := by
    simp [hp0, hp1, hp2, hns, hne, hadj.1, hadj.2]
  simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h6
  have ha1 := List.all_eq_true.mp h6 oxA (List.mem_finRange _)
  have ha2 := List.all_eq_true.mp ha1 oyA (List.mem_finRange _)
  have hb1 := List.all_eq_true.mp ha2 oxB (List.mem_finRange _)
  have hb2 := List.all_eq_true.mp hb1 oyB (List.mem_finRange _)
  intro cA cB hcA hcB
  simp only [hcA, hcB, beq_iff_eq] at hb2
  exact hb2

/-! ### Wire Overlay Abstraction & Vertex Consistency -/

/-- A square-level orthogonal wire specification assigns `(dIn, dOut)` to each active wire square. -/
abbrev WireSpec := Nat → Nat → Option (Dir × Dir)

private def match4 {α : Type} (a b c d : Option α) : Option α :=
  match a with
  | some x => some x
  | none => match b with
    | some x => some x
    | none => match c with
      | some x => some x
      | none => d

private theorem match4_eq_some {α : Type} {a b c d : Option α} {x : α}
    (h : match4 a b c d = some x) : a = some x ∨ b = some x ∨ c = some x ∨ d = some x := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [match4] at h ⊢ <;> simp [h]

private theorem match4_ne_none {α : Type} (a b c d : Option α)
    (h : a ≠ none ∨ b ≠ none ∨ c ≠ none ∨ d ≠ none) :
    match4 a b c d ≠ none := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [match4] at h ⊢

/-- Optional vertex color extracted by checking the up to 4 squares sharing `(vx, vy)`. -/
def wireOverlayOpt (W : WireSpec) (vx vy : Nat) : Option Color :=
  let c00 := (W vx vy).map fun p => localCornerColor p.1 p.2 0 0
  let c10 := if 1 ≤ vx then (W (vx - 1) vy).map fun p => localCornerColor p.1 p.2 1 0 else none
  let c01 := if 1 ≤ vy then (W vx (vy - 1)).map fun p => localCornerColor p.1 p.2 0 1 else none
  let c11 := if 1 ≤ vx ∧ 1 ≤ vy then
    (W (vx - 1) (vy - 1)).map fun p => localCornerColor p.1 p.2 1 1 else none
  match4 c00 c10 c01 c11

/-- Total vertex color extracted from a `WireSpec` overlay (defaulting to `0` on padding). -/
def wireOverlayColor (W : WireSpec) (vx vy : Nat) : Color :=
  (wireOverlayOpt W vx vy).getD 0

/-- Two active wire squares sharing any vertex `(vx, vy)` agree on the color assigned to `(vx, vy)`. -/
def WireVertexConsistent (W : WireSpec) : Prop :=
  ∀ (sx₁ sy₁ sx₂ sy₂ vx vy : Nat) (dI₁ dO₁ dI₂ dO₂ : Dir),
    W sx₁ sy₁ = some (dI₁, dO₁) →
    W sx₂ sy₂ = some (dI₂, dO₂) →
    (hx₁ : sx₁ ≤ vx ∧ vx ≤ sx₁ + 1) → (hy₁ : sy₁ ≤ vy ∧ vy ≤ sy₁ + 1) →
    (hx₂ : sx₂ ≤ vx ∧ vx ≤ sx₂ + 1) → (hy₂ : sy₂ ≤ vy ∧ vy ≤ sy₂ + 1) →
    localCornerColor dI₁ dO₁ ⟨vx - sx₁, by omega⟩ ⟨vy - sy₁, by omega⟩ =
      localCornerColor dI₂ dO₂ ⟨vx - sx₂, by omega⟩ ⟨vy - sy₂, by omega⟩

/-- If `wireOverlayOpt W vx vy = some c`, there exists an incident wire square `(sx', sy')`
assigning `c` to `(vx, vy)`. -/
theorem wireOverlayOpt_eq_some_iff (W : WireSpec) (vx vy : Nat) (c : Color) :
    wireOverlayOpt W vx vy = some c →
      ∃ sx sy dI dO, W sx sy = some (dI, dO) ∧
        ∃ (h : sx ≤ vx ∧ vx ≤ sx + 1 ∧ sy ≤ vy ∧ vy ≤ sy + 1),
          localCornerColor dI dO ⟨vx - sx, by omega⟩ ⟨vy - sy, by omega⟩ = c := by
  intro h
  rcases match4_eq_some h with h00 | h10 | h01 | h11
  · cases hw : W vx vy with
    | none => simp [hw] at h00
    | some p =>
        simp only [hw, Option.map_some, Option.some.injEq] at h00
        exact ⟨vx, vy, p.1, p.2, hw, ⟨Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩, by simpa using h00⟩
  · by_cases hvx : 1 ≤ vx
    · simp only [hvx, ↓reduceIte] at h10
      cases hw : W (vx - 1) vy with
      | none => simp [hw] at h10
      | some p =>
          simp only [hw, Option.map_some, Option.some.injEq] at h10
          have hsub : vx - (vx - 1) = 1 := by omega
          refine ⟨vx - 1, vy, p.1, p.2, hw, ⟨Nat.sub_le _ _, by omega, Nat.le_refl _, by omega⟩, ?_⟩
          simpa [hsub] using h10
    · simp [hvx] at h10
  · by_cases hvy : 1 ≤ vy
    · simp only [hvy, ↓reduceIte] at h01
      cases hw : W vx (vy - 1) with
      | none => simp [hw] at h01
      | some p =>
          simp only [hw, Option.map_some, Option.some.injEq] at h01
          have hsub : vy - (vy - 1) = 1 := by omega
          refine ⟨vx, vy - 1, p.1, p.2, hw, ⟨Nat.le_refl _, by omega, Nat.sub_le _ _, by omega⟩, ?_⟩
          simpa [hsub] using h01
    · simp [hvy] at h01
  · by_cases hxy : 1 ≤ vx ∧ 1 ≤ vy
    · simp only [hxy, and_self, ↓reduceIte] at h11
      cases hw : W (vx - 1) (vy - 1) with
      | none => simp [hw] at h11
      | some p =>
          simp only [hw, Option.map_some, Option.some.injEq] at h11
          have hx1 : vx - (vx - 1) = 1 := by omega
          have hy1 : vy - (vy - 1) = 1 := by omega
          refine ⟨vx - 1, vy - 1, p.1, p.2, hw, ⟨Nat.sub_le _ _, by omega, Nat.sub_le _ _, by omega⟩, ?_⟩
          simpa [hx1, hy1] using h11
    · simp [hxy] at h11

private theorem wireOverlayOpt_ne_none_of_mem (W : WireSpec)
    {sx sy vx vy : Nat} {dI dO : Dir} (hW : W sx sy = some (dI, dO))
    (hx0 : sx ≤ vx) (hx1 : vx ≤ sx + 1) (hy0 : sy ≤ vy) (hy1 : vy ≤ sy + 1) :
    wireOverlayOpt W vx vy ≠ none := by
  unfold wireOverlayOpt
  apply match4_ne_none
  have hdx : vx - sx = 0 ∨ vx - sx = 1 := by omega
  have hdy : vy - sy = 0 ∨ vy - sy = 1 := by omega
  rcases hdx with hx | hx <;> rcases hdy with hy | hy
  · left
    have hsx : sx = vx := by omega
    have hsy : sy = vy := by omega
    subst hsx; subst hsy; simp [hW]
  · right; right; left
    have hsx : sx = vx := by omega
    have hsy : sy = vy - 1 := by omega
    have hvy1 : 1 ≤ vy := by omega
    subst hsx; rw [← hsy]; simp [hW, hvy1]
  · right; left
    have hsx : sx = vx - 1 := by omega
    have hsy : sy = vy := by omega
    have hvx1 : 1 ≤ vx := by omega
    subst hsy; rw [← hsx]; simp [hW, hvx1]
  · right; right; right
    have hsx : sx = vx - 1 := by omega
    have hsy : sy = vy - 1 := by omega
    have hvx1 : 1 ≤ vx := by omega
    have hvy1 : 1 ≤ vy := by omega
    rw [← hsx, ← hsy]; simp [hW, hvx1, hvy1]

/-- Under `WireVertexConsistent W`, if `(sx, sy)` is active and covers `(vx, vy)`, then
`wireOverlayColor W vx vy` equals the local corner color of `(sx, sy)` at `(vx - sx, vy - sy)`. -/
theorem wireOverlayColor_eq_of_mem {W : WireSpec} (hcon : WireVertexConsistent W)
    {sx sy vx vy : Nat} {dI dO : Dir} (hW : W sx sy = some (dI, dO))
    (hx0 : sx ≤ vx) (hx1 : vx ≤ sx + 1) (hy0 : sy ≤ vy) (hy1 : vy ≤ sy + 1) :
    wireOverlayColor W vx vy =
      localCornerColor dI dO ⟨vx - sx, by omega⟩ ⟨vy - sy, by omega⟩ := by
  have hne := wireOverlayOpt_ne_none_of_mem W hW hx0 hx1 hy0 hy1
  cases hopt : wireOverlayOpt W vx vy with
  | none => exact absurd hopt hne
  | some c =>
      obtain ⟨sx', sy', dI', dO', hW', hbd', hcol'⟩ := wireOverlayOpt_eq_some_iff W vx vy c hopt
      have heq := hcon sx' sy' sx sy vx vy dI' dO' dI dO hW' hW
        ⟨hbd'.1, hbd'.2.1⟩ ⟨hbd'.2.2.1, hbd'.2.2.2⟩ ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
      simp only [wireOverlayColor, hopt, Option.getD_some]
      exact hcol'.symm.trans heq

/-- If `wireOverlayColor W vx vy ≠ 0`, then `wireOverlayOpt W vx vy = some (wireOverlayColor W vx vy)`. -/
theorem wireOverlayOpt_of_color_ne_zero {W : WireSpec} {vx vy : Nat}
    (hne : wireOverlayColor W vx vy ≠ 0) :
    wireOverlayOpt W vx vy = some (wireOverlayColor W vx vy) := by
  unfold wireOverlayColor at hne ⊢
  cases h : wireOverlayOpt W vx vy with
  | none => rw [h] at hne; exact absurd rfl hne
  | some c => simp

/-- Any unit square `(sx, sy)` in `BrouwerInst N` whose corners equal `localSquareVerts dI dO`
(`dO ≠ dI.opp`) is non-solution, non-checkerboard, and advances one `Def 1.6` step in direction `dO`. -/
theorem localSquareVerts_brouwerStep {N : Nat} (I : BrouwerInst N) (sx sy : Nat)
    (dI dO : Dir) (hvalid : dO ≠ dI.opp)
    (hv : squareVerts I.color sx sy = localSquareVerts dI dO) (prev : Option Dir) :
    let nxt := Dir.stepSq dO (sx, sy)
    brouwerNextDir I sx sy prev = some dO ∧
    brouwerStep I (sx, sy, prev) = some (nxt.1, nxt.2, some dO) := by
  have hspec := localCornerColor_valid_wire_spec dI dO hvalid
  have hntri : isTrichromatic4 (localSquareVerts dI dO).1 (localSquareVerts dI dO).2.1
      (localSquareVerts dI dO).2.2.1 (localSquareVerts dI dO).2.2.2 = false := hspec.2.1
  have houts : outDoors4 (localSquareVerts dI dO).1 (localSquareVerts dI dO).2.1
      (localSquareVerts dI dO).2.2.1 (localSquareVerts dI dO).2.2.2 = [dO] := hspec.2.2.2.1
  simp only [brouwerStep, brouwerNextDir, hv, hntri, Bool.false_eq_true, ↓reduceIte, houts,
    and_self]

/-- Four-corner local vertex agreement for any active square `(sx, sy)` in a
`WireVertexConsistent` overlay whose `I.color` matches `wireOverlayColor W` on `[sx, sx+1] × [sy, sy+1]`. -/
theorem squareVerts_eq_localSquareVerts_of_mem {W : WireSpec} (hcon : WireVertexConsistent W)
    (c : Nat → Nat → Color) {sx sy : Nat} {dI dO : Dir}
    (hW : W sx sy = some (dI, dO))
    (hc : ∀ ox oy : Fin 2, c (sx + ox.val) (sy + oy.val) = wireOverlayColor W (sx + ox.val) (sy + oy.val)) :
    squareVerts c sx sy = localSquareVerts dI dO := by
  have h00 : c sx sy = localCornerColor dI dO 0 0 := by
    simpa using (hc 0 0).trans (wireOverlayColor_eq_of_mem hcon hW (Nat.le_refl _) (by omega)
      (Nat.le_refl _) (by omega))
  have h10 : c (sx + 1) sy = localCornerColor dI dO 1 0 := by
    have he := wireOverlayColor_eq_of_mem hcon (vx := sx + 1) (vy := sy)
      hW (by omega) (by omega) (Nat.le_refl _) (by omega)
    have hsub : sx + 1 - sx = 1 := by omega
    simpa [hsub] using (hc 1 0).trans he
  have h11 : c (sx + 1) (sy + 1) = localCornerColor dI dO 1 1 := by
    have he := wireOverlayColor_eq_of_mem hcon (vx := sx + 1) (vy := sy + 1)
      hW (by omega) (by omega) (by omega) (by omega)
    have hsubx : sx + 1 - sx = 1 := by omega
    have hsuby : sy + 1 - sy = 1 := by omega
    simpa [hsubx, hsuby] using (hc 1 1).trans he
  have h01 : c sx (sy + 1) = localCornerColor dI dO 0 1 := by
    have he := wireOverlayColor_eq_of_mem hcon (vx := sx) (vy := sy + 1)
      hW (Nat.le_refl _) (by omega) (by omega) (by omega)
    have hsuby : sy + 1 - sy = 1 := by omega
    simpa [hsuby] using (hc 0 1).trans he
  simp [squareVerts, localSquareVerts, h00, h10, h11, h01]

/-! ## Section 4: `[GOL15-E1]` Explicit Closed-Form Integer Lattice Coordinates -/

/-- Exact width of a depth-`k` subformula box `S(Φ_x)` (`k = n - |x|`): `44 * 2^k - 32`. -/
def boxW (k : Nat) : Nat :=
  44 * 2 ^ k - 32

/-- Exact half-height of a depth-`k` subformula box `S(Φ_x)`: `8 * k + 4`. -/
def boxH (k : Nat) : Nat :=
  8 * k + 4

/-- Exact horizontal midline `yMid n = 8 * n + 8` shared by all nested boxes in an `n`-variable QBF. -/
def yMid (n : Nat) : Nat :=
  8 * n + 8

/-- Explicit outer grid dimension `2^{M(n)}` with `M(n) = n + 6`. -/
def gridPow (n : Nat) : Nat :=
  2 ^ (n + 6)

/-- Leaf box width `boxW 0 = 12`. -/
@[simp] theorem boxW_zero : boxW 0 = 12 := rfl

/-- Minimum `boxW k ≥ 12` for all `k`. -/
theorem twelve_le_boxW (k : Nat) : 12 ≤ boxW k := by
  unfold boxW
  have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- Exact width recurrence `boxW (k + 1) = 4 + boxW k + 16 + boxW k + 12`. -/
theorem boxW_succ (k : Nat) : boxW (k + 1) = 4 + boxW k + 16 + boxW k + 12 := by
  unfold boxW
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

/-- `boxH` recurrence `boxH (k + 1) = boxH k + 8`. -/
@[simp] theorem boxH_succ (k : Nat) : boxH (k + 1) = boxH k + 8 := by
  unfold boxH; omega

/-- Big-endian bit value of a prefix `x : List Bool`. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToNat bs

/-- Number of `true` bits in a prefix `x : List Bool`. -/
def popcount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + popcount bs

private theorem bitsToNat_append_singleton (x : List Bool) (b : Bool) :
    bitsToNat (x ++ [b]) = 2 * bitsToNat x + if b then 1 else 0 := by
  induction x with
  | nil => cases b <;> simp [bitsToNat]
  | cons a xs ih =>
      simp only [List.cons_append, bitsToNat, List.length_append, List.length_singleton, ih,
        Nat.pow_succ]
      generalize (2 ^ xs.length) = p
      cases a <;> cases b <;> simp <;> omega

private theorem popcount_append_singleton (x : List Bool) (b : Bool) :
    popcount (x ++ [b]) = popcount x + if b then 1 else 0 := by
  induction x with
  | nil => cases b <;> simp [popcount]
  | cons a xs ih => simp only [List.cons_append, popcount, ih]; cases a <;> omega

/-- Accumulator helper for the recursive left x-coordinate of `S(Φ_x)`. -/
def boxXLeftAux (n i xL : Nat) : List Bool → Nat
  | [] => xL
  | false :: xs => boxXLeftAux n (i + 1) (xL + 4) xs
  | true :: xs => boxXLeftAux n (i + 1) (xL + 4 + boxW (n - (i + 1)) + 16) xs

/-- Exact left x-coordinate of box `S(Φ_x)` inside `{0 .. gridPow n - 1}^2`. -/
def boxXLeft (n : Nat) (x : List Bool) : Nat :=
  boxXLeftAux n 0 4 x

private theorem boxXLeftAux_append_singleton (n i xL : Nat) (x : List Bool) (b : Bool) :
    boxXLeftAux n i xL (x ++ [b]) =
      if b then boxXLeftAux n i xL x + 4 + boxW (n - (i + x.length + 1)) + 16
      else boxXLeftAux n i xL x + 4 := by
  induction x generalizing i xL with
  | nil => cases b <;> simp [boxXLeftAux]
  | cons a xs ih =>
      have hidx : i + 1 + xs.length + 1 = i + (xs.length + 1) + 1 := by omega
      cases a <;> simp only [List.cons_append, boxXLeftAux, List.length_cons]
      · rw [ih (i + 1) (xL + 4), hidx]
      · rw [ih (i + 1) (xL + 4 + boxW (n - (i + 1)) + 16), hidx]

/-- Appending `false` moves into the left child box at offset `+ 4`. -/
theorem boxXLeft_append_false (n : Nat) (x : List Bool) :
    boxXLeft n (x ++ [false]) = boxXLeft n x + 4 := by
  simp [boxXLeft, boxXLeftAux_append_singleton]

/-- Appending `true` moves into the right child box at offset `+ 4 + boxW (n - (|x| + 1)) + 16`. -/
theorem boxXLeft_append_true (n : Nat) (x : List Bool) :
    boxXLeft n (x ++ [true]) = boxXLeft n x + 4 + boxW (n - (x.length + 1)) + 16 := by
  simp [boxXLeft, boxXLeftAux_append_singleton]

private theorem boxXLeftAux_closed_form (n i xL : Nat) (x : List Bool) (hx : i + x.length ≤ n) :
    boxXLeftAux n i xL x + 16 * popcount x =
      xL + 4 * x.length + 44 * 2 ^ (n - (i + x.length)) * bitsToNat x := by
  induction x generalizing i xL with
  | nil => simp [boxXLeftAux, popcount, bitsToNat]
  | cons b xs ih =>
      have hxs : (i + 1) + xs.length ≤ n := by simp at hx; omega
      have hih := ih (i + 1)
      have hidx : i + 1 + xs.length = i + (xs.length + 1) := by omega
      have hexp : n - (i + 1) = (n - (i + (xs.length + 1))) + xs.length := by
        simp only [List.length_cons] at hx; omega
      cases b
      · have h := hih (xL + 4) hxs
        simp only [boxXLeftAux, popcount, bitsToNat, List.length_cons, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_add] at h ⊢
        rw [hidx] at h
        omega
      · have h := hih (xL + 4 + boxW (n - (i + 1)) + 16) hxs
        simp only [boxXLeftAux, popcount, bitsToNat, List.length_cons, ↓reduceIte] at h ⊢
        rw [hidx] at h
        unfold boxW at h ⊢
        have hpow : 2 ^ (n - (i + 1)) = 2 ^ (n - (i + (xs.length + 1))) * 2 ^ xs.length := by
          rw [hexp, Nat.pow_add]
        have h1 : 1 ≤ 2 ^ (n - (i + 1)) := Nat.one_le_two_pow
        have h32 : 32 ≤ 44 * 2 ^ (n - (i + 1)) := by omega
        calc
          boxXLeftAux n (i + 1) (xL + 4 + (44 * 2 ^ (n - (i + 1)) - 32) + 16) xs +
              16 * (1 + popcount xs)
            = (boxXLeftAux n (i + 1) (xL + 4 + (44 * 2 ^ (n - (i + 1)) - 32) + 16) xs +
                16 * popcount xs) + 16 := by omega
          _ = xL + 4 + (44 * 2 ^ (n - (i + 1)) - 32) + 16 + 4 * xs.length +
                44 * 2 ^ (n - (i + (xs.length + 1))) * bitsToNat xs + 16 := by rw [h]
          _ = xL + 4 * (xs.length + 1) +
                (44 * 2 ^ (n - (i + 1)) + 44 * 2 ^ (n - (i + (xs.length + 1))) * bitsToNat xs) := by
              omega
          _ = xL + 4 * (xs.length + 1) +
                44 * 2 ^ (n - (i + (xs.length + 1))) * (2 ^ xs.length + bitsToNat xs) := by
              congr 1
              rw [hpow, ← Nat.mul_assoc 44, ← Nat.mul_add]

/-- `[GOL15-E1]` Exact closed-form formula for `boxXLeft n x`:
`boxXLeft n x + 16 * popcount x = 4 + 4 * x.length + 44 * 2 ^ (n - x.length) * bitsToNat x`. -/
theorem boxXLeft_closed_form (n : Nat) (x : List Bool) (hx : x.length ≤ n) :
    boxXLeft n x + 16 * popcount x =
      4 + 4 * x.length + 44 * 2 ^ (n - x.length) * bitsToNat x := by
  simpa [boxXLeft] using boxXLeftAux_closed_form n 0 4 x (by omega)

private theorem four_le_boxXLeftAux (n i xL : Nat) (x : List Bool) :
    xL ≤ boxXLeftAux n i xL x := by
  induction x generalizing i xL with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
      cases b
      · exact Nat.le_trans (by omega) (ih (i + 1) (xL + 4))
      · exact Nat.le_trans (by omega) (ih (i + 1) (xL + 4 + boxW (n - (i + 1)) + 16))

/-- Every box starts at `4 ≤ boxXLeft n x`. -/
theorem four_le_boxXLeft (n : Nat) (x : List Bool) : 4 ≤ boxXLeft n x :=
  four_le_boxXLeftAux n 0 4 x

private theorem boxXLeftAux_add_boxW_le (n i xL : Nat) (x : List Bool) (hx : i + x.length ≤ n) :
    boxXLeftAux n i xL x + boxW (n - (i + x.length)) ≤ xL + boxW (n - i) := by
  induction x generalizing i xL with
  | nil => simp [boxXLeftAux]
  | cons b xs ih =>
      have hxs : (i + 1) + xs.length ≤ n := by simp at hx; omega
      have hidx : i + 1 + xs.length = i + (xs.length + 1) := by omega
      have hsub : n - i = (n - (i + 1)) + 1 := by simp at hx; omega
      have hbw := boxW_succ (n - (i + 1))
      rw [← hsub] at hbw
      cases b
      · have h := ih (i + 1) (xL + 4) hxs
        simp only [boxXLeftAux, List.length_cons]
        rw [← hidx]; omega
      · have h := ih (i + 1) (xL + 4 + boxW (n - (i + 1)) + 16) hxs
        simp only [boxXLeftAux, List.length_cons]
        rw [← hidx]; omega

/-- Every sub-box `S(Φ_x)` (`|x| ≤ n`) lies strictly inside the root box `[4, 4 + boxW n]`. -/
theorem boxXLeft_add_boxW_le (n : Nat) (x : List Bool) (hx : x.length ≤ n) :
    boxXLeft n x + boxW (n - x.length) ≤ 4 + boxW n := by
  simpa [boxXLeft] using boxXLeftAux_add_boxW_le n 0 4 x (by omega)

/-- Vertical lower bound: `4 ≤ yMid n - boxH n` leaves `≥ 3` `0`-padded rows above `y = 0`. -/
theorem four_le_yMid_sub_boxH (n : Nat) : 4 ≤ yMid n - boxH n := by
  unfold yMid boxH; omega

private theorem linear_le_mul_two_pow (n : Nat) : 16 * n + 20 < 2 ^ (n + 6) := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Vertical upper bound: `yMid n + boxH n + 4 < gridPow n` leaves `≥ 2`-cell `0`-padding below
the top Brouwer boundary `y = 2^{n+6} - 1`. -/
theorem yMid_add_boxH_lt_gridPow (n : Nat) : yMid n + boxH n + 4 < gridPow n := by
  unfold yMid boxH gridPow
  have h := linear_le_mul_two_pow n
  omega

/-- Horizontal upper bound: root box + `4`-cell terminal extension fits strictly inside `gridPow n`. -/
theorem root_right_lt_gridPow (n : Nat) : 4 + boxW n + 4 < gridPow n := by
  unfold boxW gridPow
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [show n + 6 = 6 + n by omega, Nat.pow_add]
  have h6 : 2 ^ 6 = 64 := by decide
  rw [h6]
  omega

/-- `2 ≤ gridPow n` for every `n`. -/
theorem two_le_gridPow (n : Nat) : 2 ≤ gridPow n := by
  have h := root_right_lt_gridPow n
  omega

private theorem distinct_prefixesAux_gap_ge_16 (n i xL : Nat) :
    ∀ (x₁ x₂ : List Bool), x₁.length = x₂.length → i + x₁.length ≤ n → x₁ ≠ x₂ →
      boxXLeftAux n i xL x₁ + boxW (n - (i + x₁.length)) + 16 ≤ boxXLeftAux n i xL x₂ ∨
      boxXLeftAux n i xL x₂ + boxW (n - (i + x₂.length)) + 16 ≤ boxXLeftAux n i xL x₁ := by
  intro x₁
  induction x₁ generalizing i xL with
  | nil =>
      intro x₂ hlen _ hne
      cases x₂ with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | cons b₁ xs₁ ih =>
      intro x₂ hlen hle hne
      cases x₂ with
      | nil => simp at hlen
      | cons b₂ xs₂ =>
          have hlen_xs : xs₁.length = xs₂.length := by simpa using hlen
          have hle_xs : (i + 1) + xs₁.length ≤ n := by simp at hle; omega
          have hidx1 : i + 1 + xs₁.length = i + (xs₁.length + 1) := by omega
          have hidx2 : i + 1 + xs₂.length = i + (xs₂.length + 1) := by omega
          by_cases hbb : b₁ = b₂
          · subst hbb
            have hne_xs : xs₁ ≠ xs₂ := fun h => hne (by subst h; rfl)
            cases b₁
            · simpa only [boxXLeftAux, List.length_cons, ← hidx1, ← hidx2] using
                ih (i + 1) (xL + 4) xs₂ hlen_xs hle_xs hne_xs
            · simpa only [boxXLeftAux, List.length_cons, ← hidx1, ← hidx2] using
                ih (i + 1) (xL + 4 + boxW (n - (i + 1)) + 16) xs₂ hlen_xs hle_xs hne_xs
          · have hle_xs2 : (i + 1) + xs₂.length ≤ n := by omega
            have h1 := boxXLeftAux_add_boxW_le n (i + 1) (xL + 4) xs₁ hle_xs
            have h2 := boxXLeftAux_add_boxW_le n (i + 1) (xL + 4) xs₂ hle_xs2
            have hf1 := four_le_boxXLeftAux n (i + 1) (xL + 4 + boxW (n - (i + 1)) + 16) xs₁
            have hf2 := four_le_boxXLeftAux n (i + 1) (xL + 4 + boxW (n - (i + 1)) + 16) xs₂
            cases b₁ <;> cases b₂
            · exact absurd rfl hbb
            · left
              simp only [boxXLeftAux, List.length_cons, ← hidx1]
              omega
            · right
              simp only [boxXLeftAux, List.length_cons, ← hidx2]
              omega
            · exact absurd rfl hbb

/-- `[GOL15-E1]` Inter-box horizontal separation: any two distinct same-length prefixes
`x₁ ≠ x₂` (`|x₁| = |x₂| ≤ n`) are separated horizontally by at least `16` squares (`≥ 14`
full `0`-columns). -/
theorem distinct_prefixes_gap_ge_16 (n : Nat)
    (x₁ x₂ : List Bool) (hlen : x₁.length = x₂.length) (hle : x₁.length ≤ n) (hne : x₁ ≠ x₂) :
    boxXLeft n x₁ + boxW (n - x₁.length) + 16 ≤ boxXLeft n x₂ ∨
    boxXLeft n x₂ + boxW (n - x₂.length) + 16 ≤ boxXLeft n x₁ := by
  simpa [boxXLeft] using distinct_prefixesAux_gap_ge_16 n 0 4 x₁ x₂ hlen (by omega) hne

/-! ## Section 5: Planar `WirePath` Execution, Transforms, & Straight-Segment Walks -/

/-- Single planar wire step along `W`: when `W s.1 s.2 = some (_, dO)`, advance to
`Dir.stepSq dO s`. -/
def wireStep (W : WireSpec) (s : Nat × Nat) : Option (Nat × Nat) :=
  (W s.1 s.2).map fun p => Dir.stepSq p.2 s

/-- Execute up to `k` steps of `wireStep W` starting from `s`, halting early on `none`. -/
def wireFollow (W : WireSpec) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | k + 1, s => match wireStep W s with | none => s | some s' => wireFollow W k s'

/-- List of squares visited during a `k`-step execution of `wireStep W` starting from `s`. -/
def wireTrace (W : WireSpec) : Nat → Nat × Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, s => s :: match wireStep W s with | none => [] | some s' => wireTrace W k s'

/-- Exact `k`-step active planar wire path on `W` from `s` to `t` with visited square list `tr`:
every square of `tr` is active in `W`, `wireFollow W k s = t`, and `wireTrace W k s = tr`. -/
structure WirePath (W : WireSpec) (s t : Nat × Nat) (k : Nat) (tr : List (Nat × Nat)) : Prop where
  -- Endpoint reached after `k` steps along `W` from `s`.
  follow_eq : wireFollow W k s = t
  -- Exact trace list recorded along the `k` steps.
  trace_eq : wireTrace W k s = tr
  -- Exact step count equal to trace length.
  length_eq : tr.length = k
  -- Every visited square on the trace is active in `W`.
  all_active : ∀ p ∈ tr, W p.1 p.2 ≠ none

/-- Zero-step trivial `WirePath` from `s` to `s` with empty trace `[]`. -/
theorem wirePath_refl (W : WireSpec) (s : Nat × Nat) : WirePath W s s 0 [] :=
  ⟨rfl, rfl, rfl, fun _ h => by simp at h⟩

/-- Single active wire step from `(sx, sy)` yields a `1`-step `WirePath` to `Dir.stepSq dO (sx, sy)`. -/
theorem wirePath_step1 {W : WireSpec} {sx sy : Nat} {dI dO : Dir}
    (hw : W sx sy = some (dI, dO)) :
    WirePath W (sx, sy) (Dir.stepSq dO (sx, sy)) 1 [(sx, sy)] :=
  ⟨by simp [wireFollow, wireStep, hw], by simp [wireTrace, wireStep, hw], rfl,
    fun p hp => by simp only [List.mem_singleton] at hp; subst hp; simp [hw]⟩

private theorem wirePath_trans_aux (W : WireSpec) :
    ∀ (k1 k2 : Nat) (s u t : Nat × Nat) (tr1 tr2 : List (Nat × Nat)),
      wireFollow W k1 s = u → wireTrace W k1 s = tr1 → tr1.length = k1 →
      (∀ p ∈ tr1, W p.1 p.2 ≠ none) →
      wireFollow W k2 u = t → wireTrace W k2 u = tr2 →
      wireFollow W (k1 + k2) s = t ∧ wireTrace W (k1 + k2) s = tr1 ++ tr2 := by
  intro k1
  induction k1 with
  | zero =>
      intro k2 s u t tr1 tr2 hfu htu _ _ hft htt
      simp only [wireFollow] at hfu; simp only [wireTrace] at htu
      subst hfu; subst htu; simpa using ⟨hft, htt⟩
  | succ k ih =>
      intro k2 s u t tr1 tr2 hfu htu hlen hact hft htt
      simp only [wireTrace] at htu
      cases hst : wireStep W s with
      | none =>
          have hs : s ∈ tr1 := by rw [← htu]; simp [hst]
          have hne := hact s hs
          simp only [wireStep, Option.map_eq_none_iff] at hst; exact absurd hst hne
      | some s' =>
          rw [hst] at htu; simp only [wireFollow, hst] at hfu
          rw [← htu] at hlen; simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hact' : ∀ p ∈ wireTrace W k s', W p.1 p.2 ≠ none := fun p hp =>
            hact p (by rw [← htu]; exact List.mem_cons_of_mem _ hp)
          have hrec := ih k2 s' u t (wireTrace W k s') tr2 hfu rfl hlen hact' hft htt
          rw [Nat.succ_add]
          exact ⟨by simp only [wireFollow, hst, hrec.1],
            by simp only [wireTrace, hst, hrec.2, ← htu, List.cons_append]⟩

/-- Concatenation of adjacent `WirePath` segments `s → u` and `u → t` on the same `WireSpec`. -/
theorem wirePath_trans {W : WireSpec} {s u t : Nat × Nat} {k1 k2 : Nat}
    {tr1 tr2 : List (Nat × Nat)} (h1 : WirePath W s u k1 tr1) (h2 : WirePath W u t k2 tr2) :
    WirePath W s t (k1 + k2) (tr1 ++ tr2) := by
  have ha := wirePath_trans_aux W k1 k2 s u t tr1 tr2 h1.follow_eq h1.trace_eq h1.length_eq
    h1.all_active h2.follow_eq h2.trace_eq
  refine ⟨ha.1, ha.2, by simp [h1.length_eq, h2.length_eq], fun p hp => ?_⟩
  rcases List.mem_append.mp hp with h | h
  · exact h1.all_active p h
  · exact h2.all_active p h

private theorem wirePath_xform_aux (T : Nat × Nat → Nat × Nat) (dT : Dir → Dir) :
    ∀ (k : Nat) (W1 W2 : WireSpec) (s t : Nat × Nat) (tr : List (Nat × Nat)),
      wireFollow W1 k s = t → wireTrace W1 k s = tr →
      (∀ p ∈ tr, W1 p.1 p.2 ≠ none) →
      (∀ p ∈ tr, ∀ dI dO, W1 p.1 p.2 = some (dI, dO) →
        T (Dir.stepSq dO p) = Dir.stepSq (dT dO) (T p)) →
      (∀ p ∈ tr, W2 (T p).1 (T p).2 = (W1 p.1 p.2).map fun d => (dT d.1, dT d.2)) →
      WirePath W2 (T s) (T t) k (tr.map T) := by
  intro k
  induction k with
  | zero =>
      intro W1 W2 s t tr hft htt _ _ _
      simp only [wireFollow] at hft; simp only [wireTrace] at htt
      subst hft; subst htt; exact wirePath_refl W2 _
  | succ k ih =>
      intro W1 W2 s t tr hft htt hact hstep heq
      have hs : s ∈ tr := by rw [← htt]; simp only [wireTrace, List.mem_cons, true_or]
      cases hw1 : W1 s.1 s.2 with
      | none => exact absurd hw1 (hact s hs)
      | some p =>
          have hst1 : wireStep W1 s = some (Dir.stepSq p.2 s) := by simp [wireStep, hw1]
          have hw2 : W2 (T s).1 (T s).2 = some (dT p.1, dT p.2) := by rw [heq s hs, hw1]; rfl
          have hst2 : wireStep W2 (T s) = some (T (Dir.stepSq p.2 s)) := by
            simp only [wireStep, hw2, Option.map_some, hstep s hs p.1 p.2 hw1]
          simp only [wireFollow, hst1] at hft; simp only [wireTrace, hst1] at htt
          have hact' : ∀ q ∈ wireTrace W1 k (Dir.stepSq p.2 s), W1 q.1 q.2 ≠ none := fun q hq =>
            hact q (by rw [← htt]; exact List.mem_cons_of_mem _ hq)
          have hstep' : ∀ q ∈ wireTrace W1 k (Dir.stepSq p.2 s), ∀ dI dO,
              W1 q.1 q.2 = some (dI, dO) →
              T (Dir.stepSq dO q) = Dir.stepSq (dT dO) (T q) := fun q hq =>
            hstep q (by rw [← htt]; exact List.mem_cons_of_mem _ hq)
          have heq' : ∀ q ∈ wireTrace W1 k (Dir.stepSq p.2 s),
              W2 (T q).1 (T q).2 = (W1 q.1 q.2).map fun d => (dT d.1, dT d.2) := fun q hq =>
            heq q (by rw [← htt]; exact List.mem_cons_of_mem _ hq)
          have hrec := ih W1 W2 (Dir.stepSq p.2 s) t (wireTrace W1 k (Dir.stepSq p.2 s))
            hft rfl hact' hstep' heq'
          refine ⟨by simp only [wireFollow, hst2, hrec.follow_eq],
            by simp only [wireTrace, hst2, ← htt, List.map_cons]; congr 1; exact hrec.trace_eq,
            by simp [← htt, hrec.length_eq], fun q hq => ?_⟩
          rw [← htt] at hq; simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp [hw2]
          · exact hrec.all_active q hq

/-- Pointwise agreement along `tr` transports a `WirePath` from `W1` to `W2`. -/
theorem wirePath_map {W1 W2 : WireSpec} {s t : Nat × Nat} {k : Nat}
    {tr : List (Nat × Nat)} (h : WirePath W1 s t k tr)
    (heq : ∀ p ∈ tr, W1 p.1 p.2 = W2 p.1 p.2) : WirePath W2 s t k tr := by
  have hx := wirePath_xform_aux id id k W1 W2 s t tr h.follow_eq h.trace_eq h.all_active
    (fun _ _ _ _ _ => rfl) (fun p hp => by simp only [id_eq]; rw [← heq p hp]; cases W1 p.1 p.2 <;> rfl)
  simpa using hx

/-- Vertical direction reflection swapping `N` and `S` (`E` and `W` unchanged). -/
def Dir.vflip : Dir → Dir | .N => .S | .S => .N | d => d

/-- Horizontal/vertical translation `(dx, dy)` lifts a `WirePath` from `W1` to `W2` when `W1`
never steps west/south off `0`. -/
theorem wirePath_shift {W1 W2 : WireSpec} (dx dy : Nat) {s t : Nat × Nat} {k : Nat}
    {tr : List (Nat × Nat)} (hp : WirePath W1 s t k tr)
    (hpos : ∀ p ∈ tr, ∀ dI dO, W1 p.1 p.2 = some (dI, dO) → (dO = .W → 1 ≤ p.1) ∧ (dO = .S → 1 ≤ p.2))
    (heq : ∀ p ∈ tr, W2 (p.1 + dx) (p.2 + dy) = W1 p.1 p.2) :
    WirePath W2 (s.1 + dx, s.2 + dy) (t.1 + dx, t.2 + dy) k
      (tr.map fun p => (p.1 + dx, p.2 + dy)) :=
  wirePath_xform_aux (fun p => (p.1 + dx, p.2 + dy)) id k W1 W2 s t tr
    hp.follow_eq hp.trace_eq hp.all_active
    (fun p hm dI dO hw => by
      have hp' := hpos p hm dI dO hw
      rcases p with ⟨sx, sy⟩
      cases dO <;> simp only [Dir.stepSq, id_eq, Prod.mk.injEq]
      · exact ⟨by omega, trivial⟩
      · exact ⟨trivial, by omega⟩
      · have := hp'.1 rfl; exact ⟨by omega, trivial⟩
      · have := hp'.2 rfl; exact ⟨trivial, by omega⟩)
    (fun p hm => by rw [heq p hm]; cases W1 p.1 p.2 <;> rfl)

/-- Vertical reflection across `y = ym` (`p.2 ↦ 2 * ym - p.2`) lifts a `WirePath` from `W1` to
`W2` when every trace square satisfies `1 ≤ p.2` and `p.2 + 1 ≤ 2 * ym`. -/
theorem wirePath_vflip {W1 W2 : WireSpec} (ym : Nat) {s t : Nat × Nat} {k : Nat}
    {tr : List (Nat × Nat)} (hp : WirePath W1 s t k tr)
    (hbd : ∀ p ∈ tr, 1 ≤ p.2 ∧ p.2 + 1 ≤ 2 * ym)
    (heq : ∀ p ∈ tr, W2 p.1 (2 * ym - p.2) = (W1 p.1 p.2).map fun d => (d.1.vflip, d.2.vflip)) :
    WirePath W2 (s.1, 2 * ym - s.2) (t.1, 2 * ym - t.2) k
      (tr.map fun p => (p.1, 2 * ym - p.2)) :=
  wirePath_xform_aux (fun p => (p.1, 2 * ym - p.2)) Dir.vflip k W1 W2 s t tr
    hp.follow_eq hp.trace_eq hp.all_active
    (fun p hm dI dO _ => by
      have hb := hbd p hm
      rcases p with ⟨sx, sy⟩
      cases dO <;> simp [Dir.vflip, Dir.stepSq] <;> omega)
    heq

/-- Square reached after `i` straight unit steps from `(sx, sy)` in direction `d`. -/
def stepDirN (d : Dir) (i sx sy : Nat) : Nat × Nat :=
  match d with | .E => (sx + i, sy) | .N => (sx, sy + i) | .W => (sx - i, sy) | .S => (sx, sy - i)

/-- Bounding predicate characterizing all `len` squares visited along a straight `walkDir_path`
segment from `(sx, sy)` in direction `d`. -/
def inWalkBox (d : Dir) (sx sy len : Nat) (p : Nat × Nat) : Prop :=
  match d with
  | .E => p.2 = sy ∧ sx ≤ p.1 ∧ p.1 < sx + len
  | .N => p.1 = sx ∧ sy ≤ p.2 ∧ p.2 < sy + len
  | .W => p.2 = sy ∧ sx - len < p.1 ∧ p.1 ≤ sx
  | .S => p.1 = sx ∧ sy - len < p.2 ∧ p.2 ≤ sy

/-- Straight `len`-step `WirePath` builder in direction `d` when every step along `stepDirN d i sx sy`
has specification `some (d, d)`. -/
theorem walkDir_path {W : WireSpec} (d : Dir) (sx sy len : Nat)
    (hle : (d = .W → len ≤ sx) ∧ (d = .S → len ≤ sy))
    (h : ∀ i < len, W (stepDirN d i sx sy).1 (stepDirN d i sx sy).2 = some (d, d)) :
    ∃ tr, WirePath W (sx, sy) (stepDirN d len sx sy) len tr ∧ ∀ p ∈ tr, inWalkBox d sx sy len p := by
  induction len generalizing sx sy with
  | zero =>
      have h0 : stepDirN d 0 sx sy = (sx, sy) := by cases d <;> rfl
      exact ⟨[], by rw [h0]; exact wirePath_refl W _, fun p hp => by simp at hp⟩
  | succ k ih =>
      have h0' : W sx sy = some (d, d) := by
        have hsd : stepDirN d 0 sx sy = (sx, sy) := by cases d <;> rfl
        simpa [hsd] using h 0 (Nat.zero_lt_succ k)
      have h1 := wirePath_step1 h0'
      have hw : d = .W → k + 1 ≤ sx := hle.1
      have hs : d = .S → k + 1 ≤ sy := hle.2
      have hle' : (d = .W → k ≤ (Dir.stepSq d (sx, sy)).1) ∧
          (d = .S → k ≤ (Dir.stepSq d (sx, sy)).2) := by
        refine ⟨fun hd => ?_, fun hd => ?_⟩
        · have := hw hd; subst hd; simp [Dir.stepSq]; omega
        · have := hs hd; subst hd; simp [Dir.stepSq]; omega
      obtain ⟨tr', hp', hm'⟩ := ih (Dir.stepSq d (sx, sy)).1 (Dir.stepSq d (sx, sy)).2 hle'
        fun i hi => by
          have hs' : stepDirN d i (Dir.stepSq d (sx, sy)).1 (Dir.stepSq d (sx, sy)).2 =
              stepDirN d (1 + i) sx sy := by cases d <;> simp [stepDirN, Dir.stepSq] <;> omega
          rw [hs']; exact h (1 + i) (by omega)
      refine ⟨[(sx, sy)] ++ tr', ?_, fun p hp => ?_⟩
      · have hP := wirePath_trans h1 hp'
        have hs' : stepDirN d k (Dir.stepSq d (sx, sy)).1 (Dir.stepSq d (sx, sy)).2 =
            stepDirN d (k + 1) sx sy := by cases d <;> simp [stepDirN, Dir.stepSq] <;> omega
        rw [hs', Nat.add_comm 1 k] at hP; exact hP
      · rcases List.mem_append.mp hp with hp0 | hp1
        · simp only [List.mem_singleton] at hp0; subst hp0
          cases d
          · exact ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
          · exact ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
          · have := hw rfl; exact ⟨rfl, by omega, Nat.le_refl _⟩
          · have := hs rfl; exact ⟨rfl, by omega, Nat.le_refl _⟩
        · have hm := hm' p hp1
          cases d <;> simp only [inWalkBox, Dir.stepSq] at hm ⊢
          · exact ⟨hm.1, by omega, by omega⟩
          · exact ⟨hm.1, by omega, by omega⟩
          · have := hw rfl; exact ⟨hm.1, by omega, by omega⟩
          · have := hs rfl; exact ⟨hm.1, by omega, by omega⟩

end PNP.Goldberg15WireGridCore

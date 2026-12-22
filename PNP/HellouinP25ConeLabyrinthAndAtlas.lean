/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HellouinP25PlaneWalkingCore
import PNP.HellouinP25SoficStrictnessCore
import PNP.HellouinP25SunnySideUpSeparationCore

/-!
# Cone Labyrinth Separation (`cl(X_cl) in Sigma_1 \ Pi_1`) and Master Atlas

This module completes the formalization of Benjamin Hellouin de Menibus and Pacome Perrotin,
*"Subshifts Defined by Nondeterministic and Alternating Plane-Walking Automata"*, STACS 2025,
LIPIcs Vol. 327, Article 48, pp. 48:1-48:15 (`doi:10.4230/LIPIcs.STACS.2025.48`).

## Contents

1. **Closed Cone Labyrinth Subshift (Section 4.3, Definition 19):**
   - Alphabet `Fin 3` (`0` interior, `1` entrance/exit, `2` wall `#`), four-neighbor local
     validity predicate `coneLocalOk`, and `ConeLocalSFT` forbidding the seven local patterns
     `010`, `11`, `#1#`, `0/#`, `#/0`, `1/#`, `#/1`.
   - Topological closure `X_cl_closed` (`cl(X_cl)`): every `#1` entrance admits either a finite
     `{NE, E, SE}` cone path through zeroes to a `1#` exit (`HasFiniteConeExit`) or an infinite
     `{NE, E, SE}` cone path through zeroes (`HasInfiniteConePath`).
   - Formal negative control `def19_unclosed_vs_closed_witness` exhibiting a limit configuration
     `xInfCone` in `X_cl_closed \ X_cl_unclosed` approximated on arbitrarily large Manhattan
     balls by configurations in `X_cl_unclosed`.
2. **Proposition 20 (`prop20_cl_xcl_in_sigma1`):**
   - Exact nine-state `Dir5` existential (`Sigma_1`) plane-walking automaton `fig4CorePWA`
     matching Figure 4 of STACS 2025 under `ConeLocalSFT`, combined with Lemma 15
     (`lemma15_local4_inter_sigma1`) to prove `InSigma1 X_cl_closed`.
3. **Proposition 21 (`prop21_cl_xcl_not_in_pi1`):**
   - Unified stay/crossing decomposition of an arbitrary rejecting walk on the invalid corridor
     `xn` of width `V + 4` using inward cutlines (`x <= 1`, `2 <= x <= V + 2`, `x >= V + 3`),
     uniformly handling all start and end regions without loss of generality.
   - Factorial common-multiple pumping (`C = natFact V`) of every center crossing, slope-separated
     left entrances, and interval-avoiding right exits constructing a valid `y` in `X_cl_closed`
     with a rejecting dead-end walk.
4. **Theorem 14, Master Atlas, and Executable Sanity Controls:**
   - First-level alternation hierarchy separation `theorem14_first_level_separation`
     (`Sigma_1` and `Pi_1` incomparable, `Delta_1 < Sigma_1`, `Delta_1 < Pi_1`, `Delta_1 < Alt`).
   - Master witness bundle `HellouinP25Atlas` / `hellouinP25Atlas` unifying Propositions 3, 6, 7,
     Lemma 10, Theorem 8, Lemma 15, Propositions 17, 18, 20, 21, Theorem 14, and all three formal
     negative controls, together with decidable `rfl` sanity checks.
-/

namespace PNP.HellouinP25ConeLabyrinthAndAtlas

open PNP.HellouinP25PlaneWalkingCore
open PNP.HellouinP25SoficStrictnessCore
open PNP.HellouinP25SunnySideUpSeparationCore

/-! ## Section 1: Closed Cone Labyrinth Subshift (Definition 19) -/

/-- Interior symbol `0` of the cone labyrinth alphabet `Fin 3`. -/
def symZero : Fin 3 := Fin.mk 0 (by omega)

/-- Entrance/exit symbol `1` of the cone labyrinth alphabet `Fin 3`. -/
def symOne : Fin 3 := Fin.mk 1 (by omega)

/-- Wall symbol `#` (encoded as `2`) of the cone labyrinth alphabet `Fin 3`. -/
def symHash : Fin 3 := Fin.mk 2 (by omega)

/-- Exhaustive three-way case split for `Fin 3`. -/
theorem fin3_cases (a : Fin 3) : a = symZero \/ a = symOne \/ a = symHash := by
  cases a with | mk v hv =>
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

/-- Four-neighbor local validity check forbidding the seven Definition 19 patterns:
horizontal `010`, `11`, `#1#`, and vertical `0/#`, `#/0`, `1/#`, `#/1`. -/
def coneLocalOk (c l r u : Fin 3) : Bool :=
  !(l == symZero && c == symOne && r == symZero) &&
  !(c == symOne && r == symOne) &&
  !(l == symHash && c == symOne && r == symHash) &&
  !(c == symHash && u == symZero) &&
  !(c == symZero && u == symHash) &&
  !(c == symHash && u == symOne) &&
  !(c == symOne && u == symHash)

/-- The four-neighbor SFT `ConeLocalSFT` enforcing `coneLocalOk` at every lattice position. -/
def ConeLocalSFT (x : Config2D (Fin 3)) : Prop :=
  forall p : Pos,
    coneLocalOk (x p) (x (posAdd p (-1, 0))) (x (posAdd p (1, 0))) (x (posAdd p (0, 1))) = true

/-- `ConeLocalSFT` is a four-neighbor SFT (`IsLocal4SFT2D`). -/
theorem coneLocalSFT_isLocal4 : IsLocal4SFT2D ConeLocalSFT :=
  Exists.intro coneLocalOk (fun _ => Iff.rfl)

/-- Helper: extracting vertical wall equivalence across one vertical step from `coneLocalOk`. -/
private theorem coneLocalOk_hash_up_iff {c l r u : Fin 3} (h : coneLocalOk c l r u = true) :
    c = symHash <-> u = symHash := by
  cases fin3_cases c with
  | inl hc0 =>
    subst hc0
    cases fin3_cases u with
    | inl hu0 => subst hu0; exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | inr hu12 =>
      cases hu12 with
      | inl hu1 => subst hu1; exact Iff.intro (fun h => by cases h) (fun h => by cases h)
      | inr hu2 => subst hu2; simp [coneLocalOk, symZero, symHash] at h
  | inr hc12 =>
    cases hc12 with
    | inl hc1 =>
      subst hc1
      cases fin3_cases u with
      | inl hu0 => subst hu0; exact Iff.intro (fun h => by cases h) (fun h => by cases h)
      | inr hu12 =>
        cases hu12 with
        | inl hu1 => subst hu1; exact Iff.intro (fun h => by cases h) (fun h => by cases h)
        | inr hu2 => subst hu2; simp [coneLocalOk, symOne, symHash] at h
    | inr hc2 =>
      subst hc2
      cases fin3_cases u with
      | inl hu0 => subst hu0; simp [coneLocalOk, symZero, symHash] at h
      | inr hu12 =>
        cases hu12 with
        | inl hu1 => subst hu1; simp [coneLocalOk, symOne, symHash] at h
        | inr hu2 => subst hu2; exact Iff.intro (fun _ => rfl) (fun _ => rfl)

/-- Helper: `coneLocalOk` accepts any `#` cell vertically adjacent to `#`. -/
private theorem coneLocalOk_hash_hash (l r : Fin 3) :
    coneLocalOk symHash l r symHash = true := by
  have h1 := fin3_cases l
  have h2 := fin3_cases r
  cases h1 with
  | inl hl =>
    subst hl
    cases h2 with
    | inl hr => subst hr; rfl
    | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
  | inr hl =>
    cases hl with
    | inl hl =>
      subst hl
      cases h2 with
      | inl hr => subst hr; rfl
      | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
    | inr hl =>
      subst hl
      cases h2 with
      | inl hr => subst hr; rfl
      | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl

/-- Helper: `coneLocalOk` accepts any `0` cell vertically adjacent to a non-wall cell. -/
private theorem coneLocalOk_zero_nonhash (l r u : Fin 3) (hu : Not (u = symHash)) :
    coneLocalOk symZero l r u = true := by
  have h1 := fin3_cases l
  have h2 := fin3_cases r
  cases fin3_cases u with
  | inl hu0 =>
    subst hu0
    cases h1 with
    | inl hl =>
      subst hl
      cases h2 with
      | inl hr => subst hr; rfl
      | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
    | inr hl =>
      cases hl with
      | inl hl =>
        subst hl
        cases h2 with
        | inl hr => subst hr; rfl
        | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
      | inr hl =>
        subst hl
        cases h2 with
        | inl hr => subst hr; rfl
        | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
  | inr hu12 =>
    cases hu12 with
    | inl hu1 =>
      subst hu1
      cases h1 with
      | inl hl =>
        subst hl
        cases h2 with
        | inl hr => subst hr; rfl
        | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
      | inr hl =>
        cases hl with
        | inl hl =>
          subst hl
          cases h2 with
          | inl hr => subst hr; rfl
          | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
        | inr hl =>
          subst hl
          cases h2 with
          | inl hr => subst hr; rfl
          | inr hr => cases hr with | inl hr => subst hr; rfl | inr hr => subst hr; rfl
    | inr hu2 => exact False.elim (hu hu2)

/-- Helper: `coneLocalOk` accepts any non-wall cell with `#` on the left, `0` on the right, and
non-wall above. -/
private theorem coneLocalOk_entrance_col (c u : Fin 3) (hc : Not (c = symHash))
    (hu : Not (u = symHash)) : coneLocalOk c symHash symZero u = true := by
  cases fin3_cases c with
  | inl hc0 => subst hc0; exact coneLocalOk_zero_nonhash symHash symZero u hu
  | inr hc12 =>
    cases hc12 with
    | inl hc1 =>
      subst hc1
      cases fin3_cases u with
      | inl hu0 => subst hu0; rfl
      | inr hu12 => cases hu12 with | inl hu1 => subst hu1; rfl | inr hu2 => exact False.elim (hu hu2)
    | inr hc2 => exact False.elim (hc hc2)

/-- Helper: `coneLocalOk` accepts any non-wall cell with `0` on the left, `#` on the right, and
non-wall above. -/
private theorem coneLocalOk_exit_col (c u : Fin 3) (hc : Not (c = symHash))
    (hu : Not (u = symHash)) : coneLocalOk c symZero symHash u = true := by
  cases fin3_cases c with
  | inl hc0 => subst hc0; exact coneLocalOk_zero_nonhash symZero symHash u hu
  | inr hc12 =>
    cases hc12 with
    | inl hc1 =>
      subst hc1
      cases fin3_cases u with
      | inl hu0 => subst hu0; rfl
      | inr hu12 => cases hu12 with | inl hu1 => subst hu1; rfl | inr hu2 => exact False.elim (hu hu2)
    | inr hc2 => exact False.elim (hc hc2)

/-- In `ConeLocalSFT`, every column is either entirely `#` or completely free of `#`. -/
theorem coneLocalSFT_col_hash_iff {x : Config2D (Fin 3)} (hx : ConeLocalSFT x)
    (i j1 j2 : Int) : x (i, j1) = symHash <-> x (i, j2) = symHash := by
  have hup : forall (k : Nat) (j : Int), x (i, j) = symHash <-> x (i, j + (k : Int)) = symHash := by
    intro k
    induction k with
    | zero => intro j; simp only [Int.ofNat_zero, Int.add_zero]
    | succ k ih =>
      intro j
      have h1 := ih j
      have hstep := coneLocalOk_hash_up_iff (hx (i, j + (k : Int)))
      have hpos : posAdd (i, j + (k : Int)) (0, 1) = (i, j + ((k + 1 : Nat) : Int)) := by
        apply Prod.ext <;> simp only [posAdd] <;> omega
      rw [hpos] at hstep
      exact Iff.trans h1 hstep
  by_cases hle : j1 <= j2
  . have hdiff : j1 + ((j2 - j1).toNat : Int) = j2 := by omega
    have h := hup (j2 - j1).toNat j1
    rw [hdiff] at h; exact h
  . have hdiff : j2 + ((j1 - j2).toNat : Int) = j1 := by omega
    have h := hup (j1 - j2).toNat j2
    rw [hdiff] at h; exact Iff.symm h

/-- In `ConeLocalSFT`, the cell immediately east of an entrance `#1` must carry symbol `0`. -/
theorem coneLocalSFT_entrance_right_zero {x : Config2D (Fin 3)} (hx : ConeLocalSFT x)
    {i j : Int} (hl : x (i - 1, j) = symHash) (hc : x (i, j) = symOne) :
    x (i + 1, j) = symZero := by
  have hok := hx (i, j)
  have hpL : posAdd (i, j) (-1, 0) = (i - 1, j) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  have hpR : posAdd (i, j) (1, 0) = (i + 1, j) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  rw [hpL, hpR, hl, hc] at hok
  cases fin3_cases (x (i + 1, j)) with
  | inl h0 => exact h0
  | inr h12 =>
    cases h12 with
    | inl h1 => rw [h1] at hok; simp [coneLocalOk, symOne, symHash] at hok
    | inr h2 => rw [h2] at hok; simp [coneLocalOk, symOne, symHash] at hok

/-- In `ConeLocalSFT`, any cell whose left, center, and right columns are non-wall carries `0`. -/
theorem coneLocalSFT_interior_zero {x : Config2D (Fin 3)} (hx : ConeLocalSFT x)
    {i j : Int} (hl : Not (x (i - 1, j) = symHash)) (hc : Not (x (i, j) = symHash))
    (hr : Not (x (i + 1, j) = symHash)) : x (i, j) = symZero := by
  cases fin3_cases (x (i, j)) with
  | inl h0 => exact h0
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      exfalso
      have hokC := hx (i, j)
      have hokL := hx (i - 1, j)
      have hpL : posAdd (i, j) (-1, 0) = (i - 1, j) := by
        apply Prod.ext <;> simp only [posAdd] <;> omega
      have hpR : posAdd (i, j) (1, 0) = (i + 1, j) := by
        apply Prod.ext <;> simp only [posAdd] <;> omega
      have hpLR : posAdd (i - 1, j) (1, 0) = (i, j) := by
        apply Prod.ext <;> simp only [posAdd] <;> omega
      rw [hpL, hpR, h1] at hokC
      rw [hpLR, h1] at hokL
      cases fin3_cases (x (i - 1, j)) with
      | inl hl0 =>
        cases fin3_cases (x (i + 1, j)) with
        | inl hr0 =>
          rw [hl0, hr0] at hokC; simp [coneLocalOk, symZero, symOne] at hokC
        | inr hr12 =>
          cases hr12 with
          | inl hr1 => rw [hr1] at hokC; simp [coneLocalOk, symOne] at hokC
          | inr hr2 => exact hr hr2
      | inr hl12 =>
        cases hl12 with
        | inl hl1 => rw [hl1] at hokL; simp [coneLocalOk, symOne] at hokL
        | inr hl2 => exact hl hl2
    | inr h2 => exact False.elim (hc h2)

/-- One forward step in the cone `{NE, E, SE}`: `x` increases by `1` and `y` changes by at most `1`. -/
def ConeStep (p q : Pos) : Prop :=
  q.1 = p.1 + 1 /\ (q.2 = p.2 - 1 \/ q.2 = p.2 \/ q.2 = p.2 + 1)

/-- Moving one integer coordinate one unit toward a target integer. -/
def stepToward (cur tgt : Int) : Int :=
  if cur < tgt then cur + 1 else if tgt < cur then cur - 1 else cur

/-- Iterating `stepToward` `t` times from `y0` toward `y1`. -/
def coneYPath (y0 y1 : Int) : Nat -> Int
  | 0 => y0
  | t + 1 => stepToward (coneYPath y0 y1 t) y1

/-- Each step of `coneYPath` changes `y` by `-1`, `0`, or `+1`. -/
theorem coneYPath_step (y0 y1 : Int) (t : Nat) :
    coneYPath y0 y1 (t + 1) = coneYPath y0 y1 t - 1 \/
    coneYPath y0 y1 (t + 1) = coneYPath y0 y1 t \/
    coneYPath y0 y1 (t + 1) = coneYPath y0 y1 t + 1 := by
  dsimp only [coneYPath, stepToward]
  by_cases h1 : coneYPath y0 y1 t < y1
  . simp [h1]
  . by_cases h2 : y1 < coneYPath y0 y1 t
    . simp [h1, h2]
    . simp [h1, h2]

/-- After `t` steps, the remaining distance from `coneYPath y0 y1 t` to `y1` is `(y1 - y0).natAbs - t`. -/
theorem coneYPath_dist (y0 y1 : Int) (t : Nat) :
    (y1 - coneYPath y0 y1 t).natAbs = (y1 - y0).natAbs - t := by
  induction t with
  | zero => simp [coneYPath]
  | succ t ih =>
    dsimp only [coneYPath, stepToward]
    by_cases h1 : coneYPath y0 y1 t < y1
    . simp only [h1, ite_true]; omega
    . simp only [h1, ite_false]
      by_cases h2 : y1 < coneYPath y0 y1 t
      . simp only [h2, ite_true]; omega
      . simp only [h2, ite_false]; omega

/-- For any `t >= (y1 - y0).natAbs`, `coneYPath y0 y1 t = y1`. -/
theorem coneYPath_eq_of_ge (y0 y1 : Int) (t : Nat) (h : (y1 - y0).natAbs <= t) :
    coneYPath y0 y1 t = y1 := by
  have hd := coneYPath_dist y0 y1 t
  omega

/-- Along any `ConeStep` path starting at `p`, step `t` has x-coordinate `p.1 + t` and
vertical displacement at most `t`. -/
theorem coneStep_path_bounds (path : Nat -> Pos) (p : Pos) (L : Nat)
    (h0 : path 0 = p) (hstep : forall t, t < L -> ConeStep (path t) (path (t + 1))) :
    forall t, t <= L -> (path t).1 = p.1 + (t : Int) /\ ((path t).2 - p.2).natAbs <= t := by
  intro t
  induction t with
  | zero =>
    intro _; rw [h0]; exact And.intro (by omega) (by omega)
  | succ t ih =>
    intro hle
    have hprev := ih (by omega)
    have hs := hstep t (by omega)
    refine And.intro (by have := hprev.1; have := hs.1; omega) ?_
    have hy := hs.2
    have hprevy := hprev.2
    cases hy with
    | inl h1 => omega
    | inr h23 => cases h23 with | inl h2 => omega | inr h3 => omega

/-- Existence of a finite `{NE, E, SE}` cone path from entrance `p` through zeroes to an exit `1#`. -/
def HasFiniteConeExit (x : Config2D (Fin 3)) (p : Pos) : Prop :=
  exists (L : Nat) (path : Nat -> Pos),
    1 <= L /\ path 0 = p /\
    (forall t, t < L -> ConeStep (path t) (path (t + 1))) /\
    (forall t, 1 <= t -> t < L -> x (path t) = symZero) /\
    x (path L) = symOne /\ x (posAdd (path L) (1, 0)) = symHash

/-- Existence of an infinite `{NE, E, SE}` cone path from entrance `p` through zeroes. -/
def HasInfiniteConePath (x : Config2D (Fin 3)) (p : Pos) : Prop :=
  exists path : Nat -> Pos,
    path 0 = p /\
    (forall t, ConeStep (path t) (path (t + 1))) /\
    (forall t, 1 <= t -> x (path t) = symZero)

/-- Literal unclosed Definition 19 cone labyrinth `X_cl` requiring a finite exit from every `#1`. -/
def X_cl_unclosed (x : Config2D (Fin 3)) : Prop :=
  ConeLocalSFT x /\
  forall p : Pos, x (posAdd p (-1, 0)) = symHash -> x p = symOne -> HasFiniteConeExit x p

/-- Closed cone labyrinth subshift `cl(X_cl)`: every `#1` admits either a finite cone exit
or an infinite zero cone path. -/
def X_cl_closed (x : Config2D (Fin 3)) : Prop :=
  ConeLocalSFT x /\
  forall p : Pos, x (posAdd p (-1, 0)) = symHash -> x p = symOne ->
    HasFiniteConeExit x p \/ HasInfiniteConePath x p

/-- Limit configuration `xInfCone`: wall `#` on `x < 0`, single entrance `1` at `(0, 0)`,
and zeroes everywhere else on `x >= 0`. -/
def xInfCone (p : Pos) : Fin 3 :=
  if p.1 < 0 then symHash else if p = (0, 0) then symOne else symZero

/-- Parametric corridor configuration of width `W`: wall `#` outside `[0, W]`, entrances on
column `0` matching `isEnt`, exits on column `W` matching `isExit`, and zeroes elsewhere. -/
def corridorCfg (W : Nat) (isEnt isExit : Int -> Bool) (p : Pos) : Fin 3 :=
  if p.1 < 0 \/ (W : Int) < p.1 then symHash
  else if p.1 = 0 /\ isEnt p.2 = true then symOne
  else if p.1 = (W : Int) /\ isExit p.2 = true then symOne
  else symZero

/-- Every corridor configuration with width `W >= 2` satisfies `ConeLocalSFT`. -/
theorem corridorCfg_coneLocalSFT (W : Nat) (hW : 2 <= W) (isEnt isExit : Int -> Bool) :
    ConeLocalSFT (corridorCfg W isEnt isExit) := by
  intro p
  cases p with | mk px py =>
  have hL : posAdd (px, py) (-1, 0) = (px - 1, py) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  have hR : posAdd (px, py) (1, 0) = (px + 1, py) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  have hU : posAdd (px, py) (0, 1) = (px, py + 1) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  rw [hL, hR, hU]
  unfold corridorCfg
  dsimp only
  by_cases hout : px < 0 \/ (W : Int) < px
  . simp only [hout, ite_true]
    exact coneLocalOk_hash_hash _ _
  . simp only [hout, ite_false]
    by_cases hp0 : px = 0
    . subst hp0
      have hlout : (-1 : Int) < 0 \/ (W : Int) < -1 := Or.inl (by omega)
      have hrout : Not ((1 : Int) < 0 \/ (W : Int) < 1) := by omega
      have hr0 : Not ((1 : Int) = 0 /\ isEnt py = true) := by omega
      have hrW : Not ((1 : Int) = (W : Int) /\ isExit py = true) := by omega
      have hcW : Not ((0 : Int) = (W : Int) /\ isExit py = true) := by omega
      have huW : Not ((0 : Int) = (W : Int) /\ isExit (py + 1) = true) := by omega
      have hlm : (0 : Int) - 1 = -1 := by omega
      have hrp : (0 : Int) + 1 = 1 := by omega
      rw [hlm, hrp]
      simp only [hlout, hrout, hr0, hrW, hcW, huW, ite_true, ite_false]
      apply coneLocalOk_entrance_col
      . by_cases h : isEnt py = true
        . simp only [h, and_self, ite_true]; intro hc; cases hc
        . simp only [h]; intro hc; cases hc
      . by_cases h : isEnt (py + 1) = true
        . simp only [h, and_self, ite_true]; intro hc; cases hc
        . simp only [h]; intro hc; cases hc
    . by_cases hpW : px = (W : Int)
      . subst hpW
        have hlout : Not (((W : Int) - 1) < 0 \/ (W : Int) < ((W : Int) - 1)) := by omega
        have hl0 : Not (((W : Int) - 1) = 0 /\ isEnt py = true) := by omega
        have hlW : Not (((W : Int) - 1) = (W : Int) /\ isExit py = true) := by omega
        have hrout : ((W : Int) + 1) < 0 \/ (W : Int) < ((W : Int) + 1) := Or.inr (by omega)
        have hc0 : Not ((W : Int) = 0 /\ isEnt py = true) := by omega
        have hu0 : Not ((W : Int) = 0 /\ isEnt (py + 1) = true) := by omega
        simp only [hlout, hl0, hlW, hrout, hc0, hu0, ite_true, ite_false]
        apply coneLocalOk_exit_col
        . by_cases h : isExit py = true
          . simp only [h, and_self, ite_true]; intro hc; cases hc
          . simp only [h]; intro hc; cases hc
        . by_cases h : isExit (py + 1) = true
          . simp only [h, and_self, ite_true]; intro hc; cases hc
          . simp only [h]; intro hc; cases hc
      . have hc0 : Not (px = 0 /\ isEnt py = true) := fun h => hp0 h.1
        have hcW : Not (px = (W : Int) /\ isExit py = true) := fun h => hpW h.1
        have hu0 : Not (px = 0 /\ isEnt (py + 1) = true) := fun h => hp0 h.1
        have huW : Not (px = (W : Int) /\ isExit (py + 1) = true) := fun h => hpW h.1
        simp only [hc0, hcW, hu0, huW, ite_false]
        exact coneLocalOk_zero_nonhash _ _ symZero (by intro h; cases h)

/-- Sufficient condition for a corridor configuration of width `W >= 2` to belong to
`X_cl_unclosed` (and hence `X_cl_closed`): every entrance `y0` has an exit `y1` within `W`. -/
theorem corridorCfg_in_unclosed (W : Nat) (hW : 2 <= W) (isEnt isExit : Int -> Bool)
    (hmatch : forall y0 : Int, isEnt y0 = true ->
      exists y1 : Int, isExit y1 = true /\ (y1 - y0).natAbs <= W) :
    X_cl_unclosed (corridorCfg W isEnt isExit) := by
  refine And.intro (corridorCfg_coneLocalSFT W hW isEnt isExit) ?_
  intro p hhash h1
  cases p with | mk px py =>
  have hpx0 : px = 0 /\ isEnt py = true := by
    have hL : posAdd (px, py) (-1, 0) = (px - 1, py) := by
      apply Prod.ext <;> simp only [posAdd] <;> omega
    rw [hL] at hhash
    unfold corridorCfg at h1 hhash
    dsimp only at h1 hhash
    by_cases hout : px < 0 \/ (W : Int) < px
    . simp only [hout, ite_true] at h1; cases h1
    . simp only [hout, ite_false] at h1
      by_cases he : px = 0 /\ isEnt py = true
      . exact he
      . simp only [he, ite_false] at h1
        by_cases hx : px = (W : Int) /\ isExit py = true
        . have hprev : Not (px - 1 < 0 \/ (W : Int) < px - 1) := by omega
          simp only [hprev, ite_false] at hhash
          have hp0 : Not (px - 1 = 0 /\ isEnt py = true) := by omega
          have hpW : Not (px - 1 = (W : Int) /\ isExit py = true) := by omega
          simp only [hp0, hpW, ite_false] at hhash; cases hhash
        . simp only [hx, ite_false] at h1; cases h1
  cases hmatch py hpx0.2 with | intro y1 hy1 =>
  let path : Nat -> Pos := fun t => ((t : Int), coneYPath py y1 t)
  refine Exists.intro W (Exists.intro path
    (And.intro (by omega) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . dsimp only [path]; rw [hpx0.1]; simp [coneYPath]
  . intro t _; refine And.intro (by dsimp only [path]; omega) (coneYPath_step py y1 t)
  . intro t ht1 htW
    dsimp only [path, corridorCfg]
    have h1n : Not ((t : Int) < 0 \/ (W : Int) < (t : Int)) := by omega
    have h2n : Not ((t : Int) = 0 /\ isEnt (coneYPath py y1 t) = true) := by omega
    have h3n : Not ((t : Int) = (W : Int) /\ isExit (coneYPath py y1 t) = true) := by omega
    simp only [h1n, h2n, h3n, ite_false]
  . dsimp only [path, corridorCfg]
    rw [coneYPath_eq_of_ge py y1 W hy1.2]
    have h1n : Not ((W : Int) < 0 \/ (W : Int) < (W : Int)) := by omega
    have h2n : Not ((W : Int) = 0 /\ isEnt y1 = true) := by omega
    simp only [h1n, h2n, hy1.1, and_self, ite_false, ite_true]
  . dsimp only [path, corridorCfg, posAdd]
    have hout : (W : Int) + 1 < 0 \/ (W : Int) < (W : Int) + 1 := Or.inr (by omega)
    simp only [hout, ite_true]

/-- Every configuration in `X_cl_unclosed` also belongs to `X_cl_closed`. -/
theorem xcl_unclosed_sub_closed {x : Config2D (Fin 3)} (h : X_cl_unclosed x) : X_cl_closed x :=
  And.intro h.1 (fun p hh h1 => Or.inl (h.2 p hh h1))

/-- Formal negative control for Definition 19: `xInfCone` belongs to `X_cl_closed`, does not
belong to the unclosed `X_cl_unclosed`, and is a topological limit point of `X_cl_unclosed`. -/
theorem def19_unclosed_vs_closed_witness :
    X_cl_closed xInfCone /\ Not (X_cl_unclosed xInfCone) /\
    (forall n : Nat, exists y : Config2D (Fin 3),
      X_cl_unclosed y /\ forall p : Pos, norm1 p <= n -> y p = xInfCone p) := by
  have hloc : ConeLocalSFT xInfCone := by
    intro p
    cases p with | mk px py =>
    have hL : posAdd (px, py) (-1, 0) = (px - 1, py) := by
      apply Prod.ext <;> simp only [posAdd] <;> omega
    have hR : posAdd (px, py) (1, 0) = (px + 1, py) := by
      apply Prod.ext <;> simp only [posAdd] <;> omega
    have hU : posAdd (px, py) (0, 1) = (px, py + 1) := by
      apply Prod.ext <;> simp only [posAdd] <;> omega
    rw [hL, hR, hU]; unfold xInfCone; dsimp only
    by_cases hneg : px < 0
    . simp only [hneg, ite_true]
      exact coneLocalOk_hash_hash _ _
    . simp only [hneg, ite_false]
      by_cases h00 : (px, py) = (0, 0)
      . rw [Prod.mk.injEq] at h00
        have hx0 := h00.1; have hy0 := h00.2; subst hx0; subst hy0
        have hl : (0 : Int) - 1 < 0 := by omega
        have hr1 : Not ((0 : Int) + 1 < 0) := by omega
        have hr2 : Not (((0 : Int) + 1, (0 : Int)) = (0, 0)) := by
          intro h; rw [Prod.mk.injEq] at h; omega
        have hu2 : Not (((0 : Int), (0 : Int) + 1) = (0, 0)) := by
          intro h; rw [Prod.mk.injEq] at h; omega
        simp only [hl, hr1, hr2, hu2, ite_true, ite_false]; rfl
      . simp only [h00, ite_false]
        apply coneLocalOk_zero_nonhash
        by_cases hu : (px, py + 1) = (0, 0)
        . simp only [hu, ite_true]; intro hc; cases hc
        . simp only [hu, ite_false]; intro hc; cases hc
  refine And.intro (And.intro hloc ?_) (And.intro ?_ ?_)
  . intro p _ h1
    have hp0 : p = (0, 0) := by
      unfold xInfCone at h1
      by_cases hneg : p.1 < 0
      . simp only [hneg, ite_true] at h1; cases h1
      . simp only [hneg, ite_false] at h1
        by_cases hz : p = (0, 0)
        . exact hz
        . simp only [hz, ite_false] at h1; cases h1
    subst hp0
    right
    refine Exists.intro (fun t => ((t : Int), 0)) (And.intro rfl (And.intro ?_ ?_))
    . intro t; exact And.intro (by dsimp only; omega) (Or.inr (Or.inl rfl))
    . intro t ht; unfold xInfCone; dsimp only
      have h1n : Not ((t : Int) < 0) := by omega
      have h2n : Not (((t : Int), (0 : Int)) = (0, 0)) := by
        intro h; rw [Prod.mk.injEq] at h; omega
      simp only [h1n, h2n, ite_false]
  . intro hun
    have hfin := hun.2 (0, 0) (by unfold xInfCone; simp [posAdd]) (by unfold xInfCone; simp)
    cases hfin with | intro L hL => cases hL with | intro path hpath =>
    have hbd := coneStep_path_bounds path (0, 0) L hpath.2.1 hpath.2.2.1 L (Nat.le_refl L)
    have hhash := hpath.2.2.2.2.2
    unfold xInfCone at hhash
    have hge : Not ((posAdd (path L) (1, 0)).1 < 0) := by
      simp only [posAdd]; have := hbd.1; have := hpath.1; omega
    simp only [hge, ite_false] at hhash
    by_cases hz : posAdd (path L) (1, 0) = (0, 0)
    . simp only [hz, ite_true] at hhash; cases hhash
    . simp only [hz, ite_false] at hhash; cases hhash
  . intro n
    let y : Config2D (Fin 3) :=
      corridorCfg (n + 2) (fun j => decide (j = 0)) (fun j => decide (j = 0))
    refine Exists.intro y (And.intro ?_ ?_)
    . apply corridorCfg_in_unclosed (n + 2) (by omega)
      intro y0 hy0
      have hy0' : y0 = 0 := of_decide_eq_true hy0
      subst hy0'
      exact Exists.intro 0 (And.intro rfl (by omega))
    . intro p hp
      cases p with | mk px py =>
      dsimp only [norm1] at hp
      dsimp only [y, corridorCfg, xInfCone]
      by_cases hneg : px < 0
      . simp only [hneg, true_or, ite_true]
      . have hnotgt : Not (((n + 2 : Nat) : Int) < px) := by omega
        have hneW : Not (px = ((n + 2 : Nat) : Int) /\ decide (py = 0) = true) := by omega
        simp only [hneg, hnotgt, or_self, hneW, ite_false]
        by_cases h00 : (px, py) = (0, 0)
        . rw [Prod.mk.injEq] at h00
          have hx0 := h00.1; have hy0 := h00.2; subst hx0; subst hy0
          simp only [decide_true, and_self, ite_true]
        . have hne0 : Not (px = 0 /\ decide (py = 0) = true) := by
            intro h; apply h00; exact Prod.ext h.1 (of_decide_eq_true h.2)
          simp only [h00, hne0, ite_false]

/-! ## Section 2: Exact Nine-State Figure 4 `Sigma_1` PWA and Proposition 20 -/

/-- Nine states of the exact Figure 4 existential (`Sigma_1`) plane-walking automaton for
`X_cl_closed` under `ConeLocalSFT`. -/
inductive Fig4State where
  -- Initial state for symbol `0` (accepting stay self-loop).
  | init0
  -- Initial state for symbol `1` (accepting stay self-loop).
  | init1
  -- Initial state for wall `#` (steps east to distinguish `# #`, `# 0`, and entrance `# 1`).
  | initHash
  -- Accepting stay self-loop state for wall `#`.
  | accHash
  -- Accepting stay self-loop state for symbol `0`.
  | accZero
  -- Entrance state for `1` reached from `#`, stepping east into the `0`-interior.
  | ent1
  -- Main existential cone-walking state on symbol `0`.
  | walk0
  -- Intermediate vertical-choice state on symbol `0`, stepping east to `walk0` or `top1`.
  | top0
  -- Accepting stay self-loop exit state on symbol `1`.
  | top1
  deriving DecidableEq, Repr

/-- Finite bijection encoding `Fig4State` into `Fin 9`. -/
def fig4StateBij : FinBij Fig4State where
  card := 9
  toFin := fun s => match s with
    | Fig4State.init0    => Fin.mk 0 (by omega)
    | Fig4State.init1    => Fin.mk 1 (by omega)
    | Fig4State.initHash => Fin.mk 2 (by omega)
    | Fig4State.accHash  => Fin.mk 3 (by omega)
    | Fig4State.accZero  => Fin.mk 4 (by omega)
    | Fig4State.ent1     => Fin.mk 5 (by omega)
    | Fig4State.walk0    => Fin.mk 6 (by omega)
    | Fig4State.top0     => Fin.mk 7 (by omega)
    | Fig4State.top1     => Fin.mk 8 (by omega)
  ofFin := fun i => match i.1 with
    | 0 => Fig4State.init0
    | 1 => Fig4State.init1
    | 2 => Fig4State.initHash
    | 3 => Fig4State.accHash
    | 4 => Fig4State.accZero
    | 5 => Fig4State.ent1
    | 6 => Fig4State.walk0
    | 7 => Fig4State.top0
    | _ => Fig4State.top1
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun i => by
    cases i with | mk v hv =>
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl

/-- Symbol label of each `Fig4State`. -/
def fig4Label : Fig4State -> Fin 3
  | Fig4State.init0    => symZero
  | Fig4State.init1    => symOne
  | Fig4State.initHash => symHash
  | Fig4State.accHash  => symHash
  | Fig4State.accZero  => symZero
  | Fig4State.ent1     => symOne
  | Fig4State.walk0    => symZero
  | Fig4State.top0     => symZero
  | Fig4State.top1     => symOne

/-- Initial `Fig4State` for each symbol of `Fin 3`. -/
def fig4Init (a : Fin 3) : Fig4State :=
  match a.1 with
  | 0 => Fig4State.init0
  | 1 => Fig4State.init1
  | _ => Fig4State.initHash

/-- Label consistency for `fig4Init`. -/
theorem fig4Init_label (a : Fin 3) : fig4Label (fig4Init a) = a := by
  cases a with | mk v hv =>
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- Transition table of the nine-state Figure 4 existential automaton. -/
def fig4CoreEdge (u v : Fig4State) (d : Dir5) : Bool :=
  match u, v, d with
  | Fig4State.init0,    Fig4State.init0,   Dir5.stay  => true
  | Fig4State.init1,    Fig4State.init1,   Dir5.stay  => true
  | Fig4State.initHash, Fig4State.accHash, Dir5.right => true
  | Fig4State.initHash, Fig4State.accZero, Dir5.right => true
  | Fig4State.initHash, Fig4State.ent1,    Dir5.right => true
  | Fig4State.accHash,  Fig4State.accHash, Dir5.stay  => true
  | Fig4State.accZero,  Fig4State.accZero, Dir5.stay  => true
  | Fig4State.ent1,     Fig4State.walk0,   Dir5.right => true
  | Fig4State.walk0,    Fig4State.top0,    Dir5.up    => true
  | Fig4State.walk0,    Fig4State.top0,    Dir5.stay  => true
  | Fig4State.walk0,    Fig4State.top0,    Dir5.down  => true
  | Fig4State.walk0,    Fig4State.top1,    Dir5.up    => true
  | Fig4State.walk0,    Fig4State.top1,    Dir5.down  => true
  | Fig4State.top0,     Fig4State.walk0,   Dir5.right => true
  | Fig4State.top0,     Fig4State.top1,    Dir5.right => true
  | Fig4State.top1,     Fig4State.top1,    Dir5.stay  => true
  | _, _, _ => false

/-- Nine-state `Dir5` existential (`Sigma_1`) plane-walking automaton implementing Figure 4. -/
def fig4CorePWA : AltPWA (Fin 3) :=
  AltPWA.ofFinBij fig4StateBij fig4Label (fun _ => Quant.ex) fig4Init fig4Init_label fig4CoreEdge

/-- `fig4CorePWA` is a `Sigma_1` (purely existential) plane-walking automaton. -/
theorem fig4CorePWA_isSigma1 : IsSigma1PWA fig4CorePWA := fun _ => rfl

/-- Helper: any state with a `stay` self-loop in `fig4CorePWA` accepts whenever its label matches. -/
private theorem fig4_accept_stay {x : Config2D (Fin 3)} {p : Pos} {s : Fig4State}
    (hloop : fig4CoreEdge s s Dir5.stay = true) (hlab : fig4Label s = x p) :
    AcceptFrom fig4CorePWA x p (fig4StateBij.toFin s) := by
  let S : Pos -> Fin fig4CorePWA.numStates -> Prop :=
    fun q u => q = p /\ u = fig4StateBij.toFin s
  apply acceptFrom_coind S _ (And.intro rfl rfl)
  intro q u hu
  rw [hu.1, hu.2]
  dsimp only [fig4CorePWA, AltPWA.ofFinBij]
  rw [fig4StateBij.left_inv]
  refine And.intro hlab (Exists.intro (fig4StateBij.toFin s) (Exists.intro Dir5.stay (And.intro ?_ ?_)))
  . rw [fig4StateBij.left_inv]; exact hloop
  . dsimp only [Dir5.vec]; rw [posAdd_zero]; exact And.intro rfl rfl

/-- Helper: recover `Fin fig4CorePWA.numStates` equality from `fig4StateBij.ofFin`. -/
private theorem fig4_eq_toFin {i : Fin fig4CorePWA.numStates} {s : Fig4State}
    (h : fig4StateBij.ofFin i = s) : i = fig4StateBij.toFin s :=
  Eq.trans (fig4StateBij.right_inv i).symm (congrArg fig4StateBij.toFin h)

/-- Helper: one existential transition step in `fig4CorePWA`. -/
private theorem fig4_accept_step {x : Config2D (Fin 3)} {p : Pos} (s s' : Fig4State) (d : Dir5)
    (hlab : fig4Label s = x p) (hedge : fig4CoreEdge s s' d = true)
    (hnext : AcceptFrom fig4CorePWA x (posAdd p d.vec) (fig4StateBij.toFin s')) :
    AcceptFrom fig4CorePWA x p (fig4StateBij.toFin s) := by
  apply (acceptFrom_iff fig4CorePWA x p (fig4StateBij.toFin s)).mpr
  dsimp only [fig4CorePWA, AltPWA.ofFinBij]
  rw [fig4StateBij.left_inv]
  refine And.intro hlab (Exists.intro (fig4StateBij.toFin s') (Exists.intro d (And.intro ?_ hnext)))
  rw [fig4StateBij.left_inv]; exact hedge

/-- Helper: inductive cone reachability in `fig4CorePWA` from `walk0` to an exit column
at horizontal offset `rem`. -/
private theorem fig4_walk0_to_exit {x : Config2D (Fin 3)} (hx : ConeLocalSFT x) (y1 : Int) :
    forall (rem : Nat) (xc yc : Int),
      x (xc, yc) = symZero ->
      (forall (k : Nat) (j : Int), k < rem -> x (xc + (k : Int), j) = symZero) ->
      (y1 - yc).natAbs <= rem + 1 ->
      x (xc + (rem : Int), y1) = symOne ->
      AcceptFrom fig4CorePWA x (xc, yc) (fig4StateBij.toFin Fig4State.walk0) := by
  intro rem
  induction rem with
  | zero =>
    intro xc yc h0 _ hdist hexit
    simp only [Int.ofNat_zero, Int.add_zero] at hexit
    have hne : Not (y1 = yc) := by intro h; rw [h, h0] at hexit; cases hexit
    have hcases : y1 = yc + 1 \/ y1 = yc - 1 := by omega
    cases hcases with
    | inl hup =>
      apply fig4_accept_step Fig4State.walk0 Fig4State.top1 Dir5.up h0.symm rfl
      have hp : posAdd (xc, yc) Dir5.up.vec = (xc, y1) := by
        apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
      rw [hp]; exact fig4_accept_stay rfl hexit.symm
    | inr hdn =>
      apply fig4_accept_step Fig4State.walk0 Fig4State.top1 Dir5.down h0.symm rfl
      have hp : posAdd (xc, yc) Dir5.down.vec = (xc, y1) := by
        apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
      rw [hp]; exact fig4_accept_stay rfl hexit.symm
  | succ r ih =>
    intro xc yc h0 hcols hdist hexit
    let d : Dir5 := if yc < y1 then Dir5.up else if y1 < yc then Dir5.down else Dir5.stay
    let y' : Int := stepToward yc y1
    have hp_d : posAdd (xc, yc) d.vec = (xc, y') := by
      dsimp only [d, y', stepToward]
      by_cases h1 : yc < y1
      . simp only [h1, ite_true]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
      . simp only [h1, ite_false]
        by_cases h2 : y1 < yc
        . simp only [h2, ite_true]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
        . simp only [h2, ite_false]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
    have hed : fig4CoreEdge Fig4State.walk0 Fig4State.top0 d = true := by
      dsimp only [d]
      by_cases h1 : yc < y1
      . simp only [h1, ite_true]; rfl
      . simp only [h1, ite_false]
        by_cases h2 : y1 < yc
        . simp only [h2, ite_true]; rfl
        . simp only [h2, ite_false]; rfl
    have hy'_zero : x (xc, y') = symZero := by
      have hc := hcols 0 y' (Nat.zero_lt_succ r)
      simp only [Int.ofNat_zero, Int.add_zero] at hc; exact hc
    have hdist' : (y1 - y').natAbs <= r + 1 := by
      dsimp only [y', stepToward]
      by_cases h1 : yc < y1
      . simp only [h1, ite_true]; omega
      . simp only [h1, ite_false]
        by_cases h2 : y1 < yc
        . simp only [h2, ite_true]; omega
        . simp only [h2, ite_false]; omega
    apply fig4_accept_step Fig4State.walk0 Fig4State.top0 d h0.symm hed
    rw [hp_d]
    have hpR : posAdd (xc, y') Dir5.right.vec = (xc + 1, y') := by
      apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
    cases fin3_cases (x (xc + 1, y')) with
    | inl hn0 =>
      apply fig4_accept_step Fig4State.top0 Fig4State.walk0 Dir5.right hy'_zero.symm rfl
      rw [hpR]
      apply ih (xc + 1) y' hn0
      . intro k j hk
        have hidx : xc + 1 + (k : Int) = xc + ((k + 1 : Nat) : Int) := by omega
        rw [hidx]; exact hcols (k + 1) j (by omega)
      . exact hdist'
      . have hidx : xc + 1 + (r : Int) = xc + ((r + 1 : Nat) : Int) := by omega
        rw [hidx]; exact hexit
    | inr hn12 =>
      cases hn12 with
      | inl hn1 =>
        apply fig4_accept_step Fig4State.top0 Fig4State.top1 Dir5.right hy'_zero.symm rfl
        rw [hpR]; exact fig4_accept_stay rfl hn1.symm
      | inr hn2 =>
        exfalso
        cases r with
        | zero =>
          have hsh : xc + ((0 + 1 : Nat) : Int) = xc + 1 := by omega
          rw [hsh] at hexit
          have hcol := (coneLocalSFT_col_hash_iff hx (xc + 1) y' y1).mp hn2
          rw [hexit] at hcol; cases hcol
        | succ r' =>
          have hc := hcols 1 y' (by omega)
          have hsh : xc + ((1 : Nat) : Int) = xc + 1 := by omega
          rw [hsh] at hc; rw [hn2] at hc; cases hc

/-- Helper: under `ConeLocalSFT`, `fig4CorePWA` accepts every configuration in `X_cl_closed`. -/
private theorem fig4CorePWA_accepts_of_closed {x : Config2D (Fin 3)} (hx : X_cl_closed x) :
    Accepts fig4CorePWA x := by
  intro p
  cases p with | mk px py =>
  cases fin3_cases (x (px, py)) with
  | inl h0 =>
    have hinit : fig4CorePWA.init (x (px, py)) = fig4StateBij.toFin Fig4State.init0 := by
      rw [h0]; rfl
    rw [hinit]; exact fig4_accept_stay rfl h0.symm
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      have hinit : fig4CorePWA.init (x (px, py)) = fig4StateBij.toFin Fig4State.init1 := by
        rw [h1]; rfl
      rw [hinit]; exact fig4_accept_stay rfl h1.symm
    | inr h2 =>
      have hinit : fig4CorePWA.init (x (px, py)) = fig4StateBij.toFin Fig4State.initHash := by
        rw [h2]; rfl
      rw [hinit]
      have hpR : posAdd (px, py) Dir5.right.vec = (px + 1, py) := by
        apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
      cases fin3_cases (x (px + 1, py)) with
      | inl hr0 =>
        apply fig4_accept_step Fig4State.initHash Fig4State.accZero Dir5.right h2.symm rfl
        rw [hpR]; exact fig4_accept_stay rfl hr0.symm
      | inr hr12 =>
        cases hr12 with
        | inl hr1 =>
          have hprev : posAdd (px + 1, py) (-1, 0) = (px, py) := by
            apply Prod.ext <;> simp only [posAdd] <;> omega
          have hent_ok := hx.2 (px + 1, py) (by rw [hprev]; exact h2) hr1
          have hright0 : x (px + 2, py) = symZero := by
            have h1 := coneLocalSFT_entrance_right_zero hx.1 (i := px + 1) (j := py)
              (by
                have hpx : px + 1 - 1 = px := by omega
                rw [hpx]; exact h2) hr1
            have h2' : px + 1 + 1 = px + 2 := by omega
            rw [h2'] at h1; exact h1
          apply fig4_accept_step Fig4State.initHash Fig4State.ent1 Dir5.right h2.symm rfl
          rw [hpR]
          apply fig4_accept_step Fig4State.ent1 Fig4State.walk0 Dir5.right hr1.symm rfl
          have hpR2 : posAdd (px + 1, py) Dir5.right.vec = (px + 2, py) := by
            apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
          rw [hpR2]
          cases hent_ok with
          | inl hfin =>
            cases hfin with | intro L hL => cases hL with | intro path hpath =>
            have hbd := coneStep_path_bounds path (px + 1, py) L hpath.2.1 hpath.2.2.1
            have hnoHash : forall (k : Nat) (j : Int), k <= L ->
                Not (x (px + 1 + (k : Int), j) = symHash) := by
              intro k j hk hcol
              have hkh := (coneLocalSFT_col_hash_iff hx.1 (px + 1 + (k : Int)) j (path k).2).mp hcol
              have hpxk : (path k).1 = px + 1 + (k : Int) := (hbd k hk).1
              have hp_eq : (px + 1 + (k : Int), (path k).2) = path k := Prod.ext hpxk.symm rfl
              rw [hp_eq] at hkh
              by_cases hk0 : k = 0
              . subst hk0; rw [hpath.2.1, hr1] at hkh; cases hkh
              . by_cases hkL : k = L
                . subst hkL; rw [hpath.2.2.2.2.1] at hkh; cases hkh
                . rw [hpath.2.2.2.1 k (by omega) (by omega)] at hkh; cases hkh
            have hcols : forall (k : Nat) (j : Int), k < L - 1 ->
                x (px + 2 + (k : Int), j) = symZero := by
              intro k j hk
              apply coneLocalSFT_interior_zero hx.1
              . have hidx : px + 2 + (k : Int) - 1 = px + 1 + (k : Int) := by omega
                rw [hidx]; exact hnoHash k j (by omega)
              . have hidx : px + 2 + (k : Int) = px + 1 + ((k + 1 : Nat) : Int) := by omega
                rw [hidx]; exact hnoHash (k + 1) j (by omega)
              . have hidx : px + 2 + (k : Int) + 1 = px + 1 + ((k + 2 : Nat) : Int) := by omega
                rw [hidx]; exact hnoHash (k + 2) j (by omega)
            have hbdL := hbd L (Nat.le_refl L)
            have hexit : x (px + 2 + ((L - 1 : Nat) : Int), (path L).2) = symOne := by
              have hidx : (px + 2 + ((L - 1 : Nat) : Int), (path L).2) = path L := by
                apply Prod.ext
                . have := hbdL.1; have := hpath.1; omega
                . rfl
              rw [hidx]; exact hpath.2.2.2.2.1
            exact fig4_walk0_to_exit hx.1 (path L).2 (L - 1) (px + 2) py hright0 hcols
              (by have := hbdL.2; have := hpath.1; omega) hexit
          | inr hinf =>
            cases hinf with | intro path hpath =>
            have hnoHash : forall (k : Nat) (j : Int),
                Not (x (px + 1 + (k : Int), j) = symHash) := by
              intro k j hcol
              have hbd := coneStep_path_bounds path (px + 1, py) k hpath.1
                (fun t _ => hpath.2.1 t) k (Nat.le_refl k)
              have hkh := (coneLocalSFT_col_hash_iff hx.1 (px + 1 + (k : Int)) j (path k).2).mp hcol
              have hp_eq : (px + 1 + (k : Int), (path k).2) = path k := Prod.ext hbd.1.symm rfl
              rw [hp_eq] at hkh
              cases k with
              | zero => rw [hpath.1, hr1] at hkh; cases hkh
              | succ k' => rw [hpath.2.2 (k' + 1) (by omega)] at hkh; cases hkh
            have hall0 : forall k : Nat, x (px + 2 + (k : Int), py) = symZero := by
              intro k
              apply coneLocalSFT_interior_zero hx.1
              . have hidx : px + 2 + (k : Int) - 1 = px + 1 + (k : Int) := by omega
                rw [hidx]; exact hnoHash k py
              . have hidx : px + 2 + (k : Int) = px + 1 + ((k + 1 : Nat) : Int) := by omega
                rw [hidx]; exact hnoHash (k + 1) py
              . have hidx : px + 2 + (k : Int) + 1 = px + 1 + ((k + 2 : Nat) : Int) := by omega
                rw [hidx]; exact hnoHash (k + 2) py
            let S : Pos -> Fin fig4CorePWA.numStates -> Prop := fun q u =>
              exists k : Nat, q = (px + 2 + (k : Int), py) /\
                (u = fig4StateBij.toFin Fig4State.walk0 \/ u = fig4StateBij.toFin Fig4State.top0)
            apply acceptFrom_coind S _
              (Exists.intro 0 (And.intro (by simp) (Or.inl rfl)))
            intro q u hqu
            cases hqu with | intro k hk =>
            rw [hk.1]
            cases hk.2 with
            | inl huw =>
              rw [huw]; dsimp only [fig4CorePWA, AltPWA.ofFinBij]
              rw [fig4StateBij.left_inv]
              refine And.intro (hall0 k).symm
                (Exists.intro (fig4StateBij.toFin Fig4State.top0) (Exists.intro Dir5.stay ?_))
              rw [fig4StateBij.left_inv]
              refine And.intro rfl (Exists.intro k (And.intro ?_ (Or.inr rfl)))
              dsimp only [Dir5.vec]; rw [posAdd_zero]
            | inr hut =>
              rw [hut]; dsimp only [fig4CorePWA, AltPWA.ofFinBij]
              rw [fig4StateBij.left_inv]
              refine And.intro (hall0 k).symm
                (Exists.intro (fig4StateBij.toFin Fig4State.walk0) (Exists.intro Dir5.right ?_))
              rw [fig4StateBij.left_inv]
              refine And.intro rfl (Exists.intro (k + 1) (And.intro ?_ (Or.inl rfl)))
              apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
        | inr hr2 =>
          apply fig4_accept_step Fig4State.initHash Fig4State.accHash Dir5.right h2.symm rfl
          rw [hpR]; exact fig4_accept_stay rfl hr2.symm

/-- Helper: under `ConeLocalSFT`, acceptance by `fig4CorePWA` implies `X_cl_closed`. -/
private theorem closed_of_fig4CorePWA_accepts {x : Config2D (Fin 3)}
    (hloc : ConeLocalSFT x) (hacc : Accepts fig4CorePWA x) : X_cl_closed x := by
  refine And.intro hloc ?_
  intro p hhash h1
  cases p with | mk x0 y0 =>
  have hprev : posAdd (x0, y0) (-1, 0) = (x0 - 1, y0) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  rw [hprev] at hhash
  by_cases hwall : exists k : Nat, x (x0 + (k : Int), y0) = symHash
  . left
    cases hwall with | intro k0 hk0 =>
    have hleast := exists_least_nat_le (fun k => x (x0 + (k : Int), y0) = symHash) k0
      (Exists.intro k0 (And.intro (Nat.le_refl k0) hk0))
    cases hleast with | intro k hk =>
    have hk_ge2 : 2 <= k := by
      have hne0 : Not (k = 0) := by
        intro hz; have hm := hk.2.1; rw [hz] at hm
        simp only [Int.ofNat_zero, Int.add_zero] at hm; rw [h1] at hm; cases hm
      have hne1 : Not (k = 1) := by
        intro h1k; have hm := hk.2.1; rw [h1k] at hm
        have hr0 := coneLocalSFT_entrance_right_zero hloc hhash h1
        have hidx : x0 + ((1 : Nat) : Int) = x0 + 1 := by omega
        rw [hidx, hr0] at hm; cases hm
      omega
    let W : Nat := k - 1
    have hW1 : 1 <= W := by omega
    have hWwall : forall j : Int, x (x0 + ((W + 1 : Nat) : Int), j) = symHash := fun j => by
      have hidx : x0 + ((W + 1 : Nat) : Int) = x0 + (k : Int) := by dsimp only [W]; omega
      rw [hidx]; exact (coneLocalSFT_col_hash_iff hloc (x0 + (k : Int)) y0 j).mp hk.2.1
    have hnoHash : forall (t : Nat) (j : Int), t <= W ->
        Not (x (x0 + (t : Int), j) = symHash) := by
      intro t j ht hcol
      have h0 := (coneLocalSFT_col_hash_iff hloc (x0 + (t : Int)) j y0).mp hcol
      exact hk.2.2 t (by dsimp only [W] at ht; omega) h0
    have hint0 : forall (t : Nat) (j : Int), 1 <= t -> t < W ->
        x (x0 + (t : Int), j) = symZero := by
      intro t j ht1 htW
      apply coneLocalSFT_interior_zero hloc
      . have hidx : x0 + (t : Int) - 1 = x0 + ((t - 1 : Nat) : Int) := by omega
        rw [hidx]; exact hnoHash (t - 1) j (by omega)
      . exact hnoHash t j (by omega)
      . have hidx : x0 + (t : Int) + 1 = x0 + ((t + 1 : Nat) : Int) := by omega
        rw [hidx]; exact hnoHash (t + 1) j (by omega)
    have hbr_ex : exists seq, IsInfiniteBranch fig4CorePWA x (x0 - 1, y0)
        (fig4StateBij.toFin Fig4State.initHash) seq := by
      apply (acceptFrom_iff_exists_branch fig4CorePWA fig4CorePWA_isSigma1 x (x0 - 1, y0)
        (fig4StateBij.toFin Fig4State.initHash)).mp
      have h := hacc (x0 - 1, y0)
      have hinit : fig4CorePWA.init (x (x0 - 1, y0)) = fig4StateBij.toFin Fig4State.initHash := by
        rw [hhash]; rfl
      rw [hinit] at h; exact h
    cases hbr_ex with | intro seq hseq =>
    have hseq1 : seq 1 = ((x0, y0), fig4StateBij.toFin Fig4State.ent1) := by
      cases hseq.2.2 0 with | intro d hd =>
      have he := hd.1; have hp := hd.2; rw [hseq.1] at he hp
      dsimp only [fig4CorePWA, AltPWA.ofFinBij] at he; rw [fig4StateBij.left_inv] at he
      have hlab1 := hseq.2.1 1; dsimp only [fig4CorePWA, AltPWA.ofFinBij] at hlab1
      cases hs : fig4StateBij.ofFin (seq 1).2 <;> cases d <;> rw [hs] at he hlab1 <;>
        simp only [fig4CoreEdge] at he <;> try cases he
      . have hp' : (seq 1).1 = (x0, y0) := by
          rw [hp]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
        rw [hp', h1] at hlab1; cases hlab1
      . have hp' : (seq 1).1 = (x0, y0) := by
          rw [hp]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
        rw [hp', h1] at hlab1; cases hlab1
      . have hp' : (seq 1).1 = (x0, y0) := by
          rw [hp]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
        exact Prod.ext hp' (fig4_eq_toFin hs)
    have hseq2 : seq 2 = ((x0 + 1, y0), fig4StateBij.toFin Fig4State.walk0) := by
      cases hseq.2.2 1 with | intro d hd =>
      have he := hd.1; have hp := hd.2; rw [hseq1] at he hp
      dsimp only [fig4CorePWA, AltPWA.ofFinBij] at he; rw [fig4StateBij.left_inv] at he
      cases hs : fig4StateBij.ofFin (seq 2).2 <;> cases d <;> rw [hs] at he <;>
        simp only [fig4CoreEdge] at he <;> try cases he
      have hp' : (seq 2).1 = (x0 + 1, y0) := by
        rw [hp]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
      exact Prod.ext hp' (fig4_eq_toFin hs)
    have hinv : forall t : Nat, t <= W ->
        (exists y1 : Int, (y1 - y0).natAbs <= W /\ x (x0 + (W : Int), y1) = symOne) \/
        (t < W /\ exists yt : Int, (yt - y0).natAbs <= t /\
          seq (2 + 2 * t) = ((x0 + 1 + (t : Int), yt), fig4StateBij.toFin Fig4State.walk0)) := by
      intro t
      induction t with
      | zero =>
        intro _
        right; refine And.intro (by omega) (Exists.intro y0 (And.intro (by omega) ?_))
        simp only [Nat.mul_zero, Nat.add_zero, Int.ofNat_zero, Int.add_zero]; exact hseq2
      | succ t iht =>
        intro hle
        cases iht (by omega) with
        | inl hex => exact Or.inl hex
        | inr hr =>
          cases hr.2 with | intro yt hyt =>
          cases hseq.2.2 (2 + 2 * t) with | intro d1 hd1 =>
          have he1 := hd1.1; have hp1 := hd1.2; rw [hyt.2] at he1 hp1
          dsimp only [fig4CorePWA, AltPWA.ofFinBij] at he1; rw [fig4StateBij.left_inv] at he1
          have hlab1 := hseq.2.1 (2 + 2 * t + 1); dsimp only [fig4CorePWA, AltPWA.ofFinBij] at hlab1
          cases hs1 : fig4StateBij.ofFin (seq (2 + 2 * t + 1)).2 <;> cases d1 <;>
            rw [hs1] at he1 hlab1 <;> simp only [fig4CoreEdge] at he1 <;> try cases he1
          . -- walk0 --stay--> top0, then top0 --right--> walk0 or top1
            have hp1' : (seq (2 + 2 * t + 1)).1 = (x0 + 1 + (t : Int), yt) := by
              rw [hp1]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
            cases hseq.2.2 (2 + 2 * t + 1) with | intro d2 hd2 =>
            have he2 := hd2.1; have hp2 := hd2.2
            dsimp only [fig4CorePWA, AltPWA.ofFinBij] at he2; rw [hs1] at he2
            have hlab2 := hseq.2.1 (2 + 2 * t + 1 + 1)
            dsimp only [fig4CorePWA, AltPWA.ofFinBij] at hlab2
            cases hs2 : fig4StateBij.ofFin (seq (2 + 2 * t + 1 + 1)).2 <;> cases d2 <;>
              rw [hs2] at he2 hlab2 <;> simp only [fig4CoreEdge] at he2 <;> try cases he2
            . have hidx : 2 + 2 * (t + 1) = 2 + 2 * t + 1 + 1 := by omega
              have hp2' : (seq (2 + 2 * (t + 1))).1 = (x0 + 1 + ((t + 1 : Nat) : Int), yt) := by
                rw [hidx, hp2, hp1']; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
              have hltW : t + 1 < W := by
                by_cases heq : t + 1 = W
                . exfalso; rw [<- hidx, hp2'] at hlab2
                  have hxw : x0 + 1 + ((t + 1 : Nat) : Int) = x0 + ((W + 1 : Nat) : Int) := by omega
                  rw [hxw, hWwall yt] at hlab2; cases hlab2
                . omega
              right; refine And.intro hltW (Exists.intro yt (And.intro (by have := hyt.1; omega) ?_))
              exact Prod.ext hp2' (by rw [hidx]; exact fig4_eq_toFin hs2)
            . have hp2' : (seq (2 + 2 * t + 1 + 1)).1 = (x0 + ((t + 2 : Nat) : Int), yt) := by
                rw [hp2, hp1']; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
              rw [hp2'] at hlab2
              have ht2W : t + 2 = W := by
                by_cases hlt : t + 2 < W
                . exfalso; rw [hint0 (t + 2) yt (by omega) hlt] at hlab2; cases hlab2
                . by_cases heq : t + 2 = W
                  . exact heq
                  . exfalso
                    have heq1 : t + 2 = W + 1 := by omega
                    rw [heq1, hWwall yt] at hlab2; cases hlab2
              left; rw [ht2W] at hlab2
              exact Exists.intro yt (And.intro (by have := hyt.1; omega) hlab2.symm)
          . -- walk0 --up--> top0
            have hp1' : (seq (2 + 2 * t + 1)).1 = (x0 + 1 + (t : Int), yt + 1) := by
              rw [hp1]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
            cases hseq.2.2 (2 + 2 * t + 1) with | intro d2 hd2 =>
            have he2 := hd2.1; have hp2 := hd2.2
            dsimp only [fig4CorePWA, AltPWA.ofFinBij] at he2; rw [hs1] at he2
            have hlab2 := hseq.2.1 (2 + 2 * t + 1 + 1)
            dsimp only [fig4CorePWA, AltPWA.ofFinBij] at hlab2
            cases hs2 : fig4StateBij.ofFin (seq (2 + 2 * t + 1 + 1)).2 <;> cases d2 <;>
              rw [hs2] at he2 hlab2 <;> simp only [fig4CoreEdge] at he2 <;> try cases he2
            . have hidx : 2 + 2 * (t + 1) = 2 + 2 * t + 1 + 1 := by omega
              have hp2' : (seq (2 + 2 * (t + 1))).1 = (x0 + 1 + ((t + 1 : Nat) : Int), yt + 1) := by
                rw [hidx, hp2, hp1']; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
              have hltW : t + 1 < W := by
                by_cases heq : t + 1 = W
                . exfalso; rw [<- hidx, hp2'] at hlab2
                  have hxw : x0 + 1 + ((t + 1 : Nat) : Int) = x0 + ((W + 1 : Nat) : Int) := by omega
                  rw [hxw, hWwall (yt + 1)] at hlab2; cases hlab2
                . omega
              right; refine And.intro hltW (Exists.intro (yt + 1) (And.intro (by have := hyt.1; omega) ?_))
              exact Prod.ext hp2' (by rw [hidx]; exact fig4_eq_toFin hs2)
            . have hp2' : (seq (2 + 2 * t + 1 + 1)).1 = (x0 + ((t + 2 : Nat) : Int), yt + 1) := by
                rw [hp2, hp1']; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
              rw [hp2'] at hlab2
              have ht2W : t + 2 = W := by
                by_cases hlt : t + 2 < W
                . exfalso; rw [hint0 (t + 2) (yt + 1) (by omega) hlt] at hlab2; cases hlab2
                . by_cases heq : t + 2 = W
                  . exact heq
                  . exfalso
                    have heq1 : t + 2 = W + 1 := by omega
                    rw [heq1, hWwall (yt + 1)] at hlab2; cases hlab2
              left; rw [ht2W] at hlab2
              exact Exists.intro (yt + 1) (And.intro (by have := hyt.1; omega) hlab2.symm)
          . -- walk0 --down--> top0
            have hp1' : (seq (2 + 2 * t + 1)).1 = (x0 + 1 + (t : Int), yt - 1) := by
              rw [hp1]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
            cases hseq.2.2 (2 + 2 * t + 1) with | intro d2 hd2 =>
            have he2 := hd2.1; have hp2 := hd2.2
            dsimp only [fig4CorePWA, AltPWA.ofFinBij] at he2; rw [hs1] at he2
            have hlab2 := hseq.2.1 (2 + 2 * t + 1 + 1)
            dsimp only [fig4CorePWA, AltPWA.ofFinBij] at hlab2
            cases hs2 : fig4StateBij.ofFin (seq (2 + 2 * t + 1 + 1)).2 <;> cases d2 <;>
              rw [hs2] at he2 hlab2 <;> simp only [fig4CoreEdge] at he2 <;> try cases he2
            . have hidx : 2 + 2 * (t + 1) = 2 + 2 * t + 1 + 1 := by omega
              have hp2' : (seq (2 + 2 * (t + 1))).1 = (x0 + 1 + ((t + 1 : Nat) : Int), yt - 1) := by
                rw [hidx, hp2, hp1']; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
              have hltW : t + 1 < W := by
                by_cases heq : t + 1 = W
                . exfalso; rw [<- hidx, hp2'] at hlab2
                  have hxw : x0 + 1 + ((t + 1 : Nat) : Int) = x0 + ((W + 1 : Nat) : Int) := by omega
                  rw [hxw, hWwall (yt - 1)] at hlab2; cases hlab2
                . omega
              right; refine And.intro hltW (Exists.intro (yt - 1) (And.intro (by have := hyt.1; omega) ?_))
              exact Prod.ext hp2' (by rw [hidx]; exact fig4_eq_toFin hs2)
            . have hp2' : (seq (2 + 2 * t + 1 + 1)).1 = (x0 + ((t + 2 : Nat) : Int), yt - 1) := by
                rw [hp2, hp1']; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
              rw [hp2'] at hlab2
              have ht2W : t + 2 = W := by
                by_cases hlt : t + 2 < W
                . exfalso; rw [hint0 (t + 2) (yt - 1) (by omega) hlt] at hlab2; cases hlab2
                . by_cases heq : t + 2 = W
                  . exact heq
                  . exfalso
                    have heq1 : t + 2 = W + 1 := by omega
                    rw [heq1, hWwall (yt - 1)] at hlab2; cases hlab2
              left; rw [ht2W] at hlab2
              exact Exists.intro (yt - 1) (And.intro (by have := hyt.1; omega) hlab2.symm)
          . -- walk0 --up--> top1
            have hp1' : (seq (2 + 2 * t + 1)).1 = (x0 + ((t + 1 : Nat) : Int), yt + 1) := by
              rw [hp1]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
            rw [hp1'] at hlab1
            have ht1W : t + 1 = W := by
              by_cases hlt : t + 1 < W
              . exfalso; rw [hint0 (t + 1) (yt + 1) (by omega) hlt] at hlab1; cases hlab1
              . omega
            left; rw [ht1W] at hlab1
            exact Exists.intro (yt + 1) (And.intro (by have := hyt.1; omega) hlab1.symm)
          . -- walk0 --down--> top1
            have hp1' : (seq (2 + 2 * t + 1)).1 = (x0 + ((t + 1 : Nat) : Int), yt - 1) := by
              rw [hp1]; apply Prod.ext <;> simp only [posAdd, Dir5.vec] <;> omega
            rw [hp1'] at hlab1
            have ht1W : t + 1 = W := by
              by_cases hlt : t + 1 < W
              . exfalso; rw [hint0 (t + 1) (yt - 1) (by omega) hlt] at hlab1; cases hlab1
              . omega
            left; rw [ht1W] at hlab1
            exact Exists.intro (yt - 1) (And.intro (by have := hyt.1; omega) hlab1.symm)
    cases hinv W (Nat.le_refl W) with
    | inr hbad => exact False.elim (Nat.lt_irrefl W hbad.1)
    | inl hex =>
      cases hex with | intro y1 hy1 =>
      let path : Nat -> Pos := fun t => (x0 + (t : Int), coneYPath y0 y1 t)
      refine Exists.intro W (Exists.intro path
        (And.intro hW1 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
      . dsimp only [path]; simp [coneYPath]
      . intro t _; refine And.intro (by dsimp only [path]; omega) (coneYPath_step y0 y1 t)
      . intro t ht1 htW; exact hint0 t (coneYPath y0 y1 t) ht1 htW
      . dsimp only [path]; rw [coneYPath_eq_of_ge y0 y1 W hy1.1]; exact hy1.2
      . dsimp only [path, posAdd]
        have hidx : x0 + (W : Int) + 1 = x0 + ((W + 1 : Nat) : Int) := by omega
        rw [hidx, Int.add_zero]; exact hWwall (coneYPath y0 y1 W)
  . right
    have hnoHash : forall (k : Nat) (j : Int), Not (x (x0 + (k : Int), j) = symHash) := by
      intro k j hcol
      exact hwall (Exists.intro k ((coneLocalSFT_col_hash_iff hloc (x0 + (k : Int)) j y0).mp hcol))
    refine Exists.intro (fun t => (x0 + (t : Int), y0))
      (And.intro (by simp) (And.intro (fun t => And.intro (by dsimp only; omega) (Or.inr (Or.inl rfl))) ?_))
    intro t ht
    apply coneLocalSFT_interior_zero hloc
    . have hidx : x0 + (t : Int) - 1 = x0 + ((t - 1 : Nat) : Int) := by omega
      rw [hidx]; exact hnoHash (t - 1) y0
    . exact hnoHash t y0
    . have hidx : x0 + (t : Int) + 1 = x0 + ((t + 1 : Nat) : Int) := by omega
      rw [hidx]; exact hnoHash (t + 1) y0

/-- Proposition 20 (Hellouin de Menibus and Perrotin, STACS 2025): the closed cone labyrinth
subshift `X_cl_closed` belongs to `Sigma_1`. -/
theorem prop20_cl_xcl_in_sigma1 : InSigma1 X_cl_closed := by
  have hcore : InSigma1 (Accepts fig4CorePWA) :=
    Exists.intro fig4CorePWA (And.intro fig4CorePWA_isSigma1 (fun _ => Iff.rfl))
  have hinter := lemma15_local4_inter_sigma1 hcore coneLocalSFT_isLocal4
  cases hinter with | intro B hB =>
  refine Exists.intro B (And.intro hB.1 (fun x => ?_))
  rw [<- hB.2 x]
  exact Iff.intro
    (fun hcl => And.intro (fig4CorePWA_accepts_of_closed hcl) hcl.1)
    (fun h => closed_of_fig4CorePWA_accepts h.2 h.1)

/-! ## Section 3: Proposition 21 (`X_cl_closed not in Pi_1`) -/

/-- Factorial on `Nat`, used as a common multiple of all cycle displacements in `{1, ..., V}`. -/
def natFact : Nat -> Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

/-- Every factorial is at least `1`. -/
theorem natFact_pos : forall k : Nat, 1 <= natFact k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    dsimp only [natFact]
    have h1 := natFact_pos k
    have h2 : 1 * 1 <= (k + 1) * natFact k := Nat.mul_le_mul (by omega) h1
    omega

/-- Every integer `d` with `1 <= d <= k` divides `natFact k` exactly: `d * (natFact k / d) = natFact k`. -/
theorem mul_div_natFact : forall (k d : Nat), 1 <= d -> d <= k -> d * (natFact k / d) = natFact k
  | 0, _, hd1, hdk => by omega
  | k + 1, d, hd1, hdk => by
    dsimp only [natFact]
    by_cases heq : d = k + 1
    . subst heq
      rw [Nat.mul_div_right (natFact k) (by omega)]
    . have hih := mul_div_natFact k d hd1 (by omega)
      have hfac : (k + 1) * natFact k = ((k + 1) * (natFact k / d)) * d := by
        rw [Nat.mul_assoc, Nat.mul_comm (natFact k / d) d, hih]
      rw [hfac, Nat.mul_div_cancel _ (by omega), Nat.mul_comm]

/-- Extract the starting label equation from any `FiniteWalk`. -/
private theorem finiteWalk_start_label {Sigma : Type} {A : AltPWA Sigma} {x : Config2D Sigma}
    {p q : Pos} {v u : Fin A.numStates} {w : List (Prod Pos (Fin A.numStates))}
    (h : FiniteWalk A x p v q u w) : A.label v = x p := by
  cases h with
  | nil _ _ hl => exact hl
  | cons _ _ _ _ _ _ _ hl _ _ => exact hl

/-- Concatenate two `FiniteWalk` instances sharing an intermediate endpoint. -/
theorem finiteWalk_append {Sigma : Type} {A : AltPWA Sigma} {x : Config2D Sigma}
    {p1 p2 p3 : Pos} {v1 v2 v3 : Fin A.numStates} {w1 w2 : List (Prod Pos (Fin A.numStates))}
    (h1 : FiniteWalk A x p1 v1 p2 v2 w1) (h2 : FiniteWalk A x p2 v2 p3 v3 w2) :
    exists w3, FiniteWalk A x p1 v1 p3 v3 w3 := by
  induction h1 with
  | nil _ _ _ => exact Exists.intro w2 h2
  | cons p v v' d q u w hl hedge _ ih =>
    cases ih h2 with | intro w3 hw3 =>
    exact Exists.intro ((p, v) :: w3) (FiniteWalk.cons p v v' d p3 v3 w3 hl hedge hw3)

/-- Indexed representation of a `FiniteWalk`: length `L`, position trace `pt`, and state trace `st`. -/
private theorem finiteWalk_to_indexed {Sigma : Type} {A : AltPWA Sigma} {x : Config2D Sigma}
    {p0 q0 : Pos} {v0 u0 : Fin A.numStates} {w : List (Prod Pos (Fin A.numStates))}
    (hwalk : FiniteWalk A x p0 v0 q0 u0 w) :
    exists (L : Nat) (pt : Nat -> Pos) (st : Nat -> Fin A.numStates),
      pt 0 = p0 /\ st 0 = v0 /\ pt L = q0 /\ st L = u0 /\
      (forall t, t <= L -> A.label (st t) = x (pt t)) /\
      (forall t, t < L -> exists d : Dir5,
        A.edge (st t) (st (t + 1)) d = true /\ pt (t + 1) = posAdd (pt t) d.vec) := by
  induction hwalk with
  | nil p v hl =>
    refine Exists.intro 0 (Exists.intro (fun _ => p) (Exists.intro (fun _ => v)
      (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_ ?_)))))))
    . intro _ _; exact hl
    . intro t ht; omega
  | cons p v v' d q u w hl hedge hrest ih =>
    cases ih with | intro L hL => cases hL with | intro pt hpt => cases hpt with | intro st hst =>
    let pt' : Nat -> Pos := fun t => match t with | 0 => p | t' + 1 => pt t'
    let st' : Nat -> Fin A.numStates := fun t => match t with | 0 => v | t' + 1 => st t'
    refine Exists.intro (L + 1) (Exists.intro pt' (Exists.intro st'
      (And.intro rfl (And.intro rfl (And.intro hst.2.2.1 (And.intro hst.2.2.2.1
        (And.intro ?_ ?_)))))))
    . intro t ht
      cases t with
      | zero => exact hl
      | succ t' => exact hst.2.2.2.2.1 t' (by omega)
    . intro t ht
      cases t with
      | zero =>
        refine Exists.intro d (And.intro ?_ ?_)
        . dsimp only [st']; rw [hst.2.1]; exact hedge
        . dsimp only [pt']; exact hst.1
      | succ t' => exact hst.2.2.2.2.2 t' (by omega)

/-- Reconstruct a shifted `FiniteWalk` on `y` along sub-interval `[a, b]` whenever `y` agrees
with `x` on the shifted sub-walk points. -/
private theorem indexed_shift_walk {Sigma : Type} {A : AltPWA Sigma}
    {x y : Config2D Sigma} {L : Nat} {pt : Nat -> Pos} {st : Nat -> Fin A.numStates}
    (hlab : forall t, t <= L -> A.label (st t) = x (pt t))
    (hstep : forall t, t < L -> exists d : Dir5,
      A.edge (st t) (st (t + 1)) d = true /\ pt (t + 1) = posAdd (pt t) d.vec)
    (off : Pos) :
    forall (len a : Nat), a + len <= L ->
      (forall t, a <= t -> t <= a + len -> y (posAdd (pt t) off) = x (pt t)) ->
      exists w, FiniteWalk A y (posAdd (pt a) off) (st a) (posAdd (pt (a + len)) off) (st (a + len)) w := by
  intro len
  induction len with
  | zero =>
    intro a ha hagree
    simp only [Nat.add_zero]
    have hl : A.label (st a) = y (posAdd (pt a) off) :=
      Eq.trans (hlab a (by omega)) (hagree a (Nat.le_refl a) (by omega)).symm
    exact Exists.intro [(posAdd (pt a) off, st a)] (FiniteWalk.nil _ _ hl)
  | succ len ih =>
    intro a ha hagree
    have hst := hstep a (by omega)
    cases hst with | intro d hd =>
    have hrec := ih (a + 1) (by omega) (fun t h1 h2 => hagree t (by omega) (by omega))
    cases hrec with | intro w hw =>
    have hpos1 : posAdd (posAdd (pt a) off) d.vec = posAdd (pt (a + 1)) off := by
      rw [hd.2, posAdd_assoc, posAdd_comm off d.vec, <- posAdd_assoc]
    have hpos2 : a + 1 + len = a + (len + 1) := by omega
    rw [hpos2] at hw
    rw [<- hpos1] at hw
    have hl : A.label (st a) = y (posAdd (pt a) off) :=
      Eq.trans (hlab a (by omega)) (hagree a (Nat.le_refl a) (by omega)).symm
    exact Exists.intro ((posAdd (pt a) off, st a) :: w)
      (FiniteWalk.cons (posAdd (pt a) off) (st a) (st (a + 1)) d _ _ w hl hd.1 hw)

/-- Repeat a cycle `[t1, t2]` (`st t1 = st t2`) `reps` times along displacement `step = pt t2 - pt t1`. -/
private theorem indexed_pump_cycle {Sigma : Type} {A : AltPWA Sigma}
    {x y : Config2D Sigma} {L t1 t2 : Nat} {pt : Nat -> Pos} {st : Nat -> Fin A.numStates}
    (hlab : forall t, t <= L -> A.label (st t) = x (pt t))
    (hstep : forall t, t < L -> exists d : Dir5,
      A.edge (st t) (st (t + 1)) d = true /\ pt (t + 1) = posAdd (pt t) d.vec)
    (ht12 : t1 <= t2) (ht2L : t2 <= L) (hcy : st t1 = st t2)
    (baseOff : Pos) :
    forall reps : Nat,
      (forall r t, r < reps -> t1 <= t -> t <= t2 ->
        y (posAdd (pt t) (posAdd baseOff (posScale (r : Int) (posSub (pt t2) (pt t1))))) = x (pt t)) ->
      y (posAdd (pt t1) baseOff) = x (pt t1) ->
      exists w, FiniteWalk A y
        (posAdd (pt t1) baseOff) (st t1)
        (posAdd (pt t1) (posAdd baseOff (posScale (reps : Int) (posSub (pt t2) (pt t1))))) (st t1) w := by
  intro reps
  induction reps with
  | zero =>
    intro _ hbase
    have hzero : posAdd baseOff (posScale ((0 : Nat) : Int) (posSub (pt t2) (pt t1))) = baseOff := by
      cases baseOff; cases pt t2; cases pt t1
      simp only [posAdd, posScale, posSub, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    rw [hzero]
    have hl : A.label (st t1) = y (posAdd (pt t1) baseOff) :=
      Eq.trans (hlab t1 (by omega)) hbase.symm
    exact Exists.intro [(posAdd (pt t1) baseOff, st t1)] (FiniteWalk.nil _ _ hl)
  | succ r ih =>
    intro hagree hbase
    have hprev := ih (fun r' t hr' => hagree r' t (by omega)) hbase
    cases hprev with | intro w1 hw1 =>
    let offR : Pos := posAdd baseOff (posScale (r : Int) (posSub (pt t2) (pt t1)))
    have hone := indexed_shift_walk hlab hstep offR (t2 - t1) t1 (by omega)
      (fun t h1 h2 => hagree r t (Nat.lt_succ_self r) h1 (by omega))
    have hadd : t1 + (t2 - t1) = t2 := by omega
    rw [hadd] at hone
    cases hone with | intro w2 hw2 =>
    have hpos_eq : posAdd (pt t2) offR =
        posAdd (pt t1) (posAdd baseOff (posScale ((r + 1 : Nat) : Int) (posSub (pt t2) (pt t1)))) := by
      dsimp only [offR]
      cases pt t1 with | mk x1 y1 =>
      cases pt t2 with | mk x2 y2 =>
      cases baseOff with | mk bx by0 =>
      simp only [posAdd, posScale, posSub, Prod.mk.injEq]
      have h1 : x2 + (bx + (r : Int) * (x2 - x1)) = x1 + (bx + ((r + 1 : Nat) : Int) * (x2 - x1)) := by
        have hnat : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
        rw [hnat, Int.add_mul, Int.one_mul]; omega
      have h2 : y2 + (by0 + (r : Int) * (y2 - y1)) = y1 + (by0 + ((r + 1 : Nat) : Int) * (y2 - y1)) := by
        have hnat : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
        rw [hnat, Int.add_mul, Int.one_mul]; omega
      exact And.intro h1 h2
    rw [hpos_eq, <- hcy] at hw2
    exact finiteWalk_append hw1 hw2

/-- Side indicator (`L` left half-plane `x <= 1`, `R` right half-plane `x >= V + 3`). -/
private inductive Side where
  -- Left side (`x <= 1`, stays avoid `x >= V + 3`).
  | L
  -- Right side (`x >= V + 3`, stays avoid `x <= 1`).
  | R
  deriving DecidableEq

/-- Structured alternating decomposition of a finite walk into left/right stays and center crossings. -/
private inductive SegChain where
  -- Final left stay on `[a, b]` ending the walk.
  | endL (a b : Nat)
  -- Final right stay on `[a, b]` ending the walk.
  | endR (a b : Nat)
  -- Left stay `[a, c]` followed by a `Left -> Right` crossing `[c, b]` with cycle `[t1, t2]`.
  | stepLR (a c t1 t2 b : Nat) (rest : SegChain)
  -- Right stay `[a, c]` followed by a `Right -> Left` crossing `[c, b]` with cycle `[t1, t2]`.
  | stepRL (a c t1 t2 b : Nat) (rest : SegChain)

/-- Find a strictly rightward state-repeating cycle `[t1, t2]` inside a `Left -> Right` center
crossing `[c, b]` traversing columns `2, 3, ..., V + 2`. -/
private theorem find_crossLR_cycle {V : Nat} (pt : Nat -> Pos) (st : Nat -> Fin V) (c b : Nat)
    (hcb : c <= b)
    (hstep : forall t, c <= t -> t < b -> ((pt (t + 1)).1 - (pt t).1).natAbs <= 1)
    (hc1 : (pt c).1 = 1) (hbR : (pt b).1 = (V : Int) + 3) :
    exists t1 t2 : Nat, c < t1 /\ t1 < t2 /\ t2 < b /\ st t1 = st t2 /\
      1 <= (pt t2).1 - (pt t1).1 /\ (pt t2).1 - (pt t1).1 <= (V : Int) := by
  let T : Nat := b - c
  let f : Nat -> Int := fun k => (pt (c + min k T)).1
  have hf_step : forall k, f (k + 1) <= f k + 1 := by
    intro k
    dsimp only [f]
    by_cases hlt : k < T
    . have hm1 : min (k + 1) T = k + 1 := Nat.min_eq_left (by omega)
      have hm0 : min k T = k := Nat.min_eq_left (by omega)
      rw [hm1, hm0]
      have hs := hstep (c + k) (by omega) (by dsimp only [T] at hlt; omega)
      have hidx : c + (k + 1) = c + k + 1 := by omega
      rw [hidx]; omega
    . have hm1 : min (k + 1) T = T := Nat.min_eq_right (by omega)
      have hm0 : min k T = T := Nat.min_eq_right (by omega)
      rw [hm1, hm0]; omega
  have hf0 : f 0 = 1 := by dsimp only [f]; simp [hc1]
  have hfT : f T = (V : Int) + 3 := by
    dsimp only [f]; rw [Nat.min_self]
    have hadd : c + T = b := by dsimp only [T]; omega
    rw [hadd]; exact hbR
  have hhit : forall j : Fin (V + 1),
      exists k : Nat, k <= T /\ f k = 2 + (j.1 : Int) /\
        (forall u, u < k -> f u < 2 + (j.1 : Int)) := fun j =>
    discrete_ivt_first f hf_step (2 + (j.1 : Int)) T (by rw [hf0]; omega) (by rw [hfT]; omega)
  let kf : Fin (V + 1) -> Nat := fun j => Classical.choose (hhit j)
  have hkf : forall j : Fin (V + 1),
      kf j <= T /\ f (kf j) = 2 + (j.1 : Int) /\
      (forall u, u < kf j -> f u < 2 + (j.1 : Int)) := fun j => Classical.choose_spec (hhit j)
  have hkf_mono : forall j1 j2 : Fin (V + 1), j1.1 < j2.1 -> kf j1 < kf j2 := by
    intro j1 j2 hlt
    by_cases hge : kf j2 <= kf j1
    . exfalso
      by_cases heq : kf j2 = kf j1
      . have h1 := (hkf j1).2.1; have h2 := (hkf j2).2.1; rw [heq] at h2; omega
      . have hsmall := (hkf j1).2.2 (kf j2) (by omega)
        have h2 := (hkf j2).2.1; omega
    . omega
  have hkf_lt : forall j : Fin (V + 1), 0 < kf j /\ kf j < T := by
    intro j
    have hfk := (hkf j).2.1
    have hne0 : Not (kf j = 0) := by intro hz; rw [hz, hf0] at hfk; omega
    have hneT : Not (kf j = T) := by intro hT; rw [hT, hfT] at hfk; have := j.2; omega
    have hle := (hkf j).1; omega
  cases fin_pigeonhole V (fun j : Fin (V + 1) => st (c + kf j)) with
  | intro j1 hj1 => cases hj1 with | intro j2 hj12 =>
  let t1 : Nat := c + kf j1
  let t2 : Nat := c + kf j2
  have hlt1 := hkf_lt j1; have hlt2 := hkf_lt j2
  have hmono := hkf_mono j1 j2 hj12.1
  have hpt1 : (pt t1).1 = 2 + (j1.1 : Int) := by
    have h := (hkf j1).2.1; dsimp only [f] at h
    rw [Nat.min_eq_left (by omega)] at h; exact h
  have hpt2 : (pt t2).1 = 2 + (j2.1 : Int) := by
    have h := (hkf j2).2.1; dsimp only [f] at h
    rw [Nat.min_eq_left (by omega)] at h; exact h
  have hcb : c < b := by dsimp only [T] at hlt1; omega
  refine Exists.intro t1 (Exists.intro t2 (And.intro (by dsimp only [t1]; omega)
    (And.intro (by dsimp only [t1, t2]; omega)
      (And.intro (by dsimp only [t2, T] at hlt2 |-; omega)
        (And.intro hj12.2 (And.intro ?_ ?_))))))
  . rw [hpt1, hpt2]; have := hj12.1; omega
  . rw [hpt1, hpt2]; have := j2.2; omega

/-- Find a strictly leftward state-repeating cycle `[t1, t2]` inside a `Right -> Left` center
crossing `[c, b]` traversing columns `V + 2, ..., 2`. -/
private theorem find_crossRL_cycle {V : Nat} (pt : Nat -> Pos) (st : Nat -> Fin V) (c b : Nat)
    (hcb : c <= b)
    (hstep : forall t, c <= t -> t < b -> ((pt (t + 1)).1 - (pt t).1).natAbs <= 1)
    (hcR : (pt c).1 = (V : Int) + 3) (hb1 : (pt b).1 = 1) :
    exists t1 t2 : Nat, c < t1 /\ t1 < t2 /\ t2 < b /\ st t1 = st t2 /\
      1 <= (pt t1).1 - (pt t2).1 /\ (pt t1).1 - (pt t2).1 <= (V : Int) := by
  let T : Nat := b - c
  let f : Nat -> Int := fun k => -(pt (c + min k T)).1
  have hf_step : forall k, f (k + 1) <= f k + 1 := by
    intro k; dsimp only [f]
    by_cases hlt : k < T
    . rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      have hs := hstep (c + k) (by omega) (by dsimp only [T] at hlt; omega)
      have hidx : c + (k + 1) = c + k + 1 := by omega
      rw [hidx]; omega
    . rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; omega
  have hf0 : f 0 = -((V : Int) + 3) := by dsimp only [f]; simp [hcR]
  have hfT : f T = -1 := by
    dsimp only [f]; rw [Nat.min_self]
    have hadd : c + T = b := by dsimp only [T]; omega
    rw [hadd, hb1]
  have hhit : forall j : Fin (V + 1),
      exists k : Nat, k <= T /\ f k = -((V : Int) + 2 - (j.1 : Int)) /\
        (forall u, u < k -> f u < -((V : Int) + 2 - (j.1 : Int))) := fun j =>
    discrete_ivt_first f hf_step (-((V : Int) + 2 - (j.1 : Int))) T
      (by rw [hf0]; omega) (by rw [hfT]; have := j.2; omega)
  let kf : Fin (V + 1) -> Nat := fun j => Classical.choose (hhit j)
  have hkf : forall j : Fin (V + 1),
      kf j <= T /\ f (kf j) = -((V : Int) + 2 - (j.1 : Int)) /\
      (forall u, u < kf j -> f u < -((V : Int) + 2 - (j.1 : Int))) :=
    fun j => Classical.choose_spec (hhit j)
  have hkf_mono : forall j1 j2 : Fin (V + 1), j1.1 < j2.1 -> kf j1 < kf j2 := by
    intro j1 j2 hlt
    by_cases hge : kf j2 <= kf j1
    . exfalso
      by_cases heq : kf j2 = kf j1
      . have h1 := (hkf j1).2.1; have h2 := (hkf j2).2.1; rw [heq] at h2; omega
      . have hsmall := (hkf j1).2.2 (kf j2) (by omega)
        have h2 := (hkf j2).2.1; omega
    . omega
  have hkf_lt : forall j : Fin (V + 1), 0 < kf j /\ kf j < T := by
    intro j
    have hfk := (hkf j).2.1
    have hne0 : Not (kf j = 0) := by intro hz; rw [hz, hf0] at hfk; omega
    have hneT : Not (kf j = T) := by intro hT; rw [hT, hfT] at hfk; have := j.2; omega
    have hle := (hkf j).1; omega
  cases fin_pigeonhole V (fun j : Fin (V + 1) => st (c + kf j)) with
  | intro j1 hj1 => cases hj1 with | intro j2 hj12 =>
  let t1 : Nat := c + kf j1
  let t2 : Nat := c + kf j2
  have hlt1 := hkf_lt j1; have hlt2 := hkf_lt j2
  have hmono := hkf_mono j1 j2 hj12.1
  have hpt1 : (pt t1).1 = (V : Int) + 2 - (j1.1 : Int) := by
    have h := (hkf j1).2.1; dsimp only [f] at h
    rw [Nat.min_eq_left (hkf j1).1] at h; dsimp only [t1]; omega
  have hpt2 : (pt t2).1 = (V : Int) + 2 - (j2.1 : Int) := by
    have h := (hkf j2).2.1; dsimp only [f] at h
    rw [Nat.min_eq_left (hkf j2).1] at h; dsimp only [t2]; omega
  refine Exists.intro t1 (Exists.intro t2 (And.intro (by dsimp only [t1]; omega)
    (And.intro (by dsimp only [t1, t2]; omega)
      (And.intro (by dsimp only [t2, T] at hlt2 |-; omega)
        (And.intro hj12.2 (And.intro ?_ ?_))))))
  . rw [hpt1, hpt2]; have := hj12.1; omega
  . rw [hpt1, hpt2]; have := j2.2; omega

/-- Validity predicate certifying that a `SegChain` partitions `[a, L]` starting on `side`. -/
private def SegChainValid {V : Nat} (pt : Nat -> Pos) (st : Nat -> Fin V) (L : Nat) :
    Nat -> Side -> SegChain -> Prop
  | a, Side.L, SegChain.endL a' b' =>
      a' = a /\ a <= b' /\ b' = L /\
      forall t, a <= t -> t <= L -> (pt t).1 <= (V : Int) + 2
  | a, Side.R, SegChain.endR a' b' =>
      a' = a /\ a <= b' /\ b' = L /\
      forall t, a <= t -> t <= L -> 2 <= (pt t).1
  | a, Side.L, SegChain.stepLR a' c t1 t2 b rest =>
      a' = a /\ a <= c /\ c < t1 /\ t1 < t2 /\ t2 < b /\ b <= L /\
      (forall t, a <= t -> t <= c -> (pt t).1 <= (V : Int) + 2) /\
      (pt c).1 = 1 /\ (pt b).1 = (V : Int) + 3 /\
      (forall t, c < t -> t < b -> 2 <= (pt t).1 /\ (pt t).1 <= (V : Int) + 2) /\
      st t1 = st t2 /\
      1 <= (pt t2).1 - (pt t1).1 /\ (pt t2).1 - (pt t1).1 <= (V : Int) /\
      SegChainValid pt st L b Side.R rest
  | a, Side.R, SegChain.stepRL a' c t1 t2 b rest =>
      a' = a /\ a <= c /\ c < t1 /\ t1 < t2 /\ t2 < b /\ b <= L /\
      (forall t, a <= t -> t <= c -> 2 <= (pt t).1) /\
      (pt c).1 = (V : Int) + 3 /\ (pt b).1 = 1 /\
      (forall t, c < t -> t < b -> 2 <= (pt t).1 /\ (pt t).1 <= (V : Int) + 2) /\
      st t1 = st t2 /\
      1 <= (pt t1).1 - (pt t2).1 /\ (pt t1).1 - (pt t2).1 <= (V : Int) /\
      SegChainValid pt st L b Side.L rest
  | _, _, _ => False

/-- Inductive construction of a valid `SegChain` from `(a, side)` to `L` by remaining budget `rem`. -/
private theorem exists_segChain_aux {V : Nat} (pt : Nat -> Pos) (st : Nat -> Fin V) (L : Nat)
    (hstep : forall t, t < L -> ((pt (t + 1)).1 - (pt t).1).natAbs <= 1) :
    forall (rem a : Nat) (side : Side),
      a <= L -> L - a <= rem ->
      (match side with
       | Side.L => (pt a).1 <= (V : Int) + 2 /\
           ((exists t, a <= t /\ t <= L /\ (V : Int) + 3 <= (pt t).1) ->
            exists u, a <= u /\ u <= L /\ (pt u).1 <= 1 /\
              (forall v, a <= v -> v < u -> (pt v).1 <= (V : Int) + 2))
       | Side.R => 2 <= (pt a).1 /\
           ((exists t, a <= t /\ t <= L /\ (pt t).1 <= 1) ->
            exists u, a <= u /\ u <= L /\ (V : Int) + 3 <= (pt u).1 /\
              (forall v, a <= v -> v < u -> 2 <= (pt v).1))) ->
      exists ch : SegChain, SegChainValid pt st L a side ch := by
  intro rem
  induction rem with
  | zero =>
    intro a side ha hrem hpre
    have haL : a = L := by omega
    cases side with
    | L =>
      refine Exists.intro (SegChain.endL a L) (And.intro rfl (And.intro ha (And.intro rfl ?_)))
      intro t ht1 ht2
      have hteq : t = a := by omega
      rw [hteq]; exact hpre.1
    | R =>
      refine Exists.intro (SegChain.endR a L) (And.intro rfl (And.intro ha (And.intro rfl ?_)))
      intro t ht1 ht2
      have hteq : t = a := by omega
      rw [hteq]; exact hpre.1
  | succ rem ih =>
    intro a side ha hrem hpre
    cases side with
    | L =>
      by_cases hhitR : exists t, a <= t /\ t <= L /\ (V : Int) + 3 <= (pt t).1
      . cases hhitR with | intro t0 ht0 =>
        have hleast := exists_least_nat_le (fun k => (V : Int) + 3 <= (pt (a + k)).1) (L - a)
          (Exists.intro (t0 - a) (And.intro (by omega)
            (by
              have hadd : a + (t0 - a) = t0 := by omega
              rw [hadd]; exact ht0.2.2)))
        cases hleast with | intro kb hkb =>
        let b : Nat := a + kb
        have hbL : b <= L := by dsimp only [b]; omega
        have hkb_pos : 1 <= kb := by
          by_cases heq : kb = 0
          . exfalso; have hge := hkb.2.1; rw [heq, Nat.add_zero] at hge
            have hle := hpre.1; omega
          . omega
        have hab : a < b := by dsimp only [b]; omega
        have hb_eq : (pt b).1 = (V : Int) + 3 := by
          have hge : (V : Int) + 3 <= (pt b).1 := hkb.2.1
          have hprev : Not ((V : Int) + 3 <= (pt (a + (kb - 1))).1) := hkb.2.2 (kb - 1) (by omega)
          have hs := hstep (a + (kb - 1)) (by omega)
          have hidx : a + (kb - 1) + 1 = b := by dsimp only [b]; omega
          rw [hidx] at hs; omega
        have hlt_b : forall v, a <= v -> v < b -> (pt v).1 <= (V : Int) + 2 := by
          intro v hv1 hv2
          have hnot := hkb.2.2 (v - a) (by dsimp only [b] at hv2; omega)
          have hadd : a + (v - a) = v := by omega
          rw [hadd] at hnot; omega
        cases hpre.2 (Exists.intro t0 ht0) with | intro u hu =>
        have hub : u < b := by
          by_cases hge : b <= u
          . exfalso
            by_cases heq : b = u
            . rw [heq] at hb_eq; have := hu.2.2.1; omega
            . have hle := hu.2.2.2 b (by omega) (by omega); omega
          . omega
        let f : Nat -> Int := fun k => (pt (u + min k (b - u))).1
        have hf_step : forall k, f (k + 1) <= f k + 1 := by
          intro k; dsimp only [f]
          by_cases hlt : k < b - u
          . rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
            have hs := hstep (u + k) (by omega)
            have hidx : u + (k + 1) = u + k + 1 := by omega
            rw [hidx]; omega
          . rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; omega
        have hf0 : f 0 <= 1 := by dsimp only [f]; simp; exact hu.2.2.1
        have hfT : 1 < f (b - u) := by
          dsimp only [f]; rw [Nat.min_self]
          have hadd : u + (b - u) = b := by omega
          rw [hadd, hb_eq]; omega
        cases discrete_ivt_last f hf_step 1 (b - u) hf0 hfT with | intro kc hkc =>
        let c : Nat := u + kc
        have hcb : c < b := by dsimp only [c]; have := hkc.1; omega
        have hc1 : (pt c).1 = 1 := by
          have h := hkc.2.1; dsimp only [f] at h
          rw [Nat.min_eq_left (by have := hkc.1; omega)] at h; exact h
        have hgt1 : forall v, c < v -> v < b -> 2 <= (pt v).1 := by
          intro v hv1 hv2
          have h := hkc.2.2 (v - u) (by dsimp only [c] at hv1; omega) (by omega)
          dsimp only [f] at h; rw [Nat.min_eq_left (by omega)] at h
          have hadd : u + (v - u) = v := by omega
          rw [hadd] at h; omega
        cases find_crossLR_cycle pt st c b (by omega)
          (fun t ht1 ht2 => hstep t (by omega)) hc1 hb_eq with
        | intro t1 ht1 => cases ht1 with | intro t2 ht2 =>
        have hrec := ih b Side.R hbL (by omega) (And.intro (by rw [hb_eq]; omega)
          (fun _ => Exists.intro b (And.intro (Nat.le_refl b) (And.intro hbL
            (And.intro (by rw [hb_eq]; omega) (fun _ h1 h2 => by omega))))))
        cases hrec with | intro rest hrest =>
        have hac : a <= c := by dsimp only [c]; have := hu.1; omega
        refine Exists.intro (SegChain.stepLR a c t1 t2 b rest) ?_
        exact And.intro rfl (And.intro hac
          (And.intro ht2.1 (And.intro ht2.2.1 (And.intro ht2.2.2.1 (And.intro hbL
            (And.intro (fun t ht1' ht2' => hlt_b t ht1' (by omega))
              (And.intro hc1 (And.intro hb_eq
                (And.intro (fun t ht1' ht2' => And.intro (hgt1 t ht1' ht2')
                    (hlt_b t (by omega) ht2'))
                  (And.intro ht2.2.2.2.1 (And.intro ht2.2.2.2.2.1
                    (And.intro ht2.2.2.2.2.2 hrest))))))))))))
      . refine Exists.intro (SegChain.endL a L) (And.intro rfl (And.intro ha (And.intro rfl ?_)))
        intro t ht1 ht2
        by_cases hle : (pt t).1 <= (V : Int) + 2
        . exact hle
        . exfalso; exact hhitR (Exists.intro t (And.intro ht1 (And.intro ht2 (by omega))))
    | R =>
      by_cases hhitL : exists t, a <= t /\ t <= L /\ (pt t).1 <= 1
      . cases hhitL with | intro t0 ht0 =>
        have hleast := exists_least_nat_le (fun k => (pt (a + k)).1 <= 1) (L - a)
          (Exists.intro (t0 - a) (And.intro (by omega)
            (by
              have hadd : a + (t0 - a) = t0 := by omega
              rw [hadd]; exact ht0.2.2)))
        cases hleast with | intro kb hkb =>
        let b : Nat := a + kb
        have hbL : b <= L := by dsimp only [b]; omega
        have hkb_pos : 1 <= kb := by
          by_cases heq : kb = 0
          . exfalso; have hle := hkb.2.1; rw [heq, Nat.add_zero] at hle
            have hge := hpre.1; omega
          . omega
        have hab : a < b := by dsimp only [b]; omega
        have hb_eq : (pt b).1 = 1 := by
          have hle : (pt b).1 <= 1 := hkb.2.1
          have hprev : Not ((pt (a + (kb - 1))).1 <= 1) := hkb.2.2 (kb - 1) (by omega)
          have hs := hstep (a + (kb - 1)) (by omega)
          have hidx : a + (kb - 1) + 1 = b := by dsimp only [b]; omega
          rw [hidx] at hs; omega
        have hgt_b : forall v, a <= v -> v < b -> 2 <= (pt v).1 := by
          intro v hv1 hv2
          have hnot := hkb.2.2 (v - a) (by dsimp only [b] at hv2; omega)
          have hadd : a + (v - a) = v := by omega
          rw [hadd] at hnot; omega
        cases hpre.2 (Exists.intro t0 ht0) with | intro u hu =>
        have hub : u < b := by
          by_cases hge : b <= u
          . exfalso
            by_cases heq : b = u
            . rw [heq] at hb_eq; have := hu.2.2.1; omega
            . have hge' := hu.2.2.2 b (by omega) (by omega); omega
          . omega
        let f : Nat -> Int := fun k => -(pt (u + min k (b - u))).1
        have hf_step : forall k, f (k + 1) <= f k + 1 := by
          intro k; dsimp only [f]
          by_cases hlt : k < b - u
          . rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
            have hs := hstep (u + k) (by omega)
            have hidx : u + (k + 1) = u + k + 1 := by omega
            rw [hidx]; omega
          . rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; omega
        have hf0 : f 0 <= -((V : Int) + 3) := by dsimp only [f]; simp; have := hu.2.2.1; omega
        have hfT : -((V : Int) + 3) < f (b - u) := by
          dsimp only [f]; rw [Nat.min_self]
          have hadd : u + (b - u) = b := by omega
          rw [hadd, hb_eq]; omega
        cases discrete_ivt_last f hf_step (-((V : Int) + 3)) (b - u) hf0 hfT with | intro kc hkc =>
        let c : Nat := u + kc
        have hcb : c < b := by dsimp only [c]; have := hkc.1; omega
        have hcR : (pt c).1 = (V : Int) + 3 := by
          have h := hkc.2.1; dsimp only [f] at h
          rw [Nat.min_eq_left (by have := hkc.1; omega)] at h; dsimp only [c]; omega
        have hle_c : forall v, c < v -> v < b -> (pt v).1 <= (V : Int) + 2 := by
          intro v hv1 hv2
          have h := hkc.2.2 (v - u) (by dsimp only [c] at hv1; omega) (by omega)
          dsimp only [f] at h; rw [Nat.min_eq_left (by omega)] at h
          have hadd : u + (v - u) = v := by omega
          rw [hadd] at h; omega
        cases find_crossRL_cycle pt st c b (by omega)
          (fun t ht1 ht2 => hstep t (by omega)) hcR hb_eq with
        | intro t1 ht1 => cases ht1 with | intro t2 ht2 =>
        have hrec := ih b Side.L hbL (by omega) (And.intro (by rw [hb_eq]; omega)
          (fun _ => Exists.intro b (And.intro (Nat.le_refl b) (And.intro hbL
            (And.intro (by rw [hb_eq]; omega) (fun _ h1 h2 => by omega))))))
        cases hrec with | intro rest hrest =>
        have hac : a <= c := by dsimp only [c]; have := hu.1; omega
        refine Exists.intro (SegChain.stepRL a c t1 t2 b rest) ?_
        exact And.intro rfl (And.intro hac
          (And.intro ht2.1 (And.intro ht2.2.1 (And.intro ht2.2.2.1 (And.intro hbL
            (And.intro (fun t ht1' ht2' => hgt_b t ht1' (by omega))
              (And.intro hcR (And.intro hb_eq
                (And.intro (fun t ht1' ht2' =>
                    And.intro (hgt_b t (by omega) ht2') (hle_c t ht1' ht2'))
                  (And.intro ht2.2.2.2.1 (And.intro ht2.2.2.2.2.1
                    (And.intro ht2.2.2.2.2.2 hrest))))))))))))
      . refine Exists.intro (SegChain.endR a L) (And.intro rfl (And.intro ha (And.intro rfl ?_)))
        intro t ht1 ht2
        by_cases hge : 2 <= (pt t).1
        . exact hge
        . exfalso; exact hhitL (Exists.intro t (And.intro ht1 (And.intro ht2 (by omega))))

/-- Every finite walk admits a valid `SegChain` starting from `0` on some initial side `Side`. -/
private theorem exists_segChain {V : Nat} (pt : Nat -> Pos) (st : Nat -> Fin V) (L : Nat)
    (hstep : forall t, t < L -> ((pt (t + 1)).1 - (pt t).1).natAbs <= 1) :
    exists (side : Side) (ch : SegChain), SegChainValid pt st L 0 side ch := by
  by_cases hhit : exists t, t <= L /\ ((pt t).1 <= 1 \/ (V : Int) + 3 <= (pt t).1)
  . cases exists_least_nat_le (fun t => (pt t).1 <= 1 \/ (V : Int) + 3 <= (pt t).1) L hhit with
    | intro t0 ht0 =>
      have hmid : forall v, v < t0 -> 2 <= (pt v).1 /\ (pt v).1 <= (V : Int) + 2 := by
        intro v hv
        have hnot := ht0.2.2 v hv
        omega
      cases ht0.2.1 with
      | inl hL =>
        have h0le : (pt 0).1 <= (V : Int) + 2 := by
          by_cases hz : t0 = 0
          . rw [hz] at hL; omega
          . exact (hmid 0 (by omega)).2
        cases exists_segChain_aux pt st L hstep L 0 Side.L (Nat.zero_le L) (by omega)
          (And.intro h0le (fun _ => Exists.intro t0 (And.intro (Nat.zero_le t0) (And.intro ht0.1
            (And.intro hL (fun v _ hv => (hmid v hv).2)))))) with
        | intro ch hch => exact Exists.intro Side.L (Exists.intro ch hch)
      | inr hR =>
        have h0ge : 2 <= (pt 0).1 := by
          by_cases hz : t0 = 0
          . rw [hz] at hR; omega
          . exact (hmid 0 (by omega)).1
        cases exists_segChain_aux pt st L hstep L 0 Side.R (Nat.zero_le L) (by omega)
          (And.intro h0ge (fun _ => Exists.intro t0 (And.intro (Nat.zero_le t0) (And.intro ht0.1
            (And.intro hR (fun v _ hv => (hmid v hv).1)))))) with
        | intro ch hch => exact Exists.intro Side.R (Exists.intro ch hch)
  . have hmid : forall t, t <= L -> (pt t).1 <= (V : Int) + 2 := by
      intro t ht
      by_cases hle : (pt t).1 <= (V : Int) + 2
      . exact hle
      . exfalso; exact hhit (Exists.intro t (And.intro ht (Or.inr (by omega))))
    refine Exists.intro Side.L (Exists.intro (SegChain.endL 0 L)
      (And.intro rfl (And.intro (Nat.zero_le L) (And.intro rfl (fun t _ ht => hmid t ht)))))

/-- Vertical slope increment `(C / |dx|) * dy` contributed by pumping a crossing cycle `[t1, t2]`. -/
private def deltaSlope (C : Nat) (pt : Nat -> Pos) (t1 t2 : Nat) : Int :=
  ((C / ((pt t2).1 - (pt t1).1).natAbs : Nat) : Int) * ((pt t2).2 - (pt t1).2)

/-- List of vertical slopes of all left-anchored stays in a `SegChain`. -/
private def leftSlopes (C : Nat) (pt : Nat -> Pos) (curS : Int) : SegChain -> List Int
  | SegChain.endL _ _ => [curS]
  | SegChain.endR _ _ => []
  | SegChain.stepLR _ _ t1 t2 _ rest =>
      curS :: leftSlopes C pt (curS + deltaSlope C pt t1 t2) rest
  | SegChain.stepRL _ _ t1 t2 _ rest =>
      leftSlopes C pt (curS + deltaSlope C pt t1 t2) rest

/-- All shifted y-coordinates within vertical radius `1` of `pt t` for `a <= t <= a + len`. -/
private def spanYs (pt : Nat -> Pos) (a : Nat) : Nat -> Int -> List Int
  | 0, yOff => [(pt a).2 - 1 + yOff, (pt a).2 + yOff, (pt a).2 + 1 + yOff]
  | len + 1, yOff =>
      ((pt a).2 - 1 + yOff) :: ((pt a).2 + yOff) :: ((pt a).2 + 1 + yOff) ::
        spanYs pt (a + 1) len yOff

/-- Length of `spanYs` is `3 * (len + 1)`, independent of `yOff`. -/
private theorem spanYs_length (pt : Nat -> Pos) :
    forall (len a : Nat) (yOff : Int), (spanYs pt a len yOff).length = 3 * (len + 1) := by
  intro len
  induction len with
  | zero => intro _ _; rfl
  | succ len ih =>
    intro a yOff
    dsimp only [spanYs, List.length_cons]
    rw [ih (a + 1) yOff]; omega

/-- Membership of `(pt t).2 + dy + yOff` in `spanYs` for `a <= t <= a + len` and `dy in {-1, 0, 1}`. -/
private theorem mem_spanYs (pt : Nat -> Pos) :
    forall (len a t : Nat) (yOff dy : Int),
      a <= t -> t <= a + len -> (dy = -1 \/ dy = 0 \/ dy = 1) ->
      Membership.mem (spanYs pt a len yOff) ((pt t).2 + dy + yOff) := by
  intro len
  induction len with
  | zero =>
    intro a t yOff dy h1 h2 hdy
    have hteq : t = a := by omega
    subst hteq
    dsimp only [spanYs]
    cases hdy with
    | inl hm1 =>
      subst hm1
      have heq : (pt t).2 + -1 + yOff = (pt t).2 - 1 + yOff := by omega
      rw [heq]; exact List.Mem.head _
    | inr h01 =>
      cases h01 with
      | inl h0 =>
        subst h0
        have heq : (pt t).2 + 0 + yOff = (pt t).2 + yOff := by omega
        rw [heq]; exact List.Mem.tail _ (List.Mem.head _)
      | inr h1' =>
        subst h1'; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | succ len ih =>
    intro a t yOff dy h1 h2 hdy
    by_cases hta : t = a
    . subst hta
      dsimp only [spanYs]
      cases hdy with
      | inl hm1 =>
        subst hm1
        have heq : (pt t).2 + -1 + yOff = (pt t).2 - 1 + yOff := by omega
        rw [heq]; exact List.Mem.head _
      | inr h01 =>
        cases h01 with
        | inl h0 =>
          subst h0
          have heq : (pt t).2 + 0 + yOff = (pt t).2 + yOff := by omega
          rw [heq]; exact List.Mem.tail _ (List.Mem.head _)
        | inr h1' =>
          subst h1'; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    . dsimp only [spanYs]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (ih (a + 1) t yOff dy (by omega) (by omega) hdy)))

/-- List of all forbidden right-exit y-coordinates across every right stay in a `SegChain`. -/
private def badRightYs (C m : Nat) (pt : Nat -> Pos) (curS : Int) : SegChain -> List Int
  | SegChain.endL _ _ => []
  | SegChain.endR a b => spanYs pt a (b - a) ((m : Int) * curS)
  | SegChain.stepLR _ _ t1 t2 _ rest =>
      badRightYs C m pt (curS + deltaSlope C pt t1 t2) rest
  | SegChain.stepRL a c t1 t2 _ rest =>
      spanYs pt a (c - a) ((m : Int) * curS) ++
        badRightYs C m pt (curS + deltaSlope C pt t1 t2) rest

/-- Exact `m`-independent length of `badRightYs`. -/
private def badRightCount : SegChain -> Nat
  | SegChain.endL _ _ => 0
  | SegChain.endR a b => 3 * (b - a + 1)
  | SegChain.stepLR _ _ _ _ _ rest => badRightCount rest
  | SegChain.stepRL a c _ _ _ rest => 3 * (c - a + 1) + badRightCount rest

/-- `(badRightYs C m pt curS ch).length = badRightCount ch` for every `m` and `curS`. -/
private theorem badRightYs_length (C m : Nat) (pt : Nat -> Pos) :
    forall (ch : SegChain) (curS : Int),
      (badRightYs C m pt curS ch).length = badRightCount ch := by
  intro ch
  induction ch with
  | endL _ _ => intro _; rfl
  | endR a b => intro curS; dsimp only [badRightYs, badRightCount]; exact spanYs_length pt (b - a) a _
  | stepLR _ _ t1 t2 _ rest ih =>
    intro curS; dsimp only [badRightYs, badRightCount]; exact ih _
  | stepRL a c t1 t2 _ rest ih =>
    intro curS; dsimp only [badRightYs, badRightCount]
    rw [List.length_append, spanYs_length pt (c - a) a _, ih _]

/-- Maximum `|y|` coordinate visited along `pt 0 .. pt L`. -/
private def maxWalkY (pt : Nat -> Pos) : Nat -> Nat
  | 0 => (pt 0).2.natAbs
  | k + 1 => max (maxWalkY pt k) (pt (k + 1)).2.natAbs

/-- Every index `t <= L` has `(pt t).2.natAbs <= maxWalkY pt L`. -/
private theorem le_maxWalkY (pt : Nat -> Pos) :
    forall (L t : Nat), t <= L -> (pt t).2.natAbs <= maxWalkY pt L := by
  intro L
  induction L with
  | zero =>
    intro t ht
    have h0 : t = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ L ih =>
    intro t ht
    dsimp only [maxWalkY]
    by_cases hle : t <= L
    . exact Nat.le_trans (ih t hle) (Nat.le_max_left _ _)
    . have hteq : t = L + 1 := by omega
      subst hteq; exact Nat.le_max_right _ _

/-- Helper: every `Dir5` has `dx, dy in {-1, 0, 1}`. -/
private theorem dir5_vec_bounds (d : Dir5) :
    (d.vec.1 = -1 \/ d.vec.1 = 0 \/ d.vec.1 = 1) /\
    (d.vec.2 = -1 \/ d.vec.2 = 0 \/ d.vec.2 = 1) := by
  cases d <;> simp [Dir5.vec]

/-- Helper: 5-neighbor agreement on a left-anchored point (`px <= V + 2`, shift `(0, m * s)`). -/
private theorem agree_left_nb {V m C Ymax : Nat} {isEnt isExit : Int -> Bool}
    {allL : List Int} {s : Int} {p : Pos} (d : Dir5)
    (hC : 1 <= C) (hm : Ymax + 2 <= m) (hs : Membership.mem allL s)
    (hEnt_iff : forall z : Int, isEnt z = true <-> exists s', Membership.mem allL s' /\ (m : Int) * s' = z)
    (hpx : p.1 <= (V : Int) + 2) (hpy : p.2.natAbs <= Ymax) :
    corridorCfg (V + 4 + m * C) isEnt isExit (posAdd (posAdd p (0, (m : Int) * s)) d.vec) =
    corridorCfg (V + 4) (fun z => decide (z = 0)) (fun _ => false) (posAdd p d.vec) := by
  have hdb := dir5_vec_bounds d
  cases p with | mk px py =>
  cases hdv : d.vec with | mk dx dy =>
  rw [hdv] at hdb
  have hpos1 : posAdd (posAdd (px, py) (0, (m : Int) * s)) (dx, dy) =
      (px + dx, py + dy + (m : Int) * s) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  have hpos2 : posAdd (px, py) (dx, dy) = (px + dx, py + dy) := rfl
  rw [hpos1, hpos2]
  unfold corridorCfg
  dsimp only
  by_cases hneg : px + dx < 0
  . simp only [hneg, true_or, ite_true]
  . have hle1 : Not (px + dx < 0 \/ ((V + 4 + m * C : Nat) : Int) < px + dx) := by
      have hmC : 1 <= m * C := by
        have := Nat.mul_le_mul (show 1 <= m by omega) hC; omega
      omega
    have hle2 : Not (px + dx < 0 \/ ((V + 4 : Nat) : Int) < px + dx) := by omega
    have hneW1 : Not (px + dx = ((V + 4 + m * C : Nat) : Int) /\ isExit (py + dy + (m : Int) * s) = true) := by
      omega
    have hneW2 : Not (px + dx = ((V + 4 : Nat) : Int) /\ false = true) := by intro h; cases h.2
    simp only [hle1, hle2, hneW1, hneW2, ite_false]
    by_cases hx0 : px + dx = 0
    . rw [hx0]
      by_cases hy0 : py + dy = 0
      . have h1 : isEnt (py + dy + (m : Int) * s) = true :=
          (hEnt_iff _).mpr (Exists.intro s (And.intro hs (by omega)))
        have h2 : decide (py + dy = 0) = true := by rw [hy0]; rfl
        simp only [h1, h2, and_self, ite_true]
      . have h1 : Not (isEnt (py + dy + (m : Int) * s) = true) := by
          intro htr
          cases (hEnt_iff _).mp htr with | intro s' hs' =>
          by_cases hss : s' = s
          . subst hss; apply hy0; omega
          . have hdiff : (py + dy) = (m : Int) * (s' - s) := by
              rw [Int.mul_sub]; have := hs'.2; omega
            have hge1 : 1 <= (s' - s).natAbs := by omega
            have hmul : m * 1 <= m * (s' - s).natAbs := Nat.mul_le_mul_left m hge1
            have habs : (py + dy).natAbs = m * (s' - s).natAbs := by
              rw [hdiff, Int.natAbs_mul]; simp
            have hpy_bd : (py + dy).natAbs <= Ymax + 1 := by
              cases hdb.2 with
              | inl h => omega
              | inr h => cases h with | inl h => omega | inr h => omega
            omega
        have h2 : Not (decide (py + dy = 0) = true) := by
          intro hd; exact hy0 (of_decide_eq_true hd)
        simp only [true_and, h1, h2]
    . have hc1 : Not (px + dx = 0 /\ isEnt (py + dy + (m : Int) * s) = true) := fun h => hx0 h.1
      have hc2 : Not (px + dx = 0 /\ decide (py + dy = 0) = true) := fun h => hx0 h.1
      simp only [hc1, hc2, ite_false]

/-- Helper: 5-neighbor agreement on a right-anchored point (`2 <= px`, shift `(m * C, m * s)`). -/
private theorem agree_right_nb {V m C : Nat} {isEnt isExit : Int -> Bool}
    {s : Int} {p : Pos} (d : Dir5)
    (hpx : 2 <= p.1)
    (hExit_false : forall dy : Int, (dy = -1 \/ dy = 0 \/ dy = 1) ->
      isExit (p.2 + dy + (m : Int) * s) = false) :
    corridorCfg (V + 4 + m * C) isEnt isExit
      (posAdd (posAdd p (((m * C : Nat) : Int), (m : Int) * s)) d.vec) =
    corridorCfg (V + 4) (fun z => decide (z = 0)) (fun _ => false) (posAdd p d.vec) := by
  have hdb := dir5_vec_bounds d
  cases p with | mk px py =>
  cases hdv : d.vec with | mk dx dy =>
  rw [hdv] at hdb
  have hpos1 : posAdd (posAdd (px, py) (((m * C : Nat) : Int), (m : Int) * s)) (dx, dy) =
      (px + dx + ((m * C : Nat) : Int), py + dy + (m : Int) * s) := by
    apply Prod.ext <;> simp only [posAdd] <;> omega
  have hpos2 : posAdd (px, py) (dx, dy) = (px + dx, py + dy) := rfl
  rw [hpos1, hpos2]
  unfold corridorCfg
  have hgt0 : 1 <= px + dx := by
    cases hdb.1 with
    | inl h => omega
    | inr h => cases h with | inl h => omega | inr h => omega
  by_cases hgtW : ((V + 4 : Nat) : Int) < px + dx
  . have hout1 : px + dx + ((m * C : Nat) : Int) < 0 \/
        ((V + 4 + m * C : Nat) : Int) < px + dx + ((m * C : Nat) : Int) := Or.inr (by omega)
    have hout2 : px + dx < 0 \/ ((V + 4 : Nat) : Int) < px + dx := Or.inr hgtW
    simp only [hout1, hout2, ite_true]
  . have hin1 : Not (px + dx + ((m * C : Nat) : Int) < 0 \/
        ((V + 4 + m * C : Nat) : Int) < px + dx + ((m * C : Nat) : Int)) := by omega
    have hin2 : Not (px + dx < 0 \/ ((V + 4 : Nat) : Int) < px + dx) := by omega
    have hne01 : Not (px + dx + ((m * C : Nat) : Int) = 0 /\ isEnt (py + dy + (m : Int) * s) = true) := by
      omega
    have hne02 : Not (px + dx = 0 /\ decide (py + dy = 0) = true) := by omega
    have hneW1 : Not (px + dx + ((m * C : Nat) : Int) = ((V + 4 + m * C : Nat) : Int) /\
        isExit (py + dy + (m : Int) * s) = true) := by
      intro h; have hf := hExit_false dy hdb.2; rw [hf] at h; cases h.2
    have hneW2 : Not (px + dx = ((V + 4 : Nat) : Int) /\ false = true) := by intro h; cases h.2
    simp only [hin1, hin2, hne01, hne02, hneW1, hneW2, ite_false]

/-- Helper: interior corridor agreement whenever `1 <= px < V + 4` and `0 <= xOff <= m * C`. -/
private theorem agree_interior {V m C : Nat} {isEnt isExit : Int -> Bool}
    {p : Pos} {xOff yOff : Int}
    (hp1 : 1 <= p.1) (hp2 : p.1 <= (V : Int) + 3)
    (hx1 : 0 <= xOff) (hx2 : xOff <= ((m * C : Nat) : Int)) :
    corridorCfg (V + 4 + m * C) isEnt isExit (posAdd p (xOff, yOff)) =
    corridorCfg (V + 4) (fun z => decide (z = 0)) (fun _ => false) p := by
  cases p with | mk px py =>
  dsimp only at hp1 hp2
  unfold corridorCfg posAdd
  have h1 : Not (px + xOff < 0 \/ ((V + 4 + m * C : Nat) : Int) < px + xOff) := by omega
  have h2 : Not (px + xOff = 0 /\ isEnt (py + yOff) = true) := by omega
  have h3 : Not (px + xOff = ((V + 4 + m * C : Nat) : Int) /\ isExit (py + yOff) = true) := by omega
  have h4 : Not (px < 0 \/ ((V + 4 : Nat) : Int) < px) := by omega
  have h5 : Not (px = 0 /\ decide (py = 0) = true) := by omega
  have h6 : Not (px = ((V + 4 : Nat) : Int) /\ false = true) := by omega
  simp only [h1, h2, h3, h4, h5, h6, ite_false]

/-- Helper: shift offset of a side and slope. -/
private def sideOffset (m C : Nat) (side : Side) (s : Int) : Pos :=
  match side with
  | Side.L => (0, (m : Int) * s)
  | Side.R => (((m * C : Nat) : Int), (m : Int) * s)

/-- Build the pumped rejecting walk along a valid `SegChain` on `y = corridorCfg (V + 4 + m * C) isEnt isExit`,
preserving all five neighbor symbols at the final dead-end position `pt L`. -/
private theorem segChain_pump_walk {A : AltPWA (Fin 3)} {L m Ymax : Nat}
    {pt : Nat -> Pos} {st : Nat -> Fin A.numStates}
    {isEnt isExit : Int -> Bool} {allL : List Int} {allBadR : List Int}
    (hlab : forall t, t <= L ->
      A.label (st t) = corridorCfg (A.numStates + 4) (fun z => decide (z = 0)) (fun _ => false) (pt t))
    (hstep : forall t, t < L -> exists d : Dir5,
      A.edge (st t) (st (t + 1)) d = true /\ pt (t + 1) = posAdd (pt t) d.vec)
    (hYmax : forall t, t <= L -> (pt t).2.natAbs <= Ymax)
    (hm : Ymax + 2 <= m)
    (hEnt_iff : forall z : Int, isEnt z = true <-> exists s', Membership.mem allL s' /\ (m : Int) * s' = z)
    (hExit_avoid : forall y : Int, Membership.mem allBadR y -> isExit y = false) :
    forall (ch : SegChain) (a : Nat) (side : Side) (curS : Int),
      SegChainValid pt st L a side ch ->
      (forall s, Membership.mem (leftSlopes (natFact A.numStates) pt curS ch) s ->
        Membership.mem allL s) ->
      (forall y, Membership.mem (badRightYs (natFact A.numStates) m pt curS ch) y ->
        Membership.mem allBadR y) ->
      exists (endOff : Pos) (w : List (Prod Pos (Fin A.numStates))),
        FiniteWalk A (corridorCfg (A.numStates + 4 + m * natFact A.numStates) isEnt isExit)
          (posAdd (pt a) (sideOffset m (natFact A.numStates) side curS)) (st a)
          (posAdd (pt L) endOff) (st L) w /\
        (forall d : Dir5,
          corridorCfg (A.numStates + 4 + m * natFact A.numStates) isEnt isExit
            (posAdd (posAdd (pt L) endOff) d.vec) =
          corridorCfg (A.numStates + 4) (fun z => decide (z = 0)) (fun _ => false)
            (posAdd (pt L) d.vec)) := by
  let V : Nat := A.numStates
  let C : Nat := natFact V
  let xn := corridorCfg (V + 4) (fun z => decide (z = 0)) (fun _ => false)
  let yn := corridorCfg (V + 4 + m * C) isEnt isExit
  have hC : 1 <= C := natFact_pos V
  intro ch
  induction ch with
  | endL a' b' =>
    intro a side curS hval hLsub _
    cases side with
    | R => exact False.elim hval
    | L =>
      have ha' := hval.1; have haL : a <= L := by rw [<- hval.2.2.1]; exact hval.2.1
      have hxs := hval.2.2.2
      have hcur_mem : Membership.mem allL curS := hLsub curS (List.Mem.head _)
      have hagree : forall t, a <= t -> t <= L -> yn (posAdd (pt t) (0, (m : Int) * curS)) = xn (pt t) := by
        intro t ht1 ht2
        have hnb := agree_left_nb (V := V) (m := m) (C := C) (Ymax := Ymax) (isEnt := isEnt)
          (isExit := isExit) (allL := allL) (s := curS) (p := pt t) Dir5.stay
          hC hm hcur_mem hEnt_iff (hxs t ht1 ht2) (hYmax t ht2)
        simpa [Dir5.vec, posAdd_zero] using hnb
      have hw := indexed_shift_walk hlab hstep (0, (m : Int) * curS) (L - a) a (by omega)
        (fun t h1 h2 => hagree t h1 (by omega))
      have hadd : a + (L - a) = L := by omega
      rw [hadd] at hw
      cases hw with | intro w hw =>
      refine Exists.intro (0, (m : Int) * curS) (Exists.intro w (And.intro hw ?_))
      intro d
      exact agree_left_nb (V := V) (m := m) (C := C) (Ymax := Ymax) (isEnt := isEnt)
        (isExit := isExit) (allL := allL) (s := curS) (p := pt L) d
        hC hm hcur_mem hEnt_iff (hxs L haL (Nat.le_refl L)) (hYmax L (Nat.le_refl L))
  | endR a' b' =>
    intro a side curS hval _ hRsub
    cases side with
    | L => exact False.elim hval
    | R =>
      have ha' := hval.1; have hb' := hval.2.2.1
      have haL : a <= L := by rw [<- hb']; exact hval.2.1
      have hxs := hval.2.2.2
      have hExit_f : forall t, a <= t -> t <= L -> forall dy : Int,
          (dy = -1 \/ dy = 0 \/ dy = 1) -> isExit ((pt t).2 + dy + (m : Int) * curS) = false := by
        intro t ht1 ht2 dy hdy
        apply hExit_avoid
        apply hRsub
        dsimp only [badRightYs]; rw [ha', hb']
        exact mem_spanYs pt (L - a) a t ((m : Int) * curS) dy ht1 (by omega) hdy
      have hagree : forall t, a <= t -> t <= L ->
          yn (posAdd (pt t) (((m * C : Nat) : Int), (m : Int) * curS)) = xn (pt t) := by
        intro t ht1 ht2
        have hnb := agree_right_nb (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
          (s := curS) (p := pt t) Dir5.stay (hxs t ht1 ht2) (hExit_f t ht1 ht2)
        simpa [Dir5.vec, posAdd_zero] using hnb
      have hw := indexed_shift_walk hlab hstep (((m * C : Nat) : Int), (m : Int) * curS)
        (L - a) a (by omega) (fun t h1 h2 => hagree t h1 (by omega))
      have hadd : a + (L - a) = L := by omega
      rw [hadd] at hw
      cases hw with | intro w hw =>
      refine Exists.intro (((m * C : Nat) : Int), (m : Int) * curS) (Exists.intro w (And.intro hw ?_))
      intro d
      exact agree_right_nb (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
        (s := curS) (p := pt L) d (hxs L haL (Nat.le_refl L)) (hExit_f L haL (Nat.le_refl L))
  | stepLR a' c t1 t2 b rest ih =>
    intro a side curS hval hLsub hRsub
    cases side with
    | R => exact False.elim hval
    | L =>
      have ha' := hval.1; have hac := hval.2.1; have hct1 := hval.2.2.1
      have ht12 := hval.2.2.2.1; have ht2b := hval.2.2.2.2.1; have hbL := hval.2.2.2.2.2.1
      have hstay := hval.2.2.2.2.2.2.1
      have hc1 := hval.2.2.2.2.2.2.2.1; have hbR := hval.2.2.2.2.2.2.2.2.1
      have hmid := hval.2.2.2.2.2.2.2.2.2.1
      have hcy := hval.2.2.2.2.2.2.2.2.2.2.1
      have hdx1 := hval.2.2.2.2.2.2.2.2.2.2.2.1
      have hdxV := hval.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hrest := hval.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hcur_mem : Membership.mem allL curS := hLsub curS (List.Mem.head _)
      let nextS : Int := curS + deltaSlope C pt t1 t2
      -- 1. Walk `[a, t1]` shifted by `(0, m * curS)`.
      have hw1_ex := indexed_shift_walk hlab hstep (0, (m : Int) * curS) (t1 - a) a (by omega)
        (by
          intro t ht1' ht2'
          by_cases htc : t <= c
          . have hnb := agree_left_nb (V := V) (m := m) (C := C) (Ymax := Ymax) (isEnt := isEnt)
              (isExit := isExit) (allL := allL) (s := curS) (p := pt t) Dir5.stay
              hC hm hcur_mem hEnt_iff (hstay t ht1' htc) (hYmax t (by omega))
            simpa [Dir5.vec, posAdd_zero] using hnb
          . have hm' := hmid t (by omega) (by omega)
            exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
              (by omega) (by omega) (by omega) (by omega))
      have ha1 : a + (t1 - a) = t1 := by omega
      rw [ha1] at hw1_ex
      cases hw1_ex with | intro w1 hw1 =>
      -- 2. Pump cycle `[t1, t2]` `R = m * (C / dx)` times.
      let dx : Nat := ((pt t2).1 - (pt t1).1).natAbs
      let q : Nat := C / dx
      let R : Nat := m * q
      have hdx_eq : (dx : Int) = (pt t2).1 - (pt t1).1 := by dsimp only [dx]; omega
      have hdx_mul : dx * q = C := mul_div_natFact V dx (by omega) (by omega)
      have hRdx : R * dx = m * C := by
        dsimp only [R]; rw [Nat.mul_assoc, Nat.mul_comm q dx, hdx_mul]
      have hw2_ex := indexed_pump_cycle hlab hstep (by omega) (by omega) hcy
        (0, (m : Int) * curS) R
        (by
          intro r t hr ht1' ht2'
          have hm' := hmid t (by omega) (by omega)
          have hpos : posAdd (0, (m : Int) * curS) (posScale (r : Int) (posSub (pt t2) (pt t1))) =
              (((r * dx : Nat) : Int), (m : Int) * curS + (r : Int) * ((pt t2).2 - (pt t1).2)) := by
            apply Prod.ext
            . simp only [posAdd, posScale, posSub]; rw [<- hdx_eq, Int.zero_add, <- Int.natCast_mul]
            . rfl
          rw [hpos]
          have hle_mC : r * dx <= m * C := by
            rw [<- hRdx]; exact Nat.mul_le_mul_right dx (by omega)
          exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
            (by omega) (by omega) (by omega) (by omega))
        (by
          have hm' := hmid t1 hct1 (by omega)
          exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
            (by omega) (by omega) (by omega) (by omega))
      have hend2 : posAdd (0, (m : Int) * curS) (posScale (R : Int) (posSub (pt t2) (pt t1))) =
          (((m * C : Nat) : Int), (m : Int) * nextS) := by
        simp only [posAdd, posScale, posSub, Prod.mk.injEq]
        refine And.intro ?_ ?_
        . rw [<- hdx_eq]
          have h1 : (R : Int) * (dx : Int) = ((R * dx : Nat) : Int) := by
            exact (Int.natCast_mul R dx).symm
          rw [Int.zero_add, h1, hRdx]
        . dsimp only [nextS, deltaSlope, R, q, dx]
          rw [Int.mul_add, Int.natCast_mul, Int.mul_assoc]
      rw [hend2] at hw2_ex
      cases hw2_ex with | intro w2 hw2 =>
      -- 3. Walk `[t1, b]` shifted by `(m * C, m * nextS)`.
      have hw3_ex := indexed_shift_walk hlab hstep (((m * C : Nat) : Int), (m : Int) * nextS)
        (b - t1) t1 (by omega)
        (by
          intro t ht1' ht2'
          by_cases htb : t < b
          . have hm' := hmid t (by omega) htb
            exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
              (by omega) (by omega) (by omega) (by omega)
          . have hteq : t = b := by omega
            subst hteq
            exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
              (by rw [hbR]; omega) (by rw [hbR]; omega) (by omega) (by omega))
      have ha3 : t1 + (b - t1) = b := by omega
      rw [ha3] at hw3_ex
      cases hw3_ex with | intro w3 hw3 =>
      -- 4. Recurse on `rest` from `(b, Side.R, nextS)`.
      have hrec := ih b Side.R nextS hrest
        (fun s hs => hLsub s (List.Mem.tail _ hs))
        (fun y hy => hRsub y hy)
      cases hrec with | intro endOff hEnd => cases hEnd with | intro w4 hw4 =>
      cases finiteWalk_append hw1 hw2 with | intro w12 hw12 =>
      cases finiteWalk_append hw12 hw3 with | intro w123 hw123 =>
      cases finiteWalk_append hw123 hw4.1 with | intro wAll hwAll =>
      exact Exists.intro endOff (Exists.intro wAll (And.intro hwAll hw4.2))
  | stepRL a' c t1 t2 b rest ih =>
    intro a side curS hval hLsub hRsub
    cases side with
    | L => exact False.elim hval
    | R =>
      have ha' := hval.1; have hac := hval.2.1; have hct1 := hval.2.2.1
      have ht12 := hval.2.2.2.1; have ht2b := hval.2.2.2.2.1; have hbL := hval.2.2.2.2.2.1
      have hstay := hval.2.2.2.2.2.2.1
      have hcR := hval.2.2.2.2.2.2.2.1; have hb1 := hval.2.2.2.2.2.2.2.2.1
      have hmid := hval.2.2.2.2.2.2.2.2.2.1
      have hcy := hval.2.2.2.2.2.2.2.2.2.2.1
      have hdx1 := hval.2.2.2.2.2.2.2.2.2.2.2.1
      have hdxV := hval.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hrest := hval.2.2.2.2.2.2.2.2.2.2.2.2.2
      let nextS : Int := curS + deltaSlope C pt t1 t2
      have hExit_f : forall t, a <= t -> t <= c -> forall dy : Int,
          (dy = -1 \/ dy = 0 \/ dy = 1) -> isExit ((pt t).2 + dy + (m : Int) * curS) = false := by
        intro t ht1' ht2' dy hdy
        apply hExit_avoid
        apply hRsub
        dsimp only [badRightYs]; rw [ha']
        exact List.mem_append_left _ (mem_spanYs pt (c - a) a t ((m : Int) * curS) dy ht1' (by omega) hdy)
      -- 1. Walk `[a, t1]` shifted by `(m * C, m * curS)`.
      have hw1_ex := indexed_shift_walk hlab hstep (((m * C : Nat) : Int), (m : Int) * curS)
        (t1 - a) a (by omega)
        (by
          intro t ht1' ht2'
          by_cases htc : t <= c
          . have hnb := agree_right_nb (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
              (s := curS) (p := pt t) Dir5.stay (hstay t ht1' htc) (hExit_f t ht1' htc)
            simpa [Dir5.vec, posAdd_zero] using hnb
          . have hm' := hmid t (by omega) (by omega)
            exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
              (by omega) (by omega) (by omega) (by omega))
      have ha1 : a + (t1 - a) = t1 := by omega
      rw [ha1] at hw1_ex
      cases hw1_ex with | intro w1 hw1 =>
      -- 2. Pump cycle `[t1, t2]` `R = m * (C / dx)` times leftward (`dx = (pt t1).1 - (pt t2).1`).
      let dx : Nat := ((pt t2).1 - (pt t1).1).natAbs
      let q : Nat := C / dx
      let R : Nat := m * q
      have hdx_eq : (pt t2).1 - (pt t1).1 = -(dx : Int) := by dsimp only [dx]; omega
      have hdx_mul : dx * q = C := mul_div_natFact V dx (by omega) (by omega)
      have hRdx : R * dx = m * C := by
        dsimp only [R]; rw [Nat.mul_assoc, Nat.mul_comm q dx, hdx_mul]
      have hw2_ex := indexed_pump_cycle hlab hstep (by omega) (by omega) hcy
        (((m * C : Nat) : Int), (m : Int) * curS) R
        (by
          intro r t hr ht1' ht2'
          have hm' := hmid t (by omega) (by omega)
          have hle_mC : r * dx <= m * C := by
            rw [<- hRdx]; exact Nat.mul_le_mul_right dx (by omega)
          have hpos : posAdd (((m * C : Nat) : Int), (m : Int) * curS)
              (posScale (r : Int) (posSub (pt t2) (pt t1))) =
              (((m * C : Nat) : Int) - ((r * dx : Nat) : Int),
               (m : Int) * curS + (r : Int) * ((pt t2).2 - (pt t1).2)) := by
            apply Prod.ext
            . simp only [posAdd, posScale, posSub]
              rw [hdx_eq, Int.mul_neg, <- Int.natCast_mul]; omega
            . rfl
          rw [hpos]
          exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
            (by omega) (by omega) (by omega) (by omega))
        (by
          have hm' := hmid t1 hct1 (by omega)
          exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
            (by omega) (by omega) (by omega) (by omega))
      have hend2 : posAdd (((m * C : Nat) : Int), (m : Int) * curS)
          (posScale (R : Int) (posSub (pt t2) (pt t1))) =
          (0, (m : Int) * nextS) := by
        simp only [posAdd, posScale, posSub, Prod.mk.injEq]
        refine And.intro ?_ ?_
        . rw [hdx_eq, Int.mul_neg, <- Int.natCast_mul, hRdx]; omega
        . dsimp only [nextS, deltaSlope, R, q, dx]
          rw [Int.mul_add, Int.natCast_mul, Int.mul_assoc]
      rw [hend2] at hw2_ex
      cases hw2_ex with | intro w2 hw2 =>
      -- 3. Walk `[t1, b]` shifted by `(0, m * nextS)`.
      have hw3_ex := indexed_shift_walk hlab hstep (0, (m : Int) * nextS)
        (b - t1) t1 (by omega)
        (by
          intro t ht1' ht2'
          by_cases htb : t < b
          . have hm' := hmid t (by omega) htb
            exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
              (by omega) (by omega) (by omega) (by omega)
          . have hteq : t = b := by omega
            subst hteq
            exact agree_interior (V := V) (m := m) (C := C) (isEnt := isEnt) (isExit := isExit)
              (by rw [hb1]; omega) (by rw [hb1]; omega) (by omega) (by omega))
      have ha3 : t1 + (b - t1) = b := by omega
      rw [ha3] at hw3_ex
      cases hw3_ex with | intro w3 hw3 =>
      -- 4. Recurse on `rest` from `(b, Side.L, nextS)`.
      have hrec := ih b Side.L nextS hrest hLsub
        (fun y hy => hRsub y (List.mem_append_right _ hy))
      cases hrec with | intro endOff hEnd => cases hEnd with | intro w4 hw4 =>
      cases finiteWalk_append hw1 hw2 with | intro w12 hw12 =>
      cases finiteWalk_append hw12 hw3 with | intro w123 hw123 =>
      cases finiteWalk_append hw123 hw4.1 with | intro wAll hwAll =>
      exact Exists.intro endOff (Exists.intro wAll (And.intro hwAll hw4.2))

/-- Proposition 21 (Hellouin de Menibus and Perrotin, STACS 2025): the closed cone labyrinth
subshift `X_cl_closed` does not belong to `Pi_1`. -/
theorem prop21_cl_xcl_not_in_pi1 : Not (InPi1 X_cl_closed) := by
  intro hPi
  cases hPi with | intro A hA =>
  have hFa : IsPi1PWA A := hA.1
  have hAcc : forall x, X_cl_closed x <-> Accepts A x := hA.2
  let V : Nat := A.numStates
  let xn : Config2D (Fin 3) := corridorCfg (V + 4) (fun z => decide (z = 0)) (fun _ => false)
  have hxn_not_in : Not (X_cl_closed xn) := by
    intro hcl
    have hent : xn (posAdd (0, 0) (-1, 0)) = symHash /\ xn (0, 0) = symOne := by
      refine And.intro ?_ ?_
      . dsimp only [xn, corridorCfg, posAdd]
        have hl : ((0 : Int) + -1 < 0) \/ ((V + 4 : Nat) : Int) < (0 : Int) + -1 := Or.inl (by omega)
        simp only [hl, ite_true]
      . dsimp only [xn, corridorCfg]
        have hn : Not ((0 : Int) < 0 \/ ((V + 4 : Nat) : Int) < 0) := by omega
        simp only [hn, decide_true, and_self, ite_false, ite_true]
    cases hcl.2 (0, 0) hent.1 hent.2 with
    | inl hfin =>
      cases hfin with | intro L hL => cases hL with | intro path hpath =>
      have h1 := hpath.2.2.2.2.1
      have h2 := hpath.2.2.2.2.2
      dsimp only [xn, corridorCfg] at h1 h2
      by_cases hout : (path L).1 < 0 \/ ((V + 4 : Nat) : Int) < (path L).1
      . simp only [hout, ite_true] at h1; cases h1
      . simp only [hout, ite_false] at h1
        by_cases h0 : (path L).1 = 0 /\ decide ((path L).2 = 0) = true
        . have hbd := coneStep_path_bounds path (0, 0) L hpath.2.1 hpath.2.2.1 L (Nat.le_refl L)
          have := hbd.1; have := hpath.1; have := h0.1; omega
        . have hneW : Not ((path L).1 = ((V + 4 : Nat) : Int) /\ false = true) :=
            fun h => by cases h.2
          simp only [h0, hneW, ite_false] at h1; cases h1
    | inr hinf =>
      cases hinf with | intro path hpath =>
      have hbd := coneStep_path_bounds path (0, 0) (V + 5) hpath.1
        (fun t _ => hpath.2.1 t) (V + 5) (Nat.le_refl _)
      have hz := hpath.2.2 (V + 5) (by omega)
      dsimp only [xn, corridorCfg] at hz
      have hout : (path (V + 5)).1 < 0 \/ ((V + 4 : Nat) : Int) < (path (V + 5)).1 :=
        Or.inr (by have := hbd.1; omega)
      simp only [hout, ite_true] at hz; cases hz
  have hnotAcc : Not (Accepts A xn) := fun ha => hxn_not_in ((hAcc xn).mpr ha)
  have hex_p0 : exists p0 : Pos, Not (AcceptFrom A xn p0 (A.init (xn p0))) := by
    apply Classical.byContradiction
    intro hno
    apply hnotAcc
    intro p0
    apply Classical.byContradiction
    intro hna
    exact hno (Exists.intro p0 hna)
  cases hex_p0 with | intro p0 hp0 =>
  have hrej : exists qend uend w,
      FiniteWalk A xn p0 (A.init (xn p0)) qend uend w /\ IsDeadEnd A xn qend uend := by
    apply Classical.byContradiction
    intro hno
    exact hp0 ((acceptFrom_iff_no_rejecting_walk A hFa xn p0 (A.init (xn p0))).mpr
      (And.intro (A.init_label (xn p0)) hno))
  cases hrej with | intro qend hq => cases hq with | intro uend hu => cases hu with | intro w hw =>
  cases finiteWalk_to_indexed hw.1 with | intro L hL =>
  cases hL with | intro pt hpt => cases hpt with | intro st hst =>
  have hpt0 := hst.1; have hst0 := hst.2.1
  have hptL := hst.2.2.1; have hstL := hst.2.2.2.1
  have hlab := hst.2.2.2.2.1; have hstep := hst.2.2.2.2.2
  have hxstep : forall t, t < L -> ((pt (t + 1)).1 - (pt t).1).natAbs <= 1 := by
    intro t ht
    cases hstep t ht with | intro d hd =>
    have hdb := dir5_vec_bounds d
    have h1 : (pt (t + 1)).1 = (pt t).1 + d.vec.1 := by rw [hd.2]; rfl
    cases hdb.1 with
    | inl h => omega
    | inr h => cases h with | inl h => omega | inr h => omega
  cases exists_segChain pt st L hxstep with | intro initSide his =>
  cases his with | intro ch hch =>
  let C : Nat := natFact V
  have hC : 1 <= C := natFact_pos V
  let Ymax : Nat := maxWalkY pt L
  let m : Nat := max (Ymax + 2) (badRightCount ch + 2)
  have hmY : Ymax + 2 <= m := Nat.le_max_left _ _
  have hmB : badRightCount ch + 2 <= m := Nat.le_max_right _ _
  let W : Nat := V + 4 + m * C
  let allL : List Int := leftSlopes C pt 0 ch
  let allBadR : List Int := badRightYs C m pt 0 ch
  have hbad_lt : allBadR.length < 2 * W + 1 := by
    have hlen : allBadR.length = badRightCount ch := badRightYs_length C m pt ch 0
    have hmC : m <= m * C := by
      have := Nat.mul_le_mul_left m hC; omega
    dsimp only [W]; omega
  have hex_exit : forall s : Int,
      exists y1 : Int, (y1 - (m : Int) * s).natAbs <= W /\ Not (Membership.mem allBadR y1) := by
    intro s
    cases exists_int_avoiding_list_len (2 * W + 1) ((m : Int) * s - (W : Int)) allBadR hbad_lt with
    | intro k hk =>
      refine Exists.intro ((m : Int) * s - (W : Int) + (k : Int)) (And.intro ?_ hk.2)
      have := hk.1; omega
  let exitOf : Int -> Int := fun s => Classical.choose (hex_exit s)
  have hexitOf : forall s : Int,
      (exitOf s - (m : Int) * s).natAbs <= W /\ Not (Membership.mem allBadR (exitOf s)) :=
    fun s => Classical.choose_spec (hex_exit s)
  let isEnt : Int -> Bool := fun z => allL.any (fun s => (m : Int) * s == z)
  let isExit : Int -> Bool := fun z => allL.any (fun s => exitOf s == z)
  let y : Config2D (Fin 3) := corridorCfg W isEnt isExit
  have hEnt_iff : forall z : Int, isEnt z = true <-> exists s', Membership.mem allL s' /\ (m : Int) * s' = z := by
    intro z; dsimp only [isEnt]
    simp only [List.any_eq_true, beq_iff_eq]
  have hExit_avoid : forall z : Int, Membership.mem allBadR z -> isExit z = false := by
    intro z hz
    cases h : isExit z with
    | false => rfl
    | true =>
      exfalso
      dsimp only [isExit] at h
      simp only [List.any_eq_true, beq_iff_eq] at h
      cases h with | intro s hs =>
      rw [<- hs.2] at hz
      exact (hexitOf s).2 hz
  have hy_in : X_cl_closed y := by
    apply xcl_unclosed_sub_closed
    apply corridorCfg_in_unclosed W (by dsimp only [W]; omega)
    intro y0 hy0
    cases (hEnt_iff y0).mp hy0 with | intro s hs =>
    refine Exists.intro (exitOf s) (And.intro ?_ ?_)
    . dsimp only [isExit]
      exact List.any_eq_true.mpr (Exists.intro s (And.intro hs.1 (beq_iff_eq.mpr rfl)))
    . rw [<- hs.2]; exact (hexitOf s).1
  have hy_acc : Accepts A y := (hAcc y).mp hy_in
  have hpump := segChain_pump_walk hlab hstep (le_maxWalkY pt L) hmY hEnt_iff hExit_avoid
    ch 0 initSide 0 hch (fun _ hs => hs) (fun _ hy => hy)
  cases hpump with | intro endOff hEnd => cases hEnd with | intro w' hw' =>
  let p0' : Pos := posAdd (pt 0) (sideOffset m C initSide 0)
  have hstart_eq : y p0' = xn (pt 0) := by
    have hlab_w0 : A.label (st 0) = y p0' := finiteWalk_start_label hw'.1
    exact Eq.trans hlab_w0.symm (hlab 0 (Nat.zero_le L))
  have hinit_eq : st 0 = A.init (y p0') := by
    rw [hstart_eq, hpt0]; exact hst0
  have hdead' : IsDeadEnd A y (posAdd (pt L) endOff) (st L) := by
    intro hex
    cases hex with | intro u' hu' => cases hu' with | intro d hd =>
    apply hw.2
    rw [<- hptL, <- hstL]
    refine Exists.intro u' (Exists.intro d (And.intro hd.1 ?_))
    dsimp only [xn]
    rw [<- hw'.2 d]; exact hd.2
  have hnot_acc0 := ((acceptFrom_iff_no_rejecting_walk A hFa y p0' (A.init (y p0'))).mp (hy_acc p0')).2
  rw [hinit_eq] at hw'
  exact hnot_acc0 (Exists.intro (posAdd (pt L) endOff) (Exists.intro (st L)
    (Exists.intro w' (And.intro hw'.1 hdead'))))

/-! ## Section 4: Theorem 14, Master Atlas, and Executable Sanity Controls -/

/-- Helper: every `Sigma_1` subshift belongs to `Alt`. -/
theorem inSigma1_sub_inAlt {Sigma : Type} {X : Config2D Sigma -> Prop} (h : InSigma1 X) : InAlt X := by
  cases h with | intro A hA => exact Exists.intro A hA.2

/-- Helper: every `Pi_1` subshift belongs to `Alt`. -/
theorem inPi1_sub_inAlt {Sigma : Type} {X : Config2D Sigma -> Prop} (h : InPi1 X) : InAlt X := by
  cases h with | intro A hA => exact Exists.intro A hA.2

/-- Theorem 14 (Hellouin de Menibus and Perrotin, STACS 2025): complete separation of the
first level of the alternating plane-walking automaton hierarchy. `Sigma_1` and `Pi_1` are
incomparable (witnessed by `X_cl_closed` and `X_ssu`), and `Delta_1` is strictly contained
in `Sigma_1`, `Pi_1`, and `Alt`. -/
theorem theorem14_first_level_separation :
    (exists X : Config2D (Fin 3) -> Prop, InSigma1 X /\ Not (InPi1 X)) /\
    (exists X : Config2D (Fin 2) -> Prop, InPi1 X /\ Not (InSigma1 X)) /\
    ((forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InSigma1 X) /\
     (exists X : Config2D (Fin 3) -> Prop, InSigma1 X /\ Not (InDelta1 X))) /\
    ((forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InPi1 X) /\
     (exists X : Config2D (Fin 2) -> Prop, InPi1 X /\ Not (InDelta1 X))) /\
    ((forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InAlt X) /\
     (exists X : Config2D (Fin 2) -> Prop, InAlt X /\ Not (InDelta1 X))) := by
  have hcl_not_del : Not (InDelta1 X_cl_closed) :=
    fun hdel => prop21_cl_xcl_not_in_pi1 (inDelta1_sub_inPi1 hdel)
  have hssu_not_del : Not (InDelta1 X_ssu) :=
    fun hdel => prop18_xssu_not_in_sigma1 (inDelta1_sub_inSigma1 hdel)
  refine And.intro (Exists.intro X_cl_closed (And.intro prop20_cl_xcl_in_sigma1 prop21_cl_xcl_not_in_pi1))
    (And.intro (Exists.intro X_ssu (And.intro prop17_xssu_in_pi1 prop18_xssu_not_in_sigma1))
      (And.intro (And.intro (fun X h => inDelta1_sub_inSigma1 h)
          (Exists.intro X_cl_closed (And.intro prop20_cl_xcl_in_sigma1 hcl_not_del)))
        (And.intro (And.intro (fun X h => inDelta1_sub_inPi1 h)
            (Exists.intro X_ssu (And.intro prop17_xssu_in_pi1 hssu_not_del)))
          (And.intro (fun X h => inSigma1_sub_inAlt (inDelta1_sub_inSigma1 h))
            (Exists.intro X_ssu (And.intro (inPi1_sub_inAlt prop17_xssu_in_pi1) hssu_not_del))))))

/-- Unified master atlas bundling every principal theorem and formal negative control of
Hellouin de Menibus and Perrotin (STACS 2025). -/
structure HellouinP25Atlas : Prop where
  -- Proposition 3: equivalence of 2D sofic, `R_inf`, and forbidden `R_f^c` subshifts.
  prop3 : forall {Sigma : Type} (X : Config2D Sigma -> Prop),
    (IsSofic2D X <-> exists A : RecAutomaton2D Sigma, forall x, X x <-> RecSubshift A x) /\
    (forall A : RecAutomaton2D Sigma, forall x,
      RecSubshift A x <-> ForbSubshift2D (fun pat => Not (RecLang A pat)) x)
  -- Proposition 6: strict inclusion `SFT < Delta_1 <= Alt`.
  prop6 :
    (forall {k : Nat} (Y : Config2D (Fin k) -> Prop), IsNNSFT2D Y -> InDelta1 Y) /\
    (exists X : Config2D (Fin 2) -> Prop, InDelta1 X /\ Not (IsSFT2D X)) /\
    (forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InAlt X)
  -- Proposition 7: every alternating PWA subshift is 2D sofic.
  prop7 : forall {k : Nat} (A : AltPWA (Fin k)), IsSofic2D (Accepts A)
  -- Negative control for Proposition 7 Condition 3 (missing target label guard).
  prop7_label_bug :
    let A : AltPWA (Fin 2) :=
      { numStates := 2, label := fun v => v, quant := fun _ => Quant.fa,
        init := fun a => a, init_label := fun _ => rfl,
        edge := fun _ _ d => decide (d = Dir5.right) }
    (forall x : Config2D (Fin 2), Accepts A x) /\
    (forall cr : PowCross 2 A.numStates,
      (forall v, cr.1.2 v = true -> A.label v = cr.1.1) ->
      (forall v, cr.2.2.1.2 v = true -> A.label v = cr.2.2.1.1) ->
      cr.1.2 (A.init cr.1.1) = true ->
      Not (forall v, cr.1.2 v = true ->
        forall v' d, A.edge v v' d = true -> (powCrossAt cr d).2 v' = true))
  -- Negative control for Proposition 7 Condition 3 (missing universal non-emptiness).
  prop7_sink_bug :
    let A : AltPWA (Fin 2) :=
      { numStates := 2, label := fun v => v, quant := fun _ => Quant.fa,
        init := fun a => a, init_label := fun _ => rfl,
        edge := fun _ _ _ => false }
    (forall x : Config2D (Fin 2), Not (Accepts A x)) /\
    (exists cr : PowCross 2 A.numStates,
      (forall v, cr.1.2 v = true -> A.label v = cr.1.1) /\
      cr.1.2 (A.init cr.1.1) = true /\
      (forall v, cr.1.2 v = true ->
        forall v' d, A.edge v v' d = true -> A.label v' = (powCrossAt cr d).1 ->
          (powCrossAt cr d).2 v' = true))
  -- Lemma 15 for `Sigma_n`: intersection with four-neighbor SFTs preserves `Sigma_n`.
  lemma15_sigmaN : forall {k n : Nat} {X Y : Config2D (Fin k) -> Prop},
    InSigmaN n X -> IsLocal4SFT2D Y -> InSigmaN n (fun x => X x /\ Y x)
  -- Lemma 15 for `Pi_n`: intersection with four-neighbor SFTs preserves `Pi_n`.
  lemma15_piN : forall {k n : Nat} {X Y : Config2D (Fin k) -> Prop},
    InPiN n X -> IsLocal4SFT2D Y -> InPiN n (fun x => X x /\ Y x)
  -- Lemma 15 for `Delta_n`: intersection with four-neighbor SFTs preserves `Delta_n`.
  lemma15_deltaN : forall {k n : Nat} {X Y : Config2D (Fin k) -> Prop},
    InDeltaN n X -> IsLocal4SFT2D Y -> InDeltaN n (fun x => X x /\ Y x)
  -- Lemma 10: any 1D subshift whose vertical lift lies in `Alt` is 1D sofic.
  lemma10 : forall {k : Nat} (X : Config1D (Fin k) -> Prop),
    InAlt (LiftSubshift X) -> IsSofic1D X
  -- Theorem 8: strict inclusion `Alt < Sofic`.
  theorem8 :
    (forall {k : Nat} (X : Config2D (Fin k) -> Prop), InAlt X -> IsSofic2D X) /\
    (exists X : Config2D (Fin 3) -> Prop, IsSofic2D X /\ Not (InAlt X))
  -- Proposition 17: sunny side up subshift `X_ssu` lies in `Pi_1`.
  prop17 : InPi1 X_ssu
  -- Proposition 18: sunny side up subshift `X_ssu` does not lie in `Sigma_1`.
  prop18 : Not (InSigma1 X_ssu)
  -- Negative control for Figure 2: omitting perpendicular sink edges accepts `twoOnesDiag`.
  fig2_defect : Not (X_ssu twoOnesDiag) /\ Accepts fig2LiteralPWA twoOnesDiag
  -- Proposition 20: closed cone labyrinth `X_cl_closed` lies in `Sigma_1`.
  prop20 : InSigma1 X_cl_closed
  -- Proposition 21: closed cone labyrinth `X_cl_closed` does not lie in `Pi_1`.
  prop21 : Not (InPi1 X_cl_closed)
  -- Negative control for Definition 19: `xInfCone` separates closed `cl(X_cl)` from unclosed `X_cl`.
  def19_closure :
    X_cl_closed xInfCone /\ Not (X_cl_unclosed xInfCone) /\
    (forall n : Nat, exists y : Config2D (Fin 3),
      X_cl_unclosed y /\ forall p : Pos, norm1 p <= n -> y p = xInfCone p)
  -- Theorem 14: complete separation of the first level `Delta_1, Sigma_1, Pi_1, Alt`.
  theorem14 :
    (exists X : Config2D (Fin 3) -> Prop, InSigma1 X /\ Not (InPi1 X)) /\
    (exists X : Config2D (Fin 2) -> Prop, InPi1 X /\ Not (InSigma1 X)) /\
    ((forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InSigma1 X) /\
     (exists X : Config2D (Fin 3) -> Prop, InSigma1 X /\ Not (InDelta1 X))) /\
    ((forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InPi1 X) /\
     (exists X : Config2D (Fin 2) -> Prop, InPi1 X /\ Not (InDelta1 X))) /\
    ((forall {Sigma : Type} (X : Config2D Sigma -> Prop), InDelta1 X -> InAlt X) /\
     (exists X : Config2D (Fin 2) -> Prop, InAlt X /\ Not (InDelta1 X)))

/-- Canonical witness of `HellouinP25Atlas`. -/
theorem hellouinP25Atlas : HellouinP25Atlas where
  prop3 := fun X => prop3_sofic_equiv X
  prop6 := prop6_sft_strict_sub_delta1
  prop7 := fun A => prop7_alt_subset_sofic A
  prop7_label_bug := prop7_literal_cond3_label_bug
  prop7_sink_bug := prop7_literal_cond3_sink_bug
  lemma15_sigmaN := lemma15_local4_inter_sigmaN
  lemma15_piN := lemma15_local4_inter_piN
  lemma15_deltaN := lemma15_local4_inter_deltaN
  lemma10 := lemma10_lift_alt_implies_sofic1d
  theorem8 := theorem8_alt_strict_sub_sofic
  prop17 := prop17_xssu_in_pi1
  prop18 := prop18_xssu_not_in_sigma1
  fig2_defect := fig2_literal_defect_witness
  prop20 := prop20_cl_xcl_in_sigma1
  prop21 := prop21_cl_xcl_not_in_pi1
  def19_closure := def19_unclosed_vs_closed_witness
  theorem14 := theorem14_first_level_separation

/-- Executable sanity check: repaired Figure 2 includes the perpendicular sink edge `(midL, sink, up)`. -/
theorem sanity_fig2_perp_sink : fig2Edge Fig2State.midL Fig2State.sink Dir5.up = true := rfl

/-- Executable sanity check: literal Figure 2 omits the perpendicular sink edge `(midL, sink, up)`. -/
theorem sanity_fig2_literal_missing : fig2LiteralEdge Fig2State.midL Fig2State.sink Dir5.up = false := rfl

/-- Executable sanity check: `hOk13` permits same-parity diagonal boundary transition `1 -> 2`. -/
theorem sanity_tile13_boundary :
    hOk13 (Tile13.blk false Phase3.diag false) (Tile13.blk true Phase3.diag false) = true := rfl

/-- Executable sanity check: `coneLocalOk` forbids horizontal `0 1 0`. -/
theorem sanity_coneLocalOk_forbids_010 :
    coneLocalOk symOne symZero symZero symZero = false := rfl

/-- Executable sanity check: `coneLocalOk` forbids horizontal `1 1`. -/
theorem sanity_coneLocalOk_forbids_11 :
    coneLocalOk symOne symHash symOne symZero = false := rfl

/-- Executable sanity check: `coneLocalOk` permits an entrance `# 1 0` below `0`. -/
theorem sanity_coneLocalOk_allows_entrance :
    coneLocalOk symOne symHash symZero symZero = true := rfl

/-- Executable sanity check: `fig4CoreEdge` transitions `ent1 --right--> walk0`. -/
theorem sanity_fig4_entrance_step :
    fig4CoreEdge Fig4State.ent1 Fig4State.walk0 Dir5.right = true := rfl

/-- Executable sanity check: `fig4CoreEdge` allows diagonal exit `walk0 --up--> top1`. -/
theorem sanity_fig4_diag_exit :
    fig4CoreEdge Fig4State.walk0 Fig4State.top1 Dir5.up = true := rfl

end PNP.HellouinP25ConeLabyrinthAndAtlas

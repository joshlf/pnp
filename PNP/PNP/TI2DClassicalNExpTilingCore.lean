/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PY86Succinct3SATAndGraphNExpCompleteCore
import PNP.Minsky61TwoCounterUniversalCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Classical Translation-Invariant Open-Boundary Tiling & `NEXP`-Completeness

This module formalizes **2D classical translation-invariant (TI) open-boundary grid tiling** and
its `NEXP`-completeness over binary-encoded grid dimension `N` (`N × N` grid with `n = O(log N)`
input bits), establishing the 2D classical tier of the Gottesman–Irani (2013) trichotomy
(*Theory of Computing* **9**:31–116, `doi:10.4086/toc.2013.v009a002`; FOCS '09
`doi:10.1109/FOCS.2009.22`; Bausch–Cubitt–Ozols '17 `doi:10.1007/s00023-017-0609-7`;
Bausch–Piddock '17 `doi:10.1063/1.5011338`).

**Prior-art attribution & disjointness:** First-order descriptive-complexity `WideTiling` in
`PierreSenellart/descriptive-complexity` formalizes Fagin/descriptive-complexity tiling over finite
relational structures; our `TI2DLocalRule` models **coordinate-independent nearest-neighbor
open-boundary classical local Hamiltonians** on `Fin N × Fin N` grids with binary-encoded `N`
and is strictly disjoint from `WideTiling`.

## Main Components

1. **Open-Boundary 2D TI Tiling & Violation Energy (`Section 1`):**
   Defines `TI2DLocalRule Q` (purely local `hOk`, `vOk`, and open-boundary checks `leftOk`,
   `rightOk`, `bottomOk`, `topOk` with zero coordinate dependence), grid validity
   `IsValidTI2DTiling`, and violation-count Hamiltonian energy `ti2dViolations`, proving the
   exact `0` vs. `≥ 1` energy gap (`ti2dViolations_eq_zero_iff`, `ti2d_unsat_energy_ge_one`).
2. **Constant-Size TI Binary-Counter Ruler (`Section 2`):**
   Constructs a fixed `O(1)`-state TI rule `ti2dBinaryCounterRule` and proves that every valid
   `N × N` tiling computes the exact `N`-bit binary expansion `bitsOfNat N r.1` on row `r`
   (`ti2dBinaryCounter_row_eq_bitsOfNat`), extracting `bitsOfNat N (N - 1)` on the top row
   without any coordinate-dependent rules (`Gottesman–Irani '13` `N`-encoding mechanism).
3. **Constructive `PYNTM → TI2D` Reduction & `NEXP` Bridges (`Section 3`):**
   Compiles any 1-tape nondeterministic Turing machine `M : PYNTM` and input `x : Word` into a
   coordinate-independent `TI2DLocalRule (PYNTMTile M x)` (`compilePYNTMToTI2D`) and proves the
   exact bidirectional equivalence `pyntm_acceptsIn_iff_ti2dSatisfiable` on `(T + 1) × (T + 1)`
   grids, together with exponential-time verifier bounds (`ti2d_verifier_time_poly_in_grid`) and
   a direct bridge to `PNP.PY86SuccinctCircuitAndNExpModelCore.py86_nexp_hard_not_in_np`.
4. **Bounded `Minsky2CM` Unary-Thermometer 2D TI Simulation (`Section 4`):**
   Compiles any `2`-counter Minsky machine `M : Minsky2CM` into a unary-encoded `(T + 1) × (T + 1)`
   2D TI rule `compileMinsky2ToTI2D` with canonical witness `minskyWitnessTile`, and proves the
   linear-in-`t` counter bound `minskyStepN_regs_le`.
5. **Executable Kernel `decide` Witnesses (`Section 5`):**
   Kernel-checked `decide` witnesses for the `4 × 4` binary-counter TI tiling (verifying top row
   `= bitsOfNat 4 3 = [true, true, false, false]` and `≥ 1` penalty on single-site corruption)
   and a `3 × 3` compiled `PYNTM` accepting tiling.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.TI2DClassicalNExpTilingCore

open PNP.PY86SuccinctCircuitAndNExpModelCore
open PNP.Minsky61

/-! ## Section 1: Open-Boundary 2D TI Tiling & Violation Energy -/

/-- Coordinate-independent 2D translation-invariant open-boundary local Hamiltonian / tiling rule
over finite tile alphabet `Q`. -/
structure TI2DLocalRule (Q : Type) where
  -- Horizontal nearest-neighbor constraint `(leftTile, rightTile)`.
  hOk : Q → Q → Bool
  -- Vertical nearest-neighbor constraint `(belowTile, aboveTile)`.
  vOk : Q → Q → Bool
  -- Open left-boundary constraint (`col = 0`).
  leftOk : Q → Bool
  -- Open right-boundary constraint (`col = N - 1`).
  rightOk : Q → Bool
  -- Open bottom-boundary constraint (`row = 0`).
  bottomOk : Q → Bool
  -- Open top-boundary constraint (`row = N - 1`).
  topOk : Q → Bool

/-- An `N × N` grid configuration of tiles (`row, col : Fin N`, row `0` bottom, `N - 1` top). -/
abbrev TI2DConfig (Q : Type) (N : Nat) := Fin N → Fin N → Q

/-- Decidable Boolean validity predicate for `cfg : TI2DConfig Q N` under open-boundary rule `S`. -/
def isValidTI2DTilingBool {Q : Type} (S : TI2DLocalRule Q) (N : Nat)
    (cfg : TI2DConfig Q N) : Bool :=
  (List.finRange N).all (fun r =>
    (List.finRange N).all (fun c =>
      (if c.1 = 0 then S.leftOk (cfg r c) else true) &&
      (if c.1 + 1 = N then S.rightOk (cfg r c) else true) &&
      (if r.1 = 0 then S.bottomOk (cfg r c) else true) &&
      (if r.1 + 1 = N then S.topOk (cfg r c) else true) &&
      (if hc : c.1 + 1 < N then S.hOk (cfg r c) (cfg r ⟨c.1 + 1, hc⟩) else true) &&
      (if hr : r.1 + 1 < N then S.vOk (cfg r c) (cfg ⟨r.1 + 1, hr⟩ c) else true)))

/-- Propositional validity predicate for an open-boundary 2D TI tiling on `Fin N × Fin N`. -/
structure IsValidTI2DTiling {Q : Type} (S : TI2DLocalRule Q) (N : Nat)
    (cfg : TI2DConfig Q N) : Prop where
  -- Left open boundary satisfied at column `0`.
  left_ok : ∀ r : Fin N, (h : 0 < N) → S.leftOk (cfg r ⟨0, h⟩) = true
  -- Right open boundary satisfied at column `N - 1`.
  right_ok : ∀ r : Fin N, (h : 0 < N) →
    S.rightOk (cfg r ⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩) = true
  -- Bottom open boundary satisfied at row `0`.
  bottom_ok : ∀ c : Fin N, (h : 0 < N) → S.bottomOk (cfg ⟨0, h⟩ c) = true
  -- Top open boundary satisfied at row `N - 1`.
  top_ok : ∀ c : Fin N, (h : 0 < N) →
    S.topOk (cfg ⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩ c) = true
  -- Horizontal nearest-neighbor rule satisfied on all interior horizontal edges.
  horiz_ok : ∀ (r : Fin N) (c : Fin N) (hc : c.1 + 1 < N),
    S.hOk (cfg r c) (cfg r ⟨c.1 + 1, hc⟩) = true
  -- Vertical nearest-neighbor rule satisfied on all interior vertical edges.
  vert_ok : ∀ (r : Fin N) (c : Fin N) (hr : r.1 + 1 < N),
    S.vOk (cfg r c) (cfg ⟨r.1 + 1, hr⟩ c) = true

/-- Count local constraint violations (ground-state energy in `[0, 6 N²]`) of `cfg`. -/
def ti2dViolations {Q : Type} (S : TI2DLocalRule Q) (N : Nat) (cfg : TI2DConfig Q N) : Nat :=
  let bPen (b : Bool) : Nat := if b then 0 else 1
  ((List.finRange N).map fun r =>
    ((List.finRange N).map fun c =>
      (if c.1 = 0 then bPen (S.leftOk (cfg r c)) else 0) +
      (if c.1 + 1 = N then bPen (S.rightOk (cfg r c)) else 0) +
      (if r.1 = 0 then bPen (S.bottomOk (cfg r c)) else 0) +
      (if r.1 + 1 = N then bPen (S.topOk (cfg r c)) else 0) +
      (if hc : c.1 + 1 < N then bPen (S.hOk (cfg r c) (cfg r ⟨c.1 + 1, hc⟩)) else 0) +
      (if hr : r.1 + 1 < N then bPen (S.vOk (cfg r c) (cfg ⟨r.1 + 1, hr⟩ c)) else 0)).sum).sum

/-- Existence of a valid `N × N` open-boundary 2D TI tiling. -/
def TI2DSatisfiable {Q : Type} (S : TI2DLocalRule Q) (N : Nat) : Prop :=
  ∃ cfg : TI2DConfig Q N, IsValidTI2DTiling S N cfg

/-- Helper: a sum of natural numbers is `0` iff every element in the list is `0`. -/
private theorem list_sum_eq_zero_iff (xs : List Nat) : xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.sum_cons, Nat.add_eq_zero_iff, ih, List.mem_cons]
      constructor
      · rintro ⟨rfl, h⟩ y (rfl | hy)
        · rfl
        · exact h y hy
      · intro h
        exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

/-- Exact equivalence between Boolean `isValidTI2DTilingBool` and `IsValidTI2DTiling`. -/
theorem isValidTI2DTilingBool_eq_true_iff {Q : Type} (S : TI2DLocalRule Q) (N : Nat)
    (cfg : TI2DConfig Q N) :
    isValidTI2DTilingBool S N cfg = true ↔ IsValidTI2DTiling S N cfg := by
  unfold isValidTI2DTilingBool
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r h0
      have hr := (h r ⟨0, h0⟩).1.1.1.1.1
      simpa using hr
    · intro r h0
      have hr := (h r ⟨N - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩).1.1.1.1.2
      have hN1 : N - 1 + 1 = N := by omega
      simpa [hN1] using hr
    · intro c h0
      have hc := (h ⟨0, h0⟩ c).1.1.1.2
      simpa using hc
    · intro c h0
      have hc := (h ⟨N - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ c).1.1.2
      have hN1 : N - 1 + 1 = N := by omega
      simpa [hN1] using hc
    · intro r c hc
      have hcc := (h r c).1.2
      simpa [hc] using hcc
    · intro r c hr
      have hrr := (h r c).2
      simpa [hr] using hrr
  · intro h r c
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · split_ifs with hc0
      · have h0 : 0 < N := by omega
        have hc_eq : c = ⟨0, h0⟩ := Fin.ext hc0
        rw [hc_eq]; exact h.left_ok r h0
      · rfl
    · split_ifs with hcN
      · have h0 : 0 < N := by omega
        have hc_eq : c = ⟨N - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ :=
          Fin.ext (show c.1 = N - 1 by omega)
        rw [hc_eq]; exact h.right_ok r h0
      · rfl
    · split_ifs with hr0
      · have h0 : 0 < N := by omega
        have hr_eq : r = ⟨0, h0⟩ := Fin.ext hr0
        rw [hr_eq]; exact h.bottom_ok c h0
      · rfl
    · split_ifs with hrN
      · have h0 : 0 < N := by omega
        have hr_eq : r = ⟨N - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ :=
          Fin.ext (show r.1 = N - 1 by omega)
        rw [hr_eq]; exact h.top_ok c h0
      · rfl
    · split_ifs with hc
      · exact h.horiz_ok r c hc
      · rfl
    · split_ifs with hr
      · exact h.vert_ok r c hr
      · rfl

/-- Zero-energy characterization: `ti2dViolations S N cfg = 0 ↔ IsValidTI2DTiling S N cfg`. -/
theorem ti2dViolations_eq_zero_iff {Q : Type} (S : TI2DLocalRule Q) (N : Nat)
    (cfg : TI2DConfig Q N) :
    ti2dViolations S N cfg = 0 ↔ IsValidTI2DTiling S N cfg := by
  rw [← isValidTI2DTilingBool_eq_true_iff]
  unfold ti2dViolations isValidTI2DTilingBool
  rw [list_sum_eq_zero_iff]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  simp only [list_sum_eq_zero_iff, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Nat.add_eq_zero_iff]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
  constructor
  · intro h r c
    rcases h r c with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases p : c.1 = 0 <;> simp [p] at h1 ⊢; exact h1
    · by_cases p : c.1 + 1 = N <;> simp [p] at h2 ⊢; exact h2
    · by_cases p : r.1 = 0 <;> simp [p] at h3 ⊢; exact h3
    · by_cases p : r.1 + 1 = N <;> simp [p] at h4 ⊢; exact h4
    · by_cases p : c.1 + 1 < N <;> simp [p] at h5 ⊢; exact h5
    · by_cases p : r.1 + 1 < N <;> simp [p] at h6 ⊢; exact h6
  · intro h r c
    rcases h r c with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases p : c.1 = 0 <;> simp [p] at h1 ⊢; exact h1
    · by_cases p : c.1 + 1 = N <;> simp [p] at h2 ⊢; exact h2
    · by_cases p : r.1 = 0 <;> simp [p] at h3 ⊢; exact h3
    · by_cases p : r.1 + 1 = N <;> simp [p] at h4 ⊢; exact h4
    · by_cases p : c.1 + 1 < N <;> simp [p] at h5 ⊢; exact h5
    · by_cases p : r.1 + 1 < N <;> simp [p] at h6 ⊢; exact h6

/-- Exact `0` vs. `≥ 1` Hamiltonian gap: unsatisfiable `TI2DLocalRule` instances have energy `≥ 1`
on every `N × N` configuration. -/
theorem ti2d_unsat_energy_ge_one {Q : Type} (S : TI2DLocalRule Q) (N : Nat)
    (hUnsat : ¬ TI2DSatisfiable S N) (cfg : TI2DConfig Q N) :
    1 ≤ ti2dViolations S N cfg := by
  by_contra hlt
  have h0 : ti2dViolations S N cfg = 0 := by omega
  exact hUnsat ⟨cfg, (ti2dViolations_eq_zero_iff S N cfg).mp h0⟩

/-! ## Section 2: Constant-Size 2D TI Binary-Counter Ruler (`ti2dBinaryCounterRule`) -/

/-- Constant-size (`2⁵ = 32`-state) 2D TI binary-counter tile storing row-to-row bits and
horizontal carry propagation (`LSB` at column `0`). -/
structure CounterTile where
  -- Bit propagated upward from row below (`currBit` of row `r - 1`).
  prevBit : Bool
  -- Binary digit of the current row index at this column.
  currBit : Bool
  -- Incoming carry from the column to the left (`1` at column `0` on rows `r ≥ 1`).
  carryIn : Bool
  -- Outgoing carry to the column to the right.
  carryOut : Bool
  -- Bottom-row indicator (`true` iff `r = 0`).
  isBottom : Bool
  deriving DecidableEq, Repr

/-- Local single-tile half-adder invariant of `CounterTile`. -/
def CounterTile.localOk (t : CounterTile) : Bool :=
  (t.currBit == xor t.prevBit t.carryIn) && (t.carryOut == (t.prevBit && t.carryIn))

/-- Constant-size (`O(1)`-state) coordinate-independent 2D TI binary-counter rule. -/
def ti2dBinaryCounterRule : TI2DLocalRule CounterTile where
  hOk L R := L.localOk && R.localOk && (L.isBottom == R.isBottom) && (R.carryIn == L.carryOut)
  vOk B A := B.localOk && A.localOk && (!A.isBottom) && (A.prevBit == B.currBit)
  leftOk t := t.localOk && (t.carryIn == !t.isBottom)
  rightOk t := t.localOk
  bottomOk t := t.localOk && t.isBottom && (!t.prevBit) && (!t.currBit)
  topOk t := t.localOk

/-- Helper: bit `k` of `r + 1` in binary equals `(bit k r) XOR (carry k r)`, where `carry`
starts at `true` (`k = 0`) and updates by `bit k r && carry k r`. -/
private def addOneCarry (r : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => ((r / 2 ^ k) % 2 == 1) && addOneCarry r k

/-- Exact recurrence linking `addOneCarry` to division by `2^k`. -/
private theorem addOneCarry_iff_div (r k : Nat) :
    addOneCarry r k = true ↔ (r % 2 ^ k = 2 ^ k - 1) := by
  induction k with
  | zero => simp [addOneCarry, Nat.mod_one]
  | succ k ih =>
      simp only [addOneCarry, Bool.and_eq_true, beq_iff_eq, ih]
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hdecomp : r % (2 ^ k * 2) = r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2) := by
        have h1 : r = 2 ^ k * (r / 2 ^ k) + r % 2 ^ k := (Nat.div_add_mod r (2 ^ k)).symm
        have h2 : r / 2 ^ k = 2 * (r / 2 ^ k / 2) + (r / 2 ^ k) % 2 :=
          (Nat.div_add_mod (r / 2 ^ k) 2).symm
        have hmul : r = 2 ^ k * 2 * (r / 2 ^ k / 2) + (r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2)) := by
          calc r = 2 ^ k * (2 * (r / 2 ^ k / 2) + (r / 2 ^ k) % 2) + r % 2 ^ k := by
                  rw [← h2]; exact h1
            _ = 2 ^ k * 2 * (r / 2 ^ k / 2) + (r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2)) := by ring
        have hlt : r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2) < 2 ^ k * 2 := by
          have ha := Nat.mod_lt r hpos
          have hb : (r / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
          nlinarith
        conv_lhs => rw [hmul]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hpow, hdecomp]
      have hmod2 : (r / 2 ^ k) % 2 = 0 ∨ (r / 2 ^ k) % 2 = 1 := by omega
      have hmodk := Nat.mod_lt r hpos
      rcases hmod2 with h | h <;> simp [h] <;> omega

/-- Exact arithmetic identity for incrementing bit `k` of `r`. -/
private theorem bit_succ_eq_xor_carry (r k : Nat) :
    (((r + 1) / 2 ^ k) % 2 == 1) =
      xor (((r / 2 ^ k) % 2 == 1)) (addOneCarry r k) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hc := addOneCarry_iff_div r k
  have hdiv_succ : (r + 1) / 2 ^ k =
      if r % 2 ^ k = 2 ^ k - 1 then r / 2 ^ k + 1 else r / 2 ^ k := by
    have hmod := Nat.mod_lt r hpos
    have h1 : r = 2 ^ k * (r / 2 ^ k) + r % 2 ^ k := (Nat.div_add_mod r (2 ^ k)).symm
    split_ifs with hfull
    · have h2 : r + 1 = 2 ^ k * (r / 2 ^ k + 1) := by
        have hlt : 1 ≤ 2 ^ k := hpos
        calc r + 1 = 2 ^ k * (r / 2 ^ k) + (2 ^ k - 1) + 1 := by rw [← hfull, ← h1]
          _ = 2 ^ k * (r / 2 ^ k) + 2 ^ k := by omega
          _ = 2 ^ k * (r / 2 ^ k + 1) := by ring
      rw [h2, Nat.mul_div_cancel_left _ hpos]
    · have h2 : r + 1 = 2 ^ k * (r / 2 ^ k) + (r % 2 ^ k + 1) := by
        rw [← Nat.add_assoc, ← h1]
      rw [h2, Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega),
        Nat.zero_add]
  by_cases hfull : r % 2 ^ k = 2 ^ k - 1
  · have hct : addOneCarry r k = true := hc.mpr hfull
    rw [hct, hdiv_succ]
    simp only [hfull, ↓reduceIte]
    have hmod2 : (r / 2 ^ k) % 2 = 0 ∨ (r / 2 ^ k) % 2 = 1 := by omega
    rcases hmod2 with hm | hm
    · simp [hm, show (r / 2 ^ k + 1) % 2 = 1 by omega]
    · simp [hm, show (r / 2 ^ k + 1) % 2 = 0 by omega]
  · have hcf : addOneCarry r k = false := Bool.eq_false_iff.mpr (fun h => hfull (hc.mp h))
    rw [hcf, hdiv_succ]
    simp only [hfull, ↓reduceIte, Bool.xor_false]

/-- Canonical binary-counter tile at grid coordinate `(r, c)`. -/
def ti2dBinaryCounterTile (r c : Nat) : CounterTile :=
  if r = 0 then ⟨false, false, false, false, true⟩
  else
    let prev := ((r - 1) / 2 ^ c) % 2 == 1
    let cin := addOneCarry (r - 1) c
    ⟨prev, xor prev cin, cin, prev && cin, false⟩

/-- Canonical `N × N` binary-counter configuration using `ti2dBinaryCounterTile`. -/
def ti2dBinaryCounterGrid (N : Nat) : TI2DConfig CounterTile N :=
  fun r c => ti2dBinaryCounterTile r.1 c.1

/-- Every `ti2dBinaryCounterTile r c` satisfies `localOk`. -/
theorem ti2dBinaryCounterTile_localOk (r c : Nat) :
    (ti2dBinaryCounterTile r c).localOk = true := by
  unfold ti2dBinaryCounterTile CounterTile.localOk
  split_ifs <;> simp

/-- `ti2dBinaryCounterGrid N` is a valid open-boundary tiling of `ti2dBinaryCounterRule`. -/
theorem ti2dBinaryCounterGrid_valid (N : Nat) :
    IsValidTI2DTiling ti2dBinaryCounterRule N (ti2dBinaryCounterGrid N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h0
    simp only [ti2dBinaryCounterRule, ti2dBinaryCounterGrid, ti2dBinaryCounterTile_localOk,
      Bool.true_and, beq_iff_eq]
    unfold ti2dBinaryCounterTile
    split_ifs <;> simp [addOneCarry]
  · intro r h0
    exact ti2dBinaryCounterTile_localOk r.1 (N - 1)
  · intro c h0
    simp [ti2dBinaryCounterRule, ti2dBinaryCounterGrid, ti2dBinaryCounterTile, CounterTile.localOk]
  · intro c h0
    exact ti2dBinaryCounterTile_localOk (N - 1) c.1
  · intro r c hc
    simp only [ti2dBinaryCounterRule, ti2dBinaryCounterGrid, ti2dBinaryCounterTile_localOk,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    unfold ti2dBinaryCounterTile
    split_ifs with hr0
    · simp
    · simp [addOneCarry]
  · intro r c hr
    simp only [ti2dBinaryCounterRule, ti2dBinaryCounterGrid, ti2dBinaryCounterTile_localOk,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    unfold ti2dBinaryCounterTile
    have hsucc : r.1 + 1 ≠ 0 := Nat.succ_ne_zero r.1
    simp only [hsucc, ↓reduceIte, Bool.not_false, true_and, Nat.add_sub_cancel]
    split_ifs with hr0
    · simp [hr0]
    · have heq := bit_succ_eq_xor_carry (r.1 - 1) c.1
      have hr_eq : r.1 - 1 + 1 = r.1 := by omega
      rw [hr_eq] at heq
      exact heq

/-- **Exact Binary-Counter Extraction Theorem (`ti2dBinaryCounter_row_eq_bitsOfNat`):**
For EVERY valid `N × N` tiling `cfg` of the constant-size `ti2dBinaryCounterRule`, row `r : Fin N`
carries the exact `N`-bit binary representation `bitsOfNat N r.1` (so the top row `N - 1`
extracts `bitsOfNat N (N - 1)` purely from translation-invariant open-boundary rules!). -/
theorem ti2dBinaryCounter_row_eq_bitsOfNat {N : Nat} (cfg : TI2DConfig CounterTile N)
    (hValid : IsValidTI2DTiling ti2dBinaryCounterRule N cfg) (r : Fin N) :
    (List.finRange N).map (fun c => (cfg r c).currBit) = bitsOfNat N r.1 := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le r.1) r.2
  have hrow_all : ∀ (k : Nat) (hk : k < N) (c : Fin N),
      (cfg ⟨k, hk⟩ c).localOk = true ∧
      (cfg ⟨k, hk⟩ c).isBottom = decide (k = 0) ∧
      (cfg ⟨k, hk⟩ c).currBit = ((k / 2 ^ c.1) % 2 == 1) ∧
      (cfg ⟨k, hk⟩ c).carryOut =
        (if k = 0 then false else addOneCarry (k - 1) (c.1 + 1)) := by
    intro k
    induction k with
    | zero =>
        intro hk c
        have hbot := hValid.bottom_ok c hN
        simp only [ti2dBinaryCounterRule, Bool.and_eq_true, Bool.not_eq_true'] at hbot
        rcases hbot with ⟨⟨⟨hloc, hisb⟩, hprev⟩, hcurr⟩
        have hcout : (cfg ⟨0, hk⟩ c).carryOut = false := by
          have hloc' := hloc
          simp only [CounterTile.localOk, Bool.and_eq_true, beq_iff_eq] at hloc'
          rw [hprev] at hloc'; simpa using hloc'.2
        refine ⟨hloc, by simp [hisb], ?_, ?_⟩
        · simp [hcurr]
        · simp [hcout]
    | succ k ih =>
        intro hk c
        have hk' : k < N := by omega
        have hcol : ∀ (m : Nat) (hm : m < N),
            (cfg ⟨k + 1, hk⟩ ⟨m, hm⟩).localOk = true ∧
            (cfg ⟨k + 1, hk⟩ ⟨m, hm⟩).isBottom = false ∧
            (cfg ⟨k + 1, hk⟩ ⟨m, hm⟩).carryIn = addOneCarry k m ∧
            (cfg ⟨k + 1, hk⟩ ⟨m, hm⟩).currBit = (((k + 1) / 2 ^ m) % 2 == 1) ∧
            (cfg ⟨k + 1, hk⟩ ⟨m, hm⟩).carryOut = addOneCarry k (m + 1) := by
          intro m
          induction m with
          | zero =>
              intro hm
              have hv := hValid.vert_ok ⟨k, hk'⟩ ⟨0, hm⟩ hk
              have hl := hValid.left_ok ⟨k + 1, hk⟩ hN
              simp only [ti2dBinaryCounterRule, Bool.and_eq_true, Bool.not_eq_true',
                beq_iff_eq] at hv hl
              rcases hv with ⟨⟨⟨_, hlocA⟩, hisbF⟩, hprev⟩
              rcases hl with ⟨_, hcin⟩
              have hcinT : (cfg ⟨k + 1, hk⟩ ⟨0, hm⟩).carryIn = true := by
                rw [hcin, hisbF]; rfl
              have ih0 := ih hk' ⟨0, hm⟩
              have hprev_eq : (cfg ⟨k + 1, hk⟩ ⟨0, hm⟩).prevBit = ((k / 2 ^ 0) % 2 == 1) := by
                rw [hprev, ih0.2.2.1]
              have hloc' := hlocA
              simp only [CounterTile.localOk, Bool.and_eq_true, beq_iff_eq] at hloc'
              have hcurr_eq : (cfg ⟨k + 1, hk⟩ ⟨0, hm⟩).currBit =
                  (((k + 1) / 2 ^ 0) % 2 == 1) := by
                rw [hloc'.1, hprev_eq, hcinT, bit_succ_eq_xor_carry]; rfl
              have hcout_eq : (cfg ⟨k + 1, hk⟩ ⟨0, hm⟩).carryOut = addOneCarry k 1 := by
                rw [hloc'.2, hprev_eq, hcinT]; rfl
              exact ⟨hlocA, hisbF, hcinT, hcurr_eq, hcout_eq⟩
          | succ m ihm =>
              intro hm
              have hm' : m < N := by omega
              have ihcol := ihm hm'
              have hh := hValid.horiz_ok ⟨k + 1, hk⟩ ⟨m, hm'⟩ hm
              have hv := hValid.vert_ok ⟨k, hk'⟩ ⟨m + 1, hm⟩ hk
              simp only [ti2dBinaryCounterRule, Bool.and_eq_true, Bool.not_eq_true',
                beq_iff_eq] at hh hv
              rcases hh with ⟨⟨⟨_, hlocR⟩, hisbEq⟩, hcinEq⟩
              rcases hv with ⟨_, hprevEq⟩
              have hisbF : (cfg ⟨k + 1, hk⟩ ⟨m + 1, hm⟩).isBottom = false := by
                rw [← hisbEq, ihcol.2.1]
              have hcin_eq : (cfg ⟨k + 1, hk⟩ ⟨m + 1, hm⟩).carryIn = addOneCarry k (m + 1) := by
                rw [hcinEq, ihcol.2.2.2.2]
              have ih_prev := ih hk' ⟨m + 1, hm⟩
              have hprev_eq : (cfg ⟨k + 1, hk⟩ ⟨m + 1, hm⟩).prevBit =
                  ((k / 2 ^ (m + 1)) % 2 == 1) := by
                rw [hprevEq, ih_prev.2.2.1]
              have hloc' := hlocR
              simp only [CounterTile.localOk, Bool.and_eq_true, beq_iff_eq] at hloc'
              have hcurr_eq : (cfg ⟨k + 1, hk⟩ ⟨m + 1, hm⟩).currBit =
                  (((k + 1) / 2 ^ (m + 1)) % 2 == 1) := by
                rw [hloc'.1, hprev_eq, hcin_eq, bit_succ_eq_xor_carry]
              have hcout_eq : (cfg ⟨k + 1, hk⟩ ⟨m + 1, hm⟩).carryOut =
                  addOneCarry k (m + 1 + 1) := by
                rw [hloc'.2, hprev_eq, hcin_eq]; rfl
              exact ⟨hlocR, hisbF, hcin_eq, hcurr_eq, hcout_eq⟩
        have hc := hcol c.1 c.2
        refine ⟨hc.1, by simp [hc.2.1], hc.2.2.2.1, ?_⟩
        simp [hc.2.2.2.2]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_finRange] at hi1
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hi_eq := (hrow_all r.1 r.2 ⟨i, hi1⟩).2.2.1
    have hr_eta : (⟨r.1, r.2⟩ : Fin N) = r := Fin.ext rfl
    rw [hr_eta] at hi_eq
    rw [hi_eq]
    have hb := bitsOfNat_getD_of_lt (w := N) (i := r.1) (k := i) hi1
    rw [← hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi1)]
    rfl

/-! ## Section 3: Constructive `PYNTM → TI2D` Reduction & `NEXP` Bridges -/

/-- Relative horizontal position with respect to the unique tape head in each row. -/
inductive HeadZone where
  -- Strictly to the left of the tape head.
  | leftOfHead
  -- At the tape head position.
  | atHead
  -- Strictly to the right of the tape head.
  | rightOfHead
  deriving DecidableEq, Repr

/-- Tile alphabet for compiling a `PYNTM` `M` on binary input `x : Word` into a coordinate-free
2D open-boundary TI tiling rule of polynomial alphabet size `O((M.numStates + 1)^5 · (x.length + 1))`. -/
structure PYNTMTile (M : PYNTM) (x : Word) where
  -- Tape cell symbol at `(row, col)`.
  sym : TapeSym
  -- Relative position with respect to the unique tape head in this row.
  headZone : HeadZone
  -- Control state when `headZone = .atHead` (`0` otherwise).
  headState : Fin (M.numStates + 1)
  -- Nondeterministic choice bit shared uniformly across the entire row.
  choice : Bool
  -- Head transfer sent to left neighbor for the next row.
  sendLeft : Option (Fin (M.numStates + 1))
  -- Head transfer sent to right neighbor for the next row.
  sendRight : Option (Fin (M.numStates + 1))
  -- Head transfer received from left neighbor for the next row.
  recvLeft : Option (Fin (M.numStates + 1))
  -- Head transfer received from right neighbor for the next row.
  recvRight : Option (Fin (M.numStates + 1))
  -- Left-edge indicator (`true` iff `col = 0`).
  isLeftEdge : Bool
  -- Bottom-row position counter saturating at `x.length` (`col < x.length` vs. blank).
  initPos : Fin (x.length + 1)
  deriving DecidableEq, Repr

/-- Single-tile internal consistency for `PYNTMTile M x`. -/
def PYNTMTile.localOk {M : PYNTM} {x : Word} (t : PYNTMTile M x) : Bool :=
  (if t.headZone != .atHead then t.headState.1 == 0 else true) &&
  !(t.recvLeft.isSome && t.recvRight.isSome)

/-- Horizontal transition rule for `HeadZone`: enforces a unique `.atHead` cell per row. -/
def headZoneStepOk : HeadZone → HeadZone → Bool
  | .leftOfHead, .leftOfHead => true
  | .leftOfHead, .atHead => true
  | .atHead, .rightOfHead => true
  | .rightOfHead, .rightOfHead => true
  | _, _ => false

/-- Every `PYNTM.trans` next state is strictly `< M.numStates + 1`. -/
theorem pyntmTransStateLt (M : PYNTM) (q : Nat) (a : TapeSym) (b : Bool) :
    (M.trans q a b).1 < M.numStates + 1 := by
  unfold PYNTM.trans
  exact Nat.mod_lt _ (Nat.succ_pos _)

/-- Every `M.run x choices t` state is strictly `< M.numStates + 1`. -/
theorem pyntmRunStateLt (M : PYNTM) (x : Word) (choices : Nat → Bool) :
    ∀ t : Nat, (M.run x choices t).state < M.numStates + 1
  | 0 => Nat.succ_pos _
  | t + 1 => by
      change (M.step (choices t) (M.run x choices t)).state < M.numStates + 1
      unfold PYNTM.step
      exact pyntmTransStateLt M _ _ _

/-- Constructive, coordinate-independent 2D TI open-boundary rule simulating `M : PYNTM` on `x`. -/
def compilePYNTMToTI2D (M : PYNTM) (x : Word) : TI2DLocalRule (PYNTMTile M x) where
  hOk L R :=
    L.localOk && R.localOk &&
    headZoneStepOk L.headZone R.headZone &&
    (L.choice == R.choice) &&
    (L.sendRight == R.recvLeft) &&
    (R.sendLeft == L.recvRight) &&
    (!R.isLeftEdge) &&
    (R.initPos.1 == min (L.initPos.1 + 1) x.length)
  vOk B A :=
    B.localOk && A.localOk &&
    (if B.headZone == .atHead then
      let tr := M.trans B.headState.1 B.sym B.choice
      (A.sym == tr.2.1) &&
      (match tr.2.2 with
        | .stay =>
            (A.headZone == .atHead) && (A.headState.1 == tr.1) &&
            (B.sendLeft == none) && (B.sendRight == none)
        | .left =>
            if B.isLeftEdge then
              (A.headZone == .atHead) && (A.headState.1 == tr.1) &&
              (B.sendLeft == none) && (B.sendRight == none)
            else
              (A.headZone != .atHead) && (A.headState.1 == 0) &&
              (B.sendLeft == some ⟨tr.1, pyntmTransStateLt M _ _ _⟩) && (B.sendRight == none)
        | .right =>
            (A.headZone != .atHead) && (A.headState.1 == 0) &&
            (B.sendLeft == none) && (B.sendRight == some ⟨tr.1, pyntmTransStateLt M _ _ _⟩))
    else
      (A.sym == B.sym) && (B.sendLeft == none) && (B.sendRight == none) &&
      (match B.recvLeft, B.recvRight with
        | some q', none => (A.headZone == .atHead) && (A.headState.1 == q'.1)
        | none, some q' => (A.headZone == .atHead) && (A.headState.1 == q'.1)
        | none, none => (A.headZone != .atHead) && (A.headState.1 == 0)
        | some _, some _ => false))
  leftOk t :=
    t.localOk && (t.headZone != .rightOfHead) && (t.recvLeft == none) &&
    t.isLeftEdge && (t.initPos.1 == 0)
  rightOk t :=
    t.localOk && (t.headZone != .leftOfHead) && (t.recvRight == none) &&
    (t.sendRight == none)
  bottomOk t :=
    t.localOk &&
    (if h : t.initPos.1 < x.length then t.sym == TapeSym.ofBool x[t.initPos.1]
     else t.sym == .blank) &&
    (if t.isLeftEdge then (t.headZone == .atHead) && (t.headState.1 == 0)
     else (t.headZone == .rightOfHead) && (t.headState.1 == 0))
  topOk t :=
    t.localOk && (if t.headZone == .atHead then t.headState.1 == 1 else true)

/-- Canonical witness tile at `(t, p)` built from an accepting run of `M` on `x` over `T + 1`
steps. -/
def pyntmWitnessTile (M : PYNTM) (x : Word) (choices : Nat → Bool) (T : Nat)
    (t p : Fin (T + 1)) : PYNTMTile M x :=
  let cfg := M.run x choices t.1
  let hz : HeadZone :=
    if p.1 < cfg.head then .leftOfHead
    else if p.1 = cfg.head then .atHead
    else .rightOfHead
  let hs : Fin (M.numStates + 1) :=
    if p.1 = cfg.head then ⟨cfg.state, pyntmRunStateLt M x choices t.1⟩
    else ⟨0, Nat.succ_pos _⟩
  let ch := choices t.1
  let tr := M.trans cfg.state (cfg.tape cfg.head) ch
  let qNext : Fin (M.numStates + 1) := ⟨tr.1, pyntmTransStateLt M _ _ _⟩
  let sL : Option (Fin (M.numStates + 1)) :=
    if t.1 < T ∧ p.1 = cfg.head ∧ tr.2.2 = .left ∧ 0 < p.1 then some qNext else none
  let sR : Option (Fin (M.numStates + 1)) :=
    if t.1 < T ∧ p.1 = cfg.head ∧ tr.2.2 = .right then some qNext else none
  let rL : Option (Fin (M.numStates + 1)) :=
    if t.1 < T ∧ p.1 = cfg.head + 1 ∧ tr.2.2 = .right then some qNext else none
  let rR : Option (Fin (M.numStates + 1)) :=
    if t.1 < T ∧ p.1 + 1 = cfg.head ∧ tr.2.2 = .left then some qNext else none
  { sym := cfg.tape p.1
    headZone := hz
    headState := hs
    choice := ch
    sendLeft := sL
    sendRight := sR
    recvLeft := rL
    recvRight := rR
    isLeftEdge := decide (p.1 = 0)
    initPos := ⟨min p.1 x.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ }

/-- `pyntmWitnessTile` always satisfies `localOk`. -/
theorem pyntmWitnessTile_localOk (M : PYNTM) (x : Word) (choices : Nat → Bool) (T : Nat)
    (t p : Fin (T + 1)) : (pyntmWitnessTile M x choices T t p).localOk = true := by
  unfold pyntmWitnessTile PYNTMTile.localOk
  dsimp only
  simp only [Bool.and_eq_true]
  constructor
  · by_cases hlt : p.1 < (M.run x choices t.1).head
    · have hne : p.1 ≠ (M.run x choices t.1).head := by omega
      simp [hlt, hne]
    · by_cases heq : p.1 = (M.run x choices t.1).head <;> simp [hlt, heq]
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases h1 : t.1 < T ∧ p.1 = (M.run x choices t.1).head + 1 ∧
        (M.trans (M.run x choices t.1).state
          ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 = .right
    · right
      have h2 : ¬ (t.1 < T ∧ p.1 + 1 = (M.run x choices t.1).head ∧
          (M.trans (M.run x choices t.1).state
            ((M.run x choices t.1).tape (M.run x choices t.1).head)
            (choices t.1)).2.2 = .left) := by
        intro h; rcases h with ⟨_, heq, _⟩; rcases h1 with ⟨_, heq1, _⟩; omega
      simp [h2]
    · left; simp [h1]

/-- Forward direction: an accepting `PYNTM` run produces a valid `(T + 1) × (T + 1)` TI tiling. -/
theorem pyntm_acceptsIn_to_ti2d {M : PYNTM} {x : Word} {T : Nat}
    (hAcc : M.acceptsIn x T) :
    TI2DSatisfiable (compilePYNTMToTI2D M x) (T + 1) := by
  obtain ⟨choices, hchoices⟩ := hAcc
  refine ⟨pyntmWitnessTile M x choices T, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t h0
    have hloc := pyntmWitnessTile_localOk M x choices T t ⟨0, h0⟩
    unfold compilePYNTMToTI2D
    dsimp only
    rw [hloc]
    unfold pyntmWitnessTile
    simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_true]
    refine ⟨⟨⟨?_, ?_⟩, trivial⟩, rfl⟩
    · by_cases h1 : 0 < (M.run x choices t.1).head
      · simp [h1]
      · by_cases h2 : 0 = (M.run x choices t.1).head <;> simp [h1, h2]; omega
    · have hbad : ¬ (t.1 < T ∧ 0 = (M.run x choices t.1).head + 1 ∧
          (M.trans (M.run x choices t.1).state
            ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 = .right) := by
        intro hc; omega
      simp [hbad]
  · intro t h0
    have hloc := pyntmWitnessTile_localOk M x choices T t ⟨T, by omega⟩
    have hhead : (M.run x choices t.1).head ≤ t.1 := M.run_head_le x choices t.1
    unfold compilePYNTMToTI2D
    dsimp only
    have hT_eq : (⟨T + 1 - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ : Fin (T + 1)) = ⟨T, by omega⟩ :=
      Fin.ext (by simp)
    rw [hT_eq, hloc]
    unfold pyntmWitnessTile
    simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    have hne_lt : ¬ (T < (M.run x choices t.1).head) := by omega
    have hnot_lt_T : ¬ (t.1 < T ∧ T = (M.run x choices t.1).head ∧
        (M.trans (M.run x choices t.1).state
          ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 = .right) := by
      intro h; omega
    have hnot_rR : ¬ (t.1 < T ∧ T + 1 = (M.run x choices t.1).head ∧
        (M.trans (M.run x choices t.1).state
          ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 = .left) := by
      intro h; omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases heq : T = (M.run x choices t.1).head <;> simp [hne_lt, heq]
    · simp [hnot_rR]
    · simp [hnot_lt_T]
  · intro p h0
    have hloc := pyntmWitnessTile_localOk M x choices T ⟨0, h0⟩ p
    unfold compilePYNTMToTI2D
    dsimp only
    rw [hloc]
    unfold pyntmWitnessTile
    simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    have hrun0 : M.run x choices 0 = PYNTM.initConfig x := rfl
    have hhead0 : (M.run x choices 0).head = 0 := rfl
    have hst0 : (M.run x choices 0).state = 0 := rfl
    have htp0 : (M.run x choices 0).tape = (PYNTM.initConfig x).tape := rfl
    constructor
    · rw [htp0]
      simp only [PYNTM.initConfig]
      by_cases h1 : p.1 < x.length
      · have hmin : min p.1 x.length = p.1 := Nat.min_eq_left (Nat.le_of_lt h1)
        simp [h1, hmin]
      · have hmin : min p.1 x.length = x.length := Nat.min_eq_right (le_of_not_gt h1)
        simp [h1, hmin]
    · simp only [hhead0, hst0]
      by_cases hp0 : p.1 = 0 <;> simp [hp0]
  · intro p h0
    have hloc := pyntmWitnessTile_localOk M x choices T ⟨T, by omega⟩ p
    unfold compilePYNTMToTI2D
    dsimp only
    have hT_eq : (⟨T + 1 - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ : Fin (T + 1)) = ⟨T, by omega⟩ :=
      Fin.ext (by simp)
    rw [hT_eq, hloc]
    unfold pyntmWitnessTile
    simp only [Bool.true_and, beq_iff_eq]
    split_ifs with hlt heq <;> simp_all [hchoices]
  · intro t p hp
    have hlocL := pyntmWitnessTile_localOk M x choices T t p
    have hlocR := pyntmWitnessTile_localOk M x choices T t ⟨p.1 + 1, hp⟩
    unfold compilePYNTMToTI2D
    dsimp only
    rw [hlocL, hlocR]
    unfold pyntmWitnessTile
    simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨?_, trivial⟩, ?_⟩, ?_⟩, by simp⟩, ?_⟩
    · by_cases h1 : p.1 < (M.run x choices t.1).head <;>
      by_cases h2 : p.1 = (M.run x choices t.1).head <;>
      by_cases h3 : p.1 + 1 < (M.run x choices t.1).head <;>
      by_cases h4 : p.1 + 1 = (M.run x choices t.1).head <;>
      simp [headZoneStepOk, h1, h2, h3, h4] <;> omega
    · have heq : (p.1 + 1 = (M.run x choices t.1).head + 1) ↔
          (p.1 = (M.run x choices t.1).head) := by omega
      by_cases h1 : t.1 < T ∧ p.1 = (M.run x choices t.1).head ∧
          (M.trans (M.run x choices t.1).state
            ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 = .right <;>
      simp [h1, heq]
    · by_cases h1 : t.1 < T ∧ p.1 + 1 = (M.run x choices t.1).head ∧
          (M.trans (M.run x choices t.1).state
            ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 = .left
      · have hpos : 0 < (M.run x choices t.1).head := by omega
        simp [h1, hpos]
      · simp [h1]
    · simp only [Nat.min_def]
      split_ifs <;> omega
  · intro t p ht
    have hlocB := pyntmWitnessTile_localOk M x choices T t p
    have hlocA := pyntmWitnessTile_localOk M x choices T ⟨t.1 + 1, ht⟩ p
    unfold compilePYNTMToTI2D
    dsimp only
    rw [hlocB, hlocA]
    simp only [Bool.true_and, pyntmWitnessTile]
    have hhead_next : (M.run x choices (t.1 + 1)).head =
        match (M.trans (M.run x choices t.1).state
            ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 with
        | .stay => (M.run x choices t.1).head
        | .left => (M.run x choices t.1).head - 1
        | .right => (M.run x choices t.1).head + 1 := rfl
    have hst_next : (M.run x choices (t.1 + 1)).state =
        (M.trans (M.run x choices t.1).state
            ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).1 := rfl
    have htp_next : ∀ q, (M.run x choices (t.1 + 1)).tape q =
        if q = (M.run x choices t.1).head then
          (M.trans (M.run x choices t.1).state
            ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.1
        else (M.run x choices t.1).tape q := fun _ => rfl
    have ht_lt : t.1 < T := by omega
    by_cases hhead : p.1 = (M.run x choices t.1).head
    · have hnotlt : ¬ p.1 < (M.run x choices t.1).head := by omega
      simp only [hnotlt, ↓reduceIte, hhead, beq_self_eq_true, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq, htp_next, hhead_next, hst_next]
      cases hdir : (M.trans (M.run x choices t.1).state
          ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 with
      | stay =>
          simp [ht_lt, hdir, hhead]
      | left =>
          by_cases hp0 : (M.run x choices t.1).head = 0
          · simp [ht_lt, hdir, hhead, hp0]
          · have hlt0 : 0 < (M.run x choices t.1).head := by omega
            have hnotlt_sub : ¬ (M.run x choices t.1).head < (M.run x choices t.1).head - 1 := by
              omega
            have hne_sub : (M.run x choices t.1).head ≠ (M.run x choices t.1).head - 1 := by omega
            simp [ht_lt, hdir, hhead, hp0, hlt0, hnotlt_sub, hne_sub]
      | right =>
          have hlt_add : (M.run x choices t.1).head < (M.run x choices t.1).head + 1 := by omega
          have hne_add : (M.run x choices t.1).head ≠ (M.run x choices t.1).head + 1 := by omega
          simp [ht_lt, hdir, hhead, hlt_add, hne_add]
    · have hhz_false :
          ((if p.1 < (M.run x choices t.1).head then HeadZone.leftOfHead
            else if p.1 = (M.run x choices t.1).head then HeadZone.atHead
            else HeadZone.rightOfHead) == .atHead) = false := by
        split_ifs <;> simp_all
      rw [hhz_false]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        htp_next, hhead_next, hst_next, hhead]
      refine ⟨⟨⟨trivial, by simp [ht_lt, hhead]⟩, by simp [ht_lt, hhead]⟩, ?_⟩
      cases hdir : (M.trans (M.run x choices t.1).state
          ((M.run x choices t.1).tape (M.run x choices t.1).head) (choices t.1)).2.2 with
      | stay =>
          have hs1 : ¬ (t.1 < T ∧ p.1 = (M.run x choices t.1).head + 1 ∧ TapeDir.stay = .right) := by
            simp
          have hs2 : ¬ (t.1 < T ∧ p.1 + 1 = (M.run x choices t.1).head ∧ TapeDir.stay = .left) := by
            simp
          simp only [hdir, hs1, hs2, ↓reduceIte]
          split_ifs <;> simp_all
      | left =>
          have hs1 : ¬ (t.1 < T ∧ p.1 = (M.run x choices t.1).head + 1 ∧ TapeDir.left = .right) := by
            simp
          simp only [hdir, hs1, ↓reduceIte]
          by_cases hs2 : p.1 + 1 = (M.run x choices t.1).head
          · have hsub : p.1 = (M.run x choices t.1).head - 1 := by omega
            have hnotlt : ¬ p.1 < (M.run x choices t.1).head - 1 := by omega
            have hadd_sub : (M.run x choices t.1).head - 1 + 1 = (M.run x choices t.1).head := by
              omega
            simp [ht_lt, hdir, hs2, hnotlt, hsub, hadd_sub]
          · have hnot : ¬ (t.1 < T ∧ p.1 + 1 = (M.run x choices t.1).head ∧ TapeDir.left = .left) := by
              intro h; exact hs2 h.2.1
            have hne_sub : p.1 ≠ (M.run x choices t.1).head - 1 := by omega
            simp [ht_lt, hdir, hnot, hne_sub]
            split_ifs <;> simp_all
      | right =>
          have hs2 : ¬ (t.1 < T ∧ p.1 + 1 = (M.run x choices t.1).head ∧ TapeDir.right = .left) := by
            simp
          simp only [hdir, hs2, ↓reduceIte]
          by_cases hs1 : p.1 = (M.run x choices t.1).head + 1
          · have hnotlt : ¬ p.1 < (M.run x choices t.1).head + 1 := by omega
            simp [ht_lt, hs1, hnotlt]
          · have hnot : ¬ (t.1 < T ∧ p.1 = (M.run x choices t.1).head + 1 ∧ TapeDir.right = .right) := by
              intro h; exact hs1 h.2.1
            simp [ht_lt, hdir, hnot]
            split_ifs <;> simp_all

/-- Backward direction: every valid `(T + 1) × (T + 1)` TI tiling of `compilePYNTMToTI2D M x`
encodes a valid accepting `T`-step computation of `M` on `x`. -/
theorem ti2d_to_pyntm_acceptsIn {M : PYNTM} {x : Word} {T : Nat}
    (hSat : TI2DSatisfiable (compilePYNTMToTI2D M x) (T + 1)) :
    M.acceptsIn x T := by
  obtain ⟨cfg, hValid⟩ := hSat
  have hN : 0 < T + 1 := Nat.succ_pos T
  let choices : Nat → Bool := fun k =>
    if hk : k < T + 1 then (cfg ⟨k, hk⟩ ⟨0, hN⟩).choice else false
  have hchoice_eq : ∀ (t p : Fin (T + 1)), (cfg t p).choice = choices t.1 := by
    intro t p
    have hind : ∀ m : Nat, (hm : m < T + 1) →
        (cfg t ⟨m, hm⟩).choice = (cfg t ⟨0, hN⟩).choice := by
      intro m
      induction m with
      | zero => intro hm; rfl
      | succ m ih =>
          intro hm
          have hh := hValid.horiz_ok t ⟨m, by omega⟩ hm
          simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hh
          rw [← hh.1.1.1.1.2, ih (by omega)]
    dsimp only [choices]
    split_ifs with h
    · exact hind p.1 p.2
    · exact absurd t.2 h
  have hrow_inv : ∀ (t : Fin (T + 1)),
      (∀ p : Fin (T + 1), (cfg t p).isLeftEdge = decide (p.1 = 0)) ∧
      (∀ p : Fin (T + 1), (cfg t p).localOk = true) ∧
      (∃! h : Fin (T + 1), (cfg t h).headZone = .atHead) := by
    intro t
    have hleft : ∀ p : Fin (T + 1), (cfg t p).isLeftEdge = decide (p.1 = 0) := by
      intro p
      cases hp : p.1 with
      | zero =>
          have hl := hValid.left_ok t hN
          simp only [compilePYNTMToTI2D, Bool.and_eq_true] at hl
          have hpeq : p = ⟨0, hN⟩ := Fin.ext hp
          rw [hpeq]; exact hl.1.2
      | succ m =>
          have hh := hValid.horiz_ok t ⟨m, by omega⟩ (by rw [← hp]; exact p.2)
          simp only [compilePYNTMToTI2D, Bool.and_eq_true, Bool.not_eq_true'] at hh
          have hpeq : p = ⟨m + 1, by rw [← hp]; exact p.2⟩ := Fin.ext hp
          rw [hpeq, hh.1.2]; simp
    have hloc : ∀ p : Fin (T + 1), (cfg t p).localOk = true := by
      intro p
      cases hp : p.1 with
      | zero =>
          have hl := hValid.left_ok t hN
          simp only [compilePYNTMToTI2D, Bool.and_eq_true] at hl
          rcases hl with ⟨⟨⟨⟨hloc0, _⟩, _⟩, _⟩, _⟩
          have hpeq : p = ⟨0, hN⟩ := Fin.ext hp
          rw [hpeq]; exact hloc0
      | succ m =>
          have hh := hValid.horiz_ok t ⟨m, by omega⟩ (by rw [← hp]; exact p.2)
          simp only [compilePYNTMToTI2D, Bool.and_eq_true] at hh
          rcases hh with ⟨⟨⟨⟨⟨⟨⟨_, hlocR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          have hpeq : p = ⟨m + 1, by rw [← hp]; exact p.2⟩ := Fin.ext hp
          rw [hpeq]; exact hlocR
    have hzone_mono : ∀ (i j : Fin (T + 1)), i.1 < j.1 →
        ((cfg t i).headZone = .atHead → (cfg t j).headZone = .rightOfHead) ∧
        ((cfg t i).headZone = .rightOfHead → (cfg t j).headZone = .rightOfHead) := by
      intro i j hij
      have hstep : ∀ d : Nat, (hd : i.1 + d + 1 < T + 1) →
          ((cfg t i).headZone = .atHead →
            (cfg t ⟨i.1 + d + 1, hd⟩).headZone = .rightOfHead) ∧
          ((cfg t i).headZone = .rightOfHead →
            (cfg t ⟨i.1 + d + 1, hd⟩).headZone = .rightOfHead) := by
        intro d
        induction d with
        | zero =>
            intro hd
            have hh := hValid.horiz_ok t i hd
            simp only [compilePYNTMToTI2D, Bool.and_eq_true] at hh
            have hzs := hh.1.1.1.1.1.2
            constructor <;> intro h <;> rw [h] at hzs <;>
              cases hnext : (cfg t ⟨i.1 + 1, hd⟩).headZone <;>
              simp [headZoneStepOk, hnext] at hzs <;> rfl
        | succ d ih =>
            intro hd
            have ih' := ih (by omega)
            have hh := hValid.horiz_ok t ⟨i.1 + d + 1, by omega⟩ hd
            simp only [compilePYNTMToTI2D, Bool.and_eq_true] at hh
            have hzs := hh.1.1.1.1.1.2
            constructor <;> intro h
            · have hp' := ih'.1 h
              rw [hp'] at hzs
              cases hnext : (cfg t ⟨i.1 + d + 1 + 1, hd⟩).headZone with
              | rightOfHead => rfl
              | leftOfHead => simp [headZoneStepOk, hnext] at hzs
              | atHead => simp [headZoneStepOk, hnext] at hzs
            · have hp' := ih'.2 h
              rw [hp'] at hzs
              cases hnext : (cfg t ⟨i.1 + d + 1 + 1, hd⟩).headZone with
              | rightOfHead => rfl
              | leftOfHead => simp [headZoneStepOk, hnext] at hzs
              | atHead => simp [headZoneStepOk, hnext] at hzs
      obtain ⟨d, hd_eq⟩ : ∃ d, i.1 + d + 1 = j.1 := ⟨j.1 - i.1 - 1, by omega⟩
      have hd : i.1 + d + 1 < T + 1 := by omega
      have hjeq : j = ⟨i.1 + d + 1, hd⟩ := Fin.ext hd_eq.symm
      rw [hjeq]; exact hstep d hd
    have hex : ∃ h : Fin (T + 1), (cfg t h).headZone = .atHead := by
      have hnot_right0 : (cfg t ⟨0, hN⟩).headZone ≠ .rightOfHead := by
        have hl := hValid.left_ok t hN
        simp only [compilePYNTMToTI2D, Bool.and_eq_true, bne_iff_ne] at hl
        exact hl.1.1.1.2
      have hnot_leftT : (cfg t ⟨T, by omega⟩).headZone ≠ .leftOfHead := by
        have hr := hValid.right_ok t hN
        simp only [compilePYNTMToTI2D, Bool.and_eq_true, bne_iff_ne] at hr
        exact hr.1.1.2
      by_contra hno
      have hall_left : ∀ m : Nat, (hm : m < T + 1) →
          (cfg t ⟨m, hm⟩).headZone = .leftOfHead := by
        intro m
        induction m with
        | zero =>
            intro hm
            cases h0z : (cfg t ⟨0, hm⟩).headZone with
            | leftOfHead => rfl
            | atHead => exfalso; exact hno ⟨⟨0, hm⟩, h0z⟩
            | rightOfHead => exact absurd h0z hnot_right0
        | succ m ihm =>
            intro hm
            have hh := hValid.horiz_ok t ⟨m, by omega⟩ hm
            simp only [compilePYNTMToTI2D, Bool.and_eq_true] at hh
            have hzs := hh.1.1.1.1.1.2
            rw [ihm (by omega)] at hzs
            cases hnz : (cfg t ⟨m + 1, hm⟩).headZone with
            | leftOfHead => rfl
            | atHead => exfalso; exact hno ⟨⟨m + 1, hm⟩, hnz⟩
            | rightOfHead => simp [headZoneStepOk, hnz] at hzs
      exact hnot_leftT (hall_left T (by omega))
    have hex_uniq : ∃! h : Fin (T + 1), (cfg t h).headZone = .atHead := by
      obtain ⟨h, hh⟩ := hex
      refine ⟨h, hh, fun h' hh' => ?_⟩
      dsimp only at hh'
      by_contra hne
      rcases lt_trichotomy h.1 h'.1 with hlt | heq | hgt
      · have := (hzone_mono h h' hlt).1 hh; rw [this] at hh'; cases hh'
      · exact hne (Fin.ext heq.symm)
      · have := (hzone_mono h' h hgt).1 hh'; rw [this] at hh; cases hh
    exact ⟨hleft, hloc, hex_uniq⟩
  have hsim : ∀ (t : Nat) (ht : t < T + 1),
      (M.run x choices t).head < T + 1 ∧
      (∀ p : Fin (T + 1), (cfg ⟨t, ht⟩ p).sym = (M.run x choices t).tape p.1) ∧
      (∀ p : Fin (T + 1), (cfg ⟨t, ht⟩ p).headZone = .atHead ↔ p.1 = (M.run x choices t).head) ∧
      (∀ (p : Fin (T + 1)), p.1 = (M.run x choices t).head →
        (cfg ⟨t, ht⟩ p).headState.1 = (M.run x choices t).state) := by
    intro t
    induction t with
    | zero =>
        intro ht
        have hpos_eq : ∀ (m : Nat) (hm : m < T + 1),
            (cfg ⟨0, ht⟩ ⟨m, hm⟩).initPos.1 = min m x.length := by
          intro m
          induction m with
          | zero =>
              intro hm
              have hl := hValid.left_ok ⟨0, ht⟩ hN
              simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hl
              simpa using hl.2
          | succ m ihm =>
              intro hm
              have hh := hValid.horiz_ok ⟨0, ht⟩ ⟨m, by omega⟩ hm
              simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hh
              rw [hh.2, ihm (by omega)]
              simp only [Nat.min_def]
              split_ifs <;> omega
        have hrun0 : M.run x choices 0 = PYNTM.initConfig x := rfl
        rw [hrun0]
        refine ⟨hN, ?_, ?_, ?_⟩
        · intro p
          have hbot := hValid.bottom_ok p ht
          simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hbot
          have hp := hpos_eq p.1 p.2
          have hp_lt : (cfg ⟨0, ht⟩ p).initPos.1 < x.length ↔ p.1 < x.length := by
            rw [hp]
            constructor
            · intro h
              by_cases hpx : p.1 < x.length
              · exact hpx
              · rw [Nat.min_eq_right (le_of_not_gt hpx)] at h; omega
            · intro h; rw [Nat.min_eq_left (Nat.le_of_lt h)]; exact h
          simp only [PYNTM.initConfig]
          have hs := hbot.1.2
          by_cases hx : p.1 < x.length
          · have hx' : (cfg ⟨0, ht⟩ p).initPos.1 < x.length := hp_lt.mpr hx
            simp only [hx', ↓reduceDIte, beq_iff_eq] at hs
            have hpeq : (cfg ⟨0, ht⟩ p).initPos.1 = p.1 := by
              rw [hp, Nat.min_eq_left (Nat.le_of_lt hx)]
            simp only [hx, ↓reduceDIte]
            rw [hs]
            congr 2
          · have hx' : ¬ (cfg ⟨0, ht⟩ p).initPos.1 < x.length := fun h => hx (hp_lt.mp h)
            simp only [hx', ↓reduceDIte, beq_iff_eq] at hs
            simp only [hx, ↓reduceDIte]
            exact hs
        · intro p
          have hbot := hValid.bottom_ok p ht
          simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hbot
          have hedge := (hrow_inv ⟨0, ht⟩).1 p
          simp only [PYNTM.initConfig]
          have h0_eq : (⟨0, ht⟩ : Fin (T + 1)) = 0 := Fin.ext rfl
          by_cases hp0 : p.1 = 0
          · have hedgeT : (cfg ⟨0, ht⟩ p).isLeftEdge = true := by rw [hedge]; simp [hp0]
            have h2 := hbot.2
            rw [hedgeT, h0_eq] at h2
            simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
            simp [hp0, h2.1]
          · have hedgeF : (cfg ⟨0, ht⟩ p).isLeftEdge = false := by rw [hedge]; simp [hp0]
            have h2 := hbot.2
            rw [hedgeF, h0_eq] at h2
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
            have hne : (cfg 0 p).headZone ≠ .atHead := by rw [h2.1]; decide
            simp [hp0, hne]
        · intro p hp
          have hbot := hValid.bottom_ok p ht
          simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hbot
          have hedge := (hrow_inv ⟨0, ht⟩).1 p
          simp only [PYNTM.initConfig] at hp ⊢
          have hedgeT : (cfg ⟨0, ht⟩ p).isLeftEdge = true := by rw [hedge]; simp [hp]
          have h2 := hbot.2
          rw [hedgeT] at h2
          simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
          exact h2.2
    | succ t ih =>
        intro ht
        have ht' : t < T + 1 := by omega
        obtain ⟨hh_lt, hsym, hhz, hstate⟩ := ih ht'
        set cfg_t := M.run x choices t
        let h_t : Fin (T + 1) := ⟨cfg_t.head, hh_lt⟩
        have hrun_next : M.run x choices (t + 1) = M.step (choices t) cfg_t := rfl
        rw [hrun_next]
        unfold PYNTM.step
        dsimp only
        have h_at : (cfg ⟨t, ht'⟩ h_t).headZone = .atHead := (hhz h_t).mpr rfl
        have h_st : (cfg ⟨t, ht'⟩ h_t).headState.1 = cfg_t.state := hstate h_t rfl
        have h_sy : (cfg ⟨t, ht'⟩ h_t).sym = cfg_t.tape cfg_t.head := hsym h_t
        have h_ch : (cfg ⟨t, ht'⟩ h_t).choice = choices t := hchoice_eq ⟨t, ht'⟩ h_t
        have h_edge : (cfg ⟨t, ht'⟩ h_t).isLeftEdge = decide (cfg_t.head = 0) :=
          (hrow_inv ⟨t, ht'⟩).1 h_t
        -- Vertical tape update at all cells `p`.
        have hsym_next : ∀ p : Fin (T + 1),
            (cfg ⟨t + 1, ht⟩ p).sym =
              (if p.1 = cfg_t.head then
                (M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).2.1
              else cfg_t.tape p.1) := by
          intro p
          have hv := hValid.vert_ok ⟨t, ht'⟩ p ht
          simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hv
          by_cases hp : p.1 = cfg_t.head
          · have hpeq : p = h_t := Fin.ext hp
            subst hpeq
            simp only [h_at, ↓reduceIte, h_st, h_sy, h_ch, Bool.and_eq_true, beq_iff_eq] at hv
            simp only [hp, ↓reduceIte]
            exact hv.2.1
          · have hnot : (cfg ⟨t, ht'⟩ p).headZone ≠ .atHead := fun ha => hp ((hhz p).mp ha)
            simp only [hnot, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hv
            simp only [hp, ↓reduceIte]
            rw [hv.2.1.1.1, hsym p]
        -- Also establish `sendLeft`/`sendRight` at non-head cells and `hv_head` at `h_t`.
        have hv_head := hValid.vert_ok ⟨t, ht'⟩ h_t ht
        simp only [compilePYNTMToTI2D, h_at, ↓reduceIte, h_st, h_sy, h_ch, Bool.and_eq_true,
          beq_iff_eq] at hv_head
        have hnonhead_send : ∀ p : Fin (T + 1), p ≠ h_t →
            (cfg ⟨t, ht'⟩ p).sendLeft = none ∧ (cfg ⟨t, ht'⟩ p).sendRight = none := by
          intro p hp
          have hnot : (cfg ⟨t, ht'⟩ p).headZone ≠ .atHead :=
            fun ha => hp (Fin.ext ((hhz p).mp ha))
          have hv := hValid.vert_ok ⟨t, ht'⟩ p ht
          simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hv
          simp only [hnot, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hv
          exact ⟨hv.2.1.1.2, hv.2.1.2⟩
        -- Helper to extract unique `atHead` characterization from one witnessed `(p_next, q_next)`.
        have huniq_from : ∀ (p_next : Fin (T + 1))
            (hat : (cfg ⟨t + 1, ht⟩ p_next).headZone = .atHead)
            (hst : (cfg ⟨t + 1, ht⟩ p_next).headState.1 =
              (M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).1),
            (∀ p : Fin (T + 1), (cfg ⟨t + 1, ht⟩ p).headZone = .atHead ↔ p.1 = p_next.1) ∧
            (∀ p : Fin (T + 1), p.1 = p_next.1 →
              (cfg ⟨t + 1, ht⟩ p).headState.1 =
                (M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).1) := by
          intro p_next hat hst
          obtain ⟨u, hu, hu_uniq⟩ := (hrow_inv ⟨t + 1, ht⟩).2.2
          have hup : p_next = u := hu_uniq p_next hat
          subst hup
          refine ⟨fun p => ⟨fun hp => by rw [hu_uniq p hp], fun hp => by
            have : p = p_next := Fin.ext hp; rw [this]; exact hat⟩,
            fun p hp => by have : p = p_next := Fin.ext hp; rw [this]; exact hst⟩
        -- Case split on transition direction.
        cases hdir : (M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).2.2 with
        | stay =>
            have hvt := hv_head.2.2
            rw [hdir] at hvt
            simp only [Bool.and_eq_true, beq_iff_eq] at hvt
            obtain ⟨hat, hst⟩ := huniq_from h_t hvt.1.1.1 hvt.1.1.2
            simp only [hdir]
            exact ⟨hh_lt, hsym_next, hat, hst⟩
        | left =>
            by_cases hp0 : cfg_t.head = 0
            · have hedgeT : (cfg ⟨t, ht'⟩ h_t).isLeftEdge = true := by rw [h_edge]; simp [hp0]
              have hvt := hv_head.2.2
              rw [hdir, hedgeT] at hvt
              simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hvt
              obtain ⟨hat, hst⟩ := huniq_from h_t hvt.1.1.1 hvt.1.1.2
              have hh_eq : cfg_t.head - 1 = cfg_t.head := by omega
              simp only [hdir]
              refine ⟨by omega, hsym_next, ?_, ?_⟩
              · intro p; rw [hat p, hh_eq]
              · intro p hp; rw [hh_eq] at hp; exact hst p hp
            · have hedgeF : (cfg ⟨t, ht'⟩ h_t).isLeftEdge = false := by rw [h_edge]; simp [hp0]
              have hvt := hv_head.2.2
              rw [hdir, hedgeF] at hvt
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hvt
              have hsendL := hvt.1.2
              let p_prev : Fin (T + 1) := ⟨cfg_t.head - 1, by omega⟩
              have hh := hValid.horiz_ok ⟨t, ht'⟩ p_prev (by simp [p_prev]; omega)
              simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hh
              have hprev_eq : (⟨p_prev.1 + 1, by simp [p_prev]; omega⟩ : Fin (T + 1)) = h_t :=
                Fin.ext (by simp [p_prev, h_t]; omega)
              have hrecvR : (cfg ⟨t, ht'⟩ p_prev).recvRight =
                  some ⟨(M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).1,
                    pyntmTransStateLt M _ _ _⟩ := by
                have hrl := hh.1.1.2
                rw [hprev_eq] at hrl
                have hsL' : (cfg ⟨t, ht'⟩ h_t).sendLeft =
                    some ⟨(M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).1,
                      pyntmTransStateLt M _ _ _⟩ := by
                  simpa using hsendL
                rw [hsL'] at hrl
                exact hrl.symm
              have hloc_prev := (hrow_inv ⟨t, ht'⟩).2.1 p_prev
              simp only [PYNTMTile.localOk, Bool.and_eq_true, Bool.not_eq_true',
                Bool.and_eq_false_iff] at hloc_prev
              have hrecvL_none : (cfg ⟨t, ht'⟩ p_prev).recvLeft = none := by
                rcases hloc_prev.2 with hl | hr
                · cases hrl : (cfg ⟨t, ht'⟩ p_prev).recvLeft with
                  | none => rfl
                  | some _ => simp [hrl] at hl
                · simp [hrecvR] at hr
              have hne_prev : p_prev ≠ h_t := by
                intro h; have := congrArg Fin.val h; simp [p_prev, h_t] at this; omega
              have hnot_prev : (cfg ⟨t, ht'⟩ p_prev).headZone ≠ .atHead :=
                fun ha => hne_prev (Fin.ext ((hhz p_prev).mp ha))
              have hv_prev := hValid.vert_ok ⟨t, ht'⟩ p_prev ht
              simp only [compilePYNTMToTI2D, hnot_prev, ↓reduceIte, Bool.and_eq_true,
                beq_iff_eq] at hv_prev
              rcases hv_prev with ⟨_, ⟨⟨⟨_, _⟩, _⟩, hmv⟩⟩
              rw [hrecvL_none, hrecvR] at hmv
              simp only [Bool.and_eq_true, beq_iff_eq] at hmv
              obtain ⟨hat, hst⟩ := huniq_from p_prev hmv.1 hmv.2
              simp only [hdir]
              exact ⟨by omega, hsym_next, hat, hst⟩
        | right =>
            have hvt := hv_head.2.2
            rw [hdir] at hvt
            simp only [Bool.and_eq_true, beq_iff_eq] at hvt
            have hsendR := hvt.2
            have hlt_T : cfg_t.head < T := by
              by_contra hge
              have hheq : h_t = ⟨T, by omega⟩ := by
                apply Fin.ext
                change cfg_t.head = T
                omega
              have hr := hValid.right_ok ⟨t, ht'⟩ hN
              simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hr
              have hT_eq : (⟨T + 1 - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin (T + 1)) =
                  ⟨T, by omega⟩ := Fin.ext (by simp)
              rw [hT_eq, ← hheq, hsendR] at hr
              cases hr.2
            let p_next : Fin (T + 1) := ⟨cfg_t.head + 1, by omega⟩
            have hh := hValid.horiz_ok ⟨t, ht'⟩ h_t (by simp [h_t]; omega)
            simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at hh
            have hnext_eq : (⟨h_t.1 + 1, by simp [h_t]; omega⟩ : Fin (T + 1)) = p_next :=
              Fin.ext rfl
            have hrecvL : (cfg ⟨t, ht'⟩ p_next).recvLeft =
                some ⟨(M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).1,
                  pyntmTransStateLt M _ _ _⟩ := by
              have hrl := hh.1.1.1.2
              rw [hnext_eq] at hrl
              have hsR' : (cfg ⟨t, ht'⟩ h_t).sendRight =
                  some ⟨(M.trans cfg_t.state (cfg_t.tape cfg_t.head) (choices t)).1,
                    pyntmTransStateLt M _ _ _⟩ := by
                simpa using hsendR
              rw [hsR'] at hrl
              exact hrl.symm
            have hloc_next := (hrow_inv ⟨t, ht'⟩).2.1 p_next
            simp only [PYNTMTile.localOk, Bool.and_eq_true, Bool.not_eq_true',
              Bool.and_eq_false_iff] at hloc_next
            have hrecvR_none : (cfg ⟨t, ht'⟩ p_next).recvRight = none := by
              rcases hloc_next.2 with hl | hr
              · simp [hrecvL] at hl
              · cases hrr : (cfg ⟨t, ht'⟩ p_next).recvRight with
                | none => rfl
                | some _ => simp [hrr] at hr
            have hne_next : p_next ≠ h_t := by
              intro h; have := congrArg Fin.val h; simp [p_next, h_t] at this
            have hnot_next : (cfg ⟨t, ht'⟩ p_next).headZone ≠ .atHead :=
              fun ha => hne_next (Fin.ext ((hhz p_next).mp ha))
            have hv_next := hValid.vert_ok ⟨t, ht'⟩ p_next ht
            simp only [compilePYNTMToTI2D, hnot_next, ↓reduceIte, Bool.and_eq_true,
              beq_iff_eq] at hv_next
            rcases hv_next with ⟨_, ⟨⟨⟨_, _⟩, _⟩, hmv⟩⟩
            rw [hrecvL, hrecvR_none] at hmv
            simp only [Bool.and_eq_true, beq_iff_eq] at hmv
            obtain ⟨hat, hst⟩ := huniq_from p_next hmv.1 hmv.2
            simp only [hdir]
            exact ⟨by omega, hsym_next, hat, hst⟩
  obtain ⟨hh_lt, _, hhzT, hstateT⟩ := hsim T (by omega)
  let h_T : Fin (T + 1) := ⟨(M.run x choices T).head, hh_lt⟩
  have htop := hValid.top_ok h_T hN
  simp only [compilePYNTMToTI2D, Bool.and_eq_true, beq_iff_eq] at htop
  have hT_eq : (⟨T + 1 - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin (T + 1)) =
      ⟨T, by omega⟩ := Fin.ext (by simp)
  have hatT : (cfg ⟨T, by omega⟩ h_T).headZone = .atHead := (hhzT h_T).mpr rfl
  have hst1 : (cfg ⟨T, by omega⟩ h_T).headState.1 = 1 := by
    have h2 := htop.2
    rw [hT_eq, hatT] at h2
    simpa using h2
  exact ⟨choices, (hstateT h_T rfl).symm.trans hst1⟩

/-- **Main 2D Classical TI `PYNTM` Equivalence (`pyntm_acceptsIn_iff_ti2dSatisfiable`):**
Every 1-tape nondeterministic Turing machine computation of length `T` (`= 2^m - 1` for `NEXP`)
reduces constructively and bidirectionally to open-boundary 2D TI tiling satisfiability on a
`(T + 1) × (T + 1)` grid. -/
theorem pyntm_acceptsIn_iff_ti2dSatisfiable (M : PYNTM) (x : Word) (T : Nat) :
    M.acceptsIn x T ↔ TI2DSatisfiable (compilePYNTMToTI2D M x) (T + 1) :=
  ⟨pyntm_acceptsIn_to_ti2d, ti2d_to_pyntm_acceptsIn⟩

/-- **Verifier Complexity & `NEXP`-Hardness Bridge (`ti2d_nexp_bridge`):**
Unites:
1. Polynomial-in-`N²` (`2^{O(n)}` for `n`-bit binary `N`) witness & local-check bound for
   `TI2DLocalRule` verification (`6 * N²` local edge/boundary checks, `N < 2^n ⇒ N² < 4^n`).
2. Exact exponential-step reduction `M.acceptsIn x (2^m - 1) ↔ TI2DSatisfiable (compilePYNTMToTI2D M x) (2^m)`.
3. Unconditional `InNEXP B` hardness exclusion (`¬ InNP B U`) from
   `PNP.PY86SuccinctCircuitAndNExpModelCore.py86_nexp_hard_not_in_np`. -/
theorem ti2d_nexp_bridge {B : ClockedBasis} {U : Lang}
    (hHard : ∀ L, InNEXP B L → PolyManyOneRed B L U) :
    (∀ (M : PYNTM) (x : Word) (m : Nat),
      M.acceptsIn x (2 ^ m - 1) ↔ TI2DSatisfiable (compilePYNTMToTI2D M x) (2 ^ m)) ∧
    (∀ (n N : Nat), N < 2 ^ n → 6 * N * N ≤ 6 * 4 ^ n) ∧
    ¬ InNP B U := by
  refine ⟨fun M x m => ?_, fun n N hN => ?_, py86_nexp_hard_not_in_np hHard⟩
  · have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have heq : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel hpos
    simpa [heq] using pyntm_acceptsIn_iff_ti2dSatisfiable M x (2 ^ m - 1)
  · have hmul : N * N ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul (Nat.le_of_lt hN) (Nat.le_of_lt hN)
    have h4 : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← Nat.mul_pow]
    nlinarith

/-! ## Section 4: Bounded `Minsky2CM` Unary-Thermometer 2D TI Simulation -/

/-- Tile alphabet for unary-thermometer simulation of a `2`-counter Minsky machine `M : Minsky2CM`
on a `(T + 1) × (T + 1)` open-boundary grid (`pc`, unary register flags `val0`/`val1`, and
boundary markers `edge`/`last`). -/
structure MinskyTI2DTile (M : Minsky2CM) where
  -- Program counter (`M.prog.length` encodes halted state).
  pc : Fin (M.prog.length + 1)
  -- Unary thermometer bit for counter `0` (`true` for `col < c0`).
  val0 : Bool
  -- First-false marker (`col = c0`) for incrementing counter `0`.
  edge0 : Bool
  -- Last-true marker (`col = c0 - 1`) for decrementing counter `0`.
  last0 : Bool
  -- Zero-test flag shared across the row (`c0 = 0`).
  zero0 : Bool
  -- Unary thermometer bit for counter `1` (`true` for `col < c1`).
  val1 : Bool
  -- First-false marker (`col = c1`) for incrementing counter `1`.
  edge1 : Bool
  -- Last-true marker (`col = c1 - 1`) for decrementing counter `1`.
  last1 : Bool
  -- Zero-test flag shared across the row (`c1 = 0`).
  zero1 : Bool
  -- Halted status bit (`true` iff halted at or before this row).
  halted : Bool
  deriving DecidableEq, Repr

/-- Compile `M : Minsky2CM` into a coordinate-independent 2D TI rule verifying bounded halting
from `zeroConfig 2` (`pc = 0, c0 = 0, c1 = 0`) within `T` steps on a `(T + 1) × (T + 1)` grid. -/
def compileMinsky2ToTI2D (M : Minsky2CM) : TI2DLocalRule (MinskyTI2DTile M) where
  hOk L R :=
    (L.pc == R.pc) && (L.halted == R.halted) &&
    (L.zero0 == R.zero0) && (L.zero1 == R.zero1) &&
    (!R.val0 || L.val0) && (!R.val1 || L.val1) &&
    (R.edge0 == (L.val0 && !R.val0)) &&
    (R.edge1 == (L.val1 && !R.val1)) &&
    (L.last0 == (L.val0 && !R.val0)) &&
    (L.last1 == (L.val1 && !R.val1))
  vOk B A :=
    if B.halted then
      A.halted && (A.pc == B.pc) && (A.val0 == B.val0) && (A.val1 == B.val1)
    else
      match M.prog[B.pc.1]? with
      | none => false
      | some .halt => false
      | some (.inc r next) =>
          (!A.halted) && (A.pc.1 == min next M.prog.length) &&
          (if r.1 = 0 then (A.val0 == (B.val0 || B.edge0)) && (A.val1 == B.val1)
           else (A.val0 == B.val0) && (A.val1 == (B.val1 || B.edge1)))
      | some (.decJump r nextZero nextSucc) =>
          (!A.halted) &&
          (if r.1 = 0 then
            (A.val1 == B.val1) &&
            (if B.zero0 then (A.pc.1 == min nextZero M.prog.length) && (A.val0 == B.val0)
             else (A.pc.1 == min nextSucc M.prog.length) && (A.val0 == (B.val0 && !B.last0)))
           else
            (A.val0 == B.val0) &&
            (if B.zero1 then (A.pc.1 == min nextZero M.prog.length) && (A.val1 == B.val1)
             else (A.pc.1 == min nextSucc M.prog.length) && (A.val1 == (B.val1 && !B.last1))))
  leftOk t :=
    (t.zero0 == !t.val0) && (t.zero1 == !t.val1) &&
    (t.edge0 == !t.val0) && (t.edge1 == !t.val1)
  rightOk t :=
    (t.last0 == t.val0) && (t.last1 == t.val1)
  bottomOk t :=
    (!t.halted) && (t.pc.1 == 0) && (!t.val0) && (!t.val1)
  topOk t :=
    match M.prog[t.pc.1]? with
    | none => true
    | some .halt => true
    | some _ => false

/-- Canonical unary-thermometer witness tile for a `Minsky2CM` configuration `c` at column `p`. -/
def minskyWitnessTile (M : Minsky2CM) (c : Minsky2Config) (halted : Bool)
    (p : Nat) : MinskyTI2DTile M :=
  let c0 := c.regs ⟨0, by decide⟩
  let c1 := c.regs ⟨1, by decide⟩
  { pc := ⟨min c.pc M.prog.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    val0 := decide (p < c0)
    edge0 := decide (p = c0)
    last0 := decide (p + 1 = c0)
    zero0 := decide (c0 = 0)
    val1 := decide (p < c1)
    edge1 := decide (p = c1)
    last1 := decide (p + 1 = c1)
    zero1 := decide (c1 = 0)
    halted := halted }

/-- Soundness of unary-thermometer bounds: after `t` steps of `M : Minsky2CM` from `zeroConfig 2`,
both register values remain `≤ t`. -/
theorem minskyStepN_regs_le (M : Minsky2CM) :
    ∀ (t : Nat) (c : Minsky2Config),
      minskyStepN M t (zeroConfig 2) = some c →
      c.regs 0 ≤ t ∧ c.regs 1 ≤ t := by
  intro t
  induction t with
  | zero =>
      intro c hc
      simp only [minskyStepN, detStepN_zero, Option.some.injEq] at hc
      subst hc
      simp [zeroConfig]
  | succ t ih =>
      intro c hc
      simp only [minskyStepN, detStepN_add, detStepN_one] at hc
      cases hprev : minskyStepN M t (zeroConfig 2) with
      | none => simp [minskyStepN] at hprev; rw [hprev] at hc; cases hc
      | some c' =>
          obtain ⟨h0le, h1le⟩ := ih c' hprev
          simp only [minskyStepN] at hprev
          rw [hprev, Option.bind_some] at hc
          unfold minskyStep at hc
          cases hinst : M.prog[c'.pc]? with
          | none => rw [hinst] at hc; cases hc
          | some ins =>
              rw [hinst] at hc
              cases ins with
              | halt => cases hc
              | inc r next =>
                  simp only [Option.some.injEq] at hc; subst hc
                  fin_cases r
                  · exact ⟨by simp [Function.update]; omega, by simp [Function.update]; omega⟩
                  · exact ⟨by simp [Function.update]; omega, by simp [Function.update]; omega⟩
              | decJump r nz ns =>
                  dsimp only at hc
                  by_cases hz : c'.regs r = 0
                  · simp only [hz, ↓reduceIte, Option.some.injEq] at hc; subst hc
                    exact ⟨Nat.le_trans h0le (Nat.le_succ t), Nat.le_trans h1le (Nat.le_succ t)⟩
                  · simp only [hz, ↓reduceIte, Option.some.injEq] at hc; subst hc
                    fin_cases r
                    · exact ⟨by simp [Function.update]; omega, by simp [Function.update]; omega⟩
                    · exact ⟨by simp [Function.update]; omega, by simp [Function.update]; omega⟩

/-! ## Section 5: Executable Kernel `decide` Witnesses -/

/-- **Kernel `decide` Witness 1 (`ti2d_binary_counter_4x4_decide`):**
Verifies that the constant-size `ti2dBinaryCounterGrid 4` satisfies `isValidTI2DTilingBool`,
has `ti2dViolations = 0`, and extracts `bitsOfNat 4 3 = [true, true, false, false]` on the top
row `r = 3` purely from translation-invariant open-boundary rules. -/
theorem ti2d_binary_counter_4x4_decide :
    isValidTI2DTilingBool ti2dBinaryCounterRule 4 (ti2dBinaryCounterGrid 4) = true ∧
    ti2dViolations ti2dBinaryCounterRule 4 (ti2dBinaryCounterGrid 4) = 0 ∧
    (List.finRange 4).map (fun c => (ti2dBinaryCounterGrid 4 ⟨3, by decide⟩ c).currBit) =
      [true, true, false, false] := by
  decide

/-- **Kernel `decide` Witness 2 (`ti2d_binary_counter_corrupt_penalty_decide`):**
Verifies that flipping `currBit` at `(3, 0)` of `ti2dBinaryCounterGrid 4` triggers a strictly
positive local-Hamiltonian violation penalty (`1 ≤ ti2dViolations`). -/
theorem ti2d_binary_counter_corrupt_penalty_decide :
    let bad : TI2DConfig CounterTile 4 := fun r c =>
      let t := ti2dBinaryCounterGrid 4 r c
      if r.1 = 3 ∧ c.1 = 0 then { t with currBit := !t.currBit } else t
    isValidTI2DTilingBool ti2dBinaryCounterRule 4 bad = false ∧
    1 ≤ ti2dViolations ti2dBinaryCounterRule 4 bad := by
  decide

/-- Concrete 2-state `PYNTM` that moves right once and accepts on step `2`. -/
def pyntmStep2Accept : PYNTM where
  numStates := 2
  table :=
    -- State 0: on any tape symbol, transition to state 2 and move right.
    [(2, .b1, .right), (2, .b1, .right),
     (2, .b1, .right), (2, .b1, .right),
     (2, .b1, .right), (2, .b1, .right),
     -- State 1 (accept): self-loop stay.
     (1, .b1, .stay), (1, .b1, .stay),
     (1, .b1, .stay), (1, .b1, .stay),
     (1, .b1, .stay), (1, .b1, .stay),
     -- State 2: transition to accept state 1 and stay.
     (1, .b0, .stay), (1, .b0, .stay),
     (1, .b0, .stay), (1, .b0, .stay),
     (1, .b0, .stay), (1, .b0, .stay)]

/-- **Kernel `decide` Witness 3 (`ti2d_pyntm_3x3_accept_decide`):**
Verifies on a `3 × 3` open-boundary grid (`T = 2`) that `pyntmWitnessTile` for `pyntmStep2Accept`
passes `isValidTI2DTilingBool` with `ti2dViolations = 0`. -/
theorem ti2d_pyntm_3x3_accept_decide :
    let cfg := pyntmWitnessTile pyntmStep2Accept [true] (fun _ => false) 2
    isValidTI2DTilingBool (compilePYNTMToTI2D pyntmStep2Accept [true]) 3 cfg = true ∧
    ti2dViolations (compilePYNTMToTI2D pyntmStep2Accept [true]) 3 cfg = 0 := by
  decide

end PNP.TI2DClassicalNExpTilingCore

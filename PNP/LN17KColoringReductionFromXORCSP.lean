/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicGraphColoringEncodingCore
import PNP.CSPProofComplexityCore

/-!
# Lauria–Nordström Constant-Degree Algebraic Reduction from `1-in-3 SAT` to `k`-Colorability

This module formalizes the constant-degree, bounded-degree gadget reduction from `CSP(1-in-3 SAT)`
to graph `k`-colorability (`k ≥ 3`) underlying Massimo Lauria and Jakob Nordström (*CCC* 2017,
*"Graph Colouring Is Hard for Algorithms Based on Hilbert's Nullstellensatz and Gröbner Bases"*):

1. **Uniform Bounded-Degree Gadget Graph (`Section 1` — `lnColorGraph I k`):**
   - Given any `I : CSPInstance oneInThreeTemplate N` with `M := I.constraints.length` constraints
     and any palette size `3 ≤ k`, constructs an explicit simple graph
     `lnColorGraph I k : SimpleGraphSpec (lnNumVerts M k)` on `M * (k^2 + 3 * k + 9)` vertices.
   - Each constraint block `j : Fin M` carries:
     - `3` variable-occurrence vertices `varOcc j r` linked in a bounded-degree equality chain via
       `(k - 1)`-clique equality gadgets `varEq j r i` to the immediately preceding occurrence of
       the same CSP variable (`prevOcc`);
     - `k` local palette vertices `pal j c` (`j = 0` forms a `K_k` clique; `j > 0` links to `j - 1`
       via `(k - 1)`-clique equality gadgets `palEq j c i`);
     - a `3`-vertex triangle gadget `tri j r` forbidding monochromatic `(0, 0, 0)` and `(1, 1, 1)`;
     - `3` two-vertex NAND gadgets `nand j p s` forbidding pairwise `(1, 1)` on `(0, 1)`, `(0, 2)`,
       and `(1, 2)`.
   - Proves the uniform constant maximum-degree bound `HasMaxDeg (lnColorGraph I k) (3 * k + 9)`
     (`lnColorGraph_maxDeg`), independent of both `N` and `M`.

2. **Exact Equisatisfiability & Unsatisfiability Preservation (`Section 2`):**
   - Proves `lnColorGraph_kColorable_iff` (`IsKColorable (lnColorGraph I k) k ↔ CSPSat I`) and
     `lnColorGraph_not_kColorable_iff` (`¬ IsKColorable (lnColorGraph I k) k ↔ CSPUnsat I`) via
     the `(k - 1)`-clique color-equality lemma and `prevOcc` equality-chain transitivity.

3. **Degree-`1` Polynomial Substitution & Constant-Overhead `PC_F` / `PCR_F` / `NS_F` Pullback
   (`Section 3`):**
   - Exhibits an explicit degree-`≤ 1` variable substitution `lnSubst F I k` mapping every color
     indicator `x_{u, c}` of `lnColorGraph I k` to `0`, `1`, or a single `1-in-3` indicator variable
     `X (homVar w b)` (with `(k - 1)`-clique equality-gadget vertices mapped via cyclic color shifts).
   - Proves that every axiom of `kColorBoolPoly F (lnColorGraph I k) k` maps under `lnSubst F I k`
     to a degree-`≤ 4` `PureNSDerivesAtDeg` combination of `(cspToCNF I).map (clausePoly F)` plus
     Boolean axioms, over **every** `[Field F]` and even when a constraint repeats variables.
   - Derives `pc_kColor_to_baseCSP_degree_preserve`: any `PC_F`, `PCR_F`, `AlgNS_F`, or
     Bayer–De Loera roots-of-unity `PurePCProof`/`PureNSRefutation` of `lnColorGraph I k` pulls
     back constructively to a `PC_F` (or `AlgNS_F`) refutation of `cspToCNF I` with only an
     additive `O(k)` degree overhead and unit multiplicative slope.

## References

- Massimo Lauria and Jakob Nordström (2017), *Graph Colouring Is Hard for Algorithms Based on
  Hilbert's Nullstellensatz and Gröbner Bases*, *32nd Computational Complexity Conference (CCC 2017)*,
  LIPIcs vol. 79, pp. 2:1–2:20 (`doi:10.4230/LIPIcs.CCC.2017.2`).
- Michael R. Garey, David S. Johnson, and Larry Stockmeyer (1976), *Some simplified NP-complete
  graph problems*, *Theoret. Comput. Sci.* 1(3):237–267.
- Justyna Petke and Peter Jeavons (2011), *The order encoding: From tractable CSP to tractable SAT*,
  *SAT 2011*, LNCS vol. 6695, pp. 371–384.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LN17KColoringReductionFromXORCSP

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.AlgebraicProofCore
open PNP.CSPProofComplexityCore
open PNP.BerkholzResolutionWidthHardness (homVar homCNF)
open PNP.AlgebraicGraphColoringEncodingCore

/-! ## Section 1: Uniform Gadget Vertex Layout, Occurrence Chains, & Bounded-Degree Graph -/

section GadgetGraphDefinition

/-- Number of gadget vertices allocated per `1-in-3` constraint block for `k`-coloring:
`3` variable occurrences + `3` triangle vertices + `6` NAND vertices + `k` local palette
vertices + `3 * (k - 1)` variable-equality clique vertices + `k * (k - 1)` palette-equality
clique vertices. -/
def lnBlockSize (k : Nat) : Nat :=
  12 + k + 3 * (k - 1) + k * (k - 1)

/-- Closed-form polynomial identity `lnBlockSize k = k * k + 3 * k + 9` for `3 ≤ k`. -/
theorem lnBlockSize_eq {k : Nat} (hk : 3 ≤ k) :
    lnBlockSize k = k * k + 3 * k + 9 := by
  dsimp only [lnBlockSize]
  have h1 : 3 * (k - 1) + 3 = 3 * k := by omega
  have h2 : k * (k - 1) + k = k * k := by
    calc k * (k - 1) + k = k * (k - 1) + k * 1 := by rw [Nat.mul_one]
      _ = k * (k - 1 + 1) := (Nat.mul_add k (k - 1) 1).symm
      _ = k * k := by rw [Nat.sub_add_cancel (by omega)]
  omega

/-- Total number of vertices in `lnColorGraph I k` for `M` constraints and `k` colors. -/
def lnNumVerts (M k : Nat) : Nat :=
  M * lnBlockSize k

/-- Local vertex role inside a single constraint gadget block of `lnColorGraph I k`. -/
inductive LNLocalVert (k : Nat) where
  -- Occurrence `r ∈ Fin 3` of the `r`-th variable in the `1-in-3` constraint.
  | varOcc (r : Fin 3)
  -- Triangle gadget vertex `r ∈ Fin 3` paired with `varOcc r`.
  | tri (r : Fin 3)
  -- Pairwise NAND gadget vertex (`p ∈ Fin 3` indexes pairs `(0,1),(0,2),(1,2)`, `s ∈ Fin 2`).
  | nand (p : Fin 3) (s : Fin 2)
  -- Local palette vertex representing color `c ∈ Fin k`.
  | pal (c : Fin k)
  -- `(k - 1)`-clique equality-gadget vertex `i` linking `varOcc r` to its preceding occurrence.
  | varEq (r : Fin 3) (i : Fin (k - 1))
  -- `(k - 1)`-clique equality-gadget vertex `i` linking `pal c` to block `j - 1`.
  | palEq (c : Fin k) (i : Fin (k - 1))
  deriving DecidableEq

/-- Encode a local gadget vertex into `Fin (lnBlockSize k)`. -/
def lnLocalToFin {k : Nat} : LNLocalVert k → Fin (lnBlockSize k)
  | .varOcc r => ⟨r.val, by dsimp only [lnBlockSize]; have := r.isLt; omega⟩
  | .tri r => ⟨3 + r.val, by dsimp only [lnBlockSize]; have := r.isLt; omega⟩
  | .nand p s => ⟨6 + 2 * p.val + s.val, by
      dsimp only [lnBlockSize]; have := p.isLt; have := s.isLt; omega⟩
  | .pal c => ⟨12 + c.val, by dsimp only [lnBlockSize]; have := c.isLt; omega⟩
  | .varEq r i => ⟨12 + k + r.val * (k - 1) + i.val, by
      dsimp only [lnBlockSize]
      have hr : r.val + 1 ≤ 3 := r.isLt
      have hmul : (r.val + 1) * (k - 1) ≤ 3 * (k - 1) := Nat.mul_le_mul_right (k - 1) hr
      have hi := i.isLt
      rw [Nat.succ_mul] at hmul; omega⟩
  | .palEq c i => ⟨12 + k + 3 * (k - 1) + c.val * (k - 1) + i.val, by
      dsimp only [lnBlockSize]
      have hc : c.val + 1 ≤ k := c.isLt
      have hmul : (c.val + 1) * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hc
      have hi := i.isLt
      rw [Nat.succ_mul] at hmul; omega⟩

/-- Decode an index `x : Fin (lnBlockSize k)` back into its `LNLocalVert k` role. -/
def lnFinToLocal {k : Nat} (x : Fin (lnBlockSize k)) : LNLocalVert k :=
  if h1 : x.val < 3 then .varOcc ⟨x.val, h1⟩
  else if h2 : x.val < 6 then .tri ⟨x.val - 3, by omega⟩
  else if h3 : x.val < 12 then
    .nand ⟨(x.val - 6) / 2, by omega⟩ ⟨(x.val - 6) % 2, Nat.mod_lt _ (by decide)⟩
  else if h4 : x.val < 12 + k then .pal ⟨x.val - 12, by omega⟩
  else if h5 : x.val < 12 + k + 3 * (k - 1) then
    have hpos : 0 < k - 1 := by
      by_contra h0; have hz : k - 1 = 0 := by omega
      rw [hz] at h5; omega
    let off := x.val - (12 + k)
    .varEq ⟨off / (k - 1), by
        have hlt : off < 3 * (k - 1) := by dsimp only [off]; omega
        exact (Nat.div_lt_iff_lt_mul hpos).mpr hlt⟩
      ⟨off % (k - 1), Nat.mod_lt off hpos⟩
  else
    have hpos : 0 < k - 1 := by
      by_contra h0; have hz : k - 1 = 0 := by omega
      have hlt : x.val < 12 + k + 3 * (k - 1) + k * (k - 1) := x.isLt
      rw [hz] at hlt h5; omega
    let off := x.val - (12 + k + 3 * (k - 1))
    .palEq ⟨off / (k - 1), by
        have hlt : off < k * (k - 1) := by
          have := x.isLt; dsimp only [lnBlockSize] at this; dsimp only [off]; omega
        exact (Nat.div_lt_iff_lt_mul hpos).mpr hlt⟩
      ⟨off % (k - 1), Nat.mod_lt off hpos⟩

/-- `lnFinToLocal` is a left inverse to `lnLocalToFin`. -/
theorem lnFinToLocal_lnLocalToFin {k : Nat} (v : LNLocalVert k) :
    lnFinToLocal (lnLocalToFin v) = v := by
  cases v with
  | varOcc r =>
      have hr := r.isLt
      simp [lnFinToLocal, lnLocalToFin, hr]
  | tri r =>
      have hr := r.isLt
      have h1 : ¬ (3 + r.val < 3) := by omega
      have h2 : 3 + r.val < 6 := by omega
      simp [lnFinToLocal, lnLocalToFin, h1, h2]
  | nand p s =>
      have hp := p.isLt; have hs := s.isLt
      have h1 : ¬ (6 + 2 * p.val + s.val < 3) := by omega
      have h2 : ¬ (6 + 2 * p.val + s.val < 6) := by omega
      have h3 : 6 + 2 * p.val + s.val < 12 := by omega
      dsimp only [lnFinToLocal, lnLocalToFin]
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1 <;> (apply Fin.ext; dsimp only; omega)
  | pal c =>
      have hc := c.isLt
      have h1 : ¬ (12 + c.val < 3) := by omega
      have h2 : ¬ (12 + c.val < 6) := by omega
      have h3 : ¬ (12 + c.val < 12) := by omega
      have h4 : 12 + c.val < 12 + k := by omega
      dsimp only [lnFinToLocal, lnLocalToFin]
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  | varEq r i =>
      have hr := r.isLt; have hi := i.isLt
      have hpos : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
      have hmul : (r.val + 1) * (k - 1) ≤ 3 * (k - 1) := Nat.mul_le_mul_right (k - 1) hr
      rw [Nat.succ_mul] at hmul
      have h1 : ¬ (12 + k + r.val * (k - 1) + i.val < 3) := by omega
      have h2 : ¬ (12 + k + r.val * (k - 1) + i.val < 6) := by omega
      have h3 : ¬ (12 + k + r.val * (k - 1) + i.val < 12) := by omega
      have h4 : ¬ (12 + k + r.val * (k - 1) + i.val < 12 + k) := by omega
      have h5 : 12 + k + r.val * (k - 1) + i.val < 12 + k + 3 * (k - 1) := by omega
      dsimp only [lnFinToLocal, lnLocalToFin]
      simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
      have hoff : 12 + k + r.val * (k - 1) + i.val - (12 + k) = r.val * (k - 1) + i.val := by omega
      congr 1
      · apply Fin.ext; dsimp only; rw [hoff, Nat.mul_comm, Nat.mul_add_div hpos,
          Nat.div_eq_of_lt hi, Nat.add_zero]
      · apply Fin.ext; dsimp only; rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  | palEq c i =>
      have hc := c.isLt; have hi := i.isLt
      have hpos : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
      have h1 : ¬ (12 + k + 3 * (k - 1) + c.val * (k - 1) + i.val < 3) := by omega
      have h2 : ¬ (12 + k + 3 * (k - 1) + c.val * (k - 1) + i.val < 6) := by omega
      have h3 : ¬ (12 + k + 3 * (k - 1) + c.val * (k - 1) + i.val < 12) := by omega
      have h4 : ¬ (12 + k + 3 * (k - 1) + c.val * (k - 1) + i.val < 12 + k) := by omega
      have h5 : ¬ (12 + k + 3 * (k - 1) + c.val * (k - 1) + i.val < 12 + k + 3 * (k - 1)) := by omega
      dsimp only [lnFinToLocal, lnLocalToFin]
      simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
      have hoff : 12 + k + 3 * (k - 1) + c.val * (k - 1) + i.val - (12 + k + 3 * (k - 1)) =
          c.val * (k - 1) + i.val := by omega
      congr 1
      · apply Fin.ext; dsimp only; rw [hoff, Nat.mul_comm, Nat.mul_add_div hpos,
          Nat.div_eq_of_lt hi, Nat.add_zero]
      · apply Fin.ext; dsimp only; rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

/-- `lnFinToLocal` is a right inverse to `lnLocalToFin`. -/
theorem lnLocalToFin_lnFinToLocal {k : Nat} (x : Fin (lnBlockSize k)) :
    lnLocalToFin (lnFinToLocal x) = x := by
  dsimp only [lnFinToLocal]
  split_ifs with h1 h2 h3 h4 h5
  · apply Fin.ext; rfl
  · apply Fin.ext; dsimp only [lnLocalToFin]; omega
  · apply Fin.ext; dsimp only [lnLocalToFin]; omega
  · apply Fin.ext; dsimp only [lnLocalToFin]; omega
  · apply Fin.ext; dsimp only [lnLocalToFin]
    have hdm := Nat.div_add_mod (x.val - (12 + k)) (k - 1)
    rw [Nat.mul_comm] at hdm; omega
  · apply Fin.ext; dsimp only [lnLocalToFin]
    have hdm := Nat.div_add_mod (x.val - (12 + k + 3 * (k - 1))) (k - 1)
    rw [Nat.mul_comm] at hdm; omega

/-- Global vertex encoding `(j, loc) ↦ Fin (lnNumVerts M k)`. -/
def lnVert {M k : Nat} (j : Fin M) (loc : LNLocalVert k) : Fin (lnNumVerts M k) :=
  ⟨j.val * lnBlockSize k + (lnLocalToFin loc).val, by
    dsimp only [lnNumVerts]
    have hj : j.val + 1 ≤ M := j.isLt
    have hloc := (lnLocalToFin loc).isLt
    calc j.val * lnBlockSize k + (lnLocalToFin loc).val
        < j.val * lnBlockSize k + lnBlockSize k := Nat.add_lt_add_left hloc _
      _ = (j.val + 1) * lnBlockSize k := by rw [Nat.succ_mul]
      _ ≤ M * lnBlockSize k := Nat.mul_le_mul_right _ hj⟩

/-- Global vertex decoding `Fin (lnNumVerts M k) → Fin M × LNLocalVert k`. -/
def lnDecodeVert {M k : Nat} (u : Fin (lnNumVerts M k)) : Fin M × LNLocalVert k :=
  have hB : 0 < lnBlockSize k := by dsimp only [lnBlockSize]; omega
  (⟨u.val / lnBlockSize k, (Nat.div_lt_iff_lt_mul hB).mpr u.isLt⟩,
   lnFinToLocal ⟨u.val % lnBlockSize k, Nat.mod_lt u.val hB⟩)

/-- `lnDecodeVert` is a left inverse to `lnVert`. -/
@[simp] theorem lnDecodeVert_lnVert {M k : Nat} (j : Fin M) (loc : LNLocalVert k) :
    lnDecodeVert (lnVert j loc) = (j, loc) := by
  have hB : 0 < lnBlockSize k := by dsimp only [lnBlockSize]; omega
  have hloc := (lnLocalToFin loc).isLt
  dsimp only [lnDecodeVert, lnVert]
  refine Prod.ext (Fin.ext ?_) ?_
  · dsimp only
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hloc, Nat.add_zero]
  · have hmod : (⟨(j.val * lnBlockSize k + (lnLocalToFin loc).val) % lnBlockSize k,
        Nat.mod_lt _ hB⟩ : Fin (lnBlockSize k)) = lnLocalToFin loc := by
      apply Fin.ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hloc]
    rw [hmod, lnFinToLocal_lnLocalToFin]

/-- `lnDecodeVert` is a right inverse to `lnVert`. -/
@[simp] theorem lnVert_lnDecodeVert {M k : Nat} (u : Fin (lnNumVerts M k)) :
    lnVert (lnDecodeVert u).1 (lnDecodeVert u).2 = u := by
  have hB : 0 < lnBlockSize k := by dsimp only [lnBlockSize]; omega
  apply Fin.ext
  dsimp only [lnVert, lnDecodeVert]
  rw [lnLocalToFin_lnFinToLocal]
  dsimp only
  have h := Nat.div_add_mod u.val (lnBlockSize k)
  rw [Nat.mul_comm] at h; exact h

/-- Injectivity of `lnVert`. -/
theorem lnVert_inj {M k : Nat} {j₁ j₂ : Fin M} {l₁ l₂ : LNLocalVert k}
    (h : lnVert j₁ l₁ = lnVert j₂ l₂) : j₁ = j₂ ∧ l₁ = l₂ := by
  have hd := congrArg lnDecodeVert h
  simp only [lnDecodeVert_lnVert] at hd
  exact Prod.mk.inj hd

/-- Extract the `r`-th variable index (`r : Fin 3`) of a `1-in-3 SAT` constraint. -/
def oneInThreeScope {N : Nat} (con : CSPConstraint oneInThreeTemplate N) (r : Fin 3) : Fin N :=
  con.scope (Fin.cast (by have h := List.mem_singleton.mp con.rel_mem; rw [h]; rfl) r)

/-- Exact satisfaction characterization for a `1-in-3 SAT` constraint via `oneInThreeScope`. -/
theorem oneInThreeScope_satisfiedBy_iff {N : Nat}
    (con : CSPConstraint oneInThreeTemplate N) (φ : Fin N → Fin 2) :
    con.satisfiedBy φ = true ↔
      (φ (oneInThreeScope con 0)).val + (φ (oneInThreeScope con 1)).val +
        (φ (oneInThreeScope con 2)).val = 1 := by
  rcases con with ⟨rel, hmem, scope⟩
  have hrel : rel = oneInThreeRel := List.mem_singleton.mp hmem
  subst hrel
  dsimp only [CSPConstraint.satisfiedBy, oneInThreeScope, oneInThreeRel]
  simp only [decide_eq_true_eq, Fin.cast_refl, id_eq]

/-- Variable index occurring at constraint `j : Fin I.constraints.length`, slot `r : Fin 3`. -/
def occVar {N : Nat} (I : CSPInstance oneInThreeTemplate N)
    (j : Fin I.constraints.length) (r : Fin 3) : Fin N :=
  oneInThreeScope I.constraints[j.val] r

/-- Variable index at flat occurrence index `t < 3 * I.constraints.length`. -/
def occVarFlat {N : Nat} (I : CSPInstance oneInThreeTemplate N)
    {t : Nat} (ht : t < 3 * I.constraints.length) : Fin N :=
  occVar I ⟨t / 3, by omega⟩ ⟨t % 3, Nat.mod_lt t (by decide)⟩

/-- Helper scanning downward from `m` for the largest flat occurrence `< m` of variable `w`. -/
def prevOccAux {N : Nat} (I : CSPInstance oneInThreeTemplate N) (w : Fin N) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
      if hm : m < 3 * I.constraints.length then
        if occVarFlat I hm = w then some m else prevOccAux I w m
      else prevOccAux I w m

/-- Immediately preceding flat occurrence `< 3 * j + r` of the same CSP variable as `(j, r)`. -/
def prevOcc {N : Nat} (I : CSPInstance oneInThreeTemplate N)
    (j : Fin I.constraints.length) (r : Fin 3) : Option Nat :=
  prevOccAux I (occVar I j r) (3 * j.val + r.val)

/-- Helper scanning upward from `m` for the smallest flat occurrence `≥ m` of variable `w`. -/
def nextOccAux {N : Nat} (I : CSPInstance oneInThreeTemplate N) (w : Fin N) :
    Nat → Nat → Option Nat
  | _, 0 => none
  | m, fuel + 1 =>
      if hm : m < 3 * I.constraints.length then
        if occVarFlat I hm = w then some m else nextOccAux I w (m + 1) fuel
      else none

/-- Immediately succeeding flat occurrence `> 3 * j + r` of the same CSP variable as `(j, r)`. -/
def nextOcc {N : Nat} (I : CSPInstance oneInThreeTemplate N)
    (j : Fin I.constraints.length) (r : Fin 3) : Option Nat :=
  let t := 3 * j.val + r.val
  nextOccAux I (occVar I j r) (t + 1) (3 * I.constraints.length - (t + 1))

private theorem prevOccAux_spec {N : Nat} (I : CSPInstance oneInThreeTemplate N) (w : Fin N) :
    ∀ m s : Nat, prevOccAux I w m = some s →
      ∃ hs : s < 3 * I.constraints.length,
        s < m ∧ occVarFlat I hs = w ∧
        ∀ u (hu : u < 3 * I.constraints.length), s < u → u < m → occVarFlat I hu ≠ w := by
  intro m
  induction m with
  | zero => intro s h; cases h
  | succ m ih =>
      intro s h
      dsimp only [prevOccAux] at h
      split_ifs at h with hm heq
      · injection h with hs; subst hs
        exact ⟨hm, Nat.lt_succ_self _, heq, fun u _ h1 h2 => by omega⟩
      · obtain ⟨hs, hsm, hw, hno⟩ := ih s h
        refine ⟨hs, Nat.lt_succ_of_lt hsm, hw, fun u hu hsu hum => ?_⟩
        by_cases hmu : u = m
        · subst hmu; exact heq
        · exact hno u hu hsu (by omega)
      · obtain ⟨hs, hsm, hw, hno⟩ := ih s h
        exact ⟨hs, Nat.lt_succ_of_lt hsm, hw, fun u hu hsu hum => hno u hu hsu (by omega)⟩

private theorem prevOccAux_eq_none_iff {N : Nat} (I : CSPInstance oneInThreeTemplate N) (w : Fin N) :
    ∀ m : Nat, prevOccAux I w m = none ↔
      ∀ u (hu : u < 3 * I.constraints.length), u < m → occVarFlat I hu ≠ w := by
  intro m
  induction m with
  | zero => simp [prevOccAux]
  | succ m ih =>
      dsimp only [prevOccAux]
      split_ifs with hm heq
      · constructor
        · intro h; cases h
        · intro hall; exact absurd heq (hall m hm (Nat.lt_succ_self _))
      · rw [ih]; constructor
        · intro hall u hu hum
          by_cases hmu : u = m
          · subst hmu; exact heq
          · exact hall u hu (by omega)
        · intro hall u hu hum; exact hall u hu (Nat.lt_succ_of_lt hum)
      · rw [ih]; constructor
        · intro hall u hu hum; exact hall u hu (by omega)
        · intro hall u hu hum; exact hall u hu (Nat.lt_succ_of_lt hum)

private theorem prevOccAux_eq_some_of_witness {N : Nat} (I : CSPInstance oneInThreeTemplate N)
    (w : Fin N) {m s : Nat} (hs : s < 3 * I.constraints.length) (hsm : s < m)
    (hw : occVarFlat I hs = w)
    (hno : ∀ u (hu : u < 3 * I.constraints.length), s < u → u < m → occVarFlat I hu ≠ w) :
    prevOccAux I w m = some s := by
  induction m with
  | zero => omega
  | succ m ih =>
      dsimp only [prevOccAux]
      split_ifs with hm heq
      · by_cases hsm' : s = m
        · subst hsm'; rfl
        · exfalso; exact hno m hm (by omega) (Nat.lt_succ_self _) heq
      · by_cases hsm' : s = m
        · subst hsm'; exact absurd hw heq
        · exact ih (by omega) fun u hu hsu hum => hno u hu hsu (Nat.lt_succ_of_lt hum)
      · exact ih (by omega) fun u hu hsu hum => hno u hu hsu (Nat.lt_succ_of_lt hum)

private theorem nextOccAux_eq_some_of_witness {N : Nat} (I : CSPInstance oneInThreeTemplate N)
    (w : Fin N) :
    ∀ fuel m t : Nat, (ht : t < 3 * I.constraints.length) →
      m ≤ t → t < m + fuel → occVarFlat I ht = w →
      (∀ u (hu : u < 3 * I.constraints.length), m ≤ u → u < t → occVarFlat I hu ≠ w) →
      nextOccAux I w m fuel = some t := by
  intro fuel
  induction fuel with
  | zero => intro m t _ h1 h2; omega
  | succ fuel ih =>
      intro m t ht hmt htf hw hno
      have hm : m < 3 * I.constraints.length := by omega
      dsimp only [nextOccAux]
      simp only [hm, ↓reduceDIte]
      split_ifs with heq
      · by_cases hEq : m = t
        · subst hEq; rfl
        · exfalso; exact hno m hm (le_refl _) (by omega) heq
      · by_cases hEq : m = t
        · subst hEq; exact absurd hw heq
        · exact ih (m + 1) t ht (by omega) (by omega) hw
            fun u hu h1 h2 => hno u hu (by omega) h2

private theorem prevOcc_iff_nextOcc {N : Nat} (I : CSPInstance oneInThreeTemplate N)
    (j₁ j₂ : Fin I.constraints.length) (r₁ r₂ : Fin 3) :
    prevOcc I j₂ r₂ = some (3 * j₁.val + r₁.val) ↔
      nextOcc I j₁ r₁ = some (3 * j₂.val + r₂.val) := by
  have ht1 : 3 * j₁.val + r₁.val < 3 * I.constraints.length := by
    have := j₁.isLt; have := r₁.isLt; omega
  have ht2 : 3 * j₂.val + r₂.val < 3 * I.constraints.length := by
    have := j₂.isLt; have := r₂.isLt; omega
  have hf1 : occVarFlat I ht1 = occVar I j₁ r₁ := by
    dsimp only [occVarFlat]
    have hdiv : (3 * j₁.val + r₁.val) / 3 = j₁.val := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt r₁.isLt, Nat.add_zero]
    have hmod : (3 * j₁.val + r₁.val) % 3 = r₁.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt]
    congr 1 <;> exact Fin.ext (by assumption)
  have hf2 : occVarFlat I ht2 = occVar I j₂ r₂ := by
    dsimp only [occVarFlat]
    have hdiv : (3 * j₂.val + r₂.val) / 3 = j₂.val := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt r₂.isLt, Nat.add_zero]
    have hmod : (3 * j₂.val + r₂.val) % 3 = r₂.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r₂.isLt]
    congr 1 <;> exact Fin.ext (by assumption)
  constructor
  · intro hp
    obtain ⟨_, hlt, hw, hno⟩ := prevOccAux_spec I (occVar I j₂ r₂) _ _ hp
    have hweq : occVar I j₁ r₁ = occVar I j₂ r₂ := by rw [← hf1]; exact hw
    dsimp only [nextOcc]
    refine nextOccAux_eq_some_of_witness I (occVar I j₁ r₁) _ _ _ ht2 (by omega) (by omega)
      (by rw [hf2, hweq]) fun u hu h1 h2 => ?_
    rw [hweq]; exact hno u hu (by omega) h2
  · intro hn
    have hspec : ∀ fuel m t, nextOccAux I (occVar I j₁ r₁) m fuel = some t →
        ∃ ht : t < 3 * I.constraints.length,
          m ≤ t ∧ occVarFlat I ht = occVar I j₁ r₁ ∧
          ∀ u (hu : u < 3 * I.constraints.length), m ≤ u → u < t → occVarFlat I hu ≠ occVar I j₁ r₁ := by
      intro fuel
      induction fuel with
      | zero => intro _ _ h; cases h
      | succ fuel ih =>
          intro m t h
          dsimp only [nextOccAux] at h
          split_ifs at h with hm heq
          · injection h with hmt; subst hmt
            exact ⟨hm, le_refl _, heq, fun u _ h1 h2 => by omega⟩
          · obtain ⟨ht, hmt, hw, hno⟩ := ih (m + 1) t h
            refine ⟨ht, by omega, hw, fun u hu h1 h2 => ?_⟩
            by_cases hum : u = m
            · subst hum; exact heq
            · exact hno u hu (by omega) h2
    obtain ⟨_, hle, hw, hno⟩ := hspec _ _ _ hn
    have hweq : occVar I j₂ r₂ = occVar I j₁ r₁ := by rw [← hf2]; exact hw
    dsimp only [prevOcc]
    rw [hweq]
    exact prevOccAux_eq_some_of_witness I (occVar I j₁ r₁) ht1 (by omega) hf1
      fun u hu h1 h2 => hno u hu (by omega) h2

/-- Pair of constraint slots `(r₁, r₂)` forbidden from simultaneously taking value `1` by NAND
gadget `p : Fin 3`. -/
def nandPair (p : Fin 3) : Fin 3 × Fin 3 :=
  match p.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | _ => (1, 2)

/-- Directed raw edge relation of `lnColorGraph I k` on decoded `(block, localRole)` pairs.
Each clause enforces `u ≠ v`; the undirected adjacency matrix symmetrizes this relation. -/
def lnEdgeRaw {N : Nat} (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (u v : Fin I.constraints.length × LNLocalVert k) : Bool :=
  match u.2, v.2 with
  -- (1) Base palette clique at block 0
  | .pal c₁, .pal c₂ => decide (u.1.val = 0 ∧ v.1.val = 0 ∧ c₁ ≠ c₂)
  -- (2) Palette equality chain (j > 0)
  | .palEq c₁ i₁, .palEq c₂ i₂ =>
      decide (0 < u.1.val ∧ u.1 = v.1 ∧ c₁ = c₂ ∧ i₁ ≠ i₂)
  | .palEq c₁ _, .pal c₂ =>
      decide (0 < u.1.val ∧ c₁ = c₂ ∧ (v.1.val = u.1.val ∨ v.1.val + 1 = u.1.val))
  -- (3) Variable-occurrence pinning to {0, 1}
  | .varOcc _, .pal c => decide (u.1 = v.1 ∧ 2 ≤ c.val)
  -- (4) Variable-occurrence equality chain
  | .varEq r₁ i₁, .varEq r₂ i₂ =>
      match prevOcc I u.1 r₁ with
      | some _ => decide (u.1 = v.1 ∧ r₁ = r₂ ∧ i₁ ≠ i₂)
      | none => false
  | .varEq r₁ _, .varOcc r₂ =>
      match prevOcc I u.1 r₁ with
      | some s =>
          decide ((u.1 = v.1 ∧ r₁ = r₂) ∨ (3 * v.1.val + r₂.val = s))
      | none => false
  -- (5) Triangle gadget
  | .tri r₁, .tri r₂ => decide (u.1 = v.1 ∧ r₁ ≠ r₂)
  | .tri r₁, .varOcc r₂ => decide (u.1 = v.1 ∧ r₁ = r₂)
  | .tri _, .pal c => decide (u.1 = v.1 ∧ 3 ≤ c.val)
  -- (6) Pairwise NAND gadgets
  | .nand p₁ s₁, .nand p₂ s₂ => decide (u.1 = v.1 ∧ p₁ = p₂ ∧ s₁ ≠ s₂)
  | .nand p s, .varOcc r =>
      decide (u.1 = v.1 ∧ ((s.val = 0 ∧ r = (nandPair p).1) ∨ (s.val = 1 ∧ r = (nandPair p).2)))
  | .nand _ _, .pal c => decide (u.1 = v.1 ∧ (c.val = 0 ∨ 3 ≤ c.val))
  | _, _ => false

private theorem lnEdgeRaw_irrefl {N : Nat} (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (u : Fin I.constraints.length × LNLocalVert k) :
    lnEdgeRaw I k u u = false := by
  rcases u with ⟨j, loc⟩
  cases loc with
  | varOcc r => rfl
  | tri r => simp [lnEdgeRaw]
  | nand p s => simp [lnEdgeRaw]
  | pal c => simp [lnEdgeRaw]
  | varEq r i =>
      dsimp only [lnEdgeRaw]
      cases prevOcc I j r <;> simp
  | palEq c i => simp [lnEdgeRaw]

/-- **Lauria–Nordström Bounded-Degree `k`-Colorability Gadget Graph (`lnColorGraph I k`):**
compiles any `1-in-3 SAT` instance `I` (`M` constraints) into an undirected simple graph on
`M * (k^2 + 3 * k + 9)` vertices with constant maximum vertex degree `≤ 3 * k + 9`. -/
def lnColorGraph {N : Nat} (I : CSPInstance oneInThreeTemplate N) (k : Nat) :
    SimpleGraphSpec (lnNumVerts I.constraints.length k) where
  adj u v :=
    let du := lnDecodeVert u
    let dv := lnDecodeVert v
    lnEdgeRaw I k du dv || lnEdgeRaw I k dv du
  symm u v := Bool.or_comm _ _
  irrefl u := by simp [lnEdgeRaw_irrefl]

/-- Convenient adjacency characterization on encoded `(block, localRole)` pairs. -/
theorem lnColorGraph_adj_lnVert {N : Nat} (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (j₁ j₂ : Fin I.constraints.length) (l₁ l₂ : LNLocalVert k) :
    (lnColorGraph I k).adj (lnVert j₁ l₁) (lnVert j₂ l₂) = true ↔
      lnEdgeRaw I k (j₁, l₁) (j₂, l₂) = true ∨ lnEdgeRaw I k (j₂, l₂) (j₁, l₁) = true := by
  simp [lnColorGraph, lnDecodeVert_lnVert]

/-- Explicit candidate neighbor list for decoded vertex `(j, loc)` in `lnColorGraph I k`. -/
def lnCandNbrsLoc {N : Nat} (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (j : Fin I.constraints.length) : LNLocalVert k →
    List (Fin (lnNumVerts I.constraints.length k)) :=
  let M := I.constraints.length
  fun loc =>
  match loc with
  | .varOcc r =>
      let pals := (List.finRange k).map fun c => lnVert j (.pal c)
      let tris := [lnVert j (.tri r)]
      let nands := (List.finRange 3).flatMap fun p =>
        [lnVert j (.nand p 0), lnVert j (.nand p 1)]
      let eqBack := (List.finRange (k - 1)).map fun i => lnVert j (.varEq r i)
      let eqFwd := match nextOcc I j r with
        | some t =>
            if ht : t < 3 * M then
              (List.finRange (k - 1)).map fun i =>
                lnVert ⟨t / 3, by omega⟩ (.varEq ⟨t % 3, Nat.mod_lt t (by decide)⟩ i)
            else []
        | none => []
      pals ++ tris ++ nands ++ eqBack ++ eqFwd
  | .tri _ =>
      ((List.finRange 3).map fun r' => lnVert j (.tri r')) ++
      ((List.finRange 3).map fun r' => lnVert j (.varOcc r')) ++
      ((List.finRange k).map fun c => lnVert j (.pal c))
  | .nand p _ =>
      [lnVert j (.nand p 0), lnVert j (.nand p 1),
       lnVert j (.varOcc (nandPair p).1), lnVert j (.varOcc (nandPair p).2)] ++
      ((List.finRange k).map fun c => lnVert j (.pal c))
  | .pal c =>
      let cliqueOrBack :=
        if j.val = 0 then (List.finRange k).map fun c' => lnVert j (.pal c')
        else (List.finRange (k - 1)).map fun i => lnVert j (.palEq c i)
      let fwd :=
        if hj1 : j.val + 1 < M then
          (List.finRange (k - 1)).map fun i => lnVert ⟨j.val + 1, hj1⟩ (.palEq c i)
        else []
      let pins :=
        ((List.finRange 3).map fun r => lnVert j (.varOcc r)) ++
        ((List.finRange 3).map fun r => lnVert j (.tri r)) ++
        ((List.finRange 3).flatMap fun p => [lnVert j (.nand p 0), lnVert j (.nand p 1)])
      cliqueOrBack ++ fwd ++ pins
  | .varEq r _ =>
      let cliq := (List.finRange (k - 1)).map fun i => lnVert j (.varEq r i)
      let selfV := [lnVert j (.varOcc r)]
      let prevV := match prevOcc I j r with
        | some s =>
            if hs : s < 3 * M then
              [lnVert ⟨s / 3, by omega⟩ (.varOcc ⟨s % 3, Nat.mod_lt s (by decide)⟩)]
            else []
        | none => []
      cliq ++ selfV ++ prevV
  | .palEq c _ =>
      let cliq := (List.finRange (k - 1)).map fun i => lnVert j (.palEq c i)
      let prevP :=
        if hpos : 0 < j.val then
          [lnVert j (.pal c), lnVert ⟨j.val - 1, by have := j.isLt; omega⟩ (.pal c)]
        else []
      cliq ++ prevP

/-- Explicit candidate neighbor list for vertex `u` in `lnColorGraph I k`, used to prove
`HasMaxDeg (lnColorGraph I k) (3 * k + 9)` constructively. -/
def lnCandNbrs {N : Nat} (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (u : Fin (lnNumVerts I.constraints.length k)) :
    List (Fin (lnNumVerts I.constraints.length k)) :=
  lnCandNbrsLoc I k (lnDecodeVert u).1 (lnDecodeVert u).2

private theorem lnCandNbrs_length_le {N : Nat} (I : CSPInstance oneInThreeTemplate N) {k : Nat}
    (hk : 3 ≤ k) (u : Fin (lnNumVerts I.constraints.length k)) :
    (lnCandNbrs I k u).length ≤ 3 * k + 9 := by
  dsimp only [lnCandNbrs]
  generalize (lnDecodeVert u).1 = j
  generalize (lnDecodeVert u).2 = loc
  dsimp only [lnCandNbrsLoc]
  cases loc with
  | varOcc r =>
      have hn6 : ((List.finRange 3).flatMap fun p =>
          [lnVert (M := I.constraints.length) (k := k) j (.nand p 0),
           lnVert (M := I.constraints.length) (k := k) j (.nand p 1)]).length = 6 := by
        simp [List.finRange]
      have hfwd : (match nextOcc I j r with
          | some t =>
              if ht : t < 3 * I.constraints.length then
                (List.finRange (k - 1)).map fun i =>
                  lnVert (M := I.constraints.length) ⟨t / 3, by omega⟩
                    (.varEq ⟨t % 3, Nat.mod_lt t (by decide)⟩ i)
              else []
          | none => []).length ≤ k - 1 := by
        cases nextOcc I j r with
        | none => simp
        | some t => dsimp only; split_ifs <;> simp
      simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton, hn6]
      omega
  | tri r =>
      simp only [List.length_append, List.length_map, List.length_finRange]; omega
  | nand p s =>
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_finRange]; omega
  | pal c =>
      have hn6 : ((List.finRange 3).flatMap fun p =>
          [lnVert (M := I.constraints.length) (k := k) j (.nand p 0),
           lnVert (M := I.constraints.length) (k := k) j (.nand p 1)]).length = 6 := by
        simp [List.finRange]
      have hcb : (if j.val = 0 then (List.finRange k).map fun c' => lnVert j (.pal c')
          else (List.finRange (k - 1)).map fun i => lnVert j (.palEq c i)).length ≤ k := by
        split_ifs <;> simp
      have hfwd : (if hj1 : j.val + 1 < I.constraints.length then
          (List.finRange (k - 1)).map fun i => lnVert ⟨j.val + 1, hj1⟩ (.palEq c i)
          else []).length ≤ k - 1 := by
        split_ifs <;> simp
      simp only [List.length_append, List.length_map, List.length_finRange, hn6]
      omega
  | varEq r i =>
      have hprev : (match prevOcc I j r with
          | some s =>
              if hs : s < 3 * I.constraints.length then
                [lnVert (M := I.constraints.length) (k := k) ⟨s / 3, by omega⟩
                  (.varOcc ⟨s % 3, Nat.mod_lt s (by decide)⟩)]
              else []
          | none => []).length ≤ 1 := by
        cases prevOcc I j r with
        | none => simp
        | some s => dsimp only; split_ifs <;> simp
      simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton]
      omega
  | palEq c i =>
      have hp : (if hpos : 0 < j.val then
          [lnVert j (.pal c), lnVert ⟨j.val - 1, by have := j.isLt; omega⟩ (.pal c)]
          else []).length ≤ 2 := by
        split_ifs <;> simp
      simp only [List.length_append, List.length_map, List.length_finRange]
      omega

private theorem mem_lnCandNbrs_of_adj {N : Nat} (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    {u v : Fin (lnNumVerts I.constraints.length k)}
    (hadj : (lnColorGraph I k).adj u v = true) :
    v ∈ lnCandNbrs I k u := by
  have hrew : v = lnVert (lnDecodeVert v).1 (lnDecodeVert v).2 := (lnVert_lnDecodeVert v).symm
  dsimp only [lnColorGraph] at hadj
  rw [Bool.or_eq_true] at hadj
  rw [hrew]
  dsimp only [lnCandNbrs]
  generalize hdu : lnDecodeVert u = du at hadj ⊢
  generalize hdv : lnDecodeVert v = dv at hadj ⊢
  rcases du with ⟨ju, lu⟩
  rcases dv with ⟨jv, lv⟩
  dsimp only [lnCandNbrsLoc]
  cases lu with
  | varOcc ru =>
      cases lv with
      | varOcc rv => simp [lnEdgeRaw] at hadj
      | tri rv =>
          rcases hadj with h1 | h2
          · simp [lnEdgeRaw] at h1
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (by simp))))
      | nand pv sv =>
          rcases hadj with h1 | h2
          · simp [lnEdgeRaw] at h1
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨rfl, _⟩ := h2
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
            refine List.mem_flatMap.mpr ⟨pv, List.mem_finRange _, ?_⟩
            fin_cases sv <;> simp
      | pal cv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨rfl, _⟩ := h1
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_map.mpr ⟨cv, List.mem_finRange _, rfl⟩))))
          · simp [lnEdgeRaw] at h2
      | varEq rv iv =>
          rcases hadj with h1 | h2
          · simp [lnEdgeRaw] at h1
          · dsimp only [lnEdgeRaw] at h2
            cases hp : prevOcc I jv rv with
            | none => rw [hp] at h2; cases h2
            | some s =>
                rw [hp] at h2
                simp only [decide_eq_true_eq] at h2
                rcases h2 with ⟨rfl, rfl⟩ | hs
                · refine List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨iv, List.mem_finRange _, rfl⟩))
                · refine List.mem_append_right _ ?_
                  subst hs
                  have hnext := (prevOcc_iff_nextOcc I ju jv ru rv).mp hp
                  rw [hnext]
                  have ht : 3 * jv.val + rv.val < 3 * I.constraints.length := by
                    have := jv.isLt; have := rv.isLt; omega
                  simp only [ht, ↓reduceDIte]
                  refine List.mem_map.mpr ⟨iv, List.mem_finRange _, ?_⟩
                  have hdiv : (3 * jv.val + rv.val) / 3 = jv.val := by
                    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt rv.isLt, Nat.add_zero]
                  have hmod : (3 * jv.val + rv.val) % 3 = rv.val := by
                    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rv.isLt]
                  congr 1
                  · exact Fin.ext hdiv
                  · congr 1; exact Fin.ext hmod
      | palEq cv iv => simp [lnEdgeRaw] at hadj
  | tri ru =>
      cases lv with
      | varOcc rv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨ru, List.mem_finRange _, rfl⟩))
          · simp [lnEdgeRaw] at h2
      | tri rv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨rfl, _⟩ := h1
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨rv, List.mem_finRange _, rfl⟩))
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨rfl, _⟩ := h2
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨rv, List.mem_finRange _, rfl⟩))
      | nand _ _ => simp [lnEdgeRaw] at hadj
      | pal cv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨rfl, _⟩ := h1
            exact List.mem_append_right _ (List.mem_map.mpr ⟨cv, List.mem_finRange _, rfl⟩)
          · simp [lnEdgeRaw] at h2
      | varEq _ _ => simp [lnEdgeRaw] at hadj
      | palEq _ _ => simp [lnEdgeRaw] at hadj
  | nand pu su =>
      cases lv with
      | varOcc rv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨rfl, hr⟩ := h1
            refine List.mem_append_left _ ?_
            rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
          · simp [lnEdgeRaw] at h2
      | tri _ => simp [lnEdgeRaw] at hadj
      | nand pv sv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨rfl, rfl, _⟩ := h1
            refine List.mem_append_left _ ?_; fin_cases sv <;> simp
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨rfl, rfl, _⟩ := h2
            refine List.mem_append_left _ ?_; fin_cases sv <;> simp
      | pal cv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨rfl, _⟩ := h1
            exact List.mem_append_right _ (List.mem_map.mpr ⟨cv, List.mem_finRange _, rfl⟩)
          · simp [lnEdgeRaw] at h2
      | varEq _ _ => simp [lnEdgeRaw] at hadj
      | palEq _ _ => simp [lnEdgeRaw] at hadj
  | pal cu =>
      cases lv with
      | varOcc rv =>
          rcases hadj with h1 | h2
          · simp [lnEdgeRaw] at h1
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨rfl, _⟩ := h2
            exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨rv, List.mem_finRange _, rfl⟩)))
      | tri rv =>
          rcases hadj with h1 | h2
          · simp [lnEdgeRaw] at h1
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨rfl, _⟩ := h2
            exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨rv, List.mem_finRange _, rfl⟩)))
      | nand pv sv =>
          rcases hadj with h1 | h2
          · simp [lnEdgeRaw] at h1
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨rfl, _⟩ := h2
            refine List.mem_append_right _ (List.mem_append_right _ ?_)
            refine List.mem_flatMap.mpr ⟨pv, List.mem_finRange _, ?_⟩
            fin_cases sv <;> simp
      | pal cv =>
          have h0 : ju.val = 0 ∧ jv.val = 0 := by
            rcases hadj with h1 | h2 <;>
              (simp only [lnEdgeRaw, decide_eq_true_eq] at *; exact ⟨by omega, by omega⟩)
          have hjeq : jv = ju := Fin.ext (by omega)
          subst hjeq
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          simp only [h0.1, ↓reduceIte]
          exact List.mem_map.mpr ⟨cv, List.mem_finRange _, rfl⟩
      | varEq _ _ => simp [lnEdgeRaw] at hadj
      | palEq cv iv =>
          rcases hadj with h1 | h2
          · simp [lnEdgeRaw] at h1
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h2
            obtain ⟨hpos, rfl, hj⟩ := h2
            rcases hj with hj_eq | hj_succ
            · have hjeq : jv = ju := Fin.ext hj_eq.symm
              subst hjeq
              refine List.mem_append_left _ (List.mem_append_left _ ?_)
              have hne0 : jv.val ≠ 0 := by omega
              simp only [hne0, ↓reduceIte]
              exact List.mem_map.mpr ⟨iv, List.mem_finRange _, rfl⟩
            · refine List.mem_append_left _ (List.mem_append_right _ ?_)
              have hj1 : ju.val + 1 < I.constraints.length := by rw [hj_succ]; exact jv.isLt
              simp only [hj1, ↓reduceDIte]
              refine List.mem_map.mpr ⟨iv, List.mem_finRange _, ?_⟩
              congr 1; exact Fin.ext hj_succ
  | varEq ru iu =>
      cases lv with
      | varOcc rv =>
          rcases hadj with h1 | h2
          · dsimp only [lnEdgeRaw] at h1
            cases hp : prevOcc I ju ru with
            | none => rw [hp] at h1; cases h1
            | some s =>
                rw [hp] at h1; simp only [decide_eq_true_eq] at h1
                rcases h1 with ⟨rfl, rfl⟩ | hs
                · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
                · refine List.mem_append_right _ ?_
                  rw [hp]
                  have hlt : s < 3 * I.constraints.length := by
                    have := jv.isLt; have := rv.isLt; omega
                  simp only [hlt, ↓reduceDIte, List.mem_singleton]
                  have hdiv : s / 3 = jv.val := by
                    rw [← hs, Nat.mul_add_div (by decide), Nat.div_eq_of_lt rv.isLt, Nat.add_zero]
                  have hmod : s % 3 = rv.val := by
                    rw [← hs, Nat.mul_add_mod, Nat.mod_eq_of_lt rv.isLt]
                  congr 1
                  · exact Fin.ext hdiv.symm
                  · congr 1; exact Fin.ext hmod.symm
          · simp [lnEdgeRaw] at h2
      | tri _ => simp [lnEdgeRaw] at hadj
      | nand _ _ => simp [lnEdgeRaw] at hadj
      | pal _ => simp [lnEdgeRaw] at hadj
      | varEq rv iv =>
          have h12 : ju = jv ∧ ru = rv := by
            rcases hadj with h1 | h2
            · dsimp only [lnEdgeRaw] at h1
              cases hp : prevOcc I ju ru with
              | none => rw [hp] at h1; cases h1
              | some _ => rw [hp] at h1; simp only [decide_eq_true_eq] at h1; exact ⟨h1.1, h1.2.1⟩
            · dsimp only [lnEdgeRaw] at h2
              cases hp : prevOcc I jv rv with
              | none => rw [hp] at h2; cases h2
              | some _ =>
                  rw [hp] at h2; simp only [decide_eq_true_eq] at h2
                  exact ⟨h2.1.symm, h2.2.1.symm⟩
          obtain ⟨rfl, rfl⟩ := h12
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨iv, List.mem_finRange _, rfl⟩))
      | palEq _ _ => simp [lnEdgeRaw] at hadj
  | palEq cu iu =>
      cases lv with
      | varOcc _ => simp [lnEdgeRaw] at hadj
      | tri _ => simp [lnEdgeRaw] at hadj
      | nand _ _ => simp [lnEdgeRaw] at hadj
      | pal cv =>
          rcases hadj with h1 | h2
          · simp only [lnEdgeRaw, decide_eq_true_eq] at h1
            obtain ⟨hpos, rfl, hj⟩ := h1
            refine List.mem_append_right _ ?_
            simp only [hpos, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]
            rcases hj with hj_eq | hj_prev
            · exact Or.inl (by congr 1; exact Fin.ext hj_eq)
            · exact Or.inr (by congr 1; apply Fin.ext; dsimp only; omega)
          · simp [lnEdgeRaw] at h2
      | varEq _ _ => simp [lnEdgeRaw] at hadj
      | palEq cv iv =>
          have h12 : ju = jv ∧ cu = cv := by
            rcases hadj with h1 | h2 <;>
              (simp only [lnEdgeRaw, decide_eq_true_eq] at *; exact ⟨by tauto, by tauto⟩)
          obtain ⟨rfl, rfl⟩ := h12
          exact List.mem_append_left _ (List.mem_map.mpr ⟨iv, List.mem_finRange _, rfl⟩)

/-- **Constant Maximum Vertex Degree (`lnColorGraph_maxDeg`):**
For every `1-in-3 SAT` instance `I` and every `3 ≤ k`, the gadget graph `lnColorGraph I k` has
maximum vertex degree at most `3 * k + 9` (independent of `N` and `I.constraints.length`). -/
theorem lnColorGraph_maxDeg {N : Nat} (I : CSPInstance oneInThreeTemplate N) {k : Nat}
    (hk : 3 ≤ k) :
    HasMaxDeg (lnColorGraph I k) (3 * k + 9) := fun u => by
  have hsub : ∀ v ∈ nbrs (lnColorGraph I k) u, v ∈ lnCandNbrs I k u := fun v hv =>
    mem_lnCandNbrs_of_adj I k ((mem_nbrs_iff _ _ _).mp hv)
  have hlen : (nbrs (lnColorGraph I k) u).length ≤ (lnCandNbrs I k u).length := by
    have hnd := nodup_nbrs (lnColorGraph I k) u
    have hcard : (nbrs (lnColorGraph I k) u).toFinset.card ≤ (lnCandNbrs I k u).toFinset.card :=
      Finset.card_le_card (fun v hv => List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv)))
    rw [List.toFinset_card_of_nodup hnd] at hcard
    exact le_trans hcard (List.toFinset_card_le _)
  exact le_trans hlen (lnCandNbrs_length_le I hk u)

end GadgetGraphDefinition

/-! ## Section 2: Exact Equisatisfiability & Unsatisfiability Preservation -/

section ExactEquisatisfiability

/-- **Color-Equality Gadget Lemma (`clique_eq_gadget_forces_eq`):**
In any proper `k`-coloring `χ` of a graph `G`, if `S : Fin (k - 1) → Fin n` forms a `(k - 1)`-clique
whose every vertex is adjacent to both `u` and `v`, then `χ u = χ v`. -/
theorem clique_eq_gadget_forces_eq {n k : Nat} (G : SimpleGraphSpec n)
    {χ : Fin n → Fin k} (hχ : IsProperKColoring G k χ)
    (u v : Fin n) (S : Fin (k - 1) → Fin n)
    (hclique : ∀ i₁ i₂ : Fin (k - 1), i₁ ≠ i₂ → G.adj (S i₁) (S i₂) = true)
    (hu : ∀ i : Fin (k - 1), G.adj (S i) u = true)
    (hv : ∀ i : Fin (k - 1), G.adj (S i) v = true) :
    χ u = χ v := by
  by_contra hne
  let img : Finset (Fin k) := Finset.univ.image (fun i : Fin (k - 1) => χ (S i))
  have hinj : Function.Injective (fun i : Fin (k - 1) => χ (S i)) := fun i₁ i₂ heq => by
    by_contra hne_i
    exact hχ (S i₁) (S i₂) (hclique i₁ i₂ hne_i) heq
  have hcard_img : img.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hu_not : χ u ∉ img := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    exact hχ (S i) u (hu i) hi
  have hv_not : χ v ∉ img := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    exact hχ (S i) v (hv i) hi
  have hcard_uv : (insert (χ u) (insert (χ v) img)).card = k + 1 := by
    have hnot2 : χ u ∉ insert (χ v) img := by
      simp [Finset.mem_insert, hne, hu_not]
    rw [Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hv_not, hcard_img]
    have hk_pos : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) (χ u).isLt
    omega
  have hle : (insert (χ u) (insert (χ v) img)).card ≤ k := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (insert (χ u) (insert (χ v) img))
  omega

private theorem occ_chain_eq {N k : Nat} (I : CSPInstance oneInThreeTemplate N)
    (f : (j : Fin I.constraints.length) → Fin 3 → Fin k)
    (hstep : ∀ (j₁ j₂ : Fin I.constraints.length) (r₁ r₂ : Fin 3),
      prevOcc I j₂ r₂ = some (3 * j₁.val + r₁.val) → f j₂ r₂ = f j₁ r₁) :
    ∀ (j₁ j₂ : Fin I.constraints.length) (r₁ r₂ : Fin 3),
      occVar I j₁ r₁ = occVar I j₂ r₂ → f j₁ r₁ = f j₂ r₂ := by
  let M := I.constraints.length
  let g : (t : Nat) → t < 3 * M → Fin k := fun t ht =>
    f ⟨t / 3, by omega⟩ ⟨t % 3, Nat.mod_lt t (by decide)⟩
  have hg_eq : ∀ (j : Fin M) (r : Fin 3) (ht : 3 * j.val + r.val < 3 * M),
      g (3 * j.val + r.val) ht = f j r := fun j r ht => by
    dsimp only [g]
    have hd : (3 * j.val + r.val) / 3 = j.val := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hm : (3 * j.val + r.val) % 3 = r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    congr 1 <;> exact Fin.ext (by assumption)
  have hstrong : ∀ t₂ : Nat, ∀ (ht₂ : t₂ < 3 * M) (t₁ : Nat) (ht₁ : t₁ < 3 * M),
      t₁ ≤ t₂ → occVarFlat I ht₁ = occVarFlat I ht₂ → g t₁ ht₁ = g t₂ ht₂ := by
    intro t₂
    induction t₂ using Nat.strongRecOn with
    | ind t₂ ih =>
        intro ht₂ t₁ ht₁ hle hw
        by_cases heq : t₁ = t₂
        · subst heq; rfl
        · let j₂ : Fin M := ⟨t₂ / 3, by omega⟩
          let r₂ : Fin 3 := ⟨t₂ % 3, Nat.mod_lt t₂ (by decide)⟩
          have ht2_eq : 3 * j₂.val + r₂.val = t₂ := Nat.div_add_mod t₂ 3
          cases hp : prevOccAux I (occVarFlat I ht₂) t₂ with
          | none =>
              exfalso
              exact (prevOccAux_eq_none_iff I _ t₂).mp hp t₁ ht₁ (by omega) hw
          | some s =>
              obtain ⟨hs, hst₂, hws, hno⟩ := prevOccAux_spec I _ t₂ s hp
              have ht1_le_s : t₁ ≤ s := by
                by_contra hgt
                exact hno t₁ ht₁ (by omega) (by omega) hw
              have hih := ih s hst₂ hs t₁ ht₁ ht1_le_s (by rw [hw, hws])
              let j₁ : Fin M := ⟨s / 3, by omega⟩
              let r₁ : Fin 3 := ⟨s % 3, Nat.mod_lt s (by decide)⟩
              have hs_eq : 3 * j₁.val + r₁.val = s := Nat.div_add_mod s 3
              have hp' : prevOcc I j₂ r₂ = some (3 * j₁.val + r₁.val) := by
                dsimp only [prevOcc, occVarFlat] at hp ⊢
                rw [ht2_eq, hs_eq]; exact hp
              have hst := hstep j₁ j₂ r₁ r₂ hp'
              have hg2 : g t₂ ht₂ = f j₂ r₂ := rfl
              have hg1 : g s hs = f j₁ r₁ := rfl
              rw [hih, hg1, hg2, hst]
  intro j₁ j₂ r₁ r₂ hw
  have ht1 : 3 * j₁.val + r₁.val < 3 * M := by have := j₁.isLt; have := r₁.isLt; omega
  have ht2 : 3 * j₂.val + r₂.val < 3 * M := by have := j₂.isLt; have := r₂.isLt; omega
  have hf1 : occVarFlat I ht1 = occVar I j₁ r₁ := by
    dsimp only [occVarFlat]
    have hd : (3 * j₁.val + r₁.val) / 3 = j₁.val := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt r₁.isLt, Nat.add_zero]
    have hm : (3 * j₁.val + r₁.val) % 3 = r₁.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt]
    congr 1 <;> exact Fin.ext (by assumption)
  have hf2 : occVarFlat I ht2 = occVar I j₂ r₂ := by
    dsimp only [occVarFlat]
    have hd : (3 * j₂.val + r₂.val) / 3 = j₂.val := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt r₂.isLt, Nat.add_zero]
    have hm : (3 * j₂.val + r₂.val) % 3 = r₂.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r₂.isLt]
    congr 1 <;> exact Fin.ext (by assumption)
  rw [← hg_eq j₁ r₁ ht1, ← hg_eq j₂ r₂ ht2]
  by_cases hle : 3 * j₁.val + r₁.val ≤ 3 * j₂.val + r₂.val
  · exact hstrong _ ht2 _ ht1 hle (by rw [hf1, hf2, hw])
  · exact (hstrong _ ht1 _ ht2 (by omega) (by rw [hf1, hf2, hw])).symm

/-- **Exact Satisfiability Preservation (`lnColorGraph_kColorable_iff`):**
For every `1-in-3 SAT` instance `I` and every `3 ≤ k`, the gadget graph `lnColorGraph I k` is
`k`-colorable if and only if `I` is satisfiable. -/
theorem lnColorGraph_kColorable_iff {N : Nat} (I : CSPInstance oneInThreeTemplate N) {k : Nat}
    (hk : 3 ≤ k) :
    IsKColorable (lnColorGraph I k) k ↔ CSPSat I := by
  let M := I.constraints.length
  constructor
  · rintro ⟨χ, hχ⟩
    by_cases hM : M = 0
    · refine ⟨fun _ => ⟨0, by decide⟩, (CSPInstance.eval_eq_true_iff _ _).mpr fun con hcon => ?_⟩
      have hnil : I.constraints = [] := List.eq_nil_of_length_eq_zero hM
      rw [hnil] at hcon; cases hcon
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      let j0 : Fin M := ⟨0, hMpos⟩
      let perm : Fin k → Fin k := fun c => χ (lnVert j0 (.pal c))
      have hperm_inj : Function.Injective perm := fun c₁ c₂ heq => by
        by_contra hne
        have hadj : (lnColorGraph I k).adj (lnVert j0 (.pal c₁)) (lnVert j0 (.pal c₂)) = true :=
          (lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw, j0, hne]))
        exact hχ _ _ hadj heq
      have hperm_bij : Function.Bijective perm :=
        (Finite.injective_iff_bijective (f := perm)).mp hperm_inj
      have hpal_eq : ∀ (j : Fin M) (c : Fin k), χ (lnVert j (.pal c)) = perm c := by
        have haux : ∀ (t : Nat) (ht : t < M) (c : Fin k), χ (lnVert ⟨t, ht⟩ (.pal c)) = perm c := by
          intro t
          induction t with
          | zero => intro ht c; rfl
          | succ t ih =>
              intro ht c
              have hstep : χ (lnVert ⟨t + 1, ht⟩ (.pal c)) = χ (lnVert ⟨t, by omega⟩ (.pal c)) := by
                refine clique_eq_gadget_forces_eq (lnColorGraph I k) hχ
                  (lnVert ⟨t + 1, ht⟩ (.pal c)) (lnVert ⟨t, by omega⟩ (.pal c))
                  (fun i => lnVert ⟨t + 1, ht⟩ (.palEq c i)) ?_ ?_ ?_
                · intro i₁ i₂ hne
                  exact (lnColorGraph_adj_lnVert I k _ _ _ _).mpr
                    (Or.inl (by simp [lnEdgeRaw, hne]))
                · intro i
                  exact (lnColorGraph_adj_lnVert I k _ _ _ _).mpr
                    (Or.inl (by simp [lnEdgeRaw]))
                · intro i
                  exact (lnColorGraph_adj_lnVert I k _ _ _ _).mpr
                    (Or.inl (by simp [lnEdgeRaw]))
              rw [hstep, ih (by omega) c]
        intro j c; exact haux j.val j.isLt c
      have hvar_01 : ∀ (j : Fin M) (r : Fin 3),
          χ (lnVert j (.varOcc r)) = perm ⟨0, by omega⟩ ∨
          χ (lnVert j (.varOcc r)) = perm ⟨1, by omega⟩ := fun j r => by
        obtain ⟨c, hc⟩ := hperm_bij.2 (χ (lnVert j (.varOcc r)))
        by_cases h2 : 2 ≤ c.val
        · exfalso
          have hadj : (lnColorGraph I k).adj (lnVert j (.varOcc r)) (lnVert j (.pal c)) = true :=
            (lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw, h2]))
          exact hχ _ _ hadj (by rw [← hc, hpal_eq])
        · have hc01 : c.val = 0 ∨ c.val = 1 := by omega
          rcases hc01 with h0 | h1
          · exact Or.inl (by rw [← hc]; congr 1; exact Fin.ext h0)
          · exact Or.inr (by rw [← hc]; congr 1; exact Fin.ext h1)
      have hvar_eq : ∀ (j₁ j₂ : Fin M) (r₁ r₂ : Fin 3),
          occVar I j₁ r₁ = occVar I j₂ r₂ →
          χ (lnVert j₁ (.varOcc r₁)) = χ (lnVert j₂ (.varOcc r₂)) := by
        refine occ_chain_eq I (fun j r => χ (lnVert j (.varOcc r))) fun j₁ j₂ r₁ r₂ hp => ?_
        refine clique_eq_gadget_forces_eq (lnColorGraph I k) hχ
          (lnVert j₂ (.varOcc r₂)) (lnVert j₁ (.varOcc r₁))
          (fun i => lnVert j₂ (.varEq r₂ i)) ?_ ?_ ?_
        · intro i₁ i₂ hne
          exact (lnColorGraph_adj_lnVert I k _ _ _ _).mpr
            (Or.inl (by dsimp only [lnEdgeRaw]; rw [hp]; simp [hne]))
        · intro i
          exact (lnColorGraph_adj_lnVert I k _ _ _ _).mpr
            (Or.inl (by dsimp only [lnEdgeRaw]; rw [hp]; simp))
        · intro i
          exact (lnColorGraph_adj_lnVert I k _ _ _ _).mpr
            (Or.inl (by dsimp only [lnEdgeRaw]; rw [hp]; simp))
      let φ : Fin N → Fin 2 := fun w =>
        if ∃ (j : Fin M) (r : Fin 3), occVar I j r = w ∧
            χ (lnVert j (.varOcc r)) = perm ⟨1, by omega⟩
        then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have hφ_match : ∀ (j : Fin M) (r : Fin 3) (b : Fin 2),
          φ (occVar I j r) = b →
          χ (lnVert j (.varOcc r)) = perm ⟨b.val, by have := b.isLt; omega⟩ := fun j r b hb => by
        dsimp only [φ] at hb
        split_ifs at hb with hex
        · obtain ⟨j', r', hw', h1'⟩ := hex
          rw [hvar_eq j j' r r' hw'.symm, h1']
          congr 1; apply Fin.ext; dsimp only; rw [← hb]
        · rcases hvar_01 j r with h0 | h1
          · rw [h0]; congr 1; apply Fin.ext; dsimp only; rw [← hb]
          · exfalso; exact hex ⟨j, r, rfl, h1⟩
      refine ⟨φ, (CSPInstance.eval_eq_true_iff I φ).mpr fun con hcon => ?_⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hcon
      let jF : Fin M := ⟨j, hj_lt⟩
      rw [← hj_eq, oneInThreeScope_satisfiedBy_iff]
      change (φ (occVar I jF 0)).val + (φ (occVar I jF 1)).val + (φ (occVar I jF 2)).val = 1
      have htri_012 : ∀ r : Fin 3,
          χ (lnVert jF (.tri r)) = perm ⟨0, by omega⟩ ∨
          χ (lnVert jF (.tri r)) = perm ⟨1, by omega⟩ ∨
          χ (lnVert jF (.tri r)) = perm ⟨2, by omega⟩ := fun r => by
        obtain ⟨c, hc⟩ := hperm_bij.2 (χ (lnVert jF (.tri r)))
        by_cases h3 : 3 ≤ c.val
        · exfalso
          have hadj : (lnColorGraph I k).adj (lnVert jF (.tri r)) (lnVert jF (.pal c)) = true :=
            (lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw, h3]))
          exact hχ _ _ hadj (by rw [← hc, hpal_eq])
        · have hc3 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
          rcases hc3 with h0 | h1 | h2
          · exact Or.inl (by rw [← hc]; congr 1; exact Fin.ext h0)
          · exact Or.inr (Or.inl (by rw [← hc]; congr 1; exact Fin.ext h1))
          · exact Or.inr (Or.inr (by rw [← hc]; congr 1; exact Fin.ext h2))
      have htri_ne : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
          χ (lnVert jF (.tri r₁)) ≠ χ (lnVert jF (.tri r₂)) := fun r₁ r₂ hne =>
        hχ _ _ ((lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw, hne])))
      have htri_v : ∀ r : Fin 3, χ (lnVert jF (.tri r)) ≠ χ (lnVert jF (.varOcc r)) := fun r =>
        hχ _ _ ((lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw])))
      have hnot_all : ∀ b : Fin 2, ¬ (φ (occVar I jF 0) = b ∧ φ (occVar I jF 1) = b ∧
          φ (occVar I jF 2) = b) := by
        rintro b ⟨h0, h1, h2⟩
        have hfb : ∀ r : Fin 3, χ (lnVert jF (.tri r)) ≠ perm ⟨b.val, by have := b.isLt; omega⟩ := by
          intro r
          have hr : φ (occVar I jF r) = b := by fin_cases r <;> assumption
          rw [← hφ_match jF r b hr]; exact htri_v r
        have h012 : ∀ r : Fin 3, χ (lnVert jF (.tri r)) =
            perm ⟨if b.val = 0 then 1 else 0, by split_ifs <;> omega⟩ ∨
            χ (lnVert jF (.tri r)) = perm ⟨2, by omega⟩ := fun r => by
          rcases htri_012 r with ht0 | ht1 | ht2
          · fin_cases b
            · exact absurd ht0 (hfb r)
            · exact Or.inl ht0
          · fin_cases b
            · exact Or.inl ht1
            · exact absurd ht1 (hfb r)
          · exact Or.inr ht2
        rcases h012 0 with ha | ha <;> rcases h012 1 with hb | hb <;> rcases h012 2 with hc | hc
        · exact htri_ne 0 1 (by decide) (ha.trans hb.symm)
        · exact htri_ne 0 1 (by decide) (ha.trans hb.symm)
        · exact htri_ne 0 2 (by decide) (ha.trans hc.symm)
        · exact htri_ne 1 2 (by decide) (hb.trans hc.symm)
        · exact htri_ne 1 2 (by decide) (hb.trans hc.symm)
        · exact htri_ne 0 2 (by decide) (ha.trans hc.symm)
        · exact htri_ne 0 1 (by decide) (ha.trans hb.symm)
        · exact htri_ne 0 1 (by decide) (ha.trans hb.symm)
      have hnand : ∀ p : Fin 3, ¬ (φ (occVar I jF (nandPair p).1) = ⟨1, by decide⟩ ∧
          φ (occVar I jF (nandPair p).2) = ⟨1, by decide⟩) := by
        rintro p ⟨h1, h2⟩
        have hns : ∀ s : Fin 2, χ (lnVert jF (.nand p s)) = perm ⟨1, by omega⟩ ∨
            χ (lnVert jF (.nand p s)) = perm ⟨2, by omega⟩ := fun s => by
          obtain ⟨c, hc⟩ := hperm_bij.2 (χ (lnVert jF (.nand p s)))
          by_cases hbad : c.val = 0 ∨ 3 ≤ c.val
          · exfalso
            have hadj : (lnColorGraph I k).adj (lnVert jF (.nand p s)) (lnVert jF (.pal c)) = true :=
              (lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw, hbad]))
            exact hχ _ _ hadj (by rw [← hc, hpal_eq])
          · have hc12 : c.val = 1 ∨ c.val = 2 := by omega
            rcases hc12 with hc1 | hc2
            · exact Or.inl (by rw [← hc]; congr 1; exact Fin.ext hc1)
            · exact Or.inr (by rw [← hc]; congr 1; exact Fin.ext hc2)
        have hne01 : χ (lnVert jF (.nand p 0)) ≠ χ (lnVert jF (.nand p 1)) :=
          hχ _ _ ((lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw])))
        have hnv0 : χ (lnVert jF (.nand p 0)) ≠ perm ⟨1, by omega⟩ := by
          rw [← hφ_match jF (nandPair p).1 ⟨1, by decide⟩ h1]
          exact hχ _ _ ((lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw])))
        have hnv1 : χ (lnVert jF (.nand p 1)) ≠ perm ⟨1, by omega⟩ := by
          rw [← hφ_match jF (nandPair p).2 ⟨1, by decide⟩ h2]
          exact hχ _ _ ((lnColorGraph_adj_lnVert I k _ _ _ _).mpr (Or.inl (by simp [lnEdgeRaw])))
        have h0_2 := (hns 0).resolve_left hnv0
        have h1_2 := (hns 1).resolve_left hnv1
        exact hne01 (h0_2.trans h1_2.symm)
      have ha0 := hnot_all ⟨0, by decide⟩
      have ha1 := hnot_all ⟨1, by decide⟩
      have hn0 := hnand 0; have hn1 := hnand 1; have hn2 := hnand 2
      dsimp only [nandPair] at hn0 hn1 hn2
      generalize φ (occVar I jF 0) = a at ha0 ha1 hn0 hn1 hn2 ⊢
      generalize φ (occVar I jF 1) = b at ha0 ha1 hn0 hn1 hn2 ⊢
      generalize φ (occVar I jF 2) = c at ha0 ha1 hn0 hn1 hn2 ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro ⟨φ, hφ⟩
    have hsat_j : ∀ j : Fin M,
        (φ (occVar I j 0)).val + (φ (occVar I j 1)).val + (φ (occVar I j 2)).val = 1 := fun j =>
      (oneInThreeScope_satisfiedBy_iff I.constraints[j.val] φ).mp
        ((CSPInstance.eval_eq_true_iff I φ).mp hφ _ (List.getElem_mem j.isLt))
    let χLoc : Fin M → LNLocalVert k → Fin k := fun j loc =>
      match loc with
      | .varOcc r => ⟨(φ (occVar I j r)).val, by have := (φ (occVar I j r)).isLt; omega⟩
      | .tri r =>
          match r.val with
          | 0 =>
              if (φ (occVar I j 0)).val = 1 then ⟨0, by omega⟩
              else if (φ (occVar I j 2)).val = 1 then ⟨1, by omega⟩
              else ⟨2, by omega⟩
          | 1 =>
              if (φ (occVar I j 1)).val = 1 then ⟨0, by omega⟩
              else if (φ (occVar I j 0)).val = 1 then ⟨1, by omega⟩
              else ⟨2, by omega⟩
          | _ =>
              if (φ (occVar I j 2)).val = 1 then ⟨0, by omega⟩
              else if (φ (occVar I j 1)).val = 1 then ⟨1, by omega⟩
              else ⟨2, by omega⟩
      | .nand p s =>
          let b := (φ (occVar I j (nandPair p).1)).val
          if s.val = 0 then
            if b = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
          else
            if b = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      | .pal c => c
      | .varEq r i => ⟨((φ (occVar I j r)).val + i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      | .palEq c i => ⟨(c.val + i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hshift_ne : ∀ (a : Nat) (i : Fin (k - 1)), a < k → (a + i.val + 1) % k ≠ a := by
      intro a i ha heq
      have hi := i.isLt
      by_cases hlt : a + i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at heq; omega
      · have hmod : (a + i.val + 1) % k = a + i.val + 1 - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at heq; omega
    have hshift_inj : ∀ (a : Nat) (i₁ i₂ : Fin (k - 1)),
        (a + i₁.val + 1) % k = (a + i₂.val + 1) % k → i₁ = i₂ := by
      intro a i₁ i₂ heq
      have h1 := i₁.isLt; have h2 := i₂.isLt
      have hmod1 : (a % k + (i₁.val + 1)) % k = (a % k + (i₂.val + 1)) % k := by
        simpa [Nat.add_assoc, Nat.add_mod] using heq
      have ha : a % k < k := Nat.mod_lt a (by omega)
      have hcase : ∀ x y : Nat, x < k → 1 ≤ y → y < k →
          (x + y) % k = if x + y < k then x + y else x + y - k := fun x y hx hy1 hy2 => by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hcase (a % k) (i₁.val + 1) ha (by omega) (by omega),
        hcase (a % k) (i₂.val + 1) ha (by omega) (by omega)] at hmod1
      split_ifs at hmod1 <;> exact Fin.ext (by omega)
    have hraw_ne : ∀ u v : Fin M × LNLocalVert k, lnEdgeRaw I k u v = true →
        χLoc u.1 u.2 ≠ χLoc v.1 v.2 := by
      rintro ⟨ju, lu⟩ ⟨jv, lv⟩ hr heq
      have hv_eq := congrArg Fin.val heq
      cases lu with
      | varOcc ru =>
          cases lv with
          | pal cv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              dsimp only [χLoc] at hv_eq; have := (φ (occVar I ju ru)).isLt; omega
          | _ => simp [lnEdgeRaw] at hr
      | tri ru =>
          have hs := hsat_j ju
          have h01 : ∀ r : Fin 3, (φ (occVar I ju r)).val = 0 ∨ (φ (occVar I ju r)).val = 1 :=
            fun r => by have := (φ (occVar I ju r)).isLt; omega
          cases lv with
          | tri rv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              obtain ⟨rfl, hne⟩ := hr
              dsimp only [χLoc] at hv_eq
              rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;> rcases h01 2 with h2 | h2 <;>
                try omega
              all_goals (fin_cases ru <;> fin_cases rv <;> simp_all)
          | varOcc rv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              dsimp only [χLoc] at hv_eq
              rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;> rcases h01 2 with h2 | h2 <;>
                try omega
              all_goals (fin_cases ru <;> simp_all)
          | pal cv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              have h3 : 3 ≤ cv.val := hr.2
              fin_cases ru <;> simp only [χLoc, Fin.val_zero, Fin.val_one, Fin.val_two] at hv_eq <;>
                split_ifs at hv_eq <;> (simp only at hv_eq; omega)
          | _ => simp [lnEdgeRaw] at hr
      | nand pu su =>
          have hs := hsat_j ju
          have h01 : ∀ r : Fin 3, (φ (occVar I ju r)).val = 0 ∨ (φ (occVar I ju r)).val = 1 :=
            fun r => by have := (φ (occVar I ju r)).isLt; omega
          cases lv with
          | nand pv sv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              obtain ⟨rfl, rfl, hne⟩ := hr
              dsimp only [χLoc] at hv_eq
              fin_cases su <;> fin_cases sv <;>
                first
                | exact absurd rfl hne
                | (dsimp only at hv_eq; split_ifs at hv_eq <;> ((try dsimp only at hv_eq); omega))
          | varOcc rv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              obtain ⟨rfl, hpair⟩ := hr
              dsimp only [χLoc] at hv_eq
              rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;> rcases h01 2 with h2 | h2 <;>
                try omega
              all_goals (fin_cases pu <;> fin_cases su <;> dsimp only [nandPair] at hpair hv_eq <;>
                rcases hpair with ⟨hsu, rfl⟩ | ⟨hsu, rfl⟩ <;> simp_all)
          | pal cv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              dsimp only [χLoc] at hv_eq
              have hbad : cv.val = 0 ∨ 3 ≤ cv.val := hr.2
              fin_cases su <;> dsimp only at hv_eq <;> split_ifs at hv_eq <;>
                ((try dsimp only at hv_eq); omega)
          | _ => simp [lnEdgeRaw] at hr
      | pal cu =>
          cases lv with
          | pal cv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              dsimp only [χLoc] at heq; exact hr.2.2 heq
          | _ => simp [lnEdgeRaw] at hr
      | varEq ru iu =>
          cases lv with
          | varEq rv iv =>
              dsimp only [lnEdgeRaw] at hr
              cases hp : prevOcc I ju ru with
              | none => rw [hp] at hr; cases hr
              | some s =>
                  rw [hp] at hr; simp only [decide_eq_true_eq] at hr
                  obtain ⟨rfl, rfl, hne⟩ := hr
                  dsimp only [χLoc] at hv_eq
                  exact hne (hshift_inj _ iu iv hv_eq)
          | varOcc rv =>
              dsimp only [lnEdgeRaw] at hr
              cases hp : prevOcc I ju ru with
              | none => rw [hp] at hr; cases hr
              | some s =>
                  rw [hp] at hr; simp only [decide_eq_true_eq] at hr
                  rcases hr with ⟨rfl, rfl⟩ | hsr
                  · dsimp only [χLoc] at hv_eq
                    exact hshift_ne _ iu (by have := (φ (occVar I ju ru)).isLt; omega) hv_eq
                  · obtain ⟨hs_lt, _, hw, _⟩ := prevOccAux_spec I _ _ s hp
                    have hw_eq : occVar I jv rv = occVar I ju ru := by
                      subst hsr
                      have hf : occVarFlat I hs_lt = occVar I jv rv := by
                        dsimp only [occVarFlat]
                        have hd : (3 * jv.val + rv.val) / 3 = jv.val := by
                          rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt rv.isLt, Nat.add_zero]
                        have hm : (3 * jv.val + rv.val) % 3 = rv.val := by
                          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rv.isLt]
                        congr 1 <;> exact Fin.ext (by assumption)
                      rw [← hf]; exact hw
                    dsimp only [χLoc] at hv_eq; rw [hw_eq] at hv_eq
                    exact hshift_ne _ iu (by have := (φ (occVar I ju ru)).isLt; omega) hv_eq
          | _ => simp [lnEdgeRaw] at hr
      | palEq cu iu =>
          cases lv with
          | palEq cv iv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              obtain ⟨_, rfl, rfl, hne⟩ := hr
              dsimp only [χLoc] at hv_eq
              exact hne (hshift_inj _ iu iv hv_eq)
          | pal cv =>
              simp only [lnEdgeRaw, decide_eq_true_eq] at hr
              obtain ⟨_, rfl, _⟩ := hr
              dsimp only [χLoc] at hv_eq
              exact hshift_ne _ iu cu.isLt hv_eq
          | _ => simp [lnEdgeRaw] at hr
    refine ⟨fun u => χLoc (lnDecodeVert u).1 (lnDecodeVert u).2, fun u v hadj => ?_⟩
    dsimp only [lnColorGraph] at hadj
    rcases Bool.or_eq_true _ _ |>.mp hadj with h1 | h2
    · exact hraw_ne _ _ h1
    · exact (hraw_ne _ _ h2).symm

/-- **Exact Unsatisfiability Preservation (`lnColorGraph_not_kColorable_iff`):**
For every `1-in-3 SAT` instance `I` and every `3 ≤ k`, `lnColorGraph I k` is non-`k`-colorable
if and only if `I` is unsatisfiable. -/
theorem lnColorGraph_not_kColorable_iff {N : Nat} (I : CSPInstance oneInThreeTemplate N) {k : Nat}
    (hk : 3 ≤ k) :
    ¬ IsKColorable (lnColorGraph I k) k ↔ CSPUnsat I := by
  rw [lnColorGraph_kColorable_iff I hk, cspUnsat_iff_not_cspSat]

end ExactEquisatisfiability

/-! ## Section 3: Degree-`1` Polynomial Substitution & `PC_F` / `PCR_F` / `NS_F` Pullback -/

section AlgebraicPullback

/-- Local color-indicator polynomial `lnSubstLoc F I k j loc c` in `MvPolynomial (Fin (N * 2)) F`.
Every entry is `0`, `1`, or a single variable `X (homVar w b)` (degree `≤ 1`). -/
noncomputable def lnSubstLoc (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (j : Fin I.constraints.length) : LNLocalVert k → Fin k → MvPolynomial (Fin (N * 2)) F
  | .varOcc r, c =>
      let w := occVar I j r
      if c.val = 0 then MvPolynomial.X (homVar w (0 : Fin 2))
      else if c.val = 1 then MvPolynomial.X (homVar w (1 : Fin 2))
      else 0
  | .tri r, c =>
      let a := occVar I j 0
      let b := occVar I j 1
      let d := occVar I j 2
      match r.val with
      | 0 =>
          if c.val = 0 then MvPolynomial.X (homVar a (1 : Fin 2))
          else if c.val = 1 then MvPolynomial.X (homVar d (1 : Fin 2))
          else if c.val = 2 then MvPolynomial.X (homVar b (1 : Fin 2))
          else 0
      | 1 =>
          if c.val = 0 then MvPolynomial.X (homVar b (1 : Fin 2))
          else if c.val = 1 then MvPolynomial.X (homVar a (1 : Fin 2))
          else if c.val = 2 then MvPolynomial.X (homVar d (1 : Fin 2))
          else 0
      | _ =>
          if c.val = 0 then MvPolynomial.X (homVar d (1 : Fin 2))
          else if c.val = 1 then MvPolynomial.X (homVar b (1 : Fin 2))
          else if c.val = 2 then MvPolynomial.X (homVar a (1 : Fin 2))
          else 0
  | .nand p s, c =>
      let w := occVar I j (nandPair p).1
      if s.val = 0 then
        if c.val = 1 then MvPolynomial.X (homVar w (0 : Fin 2))
        else if c.val = 2 then MvPolynomial.X (homVar w (1 : Fin 2))
        else 0
      else
        if c.val = 1 then MvPolynomial.X (homVar w (1 : Fin 2))
        else if c.val = 2 then MvPolynomial.X (homVar w (0 : Fin 2))
        else 0
  | .pal c₀, c => if c = c₀ then 1 else 0
  | .varEq r i, c =>
      let w := occVar I j r
      let c' := (c.val + k - 1 - i.val) % k
      if c' = 0 then MvPolynomial.X (homVar w (0 : Fin 2))
      else if c' = 1 then MvPolynomial.X (homVar w (1 : Fin 2))
      else 0
  | .palEq c₀ i, c =>
      if (c.val + k - 1 - i.val) % k = c₀.val then 1 else 0

/-- Global degree-`≤ 1` variable substitution `lnSubst F I k` pulling color indicators of
`lnColorGraph I k` back to the `N * 2` indicator variables of `cspToCNF I`. -/
noncomputable def lnSubst (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) (k : Nat) :
    Fin (lnNumVerts I.constraints.length k * k) → MvPolynomial (Fin (N * 2)) F :=
  fun idx =>
    let vc := decodeColorVar idx
    let du := lnDecodeVert vc.1
    lnSubstLoc F I k du.1 du.2 vc.2

/-- Evaluating `lnSubst F I k` at `colorVar k (lnVert j loc) c` yields `lnSubstLoc F I k j loc c`. -/
@[simp] theorem lnSubst_colorVar_lnVert (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (j : Fin I.constraints.length) (loc : LNLocalVert k) (c : Fin k) :
    lnSubst F I k (colorVar k (lnVert j loc) c) = lnSubstLoc F I k j loc c := by
  simp [lnSubst, decodeColorVar_colorVar, lnDecodeVert_lnVert]

/-- Every substituted polynomial `lnSubst F I k idx` has degree at most `1`. -/
theorem polyDeg_lnSubst_le_one (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) (k : Nat)
    (idx : Fin (lnNumVerts I.constraints.length k * k)) :
    polyDeg (lnSubst F I k idx) ≤ 1 := by
  dsimp only [lnSubst]
  generalize lnDecodeVert (decodeColorVar idx).1 = du
  generalize (decodeColorVar idx).2 = c
  rcases du with ⟨j, loc⟩
  cases loc with
  | varOcc r => dsimp only [lnSubstLoc]; split_ifs <;> first | exact polyDeg_X_le _ | simp [polyDeg]
  | tri r =>
      dsimp only [lnSubstLoc]
      fin_cases r <;> dsimp only <;> split_ifs <;> first | exact polyDeg_X_le _ | simp [polyDeg]
  | nand p s => dsimp only [lnSubstLoc]; split_ifs <;> first | exact polyDeg_X_le _ | simp [polyDeg]
  | pal c₀ => dsimp only [lnSubstLoc]; split_ifs <;> simp [polyDeg]
  | varEq r i => dsimp only [lnSubstLoc]; split_ifs <;> first | exact polyDeg_X_le _ | simp [polyDeg]
  | palEq c₀ i => dsimp only [lnSubstLoc]; split_ifs <;> simp [polyDeg]

private theorem ln_polyDeg_X_mul_X {R : Type} [CommRing R] {m : Nat} (a b : Fin m) :
    polyDeg ((MvPolynomial.X a : MvPolynomial (Fin m) R) * MvPolynomial.X b) ≤ 2 := by
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X a : MvPolynomial (Fin m) R)
    (MvPolynomial.X b)
  have ha := polyDeg_X_le (R := R) a; have hb := polyDeg_X_le (R := R) b
  dsimp only [polyDeg] at ha hb ⊢; omega

private theorem ln_polyDeg_one_sub_X {R : Type} [CommRing R] {m : Nat} (a : Fin m) :
    polyDeg ((1 : MvPolynomial (Fin m) R) - MvPolynomial.X a) ≤ 1 := by
  rw [sub_eq_add_neg]
  have h := MvPolynomial.totalDegree_add (1 : MvPolynomial (Fin m) R) (-MvPolynomial.X a)
  have hn : (-MvPolynomial.X a : MvPolynomial (Fin m) R).totalDegree =
      polyDeg (MvPolynomial.X a : MvPolynomial (Fin m) R) := polyDeg_neg _
  have hx := polyDeg_X_le (R := R) a
  dsimp only [polyDeg] at hn hx ⊢; simp only [MvPolynomial.totalDegree_one] at h; omega

private theorem ln_polyDeg_X_add_X {R : Type} [CommRing R] {m : Nat} (a b : Fin m) :
    polyDeg ((MvPolynomial.X a : MvPolynomial (Fin m) R) + MvPolynomial.X b) ≤ 1 := by
  have h := MvPolynomial.totalDegree_add (MvPolynomial.X a : MvPolynomial (Fin m) R) (MvPolynomial.X b)
  have ha := polyDeg_X_le (R := R) a; have hb := polyDeg_X_le (R := R) b
  dsimp only [polyDeg] at ha hb ⊢; omega

private theorem ln_polyDeg_three_X {R : Type} [CommRing R] {m : Nat} (a b c : Fin m) :
    polyDeg ((MvPolynomial.X a : MvPolynomial (Fin m) R) * MvPolynomial.X b * MvPolynomial.X c) ≤ 3 := by
  have h1 := MvPolynomial.totalDegree_mul
    ((MvPolynomial.X a : MvPolynomial (Fin m) R) * MvPolynomial.X b) (MvPolynomial.X c)
  have h2 := ln_polyDeg_X_mul_X (R := R) a b
  have h3 := polyDeg_X_le (R := R) c
  dsimp only [polyDeg] at h2 h3 ⊢; omega

private theorem ln_polyDeg_sub {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  have h := MvPolynomial.totalDegree_add p (-q)
  have hn : (-q).totalDegree = polyDeg q := polyDeg_neg q
  dsimp only [polyDeg] at hn ⊢; omega

private theorem ln_polyDeg_add {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem ln_polyDeg_mul {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem csp_totality_clausePoly_mem (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) (w : Fin N) :
    ((1 - MvPolynomial.X (homVar w (0 : Fin 2))) *
      (1 - MvPolynomial.X (homVar w (1 : Fin 2))) : MvPolynomial (Fin (N * 2)) F) ∈
      (cspToCNF I).map (clausePoly F) := by
  let cl : Clause (N * 2) := (List.finRange 2).map fun b => ⟨homVar w b, true⟩
  have hcl : cl ∈ cspToCNF I :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩))
  refine List.mem_map.mpr ⟨cl, hcl, ?_⟩
  simp [cl, List.finRange, clausePoly, litPoly]

private theorem csp_uniq_clausePoly_mem (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) (w : Fin N) :
    (MvPolynomial.X (homVar w (0 : Fin 2)) * MvPolynomial.X (homVar w (1 : Fin 2)) :
      MvPolynomial (Fin (N * 2)) F) ∈ (cspToCNF I).map (clausePoly F) := by
  let cl : Clause (N * 2) := [⟨homVar w (0 : Fin 2), false⟩, ⟨homVar w (1 : Fin 2), false⟩]
  have hcl : cl ∈ cspToCNF I := by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨w, List.mem_finRange w, ?_⟩
    refine List.mem_flatMap.mpr ⟨(0 : Fin 2), List.mem_finRange _, ?_⟩
    refine List.mem_map.mpr ⟨(1 : Fin 2), ?_, rfl⟩
    simp [List.mem_filter, List.mem_finRange]
  refine List.mem_map.mpr ⟨cl, hcl, ?_⟩
  simp [cl, clausePoly, litPoly]

private theorem csp_forb_clausePoly_mem (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) (j : Fin I.constraints.length)
    (b0 b1 b2 : Fin 2) (hbad : b0.val + b1.val + b2.val ≠ 1) :
    (MvPolynomial.X (homVar (occVar I j 0) b0) *
      MvPolynomial.X (homVar (occVar I j 1) b1) *
      MvPolynomial.X (homVar (occVar I j 2) b2) : MvPolynomial (Fin (N * 2)) F) ∈
      (cspToCNF I).map (clausePoly F) := by
  have hcon_mem : I.constraints[j.val] ∈ I.constraints := List.getElem_mem j.isLt
  dsimp only [occVar]
  generalize hc : I.constraints[j.val] = con at hcon_mem ⊢
  rcases con with ⟨rel, hmem, scope⟩
  have hrel : rel = oneInThreeRel := List.mem_singleton.mp hmem
  subst hrel
  let τ : Fin 3 → Fin 2 := fun i =>
    match i.val with
    | 0 => b0
    | 1 => b1
    | _ => b2
  have hholds : oneInThreeRel.holds τ = false := by
    dsimp only [oneInThreeRel, τ]; simp [hbad]
  have hτ_f : τ ∈ (allFinTuples 3 2).filter (fun s => !oneInThreeRel.holds s) :=
    List.mem_filter.mpr ⟨mem_allFinTuples τ, by rw [hholds]; rfl⟩
  let t := (List.finRange 3).map fun i => (scope i, τ i)
  let cl : Clause (N * 2) := t.map fun ab => ⟨homVar ab.1 ab.2, false⟩
  have hcl : cl ∈ cspToCNF I :=
    List.mem_append_right _ (List.mem_map.mpr
      ⟨t, List.mem_flatMap.mpr ⟨⟨oneInThreeRel, hmem, scope⟩, hcon_mem,
        List.mem_map.mpr ⟨τ, hτ_f, rfl⟩⟩, rfl⟩)
  refine List.mem_map.mpr ⟨cl, hcl, ?_⟩
  have hcl_eq : cl = [⟨homVar (oneInThreeScope ⟨oneInThreeRel, hmem, scope⟩ 0) b0, false⟩,
      ⟨homVar (oneInThreeScope ⟨oneInThreeRel, hmem, scope⟩ 1) b1, false⟩,
      ⟨homVar (oneInThreeScope ⟨oneInThreeRel, hmem, scope⟩ 2) b2, false⟩] := by
    simp only [cl, t, oneInThreeScope, List.finRange, List.map_cons, List.map_nil, τ]; rfl
  rw [hcl_eq]
  simp only [clausePoly, litPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bool.false_eq_true, ↓reduceIte, mul_one]
  ring

private theorem csp_sum_sub_one_ns (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N)
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (hsub : ∀ f ∈ (cspToCNF I).map (clausePoly F), f ∈ axioms) (w : Fin N) :
    PureNSDerivesAtDeg F axioms 2
      (MvPolynomial.X (homVar w (0 : Fin 2)) + MvPolynomial.X (homVar w (1 : Fin 2)) - 1) := by
  let x0 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar w (0 : Fin 2))
  let x1 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar w (1 : Fin 2))
  have htot : PureNSDerivesAtDeg F axioms 2 ((1 - x0) * (1 - x1)) :=
    pureNSDerives_axiom (hsub _ (csp_totality_clausePoly_mem F I w))
      (le_trans (ln_polyDeg_mul _ _) (Nat.add_le_add (ln_polyDeg_one_sub_X _) (ln_polyDeg_one_sub_X _)))
  have huniq : PureNSDerivesAtDeg F axioms 2 (x0 * x1) :=
    pureNSDerives_axiom (hsub _ (csp_uniq_clausePoly_mem F I w)) (ln_polyDeg_X_mul_X _ _)
  have hid : x0 + x1 - 1 = x0 * x1 - (1 - x0) * (1 - x1) := by ring
  rw [hid]
  exact pureNSDerives_sub huniq htot

private theorem csp_pair11_ns (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N)
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (hsub : ∀ f ∈ (cspToCNF I).map (clausePoly F), f ∈ axioms)
    (j : Fin I.constraints.length) {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) :
    PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar (occVar I j r₁) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j r₂) (1 : Fin 2))) := by
  have hcombine : ∀ (a b c : Fin 3),
      (MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j c) (0 : Fin 2)) : MvPolynomial (Fin (N * 2)) F) ∈ axioms →
      (MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j c) (1 : Fin 2)) : MvPolynomial (Fin (N * 2)) F) ∈ axioms →
      PureNSDerivesAtDeg F axioms 4
        (MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) *
          MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2))) := by
    intro a b c hf0 hf1
    have h0 := pureNSDerives_axiom (d := 4) hf0 (le_trans (ln_polyDeg_three_X _ _ _) (by decide))
    have h1 := pureNSDerives_axiom (d := 4) hf1 (le_trans (ln_polyDeg_three_X _ _ _) (by decide))
    have ht := csp_sum_sub_one_ns F I hsub (occVar I j c)
    have hmx := ln_polyDeg_X_mul_X (R := F) (homVar (occVar I j a) (1 : Fin 2))
      (homVar (occVar I j b) (1 : Fin 2))
    have hmul : PureNSDerivesAtDeg F axioms 4
        ((MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) *
          MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2))) *
          (MvPolynomial.X (homVar (occVar I j c) (0 : Fin 2)) +
            MvPolynomial.X (homVar (occVar I j c) (1 : Fin 2)) - 1)) :=
      pureNSDerives_mono (by omega) (pureNSDerives_mul_poly _ ht)
    have hid : (MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) : MvPolynomial (Fin (N * 2)) F) *
        MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2)) =
        (MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) *
          MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2)) *
          MvPolynomial.X (homVar (occVar I j c) (0 : Fin 2))) +
        (MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) *
          MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2)) *
          MvPolynomial.X (homVar (occVar I j c) (1 : Fin 2))) -
        (MvPolynomial.X (homVar (occVar I j a) (1 : Fin 2)) *
          MvPolynomial.X (homVar (occVar I j b) (1 : Fin 2))) *
          (MvPolynomial.X (homVar (occVar I j c) (0 : Fin 2)) +
            MvPolynomial.X (homVar (occVar I j c) (1 : Fin 2)) - 1) := by ring
    rw [hid]; exact pureNSDerives_sub (pureNSDerives_add h0 h1) hmul
  have hm110 : (MvPolynomial.X (homVar (occVar I j 0) (1 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 1) (1 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 2) (0 : Fin 2)) : MvPolynomial (Fin (N * 2)) F) ∈ axioms :=
    hsub _ (csp_forb_clausePoly_mem F I j 1 1 0 (by decide))
  have hm101 : (MvPolynomial.X (homVar (occVar I j 0) (1 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 1) (0 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 2) (1 : Fin 2)) : MvPolynomial (Fin (N * 2)) F) ∈ axioms :=
    hsub _ (csp_forb_clausePoly_mem F I j 1 0 1 (by decide))
  have hm011 : (MvPolynomial.X (homVar (occVar I j 0) (0 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 1) (1 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 2) (1 : Fin 2)) : MvPolynomial (Fin (N * 2)) F) ∈ axioms :=
    hsub _ (csp_forb_clausePoly_mem F I j 0 1 1 (by decide))
  have hm111 : (MvPolynomial.X (homVar (occVar I j 0) (1 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 1) (1 : Fin 2)) *
      MvPolynomial.X (homVar (occVar I j 2) (1 : Fin 2)) : MvPolynomial (Fin (N * 2)) F) ∈ axioms :=
    hsub _ (csp_forb_clausePoly_mem F I j 1 1 1 (by decide))
  have h01 : PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar (occVar I j 0) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j 1) (1 : Fin 2))) := hcombine 0 1 2 hm110 hm111
  have h02 : PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar (occVar I j 0) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j 2) (1 : Fin 2))) :=
    hcombine 0 2 1 (by convert hm101 using 1; ring) (by convert hm111 using 1; ring)
  have h12 : PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar (occVar I j 1) (1 : Fin 2)) *
        MvPolynomial.X (homVar (occVar I j 2) (1 : Fin 2))) :=
    hcombine 1 2 0 (by convert hm011 using 1; ring) (by convert hm111 using 1; ring)
  have hcase : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := fun r => by fin_cases r <;> simp
  rcases hcase r₁ with rfl | rfl | rfl <;> rcases hcase r₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact h01
  · exact h02
  · simpa only [mul_comm] using h01
  · exact absurd rfl hne
  · exact h12
  · simpa only [mul_comm] using h02
  · simpa only [mul_comm] using h12
  · exact absurd rfl hne

private theorem csp_oneInThree_sum_ns (F : Type) [CommRing F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N)
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (hsub : ∀ f ∈ (cspToCNF I).map (clausePoly F), f ∈ axioms)
    (j : Fin I.constraints.length) :
    PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar (occVar I j 0) (1 : Fin 2)) +
        MvPolynomial.X (homVar (occVar I j 1) (1 : Fin 2)) +
        MvPolynomial.X (homVar (occVar I j 2) (1 : Fin 2)) - 1) := by
  let a0 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar (occVar I j 0) (0 : Fin 2))
  let a1 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar (occVar I j 0) (1 : Fin 2))
  let b0 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar (occVar I j 1) (0 : Fin 2))
  let b1 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar (occVar I j 1) (1 : Fin 2))
  let c0 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar (occVar I j 2) (0 : Fin 2))
  let c1 : MvPolynomial (Fin (N * 2)) F := MvPolynomial.X (homVar (occVar I j 2) (1 : Fin 2))
  have hf110 : PureNSDerivesAtDeg F axioms 4 (a1 * b1 * c0) :=
    pureNSDerives_axiom (hsub _ (csp_forb_clausePoly_mem F I j 1 1 0 (by decide)))
      (le_trans (ln_polyDeg_three_X _ _ _) (by decide))
  have hf101 : PureNSDerivesAtDeg F axioms 4 (a1 * b0 * c1) :=
    pureNSDerives_axiom (hsub _ (csp_forb_clausePoly_mem F I j 1 0 1 (by decide)))
      (le_trans (ln_polyDeg_three_X _ _ _) (by decide))
  have hf011 : PureNSDerivesAtDeg F axioms 4 (a0 * b1 * c1) :=
    pureNSDerives_axiom (hsub _ (csp_forb_clausePoly_mem F I j 0 1 1 (by decide)))
      (le_trans (ln_polyDeg_three_X _ _ _) (by decide))
  have hf111 : PureNSDerivesAtDeg F axioms 4 (a1 * b1 * c1) :=
    pureNSDerives_axiom (hsub _ (csp_forb_clausePoly_mem F I j 1 1 1 (by decide)))
      (le_trans (ln_polyDeg_three_X _ _ _) (by decide))
  have hf000 : PureNSDerivesAtDeg F axioms 4 (a0 * b0 * c0) :=
    pureNSDerives_axiom (hsub _ (csp_forb_clausePoly_mem F I j 0 0 0 (by decide)))
      (le_trans (ln_polyDeg_three_X _ _ _) (by decide))
  have hta := csp_sum_sub_one_ns F I hsub (occVar I j 0)
  have htb := csp_sum_sub_one_ns F I hsub (occVar I j 1)
  have htc := csp_sum_sub_one_ns F I hsub (occVar I j 2)
  have hpa_deg : polyDeg (b0 * c0 - b1 * c1) ≤ 2 :=
    le_trans (ln_polyDeg_sub _ _) (max_le (ln_polyDeg_X_mul_X _ _) (ln_polyDeg_X_mul_X _ _))
  have hpb_deg : polyDeg (c0 - a1 * c0 - a1 * c1) ≤ 2 := by
    have h1 := ln_polyDeg_sub (c0 - a1 * c0) (a1 * c1)
    have h2 := ln_polyDeg_sub c0 (a1 * c0)
    have hx : polyDeg c0 ≤ 1 := polyDeg_X_le _
    have hm1 : polyDeg (a1 * c0) ≤ 2 := ln_polyDeg_X_mul_X _ _
    have hm2 : polyDeg (a1 * c1) ≤ 2 := ln_polyDeg_X_mul_X _ _
    omega
  have hpc_deg : polyDeg ((1 : MvPolynomial (Fin (N * 2)) F) - a1 - b1) ≤ 1 := by
    have h1 := ln_polyDeg_sub ((1 : MvPolynomial (Fin (N * 2)) F) - a1) b1
    have h2 : polyDeg ((1 : MvPolynomial (Fin (N * 2)) F) - a1) ≤ 1 := ln_polyDeg_one_sub_X _
    have hb : polyDeg b1 ≤ 1 := polyDeg_X_le _
    omega
  have hma : PureNSDerivesAtDeg F axioms 4 ((b0 * c0 - b1 * c1) * (a0 + a1 - 1)) :=
    pureNSDerives_mono (by omega) (pureNSDerives_mul_poly _ hta)
  have hmb : PureNSDerivesAtDeg F axioms 4 ((c0 - a1 * c0 - a1 * c1) * (b0 + b1 - 1)) :=
    pureNSDerives_mono (by omega) (pureNSDerives_mul_poly _ htb)
  have hmc : PureNSDerivesAtDeg F axioms 4 ((1 - a1 - b1) * (c0 + c1 - 1)) :=
    pureNSDerives_mono (by omega) (pureNSDerives_mul_poly _ htc)
  have hid : a1 + b1 + c1 - 1 =
      (a1 * b1 * c0 + a1 * b0 * c1 + a0 * b1 * c1 + (a1 * b1 * c1 + a1 * b1 * c1) - a0 * b0 * c0) +
      ((b0 * c0 - b1 * c1) * (a0 + a1 - 1) +
        (c0 - a1 * c0 - a1 * c1) * (b0 + b1 - 1) +
        (1 - a1 - b1) * (c0 + c1 - 1)) := by ring
  change PureNSDerivesAtDeg F axioms 4 (a1 + b1 + c1 - 1)
  rw [hid]
  exact pureNSDerives_add
    (pureNSDerives_sub
      (pureNSDerives_add
        (pureNSDerives_add (pureNSDerives_add hf110 hf101) hf011)
        (pureNSDerives_add hf111 hf111))
      hf000)
    (pureNSDerives_add (pureNSDerives_add hma hmb) hmc)

private theorem shift_mod_bijective {k : Nat} (hk : 1 ≤ k) (i : Fin (k - 1)) :
    Function.Bijective (fun c : Fin k => (⟨(c.val + k - 1 - i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k)) := by
  refine (Finite.injective_iff_bijective (f := _)).mp fun c₁ c₂ heq => ?_
  have hv := congrArg Fin.val heq
  dsimp only at hv
  have h1 := c₁.isLt; have h2 := c₂.isLt; have hi := i.isLt
  have hcase : ∀ c : Nat, c < k →
      (c + k - 1 - i.val) % k = if c + k - 1 - i.val < k then c + k - 1 - i.val
        else c + k - 1 - i.val - k := fun c hc => by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase c₁.val h1, hcase c₂.val h2] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private theorem shift_mod_ne_self {k : Nat} (hk : 2 ≤ k) (c : Fin k) (i : Fin (k - 1)) :
    (c.val + k - 1 - i.val) % k ≠ c.val := by
  have hc := c.isLt; have hi := i.isLt
  by_cases hlt : c.val + k - 1 - i.val < k
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem shift_mod_ne_of_ne {k : Nat} (hk : 2 ≤ k) (c : Fin k) {i₁ i₂ : Fin (k - 1)}
    (hne : i₁ ≠ i₂) :
    (c.val + k - 1 - i₁.val) % k ≠ (c.val + k - 1 - i₂.val) % k := by
  intro heq
  have hc := c.isLt; have h1 := i₁.isLt; have h2 := i₂.isLt
  have hcase : ∀ i : Nat, i < k - 1 →
      (c.val + k - 1 - i) % k = if c.val + k - 1 - i < k then c.val + k - 1 - i
        else c.val + k - 1 - i - k := fun i hi => by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase i₁.val h1, hcase i₂.val h2] at heq
  split_ifs at heq <;> exact hne (Fin.ext (by omega))

private theorem lnSubst_sum_01 (F : Type) [CommRing F] {N k : Nat} (hk : 3 ≤ k)
    (a b : MvPolynomial (Fin (N * 2)) F) :
    (∑ c : Fin k, if c.val = 0 then a else if c.val = 1 then b else 0) = a + b := by
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  have h01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  have h1_mem : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ c1⟩
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have hrest : (∑ c ∈ (Finset.univ.erase c0).erase c1,
      if c.val = 0 then a else if c.val = 1 then b else 0) = 0 :=
    Finset.sum_eq_zero fun c hc => by
      have hne1 : c ≠ c1 := (Finset.mem_erase.mp hc).1
      have hne0 : c ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hv0 : c.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : c.val ≠ 1 := fun h => hne1 (Fin.ext h)
      simp [hv0, hv1]
  rw [hrest, add_zero]; simp [c0, c1]

private theorem lnSubst_sum_012 (F : Type) [CommRing F] {N k : Nat} (hk : 3 ≤ k)
    (a b d : MvPolynomial (Fin (N * 2)) F) :
    (∑ c : Fin k, if c.val = 0 then a else if c.val = 1 then b else if c.val = 2 then d else 0) =
      a + b + d := by
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  let c2 : Fin k := ⟨2, by omega⟩
  have h01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
  have h02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c0, c2] at this
  have h12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  have h1m : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ c1⟩
  rw [← Finset.add_sum_erase _ _ h1m]
  have h2m : c2 ∈ (Finset.univ.erase c0).erase c1 :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ c2⟩⟩
  rw [← Finset.add_sum_erase _ _ h2m]
  have hrest : (∑ c ∈ ((Finset.univ.erase c0).erase c1).erase c2,
      if c.val = 0 then a else if c.val = 1 then b else if c.val = 2 then d else 0) = 0 :=
    Finset.sum_eq_zero fun c hc => by
      have hne2 : c ≠ c2 := (Finset.mem_erase.mp hc).1
      have hne1 : c ≠ c1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hne0 : c ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2).1
      have hv0 : c.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : c.val ≠ 1 := fun h => hne1 (Fin.ext h)
      have hv2 : c.val ≠ 2 := fun h => hne2 (Fin.ext h)
      simp [hv0, hv1, hv2]
  rw [hrest, add_zero, ← add_assoc]; simp [c0, c1, c2]

private theorem lnSubst_sum_12 (F : Type) [CommRing F] {N k : Nat} (hk : 3 ≤ k)
    (a b : MvPolynomial (Fin (N * 2)) F) :
    (∑ c : Fin k, if c.val = 1 then a else if c.val = 2 then b else 0) = a + b := by
  let c1 : Fin k := ⟨1, by omega⟩
  let c2 : Fin k := ⟨2, by omega⟩
  have h12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1)]
  have h2m : c2 ∈ Finset.univ.erase c1 := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ c2⟩
  rw [← Finset.add_sum_erase _ _ h2m]
  have hrest : (∑ c ∈ (Finset.univ.erase c1).erase c2,
      if c.val = 1 then a else if c.val = 2 then b else 0) = 0 :=
    Finset.sum_eq_zero fun c hc => by
      have hne2 : c ≠ c2 := (Finset.mem_erase.mp hc).1
      have hne1 : c ≠ c1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hv1 : c.val ≠ 1 := fun h => hne1 (Fin.ext h)
      have hv2 : c.val ≠ 2 := fun h => hne2 (Fin.ext h)
      simp [hv1, hv2]
  rw [hrest, add_zero]; simp [c1, c2]

private theorem lnSubst_pair_prod (F : Type) [Field F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N)
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (hsubCSP : ∀ g ∈ (cspToCNF I).map (clausePoly F), g ∈ axioms)
    (w : Fin N) (a b : Nat) (hne : a ≠ b) :
    PureNSDerivesAtDeg F axioms 4
      ((if a = 0 then (MvPolynomial.X (homVar w (0 : Fin 2)) : MvPolynomial (Fin (N * 2)) F)
        else if a = 1 then MvPolynomial.X (homVar w (1 : Fin 2)) else 0) *
       (if b = 0 then MvPolynomial.X (homVar w (0 : Fin 2))
        else if b = 1 then MvPolynomial.X (homVar w (1 : Fin 2)) else 0)) := by
  have huniq_w : PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar w (0 : Fin 2)) * MvPolynomial.X (homVar w (1 : Fin 2))) :=
    pureNSDerives_axiom (hsubCSP _ (csp_uniq_clausePoly_mem F I w))
      (le_trans (ln_polyDeg_X_mul_X _ _) (by decide))
  split_ifs
  · omega
  · exact huniq_w
  · rw [mul_zero]; exact pureNSDerives_zero axioms 4
  · simpa only [mul_comm] using huniq_w
  · omega
  · rw [mul_zero]; exact pureNSDerives_zero axioms 4
  · rw [zero_mul]; exact pureNSDerives_zero axioms 4
  · rw [zero_mul]; exact pureNSDerives_zero axioms 4
  · rw [zero_mul]; exact pureNSDerives_zero axioms 4

private theorem lnSubst_ite3_same (F : Type) [CommRing F] {N k : Nat}
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (a₁ b₁ d₁ a₂ b₂ d₂ : MvPolynomial (Fin (N * 2)) F) (c : Fin k)
    (h0 : PureNSDerivesAtDeg F axioms 4 (a₁ * a₂))
    (h1 : PureNSDerivesAtDeg F axioms 4 (b₁ * b₂))
    (h2 : PureNSDerivesAtDeg F axioms 4 (d₁ * d₂)) :
    PureNSDerivesAtDeg F axioms 4
      ((if c.val = 0 then a₁ else if c.val = 1 then b₁ else if c.val = 2 then d₁ else 0) *
       (if c.val = 0 then a₂ else if c.val = 1 then b₂ else if c.val = 2 then d₂ else 0)) := by
  by_cases hc0 : c.val = 0
  · simpa [hc0] using h0
  · by_cases hc1 : c.val = 1
    · simpa [hc0, hc1] using h1
    · by_cases hc2 : c.val = 2
      · simpa [hc0, hc1, hc2] using h2
      · simp only [hc0, hc1, hc2, ↓reduceIte, mul_zero]; exact pureNSDerives_zero axioms 4

private theorem lnSubst_ite3_diff (F : Type) [CommRing F] {N k : Nat}
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (a b d : MvPolynomial (Fin (N * 2)) F) (c₁ c₂ : Fin k) (hlt : c₁.val < c₂.val)
    (hab : PureNSDerivesAtDeg F axioms 4 (a * b))
    (had : PureNSDerivesAtDeg F axioms 4 (a * d))
    (hbd : PureNSDerivesAtDeg F axioms 4 (b * d)) :
    PureNSDerivesAtDeg F axioms 4
      ((if c₁.val = 0 then a else if c₁.val = 1 then b else if c₁.val = 2 then d else 0) *
       (if c₂.val = 0 then a else if c₂.val = 1 then b else if c₂.val = 2 then d else 0)) := by
  by_cases h10 : c₁.val = 0
  · have h20 : c₂.val ≠ 0 := by omega
    by_cases h21 : c₂.val = 1
    · simpa [h10, h20, h21] using hab
    · by_cases h22 : c₂.val = 2
      · simpa [h10, h20, h21, h22] using had
      · simp only [h10, h20, h21, h22, ↓reduceIte, mul_zero]; exact pureNSDerives_zero axioms 4
  · by_cases h11 : c₁.val = 1
    · have h20 : c₂.val ≠ 0 := by omega
      have h21 : c₂.val ≠ 1 := by omega
      by_cases h22 : c₂.val = 2
      · simpa [h10, h11, h20, h21, h22] using hbd
      · simp only [h10, h11, h20, h21, h22, ↓reduceIte, mul_zero]; exact pureNSDerives_zero axioms 4
    · have h20 : c₂.val ≠ 0 := by omega
      have h21 : c₂.val ≠ 1 := by omega
      have h22 : c₂.val ≠ 2 := by omega
      simp only [h10, h11, h20, h21, h22, ↓reduceIte, mul_zero]; exact pureNSDerives_zero axioms 4

private theorem lnSubst_ite12_same (F : Type) [CommRing F] {N k : Nat}
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (a₁ b₁ a₂ b₂ : MvPolynomial (Fin (N * 2)) F) (c : Fin k)
    (h1 : PureNSDerivesAtDeg F axioms 4 (a₁ * a₂))
    (h2 : PureNSDerivesAtDeg F axioms 4 (b₁ * b₂)) :
    PureNSDerivesAtDeg F axioms 4
      ((if c.val = 1 then a₁ else if c.val = 2 then b₁ else 0) *
       (if c.val = 1 then a₂ else if c.val = 2 then b₂ else 0)) := by
  by_cases hc1 : c.val = 1
  · simpa [hc1] using h1
  · by_cases hc2 : c.val = 2
    · simpa [hc1, hc2] using h2
    · simp only [hc1, hc2, ↓reduceIte, mul_zero]; exact pureNSDerives_zero axioms 4

private theorem lnSubst_ite12_diff (F : Type) [CommRing F] {N k : Nat}
    {axioms : List (MvPolynomial (Fin (N * 2)) F)}
    (a b : MvPolynomial (Fin (N * 2)) F) (c₁ c₂ : Fin k) (hlt : c₁.val < c₂.val)
    (hab : PureNSDerivesAtDeg F axioms 4 (a * b)) :
    PureNSDerivesAtDeg F axioms 4
      ((if c₁.val = 1 then a else if c₁.val = 2 then b else 0) *
       (if c₂.val = 1 then a else if c₂.val = 2 then b else 0)) := by
  by_cases h11 : c₁.val = 1
  · have h21 : c₂.val ≠ 1 := by omega
    by_cases h22 : c₂.val = 2
    · simpa [h11, h21, h22] using hab
    · simp only [h11, h21, h22, ↓reduceIte, mul_zero]; exact pureNSDerives_zero axioms 4
  · by_cases h12 : c₁.val = 2
    · have h21 : c₂.val ≠ 1 := by omega
      have h22 : c₂.val ≠ 2 := by omega
      simp only [h11, h12, h21, h22, ↓reduceIte, mul_zero]; exact pureNSDerives_zero axioms 4
    · simp only [h11, h12, ↓reduceIte, zero_mul]; exact pureNSDerives_zero axioms 4

private theorem lnSubst_totality_ns (F : Type) [Field F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) {k : Nat} (hk : 3 ≤ k)
    (axioms : List (MvPolynomial (Fin (N * 2)) F))
    (hsubCSP : ∀ g ∈ (cspToCNF I).map (clausePoly F), g ∈ axioms)
    (j : Fin I.constraints.length) (loc : LNLocalVert k) :
    PureNSDerivesAtDeg F axioms 4 ((∑ c : Fin k, lnSubstLoc F I k j loc c) - 1) := by
  have htot_w : ∀ w : Fin N, PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar w (0 : Fin 2)) + MvPolynomial.X (homVar w (1 : Fin 2)) - 1) := fun w =>
    pureNSDerives_mono (by decide) (csp_sum_sub_one_ns F I hsubCSP w)
  have hfin3 : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := fun r => by fin_cases r <;> simp
  have hfin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := fun s => by fin_cases s <;> simp
  cases loc with
  | varOcc r =>
      dsimp only [lnSubstLoc]; rw [lnSubst_sum_01 F hk]; exact htot_w (occVar I j r)
  | tri r =>
      rcases hfin3 r with rfl | rfl | rfl
      · simp only [lnSubstLoc, Fin.val_zero]; rw [lnSubst_sum_012 F hk]
        convert csp_oneInThree_sum_ns F I hsubCSP j using 1; ring
      · simp only [lnSubstLoc, Fin.val_one]; rw [lnSubst_sum_012 F hk]
        convert csp_oneInThree_sum_ns F I hsubCSP j using 1; ring
      · simp only [lnSubstLoc, Fin.val_two]; rw [lnSubst_sum_012 F hk]
        convert csp_oneInThree_sum_ns F I hsubCSP j using 1; ring
  | nand p s =>
      rcases hfin2 s with rfl | rfl
      · simp only [lnSubstLoc, Fin.val_zero, ↓reduceIte]; rw [lnSubst_sum_12 F hk]
        exact htot_w (occVar I j (nandPair p).1)
      · simp only [lnSubstLoc, Fin.val_one, one_ne_zero, ↓reduceIte]; rw [lnSubst_sum_12 F hk]
        convert htot_w (occVar I j (nandPair p).1) using 1; ring
  | pal c₀ =>
      dsimp only [lnSubstLoc]
      have h1 : (∑ c : Fin k, if c = c₀ then (1 : MvPolynomial (Fin (N * 2)) F) else 0) = 1 := by simp
      rw [h1, sub_self]; exact pureNSDerives_zero axioms 4
  | varEq r i =>
      dsimp only [lnSubstLoc]
      let eqv := Equiv.ofBijective _ (shift_mod_bijective (k := k) (by omega) i)
      have hreidx : (∑ c : Fin k,
          if (c.val + k - 1 - i.val) % k = 0 then
            (MvPolynomial.X (homVar (occVar I j r) (0 : Fin 2)) : MvPolynomial (Fin (N * 2)) F)
          else if (c.val + k - 1 - i.val) % k = 1 then
            MvPolynomial.X (homVar (occVar I j r) (1 : Fin 2)) else 0) =
          ∑ c : Fin k,
            if c.val = 0 then MvPolynomial.X (homVar (occVar I j r) (0 : Fin 2))
            else if c.val = 1 then MvPolynomial.X (homVar (occVar I j r) (1 : Fin 2)) else 0 :=
        Finset.sum_equiv eqv (fun _ => by simp) (fun _ _ => rfl)
      rw [hreidx, lnSubst_sum_01 F hk]; exact htot_w (occVar I j r)
  | palEq c₀ i =>
      dsimp only [lnSubstLoc]
      let eqv := Equiv.ofBijective _ (shift_mod_bijective (k := k) (by omega) i)
      have hreidx : (∑ c : Fin k,
          if (c.val + k - 1 - i.val) % k = c₀.val then (1 : MvPolynomial (Fin (N * 2)) F) else 0) =
          ∑ c : Fin k, if c.val = c₀.val then (1 : MvPolynomial (Fin (N * 2)) F) else 0 :=
        Finset.sum_equiv eqv (fun _ => by simp) (fun _ _ => rfl)
      have h1 : (∑ c : Fin k, if c.val = c₀.val then (1 : MvPolynomial (Fin (N * 2)) F) else 0) = 1 := by
        have : ∀ c : Fin k, (c.val = c₀.val) ↔ (c = c₀) := fun c =>
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp [this]
      rw [hreidx, h1, sub_self]; exact pureNSDerives_zero axioms 4

private theorem lnSubst_unique_ns (F : Type) [Field F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) {k : Nat} (hk : 3 ≤ k)
    (axioms : List (MvPolynomial (Fin (N * 2)) F))
    (hsubCSP : ∀ g ∈ (cspToCNF I).map (clausePoly F), g ∈ axioms)
    (j : Fin I.constraints.length) (loc : LNLocalVert k)
    (c₁ c₂ : Fin k) (hlt : c₁.val < c₂.val) :
    PureNSDerivesAtDeg F axioms 4 (lnSubstLoc F I k j loc c₁ * lnSubstLoc F I k j loc c₂) := by
  have hne : c₁ ≠ c₂ := fun h => by subst h; omega
  have huniq_w : ∀ w : Fin N, PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar w (0 : Fin 2)) * MvPolynomial.X (homVar w (1 : Fin 2))) := fun w =>
    pureNSDerives_axiom (hsubCSP _ (csp_uniq_clausePoly_mem F I w))
      (le_trans (ln_polyDeg_X_mul_X _ _) (by decide))
  have hfin3 : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := fun r => by fin_cases r <;> simp
  have hfin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := fun s => by fin_cases s <;> simp
  cases loc with
  | varOcc r => exact lnSubst_pair_prod F I hsubCSP (occVar I j r) c₁.val c₂.val (by omega)
  | tri r =>
      rcases hfin3 r with rfl | rfl | rfl
      · simp only [lnSubstLoc, Fin.val_zero]
        exact lnSubst_ite3_diff F _ _ _ c₁ c₂ hlt (csp_pair11_ns F I hsubCSP j (by decide))
          (csp_pair11_ns F I hsubCSP j (by decide)) (csp_pair11_ns F I hsubCSP j (by decide))
      · simp only [lnSubstLoc, Fin.val_one]
        exact lnSubst_ite3_diff F _ _ _ c₁ c₂ hlt (csp_pair11_ns F I hsubCSP j (by decide))
          (csp_pair11_ns F I hsubCSP j (by decide)) (csp_pair11_ns F I hsubCSP j (by decide))
      · simp only [lnSubstLoc, Fin.val_two]
        exact lnSubst_ite3_diff F _ _ _ c₁ c₂ hlt (csp_pair11_ns F I hsubCSP j (by decide))
          (csp_pair11_ns F I hsubCSP j (by decide)) (csp_pair11_ns F I hsubCSP j (by decide))
  | nand p s =>
      rcases hfin2 s with rfl | rfl
      · simp only [lnSubstLoc, Fin.val_zero, ↓reduceIte]
        exact lnSubst_ite12_diff F _ _ c₁ c₂ hlt (huniq_w _)
      · simp only [lnSubstLoc, Fin.val_one, one_ne_zero, ↓reduceIte]
        exact lnSubst_ite12_diff F _ _ c₁ c₂ hlt (by simpa only [mul_comm] using huniq_w _)
  | pal c₀ =>
      dsimp only [lnSubstLoc]
      split_ifs with h1 h2
      · exfalso; exact hne (h1.trans h2.symm)
      · rw [mul_zero]; exact pureNSDerives_zero axioms 4
      · rw [zero_mul]; exact pureNSDerives_zero axioms 4
      · rw [zero_mul]; exact pureNSDerives_zero axioms 4
  | varEq r i =>
      dsimp only [lnSubstLoc]
      have hsh_ne : (c₁.val + k - 1 - i.val) % k ≠ (c₂.val + k - 1 - i.val) % k := by
        intro h
        have hfin : (⟨(c₁.val + k - 1 - i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(c₂.val + k - 1 - i.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h
        exact hne ((shift_mod_bijective (k := k) (by omega) i).1 hfin)
      exact lnSubst_pair_prod F I hsubCSP (occVar I j r) _ _ hsh_ne
  | palEq c₀ i =>
      dsimp only [lnSubstLoc]
      split_ifs with h1 h2
      · exfalso
        have hfin : (⟨(c₁.val + k - 1 - i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(c₂.val + k - 1 - i.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (h1.trans h2.symm)
        exact hne ((shift_mod_bijective (k := k) (by omega) i).1 hfin)
      · rw [mul_zero]; exact pureNSDerives_zero axioms 4
      · rw [zero_mul]; exact pureNSDerives_zero axioms 4
      · rw [zero_mul]; exact pureNSDerives_zero axioms 4

private theorem lnSubst_edge_raw_ns (F : Type) [Field F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) {k : Nat} (hk : 3 ≤ k)
    (axioms : List (MvPolynomial (Fin (N * 2)) F))
    (hsubCSP : ∀ g ∈ (cspToCNF I).map (clausePoly F), g ∈ axioms)
    (u v : Fin I.constraints.length × LNLocalVert k) (c : Fin k)
    (hr : lnEdgeRaw I k u v = true) :
    PureNSDerivesAtDeg F axioms 4 (lnSubstLoc F I k u.1 u.2 c * lnSubstLoc F I k v.1 v.2 c) := by
  have huniq_w : ∀ w : Fin N, PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar w (0 : Fin 2)) * MvPolynomial.X (homVar w (1 : Fin 2))) := fun w =>
    pureNSDerives_axiom (hsubCSP _ (csp_uniq_clausePoly_mem F I w))
      (le_trans (ln_polyDeg_X_mul_X _ _) (by decide))
  have huniq_w' : ∀ w : Fin N, PureNSDerivesAtDeg F axioms 4
      (MvPolynomial.X (homVar w (1 : Fin 2)) * MvPolynomial.X (homVar w (0 : Fin 2))) := fun w => by
    simpa only [mul_comm] using huniq_w w
  have hfin3 : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := fun r => by fin_cases r <;> simp
  have hfin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := fun s => by fin_cases s <;> simp
  rcases u with ⟨ju, lu⟩; rcases v with ⟨jv, lv⟩
  cases lu with
  | varOcc ru =>
      cases lv with
      | pal cv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          dsimp only [lnSubstLoc]
          split_ifs <;> first
            | (subst_vars; omega)
            | (rw [mul_zero]; exact pureNSDerives_zero axioms 4)
            | (rw [zero_mul]; exact pureNSDerives_zero axioms 4)
      | _ => simp [lnEdgeRaw] at hr
  | tri ru =>
      cases lv with
      | tri rv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          obtain ⟨rfl, hne⟩ := hr
          rcases hfin3 ru with rfl | rfl | rfl <;> rcases hfin3 rv with rfl | rfl | rfl
          · exact absurd rfl hne
          · simp only [lnSubstLoc, Fin.val_zero, Fin.val_one]
            exact lnSubst_ite3_same F _ _ _ _ _ _ c (csp_pair11_ns F I hsubCSP ju (by decide))
              (csp_pair11_ns F I hsubCSP ju (by decide)) (csp_pair11_ns F I hsubCSP ju (by decide))
          · simp only [lnSubstLoc, Fin.val_zero, Fin.val_two]
            exact lnSubst_ite3_same F _ _ _ _ _ _ c (csp_pair11_ns F I hsubCSP ju (by decide))
              (csp_pair11_ns F I hsubCSP ju (by decide)) (csp_pair11_ns F I hsubCSP ju (by decide))
          · simp only [lnSubstLoc, Fin.val_one, Fin.val_zero]
            exact lnSubst_ite3_same F _ _ _ _ _ _ c (csp_pair11_ns F I hsubCSP ju (by decide))
              (csp_pair11_ns F I hsubCSP ju (by decide)) (csp_pair11_ns F I hsubCSP ju (by decide))
          · exact absurd rfl hne
          · simp only [lnSubstLoc, Fin.val_one, Fin.val_two]
            exact lnSubst_ite3_same F _ _ _ _ _ _ c (csp_pair11_ns F I hsubCSP ju (by decide))
              (csp_pair11_ns F I hsubCSP ju (by decide)) (csp_pair11_ns F I hsubCSP ju (by decide))
          · simp only [lnSubstLoc, Fin.val_two, Fin.val_zero]
            exact lnSubst_ite3_same F _ _ _ _ _ _ c (csp_pair11_ns F I hsubCSP ju (by decide))
              (csp_pair11_ns F I hsubCSP ju (by decide)) (csp_pair11_ns F I hsubCSP ju (by decide))
          · simp only [lnSubstLoc, Fin.val_two, Fin.val_one]
            exact lnSubst_ite3_same F _ _ _ _ _ _ c (csp_pair11_ns F I hsubCSP ju (by decide))
              (csp_pair11_ns F I hsubCSP ju (by decide)) (csp_pair11_ns F I hsubCSP ju (by decide))
          · exact absurd rfl hne
      | varOcc rv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          by_cases hc0 : c.val = 0
          · rcases hfin3 ru with rfl | rfl | rfl <;>
              (simp only [lnSubstLoc, Fin.val_zero, Fin.val_one, Fin.val_two, hc0, ↓reduceIte];
                exact huniq_w' _)
          · by_cases hc1 : c.val = 1
            · rcases hfin3 ru with rfl | rfl | rfl <;>
                (simp only [lnSubstLoc, Fin.val_zero, Fin.val_one, Fin.val_two, hc0, hc1, ↓reduceIte];
                  exact csp_pair11_ns F I hsubCSP ju (by decide))
            · dsimp only [lnSubstLoc]; simp only [hc0, hc1, ↓reduceIte, mul_zero]
              exact pureNSDerives_zero axioms 4
      | pal cv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          by_cases hcc : c = cv
          · subst hcc
            have hc0 : c.val ≠ 0 := by omega
            have hc1 : c.val ≠ 1 := by omega
            have hc2 : c.val ≠ 2 := by omega
            rcases hfin3 ru with rfl | rfl | rfl <;>
              (simp only [lnSubstLoc, Fin.val_zero, Fin.val_one, Fin.val_two, hc0, hc1, hc2, ↓reduceIte,
                  zero_mul];
                exact pureNSDerives_zero axioms 4)
          · dsimp only [lnSubstLoc]; simp only [hcc, ↓reduceIte, mul_zero]
            exact pureNSDerives_zero axioms 4
      | _ => simp [lnEdgeRaw] at hr
  | nand pu su =>
      cases lv with
      | nand pv sv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          obtain ⟨rfl, rfl, hne⟩ := hr
          rcases hfin2 su with rfl | rfl <;> rcases hfin2 sv with rfl | rfl
          · exact absurd rfl hne
          · simp only [lnSubstLoc, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
            exact lnSubst_ite12_same F _ _ _ _ c (huniq_w _) (huniq_w' _)
          · simp only [lnSubstLoc, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
            exact lnSubst_ite12_same F _ _ _ _ c (huniq_w' _) (huniq_w _)
          · exact absurd rfl hne
      | varOcc rv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          obtain ⟨rfl, hpair⟩ := hr
          by_cases hc1 : c.val = 1
          · have hc0 : c.val ≠ 0 := by omega
            rcases hpair with ⟨hsu, rfl⟩ | ⟨hsu, rfl⟩
            · dsimp only [lnSubstLoc]
              simp only [hsu, hc0, hc1, ↓reduceIte]
              exact huniq_w (occVar I ju (nandPair pu).1)
            · have hsu0 : su.val ≠ 0 := by omega
              have hne_pair : (nandPair pu).1 ≠ (nandPair pu).2 := by fin_cases pu <;> decide
              dsimp only [lnSubstLoc]
              simp only [hsu0, hc0, hc1, ↓reduceIte]
              exact csp_pair11_ns F I hsubCSP ju hne_pair
          · by_cases hc0 : c.val = 0
            · have hc2 : c.val ≠ 2 := by omega
              rcases hfin2 su with rfl | rfl <;>
                (simp only [lnSubstLoc, Fin.val_zero, Fin.val_one, one_ne_zero, hc1, hc2, ↓reduceIte,
                    zero_mul];
                  exact pureNSDerives_zero axioms 4)
            · dsimp only [lnSubstLoc]; simp only [hc0, hc1, ↓reduceIte, mul_zero]
              exact pureNSDerives_zero axioms 4
      | pal cv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          by_cases hcc : c = cv
          · subst hcc
            have hc1 : c.val ≠ 1 := by omega
            have hc2 : c.val ≠ 2 := by omega
            rcases hfin2 su with rfl | rfl <;>
              (simp only [lnSubstLoc, Fin.val_zero, Fin.val_one, one_ne_zero, hc1, hc2, ↓reduceIte,
                  zero_mul];
                exact pureNSDerives_zero axioms 4)
          · dsimp only [lnSubstLoc]; simp only [hcc, ↓reduceIte, mul_zero]
            exact pureNSDerives_zero axioms 4
      | _ => simp [lnEdgeRaw] at hr
  | pal cu =>
      cases lv with
      | pal cv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          dsimp only [lnSubstLoc]
          split_ifs with h1 h2
          · exfalso; exact hr.2.2 (h1.symm.trans h2)
          · rw [mul_zero]; exact pureNSDerives_zero axioms 4
          · rw [zero_mul]; exact pureNSDerives_zero axioms 4
          · rw [zero_mul]; exact pureNSDerives_zero axioms 4
      | _ => simp [lnEdgeRaw] at hr
  | varEq ru iu =>
      cases lv with
      | varEq rv iv =>
          dsimp only [lnEdgeRaw] at hr
          cases hp : prevOcc I ju ru with
          | none => rw [hp] at hr; cases hr
          | some _ =>
              rw [hp] at hr; simp only [decide_eq_true_eq] at hr
              obtain ⟨rfl, rfl, hne⟩ := hr
              exact lnSubst_pair_prod F I hsubCSP (occVar I ju ru) _ _ (shift_mod_ne_of_ne (by omega) c hne)
      | varOcc rv =>
          dsimp only [lnEdgeRaw] at hr
          cases hp : prevOcc I ju ru with
          | none => rw [hp] at hr; cases hr
          | some s =>
              rw [hp] at hr; simp only [decide_eq_true_eq] at hr
              rcases hr with ⟨rfl, rfl⟩ | hsr
              · exact lnSubst_pair_prod F I hsubCSP (occVar I ju ru) _ c.val (shift_mod_ne_self (by omega) c iu)
              · obtain ⟨hs_lt, _, hw, _⟩ := prevOccAux_spec I _ _ s hp
                have hw_eq : occVar I jv rv = occVar I ju ru := by
                  subst hsr
                  have hf : occVarFlat I hs_lt = occVar I jv rv := by
                    dsimp only [occVarFlat]
                    have hd : (3 * jv.val + rv.val) / 3 = jv.val := by
                      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt rv.isLt, Nat.add_zero]
                    have hm : (3 * jv.val + rv.val) % 3 = rv.val := by
                      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rv.isLt]
                    congr 1 <;> exact Fin.ext (by assumption)
                  rw [← hf]; exact hw
                dsimp only [lnSubstLoc]; rw [hw_eq]
                exact lnSubst_pair_prod F I hsubCSP (occVar I ju ru) _ c.val (shift_mod_ne_self (by omega) c iu)
      | _ => simp [lnEdgeRaw] at hr
  | palEq cu iu =>
      cases lv with
      | palEq cv iv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          obtain ⟨_, rfl, rfl, hne⟩ := hr
          dsimp only [lnSubstLoc]
          split_ifs with h1 h2
          · exfalso; exact shift_mod_ne_of_ne (by omega) c hne (h1.trans h2.symm)
          · rw [mul_zero]; exact pureNSDerives_zero axioms 4
          · rw [zero_mul]; exact pureNSDerives_zero axioms 4
          · rw [zero_mul]; exact pureNSDerives_zero axioms 4
      | pal cv =>
          simp only [lnEdgeRaw, decide_eq_true_eq] at hr
          obtain ⟨_, rfl, _⟩ := hr
          dsimp only [lnSubstLoc]
          split_ifs with h1 h2
          · exfalso; subst h2; exact shift_mod_ne_self (by omega) c iu h1
          · rw [mul_zero]; exact pureNSDerives_zero axioms 4
          · rw [zero_mul]; exact pureNSDerives_zero axioms 4
          · rw [zero_mul]; exact pureNSDerives_zero axioms 4
      | _ => simp [lnEdgeRaw] at hr

private theorem lnSubst_axioms_ns_gen (F : Type) [Field F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) {k : Nat} (hk : 3 ≤ k)
    (axioms : List (MvPolynomial (Fin (N * 2)) F))
    (hsubCSP : ∀ g ∈ (cspToCNF I).map (clausePoly F), g ∈ axioms)
    (hboolCSP : ∀ i : Fin (N * 2),
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (N * 2)) F) ∈ axioms) :
    ∀ f ∈ kColorBoolPoly F (lnColorGraph I k) k,
      PureNSDerivesAtDeg F axioms 4 (MvPolynomial.bind₁ (lnSubst F I k) f) := by
  have hbool_ns : ∀ p : MvPolynomial (Fin (N * 2)) F,
      (p = 0 ∨ p = 1 ∨ ∃ i : Fin (N * 2), p = MvPolynomial.X i) →
      PureNSDerivesAtDeg F axioms 4 (p ^ 2 - p) := by
    rintro p (rfl | rfl | ⟨i, rfl⟩)
    · simpa using pureNSDerives_zero axioms 4
    · simpa using pureNSDerives_zero axioms 4
    · refine pureNSDerives_axiom (hboolCSP i) ?_
      have h1 : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (N * 2)) F) ≤ 2 := by
        refine le_trans (ln_polyDeg_sub _ _) (max_le ?_ (le_trans (polyDeg_X_le i) (by decide)))
        rw [sq]; exact ln_polyDeg_X_mul_X i i
      omega
  have hvar_bool : ∀ (j : Fin I.constraints.length) (loc : LNLocalVert k) (c : Fin k),
      lnSubstLoc F I k j loc c = 0 ∨ lnSubstLoc F I k j loc c = 1 ∨
        ∃ i : Fin (N * 2), lnSubstLoc F I k j loc c = MvPolynomial.X i := fun j loc c => by
    cases loc with
    | varOcc r => dsimp only [lnSubstLoc]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨_, rfl⟩)
    | tri r =>
        dsimp only [lnSubstLoc]; fin_cases r <;> dsimp only <;>
          split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨_, rfl⟩)
    | nand p s => dsimp only [lnSubstLoc]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨_, rfl⟩)
    | pal c₀ => dsimp only [lnSubstLoc]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | varEq r i => dsimp only [lnSubstLoc]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨_, rfl⟩)
    | palEq c₀ i => dsimp only [lnSubstLoc]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  intro f hf
  dsimp only [kColorBoolPoly] at hf
  rcases List.mem_append.mp hf with h123 | hedge
  · rcases List.mem_append.mp h123 with h12 | huniq
    · rcases List.mem_append.mp h12 with hbool | htot
      · rcases List.mem_map.mp hbool with ⟨idx, _, rfl⟩
        rw [map_sub, map_pow, MvPolynomial.bind₁_X_right]
        exact hbool_ns _ (hvar_bool _ _ _)
      · rcases List.mem_map.mp htot with ⟨u, _, rfl⟩
        rw [map_sub, map_sum, map_one]; simp_rw [MvPolynomial.bind₁_X_right]
        rw [← lnVert_lnDecodeVert u]
        generalize lnDecodeVert u = du
        rcases du with ⟨j, loc⟩
        simp_rw [lnSubst_colorVar_lnVert]
        exact lnSubst_totality_ns F I hk axioms hsubCSP j loc
    · rcases List.mem_flatMap.mp huniq with ⟨u, _, hu1⟩
      rcases List.mem_flatMap.mp hu1 with ⟨c₁, _, hu2⟩
      rcases List.mem_map.mp hu2 with ⟨c₂, hc₂, rfl⟩
      have hlt : c₁.val < c₂.val := of_decide_eq_true (List.mem_filter.mp hc₂).2
      rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
      rw [← lnVert_lnDecodeVert u]
      generalize lnDecodeVert u = du
      rcases du with ⟨j, loc⟩
      simp_rw [lnSubst_colorVar_lnVert]
      exact lnSubst_unique_ns F I hk axioms hsubCSP j loc c₁ c₂ hlt
  · rcases List.mem_flatMap.mp hedge with ⟨e, he, h1⟩
    rcases List.mem_map.mp h1 with ⟨c, _, rfl⟩
    have hadj : (lnColorGraph I k).adj e.1 e.2 = true := ((mem_orderedEdges_iff _ _ _).mp he).2
    rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
    dsimp only [lnColorGraph] at hadj
    rw [← lnVert_lnDecodeVert e.1, ← lnVert_lnDecodeVert e.2]
    simp_rw [lnSubst_colorVar_lnVert]
    rcases Bool.or_eq_true _ _ |>.mp hadj with h1 | h2
    · exact lnSubst_edge_raw_ns F I hk axioms hsubCSP _ _ c h1
    · rw [mul_comm (lnSubstLoc F I k (lnDecodeVert e.1).1 (lnDecodeVert e.1).2 c)]
      exact lnSubst_edge_raw_ns F I hk axioms hsubCSP _ _ c h2

private theorem lnSubst_axioms_ns (F : Type) [Field F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) {k : Nat} (hk : 3 ≤ k) :
    let axiomsCSP := (cspToCNF I).map (clausePoly F)
    let augCSP := axiomsCSP ++ (List.finRange (N * 2)).map fun i =>
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (N * 2)) F)
    ∀ f ∈ kColorBoolPoly F (lnColorGraph I k) k,
      PureNSDerivesAtDeg F augCSP 4 (MvPolynomial.bind₁ (lnSubst F I k) f) :=
  fun f hf => lnSubst_axioms_ns_gen F I hk _ (fun _ hg => List.mem_append_left _ hg)
    (fun i => List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)) f hf

private theorem purePC_augBool_to_pc (F : Type) [Field F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) :
    let aug := axioms ++ (List.finRange m).map fun i =>
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F)
    ∀ π : PurePCProof F aug, ∃ π' : PCProof F axioms, π'.deg = π.deg := by
  intro aug π
  let conv : PurePCStep F m → PCStep F m
    | .axiomStep j =>
        if hj : j < axioms.length then .axiomStep j
        else if hi : j - axioms.length < m then .boolStep ⟨j - axioms.length, hi⟩
        else .axiomStep j
    | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
    | .mulVar i v => .mulVar i v
  have hlines : ∀ (st : List (PurePCStep F m)) (acc : List (MvPolynomial (Fin m) F)),
      pcLinesAux axioms acc (st.map conv) = purePcLinesAux aug acc st := by
    intro st
    induction st with
    | nil => intro _; rfl
    | cons s ss ih =>
        intro acc
        simp only [List.map_cons, pcLinesAux, purePcLinesAux]
        have hev : pcEvalStep axioms acc (conv s) = purePcEvalStep aug acc s := by
          cases s with
          | axiomStep j =>
              dsimp only [conv]
              by_cases hj : j < axioms.length
              · simp only [hj, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hj]
              · simp only [hj, ↓reduceDIte]
                have hge : axioms.length ≤ j := Nat.le_of_not_lt hj
                by_cases hi : j - axioms.length < m
                · simp only [hi, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
                    List.getElem?_eq_getElem (by simp [hi]), Option.getD_some]
                  simp
                · simp only [hi, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none hge, List.getElem?_eq_none (by simp [aug]; omega)]
          | lincomb a i₁ b i₂ => rfl
          | mulVar i v => rfl
        rw [hev]; exact ih _
  refine ⟨⟨π.steps.map conv, by dsimp only [pcLines]; rw [hlines]; exact π.last_one⟩, ?_⟩
  dsimp only [PCProof.deg, PurePCProof.deg, pcLines, purePcLines]; rw [hlines]

private theorem pureNS_augBool_to_algNS (F : Type) [Field F] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) :
    let aug := axioms ++ (List.finRange m).map fun i =>
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F)
    ∀ π : PureNSRefutation F aug, ∃ π' : AlgNSRefutation F axioms, π'.deg ≤ π.deg := by
  intro aug π
  have hsp : aug.length = axioms.length + m := by
    dsimp only [aug]; rw [List.length_append, List.length_map, List.length_finRange]
  let axP : List (MvPolynomial (Fin m) F) :=
    (List.finRange axioms.length).map fun j => π.axPolys[j.val]'(by rw [π.axLen, hsp]; omega)
  let bP : Fin m → MvPolynomial (Fin m) F := fun i =>
    π.axPolys[axioms.length + i.val]'(by rw [π.axLen, hsp]; omega)
  have hax_len : axP.length = axioms.length := by
    dsimp only [axP]; rw [List.length_map, List.length_finRange]
  have hgetA_l : ∀ (idx : Nat) (h1 : idx < aug.length) (h2 : idx < axioms.length),
      aug[idx]'h1 = axioms[idx]'h2 := fun idx h1 h2 => by
    dsimp only [aug]; exact List.getElem_append_left h2
  have hgetA_r : ∀ (idx : Nat) (h1 : idx < aug.length) (h2 : axioms.length ≤ idx)
      (h3 : idx - axioms.length < m),
      aug[idx]'h1 = MvPolynomial.X (⟨idx - axioms.length, h3⟩ : Fin m) ^ 2 -
        MvPolynomial.X ⟨idx - axioms.length, h3⟩ := fun idx h1 h2 h3 => by
    have h_app : aug[idx]'h1 =
        (List.map (fun i : Fin m => (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F))
          (List.finRange m)).get ⟨idx - axioms.length, by
            simp only [List.length_map, List.length_finRange]; exact h3⟩ := by
      rw [List.get_eq_getElem]; dsimp only [aug]; exact List.getElem_append_right h2
    rw [h_app, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]; rfl
  have hsum : (∑ j : Fin axioms.length, (axP[j.val]'(by rw [hax_len]; exact j.isLt)) * axioms[j.val]) +
      (∑ i : Fin m, bP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
    have hcast : (∑ j : Fin aug.length, (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * aug[j.val]) =
        ∑ j : Fin (axioms.length + m),
          (π.axPolys[j.val]'(by rw [π.axLen, hsp]; exact j.isLt)) *
            (aug[j.val]'(by rw [hsp]; exact j.isLt)) :=
      Finset.sum_equiv (finCongr hsp) (fun _ => by simp) (fun _ _ => rfl)
    have hadd := π.sum_eq_one
    rw [hcast, Fin.sum_univ_add] at hadd
    have hL : (∑ j : Fin axioms.length,
        (π.axPolys[(Fin.castAdd m j).val]'(by rw [π.axLen, hsp]; exact (Fin.castAdd m j).isLt)) *
          (aug[(Fin.castAdd m j).val]'(by rw [hsp]; exact (Fin.castAdd m j).isLt))) =
        ∑ j : Fin axioms.length, (axP[j.val]'(by rw [hax_len]; exact j.isLt)) * axioms[j.val] :=
      Finset.sum_congr rfl fun j _ => by
        change π.axPolys[j.val]'_ * aug[j.val]'_ = _
        rw [hgetA_l j.val _ j.isLt]
        have hax_eq : axP[j.val]'(by rw [hax_len]; exact j.isLt) =
            π.axPolys[j.val]'(by rw [π.axLen, hsp]; omega) := by
          dsimp only [axP]; rw [List.getElem_map, List.getElem_finRange]; rfl
        rw [hax_eq]
    have hR : (∑ i : Fin m,
        (π.axPolys[(Fin.natAdd axioms.length i).val]'(by
          rw [π.axLen, hsp]; exact (Fin.natAdd axioms.length i).isLt)) *
          (aug[(Fin.natAdd axioms.length i).val]'(by
            rw [hsp]; exact (Fin.natAdd axioms.length i).isLt))) =
        ∑ i : Fin m, bP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) :=
      Finset.sum_congr rfl fun i _ => by
        have hsub : axioms.length + i.val - axioms.length = i.val := Nat.add_sub_cancel_left _ _
        change π.axPolys[axioms.length + i.val]'_ * aug[axioms.length + i.val]'_ = _
        rw [hgetA_r (axioms.length + i.val) _ (Nat.le_add_right _ _) (by omega)]
        have hi_eq : (⟨axioms.length + i.val - axioms.length, by omega⟩ : Fin m) = i := Fin.ext hsub
        rw [hi_eq]
    rw [← hL, ← hR]; exact hadd
  refine ⟨⟨axP, hax_len, bP, hsum⟩, ?_⟩
  dsimp only [AlgNSRefutation.deg, PureNSRefutation.deg]
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · let jA : Fin aug.length := ⟨j.val, by rw [hsp]; omega⟩
    have h1 : axP[j.val]'(by rw [hax_len]; exact j.isLt) =
        π.axPolys[jA.val]'(by rw [π.axLen]; exact jA.isLt) := by
      dsimp only [axP, jA]; rw [List.getElem_map, List.getElem_finRange]; rfl
    have h2 : axioms[j.val] = aug[jA.val] := (hgetA_l j.val jA.isLt j.isLt).symm
    rw [h1, h2]
    exact Finset.le_sup (f := fun r : Fin aug.length =>
      let p := π.axPolys[r.val]'(by rw [π.axLen]; exact r.isLt)
      if p = 0 ∨ aug[r.val] = 0 then 0 else polyDeg p + polyDeg aug[r.val])
      (Finset.mem_univ jA)
  · split_ifs with hb0
    · exact Nat.zero_le _
    · let jB : Fin aug.length := ⟨axioms.length + i.val, by rw [hsp]; omega⟩
      have h1 : bP i = π.axPolys[jB.val]'(by rw [π.axLen]; exact jB.isLt) := rfl
      have h2 : aug[jB.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i := by
        have hr := hgetA_r (axioms.length + i.val) jB.isLt (Nat.le_add_right _ _) (by omega)
        have hi_eq : (⟨axioms.length + i.val - axioms.length, by omega⟩ : Fin m) = i :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [hi_eq] at hr; exact hr
      have h1c : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin m) F).coeff (Finsupp.single i 2) = 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp
      have h2c : (MvPolynomial.X i : MvPolynomial (Fin m) F).coeff (Finsupp.single i 2) = 0 := by
        rw [MvPolynomial.coeff_X]
        have hne_s : Finsupp.single i 1 ≠ Finsupp.single i 2 := fun h => by
          have := congrArg (fun f : Fin m →₀ Nat => f i) h; simp at this
        simp only [hne_s, ↓reduceIte]
      have hcoeff_b : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F).coeff
          (Finsupp.single i 2) = 1 := by simp [h1c, h2c]
      have hnz_b : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F) ≠ 0 :=
        fun hz => by rw [hz] at hcoeff_b; simp at hcoeff_b
      have hdeg_b : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F) = 2 := by
        apply le_antisymm
        · refine le_trans (ln_polyDeg_sub _ _) (max_le ?_ (le_trans (polyDeg_X_le i) (by decide)))
          rw [sq]; exact ln_polyDeg_X_mul_X i i
        · have hmem : Finsupp.single i 2 ∈
              (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F).support := by
            rw [MvPolynomial.mem_support_iff, hcoeff_b]; exact one_ne_zero
          simpa [polyDeg, MvPolynomial.totalDegree] using
            Finset.le_sup (f := fun ν : Fin m →₀ Nat => ν.sum fun _ e => e) hmem
      have hsup := Finset.le_sup (f := fun r : Fin aug.length =>
        let p := π.axPolys[r.val]'(by rw [π.axLen]; exact r.isLt)
        if p = 0 ∨ aug[r.val] = 0 then 0 else polyDeg p + polyDeg aug[r.val])
        (Finset.mem_univ jB)
      rw [← h1, h2] at hsup
      simp only [hb0, hnz_b, or_self, ↓reduceIte, hdeg_b] at hsup
      exact hsup

/-- **Lauria–Nordström Constant-Degree Algebraic Pullback (`pc_kColor_to_baseCSP_degree_preserve`):**
Over **every** field `[Field F]`, for every `1-in-3 SAT` instance `I` and every `3 ≤ k`,
let `G := lnColorGraph I k`:
1. Every `PCProof F (kColorBoolPoly F G k)` pulls back to a `PCProof F ((cspToCNF I).map (clausePoly F))`
   of degree `≤ max 4 (π.deg + 1)`.
2. Every `AlgNSRefutation F (kColorBoolPoly F G k)` pulls back to an
   `AlgNSRefutation F ((cspToCNF I).map (clausePoly F))` of degree `≤ π.deg + 4`.
3. Every `PCProof F ((kColorFuncCNF G k).map (clausePoly F))` and every
   `PCProof F ((kColorCNF G k).map (clausePoly F))` pulls back to a
   `PCProof F ((cspToCNF I).map (clausePoly F))` of degree `≤ max 4 (max (max 2 k) (π.deg + 1) + 1)`.
4. Every `PCRProof F (kColorCNF G k)` and every `PCRProof F (kColorFuncCNF G k)` pulls back to a
   `PCProof F ((cspToCNF I).map (clausePoly F))` of degree `≤ max 4 (max (max 2 k) (π.deg + 1) + 1)`.
5. Every `AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F))` pulls back to an
   `AlgNSRefutation F ((cspToCNF I).map (clausePoly F))` of degree `≤ π.deg + max 2 k + 4`.
6. For any primitive `k`-th root of unity `ω : F` (`IsPrimKthRoot ω k`), every
   `PurePCProof F (kColorRootPoly F G k ω)` pulls back to a
   `PCProof F ((cspToCNF I).map (clausePoly F))` of degree `≤ max 4 (max (max 2 k) (π.deg + 1) + 1)`,
   and every `PureNSRefutation F (kColorRootPoly F G k ω)` pulls back to an
   `AlgNSRefutation F ((cspToCNF I).map (clausePoly F))` of degree `≤ π.deg + max 2 k + 4`. -/
theorem pc_kColor_to_baseCSP_degree_preserve (F : Type) [Field F] {N : Nat}
    (I : CSPInstance oneInThreeTemplate N) {k : Nat} (hk : 3 ≤ k) :
    let G := lnColorGraph I k
    let cspAx := (cspToCNF I).map (clausePoly F)
    (∀ π : PCProof F (kColorBoolPoly F G k),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (π.deg + 1)) ∧
    (∀ π : AlgNSRefutation F (kColorBoolPoly F G k),
      ∃ π' : AlgNSRefutation F cspAx, π'.deg ≤ π.deg + 4) ∧
    (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (max (max 2 k) (π.deg + 1) + 1)) ∧
    (∀ π : PCProof F ((kColorCNF G k).map (clausePoly F)),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (max (max 2 k) (π.deg + 1) + 1)) ∧
    (∀ π : PCRProof F (kColorCNF G k),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (max (max 2 k) (π.deg + 1) + 1)) ∧
    (∀ π : PCRProof F (kColorFuncCNF G k),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (max (max 2 k) (π.deg + 1) + 1)) ∧
    (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)),
      ∃ π' : AlgNSRefutation F cspAx, π'.deg ≤ π.deg + max 2 k + 4) ∧
    (∀ {ω : F}, IsPrimKthRoot ω k →
      (∀ π : PurePCProof F (kColorRootPoly F G k ω),
        ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (max (max 2 k) (π.deg + 1) + 1)) ∧
      (∀ π : PureNSRefutation F (kColorRootPoly F G k ω),
        ∃ π' : AlgNSRefutation F cspAx, π'.deg ≤ π.deg + max 2 k + 4)) := by
  intro G cspAx
  let boolAx := kColorBoolPoly F G k
  have hB_bool : ∀ i : Fin (lnNumVerts I.constraints.length k * k),
      ∃ j : Fin boolAx.length,
        boolAx[j.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i :=
    fun i => kColorBoolPoly_has_bool_axioms F G k i
  have hpcB : ∀ π : PCProof F (kColorBoolPoly F G k),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (π.deg + 1) := fun π => by
    let res1 := pc_to_purePC_of_bool_mem hB_bool π
    rcases purePC_subst_deg (D := 1) (D_ax := 4) (lnSubst F I k)
      (polyDeg_lnSubst_le_one F I k)
      (fun f hf => pureNSDerives_to_purePC (lnSubst_axioms_ns F I hk f hf)) res1.1 with ⟨pi2, h2⟩
    rcases purePC_augBool_to_pc F cspAx pi2 with ⟨pi3, h3⟩
    exact ⟨pi3, by rw [h3]; rw [res1.2.1] at h2; omega⟩
  have hnsB : ∀ π : AlgNSRefutation F (kColorBoolPoly F G k),
      ∃ π' : AlgNSRefutation F cspAx, π'.deg ≤ π.deg + 4 := fun π => by
    rcases algNS_to_pureNS_of_bool_mem hB_bool π with ⟨pi1, h1⟩
    rcases pureNS_subst_deg (D := 1) (D_ax := 4) (lnSubst F I k)
      (polyDeg_lnSubst_le_one F I k) (lnSubst_axioms_ns F I hk) pi1 with ⟨pi2, h2⟩
    rcases pureNS_augBool_to_algNS F cspAx pi2 with ⟨pi3, h3⟩
    exact ⟨pi3, by omega⟩
  have heqF := kColorBoolPoly_pc_equiv_kColorFuncCNF F G k
  have hpcF : ∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (max (max 2 k) (π.deg + 1) + 1) := fun π => by
    rcases heqF.1 π with ⟨piB, hB⟩
    rcases hpcB piB with ⟨piC, hC⟩
    exact ⟨piC, by omega⟩
  have hpcCNF : ∀ π : PCProof F ((kColorCNF G k).map (clausePoly F)),
      ∃ π' : PCProof F cspAx, π'.deg ≤ max 4 (max (max 2 k) (π.deg + 1) + 1) := fun π => by
    let res := kColorCNF_pc_to_kColorFuncCNF F G k π
    rcases hpcF res.1 with ⟨piC, hC⟩
    exact ⟨piC, by rw [res.2.1] at hC; exact hC⟩
  refine ⟨hpcB, hnsB, hpcF, hpcCNF, ?_, ?_, ?_, ?_⟩
  · intro π
    obtain ⟨piPC, hdeg, _⟩ := pcr_to_pc
      (fun _ : Fin (lnNumVerts I.constraints.length k * k) => (0 : Fin 1)) π
    rcases hpcCNF piPC with ⟨piC, hC⟩
    exact ⟨piC, by omega⟩
  · intro π
    obtain ⟨piPC, hdeg, _⟩ := pcr_to_pc
      (fun _ : Fin (lnNumVerts I.constraints.length k * k) => (0 : Fin 1)) π
    rcases hpcF piPC with ⟨piC, hC⟩
    exact ⟨piC, by omega⟩
  · intro π
    rcases heqF.2.2.1 π with ⟨piB, hB⟩
    rcases hnsB piB with ⟨piC, hC⟩
    exact ⟨piC, by omega⟩
  · intro ω hω
    have heqR := kColorBool_pc_equiv_kColorRoot G hω
    refine ⟨fun π => ?_, fun π => ?_⟩
    · rcases heqR.1 π with ⟨piB, hB⟩
      rcases hpcB piB with ⟨piC, hC⟩
      exact ⟨piC, by omega⟩
    · rcases heqR.2.1 π with ⟨piB, hB⟩
      rcases hnsB piB with ⟨piC, hC⟩
      exact ⟨piC, by omega⟩

end AlgebraicPullback

end PNP.LN17KColoringReductionFromXORCSP

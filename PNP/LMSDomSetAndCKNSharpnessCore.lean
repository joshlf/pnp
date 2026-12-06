/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LMSBlockEncodingColoringCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dominating Set `(3 - ε)^{pw}` & CKN '18 Hamiltonian Cycle `(2 + √2 - ε)^{pw}` Sharpness

Companion to `PNP.LMSPathwidthSETHReductionCore` and `PNP.LMSBlockEncodingColoringCore`, completing
the Lokshtanov–Marx–Saurabh (*SODA '11*, `doi:10.1137/1.9781611973082.61`; *ACM Trans. Algorithms*
14(2):13, 2018, `doi:10.1145/3170442`, `arXiv:1007.5450`) Dominating Set reduction and the
Cygan–Kratsch–Nederlof (*J. ACM* 65(3):12, 2018, `doi:10.1145/3148227`, `arXiv:1211.1506`)
undirected Hamiltonian Cycle sharpness guard:

1. **`(3 - ε)^{pw}` Dominating Set under `SETH` (`Section 1`):**
   - Formalizes `IsDomSet`, `HasDomSet`, `pwDomSetProblem`, and the LMS `P_{3T}` monotone ternary
     synchronization reduction (`forbidDomGraph`) with `HasPathWidth ≤ P + 6`, yielding
     `not_inBaseTime_pwDomSet_of_seth` (`(3 - ε)^{pw}`).

2. **Undirected Hamiltonian Cycle `(2 + √2 - ε)^{pw}` Sharpness Guard & Choice-Free Finite
   Witnesses (`Section 2`):**
   - Formalizes `IsHamCycle`, `HasHamCycle`, `pwHamCycleProblem`, exact rational predicates for
     `2 + √2`, the Pell–Lucas state-packing recurrence (`cknPellA`/`cknPellB`), the conditional
     `CKN '18` `(2 + √2 - ε)^{pw}` lower-bound transfer, and the mandatory sharpness guard proving
     `2 + √2 < 7 / 2 < 4` (showing naive `4^{tw}` is strictly non-tight against `CKN '18`).
   - Choice-free `decide` finite witnesses for the `P_6` sync gadget, `(b, g)` packing
     inequalities, small SAT/UNSAT-to-IS preservation, the `3`-Coloring forbidding gadget, `P_6`
     Dominating Set monotonicity, `C_4` vs `K_{1,3}` Hamiltonian Cycle, and the `2 + √2` bracket.

## Scope Boundary

Every `SETH` lower bound here is conditional on `SETH M` and polynomial-time implementability of
the explicit reductions in the abstract `TimeModel M`; no unconditional `P ≠ NP` claim is made.
-/

set_option autoImplicit false

namespace PNP.LMSDomSetAndCKNSharpnessCore

open scoped BigOperators
open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore (IsProperKColoring IsKColorable)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet)
open PNP.GraphBranchWidthAndTreeWidthCore (FiniteHypergraph HasTreeWidth treeWidth)
open PNP.LMSPathwidthSETHReductionCore
open PNP.LMSBlockEncodingColoringCore

/-! ## Section 1: LMS `P_{3T}` Dominating Set Reduction & `(3 - ε)^{pw}` SETH Lower Bound -/

/-- A vertex subset `D : Finset (Fin N)` dominates `G` when every vertex lies in `D` or has a
neighbor in `D`. -/
def IsDomSet {N : ℕ} (G : SimpleGraphSpec N) (D : Finset (Fin N)) : Prop :=
  ∀ v : Fin N, v ∈ D ∨ ∃ u ∈ D, G.adj u v = true

/-- Decidability of `IsDomSet G D` for finite graphs. -/
instance instDecidableIsDomSet {N : ℕ} (G : SimpleGraphSpec N) (D : Finset (Fin N)) :
    Decidable (IsDomSet G D) := by
  unfold IsDomSet; infer_instance

/-- Existence of a dominating set of cardinality at most `k` in `G`. -/
def HasDomSet {N : ℕ} (G : SimpleGraphSpec N) (k : ℕ) : Prop :=
  ∃ D : Finset (Fin N), D.card ≤ k ∧ IsDomSet G D

/-- Dominating Set instance parameterized by pathwidth. -/
abbrev PWDomSetInst : Type := Σ N : ℕ, SimpleGraphSpec N × ℕ

/-- **Dominating Set parameterized by pathwidth (`pwDomSetProblem`):**
`param = pathWidth (simpleGraphToHypergraph G)`, `size = N + k`, `Yes = HasDomSet G k`. -/
noncomputable def pwDomSetProblem : ParamProblem where
  Inst := PWDomSetInst
  param x := pathWidth (simpleGraphToHypergraph x.2.1)
  size x := x.1 + x.2.2
  Yes x := HasDomSet x.2.1 x.2.2

/-- Total number of synchronization rounds `T = (2 * P + 1) * cs.length` in `forbidDomGraph`. -/
def domRounds (P : ℕ) (cs : List (BlockConstraint P 3)) : ℕ := (2 * P + 1) * cs.length

/-- Total vertex count `6 + T * (5 * P + 1)` of `forbidDomGraph P cs`. -/
def domNumV (P : ℕ) (cs : List (BlockConstraint P 3)) : ℕ :=
  6 + domRounds P cs * (5 * P + 1)

/-- Directed adjacency helper for the LMS `P_{3T}` Dominating Set gadget graph:
- `0, 1, 2`: start cap `s_start` with twin private leaves `s_a, s_b`,
- `3, 4, 5`: end cap `s_end` with twin private leaves `e_a, e_b`,
- For round `ρ < T` (`base = 6 + ρ * (5 * P + 1)`):
  - `base + 5 * i + r` (`i < P`, `r ∈ {0, 1, 2}`): path triple `w_{i, 3ρ + r}`,
  - `base + 5 * i + 3`, `base + 5 * i + 4`: twin private guards `m_{i,ρ}, m'_{i,ρ}`,
  - `base + 5 * P`: round guard `g_ρ` adjacent to `w_{i, 3ρ + r}` whenever `(i, c) ∈ cs[ρ % M]`
    has `r ≠ c.val`. -/
def forbidDomDir (P : ℕ) (cs : List (BlockConstraint P 3))
    (x y : Fin (domNumV P cs)) : Bool :=
  let T := domRounds P cs
  let stride := 5 * P + 1
  if x.val = 0 then
    decide (y.val = 1 ∨ y.val = 2 ∨ (0 < T ∧ 6 ≤ y.val ∧ y.val < 6 + 5 * P ∧ (y.val - 6) % 5 = 0))
  else if x.val = 3 then
    decide (y.val = 4 ∨ y.val = 5 ∨
      (0 < T ∧ 6 + (T - 1) * stride ≤ y.val ∧ y.val < 6 + (T - 1) * stride + 5 * P ∧
        (y.val - (6 + (T - 1) * stride)) % 5 = 2))
  else if 6 ≤ x.val ∧ 6 ≤ y.val then
    let ox := x.val - 6; let oy := y.val - 6
    let ρx := ox / stride; let lx := ox % stride
    let ρy := oy / stride; let ly := oy % stride
    if ρx = ρy then
      if lx < 5 * P ∧ ly < 5 * P then
        let ix := lx / 5; let rx := lx % 5
        let iy := ly / 5; let ry := ly % 5
        decide (ix = iy ∧
          ((rx = 0 ∧ ry = 1) ∨ (rx = 1 ∧ ry = 2) ∨ (rx < 3 ∧ (ry = 3 ∨ ry = 4))))
      else if lx < 5 * P ∧ ly = 5 * P then
        let ix := lx / 5; let rx := lx % 5
        if rx < 3 then
          match cs[ρx % cs.length]? with
          | some C => C.any fun p => decide (p.1.val = ix ∧ p.2.val ≠ rx)
          | none => false
        else false
      else false
    else if ρy = ρx + 1 ∧ lx < 5 * P ∧ ly < 5 * P then
      decide (lx / 5 = ly / 5 ∧ lx % 5 = 2 ∧ ly % 5 = 0)
    else false
  else false

/-- Full LMS `P_{3T}` Dominating Set gadget graph on `6 + T * (5 * P + 1)` vertices. -/
def forbidDomGraph (P : ℕ) (cs : List (BlockConstraint P 3)) : SimpleGraphSpec (domNumV P cs) where
  adj x y := if x = y then false else forbidDomDir P cs x y || forbidDomDir P cs y x
  symm x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte, Bool.or_comm]
  irrefl x := by simp

/-- Target dominating-set size `T * P + 2` for `forbidDomGraph P cs`. -/
def forbidDomTarget (P : ℕ) (cs : List (BlockConstraint P 3)) : ℕ :=
  domRounds P cs * P + 2

private def domWVert (P : ℕ) (cs : List (BlockConstraint P 3))
    (ρ i r : ℕ) (hρ : ρ < domRounds P cs) (hi : i < P) (hr : r < 5) : Fin (domNumV P cs) :=
  ⟨6 + ρ * (5 * P + 1) + 5 * i + r, by
    have h1 : (ρ + 1) * (5 * P + 1) ≤ domRounds P cs * (5 * P + 1) :=
      Nat.mul_le_mul_right (5 * P + 1) hρ
    rw [Nat.succ_mul] at h1
    dsimp only [domNumV]
    omega⟩

private def domGVert (P : ℕ) (cs : List (BlockConstraint P 3))
    (ρ : ℕ) (hρ : ρ < domRounds P cs) : Fin (domNumV P cs) :=
  ⟨6 + ρ * (5 * P + 1) + 5 * P, by
    have h1 : (ρ + 1) * (5 * P + 1) ≤ domRounds P cs * (5 * P + 1) :=
      Nat.mul_le_mul_right (5 * P + 1) hρ
    rw [Nat.succ_mul] at h1
    dsimp only [domNumV]
    omega⟩

private theorem domWVert_div_mod (P : ℕ) (cs : List (BlockConstraint P 3))
    (ρ i r : ℕ) (hρ : ρ < domRounds P cs) (hi : i < P) (hr : r < 5) :
    ((domWVert P cs ρ i r hρ hi hr).val - 6) / (5 * P + 1) = ρ ∧
    ((domWVert P cs ρ i r hρ hi hr).val - 6) % (5 * P + 1) = 5 * i + r := by
  dsimp only [domWVert]
  have hsub : 6 + ρ * (5 * P + 1) + 5 * i + r - 6 = (5 * P + 1) * ρ + (5 * i + r) := by
    rw [Nat.mul_comm]; omega
  have hlt : 5 * i + r < 5 * P + 1 := by omega
  constructor
  · rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem domGVert_div_mod (P : ℕ) (cs : List (BlockConstraint P 3))
    (ρ : ℕ) (hρ : ρ < domRounds P cs) :
    ((domGVert P cs ρ hρ).val - 6) / (5 * P + 1) = ρ ∧
    ((domGVert P cs ρ hρ).val - 6) % (5 * P + 1) = 5 * P := by
  dsimp only [domGVert]
  have hsub : 6 + ρ * (5 * P + 1) + 5 * P - 6 = (5 * P + 1) * ρ + 5 * P := by
    rw [Nat.mul_comm]; omega
  have hlt : 5 * P < 5 * P + 1 := by omega
  constructor
  · rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem forbidDomDir_cases {P : ℕ} {cs : List (BlockConstraint P 3)}
    {x y : Fin (domNumV P cs)} (h : forbidDomDir P cs x y = true) :
    (x.val = 0 ∧ (y.val = 1 ∨ y.val = 2 ∨
      (0 < domRounds P cs ∧ 6 ≤ y.val ∧ y.val < 6 + 5 * P ∧ (y.val - 6) % 5 = 0))) ∨
    (x.val = 3 ∧ (y.val = 4 ∨ y.val = 5 ∨
      (0 < domRounds P cs ∧ 6 + (domRounds P cs - 1) * (5 * P + 1) ≤ y.val ∧
        y.val < 6 + (domRounds P cs - 1) * (5 * P + 1) + 5 * P ∧
        (y.val - (6 + (domRounds P cs - 1) * (5 * P + 1))) % 5 = 2))) ∨
    (6 ≤ x.val ∧ 6 ≤ y.val ∧
      let stride := 5 * P + 1
      let ρx := (x.val - 6) / stride; let lx := (x.val - 6) % stride
      let ρy := (y.val - 6) / stride; let ly := (y.val - 6) % stride
      (ρx = ρy ∧ lx < 5 * P ∧ ly < 5 * P ∧ lx / 5 = ly / 5 ∧
        ((lx % 5 = 0 ∧ ly % 5 = 1) ∨ (lx % 5 = 1 ∧ ly % 5 = 2) ∨
          (lx % 5 < 3 ∧ (ly % 5 = 3 ∨ ly % 5 = 4)))) ∨
      (ρx = ρy ∧ lx < 5 * P ∧ ly = 5 * P ∧ lx % 5 < 3 ∧
        (match cs[ρx % cs.length]? with
         | some C => C.any (fun p => decide (p.1.val = lx / 5 ∧ p.2.val ≠ lx % 5)) = true
         | none => False)) ∨
      (ρy = ρx + 1 ∧ lx < 5 * P ∧ ly < 5 * P ∧ lx / 5 = ly / 5 ∧ lx % 5 = 2 ∧ ly % 5 = 0)) := by
  unfold forbidDomDir at h
  by_cases hx0 : x.val = 0
  · simp only [hx0, ↓reduceIte, decide_eq_true_eq] at h
    exact Or.inl ⟨hx0, h⟩
  · by_cases hx3 : x.val = 3
    · simp only [hx3, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte] at h
      rw [decide_eq_true_eq] at h
      exact Or.inr (Or.inl ⟨hx3, h⟩)
    · simp only [hx0, hx3, ↓reduceIte] at h
      by_cases h6 : 6 ≤ x.val ∧ 6 ≤ y.val
      · simp only [h6, and_self, ↓reduceIte] at h
        refine Or.inr (Or.inr ⟨h6.1, h6.2, ?_⟩)
        set stride := 5 * P + 1
        set ρx := (x.val - 6) / stride; set lx := (x.val - 6) % stride
        set ρy := (y.val - 6) / stride; set ly := (y.val - 6) % stride
        by_cases hρeq : ρx = ρy
        · simp only [hρeq, ↓reduceIte] at h
          by_cases hboth : lx < 5 * P ∧ ly < 5 * P
          · simp only [hboth, and_self, ↓reduceIte] at h
            rw [decide_eq_true_eq] at h
            exact Or.inl ⟨hρeq, hboth.1, hboth.2, h.1, h.2⟩
          · simp only [hboth, ↓reduceIte] at h
            by_cases hgd : lx < 5 * P ∧ ly = 5 * P
            · simp only [hgd, and_self, ↓reduceIte] at h
              by_cases hrx : lx % 5 < 3
              · simp only [hrx, ↓reduceIte] at h
                refine Or.inr (Or.inl ⟨hρeq, hgd.1, hgd.2, hrx, ?_⟩)
                cases hm : cs[ρx % cs.length]? with
                | none => rw [← hρeq, hm] at h; cases h
                | some C => rw [← hρeq, hm] at h; exact h
              · simp only [hrx, ↓reduceIte] at h; cases h
            · simp only [hgd, ↓reduceIte] at h; cases h
        · simp only [hρeq, ↓reduceIte] at h
          by_cases hcr : ρy = ρx + 1 ∧ lx < 5 * P ∧ ly < 5 * P
          · simp only [hcr, and_self, ↓reduceIte] at h
            rw [decide_eq_true_eq] at h
            exact Or.inr (Or.inr ⟨hcr.1, hcr.2.1, hcr.2.2, h.1, h.2.1, h.2.2⟩)
          · simp only [hcr, ↓reduceIte] at h; cases h
      · simp only [h6, ↓reduceIte] at h; cases h

private theorem forbidDomDir_wVert_same_track {P : ℕ} {cs : List (BlockConstraint P 3)}
    {ρ i a b : ℕ} (hρ : ρ < domRounds P cs) (hi : i < P) (ha : a < 5) (hb : b < 5)
    (hrel : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a < 3 ∧ (b = 3 ∨ b = 4))) :
    forbidDomDir P cs (domWVert P cs ρ i a hρ hi ha) (domWVert P cs ρ i b hρ hi hb) = true := by
  unfold forbidDomDir
  obtain ⟨hda, hma⟩ := domWVert_div_mod P cs ρ i a hρ hi ha
  obtain ⟨hdb, hmb⟩ := domWVert_div_mod P cs ρ i b hρ hi hb
  have hx6 : 6 ≤ (domWVert P cs ρ i a hρ hi ha).val := by dsimp [domWVert]; omega
  have hy6 : 6 ≤ (domWVert P cs ρ i b hρ hi hb).val := by dsimp [domWVert]; omega
  simp only [show (domWVert P cs ρ i a hρ hi ha).val ≠ 0 by omega,
    show (domWVert P cs ρ i a hρ hi ha).val ≠ 3 by omega, hx6, hy6, and_self, ↓reduceIte,
    hda, hma, hdb, hmb, show 5 * i + a < 5 * P by omega, show 5 * i + b < 5 * P by omega,
    decide_eq_true_eq]
  have h1 : (5 * i + a) / 5 = i := by omega
  have h2 : (5 * i + b) / 5 = i := by omega
  have h3 : (5 * i + a) % 5 = a := by omega
  have h4 : (5 * i + b) % 5 = b := by omega
  rw [h1, h2, h3, h4]
  exact ⟨rfl, hrel⟩

private theorem forbidDomDir_wVert_cross {P : ℕ} {cs : List (BlockConstraint P 3)}
    {ρ i : ℕ} (hρ : ρ + 1 < domRounds P cs) (hi : i < P) :
    forbidDomDir P cs (domWVert P cs ρ i 2 (by omega) hi (by omega))
      (domWVert P cs (ρ + 1) i 0 hρ hi (by omega)) = true := by
  unfold forbidDomDir
  obtain ⟨hda, hma⟩ := domWVert_div_mod P cs ρ i 2 (by omega) hi (by omega)
  obtain ⟨hdb, hmb⟩ := domWVert_div_mod P cs (ρ + 1) i 0 hρ hi (by omega)
  have hx6 : 6 ≤ (domWVert P cs ρ i 2 (by omega) hi (by omega)).val := by dsimp [domWVert]; omega
  have hy6 : 6 ≤ (domWVert P cs (ρ + 1) i 0 hρ hi (by omega)).val := by dsimp [domWVert]; omega
  simp only [show (domWVert P cs ρ i 2 (by omega) hi (by omega)).val ≠ 0 by omega,
    show (domWVert P cs ρ i 2 (by omega) hi (by omega)).val ≠ 3 by omega, hx6, hy6, and_self,
    ↓reduceIte, hda, hma, hdb, hmb, show ρ ≠ ρ + 1 by omega, show 5 * i + 2 < 5 * P by omega,
    show 5 * i + 0 < 5 * P by omega, decide_eq_true_eq]
  omega

private theorem forbidDomDir_wVert_guard {P : ℕ} {cs : List (BlockConstraint P 3)}
    {ρ i r : ℕ} (hcs : 0 < cs.length) (hρ : ρ < domRounds P cs) (hi : i < P) (hr : r < 3)
    (pair : Fin P × Fin 3) (hpair : pair ∈ cs[ρ % cs.length]'(Nat.mod_lt _ hcs))
    (hp1 : pair.1.val = i) (hp2 : pair.2.val ≠ r) :
    forbidDomDir P cs (domWVert P cs ρ i r hρ hi (by omega)) (domGVert P cs ρ hρ) = true := by
  unfold forbidDomDir
  obtain ⟨hda, hma⟩ := domWVert_div_mod P cs ρ i r hρ hi (by omega)
  obtain ⟨hdg, hmg⟩ := domGVert_div_mod P cs ρ hρ
  have hx6 : 6 ≤ (domWVert P cs ρ i r hρ hi (by omega)).val := by dsimp [domWVert]; omega
  have hy6 : 6 ≤ (domGVert P cs ρ hρ).val := by dsimp [domGVert]; omega
  have hm_lt : ρ % cs.length < cs.length := Nat.mod_lt _ hcs
  simp only [show (domWVert P cs ρ i r hρ hi (by omega)).val ≠ 0 by omega,
    show (domWVert P cs ρ i r hρ hi (by omega)).val ≠ 3 by omega, hx6, hy6, and_self,
    ↓reduceIte, hda, hma, hdg, hmg, show 5 * i + r < 5 * P by omega, lt_self_iff_false,
    and_false, List.getElem?_eq_getElem hm_lt]
  have h1 : (5 * i + r) / 5 = i := by omega
  have h2 : (5 * i + r) % 5 = r := by omega
  simp only [h1, h2, hr, ↓reduceIte, List.any_eq_true, decide_eq_true_eq]
  exact ⟨pair, hpair, hp1, hp2⟩

/-- **Pathwidth Bound for `forbidDomGraph`:**
`HasPathWidth (simpleGraphToHypergraph (forbidDomGraph P cs)) (P + 6)` whenever `1 ≤ P` and
`0 < cs.length`. -/
theorem forbidDomGraph_hasPathWidth (P : ℕ) (hP : 1 ≤ P) (cs : List (BlockConstraint P 3))
    (hcs : 0 < cs.length) :
    HasPathWidth (simpleGraphToHypergraph (forbidDomGraph P cs)) (P + 6) := by
  let T := domRounds P cs
  have hT : 0 < T := Nat.mul_pos (by omega) hcs
  let stride := 5 * P + 1
  let numBags := T * P + 2
  have hnum : 0 < numBags := by dsimp [numBags]; omega
  have hdiv_lt : ∀ z : Fin (domNumV P cs), 6 ≤ z.val → (z.val - 6) / stride < T := fun z _ =>
    Nat.div_lt_of_lt_mul (by
      have hlt : z.val < 6 + domRounds P cs * (5 * P + 1) := z.isLt
      have hcomm : domRounds P cs * (5 * P + 1) = (5 * P + 1) * domRounds P cs := Nat.mul_comm _ _
      dsimp only [T, stride]
      omega)
  let lo : Fin (domNumV P cs) → ℕ := fun x =>
    if x.val ≤ 2 then 0
    else if x.val ≤ 5 then T * P + 1
    else
      let ρ := (x.val - 6) / stride; let loc := (x.val - 6) % stride
      if loc < 5 * P then 1 + ρ * P + loc / 5 else 1 + ρ * P
  let hi : Fin (domNumV P cs) → ℕ := fun x =>
    if x.val = 0 then P
    else if x.val ≤ 2 then 0
    else if x.val ≤ 5 then T * P + 1
    else
      let ρ := (x.val - 6) / stride; let loc := (x.val - 6) % stride
      if loc < 5 * P then
        if loc % 5 = 2 then
          if ρ + 1 < T then 1 + (ρ + 1) * P + loc / 5 else T * P + 1
        else 1 + ρ * P + loc / 5
      else 1 + ρ * P + (P - 1)
  have hlo_le : ∀ x, lo x ≤ hi x := by
    intro x
    dsimp only [lo, hi]
    split_ifs <;> try omega
    · have : (x.val - 6) / stride < T := hdiv_lt x (by omega)
      have : ((x.val - 6) / stride + 1) * P = (x.val - 6) / stride * P + P := by rw [Nat.succ_mul]
      omega
    · have hρ : (x.val - 6) / stride < T := hdiv_lt x (by omega)
      have h1 : ((x.val - 6) / stride + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρ
      rw [Nat.succ_mul] at h1
      have : (x.val - 6) % stride / 5 < P := by omega
      omega
  have hhi_lt : ∀ x, hi x < numBags := by
    intro x
    dsimp only [hi, numBags]
    split_ifs <;> try omega
    · have h1 : 1 * P ≤ T * P := Nat.mul_le_mul_right P hT; omega
    · have h2 : (x.val - 6) % stride / 5 < P := by omega
      have h3 : ((x.val - 6) / stride + 1) * P + P ≤ T * P := by
        have : ((x.val - 6) / stride + 1 + 1) * P ≤ T * P := Nat.mul_le_mul_right P (by omega)
        rw [Nat.succ_mul] at this; exact this
      omega
    · have hρ : (x.val - 6) / stride < T := hdiv_lt x (by omega)
      have h1 : ((x.val - 6) / stride + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρ
      rw [Nat.succ_mul] at h1
      have : (x.val - 6) % stride / 5 < P := by omega
      omega
    · have hρ : (x.val - 6) / stride < T := hdiv_lt x (by omega)
      have h1 : ((x.val - 6) / stride + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρ
      rw [Nat.succ_mul] at h1; omega
  have hlo_main : ∀ z : Fin (domNumV P cs), 6 ≤ z.val → (z.val - 6) % stride < 5 * P →
      lo z = 1 + (z.val - 6) / stride * P + (z.val - 6) % stride / 5 := fun z hz hlt => by
    dsimp only [lo]
    simp only [show ¬ z.val ≤ 2 by omega, show ¬ z.val ≤ 5 by omega, hlt, ↓reduceIte]
  have hlo_g : ∀ z : Fin (domNumV P cs), 6 ≤ z.val → (z.val - 6) % stride = 5 * P →
      lo z = 1 + (z.val - 6) / stride * P := fun z hz heq => by
    dsimp only [lo]
    simp only [show ¬ z.val ≤ 2 by omega, show ¬ z.val ≤ 5 by omega,
      show ¬ (z.val - 6) % stride < 5 * P by omega, ↓reduceIte]
  have hhi_g : ∀ z : Fin (domNumV P cs), 6 ≤ z.val → (z.val - 6) % stride = 5 * P →
      hi z = 1 + (z.val - 6) / stride * P + (P - 1) := fun z hz heq => by
    dsimp only [hi]
    simp only [show z.val ≠ 0 by omega, show ¬ z.val ≤ 2 by omega, show ¬ z.val ≤ 5 by omega,
      show ¬ (z.val - 6) % stride < 5 * P by omega, ↓reduceIte]
  have hdir_cov : ∀ x y : Fin (domNumV P cs), forbidDomDir P cs x y = true →
      ∃ b < numBags, lo x ≤ b ∧ b ≤ hi x ∧ lo y ≤ b ∧ b ≤ hi y := by
    intro x y hdir
    unfold forbidDomDir at hdir
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte, decide_eq_true_eq] at hdir
      rcases hdir with hy1 | hy2 | ⟨_, hy6, hylt, hyr0⟩
      · refine ⟨0, hnum, ?_, ?_, ?_, ?_⟩ <;> (dsimp [lo, hi]; simp [hx0, hy1])
      · refine ⟨0, hnum, ?_, ?_, ?_, ?_⟩ <;> (dsimp [lo, hi]; simp [hx0, hy2])
      · have hdiv0 : (y.val - 6) / stride = 0 := Nat.div_eq_of_lt (by dsimp [stride]; omega)
        have hmod0 : (y.val - 6) % stride = y.val - 6 := Nat.mod_eq_of_lt (by dsimp [stride]; omega)
        have hi_lt : (y.val - 6) / 5 < P := by omega
        refine ⟨1 + (y.val - 6) / 5, by dsimp [numBags]; have : 1 * P ≤ T * P := Nat.mul_le_mul_right P hT; omega,
          ?_, ?_, ?_, ?_⟩
        · dsimp [lo]; simp [hx0]
        · dsimp [hi]; simp [hx0]; omega
        · rw [hlo_main y hy6 (by rw [hmod0]; omega), hdiv0, hmod0]; omega
        · dsimp only [hi]
          simp only [show y.val ≠ 0 by omega, show ¬ y.val ≤ 2 by omega,
            show ¬ y.val ≤ 5 by omega, ↓reduceIte, hdiv0, hmod0, show y.val - 6 < 5 * P by omega,
            hyr0, show (0 : ℕ) ≠ 2 by omega]
          omega
    · by_cases hx3 : x.val = 3
      · simp only [hx3, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte] at hdir
        rw [decide_eq_true_eq] at hdir
        rcases hdir with hy4 | hy5 | ⟨_, hyge, hylt, hyr2⟩
        · refine ⟨T * P + 1, by dsimp [numBags]; omega, ?_, ?_, ?_, ?_⟩ <;>
            (dsimp [lo, hi]; simp [hx3, hy4])
        · refine ⟨T * P + 1, by dsimp [numBags]; omega, ?_, ?_, ?_, ?_⟩ <;>
            (dsimp [lo, hi]; simp [hx3, hy5])
        · change 6 + (T - 1) * stride ≤ y.val at hyge
          change y.val < 6 + (T - 1) * stride + 5 * P at hylt
          change (y.val - (6 + (T - 1) * stride)) % 5 = 2 at hyr2
          let rem := y.val - (6 + (T - 1) * stride)
          have hrem_5P : rem < 5 * P := by dsimp only [rem]; omega
          have hrem_lt : rem < stride := by dsimp only [stride]; omega
          have hy_split : y.val - 6 = stride * (T - 1) + rem := by
            dsimp only [rem]; rw [Nat.mul_comm]; omega
          have hdivT : (y.val - 6) / stride = T - 1 := by
            rw [hy_split, Nat.mul_add_div (by dsimp [stride]; omega),
              Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
          have hmodT : (y.val - 6) % stride = rem := by
            rw [hy_split, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have hlt5P : (y.val - 6) % stride < 5 * P := by rw [hmodT]; dsimp [rem]; omega
          have hmod5 : (y.val - 6) % stride % 5 = 2 := by rw [hmodT]; exact hyr2
          have hnot_ltT : ¬ ((y.val - 6) / stride + 1 < T) := by rw [hdivT]; omega
          refine ⟨T * P + 1, by dsimp [numBags]; omega,
            by dsimp [lo]; simp [hx3], by dsimp [hi]; simp [hx3], ?_, ?_⟩
          · rw [hlo_main y (by omega) hlt5P, hdivT]
            have h1 : (T - 1 + 1) * P = T * P := by congr 1; omega
            rw [Nat.succ_mul] at h1
            have : (y.val - 6) % stride / 5 < P := by omega
            omega
          · dsimp only [hi]
            simp only [show y.val ≠ 0 by omega, show ¬ y.val ≤ 2 by omega,
              show ¬ y.val ≤ 5 by omega, hlt5P, hmod5, hnot_ltT, ↓reduceIte]
            exact le_refl _
      · simp only [hx0, hx3, ↓reduceIte] at hdir
        by_cases h6 : 6 ≤ x.val ∧ 6 ≤ y.val
        · simp only [h6, and_self, ↓reduceIte] at hdir
          set ρx := (x.val - 6) / stride; set lx := (x.val - 6) % stride
          set ρy := (y.val - 6) / stride; set ly := (y.val - 6) % stride
          have hρx : ρx < T := hdiv_lt x h6.1
          have hρy : ρy < T := hdiv_lt y h6.2
          by_cases hρeq : ρx = ρy
          · simp only [hρeq, ↓reduceIte] at hdir
            by_cases hboth : lx < 5 * P ∧ ly < 5 * P
            · simp only [hboth, and_self, ↓reduceIte] at hdir
              rw [decide_eq_true_eq] at hdir
              have hix : lx / 5 < P := by omega
              have hb_lt : 1 + ρx * P + lx / 5 < numBags := by
                have h1 : (ρx + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρx
                rw [Nat.succ_mul] at h1; dsimp [numBags]; omega
              have hlox : lo x = 1 + ρx * P + lx / 5 := hlo_main x h6.1 hboth.1
              have hloy : lo y = 1 + ρx * P + lx / 5 := by
                rw [hlo_main y h6.2 hboth.2]; change 1 + ρy * P + ly / 5 = _; rw [← hρeq, ← hdir.1]
              refine ⟨1 + ρx * P + lx / 5, hb_lt, ?_, ?_, ?_, ?_⟩
              · rw [hlox]
              · rw [← hlox]; exact hlo_le x
              · rw [hloy]
              · rw [← hloy]; exact hlo_le y
            · simp only [hboth, ↓reduceIte] at hdir
              by_cases hgd : lx < 5 * P ∧ ly = 5 * P
              · have hix : lx / 5 < P := by omega
                have hb_lt : 1 + ρx * P + lx / 5 < numBags := by
                  have h1 : (ρx + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρx
                  rw [Nat.succ_mul] at h1; dsimp [numBags]; omega
                have hlox : lo x = 1 + ρx * P + lx / 5 := hlo_main x h6.1 hgd.1
                have hloy : lo y = 1 + ρx * P := by
                  rw [hlo_g y h6.2 hgd.2]; change 1 + ρy * P = _; rw [← hρeq]
                have hhiy : hi y = 1 + ρx * P + (P - 1) := by
                  rw [hhi_g y h6.2 hgd.2]; change 1 + ρy * P + (P - 1) = _; rw [← hρeq]
                refine ⟨1 + ρx * P + lx / 5, hb_lt, ?_, ?_, ?_, ?_⟩
                · rw [hlox]
                · rw [← hlox]; exact hlo_le x
                · rw [hloy]; omega
                · rw [hhiy]; omega
              · simp [hgd] at hdir
          · simp only [hρeq, ↓reduceIte] at hdir
            by_cases hcross : ρy = ρx + 1 ∧ lx < 5 * P ∧ ly < 5 * P
            · simp only [hcross, and_self, ↓reduceIte] at hdir
              rw [decide_eq_true_eq] at hdir
              have hix : lx / 5 < P := by omega
              have hb_lt : 1 + ρy * P + ly / 5 < numBags := by
                have h1 : (ρy + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρy
                rw [Nat.succ_mul] at h1; dsimp [numBags]; omega
              have hlox : lo x = 1 + ρx * P + lx / 5 := hlo_main x h6.1 hcross.2.1
              have hhix : hi x = 1 + ρy * P + ly / 5 := by
                dsimp only [hi]
                have hlt_x : (x.val - 6) % stride < 5 * P := hcross.2.1
                have hm2_x : (x.val - 6) % stride % 5 = 2 := hdir.2.1
                have hltT_x : (x.val - 6) / stride + 1 < T := by change ρx + 1 < T; omega
                simp only [show x.val ≠ 0 by omega, show ¬ x.val ≤ 2 by omega,
                  show ¬ x.val ≤ 5 by omega, hlt_x, hm2_x, hltT_x, ↓reduceIte]
                change 1 + (ρx + 1) * P + lx / 5 = _
                rw [← hcross.1, hdir.1]
              have hloy : lo y = 1 + ρy * P + ly / 5 := hlo_main y h6.2 hcross.2.2
              refine ⟨1 + ρy * P + ly / 5, hb_lt, ?_, ?_, ?_, ?_⟩
              · rw [hlox, hcross.1, hdir.1, Nat.succ_mul]; omega
              · rw [hhix]
              · rw [hloy]
              · rw [← hloy]; exact hlo_le y
            · simp [hcross] at hdir
        · simp [h6] at hdir
  have hedge : ∀ x y : Fin (domNumV P cs), (forbidDomGraph P cs).adj x y = true →
      ∃ b < numBags, lo x ≤ b ∧ b ≤ hi x ∧ lo y ≤ b ∧ b ≤ hi y := by
    intro x y hadj
    dsimp only [forbidDomGraph] at hadj
    by_cases hxy : x = y
    · simp [hxy] at hadj
    · simp only [hxy, ↓reduceIte, Bool.or_eq_true] at hadj
      rcases hadj with h | h
      · exact hdir_cov x y h
      · obtain ⟨b, hb, h1, h2, h3, h4⟩ := hdir_cov y x h
        exact ⟨b, hb, h3, h4, h1, h2⟩
  refine ⟨intervalPathDecomp (forbidDomGraph P cs) numBags hnum lo hi hlo_le hhi_lt hedge, ?_⟩
  have hcard : ∀ b < numBags,
      ((List.finRange (domNumV P cs)).filter fun x => decide (lo x ≤ b ∧ b ≤ hi x)).length ≤ P + 7 := by
    intro b hb
    let L := (List.finRange (domNumV P cs)).filter fun x => decide (lo x ≤ b ∧ b ≤ hi x)
    have hL_nd : L.Nodup := (List.nodup_finRange _).filter _
    set S := L.toFinset
    have hL_eq : L.length = S.card := (List.toFinset_card_of_nodup hL_nd).symm
    rw [hL_eq]
    by_cases hb0 : b = 0
    · -- Bag `0` contains only `{0, 1, 2}` (`≤ 3 ≤ P + 7`).
      have hsub : S.image (fun x : Fin (domNumV P cs) => x.val) ⊆ Finset.range 3 := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have hlo_x := (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2).1
        rw [Finset.mem_range]; dsimp only [lo] at hlo_x
        by_contra hge
        simp only [show ¬ x.val ≤ 2 by omega, ↓reduceIte] at hlo_x
        split_ifs at hlo_x <;> omega
      have hinj : Set.InjOn (fun x : Fin (domNumV P cs) => x.val) S := fun _ _ _ _ h => Fin.ext h
      calc S.card = (S.image (fun x => x.val)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 3).card := Finset.card_le_card hsub
        _ ≤ P + 7 := by simp only [Finset.card_range]; omega
    · by_cases hbEnd : b = T * P + 1
      · -- Final bag `T * P + 1` contains `{3, 4, 5}` plus at most `P` vertices `w_{i, 3(T-1)+2}`.
        let S3 := S.filter fun x => x.val ≤ 5
        let Sw := S.filter fun x => ¬ x.val ≤ 5
        have hsplit : S.card = S3.card + Sw.card := (Finset.card_filter_add_card_filter_not _).symm
        have hS3 : S3.card ≤ 6 := by
          have hinj : Set.InjOn (fun x : Fin (domNumV P cs) => x.val) S3 := fun _ _ _ _ h => Fin.ext h
          have hsub : S3.image (fun x => x.val) ⊆ Finset.range 6 := fun v hv => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)
          calc S3.card = (S3.image (fun x => x.val)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ 6 := (Finset.card_le_card hsub).trans (by simp)
        have hSw : Sw.card ≤ P := by
          let f : Fin (domNumV P cs) → ℕ := fun x => ((x.val - 6) % stride) / 5
          have hsub : Sw.image f ⊆ Finset.range P := by
            intro i hi_m
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi_m
            have hx5 := (Finset.mem_filter.mp hx).2
            have hhi_x := (of_decide_eq_true (List.mem_filter.mp
              (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)).2).2
            dsimp only [hi] at hhi_x
            simp only [show x.val ≠ 0 by omega, show ¬ x.val ≤ 2 by omega, hx5, ↓reduceIte] at hhi_x
            have hρ : (x.val - 6) / stride < T := hdiv_lt x (by omega)
            have hlt5P : (x.val - 6) % stride < 5 * P := by
              by_contra hge
              simp only [hge, ↓reduceIte] at hhi_x
              have h1 : ((x.val - 6) / stride + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρ
              rw [Nat.succ_mul] at h1; omega
            exact Finset.mem_range.mpr (by dsimp [f]; omega)
          have hinj : Set.InjOn f Sw := by
            intro x hx y hy hEq
            have hprops : ∀ z ∈ Sw, (z.val - 6) / stride = T - 1 ∧
                (z.val - 6) % stride < 5 * P ∧ ((z.val - 6) % stride) % 5 = 2 := by
              intro z hz
              have hz5 := (Finset.mem_filter.mp hz).2
              have hhi_z := (of_decide_eq_true (List.mem_filter.mp
                (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)).2).2
              dsimp only [hi] at hhi_z
              simp only [show z.val ≠ 0 by omega, show ¬ z.val ≤ 2 by omega, hz5, ↓reduceIte] at hhi_z
              have hρ : (z.val - 6) / stride < T := hdiv_lt z (by omega)
              have h1 : ((z.val - 6) / stride + 1) * P ≤ T * P := Nat.mul_le_mul_right P hρ
              rw [Nat.succ_mul] at h1
              split_ifs at hhi_z with hlt5 hmod2 hltT
              · have h2 : ((z.val - 6) / stride + 2) * P ≤ T * P :=
                  Nat.mul_le_mul_right P (by omega)
                rw [Nat.succ_mul] at h2
                have : (z.val - 6) % stride / 5 < P := by omega
                omega
              · exact ⟨by omega, hlt5, hmod2⟩
              · have : (z.val - 6) % stride / 5 < P := by omega
                omega
              · omega
            obtain ⟨hx1, hx2, hx3⟩ := hprops x hx
            obtain ⟨hy1, hy2, hy3⟩ := hprops y hy
            have hx5 := (Finset.mem_filter.mp hx).2
            have hy5 := (Finset.mem_filter.mp hy).2
            dsimp only [f] at hEq
            have hmod_eq : (x.val - 6) % stride = (y.val - 6) % stride := by omega
            have hdm_x := Nat.div_add_mod (x.val - 6) stride
            have hdm_y := Nat.div_add_mod (y.val - 6) stride
            rw [hx1] at hdm_x; rw [hy1] at hdm_y
            apply Fin.ext; omega
          calc Sw.card = (Sw.image f).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range P).card := Finset.card_le_card hsub
            _ = P := Finset.card_range P
        omega
      · -- Interior bag `b = 1 + ρ * P + i` (`ρ < T`, `i < P`):
        -- Partition `S` into:
        --   `Scarry` (cross-round `loc % 5 = 2` vertices on tracks `j ≠ i`, at most `P - 1`), and
        --   `Sloc` (`0`, `g_ρ`, track `i`'s 5 vertices + carry `w_{i, 3(ρ-1)+2}`, at most `8`).
        set ρ := (b - 1) / P
        set i := (b - 1) % P
        have hb_eq : b = 1 + ρ * P + i := by
          have hdm : ρ * P + i = b - 1 := by
            dsimp only [ρ, i]; rw [Nat.mul_comm]; exact Nat.div_add_mod (b - 1) P
          omega
        have hρ_lt : ρ < T := by
          have : b - 1 < T * P := by dsimp [numBags] at hb; omega
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
        have hi_lt : i < P := Nat.mod_lt _ (by omega)
        set Scarry := S.filter fun x =>
          6 ≤ x.val ∧ (x.val - 6) % stride < 5 * P ∧ ((x.val - 6) % stride) % 5 = 2 ∧
            ((x.val - 6) % stride) / 5 ≠ i
        set Sloc := S.filter fun x =>
          ¬ (6 ≤ x.val ∧ (x.val - 6) % stride < 5 * P ∧ ((x.val - 6) % stride) % 5 = 2 ∧
              ((x.val - 6) % stride) / 5 ≠ i)
        have hsplit : S.card = Scarry.card + Sloc.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hcarry_le : Scarry.card ≤ P - 1 := by
          let f : Fin (domNumV P cs) → ℕ := fun x => ((x.val - 6) % stride) / 5
          have hsub : Scarry.image f ⊆ (Finset.range P).erase i := by
            intro j hj
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
            have hxp := (Finset.mem_filter.mp hx).2
            exact Finset.mem_erase.mpr ⟨hxp.2.2.2, Finset.mem_range.mpr (by dsimp [f]; omega)⟩
          have hinj : Set.InjOn f Scarry := by
            intro x hx y hy hEq
            have hdet : ∀ z ∈ Scarry,
                (z.val - 6) / stride = if ((z.val - 6) % stride) / 5 < i then ρ else ρ - 1 := by
              intro z hz
              have hzp := (Finset.mem_filter.mp hz).2
              have hzb := of_decide_eq_true (List.mem_filter.mp
                (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)).2
              have hlo_z := hzb.1; have hhi_z := hzb.2
              rw [hb_eq] at hlo_z hhi_z
              dsimp only [lo] at hlo_z; dsimp only [hi] at hhi_z
              simp only [show z.val ≠ 0 by omega, show ¬ z.val ≤ 2 by omega,
                show ¬ z.val ≤ 5 by omega, ↓reduceIte, hzp.2.1, hzp.2.2.1] at hlo_z hhi_z
              set ρz := (z.val - 6) / stride; set jz := ((z.val - 6) % stride) / 5
              have hjz_lt : jz < P := by dsimp [jz]; omega
              have hρz_le : ρz ≤ ρ := by
                by_contra hgt
                have : (ρ + 1) * P ≤ ρz * P := Nat.mul_le_mul_right P (by omega)
                rw [Nat.succ_mul] at this; omega
              have hρz_ge : ρ ≤ ρz + 1 := by
                split_ifs at hhi_z with hltT
                · by_contra hlt
                  have : (ρz + 2) * P ≤ ρ * P := Nat.mul_le_mul_right P (by omega)
                  rw [Nat.succ_mul] at this; omega
                · omega
              change ρz = if jz < i then ρ else ρ - 1
              have hρz0 : 0 ≤ ρz := Nat.zero_le _
              have hρ0 : 0 ≤ ρ := Nat.zero_le _
              split_ifs with hji
              · by_contra hne
                have hρz_eq : ρz + 1 = ρ := by omega
                change 1 + ρ * P + i ≤ if ρz + 1 < T then 1 + (ρz + 1) * P + jz else T * P + 1 at hhi_z
                simp only [hρz_eq, hρ_lt, ↓reduceIte] at hhi_z
                omega
              · have hgi : i < jz := by have := hzp.2.2.2; dsimp [jz] at hji ⊢; omega
                by_contra hne
                have hρz_eq : ρz = ρ := by omega
                change 1 + ρz * P + jz ≤ 1 + ρ * P + i at hlo_z
                rw [hρz_eq] at hlo_z; omega
            have hdx := hdet x hx; have hdy := hdet y hy
            have hxp := (Finset.mem_filter.mp hx).2
            have hyp := (Finset.mem_filter.mp hy).2
            dsimp only [f] at hEq
            have hdiv_eq : (x.val - 6) / stride = (y.val - 6) / stride := by rw [hdx, hdy, hEq]
            have hmod_eq : (x.val - 6) % stride = (y.val - 6) % stride := by omega
            have hdm_x := Nat.div_add_mod (x.val - 6) stride
            have hdm_y := Nat.div_add_mod (y.val - 6) stride
            rw [hdiv_eq] at hdm_x
            apply Fin.ext; omega
          calc Scarry.card = (Scarry.image f).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((Finset.range P).erase i).card := Finset.card_le_card hsub
            _ = P - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi_lt), Finset.card_range]
        have hloc_le : Sloc.card ≤ 8 := by
          -- Every vertex of `Sloc` has `x.val` in the 8-element set:
          -- `{0, 6 + ρ*stride + 5*P, 6 + (ρ-1)*stride + 5*i + 2} ∪ {6 + ρ*stride + 5*i + r | r < 5}`!
          let cand : Finset ℕ :=
            {0, 6 + ρ * stride + 5 * P, 6 + (ρ - 1) * stride + 5 * i + 2} ∪
              (Finset.range 5).image fun r => 6 + ρ * stride + 5 * i + r
          have hsub : Sloc.image (fun x : Fin (domNumV P cs) => x.val) ⊆ cand := by
            intro v hv
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
            have hnotc := (Finset.mem_filter.mp hx).2
            have hxb := of_decide_eq_true (List.mem_filter.mp
              (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)).2
            have hlo_x := hxb.1; have hhi_x := hxb.2
            by_cases hx0 : x.val = 0
            · exact Finset.mem_union_left _ (by simp [hx0])
            · have hx6 : 6 ≤ x.val := by
                by_contra hlt
                dsimp only [lo] at hlo_x; dsimp only [hi] at hhi_x
                split_ifs at hlo_x hhi_x <;> omega
              rw [hb_eq] at hlo_x hhi_x
              dsimp only [lo] at hlo_x; dsimp only [hi] at hhi_x
              simp only [hx0, show ¬ x.val ≤ 2 by omega, show ¬ x.val ≤ 5 by omega,
                ↓reduceIte] at hlo_x hhi_x
              set ρx := (x.val - 6) / stride; set lx := (x.val - 6) % stride
              have hdm : ρx * stride + lx = x.val - 6 := by
                dsimp only [ρx, lx]; rw [Nat.mul_comm]; exact Nat.div_add_mod (x.val - 6) stride
              by_cases hlt5 : lx < 5 * P
              · simp only [hlt5, ↓reduceIte] at hlo_x hhi_x
                have hix_lt : lx / 5 < P := by omega
                by_cases hmod2 : lx % 5 = 2
                · have hix_eq : lx / 5 = i := by
                    by_contra hne; exact hnotc ⟨hx6, hlt5, hmod2, hne⟩
                  simp only [hmod2, ↓reduceIte] at hhi_x
                  have hρx_le : ρx ≤ ρ := by
                    by_contra hgt
                    have : (ρ + 1) * P ≤ ρx * P := Nat.mul_le_mul_right P (by omega)
                    rw [Nat.succ_mul] at this; omega
                  by_cases hρeq : ρx = ρ
                  · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2, by simp, ?_⟩)
                    rw [hρeq] at hdm; omega
                  · have hρprev : ρx = ρ - 1 := by
                      have hρx0 : 0 ≤ ρx := Nat.zero_le _
                      have hρ0 : 0 ≤ ρ := Nat.zero_le _
                      split_ifs at hhi_x with hltT
                      · by_contra hne
                        have : (ρx + 2) * P ≤ ρ * P := Nat.mul_le_mul_right P (by omega)
                        rw [Nat.succ_mul] at this; omega
                      · omega
                    refine Finset.mem_union_left _ ?_
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    right; right; rw [hρprev] at hdm; omega
                · simp only [hmod2, ↓reduceIte] at hhi_x
                  have hρeq : ρx = ρ := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · have : (ρx + 1) * P ≤ ρ * P := Nat.mul_le_mul_right P hlt
                      rw [Nat.succ_mul] at this; omega
                    · have : (ρ + 1) * P ≤ ρx * P := Nat.mul_le_mul_right P hgt
                      rw [Nat.succ_mul] at this; omega
                  have hix_eq : lx / 5 = i := by
                    change 1 + ρx * P + lx / 5 ≤ 1 + ρ * P + i at hlo_x
                    change 1 + ρ * P + i ≤ 1 + ρx * P + lx / 5 at hhi_x
                    rw [hρeq] at hlo_x hhi_x; omega
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨lx % 5, by simp; omega, ?_⟩)
                  rw [hρeq] at hdm; omega
              · simp only [hlt5, ↓reduceIte] at hlo_x hhi_x
                have hlx_eq : lx = 5 * P := by
                  have : lx < stride := Nat.mod_lt _ (by dsimp [stride]; omega)
                  dsimp [stride] at this; omega
                have hρeq : ρx = ρ := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have : (ρx + 1) * P ≤ ρ * P := Nat.mul_le_mul_right P hlt
                    rw [Nat.succ_mul] at this; omega
                  · have : (ρ + 1) * P ≤ ρx * P := Nat.mul_le_mul_right P hgt
                    rw [Nat.succ_mul] at this; omega
                refine Finset.mem_union_left _ ?_
                simp only [Finset.mem_insert, Finset.mem_singleton]
                right; left; rw [hρeq, hlx_eq] at hdm; omega
          have hinj : Set.InjOn (fun x : Fin (domNumV P cs) => x.val) Sloc :=
            fun _ _ _ _ h => Fin.ext h
          have hcand_le : cand.card ≤ 8 := by
            have h1 := Finset.card_union_le
              ({0, 6 + ρ * stride + 5 * P, 6 + (ρ - 1) * stride + 5 * i + 2} : Finset ℕ)
              ((Finset.range 5).image fun r => 6 + ρ * stride + 5 * i + r)
            have h2 : ({0, 6 + ρ * stride + 5 * P, 6 + (ρ - 1) * stride + 5 * i + 2} : Finset ℕ).card ≤ 3 := by
              have ha := Finset.card_insert_le 0 ({6 + ρ * stride + 5 * P, 6 + (ρ - 1) * stride + 5 * i + 2} : Finset ℕ)
              have hb := Finset.card_insert_le (6 + ρ * stride + 5 * P) ({6 + (ρ - 1) * stride + 5 * i + 2} : Finset ℕ)
              simp only [Finset.card_singleton] at hb; omega
            have h3 : ((Finset.range 5).image fun r => 6 + ρ * stride + 5 * i + r).card ≤ 5 :=
              Finset.card_image_le.trans (by simp)
            dsimp only [cand]; omega
          calc Sloc.card = (Sloc.image (fun x => x.val)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ cand.card := Finset.card_le_card hsub
            _ ≤ 8 := hcand_le
        omega
  exact (intervalPathDecomp_width_le _ _ _ _ _ _ _ _ _ hcard).trans (by omega)

private theorem forbidDomGraph_adj_twin {P : ℕ} {cs : List (BlockConstraint P 3)}
    {ρ i t : ℕ} (hρ : ρ < domRounds P cs) (hi : i < P) (ht : t = 3 ∨ t = 4)
    {u : Fin (domNumV P cs)}
    (huv : (forbidDomGraph P cs).adj u (domWVert P cs ρ i t hρ hi (by omega)) = true) :
    ∃ (r : ℕ) (hr : r < 3), u = domWVert P cs ρ i r hρ hi (by omega) := by
  dsimp only [forbidDomGraph] at huv
  by_cases hEq : u = domWVert P cs ρ i t hρ hi (by omega)
  · simp [hEq] at huv
  · simp only [hEq, ↓reduceIte, Bool.or_eq_true] at huv
    obtain ⟨hdiv, hmod⟩ := domWVert_div_mod P cs ρ i t hρ hi (by omega)
    have hval : (domWVert P cs ρ i t hρ hi (by omega)).val = 6 + ρ * (5 * P + 1) + 5 * i + t := rfl
    rcases huv with h | h
    · rcases forbidDomDir_cases h with ⟨_, h0⟩ | ⟨_, h3⟩ | ⟨hu6, _, hcase⟩
      · rw [hval] at h0
        rcases h0 with h1 | h1 | ⟨_, _, hlt, hrm⟩ <;> try omega
        by_cases hρ0 : ρ = 0
        · subst hρ0; omega
        · have : 5 * P + 1 ≤ ρ * (5 * P + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega
      · rw [hval] at h3
        rcases h3 with h1 | h1 | ⟨_, hge, hlt, hrm⟩ <;> try omega
        have hρT : ρ = domRounds P cs - 1 := by
          by_contra hne
          have : (ρ + 1) * (5 * P + 1) ≤ (domRounds P cs - 1) * (5 * P + 1) :=
            Nat.mul_le_mul_right (5 * P + 1) (by omega)
          rw [Nat.succ_mul] at this; omega
        rw [hρT] at hrm; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨hρu, hlu, _, hiu, hru⟩ | ⟨_, _, h5P, _, _⟩ | ⟨_, _, _, _, _, h0⟩
        · have hi5 : (5 * i + t) / 5 = i := by omega
          have hr5 : (5 * i + t) % 5 = t := by omega
          rw [hi5] at hiu; rw [hr5] at hru
          have hrl : ((u.val - 6) % (5 * P + 1)) % 5 < 3 := by omega
          refine ⟨((u.val - 6) % (5 * P + 1)) % 5, hrl, Fin.ext ?_⟩
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [hρu, Nat.mul_comm] at hdm
          dsimp only [domWVert]; omega
        · omega
        · omega
    · rcases forbidDomDir_cases h with ⟨h0, _⟩ | ⟨h3, _⟩ | ⟨_, _, hcase⟩
      · rw [hval] at h0; omega
      · rw [hval] at h3; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨_, _, _, _, hru⟩ | ⟨_, _, _, hrx, _⟩ | ⟨_, _, _, _, hr2, _⟩ <;> omega

private theorem forbidDomGraph_adj_w2 {P : ℕ} {cs : List (BlockConstraint P 3)}
    {ρ i : ℕ} (hρ : ρ + 1 < domRounds P cs) (hi : i < P) {u : Fin (domNumV P cs)}
    (huv : (forbidDomGraph P cs).adj u (domWVert P cs ρ i 2 (by omega) hi (by omega)) = true) :
    u = domWVert P cs ρ i 1 (by omega) hi (by omega) ∨
    u = domWVert P cs ρ i 3 (by omega) hi (by omega) ∨
    u = domWVert P cs ρ i 4 (by omega) hi (by omega) ∨
    u = domWVert P cs (ρ + 1) i 0 hρ hi (by omega) ∨
    u = domGVert P cs ρ (by omega) := by
  dsimp only [forbidDomGraph] at huv
  by_cases hEq : u = domWVert P cs ρ i 2 (by omega) hi (by omega)
  · simp [hEq] at huv
  · simp only [hEq, ↓reduceIte, Bool.or_eq_true] at huv
    obtain ⟨hdiv, hmod⟩ := domWVert_div_mod P cs ρ i 2 (by omega) hi (by omega)
    have hval : (domWVert P cs ρ i 2 (by omega) hi (by omega)).val =
        6 + ρ * (5 * P + 1) + 5 * i + 2 := rfl
    rcases huv with h | h
    · rcases forbidDomDir_cases h with ⟨_, h0⟩ | ⟨_, h3⟩ | ⟨hu6, _, hcase⟩
      · rw [hval] at h0
        rcases h0 with h1 | h1 | ⟨_, _, hlt, hrm⟩ <;> try omega
        by_cases hρ0 : ρ = 0
        · subst hρ0; omega
        · have : 5 * P + 1 ≤ ρ * (5 * P + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega
      · rw [hval] at h3
        rcases h3 with h1 | h1 | ⟨_, hge, _, _⟩ <;> try omega
        have : (ρ + 1) * (5 * P + 1) ≤ (domRounds P cs - 1) * (5 * P + 1) :=
          Nat.mul_le_mul_right (5 * P + 1) (by omega)
        rw [Nat.succ_mul] at this; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨hρu, hlu, _, hiu, hru⟩ | ⟨_, _, h5P, _, _⟩ | ⟨_, _, _, _, _, h0⟩
        · have hi5 : (5 * i + 2) / 5 = i := by omega
          have hr5 : (5 * i + 2) % 5 = 2 := by omega
          rw [hi5] at hiu; rw [hr5] at hru
          left; apply Fin.ext
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [hρu, Nat.mul_comm] at hdm
          dsimp only [domWVert]; omega
        · omega
        · omega
    · rcases forbidDomDir_cases h with ⟨h0, _⟩ | ⟨h3, _⟩ | ⟨_, hu6, hcase⟩
      · rw [hval] at h0; omega
      · rw [hval] at h3; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨hρu, _, hlu, hiu, hru⟩ | ⟨hρu, _, h5P, _, _⟩ | ⟨hρu, _, hlu, hiu, _, hr0⟩
        · have hi5 : (5 * i + 2) / 5 = i := by omega
          have hr5 : (5 * i + 2) % 5 = 2 := by omega
          rw [hi5] at hiu; rw [hr5] at hru
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [← hρu, Nat.mul_comm] at hdm
          have h34 : ((u.val - 6) % (5 * P + 1)) % 5 = 3 ∨ ((u.val - 6) % (5 * P + 1)) % 5 = 4 := by omega
          rcases h34 with h3 | h4
          · right; left; apply Fin.ext; dsimp only [domWVert]; omega
          · right; right; left; apply Fin.ext; dsimp only [domWVert]; omega
        · right; right; right; right; apply Fin.ext
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [← hρu, h5P, Nat.mul_comm] at hdm
          dsimp only [domGVert]; omega
        · right; right; right; left; apply Fin.ext
          have hi5 : (5 * i + 2) / 5 = i := by omega
          rw [hi5] at hiu
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [hρu, Nat.mul_comm] at hdm
          dsimp only [domWVert]; omega

private theorem forbidDomGraph_adj_w0 {P : ℕ} {cs : List (BlockConstraint P 3)}
    {ρ i : ℕ} (hρ : ρ + 1 < domRounds P cs) (hi : i < P) {u : Fin (domNumV P cs)}
    (huv : (forbidDomGraph P cs).adj u (domWVert P cs (ρ + 1) i 0 hρ hi (by omega)) = true) :
    u = domWVert P cs ρ i 2 (by omega) hi (by omega) ∨
    u = domWVert P cs (ρ + 1) i 1 hρ hi (by omega) ∨
    u = domWVert P cs (ρ + 1) i 3 hρ hi (by omega) ∨
    u = domWVert P cs (ρ + 1) i 4 hρ hi (by omega) ∨
    u = domGVert P cs (ρ + 1) hρ := by
  dsimp only [forbidDomGraph] at huv
  by_cases hEq : u = domWVert P cs (ρ + 1) i 0 hρ hi (by omega)
  · simp [hEq] at huv
  · simp only [hEq, ↓reduceIte, Bool.or_eq_true] at huv
    obtain ⟨hdiv, hmod⟩ := domWVert_div_mod P cs (ρ + 1) i 0 hρ hi (by omega)
    have hval : (domWVert P cs (ρ + 1) i 0 hρ hi (by omega)).val =
        6 + (ρ + 1) * (5 * P + 1) + 5 * i + 0 := rfl
    rcases huv with h | h
    · rcases forbidDomDir_cases h with ⟨_, h0⟩ | ⟨_, h3⟩ | ⟨hu6, _, hcase⟩
      · rw [hval] at h0
        rcases h0 with h1 | h1 | ⟨_, _, hlt, _⟩ <;> try omega
        have : 5 * P + 1 ≤ (ρ + 1) * (5 * P + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [hval] at h3
        rcases h3 with h1 | h1 | ⟨_, hge, hlt, hrm⟩ <;> try omega
        have hρT : ρ + 1 = domRounds P cs - 1 := by
          by_contra hne
          have : (ρ + 2) * (5 * P + 1) ≤ (domRounds P cs - 1) * (5 * P + 1) :=
            Nat.mul_le_mul_right (5 * P + 1) (by omega)
          rw [Nat.succ_mul] at this; omega
        rw [hρT] at hrm; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨_, _, _, _, hru⟩ | ⟨_, _, h5P, _, _⟩ | ⟨hρu, hlu, _, hiu, hr2, _⟩
        · omega
        · omega
        · left; apply Fin.ext
          have hi5 : (5 * i + 0) / 5 = i := by omega
          rw [hi5] at hiu
          have hρu' : (u.val - 6) / (5 * P + 1) = ρ := by omega
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [hρu', Nat.mul_comm] at hdm
          dsimp only [domWVert]; omega
    · rcases forbidDomDir_cases h with ⟨h0, _⟩ | ⟨h3, _⟩ | ⟨_, hu6, hcase⟩
      · rw [hval] at h0; omega
      · rw [hval] at h3; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨hρu, _, hlu, hiu, hru⟩ | ⟨hρu, _, h5P, _, _⟩ | ⟨_, _, _, _, hr2, _⟩
        · have hi5 : (5 * i + 0) / 5 = i := by omega
          have hr5 : (5 * i + 0) % 5 = 0 := by omega
          rw [hi5] at hiu; rw [hr5] at hru
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [← hρu, Nat.mul_comm] at hdm
          have h134 : ((u.val - 6) % (5 * P + 1)) % 5 = 1 ∨
              ((u.val - 6) % (5 * P + 1)) % 5 = 3 ∨ ((u.val - 6) % (5 * P + 1)) % 5 = 4 := by omega
          rcases h134 with h1 | h3 | h4
          · right; left; apply Fin.ext; dsimp only [domWVert]; omega
          · right; right; left; apply Fin.ext; dsimp only [domWVert]; omega
          · right; right; right; left; apply Fin.ext; dsimp only [domWVert]; omega
        · right; right; right; right; apply Fin.ext
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [← hρu, h5P, Nat.mul_comm] at hdm
          dsimp only [domGVert]; omega
        · omega

private theorem forbidDomGraph_adj_gVert {P : ℕ} {cs : List (BlockConstraint P 3)}
    (hcs : 0 < cs.length) {ρ : ℕ} (hρ : ρ < domRounds P cs) {u : Fin (domNumV P cs)}
    (huv : (forbidDomGraph P cs).adj u (domGVert P cs ρ hρ) = true) :
    ∃ (i : ℕ) (hi : i < P) (r : ℕ) (hr : r < 3) (pair : Fin P × Fin 3),
      u = domWVert P cs ρ i r hρ hi (by omega) ∧
      pair ∈ cs[ρ % cs.length]'(Nat.mod_lt _ hcs) ∧ pair.1.val = i ∧ pair.2.val ≠ r := by
  dsimp only [forbidDomGraph] at huv
  by_cases hEq : u = domGVert P cs ρ hρ
  · simp [hEq] at huv
  · simp only [hEq, ↓reduceIte, Bool.or_eq_true] at huv
    obtain ⟨hdiv, hmod⟩ := domGVert_div_mod P cs ρ hρ
    have hval : (domGVert P cs ρ hρ).val = 6 + ρ * (5 * P + 1) + 5 * P := rfl
    rcases huv with h | h
    · rcases forbidDomDir_cases h with ⟨_, h0⟩ | ⟨_, h3⟩ | ⟨hu6, _, hcase⟩
      · rw [hval] at h0; omega
      · rw [hval] at h3
        rcases h3 with h1 | h1 | ⟨_, hge, hlt, _⟩ <;> try omega
        by_cases hρT : ρ = domRounds P cs - 1
        · rw [hρT] at hlt; omega
        · have : (ρ + 1) * (5 * P + 1) ≤ (domRounds P cs - 1) * (5 * P + 1) :=
            Nat.mul_le_mul_right (5 * P + 1) (by omega)
          rw [Nat.succ_mul] at this; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨_, _, hlt5, _, _⟩ | ⟨hρu, hlu, _, hru, hmatch⟩ | ⟨_, _, hlt5, _, _, _⟩
        · omega
        · have hm_lt : ρ % cs.length < cs.length := Nat.mod_lt _ hcs
          rw [hρu, List.getElem?_eq_getElem hm_lt] at hmatch
          dsimp only at hmatch
          rw [List.any_eq_true] at hmatch
          obtain ⟨pair, hpairC, hpair⟩ := hmatch
          obtain ⟨hp1, hp2⟩ := of_decide_eq_true hpair
          have hi : ((u.val - 6) % (5 * P + 1)) / 5 < P := by omega
          refine ⟨((u.val - 6) % (5 * P + 1)) / 5, hi, ((u.val - 6) % (5 * P + 1)) % 5, hru,
            pair, Fin.ext ?_, hpairC, hp1, hp2⟩
          have hdm := Nat.div_add_mod (u.val - 6) (5 * P + 1)
          rw [hρu, Nat.mul_comm] at hdm
          dsimp only [domWVert]; omega
        · omega
    · rcases forbidDomDir_cases h with ⟨h0, _⟩ | ⟨h3, _⟩ | ⟨_, _, hcase⟩
      · rw [hval] at h0; omega
      · rw [hval] at h3; omega
      · dsimp only at hcase
        rw [hdiv, hmod] at hcase
        rcases hcase with ⟨_, hlt5, _, _, _⟩ | ⟨_, hlt5, _, _, _⟩ | ⟨_, hlt5, _, _, _, _⟩ <;> omega

private theorem forbidDomGraph_domSet_mp (P : ℕ) (hP : 1 ≤ P) (cs : List (BlockConstraint P 3))
    (hcs : 0 < cs.length) :
    HasDomSet (forbidDomGraph P cs) (forbidDomTarget P cs) →
      ∃ d : Fin P → Fin 3, AvoidsAll d cs := by
  let T := domRounds P cs
  have hT : 0 < T := Nat.mul_pos (by omega) hcs
  let stride := 5 * P + 1
  rintro ⟨D, hDcard, hDdom⟩
  let blkOf : Fin (domNumV P cs) → Option (ℕ × ℕ) := fun x =>
    if x.val ≤ 2 then some (0, 0)
    else if x.val ≤ 5 then some (0, 1)
    else
      let ρ := (x.val - 6) / stride; let loc := (x.val - 6) % stride
      if loc < 5 * P then some (1, ρ * P + loc / 5) else none
  have hnb_leaf : ∀ (u v : Fin (domNumV P cs)), (forbidDomGraph P cs).adj u v = true →
      (v.val = 1 → u.val = 0) ∧ (v.val = 2 → u.val = 0) ∧
      (v.val = 4 → u.val = 3) ∧ (v.val = 5 → u.val = 3) := by
    intro u v huv
    dsimp only [forbidDomGraph] at huv
    by_cases hEq : u = v
    · simp [hEq] at huv
    · simp only [hEq, ↓reduceIte, Bool.or_eq_true] at huv
      rcases huv with h | h
      · rcases forbidDomDir_cases h with ⟨h0, _⟩ | ⟨h3, _⟩ | ⟨_, hv6, _⟩
        · exact ⟨fun _ => h0, fun _ => h0, fun hv4 => by omega, fun hv5 => by omega⟩
        · exact ⟨fun hv1 => by omega, fun hv2 => by omega, fun _ => h3, fun _ => h3⟩
        · exact ⟨fun hv1 => by omega, fun hv2 => by omega, fun hv4 => by omega, fun hv5 => by omega⟩
      · rcases forbidDomDir_cases h with ⟨h0, _⟩ | ⟨h3, _⟩ | ⟨hv6, _, _⟩ <;>
          exact ⟨fun hv1 => by omega, fun hv2 => by omega, fun hv4 => by omega, fun hv5 => by omega⟩
  have hblk_w : ∀ (ρ i r : ℕ) (hρ : ρ < T) (hi : i < P) (hr : r < 5),
      blkOf (domWVert P cs ρ i r hρ hi hr) = some (1, ρ * P + i) := fun ρ i r hρ hi hr => by
    obtain ⟨hd, hm⟩ := domWVert_div_mod P cs ρ i r hρ hi hr
    dsimp only [blkOf, stride]
    have hval : (domWVert P cs ρ i r hρ hi hr).val = 6 + ρ * (5 * P + 1) + 5 * i + r := rfl
    simp only [show ¬ (domWVert P cs ρ i r hρ hi hr).val ≤ 2 by omega,
      show ¬ (domWVert P cs ρ i r hρ hi hr).val ≤ 5 by omega, ↓reduceIte, hd, hm,
      show 5 * i + r < 5 * P by omega]
    have : (5 * i + r) / 5 = i := by omega
    rw [this]
  have hblk_g : ∀ (ρ : ℕ) (hρ : ρ < T), blkOf (domGVert P cs ρ hρ) = none := fun ρ hρ => by
    obtain ⟨_, hm⟩ := domGVert_div_mod P cs ρ hρ
    dsimp only [blkOf, stride]
    have hval : (domGVert P cs ρ hρ).val = 6 + ρ * (5 * P + 1) + 5 * P := rfl
    simp only [show ¬ (domGVert P cs ρ hρ).val ≤ 2 by omega,
      show ¬ (domGVert P cs ρ hρ).val ≤ 5 by omega, ↓reduceIte, hm, lt_self_iff_false]
  let allBlks : Finset (Option (ℕ × ℕ)) :=
    {some (0, 0), some (0, 1)} ∪ (Finset.range (T * P)).image fun k => some (1, k)
  have hcard_blks : allBlks.card = T * P + 2 := by
    have hdisj : Disjoint ({some (0, 0), some (0, 1)} : Finset (Option (ℕ × ℕ)))
        ((Finset.range (T * P)).image fun k => some (1, k)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha2
      simp at ha1
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2),
        Finset.card_range]
    have h2 : ({some (0, 0), some (0, 1)} : Finset (Option (ℕ × ℕ))).card = 2 := by decide
    rw [h2]; omega
  have hfiber_ge1 : ∀ b ∈ allBlks, 1 ≤ (D.filter fun u => blkOf u = b).card := by
    intro b hb
    rcases Finset.mem_union.mp hb with h01 | h1
    · rcases Finset.mem_insert.mp h01 with rfl | h01'
      · rcases hDdom ⟨1, by dsimp [domNumV]; omega⟩ with h1D | ⟨u, huD, hu1⟩
        · exact Finset.card_pos.mpr ⟨⟨1, by dsimp [domNumV]; omega⟩,
            Finset.mem_filter.mpr ⟨h1D, by dsimp [blkOf]⟩⟩
        · have hu0 := (hnb_leaf u _ hu1).1 rfl
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huD, by dsimp [blkOf]; simp [hu0]⟩⟩
      · rw [Finset.mem_singleton] at h01'; subst h01'
        rcases hDdom ⟨4, by dsimp [domNumV]; omega⟩ with h4D | ⟨u, huD, hu4⟩
        · exact Finset.card_pos.mpr ⟨⟨4, by dsimp [domNumV]; omega⟩,
            Finset.mem_filter.mpr ⟨h4D, by dsimp [blkOf]⟩⟩
        · have hu3 := (hnb_leaf u _ hu4).2.2.1 rfl
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huD, by dsimp [blkOf]; simp [hu3]⟩⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
      rw [Finset.mem_range] at hk
      set ρ := k / P; set i := k % P
      have hρ : ρ < T := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
      have hi : i < P := Nat.mod_lt _ (by omega)
      have hk_eq : ρ * P + i = k := by
        have := Nat.div_add_mod k P; rw [Nat.mul_comm] at this; exact this
      rcases hDdom (domWVert P cs ρ i 3 hρ hi (by omega)) with hmD | ⟨u, huD, hum⟩
      · exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmD, by rw [hblk_w, hk_eq]⟩⟩
      · obtain ⟨r, hr, rfl⟩ := forbidDomGraph_adj_twin hρ hi (Or.inl rfl) hum
        exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨huD, by rw [hblk_w, hk_eq]⟩⟩
  have hsum_le : ∑ b ∈ allBlks, (D.filter fun u => blkOf u = b).card ≤ D.card := by
    have hsub : D.filter (fun u => blkOf u ∈ allBlks) ⊆ D := Finset.filter_subset _ _
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := D.filter fun u => blkOf u ∈ allBlks) (t := allBlks) (f := blkOf)
      (fun u hu => (Finset.mem_filter.mp hu).2)
    have hcongr : ∑ b ∈ allBlks, ((D.filter fun u => blkOf u ∈ allBlks).filter fun u => blkOf u = b).card =
        ∑ b ∈ allBlks, (D.filter fun u => blkOf u = b).card := by
      refine Finset.sum_congr rfl fun b hb => ?_
      congr 1; ext u; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hb⟩, h.2⟩⟩
    rw [← hcongr, ← hfib]
    exact Finset.card_le_card hsub
  have hsum_ge : allBlks.card ≤ ∑ b ∈ allBlks, (D.filter fun u => blkOf u = b).card := by
    calc allBlks.card = ∑ _ ∈ allBlks, 1 := by simp
      _ ≤ ∑ b ∈ allBlks, (D.filter fun u => blkOf u = b).card := Finset.sum_le_sum hfiber_ge1
  have hsum_eq : ∑ b ∈ allBlks, (D.filter fun u => blkOf u = b).card = allBlks.card := by
    have hDle : D.card ≤ T * P + 2 := hDcard
    omega
  have hfiber_eq1 : ∀ b ∈ allBlks, (D.filter fun u => blkOf u = b).card = 1 := by
    intro b hb
    by_contra hne1
    have hge2 : 2 ≤ (D.filter fun u => blkOf u = b).card := by have := hfiber_ge1 b hb; omega
    have hrest : (allBlks.erase b).card ≤ ∑ b' ∈ allBlks.erase b, (D.filter fun u => blkOf u = b').card := by
      calc (allBlks.erase b).card = ∑ _ ∈ allBlks.erase b, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun b' hb' => hfiber_ge1 b' (Finset.mem_of_mem_erase hb')
    rw [← Finset.add_sum_erase _ _ hb] at hsum_eq
    rw [Finset.card_erase_of_mem hb] at hrest
    have hpos : 1 ≤ allBlks.card := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  have hno_none : ∀ u ∈ D, blkOf u ∈ allBlks := by
    intro u hu
    by_contra hnm
    have hstrict : (D.filter fun x => blkOf x ∈ allBlks).card < D.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun hEq => by
          have := hEq ▸ hu; exact hnm (Finset.mem_filter.mp this).2⟩)
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := D.filter fun x => blkOf x ∈ allBlks) (t := allBlks) (f := blkOf)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have hcongr : ∑ b ∈ allBlks, ((D.filter fun x => blkOf x ∈ allBlks).filter fun x => blkOf x = b).card =
        ∑ b ∈ allBlks, (D.filter fun x => blkOf x = b).card := by
      refine Finset.sum_congr rfl fun b hb => ?_
      congr 1; ext x; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hb⟩, h.2⟩⟩
    rw [hfib, hcongr, hsum_eq, hcard_blks] at hstrict
    have hDle : D.card ≤ T * P + 2 := hDcard
    omega
  have hg_nmem : ∀ (ρ : ℕ) (hρ : ρ < T), domGVert P cs ρ hρ ∉ D := fun ρ hρ hgD => by
    have hb := hno_none _ hgD
    rw [hblk_g ρ hρ] at hb
    rcases Finset.mem_union.mp hb with h | h
    · simp at h
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
  have hex_state : ∀ (ρ : Fin T) (i : Fin P),
      ∃ r : Fin 3, domWVert P cs ρ.val i.val r.val ρ.isLt i.isLt (by omega) ∈ D ∧
        ∀ (r' : ℕ) (hr' : r' < 5), domWVert P cs ρ.val i.val r' ρ.isLt i.isLt hr' ∈ D → r' = r.val := by
    intro ρ i
    have hk_lt : ρ.val * P + i.val < T * P := by
      have h1 : (ρ.val + 1) * P ≤ T * P := Nat.mul_le_mul_right P ρ.isLt
      rw [Nat.succ_mul] at h1; omega
    have hb_mem : some (1, ρ.val * P + i.val) ∈ allBlks :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ρ.val * P + i.val, Finset.mem_range.mpr hk_lt, rfl⟩)
    have h1 := hfiber_eq1 _ hb_mem
    have hsome3 : ∃ r : Fin 3, domWVert P cs ρ.val i.val r.val ρ.isLt i.isLt (by omega) ∈ D := by
      rcases hDdom (domWVert P cs ρ.val i.val 3 ρ.isLt i.isLt (by omega)) with h3D | ⟨u, huD, hu3⟩
      · rcases hDdom (domWVert P cs ρ.val i.val 4 ρ.isLt i.isLt (by omega)) with h4D | ⟨v, hvD, hv4⟩
        · exfalso
          have hm3 : domWVert P cs ρ.val i.val 3 ρ.isLt i.isLt (by omega) ∈
              D.filter (fun u => blkOf u = some (1, ρ.val * P + i.val)) :=
            Finset.mem_filter.mpr ⟨h3D, hblk_w ρ.val i.val 3 ρ.isLt i.isLt (by omega)⟩
          have hm4 : domWVert P cs ρ.val i.val 4 ρ.isLt i.isLt (by omega) ∈
              D.filter (fun u => blkOf u = some (1, ρ.val * P + i.val)) :=
            Finset.mem_filter.mpr ⟨h4D, hblk_w ρ.val i.val 4 ρ.isLt i.isLt (by omega)⟩
          have hEq := Finset.card_le_one.mp (le_of_eq h1) _ hm3 _ hm4
          have hval := congrArg Fin.val hEq; dsimp [domWVert] at hval; omega
        · obtain ⟨r, hr, rfl⟩ := forbidDomGraph_adj_twin ρ.isLt i.isLt (Or.inr rfl) hv4
          exact ⟨⟨r, hr⟩, hvD⟩
      · obtain ⟨r, hr, rfl⟩ := forbidDomGraph_adj_twin ρ.isLt i.isLt (Or.inl rfl) hu3
        exact ⟨⟨r, hr⟩, huD⟩
    obtain ⟨r, hrD⟩ := hsome3
    refine ⟨r, hrD, fun r' hr' hr'D => ?_⟩
    have hm1 : domWVert P cs ρ.val i.val r.val ρ.isLt i.isLt (by omega) ∈
        D.filter (fun u => blkOf u = some (1, ρ.val * P + i.val)) :=
      Finset.mem_filter.mpr ⟨hrD, hblk_w ρ.val i.val r.val ρ.isLt i.isLt (by omega)⟩
    have hm2 : domWVert P cs ρ.val i.val r' ρ.isLt i.isLt hr' ∈
        D.filter (fun u => blkOf u = some (1, ρ.val * P + i.val)) :=
      Finset.mem_filter.mpr ⟨hr'D, hblk_w ρ.val i.val r' ρ.isLt i.isLt hr'⟩
    have hEq := Finset.card_le_one.mp (le_of_eq h1) _ hm2 _ hm1
    have hval := congrArg Fin.val hEq; dsimp [domWVert] at hval; omega
  let state : Fin P → Fin T → Fin 3 := fun i ρ => Classical.choose (hex_state ρ i)
  have hstate_uniq : ∀ (i : Fin P) (ρ : Fin T) (r' : ℕ) (hr' : r' < 5),
      domWVert P cs ρ.val i.val r' ρ.isLt i.isLt hr' ∈ D → r' = (state i ρ).val :=
    fun i ρ => (Classical.choose_spec (hex_state ρ i)).2
  have hmono : ∀ (i : Fin P) (ρ : ℕ) (hρ : ρ + 1 < T),
      (state i ⟨ρ + 1, hρ⟩).val ≤ (state i ⟨ρ, by omega⟩).val := by
    intro i ρ hρ
    by_contra hgt
    have hcases : ((state i ⟨ρ, by omega⟩).val = 0 ∧ (state i ⟨ρ + 1, hρ⟩).val ≠ 0) ∨
        ((state i ⟨ρ, by omega⟩).val ≠ 2 ∧ (state i ⟨ρ + 1, hρ⟩).val = 2) := by omega
    rcases hcases with ⟨h0, hne0⟩ | ⟨hne2, h2⟩
    · rcases hDdom (domWVert P cs ρ i.val 2 (by omega) i.isLt (by omega)) with h2D | ⟨u, huD, hu2⟩
      · have := hstate_uniq i ⟨ρ, by omega⟩ 2 (by omega) h2D; omega
      · rcases forbidDomGraph_adj_w2 hρ i.isLt hu2 with rfl | rfl | rfl | rfl | rfl
        · have := hstate_uniq i ⟨ρ, by omega⟩ 1 (by omega) huD; omega
        · have := hstate_uniq i ⟨ρ, by omega⟩ 3 (by omega) huD; omega
        · have := hstate_uniq i ⟨ρ, by omega⟩ 4 (by omega) huD; omega
        · have := hstate_uniq i ⟨ρ + 1, hρ⟩ 0 (by omega) huD; omega
        · exact hg_nmem ρ (by omega) huD
    · rcases hDdom (domWVert P cs (ρ + 1) i.val 0 hρ i.isLt (by omega)) with h0D | ⟨u, huD, hu0⟩
      · have := hstate_uniq i ⟨ρ + 1, hρ⟩ 0 (by omega) h0D; omega
      · rcases forbidDomGraph_adj_w0 hρ i.isLt hu0 with rfl | rfl | rfl | rfl | rfl
        · have := hstate_uniq i ⟨ρ, by omega⟩ 2 (by omega) huD; omega
        · have := hstate_uniq i ⟨ρ + 1, hρ⟩ 1 (by omega) huD; omega
        · have := hstate_uniq i ⟨ρ + 1, hρ⟩ 3 (by omega) huD; omega
        · have := hstate_uniq i ⟨ρ + 1, hρ⟩ 4 (by omega) huD; omega
        · exact hg_nmem (ρ + 1) hρ huD
  -- Transitive monotonicity `ρ₁ ≤ ρ₂ → state i ρ₂ ≤ state i ρ₁`!
  have hmono_le : ∀ (i : Fin P) (ρ₁ ρ₂ : Fin T), ρ₁.val ≤ ρ₂.val →
      (state i ρ₂).val ≤ (state i ρ₁).val := by
    intro i ρ₁ ρ₂ hle
    obtain ⟨d, hd⟩ : ∃ d, ρ₂.val - ρ₁.val = d := ⟨ρ₂.val - ρ₁.val, rfl⟩
    induction d generalizing ρ₁ with
    | zero =>
        have hEq : ρ₁ = ρ₂ := Fin.ext (by omega)
        rw [hEq]
    | succ d ih =>
        have hρ2 := ρ₂.isLt
        have hstep := hmono i ρ₁.val (by omega)
        have hrest := ih ⟨ρ₁.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        exact hrest.trans hstep
  -- Pigeonhole over the `2 * P + 1` full passes using `exists_clean_round_multistate`!
  -- Define `passStart i p = (state i (p * cs.length))` and `passEnd i p = (state i ((p+1)*cs.length - 1))`
  -- Even simpler: map each `p : Fin (2 * P + 1)` to whether pass `p` has ANY drop
  -- `state i (p * M) ≠ state i (p * M + M - 1)`!
  let passVal : Fin P → Fin (2 * P + 1 + 1) → ℕ := fun i p =>
    if h : p.val * cs.length < T then 2 - (state i ⟨p.val * cs.length, h⟩).val else 2
  -- Actually directly count bad passes: each track `i` drops at most `2` times (`2 → 1 → 0`)!
  have hclean_pass : ∃ p : Fin (2 * P + 1), ∀ (i : Fin P) (m : Fin cs.length),
      state i ⟨p.val * cs.length + m.val, by
        have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
        rw [Nat.succ_mul] at this; omega⟩ =
      state i ⟨p.val * cs.length, by
        have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
        rw [Nat.succ_mul] at this; omega⟩ := by
    -- For each `i : Fin P`, at most 2 passes `p` have `state i (p*M + M - 1) < state i (p*M)`!
    let badP : Fin P → Finset (Fin (2 * P + 1)) := fun i =>
      Finset.univ.filter fun p =>
        (state i ⟨p.val * cs.length + (cs.length - 1), by
          have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
          rw [Nat.succ_mul] at this; omega⟩).val <
        (state i ⟨p.val * cs.length, by
          have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
          rw [Nat.succ_mul] at this; omega⟩).val
    have hbad_le2 : ∀ i : Fin P, (badP i).card ≤ 2 := by
      intro i
      -- Map each `p ∈ badP i` to `state i (p * M + M - 1) ∈ {0, 1}`: strictly decreasing, so injective!
      let f : Fin (2 * P + 1) → Fin 2 := fun p =>
        ⟨min 1 (state i ⟨p.val * cs.length + (cs.length - 1), by
          have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
          rw [Nat.succ_mul] at this; omega⟩).val, by omega⟩
      have hinj : Set.InjOn f (badP i) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hv := congrArg Fin.val hEq
        dsimp only [f] at hv
        have hle1 : (state i ⟨p₁.val * cs.length + (cs.length - 1), by
          have : (p₁.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₁.isLt
          rw [Nat.succ_mul] at this; omega⟩).val ≤ 1 := by
          have := (state i ⟨p₁.val * cs.length, by
            have : (p₁.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₁.isLt
            rw [Nat.succ_mul] at this; omega⟩).isLt; omega
        have hle2 : (state i ⟨p₂.val * cs.length + (cs.length - 1), by
          have : (p₂.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₂.isLt
          rw [Nat.succ_mul] at this; omega⟩).val ≤ 1 := by
          have := (state i ⟨p₂.val * cs.length, by
            have : (p₂.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₂.isLt
            rw [Nat.succ_mul] at this; omega⟩).isLt; omega
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hbetw : p₁.val * cs.length + (cs.length - 1) ≤ p₂.val * cs.length := by
            have : (p₁.val + 1) * cs.length ≤ p₂.val * cs.length :=
              Nat.mul_le_mul_right cs.length hlt
            rw [Nat.succ_mul] at this; omega
          have hm := hmono_le i ⟨p₁.val * cs.length + (cs.length - 1), by
              have : (p₁.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₁.isLt
              rw [Nat.succ_mul] at this; omega⟩
            ⟨p₂.val * cs.length, by
              have : (p₂.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₂.isLt
              rw [Nat.succ_mul] at this; omega⟩ hbetw
          omega
        · have hbetw : p₂.val * cs.length + (cs.length - 1) ≤ p₁.val * cs.length := by
            have : (p₂.val + 1) * cs.length ≤ p₁.val * cs.length :=
              Nat.mul_le_mul_right cs.length hgt
            rw [Nat.succ_mul] at this; omega
          have hm := hmono_le i ⟨p₂.val * cs.length + (cs.length - 1), by
              have : (p₂.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₂.isLt
              rw [Nat.succ_mul] at this; omega⟩
            ⟨p₁.val * cs.length, by
              have : (p₁.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p₁.isLt
              rw [Nat.succ_mul] at this; omega⟩ hbetw
          omega
      calc (badP i).card = ((badP i).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
        _ = 2 := Fintype.card_fin 2
    let allBad := Finset.univ.biUnion badP
    have hbad_lt : allBad.card < (Finset.univ : Finset (Fin (2 * P + 1))).card := by
      calc allBad.card ≤ ∑ i : Fin P, (badP i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ : Fin P, 2 := Finset.sum_le_sum fun i _ => hbad_le2 i
        _ = 2 * P := by simp [mul_comm]
        _ < 2 * P + 1 := by omega
        _ = (Finset.univ : Finset (Fin (2 * P + 1))).card := (Fintype.card_fin _).symm
    have hss : allBad ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun hEq => by rw [hEq] at hbad_lt; exact lt_irrefl _ hbad_lt⟩
    obtain ⟨p, _, hp_nm⟩ := Finset.exists_of_ssubset hss
    refine ⟨p, fun i m => ?_⟩
    have hnot_bad : p ∉ badP i := fun h => hp_nm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
    have hge_end : (state i ⟨p.val * cs.length, by
        have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
        rw [Nat.succ_mul] at this; omega⟩).val ≤
        (state i ⟨p.val * cs.length + (cs.length - 1), by
          have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
          rw [Nat.succ_mul] at this; omega⟩).val := by
      simp only [badP, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_bad
      exact hnot_bad
    have h1 := hmono_le i ⟨p.val * cs.length, by
        have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
        rw [Nat.succ_mul] at this; omega⟩
      ⟨p.val * cs.length + m.val, by
        have := m.isLt
        have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
        rw [Nat.succ_mul] at this; omega⟩ (by dsimp; omega)
    have h2 := hmono_le i ⟨p.val * cs.length + m.val, by
        have := m.isLt
        have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
        rw [Nat.succ_mul] at this; omega⟩
      ⟨p.val * cs.length + (cs.length - 1), by
        have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
        rw [Nat.succ_mul] at this; omega⟩ (by dsimp; have := m.isLt; omega)
    exact Fin.ext (by omega)
  obtain ⟨p, hp_const⟩ := hclean_pass
  let d : Fin P → Fin 3 := fun i =>
    state i ⟨p.val * cs.length, by
      have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
      rw [Nat.succ_mul] at this; omega⟩
  refine ⟨d, fun C hC => ?_⟩
  obtain ⟨mIdx, hmIdx, rfl⟩ := List.mem_iff_getElem.mp hC
  set ρ := p.val * cs.length + mIdx
  have hρ : ρ < T := by
    have : (p.val + 1) * cs.length ≤ T := Nat.mul_le_mul_right cs.length p.isLt
    rw [Nat.succ_mul] at this; omega
  rcases hDdom (domGVert P cs ρ hρ) with hgD | ⟨u, huD, hug⟩
  · exact absurd hgD (hg_nmem ρ hρ)
  · obtain ⟨i, hi, r, hr, pair, rfl, hpairC, hp1, hp2⟩ := forbidDomGraph_adj_gVert hcs hρ hug
    have hρmod : ρ % cs.length = mIdx := by
      dsimp only [ρ]
      rw [Nat.mul_comm p.val cs.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hmIdx]
    have hce : cs[ρ % cs.length]'(Nat.mod_lt _ hcs) = cs[mIdx]'hmIdx := by congr 1
    rw [hce] at hpairC
    have hst := hstate_uniq ⟨i, hi⟩ ⟨ρ, hρ⟩ r (by omega) huD
    have hpair_i : pair.1 = ⟨i, hi⟩ := Fin.ext hp1
    refine ⟨pair, hpairC, ?_⟩
    rw [hpair_i]
    have hconst := hp_const ⟨i, hi⟩ ⟨mIdx, hmIdx⟩
    intro hEq_c
    have hv := congrArg Fin.val hEq_c
    dsimp only [d] at hv
    rw [← hconst] at hv
    exact hp2 (hv.symm.trans hst.symm)

private theorem forbidDomGraph_domSet_mpr (P : ℕ) (hP : 1 ≤ P) (cs : List (BlockConstraint P 3))
    (hcs : 0 < cs.length) :
    (∃ d : Fin P → Fin 3, AvoidsAll d cs) →
      HasDomSet (forbidDomGraph P cs) (forbidDomTarget P cs) := by
  let T := domRounds P cs
  have hT : 0 < T := Nat.mul_pos (by omega) hcs
  let stride := 5 * P + 1
  have hstride : 0 < stride := by dsimp [stride]; omega
  rintro ⟨d, hd⟩
  let v0 : Fin (domNumV P cs) := ⟨0, by dsimp [domNumV]; omega⟩
  let v3 : Fin (domNumV P cs) := ⟨3, by dsimp [domNumV]; omega⟩
  let D : Finset (Fin (domNumV P cs)) :=
    {v0, v3} ∪ (Finset.univ : Finset (Fin T × Fin P)).image fun q =>
      domWVert P cs q.1.val q.2.val (d q.2).val q.1.isLt q.2.isLt (by omega)
  have hDcard : D.card ≤ forbidDomTarget P cs := by
    calc D.card ≤ ({v0, v3} : Finset _).card +
          ((Finset.univ : Finset (Fin T × Fin P)).image fun q =>
            domWVert P cs q.1.val q.2.val (d q.2).val q.1.isLt q.2.isLt (by omega)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + (Finset.univ : Finset (Fin T × Fin P)).card :=
          Nat.add_le_add (Finset.card_insert_le _ _ |>.trans (by simp)) Finset.card_image_le
      _ = forbidDomTarget P cs := by
          simp [Fintype.card_prod, Fintype.card_fin, forbidDomTarget, T]; omega
  refine ⟨D, hDcard, fun v => ?_⟩
  have h0D : v0 ∈ D := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have h3D : v3 ∈ D := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hwD : ∀ (ρ : Fin T) (i : Fin P),
      domWVert P cs ρ.val i.val (d i).val ρ.isLt i.isLt (by omega) ∈ D := fun ρ i =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(ρ, i), Finset.mem_univ _, rfl⟩)
  have hdom_w : ∀ (ρ i r : ℕ) (hρ : ρ < T) (hi : i < P) (hr : r < 5),
      domWVert P cs ρ i r hρ hi hr ∈ D ∨
      ∃ u ∈ D, (forbidDomGraph P cs).adj u (domWVert P cs ρ i r hρ hi hr) = true := by
    intro ρ i r hρ hi hr
    set di := (d ⟨i, hi⟩).val
    have hdi_lt : di < 3 := (d ⟨i, hi⟩).isLt
    by_cases htwin : r = 3 ∨ r = 4
    · right
      refine ⟨domWVert P cs ρ i di hρ hi (by omega), hwD ⟨ρ, hρ⟩ ⟨i, hi⟩, ?_⟩
      dsimp only [forbidDomGraph]
      have hne : domWVert P cs ρ i di hρ hi (by omega) ≠ domWVert P cs ρ i r hρ hi hr := fun h => by
        have := congrArg Fin.val h; dsimp [domWVert] at this; omega
      simp only [hne, ↓reduceIte, Bool.or_eq_true]
      left; exact forbidDomDir_wVert_same_track hρ hi (by omega) hr (Or.inr (Or.inr ⟨hdi_lt, htwin⟩))
    · by_cases hreq : r = di
      · left; subst hreq; exact hwD ⟨ρ, hρ⟩ ⟨i, hi⟩
      · by_cases hadj1 : (di = 0 ∧ r = 1) ∨ (di = 1 ∧ r = 2) ∨ (r = 0 ∧ di = 1) ∨ (r = 1 ∧ di = 2)
        · right
          refine ⟨domWVert P cs ρ i di hρ hi (by omega), hwD ⟨ρ, hρ⟩ ⟨i, hi⟩, ?_⟩
          dsimp only [forbidDomGraph]
          have hne : domWVert P cs ρ i di hρ hi (by omega) ≠ domWVert P cs ρ i r hρ hi hr := fun h => by
            have := congrArg Fin.val h; dsimp [domWVert] at this; omega
          simp only [hne, ↓reduceIte, Bool.or_eq_true]
          rcases hadj1 with h | h | h | h
          · left; exact forbidDomDir_wVert_same_track hρ hi (by omega) hr (Or.inl h)
          · left; exact forbidDomDir_wVert_same_track hρ hi (by omega) hr (Or.inr (Or.inl h))
          · right; exact forbidDomDir_wVert_same_track hρ hi hr (by omega) (Or.inl h)
          · right; exact forbidDomDir_wVert_same_track hρ hi hr (by omega) (Or.inr (Or.inl h))
        · have hfar : (r = 2 ∧ di = 0) ∨ (r = 0 ∧ di = 2) := by omega
          rcases hfar with ⟨hr2, hdi0⟩ | ⟨hr0, hdi2⟩
          · right
            by_cases hnext : ρ + 1 < T
            · refine ⟨domWVert P cs (ρ + 1) i 0 hnext hi (by omega), ?_, ?_⟩
              · have hw := hwD ⟨ρ + 1, hnext⟩ ⟨i, hi⟩
                convert hw using 1
                apply Fin.ext; dsimp [domWVert]; dsimp only [di] at hdi0; omega
              · dsimp only [forbidDomGraph]
                have hne : domWVert P cs (ρ + 1) i 0 hnext hi (by omega) ≠
                    domWVert P cs ρ i r hρ hi hr := fun h => by
                  have := congrArg Fin.val h; dsimp [domWVert] at this
                  rw [Nat.succ_mul] at this; omega
                simp only [hne, ↓reduceIte, Bool.or_eq_true]
                right; subst hr2; exact forbidDomDir_wVert_cross hnext hi
            · refine ⟨v3, h3D, ?_⟩
              dsimp only [forbidDomGraph]
              have hne : v3 ≠ domWVert P cs ρ i r hρ hi hr := fun h => by
                have := congrArg Fin.val h; dsimp [v3, domWVert] at this; omega
              simp only [hne, ↓reduceIte, Bool.or_eq_true]
              left; unfold forbidDomDir; dsimp only [v3, domWVert]
              have hρT : ρ = domRounds P cs - 1 := by dsimp [T] at hρ hnext; omega
              simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq, hρT]
              right; right; exact ⟨hT, by omega, by omega, by omega⟩
          · right
            by_cases hρ0 : ρ = 0
            · refine ⟨v0, h0D, ?_⟩
              dsimp only [forbidDomGraph]
              have hne : v0 ≠ domWVert P cs ρ i r hρ hi hr := fun h => by
                have := congrArg Fin.val h; dsimp [v0, domWVert] at this; omega
              simp only [hne, ↓reduceIte, Bool.or_eq_true]
              left; unfold forbidDomDir; dsimp only [v0, domWVert]
              simp only [↓reduceIte, decide_eq_true_eq, hρ0, Nat.zero_mul, Nat.add_zero]
              right; right; exact ⟨hT, by omega, by omega, by omega⟩
            · have hρp : ρ - 1 + 1 < T := by omega
              refine ⟨domWVert P cs (ρ - 1) i 2 (by omega) hi (by omega), ?_, ?_⟩
              · have hw := hwD ⟨ρ - 1, by omega⟩ ⟨i, hi⟩
                convert hw using 1
                apply Fin.ext; dsimp [domWVert]; dsimp only [di] at hdi2; omega
              · dsimp only [forbidDomGraph]
                have hne : domWVert P cs (ρ - 1) i 2 (by omega) hi (by omega) ≠
                    domWVert P cs ρ i r hρ hi hr := fun h => by
                  have := congrArg Fin.val h; dsimp [domWVert] at this
                  have h1 : (ρ - 1 + 1) * (5 * P + 1) = ρ * (5 * P + 1) := by congr 1; omega
                  rw [Nat.succ_mul] at h1; omega
                simp only [hne, ↓reduceIte, Bool.or_eq_true]
                left; subst hr0
                have hEqw : domWVert P cs ρ i 0 hρ hi hr =
                    domWVert P cs (ρ - 1 + 1) i 0 hρp hi (by omega) := by
                  apply Fin.ext; dsimp [domWVert]
                  have h1 : ρ - 1 + 1 = ρ := by omega
                  rw [h1]
                rw [hEqw]; exact forbidDomDir_wVert_cross hρp hi
  have hdom_g : ∀ (ρ : ℕ) (hρ : ρ < T),
      ∃ u ∈ D, (forbidDomGraph P cs).adj u (domGVert P cs ρ hρ) = true := fun ρ hρ => by
    have hm_lt : ρ % cs.length < cs.length := Nat.mod_lt _ hcs
    obtain ⟨pair, hpairC, hpairNe⟩ := hd (cs[ρ % cs.length]'hm_lt) (List.getElem_mem hm_lt)
    refine ⟨domWVert P cs ρ pair.1.val (d pair.1).val hρ pair.1.isLt (by omega),
      hwD ⟨ρ, hρ⟩ pair.1, ?_⟩
    dsimp only [forbidDomGraph]
    have hne : domWVert P cs ρ pair.1.val (d pair.1).val hρ pair.1.isLt (by omega) ≠
        domGVert P cs ρ hρ := fun h => by
      have := congrArg Fin.val h; dsimp [domWVert, domGVert] at this
      have := pair.1.isLt; have := (d pair.1).isLt; omega
    simp only [hne, ↓reduceIte, Bool.or_eq_true]
    left
    exact forbidDomDir_wVert_guard hcs hρ pair.1.isLt (d pair.1).isLt pair hpairC rfl
      (fun h => hpairNe (Fin.ext h.symm))
  by_cases hv0 : v.val = 0
  · left; exact (Fin.ext hv0 : v = v0) ▸ h0D
  · by_cases hv12 : v.val = 1 ∨ v.val = 2
    · right; refine ⟨v0, h0D, ?_⟩
      dsimp only [forbidDomGraph]
      have hne : v0 ≠ v := fun h => hv0 (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, Bool.or_eq_true]; left
      dsimp only [forbidDomDir, v0]
      simp only [↓reduceIte, decide_eq_true_eq]
      rcases hv12 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
    · by_cases hv3 : v.val = 3
      · left; exact (Fin.ext hv3 : v = v3) ▸ h3D
      · by_cases hv45 : v.val = 4 ∨ v.val = 5
        · right; refine ⟨v3, h3D, ?_⟩
          dsimp only [forbidDomGraph]
          have hne : v3 ≠ v := fun h => hv3 (congrArg Fin.val h).symm
          simp only [hne, ↓reduceIte, Bool.or_eq_true]; left
          dsimp only [forbidDomDir, v3]
          simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq]
          rcases hv45 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
        · have hv6 : 6 ≤ v.val := by omega
          set ρ := (v.val - 6) / stride; set loc := (v.val - 6) % stride
          have hρ : ρ < T := Nat.div_lt_of_lt_mul (by
            have hlt : v.val < 6 + domRounds P cs * (5 * P + 1) := v.isLt
            have hcomm : domRounds P cs * (5 * P + 1) = (5 * P + 1) * domRounds P cs :=
              Nat.mul_comm _ _
            dsimp only [T, stride]; omega)
          have hdm : ρ * stride + loc = v.val - 6 := by
            dsimp only [ρ, loc]; rw [Nat.mul_comm]; exact Nat.div_add_mod (v.val - 6) stride
          by_cases hlt5 : loc < 5 * P
          · have hi : loc / 5 < P := by omega
            have hvEq : v = domWVert P cs ρ (loc / 5) (loc % 5) hρ hi (by omega) :=
              Fin.ext (by dsimp [domWVert, stride] at hdm ⊢; omega)
            exact hvEq ▸ hdom_w ρ (loc / 5) (loc % 5) hρ hi (by omega)
          · have hloc_eq : loc = 5 * P := by
              have : loc < stride := Nat.mod_lt _ hstride; dsimp [stride] at this; omega
            have hvEq : v = domGVert P cs ρ hρ :=
              Fin.ext (by dsimp [domGVert, stride] at hdm ⊢; omega)
            exact Or.inr (hvEq ▸ hdom_g ρ hρ)

/-- **Exact Dominating-Set Equivalence for `forbidDomGraph`:**
`HasDomSet (forbidDomGraph P cs) (forbidDomTarget P cs) ↔ ∃ d : Fin P → Fin 3, AvoidsAll d cs`
for any `P ≥ 1` and nonempty list of `BlockConstraint P 3` constraints `cs`. -/
theorem forbidDomGraph_domSet_iff (P : ℕ) (hP : 1 ≤ P) (cs : List (BlockConstraint P 3))
    (hcs : 0 < cs.length) :
    HasDomSet (forbidDomGraph P cs) (forbidDomTarget P cs) ↔
      ∃ d : Fin P → Fin 3, AvoidsAll d cs :=
  ⟨forbidDomGraph_domSet_mp P hP cs hcs, forbidDomGraph_domSet_mpr P hP cs hcs⟩

/-- Full LMS base-`3` block-encoded `k`-SAT → Pathwidth-`⌈n/b⌉*g + 6` Dominating Set reduction. -/
noncomputable def lmsDomReduce {k : ℕ} (b g : ℕ) (hb : 1 ≤ b) (x : (kSAT k).Inst) : PWDomSetInst :=
  if (∅ : Clause x.1) ∈ x.2.1 then ⟨1, unitEmptyGraph, 0⟩
  else if x.1 = 0 ∨ cnfToBlockConstraints 3 b g (by omega) hb x.2.1 = [] then
    ⟨1, unitEmptyGraph, 1⟩
  else
    let P := numBlocks x.1 b * g
    let cs := cnfToBlockConstraints 3 b g (by omega) hb x.2.1
    ⟨domNumV P cs, forbidDomGraph P cs, forbidDomTarget P cs⟩

private theorem lmsDomReduce_eq_emptyClause {k : ℕ} (b g : ℕ) (hb : 1 ≤ b) (x : (kSAT k).Inst)
    (h : (∅ : Clause x.1) ∈ x.2.1) : lmsDomReduce b g hb x = ⟨1, unitEmptyGraph, 0⟩ := by
  unfold lmsDomReduce; simp [h]

private theorem lmsDomReduce_eq_triv {k : ℕ} (b g : ℕ) (hb : 1 ≤ b) (x : (kSAT k).Inst)
    (h1 : (∅ : Clause x.1) ∉ x.2.1)
    (h2 : x.1 = 0 ∨ cnfToBlockConstraints 3 b g (by omega) hb x.2.1 = []) :
    lmsDomReduce b g hb x = ⟨1, unitEmptyGraph, 1⟩ := by
  unfold lmsDomReduce; simp [h1, h2]

private theorem lmsDomReduce_eq_main {k : ℕ} (b g : ℕ) (hb : 1 ≤ b) (x : (kSAT k).Inst)
    (h1 : (∅ : Clause x.1) ∉ x.2.1) (h2 : x.1 ≠ 0)
    (h3 : cnfToBlockConstraints 3 b g (by omega) hb x.2.1 ≠ []) :
    lmsDomReduce b g hb x =
      ⟨domNumV (numBlocks x.1 b * g) (cnfToBlockConstraints 3 b g (by omega) hb x.2.1),
        forbidDomGraph (numBlocks x.1 b * g) (cnfToBlockConstraints 3 b g (by omega) hb x.2.1),
        forbidDomTarget (numBlocks x.1 b * g) (cnfToBlockConstraints 3 b g (by omega) hb x.2.1)⟩ := by
  unfold lmsDomReduce; simp [h1, h2, h3]

/-- **LMS '11/'18 `(3 - ε)^{pw}` Dominating Set Lower Bound under `SETH`:**
Assuming `SETH M` and polynomial-time implementability of `lmsDomReduce` in `M`, no algorithm in
`M` decides `pwDomSetProblem` in time `O^*((num / den)^{pw})` for any rational `num / den < 3`. -/
theorem not_inBaseTime_pwDomSet_of_seth {M : TimeModel} (hseth : SETH M)
    (himpl : ∀ (k b g : ℕ) (hb : 1 ≤ b), ∃ U Ku cu,
      (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
      M.Computes (fun x => [lmsDomReduce b g hb x]) U)
    {num den : ℕ} (hden : 1 ≤ den) (hlt : num < 3 * den) :
    ¬ InBaseTime M pwDomSetProblem num den := by
  refine not_inBaseTime_of_block_pw_reduction (q := 3) (by omega) hseth ?_ hden hlt
  intro k b g hb hg h2b
  have hb1 : 1 ≤ b := by omega
  let Cparam := b * g + 6 * b
  let Ssize := 20 * (g + 1) ^ 2 * (3 ^ g + (2 ^ b) ^ k + 1)
  refine ⟨Cparam, Ssize, 3, lmsDomReduce b g hb1, ?_, ?_, ?_, himpl k b g hb1⟩
  · -- Correctness.
    intro x
    by_cases hemp : (∅ : Clause x.1) ∈ x.2.1
    · rw [lmsDomReduce_eq_emptyClause b g hb1 x hemp]
      dsimp only [kSAT, pwDomSetProblem]
      constructor
      · rintro ⟨α, hα⟩; obtain ⟨_, hm, _⟩ := hα ∅ hemp; exact False.elim (Finset.notMem_empty _ hm)
      · rintro ⟨D, hDc, hDd⟩
        have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
        rcases hDd ⟨0, by omega⟩ with h | ⟨u, hu, _⟩
        · simp [hD0] at h
        · simp [hD0] at hu
    · by_cases htriv : x.1 = 0 ∨ cnfToBlockConstraints 3 b g (by omega) hb1 x.2.1 = []
      · rw [lmsDomReduce_eq_triv b g hb1 x hemp htriv]
        dsimp only [kSAT, pwDomSetProblem]
        have hdom1 : HasDomSet unitEmptyGraph 1 :=
          ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩
        have hsat : Satisfiable x.2.1 := by
          rcases htriv with hn0 | hnil
          · refine ⟨fun v => False.elim (by have := v.isLt; omega), fun C hC => ?_⟩
            exfalso
            have hCne : C ≠ ∅ := fun h => hemp (h ▸ hC)
            obtain ⟨ℓ, _⟩ := Finset.nonempty_iff_ne_empty.mpr hCne
            have := ℓ.var.isLt; omega
          · rw [cnfToBlockConstraints_spec 3 b g (by omega) hb1 h2b x.2.1 hemp, hnil]
            exact ⟨fun _ => ⟨0, by omega⟩, fun _ h => nomatch h⟩
        exact ⟨fun _ => hdom1, fun _ => hsat⟩
      · push Not at htriv
        rw [lmsDomReduce_eq_main b g hb1 x hemp htriv.1 htriv.2]
        dsimp only [kSAT, pwDomSetProblem]
        have hBpos : 1 ≤ numBlocks x.1 b := by
          unfold numBlocks
          have : b ≤ x.1 + b - 1 := by omega
          exact Nat.div_pos this (by omega)
        have hPpos : 1 ≤ numBlocks x.1 b * g := Nat.mul_pos hBpos hg
        have hcspos : 0 < (cnfToBlockConstraints 3 b g (by omega) hb1 x.2.1).length :=
          List.length_pos_of_ne_nil htriv.2
        rw [forbidDomGraph_domSet_iff _ hPpos _ hcspos]
        exact cnfToBlockConstraints_spec 3 b g (by omega) hb1 h2b x.2.1 hemp
  · -- Pathwidth bound `b * pw ≤ g * n + Cparam`.
    intro x
    by_cases hemp : (∅ : Clause x.1) ∈ x.2.1
    · rw [lmsDomReduce_eq_emptyClause b g hb1 x hemp]
      dsimp only [pwDomSetProblem]
      have hpw : pathWidth (simpleGraphToHypergraph unitEmptyGraph) = 0 := by
        have := pathWidth_le_of_hasPathWidth
          (intervalPathDecomp_width_le unitEmptyGraph 1 (by omega) (fun _ => 0) (fun _ => 0)
            (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ h => by simp [unitEmptyGraph] at h) 1
            (fun _ _ => (List.length_filter_le _ _).trans (by simp)) |>
            fun hw => ⟨intervalPathDecomp unitEmptyGraph 1 (by omega) (fun _ => 0) (fun _ => 0)
              (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ h => by simp [unitEmptyGraph] at h), hw⟩)
        omega
      rw [hpw, Nat.mul_zero]; exact Nat.zero_le _
    · by_cases htriv : x.1 = 0 ∨ cnfToBlockConstraints 3 b g (by omega) hb1 x.2.1 = []
      · rw [lmsDomReduce_eq_triv b g hb1 x hemp htriv]
        dsimp only [pwDomSetProblem]
        have hpw : pathWidth (simpleGraphToHypergraph unitEmptyGraph) ≤ 0 :=
          pathWidth_le_of_hasPathWidth
            ⟨intervalPathDecomp unitEmptyGraph 1 (by omega) (fun _ => 0) (fun _ => 0)
              (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ h => by simp [unitEmptyGraph] at h),
              (intervalPathDecomp_width_le unitEmptyGraph 1 (by omega) (fun _ => 0) (fun _ => 0)
                (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ h => by simp [unitEmptyGraph] at h) 1
                (fun _ _ => (List.length_filter_le _ _).trans (by simp)))⟩
        have : b * pathWidth (simpleGraphToHypergraph unitEmptyGraph) = 0 := by
          rw [Nat.le_zero.mp hpw, Nat.mul_zero]
        rw [this]; exact Nat.zero_le _
      · push Not at htriv
        rw [lmsDomReduce_eq_main b g hb1 x hemp htriv.1 htriv.2]
        dsimp only [pwDomSetProblem]
        have hBpos : 1 ≤ numBlocks x.1 b := by
          unfold numBlocks; exact Nat.div_pos (by omega) (by omega)
        have hPpos : 1 ≤ numBlocks x.1 b * g := Nat.mul_pos hBpos hg
        have hcspos : 0 < (cnfToBlockConstraints 3 b g (by omega) hb1 x.2.1).length :=
          List.length_pos_of_ne_nil htriv.2
        have hpw : pathWidth (simpleGraphToHypergraph _) ≤ numBlocks x.1 b * g + 6 :=
          pathWidth_le_of_hasPathWidth (forbidDomGraph_hasPathWidth _ hPpos _ hcspos)
        have hB : b * numBlocks x.1 b ≤ x.1 + b := mul_numBlocks_le x.1 b
        have h1 : b * (numBlocks x.1 b * g) = (b * numBlocks x.1 b) * g := by ring
        have h2 : (b * numBlocks x.1 b) * g ≤ (x.1 + b) * g := Nat.mul_le_mul_right g hB
        dsimp only [Cparam]; nlinarith
  · -- Polynomial (cubic) size bound.
    intro x
    set s := (kSAT k).size x + 1
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hs3 : 1 ≤ s ^ 3 := Nat.one_le_pow 3 s hs1
    have hS3 : 3 ≤ Ssize := by
      dsimp only [Ssize]
      have h1 : 1 ≤ (g + 1) ^ 2 := by nlinarith
      have h2 : 1 ≤ 3 ^ g + (2 ^ b) ^ k + 1 := Nat.succ_pos _
      nlinarith
    have hSm : Ssize ≤ Ssize * s ^ 3 := Nat.le_mul_of_pos_right Ssize hs3
    by_cases hemp : (∅ : Clause x.1) ∈ x.2.1
    · rw [lmsDomReduce_eq_emptyClause b g hb1 x hemp]
      dsimp only [pwDomSetProblem]; omega
    · by_cases htriv : x.1 = 0 ∨ cnfToBlockConstraints 3 b g (by omega) hb1 x.2.1 = []
      · rw [lmsDomReduce_eq_triv b g hb1 x hemp htriv]
        dsimp only [pwDomSetProblem]; omega
      · push Not at htriv
        rw [lmsDomReduce_eq_main b g hb1 x hemp htriv.1 htriv.2]
        dsimp only [pwDomSetProblem, domNumV, forbidDomTarget, domRounds]
        set P := numBlocks x.1 b * g
        set M := (cnfToBlockConstraints 3 b g (by omega) hb1 x.2.1).length
        have hB_le : numBlocks x.1 b ≤ s := by
          have h1 : b * numBlocks x.1 b ≤ x.1 + b := mul_numBlocks_le x.1 b
          have h2 : numBlocks x.1 b ≤ x.1 + 1 := by nlinarith
          dsimp [s, kSAT]; omega
        have hphi_le : x.2.1.card ≤ s := by dsimp [s, kSAT]; omega
        have hP_le : P ≤ g * s := by dsimp [P]; have := Nat.mul_le_mul_right g hB_le; linarith
        have hM_raw := (cnfToBlockConstraints_size_bounds 3 b g (by omega) hb1 x.2.1 x.2.2).1
        have hM_le : M ≤ (3 ^ g + (2 ^ b) ^ k) * s := by
          have h1 : numBlocks x.1 b * 3 ^ g ≤ s * 3 ^ g := Nat.mul_le_mul_right _ hB_le
          have h2 : x.2.1.card * (2 ^ b) ^ k ≤ s * (2 ^ b) ^ k := Nat.mul_le_mul_right _ hphi_le
          nlinarith
        have h1 : 2 * P + 1 ≤ 3 * (g + 1) * s := by nlinarith
        have h2 : 6 * P + 1 ≤ 7 * (g + 1) * s := by nlinarith
        have h3 : (2 * P + 1) * M * (6 * P + 1) ≤
            (3 * (g + 1) * s) * ((3 ^ g + (2 ^ b) ^ k) * s) * (7 * (g + 1) * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 hM_le) h2
        -- Note `6 + (2P+1)*M*(5P+1) + (2P+1)*M*P + 2 + 1 = 9 + (2P+1)*M*(6P+1)`.
        have hsum_eq : 6 + (2 * P + 1) * M * (5 * P + 1) + ((2 * P + 1) * M * P + 2) + 1 =
            9 + (2 * P + 1) * M * (6 * P + 1) := by ring
        have hrhs : (3 * (g + 1) * s) * ((3 ^ g + (2 ^ b) ^ k) * s) * (7 * (g + 1) * s) + 9 ≤
            (21 * (g + 1) ^ 2 * (3 ^ g + (2 ^ b) ^ k) + 9) * s ^ 3 := by
          have : (3 * (g + 1) * s) * ((3 ^ g + (2 ^ b) ^ k) * s) * (7 * (g + 1) * s) =
              21 * (g + 1) ^ 2 * (3 ^ g + (2 ^ b) ^ k) * s ^ 3 := by ring
          nlinarith
        -- Wait: `Ssize = 20 * ...` vs `21 * ...`: strengthen `h1`/`h2` using `2 * P + 1 ≤ 2 * (g + 1) * s`!
        have h1' : 2 * P + 1 ≤ 2 * (g + 1) * s := by nlinarith
        have h2' : 6 * P + 1 ≤ 6 * (g + 1) * s := by nlinarith
        have h3' : (2 * P + 1) * M * (6 * P + 1) ≤
            (2 * (g + 1) * s) * ((3 ^ g + (2 ^ b) ^ k) * s) * (6 * (g + 1) * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1' hM_le) h2'
        have hrhs' : (2 * (g + 1) * s) * ((3 ^ g + (2 ^ b) ^ k) * s) * (6 * (g + 1) * s) =
            12 * (g + 1) ^ 2 * (3 ^ g + (2 ^ b) ^ k) * s ^ 3 := by ring
        rw [hsum_eq]; dsimp only [Ssize]; nlinarith

/-! ## Section 2: `CKN '18` Undirected Hamiltonian Cycle `(2 + √2 - ε)^{pw}` Sharpness Guard
& Choice-Free `decide` Finite Witnesses -/

/-- A cyclic permutation `π : Equiv.Perm (Fin N)` is an undirected Hamiltonian cycle of `G` (`N ≥ 3`)
when consecutive vertices `(π i, π ((i + 1) % N))` are adjacent in `G`. -/
def IsHamCycle {N : ℕ} (G : SimpleGraphSpec N) (π : Equiv.Perm (Fin N)) : Prop :=
  3 ≤ N ∧ ∀ i : Fin N,
    G.adj (π i) (π ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
      subst h; exact i.elim0)⟩) = true

/-- Existence of an undirected Hamiltonian cycle in `G`. -/
def HasHamCycle {N : ℕ} (G : SimpleGraphSpec N) : Prop :=
  ∃ π : Equiv.Perm (Fin N), IsHamCycle G π

/-- Decidability of `IsHamCycle G π` and `HasHamCycle G` on finite graphs. -/
instance instDecidableIsHamCycle {N : ℕ} (G : SimpleGraphSpec N) (π : Equiv.Perm (Fin N)) :
    Decidable (IsHamCycle G π) := by
  unfold IsHamCycle; infer_instance

/-- Decidability of `HasHamCycle G` via finite search over `Equiv.Perm (Fin N)`. -/
instance instDecidableHasHamCycle {N : ℕ} (G : SimpleGraphSpec N) :
    Decidable (HasHamCycle G) := by
  unfold HasHamCycle; infer_instance

/-- Undirected Hamiltonian Cycle parameterized by pathwidth (`pwHamCycleProblem`). -/
noncomputable def pwHamCycleProblem : ParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N
  param x := pathWidth (simpleGraphToHypergraph x.2)
  size x := x.1
  Yes x := HasHamCycle x.2

/-- Exact rational predicate `num / den < 2 + √2` over `ℕ` (zero real-number axioms):
`1 ≤ den` and either `num ≤ 2 * den` or `(num - 2 * den) ^ 2 < 2 * den ^ 2`. -/
def LtTwoPlusSqrtTwo (num den : ℕ) : Prop :=
  1 ≤ den ∧ (num ≤ 2 * den ∨ (num - 2 * den) ^ 2 < 2 * den ^ 2)

/-- Exact rational predicate `2 + √2 < num / den` over `ℕ`:
`1 ≤ den`, `2 * den < num`, and `2 * den ^ 2 < (num - 2 * den) ^ 2`. -/
def GtTwoPlusSqrtTwo (num den : ℕ) : Prop :=
  1 ≤ den ∧ 2 * den < num ∧ 2 * den ^ 2 < (num - 2 * den) ^ 2

/-- Decidability of `LtTwoPlusSqrtTwo` and `GtTwoPlusSqrtTwo`. -/
instance instDecidableLtTwoPlusSqrtTwo (num den : ℕ) : Decidable (LtTwoPlusSqrtTwo num den) := by
  unfold LtTwoPlusSqrtTwo; infer_instance

/-- Decidability of `GtTwoPlusSqrtTwo`. -/
instance instDecidableGtTwoPlusSqrtTwo (num den : ℕ) : Decidable (GtTwoPlusSqrtTwo num den) := by
  unfold GtTwoPlusSqrtTwo; infer_instance

/-- `CKN '18` Pell–Lucas state-packing recurrence `(a_t, b_t)` satisfying `(2 + √2)^t = a_t + b_t √2`:
`a_0 = 1, b_0 = 0`, `a_{t+1} = 2 a_t + 2 b_t`, `b_{t+1} = a_t + 2 b_t`. -/
def cknPellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | t + 1 =>
      let p := cknPellPair t
      (2 * p.1 + 2 * p.2, p.1 + 2 * p.2)

/-- `a_t`: integer-part sequence `1, 2, 6, 20, 68, 232, ...` of `(2 + √2)^t` (`CKN '18` packing). -/
def cknPellA (t : ℕ) : ℕ := (cknPellPair t).1

/-- `b_t`: `√2`-coefficient sequence `0, 1, 4, 14, 48, 164, ...` of `(2 + √2)^t`. -/
def cknPellB (t : ℕ) : ℕ := (cknPellPair t).2

/-- Exact Pell–Lucas norm identity: `a_t ^ 2 - 2 * b_t ^ 2 = 2 ^ t` over `ℤ` for all `t`. -/
theorem cknPell_norm_eq : ∀ t : ℕ,
    (cknPellA t : ℤ) ^ 2 - 2 * (cknPellB t : ℤ) ^ 2 = (2 : ℤ) ^ t
  | 0 => by simp [cknPellA, cknPellB, cknPellPair]
  | t + 1 => by
      have ih := cknPell_norm_eq t
      simp only [cknPellA, cknPellB, cknPellPair] at ih ⊢
      push_cast
      rw [pow_succ]
      ring_nf at ih ⊢
      linarith

/-- Lower growth bound `3 ^ t ≤ 2 * cknPellA t` for all `t` (in fact `a_{t+1} ≥ 3 a_t` for `t ≥ 1`). -/
theorem three_pow_le_two_mul_cknPellA : ∀ t : ℕ, 3 ^ t ≤ 2 * cknPellA t
  | 0 => by simp [cknPellA, cknPellPair]
  | 1 => by simp [cknPellA, cknPellPair]
  | t + 2 => by
      have ih := three_pow_le_two_mul_cknPellA (t + 1)
      have hba : 2 * cknPellB (t + 1) ≥ cknPellA (t + 1) := by
        -- Prove `a_s ≤ 2 b_s` for all `s ≥ 1` directly from `cknPellPair`!
        have hstep : ∀ s : ℕ, cknPellA (s + 1) ≤ 2 * cknPellB (s + 1) := fun s => by
          simp only [cknPellA, cknPellB, cknPellPair]; omega
        exact hstep t
      have hrec : cknPellA (t + 2) = 2 * cknPellA (t + 1) + 2 * cknPellB (t + 1) := rfl
      rw [pow_succ]
      omega

/-- **Elementary `CKN '18` `(2 + √2 - ε)` Block-Packing Parameter Existence Lemma:**
For EVERY rational base `num / den < 2 + √2` (`LtTwoPlusSqrtTwo num den`), there exist integers
`b ≥ 2`, `g ≥ 1` such that `2 ^ b ≤ cknPellA g` and
`num ^ (g * b) ≤ den ^ (g * b) * 2 ^ ((b - 1) * b)`. -/
theorem exists_ckn18_block_params {num den : ℕ} (hlt : LtTwoPlusSqrtTwo num den) :
    ∃ b g : ℕ, 2 ≤ b ∧ 1 ≤ g ∧ 2 ^ b ≤ cknPellA g ∧
      num ^ (g * b) ≤ den ^ (g * b) * 2 ^ ((b - 1) * b) := by
  obtain ⟨hden, hle2 | hsq⟩ := hlt
  · -- `num ≤ 2 * den < 3 * den`: use `q = 3` (since `3^g ≤ 2 * cknPellA g`, even simpler:
    -- `num / den ≤ 2 < 2 + √2`, and `cknPellA 3 = 20 ≥ 16 = 2^4`, `2^3 = 8 ≤ 20`!).
    -- Pick `g = 3`, `b = 4`: `2^4 = 16 ≤ 20 = cknPellA 3` and `(2)^12 = 2^12 ≤ 2^((4-1)*4) = 2^12`!
    refine ⟨4, 3, by omega, by omega, by decide, ?_⟩
    calc num ^ (3 * 4) ≤ (2 * den) ^ (3 * 4) := Nat.pow_le_pow_left hle2 _
      _ = den ^ (3 * 4) * 2 ^ ((4 - 1) * 4) := by rw [mul_pow]; ring
  · -- Main regime: `2 * den < num` and `r = num - 2 * den` satisfies `r^2 < 2 * den^2`.
    by_cases hnum2 : num ≤ 2 * den
    · refine ⟨4, 3, by omega, by omega, by decide, ?_⟩
      calc num ^ (3 * 4) ≤ (2 * den) ^ (3 * 4) := Nat.pow_le_pow_left hnum2 _
        _ = den ^ (3 * 4) * 2 ^ ((4 - 1) * 4) := by rw [mul_pow]; ring
    · set r := num - 2 * den
      have hnum_eq : num = 2 * den + r := by omega
      have hM : 1 ≤ 2 * r + 2 := by omega
      set M := 2 * r + 2
      set num' := M * num + 1
      set den' := M * den
      set r' := M * r + 1
      have hnum'_eq : num' = 2 * den' + r' := by dsimp [num', den', r']; rw [hnum_eq]; ring
      -- Strict margin: `r'^2 + 1 ≤ 2 * den'^2`!
      have hmargin : r' ^ 2 + 1 ≤ 2 * den' ^ 2 := by
        have hgap : r ^ 2 + 1 ≤ 2 * den ^ 2 := by omega
        have h1 : M ^ 2 * (r ^ 2 + 1) ≤ M ^ 2 * (2 * den ^ 2) := Nat.mul_le_mul_left _ hgap
        have h2 : M ^ 2 * (2 * den ^ 2) = 2 * den' ^ 2 := by dsimp [den']; ring
        have h3 : r' ^ 2 + 1 ≤ M ^ 2 * (r ^ 2 + 1) := by dsimp [r', M]; nlinarith
        omega
      -- Choose `t₀` so that `2 ^ (t + 1) * den' ^ 2 < (cknPellA t) ^ 2` for ALL `t ≥ t₀`!
      -- Since `9^t = (3^t)^2 ≤ 4 * a_t^2`, we have `8 * 2^t * den'^2 < 9^t ⇒ 2^{t+1} * den'^2 < a_t^2`.
      -- Since `4^t * 2^t = 8^t ≤ 9^t`, it suffices that `8 * den'^2 < 4^t`, e.g. `t ≥ 2 * den' + 4`!
      let t0 := 2 * den' + 6
      have hstep_ratio : ∀ t ≥ t0, num' * cknPellA t ≤ den' * cknPellA (t + 1) := by
        intro t ht
        have h4pow : 8 * den' ^ 2 < 4 ^ t := by
          have hlin : ∀ n : ℕ, 2 * n + 4 ≤ 2 ^ (n + 2) := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [Nat.succ_add, pow_succ]; omega
          have h2t : 4 * den' + 9 ≤ 2 ^ t := by
            have h1 := hlin (2 * den' + 4)
            have h2 : 2 ^ (2 * den' + 4 + 2) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by dsimp [t0] at ht; omega)
            omega
          have hsq4 : (4 * den' + 9) ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left h2t 2
          have h4eq : (2 ^ t) ^ 2 = 4 ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith
        have h9gt : 8 * 2 ^ t * den' ^ 2 < 9 ^ t := by
          have h1 : 8 * 2 ^ t * den' ^ 2 = (8 * den' ^ 2) * 2 ^ t := by ring
          have h2 : (8 * den' ^ 2) * 2 ^ t < 4 ^ t * 2 ^ t :=
            Nat.mul_lt_mul_of_pos_right h4pow (Nat.pow_pos (by omega))
          have h3 : 4 ^ t * 2 ^ t = 8 ^ t := by rw [← mul_pow]; rfl
          have h4 : 8 ^ t ≤ 9 ^ t := Nat.pow_le_pow_left (by omega) t
          omega
        have ha_sq : 2 ^ (t + 1) * den' ^ 2 < (cknPellA t) ^ 2 := by
          have h3a := three_pow_le_two_mul_cknPellA t
          have hsq3 : (3 ^ t) ^ 2 ≤ (2 * cknPellA t) ^ 2 := Nat.pow_le_pow_left h3a 2
          have h9eq : (3 ^ t) ^ 2 = 9 ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h4a : (2 * cknPellA t) ^ 2 = 4 * (cknPellA t) ^ 2 := by ring
          have h2eq : 4 * (2 ^ (t + 1) * den' ^ 2) = 8 * 2 ^ t * den' ^ 2 := by rw [pow_succ]; ring
          omega
        -- Compare `(r' * a_t)^2` vs `(den' * (2 * b_t))^2`:
        -- `2 * (2 * b_t)^2 = 8 * b_t^2 = 4 * (a_t^2 - 2^t) ⇒ (2 * b_t)^2 = 2 * a_t^2 - 2^{t+1}`!
        have h2b_sq : (2 * cknPellB t) ^ 2 + 2 ^ (t + 1) = 2 * (cknPellA t) ^ 2 := by
          have hnorm := cknPell_norm_eq t
          have hZ : ((2 * cknPellB t : ℤ) ^ 2 + (2 : ℤ) ^ (t + 1)) = 2 * (cknPellA t : ℤ) ^ 2 := by
            rw [pow_succ]; ring_nf at hnorm ⊢; linarith
          exact_mod_cast hZ
        have hsq_lt : (r' * cknPellA t) ^ 2 < (den' * (2 * cknPellB t)) ^ 2 := by
          have hL : (r' * cknPellA t) ^ 2 + (cknPellA t) ^ 2 ≤ 2 * den' ^ 2 * (cknPellA t) ^ 2 := by
            have := Nat.mul_le_mul_right ((cknPellA t) ^ 2) hmargin
            have h1 : (r' ^ 2 + 1) * (cknPellA t) ^ 2 = (r' * cknPellA t) ^ 2 + (cknPellA t) ^ 2 := by ring
            have h2 : 2 * den' ^ 2 * (cknPellA t) ^ 2 = (2 * den' ^ 2) * (cknPellA t) ^ 2 := by ring
            omega
          have hR : (den' * (2 * cknPellB t)) ^ 2 + 2 ^ (t + 1) * den' ^ 2 =
              2 * den' ^ 2 * (cknPellA t) ^ 2 := by
            have := congrArg (fun z => den' ^ 2 * z) h2b_sq
            have h1 : den' ^ 2 * ((2 * cknPellB t) ^ 2 + 2 ^ (t + 1)) =
                (den' * (2 * cknPellB t)) ^ 2 + 2 ^ (t + 1) * den' ^ 2 := by ring
            have h2 : den' ^ 2 * (2 * (cknPellA t) ^ 2) = 2 * den' ^ 2 * (cknPellA t) ^ 2 := by ring
            omega
          omega
        have hlin_lt : r' * cknPellA t < den' * (2 * cknPellB t) := by
          by_contra hge
          have : (den' * (2 * cknPellB t)) ^ 2 ≤ (r' * cknPellA t) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          omega
        have hrec : cknPellA (t + 1) = 2 * cknPellA t + 2 * cknPellB t := rfl
        rw [hnum'_eq, hrec]; nlinarith
      -- Telescope `hstep_ratio` across `m` steps: `num'^m * a_{t0} ≤ den'^m * a_{t0 + m}`!
      have htelescope : ∀ m : ℕ, num' ^ m * cknPellA t0 ≤ den' ^ m * cknPellA (t0 + m) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            have h1 := hstep_ratio (t0 + m) (by omega)
            have h2 : num' ^ (m + 1) * cknPellA t0 = num' * (num' ^ m * cknPellA t0) := by
              rw [pow_succ]; ring
            have h3 : num' * (den' ^ m * cknPellA (t0 + m)) =
                den' ^ m * (num' * cknPellA (t0 + m)) := by ring
            have h4 : den' ^ m * (den' * cknPellA (t0 + m + 1)) =
                den' ^ (m + 1) * cknPellA (t0 + (m + 1)) := by rw [pow_succ]; ring
            calc num' ^ (m + 1) * cknPellA t0 = num' * (num' ^ m * cknPellA t0) := h2
              _ ≤ num' * (den' ^ m * cknPellA (t0 + m)) := Nat.mul_le_mul_left _ ih
              _ = den' ^ m * (num' * cknPellA (t0 + m)) := h3
              _ ≤ den' ^ m * (den' * cknPellA (t0 + m + 1)) := Nat.mul_le_mul_left _ h1
              _ = den' ^ (m + 1) * cknPellA (t0 + (m + 1)) := h4
      -- Pick `K` so `2^K ≥ 8 * num^t0`, and set `m := K * (M * num)` so
      -- `(M * num + 1)^m ≥ 2^K * (M * num)^m ≥ 8 * num^t0 * (M * num)^m`!
      let A := M * num
      have hA1 : 1 ≤ A := by dsimp [A]; nlinarith
      let K := 3 + t0 * (Nat.log 2 num + 1)
      let m := K * A
      have h2K : 8 * num ^ t0 ≤ 2 ^ K := by
        have hlt_num : num ≤ 2 ^ (Nat.log 2 num + 1) :=
          le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) num)
        have hp : num ^ t0 ≤ (2 ^ (Nat.log 2 num + 1)) ^ t0 := Nat.pow_le_pow_left hlt_num t0
        rw [← pow_mul, mul_comm] at hp
        have h8 : 8 = 2 ^ 3 := by norm_num
        rw [show 2 ^ K = 2 ^ 3 * 2 ^ (t0 * (Nat.log 2 num + 1)) from pow_add 2 3 _, ← h8]
        exact Nat.mul_le_mul_left 8 hp
      have hbern : 2 ^ K * A ^ m ≤ (A + 1) ^ m := by
        have h1 : 2 * A ^ A ≤ (A + 1) ^ A := two_mul_pow_le_succ_pow A hA1
        have h2 := Nat.pow_le_pow_left h1 K
        rw [mul_pow, ← pow_mul, ← pow_mul] at h2
        simpa [m, mul_comm] using h2
      have hAt0 : 1 ≤ cknPellA t0 := by
        have := three_pow_le_two_mul_cknPellA t0
        have : 1 ≤ 3 ^ t0 := Nat.one_le_pow _ _ (by omega)
        omega
      let g := t0 + m
      have hg3 : 3 ≤ g := by dsimp [g, t0]; omega
      have h8_le : 8 * num ^ g ≤ den ^ g * cknPellA g := by
        have htel := htelescope m
        have hMpos : 0 < M ^ m := Nat.pow_pos (by omega)
        have hmul_M : M ^ m * (8 * num ^ g) ≤ M ^ m * (den ^ g * cknPellA g) := by
          have hL : M ^ m * (8 * num ^ g) = (8 * num ^ t0) * A ^ m := by
            dsimp [g, A]; rw [pow_add, mul_pow]; ring
          have hR : den' ^ m * cknPellA g = M ^ m * (den ^ m * cknPellA g) := by
            dsimp [den']; rw [mul_pow]; ring
          have hden_le : den ^ m ≤ den ^ g := Nat.pow_le_pow_right hden (by dsimp [g]; omega)
          calc M ^ m * (8 * num ^ g) = (8 * num ^ t0) * A ^ m := hL
            _ ≤ 2 ^ K * A ^ m := Nat.mul_le_mul_right _ h2K
            _ ≤ (A + 1) ^ m := hbern
            _ ≤ num' ^ m * cknPellA t0 := by
                have : (A + 1) ^ m = num' ^ m := rfl
                rw [this]; exact Nat.le_mul_of_pos_right _ hAt0
            _ ≤ den' ^ m * cknPellA g := htel
            _ = M ^ m * (den ^ m * cknPellA g) := hR
            _ ≤ M ^ m * (den ^ g * cknPellA g) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hden_le)
        exact Nat.le_of_mul_le_mul_left hmul_M hMpos
      have hag8 : 8 ≤ cknPellA g := by
        have h1 := three_pow_le_two_mul_cknPellA g
        have h2 : 27 ≤ 3 ^ g := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ g := Nat.pow_le_pow_right (by omega) hg3
        omega
      set b := Nat.log 2 (cknPellA g)
      have hb3 : 3 ≤ b := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; exact hag8
      have h2b_le : 2 ^ b ≤ cknPellA g := Nat.pow_log_le_self 2 (by omega)
      have hag_lt : cknPellA g < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hstep : 2 * num ^ g ≤ 2 ^ b * den ^ g := by
        have h1 : den ^ g * cknPellA g < den ^ g * 2 ^ (b + 1) :=
          Nat.mul_lt_mul_of_pos_left hag_lt (Nat.pow_pos hden)
        rw [pow_succ] at h1
        have h2 : den ^ g * (2 ^ b * 2) = 2 * (2 ^ b * den ^ g) := by ring
        omega
      have hpowb : (2 * num ^ g) ^ b ≤ (2 ^ b * den ^ g) ^ b := Nat.pow_le_pow_left hstep b
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpowb
      have hsplit : 2 ^ (b * b) = 2 ^ b * 2 ^ ((b - 1) * b) := by
        rw [← pow_add]; congr 1
        have : b + (b - 1) * b = (1 + (b - 1)) * b := by ring
        rw [this, show 1 + (b - 1) = b by omega]
      rw [hsplit] at hpowb
      have hcancel : 2 ^ b * num ^ (g * b) ≤ 2 ^ b * (den ^ (g * b) * 2 ^ ((b - 1) * b)) := by
        linarith
      exact ⟨b, g, by omega, by omega, h2b_le,
        Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (by norm_num))⟩

/-- **CKN '18 Conditional `(2 + √2 - ε)^{pw}` Lower Bound for Undirected Hamiltonian Cycle:**
Given any polynomial-time `CKN '18` block-packing reduction family from `k`-SAT into
`pwHamCycleProblem` packing `2 ^ b ≤ cknPellA g` boundary states on pathwidth `≤ ⌈n / b⌉ * g + O(1)`,
`SETH M` rules out `InBaseTime M pwHamCycleProblem num den` for EVERY rational `num / den < 2 + √2`. -/
theorem not_inBaseTime_pwHamCycle_of_ckn_packing {M : TimeModel} (hseth : SETH M)
    (hpack_red : ∀ (k b g : ℕ), 2 ≤ b → 1 ≤ g → 2 ^ b ≤ cknPellA g →
      ∃ (C S e : ℕ) (f : (kSAT k).Inst → pwHamCycleProblem.Inst),
        (∀ x, (kSAT k).Yes x ↔ pwHamCycleProblem.Yes (f x)) ∧
        (∀ x, b * pwHamCycleProblem.param (f x) ≤ g * x.1 + C) ∧
        (∀ x, pwHamCycleProblem.size (f x) + 1 ≤ S * ((kSAT k).size x + 1) ^ e) ∧
        (∃ U Ku cu, (∀ x, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [f x]) U))
    {num den : ℕ} (hlt : LtTwoPlusSqrtTwo num den) :
    ¬ InBaseTime M pwHamCycleProblem num den := by
  intro hH
  obtain ⟨b, g, hb, hg, h2b, hpack⟩ := exists_ckn18_block_params hlt
  obtain ⟨k, hk⟩ := hseth b (by omega)
  obtain ⟨C, S, e, f, hcorr, hparam, hsize, hcomp⟩ := hpack_red k b g hb hg h2b
  exact hk (inTime_kSAT_of_block_pw_reduction hb hlt.1 hpack f hcorr hparam S e hsize hcomp hH)

/-- **Mandatory Undirected Hamiltonian Cycle Sharpness Guard (`CKN '18`):**
Proves algebraically that `34142 / 10000 < 2 + √2 < 34143 / 10000 < 7 / 2 < 4`, establishing that
`CKN '18`'s `O^*((2 + √2)^{pw})` upper bound strictly beats naive `4^{tw}` (and even `3.5^{pw}`),
so naive `4^{tw}` is NOT `SETH`-tight for Undirected Hamiltonian Cycle! -/
theorem ckn18_undirected_hamCycle_sharpness_guard :
    LtTwoPlusSqrtTwo 34142 10000 ∧
    GtTwoPlusSqrtTwo 34143 10000 ∧
    GtTwoPlusSqrtTwo 7 2 ∧
    GtTwoPlusSqrtTwo 4 1 ∧
    34143 * 2 < 7 * 10000 ∧
    7 * 1 < 4 * 2 := by
  decide

/-! ### Choice-Free `decide` Finite Witnesses -/

/-- Choice-free `decide` witness: the `P_6` synchronization gadget (`syncPathGraph 3`) admits exact
size-`3` independent sets with zero `'ba'` transitions, and rejects size-`4`. -/
theorem witness_syncPath_P6_valid :
    (IsIndSet (syncPathGraph 3) ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 6)) ∧
     ¬ IsIndSet (syncPathGraph 3) ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin 6))) ∧
    (∀ S : Finset (Fin 6), IsIndSet (syncPathGraph 3) S → S.card ≤ 3) := by
  decide

/-- Choice-free `decide` witness: concrete `(b, g)` block-packing inequalities `2 ^ b ≤ q ^ g`
for bases `q = 3, 4, 5` and `CKN '18` `cknPellA 4 = 68 ≥ 2 ^ 6`. -/
theorem witness_block_packing_inequalities :
    2 ^ 3 ≤ 3 ^ 2 ∧ 2 ^ 11 ≤ 3 ^ 7 ∧ 2 ^ 2 ≤ 4 ^ 1 ∧ 2 ^ 9 ≤ 5 ^ 4 ∧
    cknPellA 3 = 20 ∧ 2 ^ 4 ≤ cknPellA 3 ∧ cknPellA 4 = 68 ∧ 2 ^ 6 ≤ cknPellA 4 := by
  decide

/-- Choice-free witness: small satisfiable (`(x_0 ∨ ¬x_0)`) and unsatisfiable
(`(¬x_0) ∧ (x_0)`) schedules under `lmsScheduleGraph` preserve exact satisfiability vs.
independent-set existence at target `lmsScheduleTarget`. -/
theorem witness_lmsIS_small_sat_and_unsat :
    let satSteps : List (LitStep 1) :=
      [⟨0, 0, 0, 2, ⟨⟨0, by omega⟩, true⟩⟩, ⟨0, 0, 1, 2, ⟨⟨0, by omega⟩, false⟩⟩]
    let unsatSteps : List (LitStep 1) :=
      [⟨0, 0, 0, 1, ⟨⟨0, by omega⟩, false⟩⟩, ⟨0, 1, 0, 1, ⟨⟨0, by omega⟩, true⟩⟩]
    (∃ S : Finset (Fin (5 * satSteps.length)),
      S.card = lmsScheduleTarget satSteps ∧ IsIndSet (lmsScheduleGraph satSteps) S) ∧
    (∀ S : Finset (Fin (5 * unsatSteps.length)),
      IsIndSet (lmsScheduleGraph unsatSteps) S → S.card < lmsScheduleTarget unsatSteps) := by
  let satSteps : List (LitStep 1) :=
    [⟨0, 0, 0, 2, ⟨⟨0, by omega⟩, true⟩⟩, ⟨0, 0, 1, 2, ⟨⟨0, by omega⟩, false⟩⟩]
  let unsatSteps : List (LitStep 1) :=
    [⟨0, 0, 0, 1, ⟨⟨0, by omega⟩, false⟩⟩, ⟨0, 1, 0, 1, ⟨⟨0, by omega⟩, true⟩⟩]
  constructor
  · refine ⟨({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨8, by omega⟩} :
        Finset (Fin 10)), ?_, ?_⟩ <;> decide
  · intro S hIS
    have htar : lmsScheduleTarget unsatSteps = 6 := by decide
    rw [htar]
    let c : Fin 10 → ℕ := fun i => if i ∈ S then 1 else 0
    have hcard : S.card = ∑ i : Fin 10, c i := by
      dsimp only [c]
      simp
    have hsum10 : (∑ i : Fin 10, c i) =
        c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + (c 7 + (c 8 + c 9)))))))) := by
      repeat rw [Fin.sum_univ_succ]
      rw [Fin.sum_univ_zero, add_zero]
      rfl
    have hedge : ∀ u v : Fin 10, (lmsScheduleGraph unsatSteps).adj u v = true → c u + c v ≤ 1 :=
      fun u v huv => by
        dsimp only [c]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exact False.elim (by have := hIS u hu v hv; rw [huv] at this; cases this)
        · simp [hu, hv]
        · simp [hu, hv]
        · simp [hu, hv]
    have h01 := hedge 0 1 (by decide)
    have h02 := hedge 0 2 (by decide)
    have h34 := hedge 3 4 (by decide)
    have h56 := hedge 5 6 (by decide)
    have h67 := hedge 6 7 (by decide)
    have h89 := hedge 8 9 (by decide)
    have h15 := hedge 1 5 (by decide)
    have hb : ∀ i : Fin 10, c i ≤ 1 := fun i => by dsimp [c]; split_ifs <;> omega
    have h2 := hb 2
    have h7 := hb 7
    omega

/-- Choice-free witness: our `3`-Coloring forbidding gadget on a 1-coordinate constraint
`[(0, color 1)]` admits a normalized proper `3`-coloring with `χ(x_0) = 0`, and forbids
`χ(x_0) = 1`. -/
theorem witness_forbid3Col_single_coord :
    let steps : List (ColorStep 1 3) := [⟨⟨0, by omega⟩, ⟨1, by omega⟩, true, true⟩]
    (∃ χ : Fin (3 + 1 + 6 * steps.length) → Fin 3,
      IsProperKColoring (forbidColorGraph 3 steps) 3 χ ∧
      χ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ χ ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
      χ ⟨2, by omega⟩ = ⟨2, by omega⟩ ∧ χ ⟨3, by omega⟩ = ⟨0, by omega⟩) ∧
    (∀ χ : Fin (3 + 1 + 6 * steps.length) → Fin 3,
      IsProperKColoring (forbidColorGraph 3 steps) 3 χ →
      χ ⟨0, by omega⟩ = ⟨0, by omega⟩ → χ ⟨1, by omega⟩ = ⟨1, by omega⟩ →
      χ ⟨2, by omega⟩ = ⟨2, by omega⟩ → χ ⟨3, by omega⟩ ≠ ⟨1, by omega⟩) := by
  let steps : List (ColorStep 1 3) := [⟨⟨0, by omega⟩, ⟨1, by omega⟩, true, true⟩]
  constructor
  · let χ0 : Fin 10 → Fin 3 := fun v =>
      match v.val with
      | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | 3 => ⟨0, by omega⟩
      | 4 => ⟨1, by omega⟩ | 5 => ⟨0, by omega⟩ | 6 => ⟨1, by omega⟩ | 7 => ⟨2, by omega⟩
      | 8 => ⟨0, by omega⟩ | _ => ⟨1, by omega⟩
    refine ⟨χ0, ?_, rfl, rfl, rfl, rfl⟩
    have hprop : ∀ u v : Fin 10, (forbidColorGraph 3 steps).adj u v = true → χ0 u ≠ χ0 v := by
      decide
    exact hprop
  · intro χ hcol h0 h1 h2 h3
    have hcol' : ∀ u v : Fin 10, (forbidColorGraph 3 steps).adj u v = true → χ u ≠ χ v := hcol
    have hne : ∀ {x y : Fin 3}, x ≠ y → x.val ≠ y.val := fun h hv => h (Fin.ext hv)
    have h0v : (χ 0).val = 0 := congrArg Fin.val h0
    have h1v : (χ 1).val = 1 := congrArg Fin.val h1
    have h2v : (χ 2).val = 2 := congrArg Fin.val h2
    have h3v : (χ 3).val = 1 := congrArg Fin.val h3
    have h4v : (χ 4).val = 0 := by
      have ha := hne (hcol' 2 4 (by decide))
      have hb := hne (hcol' 3 4 (by decide))
      have hlt := (χ 4).isLt
      omega
    have h5v : (χ 5).val = 1 := by
      have ha := hne (hcol' 2 5 (by decide))
      have hb := hne (hcol' 4 5 (by decide))
      have hlt := (χ 5).isLt
      omega
    have h6v : (χ 6).val = 0 := by
      have ha := hne (hcol' 2 6 (by decide))
      have hb := hne (hcol' 5 6 (by decide))
      have hlt := (χ 6).isLt
      omega
    have h7v : (χ 7).val = 2 := by
      have ha := hne (hcol' 0 7 (by decide))
      have hb := hne (hcol' 1 7 (by decide))
      have hlt := (χ 7).isLt
      omega
    have h8v : (χ 8).val = 1 := by
      have ha := hne (hcol' 6 8 (by decide))
      have hb := hne (hcol' 7 8 (by decide))
      have hlt := (χ 8).isLt
      omega
    have ha := hne (hcol' 0 9 (by decide))
    have hb := hne (hcol' 2 9 (by decide))
    have hc := hne (hcol' 8 9 (by decide))
    have hlt := (χ 9).isLt
    omega

/-- Choice-free `decide` witness: `P_6` Dominating Set monotonicity (`w_0 - w_1 - w_2 - w_3 - w_4 - w_5`):
`{w_1, w_4}` (state `1 → 1`) and `{w_0, w_3, w_5}` dominate `P_6`, while BOTH illegal upward
transitions `{w_0, w_4}` (`0 → 1`, misses `w_2`) and `{w_1, w_5}` (`1 → 2`, misses `w_3`) fail! -/
theorem witness_domSync_P6_monotonicity :
    IsDomSet (syncPathGraph 3) ({⟨1, by omega⟩, ⟨4, by omega⟩} : Finset (Fin 6)) ∧
    IsDomSet (syncPathGraph 3) ({⟨0, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 6)) ∧
    ¬ IsDomSet (syncPathGraph 3) ({⟨0, by omega⟩, ⟨4, by omega⟩} : Finset (Fin 6)) ∧
    ¬ IsDomSet (syncPathGraph 3) ({⟨1, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 6)) := by
  decide

/-- Cycle graph `C_4` on 4 vertices (Hamiltonian witness). -/
def cycle4Graph : SimpleGraphSpec 4 where
  adj u v := decide ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val)
  symm u v := by simp [or_comm]
  irrefl u := by fin_cases u <;> decide

/-- Star graph `K_{1,3}` on 4 vertices (non-Hamiltonian witness). -/
def starK13Graph : SimpleGraphSpec 4 where
  adj u v := decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))
  symm u v := by simp [or_comm]
  irrefl u := by simp

/-- Choice-free `decide` witness: `C_4` has an undirected Hamiltonian cycle while `K_{1,3}` does not. -/
theorem witness_hamCycle_C4_vs_K13 :
    HasHamCycle cycle4Graph ∧ ¬ HasHamCycle starK13Graph := by
  decide

end PNP.LMSDomSetAndCKNSharpnessCore

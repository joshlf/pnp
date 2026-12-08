/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ProjectedGDAndContinuousLocalOptCore
import PNP.QueryTFNPAndProofDualityCore
import PNP.TFNPSubclassesCore
import PNP.TFNPBoundedArithLattice
import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.RevResAndEOPLDualityCore

/-!
# `CLS = PPAD ∩ PLS`, Reversible Resolution Duality, and Feasible Disjunction

This module establishes the query-complexity equality `CLS^{dt} = PPAD^{dt} ∩ PLS^{dt}` together
with the strict black-box diamond `FP^{dt} ⊊ CLS^{dt} ⊊ {PPAD^{dt}, PLS^{dt}}`, the converse
compilation `EOPL` (`QueryReduces`) → `RevRes` completing the `GHJMPRT '24` bidirectional
characterization `RevRes ↔ EOPL`, the `HKT '24` Feasible Disjunction vs. Feasible Interpolation
bridge, and the bounded-arithmetic `PV₁ + EOPL ↔ CLS` bridge.

## Main Results

1. **Section 1 — `EitherSolution` Meets, `CLS = PPAD ∩ PLS`, and Strict Query Diamond:**
   - Defines `eitherProblem R₁ R₂` and proves its universal meet property (`eitherProblem_to_left`,
     `eitherProblem_to_right`, `eitherProblem_of_reduces`).
   - Proves `inCLS_iff_inPPADCapPLS` (`InCLS F ↔ InPPAD F ∧ InPLS F`), `eitherSolution_in_cls`,
     and `eopl_in_cls`.
   - Proves exact decision-tree feasible disjunction (`solvesDT_eitherProblem_disjunction`), the
     depth lower bound `eitherSolution_solvesDT_lower_bound`, and the strict diamond
     `fp_strict_subset_cls`, `cls_strict_subset_ppad`, `cls_strict_subset_pls`.
   - Packages the continuous local-optimization chain from Modules 1 and 2 into
     `fghs_continuous_local_opt_cls_bridge`.

2. **Section 2 — Converse Compiler `EOPL` (`QueryReduces`) → `RevRes` (`GHJMPRT '24`):**
   - Proves `eopl_dt_to_revRes`: any black-box decision-tree reduction
     `r : DTReduction qd sd (cnfSearchProb F hunsat) (eoplQueryProblem M)` compiles into a valid
     Reversible Resolution refutation `π : RevResProof F` of width `π.width ≤ 3 * qd + sd` by
     sweeping potential cuts `cutAt 0 →* cutAt 1 →* ... →* cutAt (M + 1) = []` and reversing via
     `revResChainValid_reverse_flip`.

3. **Section 3 — `HKT '24` Feasible Disjunction (`FDP`) vs. Interpolation (`FIP`) & Synthesis:**
   - Defines disjoint CNF unions `disjointCNFUnion` and establishes `(1, 0)`-depth reductions
     between `eitherProblem (cnfSearchProb F₁ h₁) (cnfSearchProb F₂ h₂)` and
     `cnfSearchProb (disjointCNFUnion F₁ F₂) _`, yielding `treeRes_feasible_disjunction` and
     `treeRes_disjoint_union_fdp`.
   - Formalizes `SplitCNF` and `FeasibleInterpolationDT` and proves `fip_implies_fdp` and
     `fip_zero_shared_iff_disjoint_unsat`.
   - Bundles the bidirectional `RevRes ↔ EOPL` duality (`revRes_iff_eopl_duality`) and the
     bounded-arithmetic bridge (`pv1_eopl_cls_bounded_arith_bridge`).

## References

- J. Fearnley, P. W. Goldberg, A. Hollender, and R. Savani, *The Complexity of Gradient Descent:
  CLS = PPAD ∩ PLS*, J. ACM 70(1), Article 7 (2023), https://doi.org/10.1145/3568163
  (preliminary version: STOC 2021, https://doi.org/10.1145/3406325.3451052).
- C. Daskalakis and C. Papadimitriou, *Continuous Local Search*, SODA 2011, 790–804,
  https://doi.org/10.1137/1.9781611973082.62.
- M. Göös, A. Hollender, S. Jain, G. Maystre, W. Pires, R. Robere, and R. Tao, *Separations in
  Proof Complexity and TFNP*, J. ACM 71(4), Article 27 (2024),
  https://doi.org/10.1145/3663758 (focused strictly on the Reversible Resolution / `EOPL`
  proof-complexity correspondence).
- P. Hubáček, E. Khaniki, and N. Thapen, *TFNP Intersections Through the Lens of Feasible
  Disjunction*, ITCS 2024, LIPIcs 287, 63:1–63:24,
  https://doi.org/10.4230/LIPIcs.ITCS.2024.63.
-/

namespace PNP.CLSEqualsPPADInterPLSTheorem

open PNP.FGHSBicubic2DKKTHardnessCore
open PNP.ProjectedGDAndContinuousLocalOptCore
open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.GKRSQueryTFNPDuality
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.BCEIPTFNP
open PNP.RevResAndEOPLDualityCore

/-! ## Section 1: Either-Solution Meets, `CLS = PPAD ∩ PLS`, and the Strict Query Diamond -/

/-- Verifier of the either-solution problem: a left solution must verify against the left
projection of the paired oracle, and a right solution against the right projection. -/
def eitherVerify (R₁ R₂ : QueryTFNPProblem) (x : R₁.Q ⊕ R₂.Q → R₁.Ans × R₂.Ans) :
    R₁.Sol ⊕ R₂.Sol → Prop
  | Sum.inl s₁ => R₁.Verify (fun q => (x (Sum.inl q)).1) s₁
  | Sum.inr s₂ => R₂.Verify (fun q => (x (Sum.inr q)).2) s₂

/-- Either-solution problem `eitherProblem R₁ R₂`: given oracles for both `R₁` and `R₂` (packed as
one oracle on `R₁.Q ⊕ R₂.Q` answering in `R₁.Ans × R₂.Ans`), return a solution of either one. -/
def eitherProblem (R₁ R₂ : QueryTFNPProblem) : QueryTFNPProblem where
  Q := R₁.Q ⊕ R₂.Q
  Ans := R₁.Ans × R₂.Ans
  Sol := R₁.Sol ⊕ R₂.Sol
  Verify := eitherVerify R₁ R₂
  total x :=
    let ⟨s, hs⟩ := R₁.total (fun q => (x (Sum.inl q)).1)
    ⟨Sum.inl s, hs⟩

/-- Projection reduction `eitherProblem R₁ R₂ ≤ R₁` in depth `(1, 0)`. -/
def eitherProblem_to_left (R₁ R₂ : QueryTFNPProblem) :
    QueryReduces 1 0 (eitherProblem R₁ R₂) R₁ where
  queryMap q := .branch (Sum.inl q) fun (a : R₁.Ans × R₂.Ans) => .leaf a.1
  solMap s := .leaf (Sum.inl s)
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound _ _ h := h

/-- Projection reduction `eitherProblem R₁ R₂ ≤ R₂` in depth `(1, 0)`. -/
def eitherProblem_to_right (R₁ R₂ : QueryTFNPProblem) :
    QueryReduces 1 0 (eitherProblem R₁ R₂) R₂ where
  queryMap q := .branch (Sum.inr q) fun (a : R₁.Ans × R₂.Ans) => .leaf a.2
  solMap s := .leaf (Sum.inr s)
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound _ _ h := h

/-- Universal (meet) property of `eitherProblem`: reductions `R ≤ R₁` and `R ≤ R₂` combine into a
single reduction `R ≤ eitherProblem R₁ R₂` (`d₁`, `d₂` are arbitrary filler answers). -/
def eitherProblem_of_reduces {a₁ b₁ a₂ b₂ : Nat} {R R₁ R₂ : QueryTFNPProblem}
    (r₁ : QueryReduces a₁ b₁ R R₁) (r₂ : QueryReduces a₂ b₂ R R₂) (d₁ : R₁.Ans) (d₂ : R₂.Ans) :
    QueryReduces (max a₁ a₂) (max b₁ b₂) R (eitherProblem R₁ R₂) where
  queryMap q :=
    match q with
    | Sum.inl q₁ => (r₁.queryMap q₁).map fun a => (a, d₂)
    | Sum.inr q₂ => (r₂.queryMap q₂).map fun a => (d₁, a)
  solMap s :=
    match s with
    | Sum.inl s₁ => r₁.solMap s₁
    | Sum.inr s₂ => r₂.solMap s₂
  queryDepth q := by
    cases q with
    | inl q₁ =>
        exact QueryDT.depthLe_mono (le_max_left a₁ a₂) (QueryDT.map_depthLe _ (r₁.queryDepth q₁))
    | inr q₂ =>
        exact QueryDT.depthLe_mono (le_max_right a₁ a₂) (QueryDT.map_depthLe _ (r₂.queryDepth q₂))
  solDepth s := by
    cases s with
    | inl s₁ => exact QueryDT.depthLe_mono (le_max_left b₁ b₂) (r₁.solDepth s₁)
    | inr s₂ => exact QueryDT.depthLe_mono (le_max_right b₁ b₂) (r₂.solDepth s₂)
  sound x s hs := by
    cases s with
    | inl s₁ =>
        have hfun : (fun q₁ : R₁.Q => (((r₁.queryMap q₁).map fun a => (a, d₂)).eval x).1) =
            fun q₁ => (r₁.queryMap q₁).eval x := by
          funext q₁; rw [QueryDT.map_eval]
        have hs' : R₁.Verify
            (fun q₁ : R₁.Q => (((r₁.queryMap q₁).map fun a => (a, d₂)).eval x).1) s₁ := hs
        rw [hfun] at hs'
        exact r₁.sound x s₁ hs'
    | inr s₂ =>
        have hfun : (fun q₂ : R₂.Q => (((r₂.queryMap q₂).map fun a => (d₁, a)).eval x).2) =
            fun q₂ => (r₂.queryMap q₂).eval x := by
          funext q₂; rw [QueryDT.map_eval]
        have hs' : R₂.Verify
            (fun q₂ : R₂.Q => (((r₂.queryMap q₂).map fun a => (d₁, a)).eval x).2) s₂ := hs
        rw [hfun] at hs'
        exact r₂.sound x s₂ hs'

/-- Canonical `CLS`-complete black-box problem `EitherSolution(EndOfLine M, Iter M)`. -/
def eitherSolutionProblem (M : Nat) : QueryTFNPProblem :=
  eitherProblem (endOfLineProblem M) (iterProblem M)

/-- Black-box `CLS`: families polylog decision-tree reducible to `eitherSolutionProblem`. -/
def InCLS (F : Nat → QueryTFNPProblem) : Prop :=
  PolylogReduces F eitherSolutionProblem

private def embFin {m M : Nat} (hle : m ≤ M) (u : Fin (m + 1)) : Fin (M + 1) :=
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_succ hle)⟩

private def resFin (m : Nat) {M : Nat} (w : Fin (M + 1)) : Fin (m + 1) :=
  ⟨min w.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem embFin_resFin {m M : Nat} (hle : m ≤ M) {w : Fin (M + 1)} (hw : w.val ≤ m) :
    embFin hle (resFin m w) = w :=
  Fin.ext (Nat.min_eq_left hw)

private theorem resFin_embFin {m M : Nat} (hle : m ≤ M) (u : Fin (m + 1)) :
    resFin m (embFin hle u) = u :=
  Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ u.isLt))

private theorem embFin_inj {m M : Nat} (hle : m ≤ M) {u w : Fin (m + 1)} :
    embFin hle u = embFin hle w ↔ u = w :=
  ⟨fun h => Fin.ext (show u.val = w.val from congrArg (Fin.val : Fin (M + 1) → Nat) h),
   fun h => h ▸ rfl⟩

private theorem resFin_zero (m M : Nat) : resFin m (0 : Fin (M + 1)) = 0 :=
  Fin.ext (by show min (0 : Fin (M + 1)).val m = (0 : Fin (m + 1)).val; simp)

private theorem embFin_zero {m M : Nat} (hle : m ≤ M) : embFin hle (0 : Fin (m + 1)) = 0 :=
  Fin.ext (by show (0 : Fin (m + 1)).val = (0 : Fin (M + 1)).val; simp)

private def eolPadOracle {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) :
    Bool × Fin (M + 1) → Option (Fin (M + 1))
  | (b, w) => if w.val ≤ m then (x (b, resFin m w)).map (embFin hle) else none

private def eolPadQuery {m M : Nat} (hle : m ≤ M) :
    Bool × Fin (M + 1) →
      QueryDT (Bool × Fin (m + 1)) (Option (Fin (m + 1))) (Option (Fin (M + 1)))
  | (b, w) =>
    if w.val ≤ m then .branch (b, resFin m w) fun o => .leaf (o.map (embFin hle)) else .leaf none

private theorem eolPadQuery_eval {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (q : Bool × Fin (M + 1)) :
    (eolPadQuery hle q).eval x = eolPadOracle hle x q := by
  rcases q with ⟨b, w⟩
  by_cases h : w.val ≤ m
  · have h1 : eolPadQuery hle (b, w) =
        .branch (b, resFin m w) fun o => .leaf (o.map (embFin hle)) := ite_eq_left h
    have h2 : eolPadOracle hle x (b, w) = (x (b, resFin m w)).map (embFin hle) := ite_eq_left h
    rw [h1, h2]; rfl
  · have h1 : eolPadQuery hle (b, w) = .leaf none := ite_eq_right h
    have h2 : eolPadOracle hle x (b, w) = none := ite_eq_right h
    rw [h1, h2]; rfl

private theorem eolPadQuery_depth {m M : Nat} (hle : m ≤ M) (q : Bool × Fin (M + 1)) :
    (eolPadQuery hle q).DepthLe 1 := by
  rcases q with ⟨b, w⟩
  by_cases h : w.val ≤ m
  · have h1 : eolPadQuery hle (b, w) =
        .branch (b, resFin m w) fun o => .leaf (o.map (embFin hle)) := ite_eq_left h
    rw [h1]; intro _; trivial
  · have h1 : eolPadQuery hle (b, w) = .leaf none := ite_eq_right h
    rw [h1]; trivial

private theorem eolPadOracle_low {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (b : Bool) (u : Fin (m + 1)) :
    eolPadOracle hle x (b, embFin hle u) = (x (b, u)).map (embFin hle) := by
  have h : (embFin hle u).val ≤ m := Nat.le_of_lt_succ u.isLt
  have h2 : eolPadOracle hle x (b, embFin hle u) =
      (x (b, resFin m (embFin hle u))).map (embFin hle) := ite_eq_left h
  rw [h2, resFin_embFin]

private theorem eolPadOracle_high {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (b : Bool) {w : Fin (M + 1)}
    (hw : m < w.val) : eolPadOracle hle x (b, w) = none :=
  ite_eq_right (Nat.not_le_of_lt hw)

private theorem eolPad_edge_low {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (u w : Fin (m + 1)) :
    lineEdge (eolPadOracle hle x) (embFin hle u) (embFin hle w) = lineEdge x u w := by
  have hmap : ∀ (o : Option (Fin (m + 1))) (z : Fin (m + 1)),
      o.map (embFin hle) = some (embFin hle z) ↔ o = some z := fun o z => by
    cases o with
    | none => simp
    | some y => simp [embFin_inj]
  simp only [lineEdge, eolPadOracle_low, hmap, ne_eq, embFin_inj]

private theorem eolPad_edge_bound {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) {a b : Fin (M + 1)}
    (h : lineEdge (eolPadOracle hle x) a b = true) : a.val ≤ m ∧ b.val ≤ m := by
  have h' := of_decide_eq_true h
  refine ⟨?_, ?_⟩
  · by_contra hgt
    rw [eolPadOracle_high hle x false (Nat.lt_of_not_le hgt)] at h'
    exact (Option.some_ne_none _ h'.2.1.symm).elim
  · by_contra hgt
    rw [eolPadOracle_high hle x true (Nat.lt_of_not_le hgt)] at h'
    exact (Option.some_ne_none _ h'.2.2.symm).elim

private theorem eolPad_hasIn_low {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (u : Fin (m + 1)) :
    lineHasIn (eolPadOracle hle x) (embFin hle u) = lineHasIn x u := by
  apply Bool.eq_iff_iff.mpr
  rw [lineHasIn_iff, lineHasIn_iff]
  constructor
  · rintro ⟨a, ha⟩
    have hb := (eolPad_edge_bound hle x ha).1
    refine ⟨resFin m a, ?_⟩
    rw [← eolPad_edge_low hle x, embFin_resFin hle hb]; exact ha
  · rintro ⟨a, ha⟩
    exact ⟨embFin hle a, by rw [eolPad_edge_low]; exact ha⟩

private theorem eolPad_hasOut_low {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (u : Fin (m + 1)) :
    lineHasOut (eolPadOracle hle x) (embFin hle u) = lineHasOut x u := by
  apply Bool.eq_iff_iff.mpr
  rw [lineHasOut_iff, lineHasOut_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hbd := (eolPad_edge_bound hle x hb).2
    refine ⟨resFin m b, ?_⟩
    rw [← eolPad_edge_low hle x, embFin_resFin hle hbd]; exact hb
  · rintro ⟨b, hb⟩
    exact ⟨embFin hle b, by rw [eolPad_edge_low]; exact hb⟩

private theorem eolPad_isolated_high {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) {w : Fin (M + 1)} (hw : m < w.val) :
    lineHasIn (eolPadOracle hle x) w = false ∧ lineHasOut (eolPadOracle hle x) w = false := by
  constructor
  · cases h : lineHasIn (eolPadOracle hle x) w with
    | false => rfl
    | true =>
        obtain ⟨a, ha⟩ := (lineHasIn_iff _ w).mp h
        exact absurd (eolPad_edge_bound hle x ha).2 (Nat.not_le_of_lt hw)
  · cases h : lineHasOut (eolPadOracle hle x) w with
    | false => rfl
    | true =>
        obtain ⟨b, hb⟩ := (lineHasOut_iff _ w).mp h
        exact absurd (eolPad_edge_bound hle x hb).1 (Nat.not_le_of_lt hw)

private theorem eolPad_verify {m M : Nat} (hle : m ≤ M)
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (v : Fin (M + 1))
    (hv : endOfLineVerify (eolPadOracle hle x) v = true) :
    endOfLineVerify x (resFin m v) = true := by
  by_cases hvm : v.val ≤ m
  · have hemb : embFin hle (resFin m v) = v := embFin_resFin hle hvm
    have hin := eolPad_hasIn_low hle x (resFin m v)
    have hout := eolPad_hasOut_low hle x (resFin m v)
    rw [hemb] at hin hout
    by_cases hv0 : v = 0
    · subst hv0
      rw [resFin_zero] at hin hout ⊢
      simp only [endOfLineVerify, ↓reduceIte] at hv ⊢
      rw [hin, hout] at hv; exact hv
    · have hr0 : resFin m v ≠ 0 := fun h => hv0 (by rw [← hemb, h]; exact embFin_zero hle)
      simp only [endOfLineVerify, hv0, hr0, ↓reduceIte] at hv ⊢
      rw [hin, hout] at hv; exact hv
  · exfalso
    have hgt : m < v.val := Nat.lt_of_not_le hvm
    obtain ⟨hi, ho⟩ := eolPad_isolated_high hle x hgt
    have hv0 : v ≠ 0 := fun h => by rw [h] at hgt; simp at hgt
    simp [endOfLineVerify, hv0, hi, ho] at hv

/-- Pad `endOfLineProblem m` to `endOfLineProblem M` for `m ≤ M` in depth `(1, 0)`: vertices
above `m` are isolated, so every solution of the padded instance lies in `Fin (m + 1)`. -/
def endOfLine_pad {m M : Nat} (hle : m ≤ M) :
    QueryReduces 1 0 (endOfLineProblem m) (endOfLineProblem M) where
  queryMap q := eolPadQuery hle q
  solMap v := .leaf (resFin m v)
  queryDepth q := eolPadQuery_depth hle q
  solDepth _ := trivial
  sound x v hv := by
    have hfun : (fun q => (eolPadQuery hle q).eval x) = eolPadOracle hle x :=
      funext (eolPadQuery_eval hle x)
    have hv' : endOfLineVerify (eolPadOracle hle x) v = true := by rw [← hfun]; exact hv
    exact eolPad_verify hle x v hv'

private def iterPadOracle {m M : Nat} (hle : m ≤ M) (x : Fin (m + 1) → Fin (m + 1))
    (w : Fin (M + 1)) : Fin (M + 1) :=
  if w.val ≤ m then embFin hle (x (resFin m w)) else w

private def iterPadQuery {m M : Nat} (hle : m ≤ M) (w : Fin (M + 1)) :
    QueryDT (Fin (m + 1)) (Fin (m + 1)) (Fin (M + 1)) :=
  if w.val ≤ m then .branch (resFin m w) fun y => .leaf (embFin hle y) else .leaf w

private theorem iterPadQuery_eval {m M : Nat} (hle : m ≤ M) (x : Fin (m + 1) → Fin (m + 1))
    (w : Fin (M + 1)) : (iterPadQuery hle w).eval x = iterPadOracle hle x w := by
  unfold iterPadQuery iterPadOracle; split_ifs <;> rfl

private theorem iterPadQuery_depth {m M : Nat} (hle : m ≤ M) (w : Fin (M + 1)) :
    (iterPadQuery hle w).DepthLe 1 := by
  unfold iterPadQuery; split_ifs
  · intro _; trivial
  · trivial

private theorem iterPad_verify {m M : Nat} (hle : m ≤ M) (x : Fin (m + 1) → Fin (m + 1))
    (v : Fin (M + 1)) (hv : iterVerify (iterPadOracle hle x) v = true) :
    iterVerify x (resFin m v) = true := by
  have hlow : ∀ w : Fin (M + 1), w.val ≤ m →
      (iterPadOracle hle x w).val = (x (resFin m w)).val := fun w hw => by
    unfold iterPadOracle; rw [ite_eq_left hw]; rfl
  have hhigh : ∀ w : Fin (M + 1), m < w.val → iterPadOracle hle x w = w := fun w hw => by
    unfold iterPadOracle; rw [ite_eq_right (Nat.not_le_of_lt hw)]
  simp only [iterVerify, decide_eq_true_eq] at hv ⊢
  by_cases hvm : v.val ≤ m
  · have hxv := hlow v hvm
    have hxle : (x (resFin m v)).val ≤ m := Nat.le_of_lt_succ (x (resFin m v)).isLt
    have hrv : (resFin m v).val = v.val := Nat.min_eq_left hvm
    rcases hv with ⟨hv0, hx0⟩ | ⟨hlt, hle'⟩
    · left
      subst hv0
      rw [resFin_zero] at hxv ⊢
      rw [hx0] at hxv
      exact ⟨rfl, Fin.ext (by rw [← hxv]; simp)⟩
    · right
      have hw_le : (iterPadOracle hle x v).val ≤ m := by rw [hxv]; exact hxle
      have hrw : resFin m (iterPadOracle hle x v) = x (resFin m v) :=
        Fin.ext (by
          show min (iterPadOracle hle x v).val m = (x (resFin m v)).val
          rw [Nat.min_eq_left hw_le, hxv])
      have hxw := hlow (iterPadOracle hle x v) hw_le
      rw [hrw] at hxw
      refine ⟨Fin.lt_def.mpr ?_, Fin.le_def.mpr ?_⟩
      · rw [hrv, ← hxv]; exact Fin.lt_def.mp hlt
      · rw [← hxw, ← hxv]; exact Fin.le_def.mp hle'
  · exfalso
    have hgt : m < v.val := Nat.lt_of_not_le hvm
    have hfix := hhigh v hgt
    rcases hv with ⟨hv0, _⟩ | ⟨hlt, _⟩
    · rw [hv0] at hgt; simp at hgt
    · rw [hfix] at hlt; exact lt_irrefl _ hlt

/-- Pad `iterProblem m` to `iterProblem M` for `m ≤ M` in depth `(1, 0)`: vertices above `m` are
fixed points, so every solution of the padded instance lies in `Fin (m + 1)`. -/
def iter_pad {m M : Nat} (hle : m ≤ M) : QueryReduces 1 0 (iterProblem m) (iterProblem M) where
  queryMap q := iterPadQuery hle q
  solMap v := .leaf (resFin m v)
  queryDepth q := iterPadQuery_depth hle q
  solDepth _ := trivial
  sound x v hv := by
    have hfun : (fun q => (iterPadQuery hle q).eval x) = iterPadOracle hle x :=
      funext (iterPadQuery_eval hle x)
    have hv' : iterVerify (iterPadOracle hle x) v = true := by rw [← hfun]; exact hv
    exact iterPad_verify hle x v hv'

/-- **Main Black-Box Class Theorem (`inCLS_iff_inPPADCapPLS`, `CLS = PPAD ∩ PLS`):**
a family `F` polylog-reduces to `eitherSolutionProblem` (`InCLS F`) if and only if it
polylog-reduces to both `endOfLineProblem` and `iterProblem` (`InPPADCapPLS F`). -/
theorem inCLS_iff_inPPADCapPLS (F : Nat → QueryTFNPProblem) :
    InCLS F ↔ InPPADCapPLS F := by
  constructor
  · intro hcls
    exact ⟨polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id) (by decide)
        (fun m => by simp) hcls
        (fun m => ⟨(eitherProblem_to_left (endOfLineProblem m) (iterProblem m)).mono
          (Nat.le_refl 1) (Nat.zero_le 1)⟩),
      polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id) (by decide)
        (fun m => by simp) hcls
        (fun m => ⟨(eitherProblem_to_right (endOfLineProblem m) (iterProblem m)).mono
          (Nat.le_refl 1) (Nat.zero_le 1)⟩)⟩
  · rintro ⟨⟨c₁, k₁, h₁⟩, ⟨c₂, k₂, h₂⟩⟩
    refine ⟨c₁ + c₂, max k₁ k₂, fun n => ?_⟩
    obtain ⟨M₁, hM₁, ⟨r₁⟩⟩ := h₁ n
    obtain ⟨M₂, hM₂, ⟨r₂⟩⟩ := h₂ n
    let L := Nat.log 2 (n + 2) + 1
    have hL : 1 ≤ L := Nat.le_add_left 1 _
    let b₁ := c₁ * L ^ k₁
    let b₂ := c₂ * L ^ k₂
    let b := (c₁ + c₂) * L ^ max k₁ k₂
    have hb₁ : b₁ ≤ b :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hL (le_max_left _ _))
    have hb₂ : b₂ ≤ b :=
      Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right hL (le_max_right _ _))
    have r₁' : QueryReduces b b (F n) (endOfLineProblem (max M₁ M₂)) :=
      (r₁.transExact (endOfLine_pad (le_max_left M₁ M₂))).mono
        (by rw [Nat.mul_one]; exact hb₁) (by rw [Nat.mul_zero, Nat.zero_add]; exact hb₁)
    have r₂' : QueryReduces b b (F n) (iterProblem (max M₁ M₂)) :=
      (r₂.transExact (iter_pad (le_max_right M₁ M₂))).mono
        (by rw [Nat.mul_one]; exact hb₂) (by rw [Nat.mul_zero, Nat.zero_add]; exact hb₂)
    refine ⟨max M₁ M₂, ?_, ⟨(eitherProblem_of_reduces r₁' r₂'
      (none : Option (Fin (max M₁ M₂ + 1))) (0 : Fin (max M₁ M₂ + 1))).mono
      (le_of_eq (max_self b)) (le_of_eq (max_self b))⟩⟩
    exact max_le (le_trans hM₁ (Nat.pow_le_pow_right (by decide) hb₁))
      (le_trans hM₂ (Nat.pow_le_pow_right (by decide) hb₂))

/-- The canonical family `eitherSolutionProblem` lies in `InCLS`. -/
theorem eitherSolution_in_cls : InCLS eitherSolutionProblem :=
  polylogReduces_refl eitherSolutionProblem

open Classical in
private noncomputable def restrictAt {Q A : Type} (ρ : Q → Option A) (q : Q) (a : A) :
    Q → Option A :=
  fun q' => if q' = q then some a else ρ q'

open Classical in
private theorem restrictAt_self {Q A : Type} (ρ : Q → Option A) (q : Q) (a : A) :
    restrictAt ρ q a q = some a :=
  ite_eq_left rfl

open Classical in
private theorem restrictAt_ne {Q A : Type} (ρ : Q → Option A) {q q' : Q} (a : A) (h : q' ≠ q) :
    restrictAt ρ q a q' = ρ q' :=
  ite_eq_right h

private theorem restrictAt_extends {Q A : Type} {ρ : Q → Option A} {q : Q} (hq : ρ q = none)
    (a : A) {x : Q → A} (hx : ∀ q' b, restrictAt ρ q a q' = some b → x q' = b) :
    (∀ q' b, ρ q' = some b → x q' = b) ∧ x q = a := by
  refine ⟨fun q' b hb => hx q' b ?_, hx q a (restrictAt_self ρ q a)⟩
  have hne : q' ≠ q := fun h => by rw [h, hq] at hb; cases hb
  rw [restrictAt_ne ρ a hne]; exact hb

private def gameOracleL {R₁ R₂ : QueryTFNPProblem} (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans))
    (x₁ : R₁.Q → R₁.Ans) (d₁ : R₁.Ans) (d₂ : R₂.Ans) (q : R₁.Q ⊕ R₂.Q) : R₁.Ans × R₂.Ans :=
  match ρ q with
  | some a => a
  | none =>
    match q with
    | Sum.inl q₁ => (x₁ q₁, d₂)
    | Sum.inr _ => (d₁, d₂)

private theorem gameOracleL_extends {R₁ R₂ : QueryTFNPProblem}
    (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans)) (x₁ : R₁.Q → R₁.Ans) (d₁ : R₁.Ans)
    (d₂ : R₂.Ans) : ∀ q a, ρ q = some a → gameOracleL ρ x₁ d₁ d₂ q = a := by
  intro q a h; unfold gameOracleL; rw [h]

private theorem gameOracleL_fst {R₁ R₂ : QueryTFNPProblem}
    (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans)) (x₁ : R₁.Q → R₁.Ans) (d₁ : R₁.Ans)
    (d₂ : R₂.Ans) (hx₁ : ∀ q a, ρ (Sum.inl q) = some a → x₁ q = a.1) :
    ∀ q, (gameOracleL ρ x₁ d₁ d₂ (Sum.inl q)).1 = x₁ q := by
  intro q; unfold gameOracleL
  cases h : ρ (Sum.inl q) with
  | none => rfl
  | some a => exact (hx₁ q a h).symm

private def gameOracleR {R₁ R₂ : QueryTFNPProblem} (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans))
    (x₂ : R₂.Q → R₂.Ans) (d₁ : R₁.Ans) (d₂ : R₂.Ans) (q : R₁.Q ⊕ R₂.Q) : R₁.Ans × R₂.Ans :=
  match ρ q with
  | some a => a
  | none =>
    match q with
    | Sum.inl _ => (d₁, d₂)
    | Sum.inr q₂ => (d₁, x₂ q₂)

private theorem gameOracleR_extends {R₁ R₂ : QueryTFNPProblem}
    (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans)) (x₂ : R₂.Q → R₂.Ans) (d₁ : R₁.Ans)
    (d₂ : R₂.Ans) : ∀ q a, ρ q = some a → gameOracleR ρ x₂ d₁ d₂ q = a := by
  intro q a h; unfold gameOracleR; rw [h]

private theorem gameOracleR_snd {R₁ R₂ : QueryTFNPProblem}
    (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans)) (x₂ : R₂.Q → R₂.Ans) (d₁ : R₁.Ans)
    (d₂ : R₂.Ans) (hx₂ : ∀ q a, ρ (Sum.inr q) = some a → x₂ q = a.2) :
    ∀ q, (gameOracleR ρ x₂ d₁ d₂ (Sum.inr q)).2 = x₂ q := by
  intro q; unfold gameOracleR
  cases h : ρ (Sum.inr q) with
  | none => rfl
  | some a => exact (hx₂ q a h).symm

private abbrev GameWinL {R₁ R₂ : QueryTFNPProblem}
    (T : QueryDT (R₁.Q ⊕ R₂.Q) (R₁.Ans × R₂.Ans) (R₁.Sol ⊕ R₂.Sol)) (d : Nat)
    (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans)) : Prop :=
  ∃ T₁ : QueryDT R₁.Q R₁.Ans R₁.Sol, T₁.DepthLe d ∧
    ∀ x₁ : R₁.Q → R₁.Ans, (∀ q a, ρ (Sum.inl q) = some a → x₁ q = a.1) →
      ∃ x : R₁.Q ⊕ R₂.Q → R₁.Ans × R₂.Ans, (∀ q a, ρ q = some a → x q = a) ∧
        (∀ q, (x (Sum.inl q)).1 = x₁ q) ∧ T.eval x = Sum.inl (T₁.eval x₁)

private abbrev GameWinR {R₁ R₂ : QueryTFNPProblem}
    (T : QueryDT (R₁.Q ⊕ R₂.Q) (R₁.Ans × R₂.Ans) (R₁.Sol ⊕ R₂.Sol)) (d : Nat)
    (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans)) : Prop :=
  ∃ T₂ : QueryDT R₂.Q R₂.Ans R₂.Sol, T₂.DepthLe d ∧
    ∀ x₂ : R₂.Q → R₂.Ans, (∀ q a, ρ (Sum.inr q) = some a → x₂ q = a.2) →
      ∃ x : R₁.Q ⊕ R₂.Q → R₁.Ans × R₂.Ans, (∀ q a, ρ q = some a → x q = a) ∧
        (∀ q, (x (Sum.inr q)).2 = x₂ q) ∧ T.eval x = Sum.inr (T₂.eval x₂)

private theorem either_game {R₁ R₂ : QueryTFNPProblem} (d₁ : R₁.Ans) (d₂ : R₂.Ans)
    (T : QueryDT (R₁.Q ⊕ R₂.Q) (R₁.Ans × R₂.Ans) (R₁.Sol ⊕ R₂.Sol)) :
    ∀ (d : Nat) (ρ : R₁.Q ⊕ R₂.Q → Option (R₁.Ans × R₂.Ans)), T.DepthLe d →
      GameWinL T d ρ ∨ GameWinR T d ρ := by
  induction T with
  | leaf s =>
      intro d ρ _
      cases s with
      | inl s₁ =>
          exact Or.inl ⟨.leaf s₁, by cases d <;> trivial, fun x₁ hx₁ =>
            ⟨gameOracleL ρ x₁ d₁ d₂, gameOracleL_extends ρ x₁ d₁ d₂,
              gameOracleL_fst ρ x₁ d₁ d₂ hx₁, rfl⟩⟩
      | inr s₂ =>
          exact Or.inr ⟨.leaf s₂, by cases d <;> trivial, fun x₂ hx₂ =>
            ⟨gameOracleR ρ x₂ d₁ d₂, gameOracleR_extends ρ x₂ d₁ d₂,
              gameOracleR_snd ρ x₂ d₁ d₂ hx₂, rfl⟩⟩
  | branch q k ih =>
      intro d ρ hd
      cases d with
      | zero => exact False.elim hd
      | succ d' =>
          cases hρ : ρ q with
          | some a =>
              rcases ih a d' ρ (hd a) with ⟨T₁, hT₁, hw⟩ | ⟨T₂, hT₂, hw⟩
              · refine Or.inl ⟨T₁, QueryDT.depthLe_mono (Nat.le_succ d') hT₁, fun x₁ hx₁ => ?_⟩
                obtain ⟨x, hext, hfst, hev⟩ := hw x₁ hx₁
                refine ⟨x, hext, hfst, ?_⟩
                show (k (x q)).eval x = Sum.inl (T₁.eval x₁)
                rw [hext q a hρ]; exact hev
              · refine Or.inr ⟨T₂, QueryDT.depthLe_mono (Nat.le_succ d') hT₂, fun x₂ hx₂ => ?_⟩
                obtain ⟨x, hext, hsnd, hev⟩ := hw x₂ hx₂
                refine ⟨x, hext, hsnd, ?_⟩
                show (k (x q)).eval x = Sum.inr (T₂.eval x₂)
                rw [hext q a hρ]; exact hev
          | none =>
              cases q with
              | inl q₁ =>
                  by_cases hall : ∀ a₁ : R₁.Ans, ∃ a₂ : R₂.Ans,
                      GameWinL (k (a₁, a₂)) d' (restrictAt ρ (Sum.inl q₁) (a₁, a₂))
                  · left
                    choose a₂ T₁ hT₁ hw using hall
                    refine ⟨.branch q₁ T₁, fun a₁ => hT₁ a₁, fun x₁ hx₁ => ?_⟩
                    have hx₁' : ∀ q' b,
                        restrictAt ρ (Sum.inl q₁) (x₁ q₁, a₂ (x₁ q₁)) (Sum.inl q') = some b →
                          x₁ q' = b.1 := by
                      intro q' b hb
                      by_cases hq : q' = q₁
                      · rw [hq, restrictAt_self] at hb
                        rw [hq, ← Option.some.inj hb]
                      · have hne : (Sum.inl q' : R₁.Q ⊕ R₂.Q) ≠ Sum.inl q₁ :=
                          fun h => hq (Sum.inl.inj h)
                        rw [restrictAt_ne ρ _ hne] at hb
                        exact hx₁ q' b hb
                    obtain ⟨x, hext, hfst, hev⟩ := hw (x₁ q₁) x₁ hx₁'
                    obtain ⟨hext0, hxq⟩ := restrictAt_extends hρ _ hext
                    refine ⟨x, hext0, hfst, ?_⟩
                    show (k (x (Sum.inl q₁))).eval x = Sum.inl ((T₁ (x₁ q₁)).eval x₁)
                    rw [hxq]; exact hev
                  · right
                    obtain ⟨a₁, hno⟩ := not_forall.mp hall
                    rcases ih (a₁, d₂) d' (restrictAt ρ (Sum.inl q₁) (a₁, d₂)) (hd (a₁, d₂)) with
                      hL | ⟨T₂, hT₂, hw⟩
                    · exact absurd ⟨d₂, hL⟩ hno
                    · refine ⟨T₂, QueryDT.depthLe_mono (Nat.le_succ d') hT₂, fun x₂ hx₂ => ?_⟩
                      have hx₂' : ∀ q' b,
                          restrictAt ρ (Sum.inl q₁) (a₁, d₂) (Sum.inr q') = some b →
                            x₂ q' = b.2 := by
                        intro q' b hb
                        have hne : (Sum.inr q' : R₁.Q ⊕ R₂.Q) ≠ Sum.inl q₁ := fun h => by cases h
                        rw [restrictAt_ne ρ _ hne] at hb
                        exact hx₂ q' b hb
                      obtain ⟨x, hext, hsnd, hev⟩ := hw x₂ hx₂'
                      obtain ⟨hext0, hxq⟩ := restrictAt_extends hρ _ hext
                      refine ⟨x, hext0, hsnd, ?_⟩
                      show (k (x (Sum.inl q₁))).eval x = Sum.inr (T₂.eval x₂)
                      rw [hxq]; exact hev
              | inr q₂ =>
                  by_cases hall : ∀ a₂ : R₂.Ans, ∃ a₁ : R₁.Ans,
                      GameWinR (k (a₁, a₂)) d' (restrictAt ρ (Sum.inr q₂) (a₁, a₂))
                  · right
                    choose a₁ T₂ hT₂ hw using hall
                    refine ⟨.branch q₂ T₂, fun a₂ => hT₂ a₂, fun x₂ hx₂ => ?_⟩
                    have hx₂' : ∀ q' b,
                        restrictAt ρ (Sum.inr q₂) (a₁ (x₂ q₂), x₂ q₂) (Sum.inr q') = some b →
                          x₂ q' = b.2 := by
                      intro q' b hb
                      by_cases hq : q' = q₂
                      · rw [hq, restrictAt_self] at hb
                        rw [hq, ← Option.some.inj hb]
                      · have hne : (Sum.inr q' : R₁.Q ⊕ R₂.Q) ≠ Sum.inr q₂ :=
                          fun h => hq (Sum.inr.inj h)
                        rw [restrictAt_ne ρ _ hne] at hb
                        exact hx₂ q' b hb
                    obtain ⟨x, hext, hsnd, hev⟩ := hw (x₂ q₂) x₂ hx₂'
                    obtain ⟨hext0, hxq⟩ := restrictAt_extends hρ _ hext
                    refine ⟨x, hext0, hsnd, ?_⟩
                    show (k (x (Sum.inr q₂))).eval x = Sum.inr ((T₂ (x₂ q₂)).eval x₂)
                    rw [hxq]; exact hev
                  · left
                    obtain ⟨a₂, hno⟩ := not_forall.mp hall
                    rcases ih (d₁, a₂) d' (restrictAt ρ (Sum.inr q₂) (d₁, a₂)) (hd (d₁, a₂)) with
                      ⟨T₁, hT₁, hw⟩ | hR
                    · refine ⟨T₁, QueryDT.depthLe_mono (Nat.le_succ d') hT₁, fun x₁ hx₁ => ?_⟩
                      have hx₁' : ∀ q' b,
                          restrictAt ρ (Sum.inr q₂) (d₁, a₂) (Sum.inl q') = some b →
                            x₁ q' = b.1 := by
                        intro q' b hb
                        have hne : (Sum.inl q' : R₁.Q ⊕ R₂.Q) ≠ Sum.inr q₂ := fun h => by cases h
                        rw [restrictAt_ne ρ _ hne] at hb
                        exact hx₁ q' b hb
                      obtain ⟨x, hext, hfst, hev⟩ := hw x₁ hx₁'
                      obtain ⟨hext0, hxq⟩ := restrictAt_extends hρ _ hext
                      refine ⟨x, hext0, hfst, ?_⟩
                      show (k (x (Sum.inr q₂))).eval x = Sum.inl (T₁.eval x₁)
                      rw [hxq]; exact hev
                    · exact absurd ⟨d₁, hR⟩ hno

private theorem solvesDT_either_aux {R₁ R₂ : QueryTFNPProblem} (d₁ : R₁.Ans) (d₂ : R₂.Ans)
    {d : Nat} (T : QueryDT (R₁.Q ⊕ R₂.Q) (R₁.Ans × R₂.Ans) (R₁.Sol ⊕ R₂.Sol)) (hT : T.DepthLe d)
    (hver : ∀ x : R₁.Q ⊕ R₂.Q → R₁.Ans × R₂.Ans, eitherVerify R₁ R₂ x (T.eval x)) :
    SolvesDT d R₁ ∨ SolvesDT d R₂ := by
  rcases either_game d₁ d₂ T d (fun _ => none) hT with ⟨T₁, hT₁, hw⟩ | ⟨T₂, hT₂, hw⟩
  · refine Or.inl ⟨T₁, hT₁, fun x₁ => ?_⟩
    obtain ⟨x, -, hfst, hev⟩ := hw x₁ (fun _ _ h => (Option.some_ne_none _ h.symm).elim)
    have hv := hver x
    rw [hev] at hv
    have hv' : R₁.Verify (fun q => (x (Sum.inl q)).1) (T₁.eval x₁) := hv
    rw [funext hfst] at hv'
    exact hv'
  · refine Or.inr ⟨T₂, hT₂, fun x₂ => ?_⟩
    obtain ⟨x, -, hsnd, hev⟩ := hw x₂ (fun _ _ h => (Option.some_ne_none _ h.symm).elim)
    have hv := hver x
    rw [hev] at hv
    have hv' : R₂.Verify (fun q => (x (Sum.inr q)).2) (T₂.eval x₂) := hv
    rw [funext hsnd] at hv'
    exact hv'

/-- **Exact Feasible Disjunction for Decision-Tree Depth (`solvesDT_eitherProblem_disjunction`):**
if `eitherProblem R₁ R₂` is solvable by a depth-`d` decision tree, then already `R₁` or `R₂` is
solvable in depth `d` (a determinacy argument on the tree, with the `R₁`-queries and
`R₂`-queries played by opposing players). `d₁`, `d₂` witness that answers exist. -/
theorem solvesDT_eitherProblem_disjunction {R₁ R₂ : QueryTFNPProblem} (d₁ : R₁.Ans)
    (d₂ : R₂.Ans) {d : Nat} (h : SolvesDT d (eitherProblem R₁ R₂)) :
    SolvesDT d R₁ ∨ SolvesDT d R₂ := by
  obtain ⟨T, hT, hver⟩ := h
  exact solvesDT_either_aux d₁ d₂ T hT hver

/-- Decision-tree depth lower bound for `EndOfLine`: a depth-`d` solver forces `n ≤ d + 1`. -/
theorem endOfLine_solvesDT_lower_bound {n d : Nat} (h : SolvesDT d (endOfLineProblem n)) :
    n ≤ d + 1 := by
  obtain ⟨r⟩ := solvesDT_reduces_to_target (T := iterProblem 0) (0 : Fin (0 + 1)) h
  have hlb := endOfLine_not_queryRed_to_iter r
  omega

/-- Decision-tree depth lower bound for `Iter`: a depth-`d` solver forces
`N < (3 * d + 9) ^ 2` (via the pyramid search problem and its Nullstellensatz degree bound). -/
theorem iter_solvesDT_lower_bound {N d : Nat} (h : SolvesDT d (iterProblem N)) :
    N < (3 * d + 9) ^ 2 := by
  by_contra hge
  have hN : (3 * d + 8 + 1) * (3 * d + 8 + 1) ≤ N := by
    have h1 : (3 * d + 9) ^ 2 ≤ N := Nat.le_of_not_lt hge
    have h2 : (3 * d + 8 + 1) * (3 * d + 8 + 1) = (3 * d + 9) ^ 2 := by ring
    omega
  have h1 : SolvesDT (1 * d + 0) (iterProblem ((3 * d + 8 + 1) * (3 * d + 8 + 1))) :=
    (iter_pad hN).solvesDT h
  have h2 : SolvesDT (3 * (1 * d + 0) + 3) (pyrSearchProblem (3 * d + 8)) :=
    (pyr_reduces_to_iter (3 * d + 8)).solvesDT h1
  obtain ⟨r⟩ := solvesDT_reduces_to_target
    (T := modPCountProblem 2 0 Nat.prime_two.two_le) (fun _ => (0 : Fin (2 * 0 + 1))) h2
  have hlb := pyr_not_queryRed_to_modPCount Nat.prime_two r
  omega

/-- **Decision-Tree Lower Bound for `EitherSolution` (`eitherSolution_solvesDT_lower_bound`):**
any depth-`d` solver for `eitherSolutionProblem N` forces `N < (3 * d + 9) ^ 2`, by feasible
disjunction for decision trees plus the `EndOfLine` and `Iter` depth lower bounds. -/
theorem eitherSolution_solvesDT_lower_bound {N d : Nat}
    (h : SolvesDT d (eitherSolutionProblem N)) : N < (3 * d + 9) ^ 2 := by
  rcases solvesDT_eitherProblem_disjunction (R₁ := endOfLineProblem N) (R₂ := iterProblem N)
    (none : Option (Fin (N + 1))) (0 : Fin (N + 1)) h with h1 | h2
  · have hlb := endOfLine_solvesDT_lower_bound h1
    have h9 : 3 * d + 9 ≤ (3 * d + 9) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  · exact iter_solvesDT_lower_bound h2

/-- **`eitherSolutionProblem ∉ FP^{dt}` (`eitherSolution_not_in_fp`):** the `CLS`-complete
family has no polylogarithmic-depth decision-tree solvers. -/
theorem eitherSolution_not_in_fp : ¬ InFP eitherSolutionProblem := by
  rintro ⟨c, k, hsol⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 1 ((3 * c + 9) ^ 2) (2 * k) (by decide)
  have hlt := hN₀ N₀ (le_refl _)
  have hlb := eitherSolution_solvesDT_lower_bound (hsol N₀)
  have hL1 : 1 ≤ Nat.log 2 (N₀ + 2) + 1 := Nat.le_add_left 1 _
  rw [Nat.div_one] at hlt
  generalize Nat.log 2 (N₀ + 2) + 1 = L at hlt hlb hL1
  have hP : 1 ≤ L ^ k := Nat.one_le_pow _ _ hL1
  have h1 : 3 * (c * L ^ k) + 9 ≤ (3 * c + 9) * L ^ k := by
    have h2 : (3 * c + 9) * L ^ k = 3 * (c * L ^ k) + 9 * L ^ k := by ring
    omega
  have hle : (3 * (c * L ^ k) + 9) ^ 2 ≤ (3 * c + 9) ^ 2 * L ^ (2 * k) := by
    have h3 : ((3 * c + 9) * L ^ k) ^ 2 = (3 * c + 9) ^ 2 * L ^ (2 * k) := by ring
    rw [← h3]; exact Nat.pow_le_pow_left h1 2
  exact absurd (lt_of_lt_of_le hlb (le_trans hle (le_of_lt hlt))) (lt_irrefl _)

/-- Strict inclusion `FP^{dt} ⊊ CLS^{dt}` (`fp_strict_subset_cls`). -/
theorem fp_strict_subset_cls : QueryClassStrictSubset InFP InCLS :=
  ⟨fun _ h => (inCLS_iff_inPPADCapPLS _).mpr
      ⟨(fp_dt_subset_pls_cap_ppad h).2, (fp_dt_subset_pls_cap_ppad h).1⟩,
   ⟨eitherSolutionProblem, eitherSolution_in_cls, eitherSolution_not_in_fp⟩⟩

/-- Strict inclusion `CLS^{dt} ⊊ PPAD^{dt}` (`cls_strict_subset_ppad`). -/
theorem cls_strict_subset_ppad : QueryClassStrictSubset InCLS InPPAD :=
  ⟨fun _ h => ((inCLS_iff_inPPADCapPLS _).mp h).1,
   endOfLineProblem, endOfLine_in_ppad,
   fun h => endOfLine_not_in_pls ((inCLS_iff_inPPADCapPLS _).mp h).2⟩

/-- Strict inclusion `CLS^{dt} ⊊ PLS^{dt}` (`cls_strict_subset_pls`). -/
theorem cls_strict_subset_pls : QueryClassStrictSubset InCLS InPLS :=
  ⟨fun _ h => ((inCLS_iff_inPPADCapPLS _).mp h).2,
   sodProblem, sod_in_pls,
   fun h => sod_not_in_ppad ((inCLS_iff_inPPADCapPLS _).mp h).1⟩

/-- **FGHS / DP Continuous Local Optimization Chain (`fghs_continuous_local_opt_cls_bridge`):**
packages the continuous side of `CLS = PPAD ∩ PLS` proved in the two preceding modules:
1. every solution of the promise-valid `2D-KKT`, `GD-LocalSearch`, or `ContinuousLocalOpt`
   instance built from a discrete pair `(eol, iter)` yields an `EitherSolution eol iter` witness;
2. `SymmLCP`, unit-box `GD-LocalSearch`, and `ContractionMap` reduce to `ContinuousLocalOpt`;
3. every `ContinuousLocalOptInstance` reduces both to a discrete `Iter` instance (`PLS` side)
   and to a discrete `EndOfLine` instance (`PPAD` side). -/
theorem fghs_continuous_local_opt_cls_bridge :
    (∀ {eolN iterN : Nat} (heol : 2 ≤ eolN) (eol : PreprocEoLInstance eolN)
      (iter : PreprocIterInstance iterN),
      (∀ w, (fghsKKTInstance heol eol iter).IsSolution w →
        ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s) ∧
      (∀ w, (fghsGDInstance heol eol iter).IsSolution w →
        ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s) ∧
      (∀ w, (gdLocalSearchToContinuousLocalOpt (fghsGDInstance heol eol iter)).IsSolution w →
        ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s)) ∧
    (∀ {d : Nat} (S : SymmLCPInstance d) (w : Vec d ⊕ (Vec d × Vec d)),
      (symmLCPToGDLocalSearch S).IsSolution w → ∃ x : Vec d, S.IsSolution x) ∧
    (∀ {m d : Nat} (G : GDLocalSearchInstance m d),
      (∀ x : Vec d, G.domain.mem x ↔ UnitBoxMem x) → G.proj = projUnitBox →
      ∀ w : Vec d ⊕ (Vec d × Vec d), (gdLocalSearchToContinuousLocalOpt G).IsSolution w →
        ∃ u : Vec d ⊕ (Vec d × Vec d), G.IsSolution u) ∧
    (∀ {d : Nat} (C : ContractionMapInstance d) (w : Vec d ⊕ (Vec d × Vec d)),
      (contractionMapToContinuousLocalOpt C).IsSolution w →
        ∃ u : Vec d ⊕ (Vec d × Vec d), C.IsSolution u) ∧
    (∀ {d : Nat} (I : ContinuousLocalOptInstance d),
      (∀ u, (continuousLocalOptToIter I).IsSolution u →
        ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w) ∧
      (∀ v, (continuousLocalOptToEoL I).IsSolution v →
        ∃ w : Vec d ⊕ (Vec d × Vec d), I.IsSolution w)) :=
  ⟨fun heol eol iter =>
      ⟨fun _ hw => fghs_either_solution_to_2d_kkt_promise heol eol iter hw,
       fun _ hw => fghs_either_solution_to_gd_local_search heol eol iter hw,
       fun _ hw => (fghs_either_solution_to_continuous_local_opt heol eol iter).2 hw⟩,
   fun S _ hw => symmLCP_to_gdLocalSearch S hw,
   fun G hdom hproj w hw => (gdLocalSearch_unitBox_to_continuousLocalOpt G hdom hproj).2 w hw,
   fun C _ hw => contractionMap_to_continuousLocalOpt C hw,
   fun I => ⟨fun _ hu => continuousLocalOpt_to_iter I hu,
             fun v hv => continuousLocalOpt_to_eol I v hv⟩⟩


/-- `EOPL ∈ CLS^{dt} = PPAD^{dt} ∩ PLS^{dt}` (`eopl_in_cls`). -/
theorem eopl_in_cls : InCLS eoplQueryProblem :=
  (inCLS_iff_inPPADCapPLS eoplQueryProblem).mpr ⟨eopl_in_ppad, eopl_in_pls⟩

/-! ## Section 2: Converse Compiler `EOPL` (`QueryReduces`) → `RevRes` (`GHJMPRT '24`) -/

private theorem flatMap_singleton_eq_map {α β : Type} (L : List α) (f : α → β) :
    L.flatMap (fun a => [f a]) = L.map f := by
  induction L with
  | nil => rfl
  | cons a rs ih => simp [ih]

private theorem flatMap_nil_eq_nil {α β : Type} (L : List α) :
    L.flatMap (fun _ => ([] : List β)) = [] := by
  induction L with
  | nil => rfl
  | cons _ rs ih => simp [ih]

private theorem flatMap_ite_singleton_eq_filter_map {α β : Type} (L : List α)
    (P : α → Bool) (f : α → β) :
    L.flatMap (fun a => if P a = true then [f a] else []) = (L.filter P).map f := by
  induction L with
  | nil => rfl
  | cons a rs ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      cases P a <;> simp

private theorem falsifiedCount_filter_map_fst {n : Nat} {α : Type} (L : List (Clause n × α))
    (P : Clause n × α → Bool) (x : Assignment n) (Q : Prop) [Decidable Q]
    (hP : ∀ q ∈ L, q.1.eval x = false → (P q = true ↔ Q)) :
    falsifiedCount ((L.filter P).map Prod.fst) x =
      if Q then falsifiedCount (L.map Prod.fst) x else 0 := by
  induction L with
  | nil => simp [falsifiedCount]
  | cons q rest ih =>
      have ih' := ih fun q' hq' => hP q' (List.mem_cons_of_mem _ hq')
      rw [List.filter_cons]
      cases hPq : P q with
      | true =>
          simp only [↓reduceIte, List.map_cons, falsifiedCount, ih']
          by_cases hqf : q.1.eval x = false
          · have hQ := (hP q List.mem_cons_self hqf).mp hPq
            simp [hqf, hQ]
          · simp [hqf]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, falsifiedCount, ih']
          by_cases hqf : q.1.eval x = false
          · have hnc : ¬ Q := fun hq => by
              have ht := (hP q List.mem_cons_self hqf).mpr hq
              rw [hPq] at ht; cases ht
            simp [hnc]
          · simp [hqf]

private theorem revRes_chain_filter_fst {n w : Nat} {α : Type} {F : CNF n}
    (L : List (Clause n × α)) (P : Clause n × α → Bool)
    (h : ∀ q ∈ L, ∃ ss : List (RevResStep n),
      revResChainValid F [q.1] ss (if P q = true then [q.1] else []) ∧
      ∀ st ∈ ss, st.activeWidth ≤ w) :
    ∃ ss : List (RevResStep n),
      revResChainValid F (L.map Prod.fst) ss ((L.filter P).map Prod.fst) ∧
      ∀ st ∈ ss, st.activeWidth ≤ w := by
  obtain ⟨ss, hv, hw⟩ := revRes_chain_flatMap (F := F) (fun q => [q.1])
    (fun q => if P q = true then [q.1] else []) L h
  rw [flatMap_singleton_eq_map L Prod.fst,
      flatMap_ite_singleton_eq_filter_map L P Prod.fst] at hv
  exact ⟨ss, hv, hw⟩

private theorem perm_append_left_swap {α : Type} (a b c : List α) :
    (a ++ (b ++ c)).Perm (b ++ (a ++ c)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right c

private theorem perm_flatMap_extract_ite {α β : Type} [DecidableEq α]
    (xs : List α) (a₀ : α) (seg : List β) (g : α → List β)
    (hnd : xs.Nodup) (hin : a₀ ∈ xs) :
    (xs.flatMap fun a => (if a = a₀ then seg else []) ++ g a).Perm
      (seg ++ xs.flatMap g) := by
  induction xs with
  | nil => cases hin
  | cons a as ih =>
      obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rcases List.mem_cons.mp hin with rfl | hmem
      · rw [ite_eq_left rfl, List.append_assoc]
        apply List.Perm.append_left
        have hrest : (as.flatMap fun x => (if x = a₀ then seg else []) ++ g x) = as.flatMap g := by
          apply List.flatMap_congr; intro x hx
          have hne : x ≠ a₀ := fun heq => han (heq ▸ hx)
          rw [ite_eq_right hne, List.nil_append]
        rw [hrest]
      · have hne : a ≠ a₀ := fun heq => han (heq ▸ hmem)
        rw [ite_eq_right hne, List.nil_append]
        exact (List.Perm.append_left (g a) (ih hnd' hmem)).trans
          (perm_append_left_swap (g a) seg (as.flatMap g))

/-- **Converse Compilation `EOPL` (`QueryReduces`) → `RevRes` (`eopl_dt_to_revRes`, `GHJMPRT '24`):**
any black-box decision-tree reduction `r : DTReduction qd sd (cnfSearchProb F hunsat)
(eoplQueryProblem M)` compiles into a valid Reversible Resolution refutation `π : RevResProof F`
of width `π.width ≤ 3 * qd + sd`. -/
theorem eopl_dt_to_revRes {n qd sd M : Nat} {F : CNF n} {hunsat : F.Unsatisfiable}
    (r : DTReduction qd sd (cnfSearchProb F hunsat) (eoplQueryProblem M)) :
    ∃ π : RevResProof F, π.width ≤ 3 * qd + sd := by
  classical
  let qMap : Fin (M + 1) → QueryDT (Fin n) Bool (EOPLAns M) := r.queryMap
  have hqDep : ∀ q : Fin (M + 1), (qMap q).DepthLe qd := r.queryDepth
  let sim : Assignment n → Fin (M + 1) → EOPLAns M := fun x q => (qMap q).eval x
  have hkill : ∀ (v : Fin (M + 1)) (c : Clause n), NonTaut c →
      (∀ x : Assignment n, c.eval x = false → eoplVerify (sim x) v) →
      ∃ steps : List (RevResStep n),
        revResChainValid F [c] steps [] ∧ ∀ st ∈ steps, st.activeWidth ≤ clauseWidth c + sd :=
    fun v c hnt hv => killClause_chain r v c hnt hv
  let W := 3 * qd + sd
  let allV : List (Fin (M + 1)) := List.finRange (M + 1)
  let edgeRaw (u v : Fin (M + 1)) : List (Clause n × (EOPLAns M × EOPLAns M)) :=
    (dtRefine (qMap u) []).flatMap fun p₁ =>
      (dtRefine (qMap v) p₁.1).map fun p₂ => (p₂.1, (p₁.2, p₂.2))
  let edgeCross (p : Nat) (u v : Fin (M + 1)) : List (Clause n) :=
    ((edgeRaw u v).filter fun q =>
      decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧
        p ≤ q.2.2.2.2.val)).map Prod.fst
  let cutAt (p : Nat) : List (Clause n) :=
    if p = 0 then [[]]
    else allV.flatMap fun u => allV.flatMap fun v => edgeCross p u v
  have hedgeRaw_props : ∀ (u v : Fin (M + 1)),
      (∀ q ∈ edgeRaw u v, NonTaut q.1 ∧ clauseWidth q.1 ≤ 2 * qd) ∧
      (∀ x, falsifiedCount ((edgeRaw u v).map Prod.fst) x = 1) ∧
      (∀ q ∈ edgeRaw u v, ∀ x, q.1.eval x = false →
        q.2.1 = sim x u ∧ q.2.2 = sim x v ∧
        ∀ lt : Lit n, lt ∈ q.1 ↔
          (lt.var ∈ (qMap u).trace x ∨ lt.var ∈ (qMap v).trace x) ∧
          lt.sign = !(x lt.var)) := by
    intro u v
    have hnt0 : NonTaut ([] : Clause n) := fun _ h => (List.not_mem_nil h.1).elim
    obtain ⟨_, _, _, hnt1⟩ := dtRefine_chain (F := F) (qMap u) (hqDep u) [] hnt0
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨p₁, hp₁, hq₂⟩ := List.mem_flatMap.mp hq
      obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hq₂
      obtain ⟨_, _, _, hnt2⟩ := dtRefine_chain (F := F) (qMap v) (hqDep v)
        p₁.1 (hnt1 p₁ hp₁).1
      exact ⟨(hnt2 p₂ hp₂).1, by have := (hnt1 p₁ hp₁).2; have := (hnt2 p₂ hp₂).2; simp at *; omega⟩
    · intro x
      have hspec1 := dtRefine_spec (qMap u) [] x rfl
      have haux : ∀ (L : List (Clause n × EOPLAns M)),
          falsifiedCount ((L.flatMap fun p₁ =>
            (dtRefine (qMap v) p₁.1).map fun p₂ => (p₂.1, (p₁.2, p₂.2))).map Prod.fst) x =
          falsifiedCount (L.map Prod.fst) x := by
        intro L; induction L with
        | nil => rfl
        | cons p₁ rest ih =>
            simp only [List.flatMap_cons, List.map_append, falsifiedCount_append, ih,
              List.map_cons, falsifiedCount]
            have hmp : (((dtRefine (qMap v) p₁.1).map fun p₂ => (p₂.1, (p₁.2, p₂.2))).map Prod.fst) =
                (dtRefine (qMap v) p₁.1).map Prod.fst := by
              rw [List.map_map]; rfl
            rw [hmp]
            cases hp1 : p₁.1.eval x with
            | false => rw [ite_eq_left rfl, (dtRefine_spec (qMap v) p₁.1 x hp1).1]
            | true => rw [ite_eq_right (by decide), dtRefine_eval_true_zero (qMap v) p₁.1 hp1]
      dsimp only [edgeRaw]
      rw [haux, hspec1.1]
    · intro q hq x hqf
      obtain ⟨p₁, hp₁, hq₂⟩ := List.mem_flatMap.mp hq
      obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hq₂
      have hp₁f : p₁.1.eval x = false := by
        cases h1 : p₁.1.eval x with
        | false => rfl
        | true =>
            have h0 := dtRefine_eval_true_zero (qMap v) p₁.1 h1
            have hpos := (falsifiedCount_pos_iff _ x).mpr
              ⟨p₂.1, List.mem_map.mpr ⟨p₂, hp₂, rfl⟩, hqf⟩
            omega
      obtain ⟨ho₁, hl₁⟩ := (dtRefine_spec (qMap u) [] x rfl).2 p₁ hp₁ hp₁f
      obtain ⟨ho₂, hl₂⟩ := (dtRefine_spec (qMap v) p₁.1 x hp₁f).2 p₂ hp₂ hqf
      refine ⟨ho₁, ho₂, fun lt => ?_⟩
      rw [hl₂ lt, hl₁ lt]; simp only [List.not_mem_nil, false_or]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by tauto, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
  have hedgeCross_cnt : ∀ (p : Nat) (u v : Fin (M + 1)) (x : Assignment n),
      falsifiedCount (edgeCross p u v) x =
        if eoplEdge (sim x) u v ∧ (sim x u).2.2.val < p ∧ p ≤ (sim x v).2.2.val then 1 else 0 := by
    intro p u v x
    obtain ⟨_, hcnt1, hmem⟩ := hedgeRaw_props u v
    let P : Clause n × (EOPLAns M × EOPLAns M) → Bool := fun q =>
      decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧ p ≤ q.2.2.2.2.val)
    rw [falsifiedCount_filter_map_fst (edgeRaw u v) P x
      (eoplEdge (sim x) u v ∧ (sim x u).2.2.val < p ∧ p ≤ (sim x v).2.2.val) (fun q hq hqf => by
      obtain ⟨h1, h2, _⟩ := hmem q hq x hqf
      simp only [P, decide_eq_true_eq, h1, h2, eoplEdge]
      constructor
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, Nat.lt_of_lt_of_le c d⟩, c, d⟩
      · rintro ⟨⟨a, b, _⟩, c, d⟩; exact ⟨a, b, c, d⟩), hcnt1 x]
  -- Step 1: `cutAt 0 = [[]] →* cutAt 1`
  have hstep0 : ∃ steps : List (RevResStep n),
      revResChainValid F (cutAt 0) steps (cutAt 1) ∧ ∀ st ∈ steps, st.activeWidth ≤ W := by
    have hnt0 : NonTaut ([] : Clause n) := fun _ h => (List.not_mem_nil h.1).elim
    obtain ⟨s0, hv0, hw0, hnt_a0⟩ := dtRefine_chain (F := F) (qMap 0) (hqDep 0) [] hnt0
    let L0 := dtRefine (qMap 0) []
    let expand0 : Clause n × EOPLAns M → List (Clause n) := fun p =>
      if p.2.2.2 = 0 then
        match p.2.2.1 with
        | none => []
        | some w => ((dtRefine (qMap w) p.1).filter fun q =>
            decide (q.2.1 = some 0 ∧ (0 : Fin (M + 1)) < q.2.2.2)).map Prod.fst
      else []
    have hL0_to_exp : ∃ ss : List (RevResStep n),
        revResChainValid F (L0.map Prod.fst) ss (L0.flatMap expand0) ∧
        ∀ st ∈ ss, st.activeWidth ≤ W := by
      have hper : ∀ p ∈ L0, ∃ ss : List (RevResStep n),
          revResChainValid F [p.1] ss (expand0 p) ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
        intro p hp
        have hntp := (hnt_a0 p hp).1
        have hcwp : clauseWidth p.1 ≤ qd := by simpa using (hnt_a0 p hp).2
        dsimp only [expand0]
        by_cases hp0 : p.2.2.2 = 0
        · rw [ite_eq_left hp0]
          cases hsu : p.2.2.1 with
          | none =>
              obtain ⟨sk, hvk, hwk⟩ := hkill 0 p.1 hntp fun x hpf => by
                have ho : p.2 = sim x 0 := ((dtRefine_spec (qMap 0) [] x rfl).2 p hp hpf).1
                refine Or.inl ⟨rfl, Or.inr (Or.inr fun ⟨w, hw⟩ => ?_)⟩
                have h1 := hw.1; rw [← ho, hsu] at h1; cases h1
              exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs) (by omega)⟩
          | some w =>
              obtain ⟨sw, hvw, hww, hntw⟩ :=
                dtRefine_chain (F := F) (qMap w) (hqDep w) p.1 hntp
              let Qw := dtRefine (qMap w) p.1
              have hfilt : ∃ sk : List (RevResStep n),
                  revResChainValid F (Qw.map Prod.fst) sk
                    ((Qw.filter fun q => decide (q.2.1 = some 0 ∧ (0 : Fin (M + 1)) < q.2.2.2)).map Prod.fst) ∧
                  ∀ st ∈ sk, st.activeWidth ≤ W := by
                have hq : ∀ q ∈ Qw, ∃ ss : List (RevResStep n),
                    revResChainValid F [q.1] ss
                      (if decide (q.2.1 = some 0 ∧ (0 : Fin (M + 1)) < q.2.2.2) then [q.1] else []) ∧
                    ∀ st ∈ ss, st.activeWidth ≤ W := by
                  intro q hq
                  by_cases hc : decide (q.2.1 = some 0 ∧ (0 : Fin (M + 1)) < q.2.2.2) = true
                  · rw [ite_eq_left hc]; exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
                  · rw [ite_eq_right hc]
                    obtain ⟨sk, hvk, hwk⟩ := hkill 0 q.1 (hntw q hq).1 fun x hqf => by
                      have hpf : p.1.eval x = false := by
                        cases h1 : p.1.eval x with
                        | false => rfl
                        | true =>
                            have h0 : falsifiedCount (Qw.map Prod.fst) x = 0 :=
                              dtRefine_eval_true_zero (qMap w) p.1 h1
                            have hpos := (falsifiedCount_pos_iff _ x).mpr
                              ⟨q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, hqf⟩
                            omega
                      have ho0 : p.2 = sim x 0 := ((dtRefine_spec (qMap 0) [] x rfl).2 p hp hpf).1
                      have how : q.2 = sim x w := ((dtRefine_spec (qMap w) p.1 x hpf).2 q hq hqf).1
                      refine Or.inl ⟨rfl, Or.inr (Or.inr fun ⟨z, hz⟩ => ?_)⟩
                      have hz1 : z = w := Option.some.inj (by rw [← hz.1, ← ho0, hsu])
                      subst hz1
                      have hbad : q.2.1 = some 0 ∧ (0 : Fin (M + 1)) < q.2.2.2 :=
                        ⟨how.symm ▸ hz.2.1, by rw [how, ← hp0, ho0]; exact hz.2.2⟩
                      exact hc (decide_eq_true hbad)
                    exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs)
                      (by have := (hntw q hq).2; omega)⟩
                exact revRes_chain_filter_fst Qw
                  (fun q => decide (q.2.1 = some 0 ∧ (0 : Fin (M + 1)) < q.2.2.2)) hq
              obtain ⟨sk, hvk, hwk⟩ := hfilt
              refine ⟨sw ++ sk, revResChainValid_append hvw hvk, fun s hs => ?_⟩
              rcases List.mem_append.mp hs with h1 | h2
              · exact Nat.le_trans (hww s h1) (by omega)
              · exact hwk s h2
        · rw [ite_eq_right hp0]
          obtain ⟨sk, hvk, hwk⟩ := hkill 0 p.1 hntp fun x hpf => by
            have ho : p.2 = sim x 0 := ((dtRefine_spec (qMap 0) [] x rfl).2 p hp hpf).1
            exact Or.inl ⟨rfl, Or.inl (ho ▸ hp0)⟩
          exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs) (by omega)⟩
      obtain ⟨ss, hv, hw⟩ := revRes_chain_flatMap (F := F) (fun p => [p.1]) expand0 L0 hper
      have hL : L0.flatMap (fun p => [p.1]) = L0.map Prod.fst :=
        flatMap_singleton_eq_map L0 Prod.fst
      rw [hL] at hv; exact ⟨ss, hv, hw⟩
    -- Meanwhile from `cutAt 1`, kill all `u ≠ 0` edges (non-zero sources with `pot u = 0`)
    let cut1Zero : List (Clause n) := allV.flatMap fun w => edgeCross 1 0 w
    have hcut1_to_zero : ∃ ss : List (RevResStep n),
        revResChainValid F (cutAt 1) ss cut1Zero ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
      have hperU : ∀ u ∈ allV, ∃ ss : List (RevResStep n),
          revResChainValid F (allV.flatMap fun w => edgeCross 1 u w) ss
            (if u = 0 then allV.flatMap fun w => edgeCross 1 0 w else []) ∧
          ∀ st ∈ ss, st.activeWidth ≤ W := by
        intro u _
        by_cases hu0 : u = 0
        · subst hu0; rw [ite_eq_left rfl]; exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
        · rw [ite_eq_right hu0]
          have hperW : ∀ w ∈ allV, ∃ ss : List (RevResStep n),
              revResChainValid F (edgeCross 1 u w) ss [] ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
            intro w _
            obtain ⟨hntw, _, hmemw⟩ := hedgeRaw_props u w
            have hperC : ∀ c ∈ edgeCross 1 u w, ∃ ss : List (RevResStep n),
                revResChainValid F [c] ss [] ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
              intro c hc
              obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hc
              obtain ⟨hq_in, hq_cond⟩ := List.mem_filter.mp hqf
              obtain ⟨hsu, hpv, hlt1, hge1⟩ := of_decide_eq_true hq_cond
              obtain ⟨sk, hvk, hwk⟩ := hkill u q.1 (hntw q hq_in).1 fun x hcf => by
                obtain ⟨ho1, ho2, _⟩ := hmemw q hq_in x hcf
                refine Or.inr (Or.inr ⟨hu0, ⟨w, ho1 ▸ hsu, ho2 ▸ hpv,
                  by rw [← ho1, ← ho2]; exact Nat.lt_of_lt_of_le hlt1 hge1⟩, ?_⟩)
                rintro ⟨z, hz⟩
                have hlt0 : (sim x z).2.2.val < (sim x u).2.2.val := hz.2.2
                rw [← ho1] at hlt0; omega
              exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs) (by have := (hntw q hq_in).2; omega)⟩
            obtain ⟨ss, hv, hw⟩ := revRes_chain_flatMap (F := F) (fun c => [c]) (fun _ => [])
              (edgeCross 1 u w) hperC
            have hL : (edgeCross 1 u w).flatMap (fun c => [c]) = edgeCross 1 u w := by
              simp
            have hR : (edgeCross 1 u w).flatMap (fun _ => ([] : List (Clause n))) = [] :=
              flatMap_nil_eq_nil _
            rw [hL, hR] at hv; exact ⟨ss, hv, hw⟩
          obtain ⟨ss, hv, hw⟩ := revRes_chain_flatMap (F := F) (fun w => edgeCross 1 u w)
            (fun _ => []) allV hperW
          have hR : allV.flatMap (fun _ => ([] : List (Clause n))) = [] :=
            flatMap_nil_eq_nil allV
          rw [hR] at hv; exact ⟨ss, hv, hw⟩
      obtain ⟨ss, hv, hw⟩ := revRes_chain_flatMap (F := F)
        (fun u => allV.flatMap fun w => edgeCross 1 u w)
        (fun u => if u = 0 then allV.flatMap fun w => edgeCross 1 0 w else []) allV hperU
      have hR : allV.flatMap (fun u => if u = 0 then cut1Zero else []) = cut1Zero := by
        have hgen : ∀ (us : List (Fin (M + 1))), (0 : Fin (M + 1)) ∈ us → us.Nodup →
            us.flatMap (fun u => if u = 0 then cut1Zero else []) = cut1Zero := by
          intro us h0 hnd
          induction us with
        | nil => cases h0
        | cons a rs ih =>
            obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.flatMap_cons]
            rcases List.mem_cons.mp h0 with rfl | hmem
            · rw [ite_eq_left rfl]
              have hrest : ∀ (zs : List (Fin (M + 1))), (0 : Fin (M + 1)) ∉ zs →
                  zs.flatMap (fun u => if u = 0 then cut1Zero else []) = [] := by
                intro zs hnin
                induction zs with
                | nil => rfl
                | cons b bs ihb =>
                    have hne : b ≠ 0 := fun heq => hnin (heq ▸ List.mem_cons_self)
                    simp only [List.flatMap_cons, ite_eq_right hne, List.nil_append]
                    exact ihb fun h => hnin (List.mem_cons_of_mem _ h)
              rw [hrest rs han, List.append_nil]
            · have hne : a ≠ 0 := fun heq => han (heq ▸ hmem)
              rw [ite_eq_right hne, List.nil_append]
              exact ih hmem hnd'
        exact hgen allV (List.mem_finRange 0) (List.nodup_finRange (M + 1))
      dsimp only [cutAt]; rw [ite_eq_right (by decide : (1 : Nat) ≠ 0)]
      exact ⟨ss, hR ▸ hv, hw⟩
    -- Match `L0.flatMap expand0` with `cut1Zero` via `revRes_of_equiv_cover`
    have hmid : ∃ ss : List (RevResStep n),
        revResChainValid F (L0.flatMap expand0) ss cut1Zero ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
      have hntL : ∀ c ∈ L0.flatMap expand0, NonTaut c ∧ clauseWidth c ≤ 2 * qd := by
        intro c hc
        obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hc
        dsimp only [expand0] at hcp
        split_ifs at hcp with hp0
        · cases hsu : p.2.2.1 with
          | none => rw [hsu] at hcp; cases hcp
          | some w =>
              rw [hsu] at hcp
              obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hcp
              obtain ⟨hq_in, _⟩ := List.mem_filter.mp hqf
              obtain ⟨_, _, _, hntw⟩ := dtRefine_chain (F := F) (qMap w) (hqDep w)
                p.1 (hnt_a0 p hp).1
              exact ⟨(hntw q hq_in).1,
                by have := (hnt_a0 p hp).2; have := (hntw q hq_in).2; simp at *; omega⟩
        · cases hcp
      have hntR : ∀ c ∈ cut1Zero, NonTaut c ∧ clauseWidth c ≤ 2 * qd := by
        intro c hc
        obtain ⟨w, _, hcw⟩ := List.mem_flatMap.mp hc
        obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hcw
        exact (hedgeRaw_props 0 w).1 q (List.mem_filter.mp hqf).1
      have hL_spec : ∀ x : Assignment n,
          falsifiedCount (L0.flatMap expand0) x =
            (if (sim x 0).2.2 = 0 ∧ ∃ w, eoplEdge (sim x) 0 w then 1 else 0) ∧
          ∀ c ∈ L0.flatMap expand0, c.eval x = false →
            ∃ w, eoplEdge (sim x) 0 w ∧
              ∀ lt : Lit n, lt ∈ c ↔
                (lt.var ∈ (qMap 0).trace x ∨ lt.var ∈ (qMap w).trace x) ∧
                lt.sign = !(x lt.var) := by
        intro x
        have hspec0 := dtRefine_spec (qMap 0) [] x rfl
        have h1 : falsifiedCount (L0.flatMap expand0) x =
            if (sim x 0).2.2 = 0 ∧ ∃ w, eoplEdge (sim x) 0 w then 1 else 0 := by
          have haux : ∀ (L : List (Clause n × EOPLAns M)),
              (∀ p ∈ L, p.1.eval x = false → p.2 = sim x 0) →
              falsifiedCount (L.flatMap expand0) x =
                if (sim x 0).2.2 = 0 ∧ ∃ w, eoplEdge (sim x) 0 w then
                  falsifiedCount (L.map Prod.fst) x else 0 := by
            intro L hL
            induction L with
            | nil => simp [falsifiedCount]
            | cons p rest ih =>
                have ih' := ih fun p' hp' => hL p' (List.mem_cons_of_mem _ hp')
                simp only [List.flatMap_cons, falsifiedCount_append, ih', List.map_cons, falsifiedCount]
                by_cases hpf : p.1.eval x = false
                · have ho0 := hL p List.mem_cons_self hpf
                  rw [ite_eq_left hpf]
                  dsimp only [expand0]
                  by_cases hp0 : p.2.2.2 = 0
                  · rw [ite_eq_left hp0]
                    cases hsu : p.2.2.1 with
                    | none =>
                        have hno : ¬ ((sim x 0).2.2 = 0 ∧ ∃ w, eoplEdge (sim x) 0 w) := by
                          rintro ⟨_, w, hw⟩; have h1 := hw.1; rw [← ho0, hsu] at h1; cases h1
                        rw [ite_eq_right hno, ite_eq_right hno]; simp [falsifiedCount]
                    | some w =>
                        have hspw := dtRefine_spec (qMap w) p.1 x hpf
                        let P : Clause n × EOPLAns M → Bool := fun q =>
                          decide (q.2.1 = some 0 ∧ (0 : Fin (M + 1)) < q.2.2.2)
                        have hfc : falsifiedCount (((dtRefine (qMap w) p.1).filter P).map Prod.fst) x =
                            if (sim x w).1 = some 0 ∧ (0 : Fin (M + 1)) < (sim x w).2.2 then 1 else 0 := by
                          rw [falsifiedCount_filter_map_fst _ P x
                            ((sim x w).1 = some 0 ∧ (0 : Fin (M + 1)) < (sim x w).2.2)
                            (fun q hq hqf => by
                              simp only [P, decide_eq_true_eq, (hspw.2 q hq hqf).1, sim]), hspw.1]
                        rw [hfc]
                        have hiff : ((sim x w).1 = some 0 ∧ (0 : Fin (M + 1)) < (sim x w).2.2) ↔
                            ((sim x 0).2.2 = 0 ∧ ∃ z, eoplEdge (sim x) 0 z) := by
                          constructor
                          · rintro ⟨h1, h2⟩
                            exact ⟨ho0 ▸ hp0, w, ho0 ▸ hsu, h1, by rw [← ho0, hp0]; exact h2⟩
                          · rintro ⟨_, z, hz⟩
                            have hzw : z = w := Option.some.inj (by rw [← hz.1, ← ho0, hsu])
                            subst hzw
                            have h2 := hz.2.2
                            rw [← ho0, hp0] at h2
                            exact ⟨hz.2.1, h2⟩
                        by_cases hc : (sim x w).1 = some 0 ∧ (0 : Fin (M + 1)) < (sim x w).2.2
                        · have h1 := hiff.mp hc; simp [hc, h1]
                        · have hnc : ¬ ((sim x 0).2.2 = 0 ∧ ∃ z, eoplEdge (sim x) 0 z) :=
                            fun h => hc (hiff.mpr h)
                          simp [hc, hnc]
                  · rw [ite_eq_right hp0]
                    have hno : ¬ ((sim x 0).2.2 = 0 ∧ ∃ w, eoplEdge (sim x) 0 w) :=
                      fun ⟨h0, _⟩ => hp0 (ho0.symm ▸ h0)
                    rw [ite_eq_right hno, ite_eq_right hno]; simp [falsifiedCount]
                · rw [ite_eq_right hpf, Nat.zero_add]
                  have hpt : p.1.eval x = true := Bool.eq_true_of_not_eq_false hpf
                  have h0 : falsifiedCount (expand0 p) x = 0 := by
                    dsimp only [expand0]; split_ifs
                    · cases p.2.2.1 with
                      | none => rfl
                      | some w =>
                          have htz := dtRefine_eval_true_zero (qMap w) p.1 hpt
                          by_contra hne
                          have hpos : 0 < falsifiedCount _ x := Nat.pos_of_ne_zero hne
                          obtain ⟨c, hc, hcf⟩ := (falsifiedCount_pos_iff _ x).mp hpos
                          obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hc
                          have hpos2 := (falsifiedCount_pos_iff _ x).mpr
                            ⟨q.1, List.mem_map.mpr ⟨q, (List.mem_filter.mp hqf).1, rfl⟩, hcf⟩
                          omega
                    · rfl
                  rw [h0, Nat.zero_add]
          rw [haux L0 (fun p hp hpf => (hspec0.2 p hp hpf).1), hspec0.1]
        refine ⟨h1, fun c hc hcf => ?_⟩
        obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hc
        dsimp only [expand0] at hcp
        split_ifs at hcp with hp0
        · cases hsu : p.2.2.1 with
          | none => rw [hsu] at hcp; cases hcp
          | some w =>
              rw [hsu] at hcp
              obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hcp
              obtain ⟨hq_in, hq_cond⟩ := List.mem_filter.mp hqf
              obtain ⟨hpw, hltw⟩ := of_decide_eq_true hq_cond
              have hpf : p.1.eval x = false := by
                cases h1 : p.1.eval x with
                | false => rfl
                | true =>
                    have h0 := dtRefine_eval_true_zero (qMap w) p.1 h1
                    have hpos := (falsifiedCount_pos_iff _ x).mpr
                      ⟨q.1, List.mem_map.mpr ⟨q, hq_in, rfl⟩, hcf⟩
                    omega
              obtain ⟨ho0, hl0⟩ := hspec0.2 p hp hpf
              change p.2 = sim x 0 at ho0
              obtain ⟨how, hlw⟩ := (dtRefine_spec (qMap w) p.1 x hpf).2 q hq_in hcf
              change q.2 = sim x w at how
              refine ⟨w, ⟨ho0 ▸ hsu, how ▸ hpw, by rw [← ho0, hp0, ← how]; exact hltw⟩, fun lt => ?_⟩
              rw [hlw lt, hl0 lt]; simp only [List.not_mem_nil, false_or]
              constructor
              · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨by tauto, b⟩
              · rintro ⟨a | a, b⟩
                · exact Or.inl ⟨a, b⟩
                · exact Or.inr ⟨a, b⟩
        · cases hcp
      have hR_cnt : ∀ x : Assignment n,
          falsifiedCount cut1Zero x =
            if (sim x 0).2.2 = 0 ∧ ∃ w, eoplEdge (sim x) 0 w then 1 else 0 := by
        intro x
        have hsum : ∀ (ws : List (Fin (M + 1))), ws.Nodup →
            falsifiedCount (ws.flatMap fun w => edgeCross 1 0 w) x =
              if (sim x 0).2.2 = 0 ∧ ∃ w ∈ ws, eoplEdge (sim x) 0 w then 1 else 0 := by
          intro ws hnd
          induction ws with
          | nil => simp [falsifiedCount]
          | cons w rs ih =>
              obtain ⟨hwn, hnd'⟩ := List.nodup_cons.mp hnd
              simp only [List.flatMap_cons, falsifiedCount_append, ih hnd', hedgeCross_cnt 1 0 w x]
              by_cases hw : eoplEdge (sim x) 0 w ∧ (sim x 0).2.2.val < 1 ∧ 1 ≤ (sim x w).2.2.val
              · have hp0 : (sim x 0).2.2 = 0 := Fin.ext (by change (sim x 0).2.2.val = 0; omega)
                have hno_rs : ¬ ((sim x 0).2.2 = 0 ∧ ∃ z ∈ rs, eoplEdge (sim x) 0 z) := by
                  rintro ⟨_, z, hz_in, hz⟩
                  have heq := eoplEdge_unique_out hw.1 hz
                  exact hwn (heq ▸ hz_in)
                rw [ite_eq_left hw, ite_eq_right hno_rs, ite_eq_left ⟨hp0, w, List.mem_cons_self, hw.1⟩]
              · rw [ite_eq_right hw, Nat.zero_add]
                have hiff : ((sim x 0).2.2 = 0 ∧ ∃ z ∈ rs, eoplEdge (sim x) 0 z) ↔
                    ((sim x 0).2.2 = 0 ∧ ∃ z ∈ w :: rs, eoplEdge (sim x) 0 z) := by
                  constructor
                  · rintro ⟨h0, z, hz, he⟩; exact ⟨h0, z, List.mem_cons_of_mem _ hz, he⟩
                  · rintro ⟨h0, z, hz, he⟩
                    rcases List.mem_cons.mp hz with rfl | hrs
                    · exfalso; apply hw
                      have h0v : (sim x 0).2.2.val = 0 := congrArg Fin.val h0
                      have hlt : (sim x 0).2.2.val < (sim x z).2.2.val := he.2.2
                      exact ⟨he, by omega, by omega⟩
                    · exact ⟨h0, z, hrs, he⟩
                by_cases h1 : (sim x 0).2.2 = 0 ∧ ∃ z ∈ rs, eoplEdge (sim x) 0 z
                · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
                · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]
        rw [hsum allV (List.nodup_finRange (M + 1))]
        simp only [allV, List.mem_finRange, true_and]
      obtain ⟨ss, hv, hw⟩ := revRes_of_equiv_cover (F := F) (L0.flatMap expand0) cut1Zero
        (fun c hc => (hntL c hc).1) (fun c hc => (hntR c hc).1)
        (fun x => by rw [(hL_spec x).1]; split_ifs <;> decide)
        (fun x => by rw [(hL_spec x).1, hR_cnt x])
        (fun c₁ hc₁ c₂ hc₂ x h1 h2 => by
          obtain ⟨w₁, he₁, hl₁⟩ := (hL_spec x).2 c₁ hc₁ h1
          obtain ⟨w₂, _, hc₂w⟩ := List.mem_flatMap.mp hc₂
          obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hc₂w
          obtain ⟨hq_in, hq_c⟩ := List.mem_filter.mp hqf
          obtain ⟨hsu, hpv, hlt1, hge1⟩ := of_decide_eq_true hq_c
          obtain ⟨ho1, ho2, hl₂⟩ := (hedgeRaw_props 0 w₂).2.2 q hq_in x h2
          have he₂ : eoplEdge (sim x) 0 w₂ :=
            ⟨ho1 ▸ hsu, ho2 ▸ hpv, by rw [← ho1, ← ho2]; exact Nat.lt_of_lt_of_le hlt1 hge1⟩
          have hw_eq : w₁ = w₂ := eoplEdge_unique_out he₁ he₂
          subst hw_eq
          intro lt; rw [hl₁ lt, hl₂ lt])
      refine ⟨ss, hv, fun st hst => ?_⟩
      have hm1 : configMaxWidth (L0.flatMap expand0) ≤ 2 * qd :=
        cnfWidth_le_of_all fun c hc => (hntL c hc).2
      have hm2 : configMaxWidth cut1Zero ≤ 2 * qd :=
        cnfWidth_le_of_all fun c hc => (hntR c hc).2
      have := hw st hst; omega
    obtain ⟨s1, hv1, hw1⟩ := hL0_to_exp
    obtain ⟨s2, hv2, hw2⟩ := hmid
    obtain ⟨s3, hv3, hw3⟩ := hcut1_to_zero
    have hv3_rev := revResChainValid_reverse_flip hv3
    dsimp only [cutAt]; rw [ite_eq_left rfl]
    refine ⟨s0 ++ s1 ++ s2 ++ s3.reverse.map RevResStep.flip,
      revResChainValid_append (revResChainValid_append (revResChainValid_append hv0 hv1) hv2) hv3_rev,
      fun st hst => ?_⟩
    rcases List.mem_append.mp hst with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have := hw0 st h1; simp at this; omega
        · exact hw1 st h2
      · exact hw2 st h3
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h4
      rw [RevResStep.flip_activeWidth]; exact hw3 s (List.mem_reverse.mp hs)
  -- Step 2: for `1 ≤ p`, `cutAt p →* cutAt (p + 1)`
  have hstepP : ∀ p : Nat, 1 ≤ p →
      ∃ steps : List (RevResStep n),
        revResChainValid F (cutAt p) steps (cutAt (p + 1)) ∧ ∀ st ∈ steps, st.activeWidth ≤ W := by
    intro p hp1
    let stayUV (u v : Fin (M + 1)) : List (Clause n) :=
      ((edgeRaw u v).filter fun q =>
        decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧
          p + 1 ≤ q.2.2.2.2.val)).map Prod.fst
    let pathL (u v w : Fin (M + 1)) : List (Clause n) :=
      (((edgeRaw u v).filter fun q =>
          decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧
            q.2.2.2.2.val = p ∧ q.2.2.2.1 = some w)).flatMap fun q =>
        ((dtRefine (qMap w) q.1).filter fun t =>
          decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst)
    let pathR (u v w : Fin (M + 1)) : List (Clause n) :=
      (((edgeRaw v w).filter fun q =>
          decide (q.2.1.2.1 = some w ∧ q.2.2.1 = some v ∧ q.2.1.2.2.val = p ∧
            p < q.2.2.2.2.val ∧ q.2.1.1 = some u)).flatMap fun q =>
        ((dtRefine (qMap u) q.1).filter fun t =>
          decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst)
    -- Left side: `edgeCross p u v →* stayUV u v ++ allV.flatMap (pathL u v)`
    have hL_uv : ∀ u v : Fin (M + 1), ∃ ss : List (RevResStep n),
        revResChainValid F (edgeCross p u v) ss (stayUV u v ++ allV.flatMap (pathL u v)) ∧
        ∀ st ∈ ss, st.activeWidth ≤ W := by
      intro u v
      obtain ⟨hnt_uv, _, hmem_uv⟩ := hedgeRaw_props u v
      let Qp := (edgeRaw u v).filter fun q =>
        decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧ p ≤ q.2.2.2.2.val)
      let outOf : Clause n × (EOPLAns M × EOPLAns M) → List (Clause n) := fun q =>
        if p + 1 ≤ q.2.2.2.2.val then [q.1]
        else match q.2.2.2.1 with
          | none => []
          | some w => ((dtRefine (qMap w) q.1).filter fun t =>
              decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst
      have hper : ∀ q ∈ Qp, ∃ ss : List (RevResStep n),
          revResChainValid F [q.1] ss (outOf q) ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
        intro q hq
        obtain ⟨hq_in, hq_c⟩ := List.mem_filter.mp hq
        obtain ⟨hsu, hpv, hltp, hgep⟩ := of_decide_eq_true hq_c
        have hntq := (hnt_uv q hq_in).1
        have hcwq := (hnt_uv q hq_in).2
        dsimp only [outOf]
        by_cases hgt : p + 1 ≤ q.2.2.2.2.val
        · rw [ite_eq_left hgt]; exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
        · rw [ite_eq_right hgt]
          have hpeq : q.2.2.2.2.val = p := by omega
          cases hsw : q.2.2.2.1 with
          | none =>
              obtain ⟨sk, hvk, hwk⟩ := hkill v q.1 hntq fun x hqf => by
                obtain ⟨ho1, ho2, _⟩ := hmem_uv q hq_in x hqf
                refine Or.inr (Or.inl ⟨⟨u, ho1 ▸ hsu, ho2 ▸ hpv,
                  by rw [← ho1, ← ho2]; exact Nat.lt_of_lt_of_le hltp hgep⟩, ?_⟩)
                rintro ⟨z, hz⟩; have h1 := hz.1; rw [← ho2, hsw] at h1; cases h1
              exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs) (by omega)⟩
          | some w =>
              obtain ⟨sw, hvw, hww, hntw⟩ :=
                dtRefine_chain (F := F) (qMap w) (hqDep w) q.1 hntq
              let Tw := dtRefine (qMap w) q.1
              have hperT : ∀ t ∈ Tw, ∃ ss : List (RevResStep n),
                  revResChainValid F [t.1] ss
                    (if decide (t.2.1 = some v ∧ p < t.2.2.2.val) then [t.1] else []) ∧
                  ∀ st ∈ ss, st.activeWidth ≤ W := by
                intro t ht
                by_cases hc : decide (t.2.1 = some v ∧ p < t.2.2.2.val) = true
                · rw [ite_eq_left hc]; exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
                · rw [ite_eq_right hc]
                  obtain ⟨sk, hvk, hwk⟩ := hkill v t.1 (hntw t ht).1 fun x htf => by
                    have hqf : q.1.eval x = false := by
                      cases h1 : q.1.eval x with
                      | false => rfl
                      | true =>
                          have h0 : falsifiedCount (Tw.map Prod.fst) x = 0 :=
                            dtRefine_eval_true_zero (qMap w) q.1 h1
                          have hpos := (falsifiedCount_pos_iff _ x).mpr
                            ⟨t.1, List.mem_map.mpr ⟨t, ht, rfl⟩, htf⟩
                          omega
                    obtain ⟨ho1, ho2, _⟩ := hmem_uv q hq_in x hqf
                    have hot : t.2 = sim x w := ((dtRefine_spec (qMap w) q.1 x hqf).2 t ht htf).1
                    refine Or.inr (Or.inl ⟨⟨u, ho1 ▸ hsu, ho2 ▸ hpv,
                      by rw [← ho1, ← ho2]; exact Nat.lt_of_lt_of_le hltp hgep⟩, ?_⟩)
                    rintro ⟨z, hz⟩
                    have hzw : z = w := Option.some.inj (by rw [← hz.1, ← ho2, hsw])
                    subst hzw
                    have hbad : t.2.1 = some v ∧ p < t.2.2.2.val :=
                      ⟨hot.symm ▸ hz.2.1, by rw [hot, ← hpeq, ho2]; exact hz.2.2⟩
                    exact hc (decide_eq_true hbad)
                  exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs)
                    (by have := (hntw t ht).2; omega)⟩
              obtain ⟨sk, hvk, hwk⟩ := revRes_chain_filter_fst Tw
                (fun t => decide (t.2.1 = some v ∧ p < t.2.2.2.val)) hperT
              refine ⟨sw ++ sk, revResChainValid_append hvw hvk, fun s hs => ?_⟩
              rcases List.mem_append.mp hs with h1 | h2
              · exact Nat.le_trans (hww s h1) (by omega)
              · exact hwk s h2
      obtain ⟨s1, hv1, hw1⟩ := revRes_chain_flatMap (F := F) (fun q => [q.1]) outOf Qp hper
      have hL : Qp.flatMap (fun q => [q.1]) = edgeCross p u v :=
        flatMap_singleton_eq_map Qp Prod.fst
      rw [hL] at hv1
      -- Permute `Qp.flatMap outOf` into `stayUV u v ++ allV.flatMap (pathL u v)`
      have hperm : (Qp.flatMap outOf).Perm (stayUV u v ++ allV.flatMap (pathL u v)) := by
        have hstay_eq : stayUV u v = (Qp.filter fun q => decide (p + 1 ≤ q.2.2.2.2.val)).map Prod.fst := by
          dsimp only [stayUV, Qp]
          rw [List.filter_filter]; congr 1
          apply List.filter_congr; intro q _
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨a, b, c, d⟩ => ⟨d, a, b, c, Nat.le_trans (Nat.le_succ p) d⟩,
            fun ⟨d, a, b, c, _⟩ => ⟨a, b, c, d⟩⟩
        have hpath_eq : ∀ w : Fin (M + 1), pathL u v w =
            (Qp.filter fun q => decide (¬ p + 1 ≤ q.2.2.2.2.val ∧ q.2.2.2.1 = some w)).flatMap fun q =>
              ((dtRefine (qMap w) q.1).filter fun t =>
                decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst := by
          intro w; dsimp only [pathL, Qp]
          rw [List.filter_filter]; congr 1
          apply List.filter_congr; intro q _
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨by omega, e⟩, a, b, c, by omega⟩,
            fun ⟨⟨d, e⟩, a, b, c, f⟩ => ⟨a, b, c, by omega, e⟩⟩
        rw [hstay_eq]
        have hndV : allV.Nodup := List.nodup_finRange (M + 1)
        have hmemV : ∀ w : Fin (M + 1), w ∈ allV := List.mem_finRange
        have hperm_aux : ∀ (L : List (Clause n × (EOPLAns M × EOPLAns M))),
            (L.flatMap outOf).Perm
              ((L.filter fun q => decide (p + 1 ≤ q.2.2.2.2.val)).map Prod.fst ++
                allV.flatMap fun w =>
                  (L.filter fun q => decide (¬ p + 1 ≤ q.2.2.2.2.val ∧ q.2.2.2.1 = some w)).flatMap fun q =>
                    ((dtRefine (qMap w) q.1).filter fun t =>
                      decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst) := by
          intro L; induction L with
          | nil =>
              have hnil : allV.flatMap (fun _ => ([] : List (Clause n))) = [] :=
                flatMap_nil_eq_nil allV
              simp [hnil]
          | cons q rest ih =>
              simp only [List.flatMap_cons, List.filter_cons]
              dsimp only [outOf]
              by_cases hgt : p + 1 ≤ q.2.2.2.2.val
              · rw [ite_eq_left hgt]
                have hno : ∀ w : Fin (M + 1),
                    decide (¬ p + 1 ≤ q.2.2.2.2.val ∧ q.2.2.2.1 = some w) = false := fun w =>
                  decide_eq_false (fun h => h.1 hgt)
                simp only [decide_eq_true hgt, hno, Bool.false_eq_true, ↓reduceIte,
                  List.map_cons, List.cons_append, List.nil_append]
                exact ih.cons q.1
              · rw [ite_eq_right hgt, decide_eq_false hgt]
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hsw : q.2.2.2.1 with
                | none =>
                    have hno : ∀ w : Fin (M + 1),
                        decide (¬ p + 1 ≤ q.2.2.2.2.val ∧ (none : Option (Fin (M + 1))) = some w) = false :=
                      fun _ => decide_eq_false (fun h => by cases h.2)
                    simp only [hno, Bool.false_eq_true, ↓reduceIte, List.nil_append]
                    exact ih
                | some w₀ =>
                    let seg := ((dtRefine (qMap w₀) q.1).filter fun t =>
                      decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst
                    have hsplit : (allV.flatMap fun w =>
                        (if decide (¬ p + 1 ≤ q.2.2.2.2.val ∧ some w₀ = some w) = true then
                          q :: rest.filter fun q' => decide (¬ p + 1 ≤ q'.2.2.2.2.val ∧ q'.2.2.2.1 = some w)
                         else rest.filter fun q' => decide (¬ p + 1 ≤ q'.2.2.2.2.val ∧ q'.2.2.2.1 = some w)).flatMap
                          fun q' => ((dtRefine (qMap w) q'.1).filter fun t =>
                            decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst).Perm
                        (seg ++ allV.flatMap fun w =>
                          (rest.filter fun q' => decide (¬ p + 1 ≤ q'.2.2.2.2.val ∧ q'.2.2.2.1 = some w)).flatMap
                            fun q' => ((dtRefine (qMap w) q'.1).filter fun t =>
                              decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst) := by
                      have hcong : (allV.flatMap fun w =>
                          (if decide (¬ p + 1 ≤ q.2.2.2.2.val ∧ some w₀ = some w) = true then
                            q :: rest.filter fun q' => decide (¬ p + 1 ≤ q'.2.2.2.2.val ∧ q'.2.2.2.1 = some w)
                           else rest.filter fun q' => decide (¬ p + 1 ≤ q'.2.2.2.2.val ∧ q'.2.2.2.1 = some w)).flatMap
                            fun q' => ((dtRefine (qMap w) q'.1).filter fun t =>
                              decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst) =
                          allV.flatMap fun w =>
                            (if w = w₀ then seg else []) ++
                              (rest.filter fun q' => decide (¬ p + 1 ≤ q'.2.2.2.2.val ∧ q'.2.2.2.1 = some w)).flatMap
                                fun q' => ((dtRefine (qMap w) q'.1).filter fun t =>
                                  decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst := by
                        apply List.flatMap_congr; intro w _
                        by_cases hww : w = w₀
                        · subst hww
                          have ht : decide (¬ p + 1 ≤ q.2.2.2.2.val ∧
                              (some w : Option (Fin (M + 1))) = some w) = true :=
                            decide_eq_true ⟨hgt, rfl⟩
                          rw [ht]
                          simp only [↓reduceIte, List.flatMap_cons, seg]
                        · have hne : ¬ (¬ p + 1 ≤ q.2.2.2.2.val ∧ some w₀ = some w) :=
                            fun h => hww (Option.some.inj h.2).symm
                          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte,
                            ite_eq_right hww, List.nil_append]
                      rw [hcong]
                      exact perm_flatMap_extract_ite allV w₀ seg
                        (fun w =>
                          (rest.filter fun q' =>
                            decide (¬ p + 1 ≤ q'.2.2.2.2.val ∧ q'.2.2.2.1 = some w)).flatMap
                          fun q' => ((dtRefine (qMap w) q'.1).filter fun t =>
                            decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst)
                        hndV (hmemV w₀)
                    exact (List.Perm.append_left seg ih).trans
                      ((perm_append_left_swap seg _ _).trans
                        (List.Perm.append_left _ hsplit.symm))
        rw [show allV.flatMap (pathL u v) = allV.flatMap (fun w => pathL u v w) from rfl]
        simp_rw [hpath_eq]
        exact hperm_aux Qp
      obtain ⟨sp, hvp, hwp⟩ := revRes_of_perm (F := F) hperm
      have hcw_mid : configMaxWidth (Qp.flatMap outOf) ≤ 3 * qd := by
        refine cnfWidth_le_of_all fun c hc => ?_
        obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.mp hc
        have hq_in := (List.mem_filter.mp hq).1
        have hcwq := (hnt_uv q hq_in).2
        dsimp only [outOf] at hcq
        split_ifs at hcq
        · rcases List.mem_singleton.mp hcq with rfl; omega
        · cases hsw : q.2.2.2.1 with
          | none => rw [hsw] at hcq; cases hcq
          | some w =>
              rw [hsw] at hcq
              obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hcq
              obtain ⟨_, _, _, hntw⟩ := dtRefine_chain (F := F) (qMap w) (hqDep w)
                q.1 (hnt_uv q hq_in).1
              have := (hntw t (List.mem_filter.mp htf).1).2; omega
      refine ⟨s1 ++ sp, revResChainValid_append hv1 hvp, fun st hst => ?_⟩
      rcases List.mem_append.mp hst with h1 | h2
      · exact hw1 st h1
      · have := hwp st h2; omega
    -- Right side: `edgeCross (p + 1) v w →* stayUV v w ++ allV.flatMap (fun u => pathR u v w)`
    have hR_vw : ∀ v w : Fin (M + 1), ∃ ss : List (RevResStep n),
        revResChainValid F (edgeCross (p + 1) v w) ss
          (stayUV v w ++ allV.flatMap fun u => pathR u v w) ∧
        ∀ st ∈ ss, st.activeWidth ≤ W := by
      intro v w
      obtain ⟨hnt_vw, _, hmem_vw⟩ := hedgeRaw_props v w
      let Qp := (edgeRaw v w).filter fun q =>
        decide (q.2.1.2.1 = some w ∧ q.2.2.1 = some v ∧ q.2.1.2.2.val < p + 1 ∧
          p + 1 ≤ q.2.2.2.2.val)
      let outOf : Clause n × (EOPLAns M × EOPLAns M) → List (Clause n) := fun q =>
        if q.2.1.2.2.val < p then [q.1]
        else match q.2.1.1 with
          | none => []
          | some u => ((dtRefine (qMap u) q.1).filter fun t =>
              decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst
      have hper : ∀ q ∈ Qp, ∃ ss : List (RevResStep n),
          revResChainValid F [q.1] ss (outOf q) ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
        intro q hq
        obtain ⟨hq_in, hq_c⟩ := List.mem_filter.mp hq
        obtain ⟨hsw, hpv, hltp1, hgep1⟩ := of_decide_eq_true hq_c
        have hntq := (hnt_vw q hq_in).1
        have hcwq := (hnt_vw q hq_in).2
        dsimp only [outOf]
        by_cases hlt : q.2.1.2.2.val < p
        · rw [ite_eq_left hlt]; exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
        · rw [ite_eq_right hlt]
          have hpeq : q.2.1.2.2.val = p := by omega
          cases hpu : q.2.1.1 with
          | none =>
              obtain ⟨sk, hvk, hwk⟩ := hkill v q.1 hntq fun x hqf => by
                obtain ⟨ho1, ho2, _⟩ := hmem_vw q hq_in x hqf
                by_cases hv0 : v = 0
                · subst hv0
                  refine Or.inl ⟨rfl, Or.inl fun hz => ?_⟩
                  have : (sim x 0).2.2.val = 0 := congrArg Fin.val hz
                  rw [← ho1] at this; omega
                · refine Or.inr (Or.inr ⟨hv0, ⟨w, ho1 ▸ hsw, ho2 ▸ hpv,
                    by rw [← ho1, ← ho2]; exact Nat.lt_of_lt_of_le hltp1 hgep1⟩, ?_⟩)
                  rintro ⟨z, hz⟩; have h1 := hz.2.1; rw [← ho1, hpu] at h1; cases h1
              exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs) (by omega)⟩
          | some u =>
              obtain ⟨su, hvu, hwu, hntu⟩ :=
                dtRefine_chain (F := F) (qMap u) (hqDep u) q.1 hntq
              let Tu := dtRefine (qMap u) q.1
              have hperT : ∀ t ∈ Tu, ∃ ss : List (RevResStep n),
                  revResChainValid F [t.1] ss
                    (if decide (t.2.2.1 = some v ∧ t.2.2.2.val < p) then [t.1] else []) ∧
                  ∀ st ∈ ss, st.activeWidth ≤ W := by
                intro t ht
                by_cases hc : decide (t.2.2.1 = some v ∧ t.2.2.2.val < p) = true
                · rw [ite_eq_left hc]; exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
                · rw [ite_eq_right hc]
                  obtain ⟨sk, hvk, hwk⟩ := hkill v t.1 (hntu t ht).1 fun x htf => by
                    have hqf : q.1.eval x = false := by
                      cases h1 : q.1.eval x with
                      | false => rfl
                      | true =>
                          have h0 : falsifiedCount (Tu.map Prod.fst) x = 0 :=
                            dtRefine_eval_true_zero (qMap u) q.1 h1
                          have hpos := (falsifiedCount_pos_iff _ x).mpr
                            ⟨t.1, List.mem_map.mpr ⟨t, ht, rfl⟩, htf⟩
                          omega
                    obtain ⟨ho1, ho2, _⟩ := hmem_vw q hq_in x hqf
                    have hot : t.2 = sim x u := ((dtRefine_spec (qMap u) q.1 x hqf).2 t ht htf).1
                    by_cases hv0 : v = 0
                    · subst hv0
                      refine Or.inl ⟨rfl, Or.inl fun hz => ?_⟩
                      have : (sim x 0).2.2.val = 0 := congrArg Fin.val hz
                      rw [← ho1] at this; omega
                    · refine Or.inr (Or.inr ⟨hv0, ⟨w, ho1 ▸ hsw, ho2 ▸ hpv,
                        by rw [← ho1, ← ho2]; exact Nat.lt_of_lt_of_le hltp1 hgep1⟩, ?_⟩)
                      rintro ⟨z, hz⟩
                      have hzu : z = u := Option.some.inj (by rw [← hz.2.1, ← ho1, hpu])
                      subst hzu
                      have hbad : t.2.2.1 = some v ∧ t.2.2.2.val < p :=
                        ⟨hot.symm ▸ hz.1, by rw [hot, ← hpeq, ho1]; exact hz.2.2⟩
                      exact hc (decide_eq_true hbad)
                  exact ⟨sk, hvk, fun s hs => Nat.le_trans (hwk s hs)
                    (by have := (hntu t ht).2; omega)⟩
              obtain ⟨sk, hvk, hwk⟩ := revRes_chain_filter_fst Tu
                (fun t => decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)) hperT
              refine ⟨su ++ sk, revResChainValid_append hvu hvk, fun s hs => ?_⟩
              rcases List.mem_append.mp hs with h1 | h2
              · exact Nat.le_trans (hwu s h1) (by omega)
              · exact hwk s h2
      obtain ⟨s1, hv1, hw1⟩ := revRes_chain_flatMap (F := F) (fun q => [q.1]) outOf Qp hper
      have hL : Qp.flatMap (fun q => [q.1]) = edgeCross (p + 1) v w :=
        flatMap_singleton_eq_map Qp Prod.fst
      rw [hL] at hv1
      have hperm : (Qp.flatMap outOf).Perm (stayUV v w ++ allV.flatMap fun u => pathR u v w) := by
        have hstay_eq : stayUV v w = (Qp.filter fun q => decide (q.2.1.2.2.val < p)).map Prod.fst := by
          dsimp only [stayUV, Qp]
          rw [List.filter_filter]; congr 1
          apply List.filter_congr; intro q _
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨a, b, c, d⟩ => ⟨c, a, b, Nat.lt_succ_of_lt c, d⟩,
            fun ⟨c, a, b, _, d⟩ => ⟨a, b, c, d⟩⟩
        have hpath_eq : ∀ u : Fin (M + 1), pathR u v w =
            (Qp.filter fun q => decide (¬ q.2.1.2.2.val < p ∧ q.2.1.1 = some u)).flatMap fun q =>
              ((dtRefine (qMap u) q.1).filter fun t =>
                decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst := by
          intro u; dsimp only [pathR, Qp]
          rw [List.filter_filter]; congr 1
          apply List.filter_congr; intro q _
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨by omega, e⟩, a, b, by omega, by omega⟩,
            fun ⟨⟨d, e⟩, a, b, c, f⟩ => ⟨a, b, by omega, by omega, e⟩⟩
        rw [hstay_eq]
        have hndV : allV.Nodup := List.nodup_finRange (M + 1)
        have hmemV : ∀ u : Fin (M + 1), u ∈ allV := List.mem_finRange
        have hperm_aux : ∀ (L : List (Clause n × (EOPLAns M × EOPLAns M))),
            (L.flatMap outOf).Perm
              ((L.filter fun q => decide (q.2.1.2.2.val < p)).map Prod.fst ++
                allV.flatMap fun u =>
                  (L.filter fun q => decide (¬ q.2.1.2.2.val < p ∧ q.2.1.1 = some u)).flatMap fun q =>
                    ((dtRefine (qMap u) q.1).filter fun t =>
                      decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst) := by
          intro L; induction L with
          | nil =>
              have hnil : allV.flatMap (fun _ => ([] : List (Clause n))) = [] :=
                flatMap_nil_eq_nil allV
              simp [hnil]
          | cons q rest ih =>
              simp only [List.flatMap_cons, List.filter_cons]
              dsimp only [outOf]
              by_cases hlt : q.2.1.2.2.val < p
              · rw [ite_eq_left hlt]
                have hno : ∀ u : Fin (M + 1),
                    decide (¬ q.2.1.2.2.val < p ∧ q.2.1.1 = some u) = false := fun u =>
                  decide_eq_false (fun h => h.1 hlt)
                simp only [decide_eq_true hlt, hno, Bool.false_eq_true, ↓reduceIte,
                  List.map_cons, List.cons_append, List.nil_append]
                exact ih.cons q.1
              · rw [ite_eq_right hlt, decide_eq_false hlt]
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hpu : q.2.1.1 with
                | none =>
                    have hno : ∀ u : Fin (M + 1),
                        decide (¬ q.2.1.2.2.val < p ∧ (none : Option (Fin (M + 1))) = some u) = false :=
                      fun _ => decide_eq_false (fun h => by cases h.2)
                    simp only [hno, Bool.false_eq_true, ↓reduceIte, List.nil_append]
                    exact ih
                | some u₀ =>
                    let seg := ((dtRefine (qMap u₀) q.1).filter fun t =>
                      decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst
                    have hsplit : (allV.flatMap fun u =>
                        (if decide (¬ q.2.1.2.2.val < p ∧ some u₀ = some u) = true then
                          q :: rest.filter fun q' => decide (¬ q'.2.1.2.2.val < p ∧ q'.2.1.1 = some u)
                         else rest.filter fun q' => decide (¬ q'.2.1.2.2.val < p ∧ q'.2.1.1 = some u)).flatMap
                          fun q' => ((dtRefine (qMap u) q'.1).filter fun t =>
                            decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst).Perm
                        (seg ++ allV.flatMap fun u =>
                          (rest.filter fun q' => decide (¬ q'.2.1.2.2.val < p ∧ q'.2.1.1 = some u)).flatMap
                            fun q' => ((dtRefine (qMap u) q'.1).filter fun t =>
                              decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst) := by
                      have hcong : (allV.flatMap fun u =>
                          (if decide (¬ q.2.1.2.2.val < p ∧ some u₀ = some u) = true then
                            q :: rest.filter fun q' => decide (¬ q'.2.1.2.2.val < p ∧ q'.2.1.1 = some u)
                           else rest.filter fun q' => decide (¬ q'.2.1.2.2.val < p ∧ q'.2.1.1 = some u)).flatMap
                            fun q' => ((dtRefine (qMap u) q'.1).filter fun t =>
                              decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst) =
                          allV.flatMap fun u =>
                            (if u = u₀ then seg else []) ++
                              (rest.filter fun q' => decide (¬ q'.2.1.2.2.val < p ∧ q'.2.1.1 = some u)).flatMap
                                fun q' => ((dtRefine (qMap u) q'.1).filter fun t =>
                                  decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst := by
                        apply List.flatMap_congr; intro u _
                        by_cases huu : u = u₀
                        · subst huu
                          have ht : decide (¬ q.2.1.2.2.val < p ∧
                              (some u : Option (Fin (M + 1))) = some u) = true :=
                            decide_eq_true ⟨hlt, rfl⟩
                          rw [ht]
                          simp only [↓reduceIte, List.flatMap_cons, seg]
                        · have hne : ¬ (¬ q.2.1.2.2.val < p ∧ some u₀ = some u) :=
                            fun h => huu (Option.some.inj h.2).symm
                          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte,
                            ite_eq_right huu, List.nil_append]
                      rw [hcong]
                      exact perm_flatMap_extract_ite allV u₀ seg
                        (fun u => (rest.filter fun q' => decide (¬ q'.2.1.2.2.val < p ∧ q'.2.1.1 = some u)).flatMap
                          fun q' => ((dtRefine (qMap u) q'.1).filter fun t =>
                            decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst)
                        hndV (hmemV u₀)
                    exact (List.Perm.append_left seg ih).trans
                      ((perm_append_left_swap seg _ _).trans
                        (List.Perm.append_left _ hsplit.symm))
        simp_rw [hpath_eq]
        exact hperm_aux Qp
      obtain ⟨sp, hvp, hwp⟩ := revRes_of_perm (F := F) hperm
      have hcw_mid : configMaxWidth (Qp.flatMap outOf) ≤ 3 * qd := by
        refine cnfWidth_le_of_all fun c hc => ?_
        obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.mp hc
        have hq_in := (List.mem_filter.mp hq).1
        have hcwq := (hnt_vw q hq_in).2
        dsimp only [outOf] at hcq
        split_ifs at hcq
        · rcases List.mem_singleton.mp hcq with rfl; omega
        · cases hpu : q.2.1.1 with
          | none => rw [hpu] at hcq; cases hcq
          | some u =>
              rw [hpu] at hcq
              obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hcq
              obtain ⟨_, _, _, hntu⟩ := dtRefine_chain (F := F) (qMap u) (hqDep u)
                q.1 (hnt_vw q hq_in).1
              have := (hntu t (List.mem_filter.mp htf).1).2; omega
      refine ⟨s1 ++ sp, revResChainValid_append hv1 hvp, fun st hst => ?_⟩
      rcases List.mem_append.mp hst with h1 | h2
      · exact hw1 st h1
      · have := hwp st h2; omega
    -- Per-triple equivalence `pathL u v w →* pathR u v w`
    have htriple : ∀ u v w : Fin (M + 1), ∃ ss : List (RevResStep n),
        revResChainValid F (pathL u v w) ss (pathR u v w) ∧ ∀ st ∈ ss, st.activeWidth ≤ W := by
      intro u v w
      obtain ⟨hnt_uv, hcnt_uv, hmem_uv⟩ := hedgeRaw_props u v
      obtain ⟨hnt_vw, hcnt_vw, hmem_vw⟩ := hedgeRaw_props v w
      have hntL : ∀ c ∈ pathL u v w, NonTaut c ∧ clauseWidth c ≤ 3 * qd := by
        intro c hc
        obtain ⟨q, hqf, hct⟩ := List.mem_flatMap.mp hc
        obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hct
        have hq_in := (List.mem_filter.mp hqf).1
        obtain ⟨_, _, _, hntw⟩ := dtRefine_chain (F := F) (qMap w) (hqDep w)
          q.1 (hnt_uv q hq_in).1
        exact ⟨(hntw t (List.mem_filter.mp htf).1).1,
          by have := (hnt_uv q hq_in).2; have := (hntw t (List.mem_filter.mp htf).1).2; omega⟩
      have hntR : ∀ c ∈ pathR u v w, NonTaut c ∧ clauseWidth c ≤ 3 * qd := by
        intro c hc
        obtain ⟨q, hqf, hct⟩ := List.mem_flatMap.mp hc
        obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hct
        have hq_in := (List.mem_filter.mp hqf).1
        obtain ⟨_, _, _, hntu⟩ := dtRefine_chain (F := F) (qMap u) (hqDep u)
          q.1 (hnt_vw q hq_in).1
        exact ⟨(hntu t (List.mem_filter.mp htf).1).1,
          by have := (hnt_vw q hq_in).2; have := (hntu t (List.mem_filter.mp htf).1).2; omega⟩
      have hgood : ∀ x : Assignment n,
          falsifiedCount (pathL u v w) x =
            (if eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p then 1 else 0) ∧
          falsifiedCount (pathR u v w) x =
            (if eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p then 1 else 0) := by
        intro x
        have hauxL : ∀ (L : List (Clause n × (EOPLAns M × EOPLAns M))),
            (∀ q ∈ L, q.1.eval x = false → q.2.1 = sim x u ∧ q.2.2 = sim x v) →
            falsifiedCount ((L.filter fun q =>
                decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧
                  q.2.2.2.2.val = p ∧ q.2.2.2.1 = some w)).flatMap fun q =>
              ((dtRefine (qMap w) q.1).filter fun t =>
                decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst) x =
            if eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p then
              falsifiedCount (L.map Prod.fst) x else 0 := by
          intro L hL; induction L with
          | nil => simp [falsifiedCount]
          | cons q rs ih =>
              have ih' := ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
              simp only [List.filter_cons, List.map_cons, falsifiedCount]
              by_cases hqf : q.1.eval x = false
              · obtain ⟨ho1, ho2⟩ := hL q List.mem_cons_self hqf
                rw [ite_eq_left hqf]
                cases hP : decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧
                    q.2.2.2.2.val = p ∧ q.2.2.2.1 = some w) with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hnc : ¬ (eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p) := by
                      rintro ⟨h1, h2, h3⟩
                      have hgood' : q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧
                          q.2.2.2.2.val = p ∧ q.2.2.2.1 = some w :=
                        ⟨ho1.symm ▸ h1.1, ho2.symm ▸ h1.2.1, by rw [ho1, ← h3]; exact h1.2.2,
                         ho2.symm ▸ h3, ho2.symm ▸ h2.1⟩
                      rw [decide_eq_true hgood'] at hP; cases hP
                    rw [ih', ite_eq_right hnc, ite_eq_right hnc]
                | true =>
                    obtain ⟨hsu, hpv, hltp, hvp, hsw⟩ := of_decide_eq_true hP
                    simp only [↓reduceIte, List.flatMap_cons, falsifiedCount_append, ih']
                    have hspt := dtRefine_spec (qMap w) q.1 x hqf
                    rw [falsifiedCount_filter_map_fst _ _ x ((sim x w).1 = some v ∧ p < (sim x w).2.2.val)
                      (fun t ht htf => by simp only [decide_eq_true_eq, (hspt.2 t ht htf).1, sim]), hspt.1]
                    have hiff : ((sim x w).1 = some v ∧ p < (sim x w).2.2.val) ↔
                        (eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p) := by
                      constructor
                      · rintro ⟨a, b⟩
                        exact ⟨⟨ho1 ▸ hsu, ho2 ▸ hpv,
                            show (sim x u).2.2.val < (sim x v).2.2.val by
                              rw [← ho1, ← ho2, hvp]; exact hltp⟩,
                          ⟨ho2 ▸ hsw, a,
                            show (sim x v).2.2.val < (sim x w).2.2.val by
                              rw [← ho2, hvp]; exact b⟩,
                          ho2 ▸ hvp⟩
                      · rintro ⟨_, h2, h3⟩; exact ⟨h2.2.1, h3 ▸ h2.2.2⟩
                    by_cases hc : (sim x w).1 = some v ∧ p < (sim x w).2.2.val
                    · have h1 := hiff.mp hc; simp [hc, h1]
                    · have hnc : ¬ (eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧
                          (sim x v).2.2.val = p) := fun h => hc (hiff.mpr h)
                      simp [hc, hnc]
              · rw [ite_eq_right hqf, Nat.zero_add]
                cases decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < p ∧
                    q.2.2.2.2.val = p ∧ q.2.2.2.1 = some w) with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
                | true =>
                    simp only [↓reduceIte, List.flatMap_cons, falsifiedCount_append, ih']
                    have hqt : q.1.eval x = true := Bool.eq_true_of_not_eq_false hqf
                    have h0 : falsifiedCount (((dtRefine (qMap w) q.1).filter fun t =>
                        decide (t.2.1 = some v ∧ p < t.2.2.2.val)).map Prod.fst) x = 0 := by
                      have htz := dtRefine_eval_true_zero (qMap w) q.1 hqt
                      by_contra hne
                      obtain ⟨c, hc, hcf⟩ := (falsifiedCount_pos_iff _ x).mp (Nat.pos_of_ne_zero hne)
                      obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hc
                      have hpos := (falsifiedCount_pos_iff _ x).mpr
                        ⟨t.1, List.mem_map.mpr ⟨t, (List.mem_filter.mp htf).1, rfl⟩, hcf⟩
                      omega
                    rw [h0, Nat.zero_add]
        have hauxR : ∀ (L : List (Clause n × (EOPLAns M × EOPLAns M))),
            (∀ q ∈ L, q.1.eval x = false → q.2.1 = sim x v ∧ q.2.2 = sim x w) →
            falsifiedCount ((L.filter fun q =>
                decide (q.2.1.2.1 = some w ∧ q.2.2.1 = some v ∧ q.2.1.2.2.val = p ∧
                  p < q.2.2.2.2.val ∧ q.2.1.1 = some u)).flatMap fun q =>
              ((dtRefine (qMap u) q.1).filter fun t =>
                decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst) x =
            if eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p then
              falsifiedCount (L.map Prod.fst) x else 0 := by
          intro L hL; induction L with
          | nil => simp [falsifiedCount]
          | cons q rs ih =>
              have ih' := ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
              simp only [List.filter_cons, List.map_cons, falsifiedCount]
              by_cases hqf : q.1.eval x = false
              · obtain ⟨ho1, ho2⟩ := hL q List.mem_cons_self hqf
                rw [ite_eq_left hqf]
                cases hP : decide (q.2.1.2.1 = some w ∧ q.2.2.1 = some v ∧ q.2.1.2.2.val = p ∧
                    p < q.2.2.2.2.val ∧ q.2.1.1 = some u) with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hnc : ¬ (eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p) := by
                      rintro ⟨h1, h2, h3⟩
                      have hgood' : q.2.1.2.1 = some w ∧ q.2.2.1 = some v ∧ q.2.1.2.2.val = p ∧
                          p < q.2.2.2.2.val ∧ q.2.1.1 = some u :=
                        ⟨ho1.symm ▸ h2.1, ho2.symm ▸ h2.2.1, ho1.symm ▸ h3,
                         by rw [ho2, ← h3]; exact h2.2.2, ho1.symm ▸ h1.2.1⟩
                      rw [decide_eq_true hgood'] at hP; cases hP
                    rw [ih', ite_eq_right hnc, ite_eq_right hnc]
                | true =>
                    obtain ⟨hsw, hpv, hvp, hltw, hpu⟩ := of_decide_eq_true hP
                    simp only [↓reduceIte, List.flatMap_cons, falsifiedCount_append, ih']
                    have hspt := dtRefine_spec (qMap u) q.1 x hqf
                    rw [falsifiedCount_filter_map_fst _ _ x ((sim x u).2.1 = some v ∧ (sim x u).2.2.val < p)
                      (fun t ht htf => by simp only [decide_eq_true_eq, (hspt.2 t ht htf).1, sim]), hspt.1]
                    have hiff : ((sim x u).2.1 = some v ∧ (sim x u).2.2.val < p) ↔
                        (eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧ (sim x v).2.2.val = p) := by
                      constructor
                      · rintro ⟨a, b⟩
                        exact ⟨⟨a, ho1 ▸ hpu,
                            show (sim x u).2.2.val < (sim x v).2.2.val by
                              rw [← ho1, hvp]; exact b⟩,
                          ⟨ho1 ▸ hsw, ho2 ▸ hpv,
                            show (sim x v).2.2.val < (sim x w).2.2.val by
                              rw [← ho1, ← ho2, hvp]; exact hltw⟩,
                          ho1 ▸ hvp⟩
                      · rintro ⟨h1, _, h3⟩; exact ⟨h1.1, h3 ▸ h1.2.2⟩
                    by_cases hc : (sim x u).2.1 = some v ∧ (sim x u).2.2.val < p
                    · have h1 := hiff.mp hc; simp [hc, h1]
                    · have hnc : ¬ (eoplEdge (sim x) u v ∧ eoplEdge (sim x) v w ∧
                          (sim x v).2.2.val = p) := fun h => hc (hiff.mpr h)
                      simp [hc, hnc]
              · rw [ite_eq_right hqf, Nat.zero_add]
                cases decide (q.2.1.2.1 = some w ∧ q.2.2.1 = some v ∧ q.2.1.2.2.val = p ∧
                    p < q.2.2.2.2.val ∧ q.2.1.1 = some u) with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
                | true =>
                    simp only [↓reduceIte, List.flatMap_cons, falsifiedCount_append, ih']
                    have hqt : q.1.eval x = true := Bool.eq_true_of_not_eq_false hqf
                    have h0 : falsifiedCount (((dtRefine (qMap u) q.1).filter fun t =>
                        decide (t.2.2.1 = some v ∧ t.2.2.2.val < p)).map Prod.fst) x = 0 := by
                      have htz := dtRefine_eval_true_zero (qMap u) q.1 hqt
                      by_contra hne
                      obtain ⟨c, hc, hcf⟩ := (falsifiedCount_pos_iff _ x).mp (Nat.pos_of_ne_zero hne)
                      obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hc
                      have hpos := (falsifiedCount_pos_iff _ x).mpr
                        ⟨t.1, List.mem_map.mpr ⟨t, (List.mem_filter.mp htf).1, rfl⟩, hcf⟩
                      omega
                    rw [h0, Nat.zero_add]
        exact ⟨by rw [hauxL (edgeRaw u v) (fun q hq hqf =>
              let p := hmem_uv q hq x hqf; ⟨p.1, p.2.1⟩), hcnt_uv x],
          by rw [hauxR (edgeRaw v w) (fun q hq hqf =>
              let p := hmem_vw q hq x hqf; ⟨p.1, p.2.1⟩), hcnt_vw x]⟩
      obtain ⟨ss, hv, hw⟩ := revRes_of_equiv_cover (F := F) (pathL u v w) (pathR u v w)
        (fun c hc => (hntL c hc).1) (fun c hc => (hntR c hc).1)
        (fun x => by rw [(hgood x).1]; split_ifs <;> decide)
        (fun x => by rw [(hgood x).1, (hgood x).2])
        (fun c₁ hc₁ c₂ hc₂ x h1 h2 => by
          obtain ⟨q₁, hqf₁, hct₁⟩ := List.mem_flatMap.mp hc₁
          obtain ⟨t₁, htf₁, rfl⟩ := List.mem_map.mp hct₁
          obtain ⟨q₂, hqf₂, hct₂⟩ := List.mem_flatMap.mp hc₂
          obtain ⟨t₂, htf₂, rfl⟩ := List.mem_map.mp hct₂
          have hq₁f : q₁.1.eval x = false := by
            cases hq : q₁.1.eval x with
            | false => rfl
            | true =>
                have h0 := dtRefine_eval_true_zero (qMap w) q₁.1 hq
                have hp := (falsifiedCount_pos_iff _ x).mpr
                  ⟨t₁.1, List.mem_map.mpr ⟨t₁, (List.mem_filter.mp htf₁).1, rfl⟩, h1⟩
                omega
          have hq₂f : q₂.1.eval x = false := by
            cases hq : q₂.1.eval x with
            | false => rfl
            | true =>
                have h0 := dtRefine_eval_true_zero (qMap u) q₂.1 hq
                have hp := (falsifiedCount_pos_iff _ x).mpr
                  ⟨t₂.1, List.mem_map.mpr ⟨t₂, (List.mem_filter.mp htf₂).1, rfl⟩, h2⟩
                omega
          have hl₁ := ((dtRefine_spec (qMap w) q₁.1 x hq₁f).2 t₁
            (List.mem_filter.mp htf₁).1 h1).2
          have hl₂ := ((dtRefine_spec (qMap u) q₂.1 x hq₂f).2 t₂
            (List.mem_filter.mp htf₂).1 h2).2
          have hq₁l := (hmem_uv q₁ (List.mem_filter.mp hqf₁).1 x hq₁f).2.2
          have hq₂l := (hmem_vw q₂ (List.mem_filter.mp hqf₂).1 x hq₂f).2.2
          intro lt; rw [hl₁ lt, hl₂ lt, hq₁l lt, hq₂l lt]; tauto)
      refine ⟨ss, hv, fun st hst => ?_⟩
      have hm1 : configMaxWidth (pathL u v w) ≤ 3 * qd :=
        cnfWidth_le_of_all fun c hc => (hntL c hc).2
      have hm2 : configMaxWidth (pathR u v w) ≤ 3 * qd :=
        cnfWidth_le_of_all fun c hc => (hntR c hc).2
      have := hw st hst; omega
    -- Assemble `cutAt p →* cutAt (p + 1)` via `hL_uv`, `htriple`, `revRes_of_perm`, and reversed `hR_vw`
    have hperm_flatMap_add : ∀ {α : Type} (xs : List α) (f g : α → List (Clause n)),
        (xs.flatMap fun a => f a ++ g a).Perm (xs.flatMap f ++ xs.flatMap g) := by
      intro α xs f g
      induction xs with
      | nil => simp
      | cons a rs ih =>
          simp only [List.flatMap_cons, List.append_assoc]
          exact (List.Perm.append_left (f a)
            ((List.Perm.append_left (g a) ih).trans (List.perm_append_comm_assoc _ _ _))).trans
              (by rw [← List.append_assoc])
    have hperm_flatMap_swap : ∀ {α β : Type} (xs : List α) (ys : List β) (f : α → β → List (Clause n)),
        (xs.flatMap fun a => ys.flatMap fun b => f a b).Perm
          (ys.flatMap fun b => xs.flatMap fun a => f a b) := by
      intro α β xs ys f
      induction xs with
      | nil =>
          have hnil : ys.flatMap (fun _ => ([] : List (Clause n))) = [] := by
            induction ys with | nil => rfl | cons _ rs ih => simp [ih]
          simp [hnil]
      | cons a rs ih =>
          simp only [List.flatMap_cons]
          exact (List.Perm.append_left _ ih).trans (hperm_flatMap_add ys (f a) _).symm
    have hperm_flatMap_congr : ∀ {α : Type} (xs : List α) (f g : α → List (Clause n)),
        (∀ a ∈ xs, (f a).Perm (g a)) → (xs.flatMap f).Perm (xs.flatMap g) := by
      intro α xs f g hfg
      induction xs with
      | nil => exact List.Perm.nil
      | cons a rs ih =>
          simp only [List.flatMap_cons]
          exact (hfg a List.mem_cons_self).append (ih fun b hb => hfg b (List.mem_cons_of_mem _ hb))
    obtain ⟨sL, hvL, hwL⟩ := revRes_chain_flatMap (F := F)
      (fun u => allV.flatMap fun v => edgeCross p u v)
      (fun u => allV.flatMap fun v => stayUV u v ++ allV.flatMap (pathL u v)) allV
      fun u _ => revRes_chain_flatMap (F := F) (fun v => edgeCross p u v)
        (fun v => stayUV u v ++ allV.flatMap (pathL u v)) allV fun v _ => hL_uv u v
    obtain ⟨sR, hvR, hwR⟩ := revRes_chain_flatMap (F := F)
      (fun v => allV.flatMap fun w => edgeCross (p + 1) v w)
      (fun v => allV.flatMap fun w => stayUV v w ++ allV.flatMap fun u => pathR u v w) allV
      fun v _ => revRes_chain_flatMap (F := F) (fun w => edgeCross (p + 1) v w)
        (fun w => stayUV v w ++ allV.flatMap fun u => pathR u v w) allV fun w _ => hR_vw v w
    obtain ⟨sMid, hvMid, hwMid⟩ := revRes_chain_flatMap (F := F)
      (fun u => allV.flatMap fun v => allV.flatMap (pathL u v))
      (fun u => allV.flatMap fun v => allV.flatMap (pathR u v)) allV
      fun u _ => revRes_chain_flatMap (F := F)
        (fun v => allV.flatMap (pathL u v)) (fun v => allV.flatMap (pathR u v)) allV
        fun v _ => revRes_chain_flatMap (F := F) (pathL u v) (pathR u v) allV fun w _ => htriple u v w
    have hpermL : (allV.flatMap fun u => allV.flatMap fun v => stayUV u v ++ allV.flatMap (pathL u v)).Perm
        ((allV.flatMap fun u => allV.flatMap (stayUV u)) ++
          (allV.flatMap fun u => allV.flatMap fun v => allV.flatMap (pathL u v))) := by
      have h1 : ∀ u, (allV.flatMap fun v => stayUV u v ++ allV.flatMap (pathL u v)).Perm
          (allV.flatMap (stayUV u) ++ allV.flatMap fun v => allV.flatMap (pathL u v)) :=
        fun u => hperm_flatMap_add allV (stayUV u) (fun v => allV.flatMap (pathL u v))
      have h2 : (allV.flatMap fun u => allV.flatMap fun v => stayUV u v ++ allV.flatMap (pathL u v)).Perm
          (allV.flatMap fun u => allV.flatMap (stayUV u) ++ allV.flatMap fun v => allV.flatMap (pathL u v)) :=
        hperm_flatMap_congr allV _ _ fun u _ => h1 u
      exact h2.trans (hperm_flatMap_add allV _ _)
    have hpermR : ((allV.flatMap fun u => allV.flatMap (stayUV u)) ++
          (allV.flatMap fun u => allV.flatMap fun v => allV.flatMap (pathR u v))).Perm
        (allV.flatMap fun v => allV.flatMap fun w => stayUV v w ++ allV.flatMap fun u => pathR u v w) := by
      have hswap1 : (allV.flatMap fun u => allV.flatMap fun v => allV.flatMap (pathR u v)).Perm
          (allV.flatMap fun v => allV.flatMap fun u => allV.flatMap (pathR u v)) :=
        hperm_flatMap_swap allV allV (fun u v => allV.flatMap (pathR u v))
      have hswap2 : (allV.flatMap fun v => allV.flatMap fun u => allV.flatMap (pathR u v)).Perm
          (allV.flatMap fun v => allV.flatMap fun w => allV.flatMap fun u => pathR u v w) := by
        have hperV : ∀ v, (allV.flatMap fun u => allV.flatMap (pathR u v)).Perm
            (allV.flatMap fun w => allV.flatMap fun u => pathR u v w) :=
          fun v => hperm_flatMap_swap allV allV (fun u w => pathR u v w)
        exact hperm_flatMap_congr allV _ _ fun v _ => hperV v
      have hjoin : ((allV.flatMap fun v => allV.flatMap (stayUV v)) ++
            (allV.flatMap fun v => allV.flatMap fun w => allV.flatMap fun u => pathR u v w)).Perm
          (allV.flatMap fun v => allV.flatMap fun w => stayUV v w ++ allV.flatMap fun u => pathR u v w) := by
        have h1 : ∀ v, (allV.flatMap (stayUV v) ++ allV.flatMap fun w => allV.flatMap fun u => pathR u v w).Perm
            (allV.flatMap fun w => stayUV v w ++ allV.flatMap fun u => pathR u v w) :=
          fun v => (hperm_flatMap_add allV (stayUV v) (fun w => allV.flatMap fun u => pathR u v w)).symm
        have h2 : (allV.flatMap fun v => allV.flatMap (stayUV v) ++
              allV.flatMap fun w => allV.flatMap fun u => pathR u v w).Perm
            (allV.flatMap fun v => allV.flatMap fun w => stayUV v w ++ allV.flatMap fun u => pathR u v w) := by
          exact hperm_flatMap_congr allV _ _ fun v _ => h1 v
        exact (hperm_flatMap_add allV _ _).symm.trans h2
      exact (List.Perm.append_left _ (hswap1.trans hswap2)).trans hjoin
    have hcw_stay : ∀ u v, ∀ c ∈ stayUV u v, clauseWidth c ≤ 3 * qd := by
      intro u v c hc
      obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hc
      have := ((hedgeRaw_props u v).1 q (List.mem_filter.mp hqf).1).2; omega
    have hcw_pL : ∀ u v w, ∀ c ∈ pathL u v w, clauseWidth c ≤ 3 * qd := by
      intro u v w c hc
      obtain ⟨q, hqf, hct⟩ := List.mem_flatMap.mp hc
      obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hct
      have hq_in := (List.mem_filter.mp hqf).1
      obtain ⟨_, _, _, hntw⟩ := dtRefine_chain (F := F) (qMap w) (hqDep w)
        q.1 ((hedgeRaw_props u v).1 q hq_in).1
      have := ((hedgeRaw_props u v).1 q hq_in).2
      have := (hntw t (List.mem_filter.mp htf).1).2; omega
    have hcw_pR : ∀ u v w, ∀ c ∈ pathR u v w, clauseWidth c ≤ 3 * qd := by
      intro u v w c hc
      obtain ⟨q, hqf, hct⟩ := List.mem_flatMap.mp hc
      obtain ⟨t, htf, rfl⟩ := List.mem_map.mp hct
      have hq_in := (List.mem_filter.mp hqf).1
      obtain ⟨_, _, _, hntu⟩ := dtRefine_chain (F := F) (qMap u) (hqDep u)
        q.1 ((hedgeRaw_props v w).1 q hq_in).1
      have := ((hedgeRaw_props v w).1 q hq_in).2
      have := (hntu t (List.mem_filter.mp htf).1).2; omega
    obtain ⟨sp1, hvp1, hwp1⟩ := revRes_of_perm (F := F) hpermL
    obtain ⟨sp2, hvp2, hwp2⟩ := revRes_of_perm (F := F) hpermR
    have hvMid' := revResChainValid_frame (allV.flatMap fun u => allV.flatMap (stayUV u)) [] hvMid
    have hvR_rev := revResChainValid_reverse_flip hvR
    dsimp only [cutAt]; rw [ite_eq_right (by omega : p ≠ 0), ite_eq_right (Nat.succ_ne_zero p)]
    refine ⟨sL ++ sp1 ++ sMid.map (RevResStep.frame (allV.flatMap fun u => allV.flatMap (stayUV u)) []) ++
        sp2 ++ sR.reverse.map RevResStep.flip,
      revResChainValid_append
        (revResChainValid_append
          (revResChainValid_append (revResChainValid_append hvL hvp1) (by simpa using hvMid')) hvp2)
        hvR_rev,
      fun st hst => ?_⟩
    rcases List.mem_append.mp hst with h1234 | h5
    · rcases List.mem_append.mp h1234 with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hwL st h1
          · refine Nat.le_trans (hwp1 st h2)
              (Nat.le_trans (cnfWidth_le_of_all (w := 3 * qd) fun c hc => ?_)
                (by dsimp only [W]; omega))
            obtain ⟨u, _, hc1⟩ := List.mem_flatMap.mp hc
            obtain ⟨v, _, hc2⟩ := List.mem_flatMap.mp hc1
            rcases List.mem_append.mp hc2 with hs | hp
            · exact hcw_stay u v c hs
            · obtain ⟨w, _, hcw⟩ := List.mem_flatMap.mp hp; exact hcw_pL u v w c hcw
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h3
          rw [(RevResStep.frame_props (F := F) _ [] s).2.2]; exact hwMid s hs
      · refine Nat.le_trans (hwp2 st h4)
          (Nat.le_trans (cnfWidth_le_of_all (w := 3 * qd) fun c hc => ?_)
            (by dsimp only [W]; omega))
        rcases List.mem_append.mp hc with hs | hp
        · obtain ⟨u, _, hc1⟩ := List.mem_flatMap.mp hs
          obtain ⟨v, _, hc2⟩ := List.mem_flatMap.mp hc1; exact hcw_stay u v c hc2
        · obtain ⟨u, _, hc1⟩ := List.mem_flatMap.mp hp
          obtain ⟨v, _, hc2⟩ := List.mem_flatMap.mp hc1
          obtain ⟨w, _, hc3⟩ := List.mem_flatMap.mp hc2; exact hcw_pR u v w c hc3
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h5
      rw [RevResStep.flip_activeWidth]; exact hwR s (List.mem_reverse.mp hs)
  -- Chain `cutAt 0 →* cutAt (M + 1) = []`, then reverse & flip to get `[] →* [[]]`
  have hchainAll : ∀ k : Nat, ∃ steps : List (RevResStep n),
      revResChainValid F (cutAt 0) steps (cutAt k) ∧ ∀ st ∈ steps, st.activeWidth ≤ W := by
    intro k; induction k with
    | zero => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | succ k ih =>
        obtain ⟨s1, hv1, hw1⟩ := ih
        by_cases hk0 : k = 0
        · subst hk0; exact hstep0
        · obtain ⟨s2, hv2, hw2⟩ := hstepP k (Nat.pos_of_ne_zero hk0)
          exact ⟨s1 ++ s2, revResChainValid_append hv1 hv2, fun st hst =>
            (List.mem_append.mp hst).elim (hw1 st) (hw2 st)⟩
  obtain ⟨sAll, hvAll, hwAll⟩ := hchainAll (M + 1)
  have hcutEnd : cutAt (M + 1) = [] := by
    dsimp only [cutAt]; rw [ite_eq_right (Nat.succ_ne_zero M)]
    have hzero : ∀ u v : Fin (M + 1), edgeCross (M + 1) u v = [] := fun u v => by
      dsimp only [edgeCross]
      have hfil : ((edgeRaw u v).filter fun q =>
          decide (q.2.1.2.1 = some v ∧ q.2.2.1 = some u ∧ q.2.1.2.2.val < M + 1 ∧
            M + 1 ≤ q.2.2.2.2.val)) = [] :=
        List.filter_eq_nil_iff.mpr fun q _ hdec =>
          Nat.not_le_of_gt q.2.2.2.2.isLt (of_decide_eq_true hdec).2.2.2
      rw [hfil]; rfl
    have hinner : ∀ u : Fin (M + 1), allV.flatMap (fun v => edgeCross (M + 1) u v) = [] := fun u => by
      simp_rw [hzero]; exact flatMap_nil_eq_nil allV
    simp_rw [hinner]; exact flatMap_nil_eq_nil allV
  have hcut0 : cutAt 0 = [[]] := ite_eq_left rfl
  rw [hcut0, hcutEnd] at hvAll
  refine ⟨⟨sAll.reverse.map RevResStep.flip, revResChainValid_reverse_flip hvAll⟩, ?_⟩
  refine revResStepsWidth_le_of_all fun st hst => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hst
  rw [RevResStep.flip_activeWidth]
  exact hwAll s (List.mem_reverse.mp hs)

/-! ## Section 3: `HKT '24` Feasible Disjunction (`FDP`) vs. Interpolation (`FIP`) & Bridges -/

/-- Embed a literal over `Fin n₁` into the left block of `Fin (n₁ + n₂)`. -/
def shiftLitLeft {n₁ n₂ : Nat} (l : Lit n₁) : Lit (n₁ + n₂) :=
  ⟨Fin.castAdd n₂ l.var, l.sign⟩

/-- Embed a literal over `Fin n₂` into the right block of `Fin (n₁ + n₂)`. -/
def shiftLitRight {n₁ n₂ : Nat} (l : Lit n₂) : Lit (n₁ + n₂) :=
  ⟨Fin.natAdd n₁ l.var, l.sign⟩

/-- Disjoint-variable union `F₁ ⊔ F₂` of two CNFs `F₁ : CNF n₁` and `F₂ : CNF n₂`. -/
def disjointCNFUnion {n₁ n₂ : Nat} (F₁ : CNF n₁) (F₂ : CNF n₂) : CNF (n₁ + n₂) :=
  F₁.map (List.map (shiftLitLeft (n₂ := n₂))) ++ F₂.map (List.map (shiftLitRight (n₁ := n₁)))

/-- Evaluating a left-shifted clause on `x : Assignment (n₁ + n₂)` equals evaluating on the left
restriction `fun i => x (Fin.castAdd n₂ i)`. -/
theorem clause_eval_shiftLeft {n₁ n₂ : Nat} (c : Clause n₁) (x : Assignment (n₁ + n₂)) :
    Clause.eval (c.map (shiftLitLeft (n₂ := n₂))) x = c.eval (fun i => x (Fin.castAdd n₂ i)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, Clause.eval, List.any_cons, Lit.eval, shiftLitLeft]
      congr 1

/-- Evaluating a right-shifted clause on `x : Assignment (n₁ + n₂)` equals evaluating on the right
restriction `fun j => x (Fin.natAdd n₁ j)`. -/
theorem clause_eval_shiftRight {n₁ n₂ : Nat} (c : Clause n₂) (x : Assignment (n₁ + n₂)) :
    Clause.eval (c.map (shiftLitRight (n₁ := n₁))) x = c.eval (fun j => x (Fin.natAdd n₁ j)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, Clause.eval, List.any_cons, Lit.eval, shiftLitRight]
      congr 1

/-- Exact evaluation of `disjointCNFUnion F₁ F₂` as the conjunction of left and right evaluations. -/
theorem disjointCNFUnion_eval {n₁ n₂ : Nat} (F₁ : CNF n₁) (F₂ : CNF n₂)
    (x : Assignment (n₁ + n₂)) :
    (disjointCNFUnion F₁ F₂).eval x =
      (F₁.eval (fun i => x (Fin.castAdd n₂ i)) && F₂.eval (fun j => x (Fin.natAdd n₁ j))) := by
  simp only [disjointCNFUnion, CNF.eval, List.all_append]
  congr 1
  · induction F₁ with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.all_cons, clause_eval_shiftLeft, ih]
  · induction F₂ with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.all_cons, clause_eval_shiftRight, ih]

/-- If `F₁` is unsatisfiable, then `disjointCNFUnion F₁ F₂` is unsatisfiable. -/
theorem disjointCNFUnion_unsat_of_left {n₁ n₂ : Nat} {F₁ : CNF n₁} (F₂ : CNF n₂)
    (h₁ : F₁.Unsatisfiable) : (disjointCNFUnion F₁ F₂).Unsatisfiable := by
  intro x; rw [disjointCNFUnion_eval, h₁ _, Bool.false_and]

/-- If `F₂` is unsatisfiable, then `disjointCNFUnion F₁ F₂` is unsatisfiable. -/
theorem disjointCNFUnion_unsat_of_right {n₁ n₂ : Nat} (F₁ : CNF n₁) {F₂ : CNF n₂}
    (h₂ : F₂.Unsatisfiable) : (disjointCNFUnion F₁ F₂).Unsatisfiable := by
  intro x; rw [disjointCNFUnion_eval, h₂ _, Bool.and_false]

/-- Depth-`(1, 0)` reduction from `eitherProblem (Search(F₁)) (Search(F₂))` to
`Search(disjointCNFUnion F₁ F₂)`. -/
def eitherSearch_reduces_to_disjointCNFUnion {n₁ n₂ : Nat} {F₁ : CNF n₁} {F₂ : CNF n₂}
    (h₁ : F₁.Unsatisfiable) (h₂ : F₂.Unsatisfiable) :
    DTReduction 1 0 (eitherProblem (cnfSearchProb F₁ h₁) (cnfSearchProb F₂ h₂))
      (cnfSearchProb (disjointCNFUnion F₁ F₂) (disjointCNFUnion_unsat_of_left F₂ h₁)) where
  queryMap := fun (q : Fin (n₁ + n₂)) =>
    if h : q.val < n₁ then
      .branch (Sum.inl ⟨q.val, h⟩) fun a => .leaf a.1
    else
      .branch (Sum.inr ⟨q.val - n₁, by omega⟩) fun a => .leaf a.2
  solMap := fun (s : Fin (disjointCNFUnion F₁ F₂).length) =>
    if h : s.val < F₁.length then
      .leaf (Sum.inl ⟨s.val, h⟩)
    else
      .leaf (Sum.inr ⟨s.val - F₁.length, by
        have hs := s.isLt
        simp only [disjointCNFUnion, List.length_append, List.length_map] at hs
        omega⟩)
  queryDepth := fun (q : Fin (n₁ + n₂)) => by
    by_cases h : q.val < n₁
    · rw [dite_eq_left h]; intro _; trivial
    · rw [dite_eq_right h]; intro _; trivial
  solDepth := fun (s : Fin (disjointCNFUnion F₁ F₂).length) => by
    by_cases h : s.val < F₁.length
    · rw [dite_eq_left h]; trivial
    · rw [dite_eq_right h]; trivial
  sound := fun (x : Fin n₁ ⊕ Fin n₂ → Bool × Bool) (s : Fin (disjointCNFUnion F₁ F₂).length) hs => by
    let simX : Assignment (n₁ + n₂) := fun q =>
      (if h : q.val < n₁ then
        QueryDT.branch (Sum.inl ⟨q.val, h⟩) (fun (a : Bool × Bool) => QueryDT.leaf a.1)
      else
        QueryDT.branch (Sum.inr ⟨q.val - n₁, by omega⟩) (fun (a : Bool × Bool) => QueryDT.leaf a.2)).eval x
    have hL : (fun i : Fin n₁ => simX (Fin.castAdd n₂ i)) = fun i => (x (Sum.inl i)).1 := by
      funext i; dsimp only [simX]
      have hi : (Fin.castAdd n₂ i).val < n₁ := i.isLt
      rw [dite_eq_left hi]; rfl
    have hR : (fun j : Fin n₂ => simX (Fin.natAdd n₁ j)) = fun j => (x (Sum.inr j)).2 := by
      funext j; dsimp only [simX]
      have hnot : ¬ ((Fin.natAdd n₁ j).val < n₁) := by simp [Fin.natAdd]
      rw [dite_eq_right hnot]
      have hsub : (Fin.natAdd n₁ j).val - n₁ = j.val := by simp [Fin.natAdd]
      have hfin : (⟨(Fin.natAdd n₁ j).val - n₁, by omega⟩ : Fin n₂) = j := Fin.ext hsub
      change (x (Sum.inr ⟨(Fin.natAdd n₁ j).val - n₁, _⟩)).2 = (x (Sum.inr j)).2
      rw [hfin]
    let U := disjointCNFUnion F₁ F₂
    change (U[s.val]'s.isLt).eval simX = false at hs
    by_cases hlt : s.val < F₁.length
    · rw [dite_eq_left hlt]
      change (F₁[s.val]'hlt).eval (fun i => (x (Sum.inl i)).1) = false
      have hget : U[s.val]'s.isLt =
          (F₁[s.val]'hlt).map (shiftLitLeft (n₂ := n₂)) := by
        simp only [U, disjointCNFUnion]
        rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      rw [hget, clause_eval_shiftLeft, hL] at hs
      exact hs
    · rw [dite_eq_right hlt]
      have hj : s.val - F₁.length < F₂.length := by
        have hlen := s.isLt
        simp only [disjointCNFUnion, List.length_append, List.length_map] at hlen
        omega
      change (F₂[s.val - F₁.length]'hj).eval (fun j => (x (Sum.inr j)).2) = false
      have hget : U[s.val]'s.isLt =
          (F₂[s.val - F₁.length]'hj).map (shiftLitRight (n₁ := n₁)) := by
        simp only [U, disjointCNFUnion]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.getElem_map]
      rw [hget, clause_eval_shiftRight, hR] at hs
      exact hs

/-- Depth-`(1, 0)` converse reduction from `Search(disjointCNFUnion F₁ F₂)` to
`eitherProblem (Search(F₁)) (Search(F₂))`. -/
def disjointCNFUnion_reduces_to_eitherSearch {n₁ n₂ : Nat} {F₁ : CNF n₁} {F₂ : CNF n₂}
    (h₁ : F₁.Unsatisfiable) (h₂ : F₂.Unsatisfiable) :
    DTReduction 1 0
      (cnfSearchProb (disjointCNFUnion F₁ F₂) (disjointCNFUnion_unsat_of_left F₂ h₁))
      (eitherProblem (cnfSearchProb F₁ h₁) (cnfSearchProb F₂ h₂)) where
  queryMap := fun (q : Fin n₁ ⊕ Fin n₂) =>
    match q with
    | Sum.inl i => .branch (Fin.castAdd n₂ i) fun b => .leaf (b, false)
    | Sum.inr j => .branch (Fin.natAdd n₁ j) fun b => .leaf (false, b)
  solMap := fun (s : Fin F₁.length ⊕ Fin F₂.length) =>
    match s with
    | Sum.inl i => .leaf ⟨i.val, by
        simp only [disjointCNFUnion, List.length_append, List.length_map]; omega⟩
    | Sum.inr j => .leaf ⟨F₁.length + j.val, by
        simp only [disjointCNFUnion, List.length_append, List.length_map]; omega⟩
  queryDepth := fun (q : Fin n₁ ⊕ Fin n₂) => by cases q <;> intro _ <;> trivial
  solDepth := fun (s : Fin F₁.length ⊕ Fin F₂.length) => by cases s <;> trivial
  sound := fun (x : Assignment (n₁ + n₂)) (s : Fin F₁.length ⊕ Fin F₂.length) hs => by
    let U := disjointCNFUnion F₁ F₂
    cases s with
    | inl i =>
        have hiU : i.val < U.length := by
          simp only [U, disjointCNFUnion, List.length_append, List.length_map]; omega
        have hget : U[i.val]'hiU = (F₁[i.val]'i.isLt).map (shiftLitLeft (n₂ := n₂)) := by
          simp only [U, disjointCNFUnion]
          rw [List.getElem_append_left (by simp), List.getElem_map]
        change Clause.eval (U[i.val]'hiU) x = false
        rw [hget, clause_eval_shiftLeft]
        exact hs
    | inr j =>
        have hjU : F₁.length + j.val < U.length := by
          simp only [U, disjointCNFUnion, List.length_append, List.length_map]; omega
        have hget : U[F₁.length + j.val]'hjU =
            (F₂[j.val]'j.isLt).map (shiftLitRight (n₁ := n₁)) := by
          simp only [U, disjointCNFUnion]
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
        change Clause.eval (U[F₁.length + j.val]'hjU) x = false
        rw [hget, clause_eval_shiftRight]
        exact hs

/-- **Exact Feasible Disjunction for Tree-Resolution Depth (`treeRes_feasible_disjunction`):**
any depth-`d` decision-tree solver for `eitherProblem (Search(F₁)) (Search(F₂))` extracts a
depth-`≤ d` Tree Resolution refutation of either `F₁` or `F₂`. -/
theorem treeRes_feasible_disjunction {n₁ n₂ d : Nat} {F₁ : CNF n₁} {F₂ : CNF n₂}
    (h₁ : F₁.Unsatisfiable) (h₂ : F₂.Unsatisfiable)
    (hsol : SolvesDT d (eitherProblem (cnfSearchProb F₁ h₁) (cnfSearchProb F₂ h₂))) :
    (∃ p₁ : TreeResProof F₁, treeResDepth p₁.tree ≤ d) ∨
      (∃ p₂ : TreeResProof F₂, treeResDepth p₂.tree ≤ d) := by
  rcases solvesDT_eitherProblem_disjunction (R₁ := cnfSearchProb F₁ h₁)
      (R₂ := cnfSearchProb F₂ h₂) false false hsol with hL | hR
  · exact Or.inl ((fp_dt_iff_treeRes_depth h₁).mp hL)
  · exact Or.inr ((fp_dt_iff_treeRes_depth h₂).mp hR)

/-- **Disjoint-CNF Feasible Disjunction Property (`treeRes_disjoint_union_fdp`, `HKT '24`):**
any Tree Resolution refutation of the disjoint-variable CNF union `disjointCNFUnion F₁ F₂` of
depth `≤ d` yields a Tree Resolution refutation of depth `≤ d` for either `F₁` or `F₂`. -/
theorem treeRes_disjoint_union_fdp {n₁ n₂ d : Nat} {F₁ : CNF n₁} {F₂ : CNF n₂}
    (h₁ : F₁.Unsatisfiable) (h₂ : F₂.Unsatisfiable)
    (p : TreeResProof (disjointCNFUnion F₁ F₂)) (hd : treeResDepth p.tree ≤ d) :
    (∃ p₁ : TreeResProof F₁, treeResDepth p₁.tree ≤ d) ∨
      (∃ p₂ : TreeResProof F₂, treeResDepth p₂.tree ≤ d) := by
  have hsolU : SolvesDT d
      (cnfSearchProb (disjointCNFUnion F₁ F₂) (disjointCNFUnion_unsat_of_left F₂ h₁)) :=
    (fp_dt_iff_treeRes_depth (disjointCNFUnion_unsat_of_left F₂ h₁)).mpr ⟨p, hd⟩
  have hsolE : SolvesDT (1 * d + 0)
      (eitherProblem (cnfSearchProb F₁ h₁) (cnfSearchProb F₂ h₂)) :=
    (eitherSearch_reduces_to_disjointCNFUnion h₁ h₂).solvesDT hsolU
  have hsolE' : SolvesDT d (eitherProblem (cnfSearchProb F₁ h₁) (cnfSearchProb F₂ h₂)) := by
    simpa using hsolE
  exact treeRes_feasible_disjunction h₁ h₂ hsolE'

/-- Combine a shared-variable assignment `z : Assignment nS` with a private assignment
`a : Assignment nP` into an assignment over `Fin (nS + nP)`. -/
def splitAssign {nS nP : Nat} (z : Assignment nS) (a : Assignment nP) : Assignment (nS + nP) :=
  fun i => if h : i.val < nS then z ⟨i.val, h⟩ else a ⟨i.val - nS, by omega⟩

/-- Split CNF pair `(F_A(z, a), F_B(z, b))` over `nS` shared variables and disjoint private
variable blocks `nA` and `nB` (`HKT '24` feasible interpolation framework). -/
structure SplitCNF (nA nB nS : Nat) where
  -- Left CNF `F_A(z, a)` over shared variables `z` and private variables `a`.
  leftCNF : CNF (nS + nA)
  -- Right CNF `F_B(z, b)` over shared variables `z` and private variables `b`.
  rightCNF : CNF (nS + nB)

/-- Under shared assignment `z`, `leftCNF(z, ·)` is unsatisfiable over all private `a`. -/
def SplitCNF.LeftUnsat {nA nB nS : Nat} (S : SplitCNF nA nB nS) (z : Assignment nS) : Prop :=
  ∀ a : Assignment nA, S.leftCNF.eval (splitAssign z a) = false

/-- Under shared assignment `z`, `rightCNF(z, ·)` is unsatisfiable over all private `b`. -/
def SplitCNF.RightUnsat {nA nB nS : Nat} (S : SplitCNF nA nB nS) (z : Assignment nS) : Prop :=
  ∀ b : Assignment nB, S.rightCNF.eval (splitAssign z b) = false

/-- Decision-tree Feasible Interpolation (`FeasibleInterpolationDT d S`, `HKT '24`):
a depth-`≤ d` decision tree over the `nS` shared variables separating `LeftUnsat z` (`false`)
from `RightUnsat z` (`true`). -/
def FeasibleInterpolationDT {nA nB nS : Nat} (d : Nat) (S : SplitCNF nA nB nS) : Prop :=
  ∃ I : QueryDT (Fin nS) Bool Bool, I.DepthLe d ∧
    ∀ z : Assignment nS,
      (I.eval z = false → S.LeftUnsat z) ∧ (I.eval z = true → S.RightUnsat z)

/-- Feasible Disjunction predicate on a pair of disjoint-variable CNFs. -/
def FeasibleDisjunctionProp {n₁ n₂ : Nat} (F₁ : CNF n₁) (F₂ : CNF n₂) : Prop :=
  F₁.Unsatisfiable ∨ F₂.Unsatisfiable

/-- **`FIP ⇒ FDP` (`fip_implies_fdp`, `HKT '24`):** at `nS = 0` (disjoint variables), any
decision-tree feasible interpolant collapses to a constant selector proving `F_A` or `F_B`
unsatisfiable. -/
theorem fip_implies_fdp {nA nB d : Nat} (S : SplitCNF nA nB 0)
    (h : FeasibleInterpolationDT d S) :
    S.LeftUnsat Fin.elim0 ∨ S.RightUnsat Fin.elim0 := by
  obtain ⟨I, _, hspec⟩ := h
  cases hv : I.eval Fin.elim0 with
  | false => exact Or.inl ((hspec Fin.elim0).1 hv)
  | true => exact Or.inr ((hspec Fin.elim0).2 hv)

/-- **Exact `nS = 0` Equivalence (`fip_zero_shared_iff_disjoint_unsat`, `HKT '24`):**
with zero shared variables, existence of a depth-`0` (or any depth-`d`) feasible interpolant is
equivalent to `S.LeftUnsat Fin.elim0 ∨ S.RightUnsat Fin.elim0`, showing that `FIP` strictly
generalizes `FDP` by introducing shared variables `nS > 0`. -/
theorem fip_zero_shared_iff_disjoint_unsat {nA nB : Nat} (S : SplitCNF nA nB 0) :
    (∃ d : Nat, FeasibleInterpolationDT d S) ↔
      (S.LeftUnsat Fin.elim0 ∨ S.RightUnsat Fin.elim0) := by
  constructor
  · rintro ⟨d, h⟩; exact fip_implies_fdp S h
  · intro h
    rcases h with hL | hR
    · refine ⟨0, .leaf false, trivial, fun z => ?_⟩
      have hz : z = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hz
      exact ⟨fun _ => hL, fun hc => (by cases hc)⟩
    · refine ⟨0, .leaf true, trivial, fun z => ?_⟩
      have hz : z = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hz
      exact ⟨fun hc => (by cases hc), fun _ => hR⟩

/-- **Bidirectional `RevRes ↔ EOPL` & `CLS = PPAD ∩ PLS` Master Duality
(`revRes_iff_eopl_duality`, `GHJMPRT '24` + `FGHS '23`):**
combines both directions of the Reversible Resolution ↔ `EOPL` characterization, the
`TreeRes ⊆ RevResT ⊆ RevRes ⊆ DAGRes` proof-system hierarchy, the `EOPL`/`SOPL` query-class
placements, and the exact `CLS^{dt} = PPAD^{dt} ∩ PLS^{dt}` strict diamond. -/
theorem revRes_iff_eopl_duality :
    -- (1) Exact bidirectional `RevRes ↔ EOPL` query-reduction / proof-width characterization
    (∀ {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
      (∀ π : RevResProof F,
        ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat)
          (eoplQueryProblem M))) ∧
      (∀ π : RevResTProof F,
        ∃ M : Nat, Nonempty (DTReduction (π.width + 2) 0 (cnfSearchProb F hunsat)
          (soplQueryProblem M))) ∧
      (∀ {qd sd M : Nat},
        DTReduction qd sd (cnfSearchProb F hunsat) (eoplQueryProblem M) →
        ∃ π : RevResProof F, π.width ≤ 3 * qd + sd)) ∧
    -- (2) Proof-system simulations `TreeRes ⊆ RevResT ⊆ RevRes ⊆ DAGRes`
    (∀ {n : Nat} {F : CNF n},
      (∀ t : TreeResProof F,
        ∃ π : RevResTProof F, π.size = t.tree.size ∧ π.width ≤ treeResDepth t.tree) ∧
      (∀ π : RevResProof F,
        ∃ d : DAGResProof F, d.size ≤ 2 * π.size + 1 ∧ d.width ≤ π.width)) ∧
    -- (3) `CLS = PPAD ∩ PLS`, `EOPL ∈ CLS`, `SOPL ∈ PPADS ∩ PLS`, and strict query diamond
    ((∀ F, InCLS F ↔ InPPAD F ∧ InPLS F) ∧
      InCLS eoplQueryProblem ∧
      InPPADS soplQueryProblem ∧
      InPLS soplQueryProblem ∧
      QueryClassStrictSubset InFP InCLS ∧
      QueryClassStrictSubset InCLS InPPAD ∧
      QueryClassStrictSubset InCLS InPLS) :=
  ⟨fun hunsat =>
      ⟨fun π => revRes_to_eopl hunsat π,
       fun π => revResT_to_sopl hunsat π,
       fun r => eopl_dt_to_revRes r⟩,
   ⟨fun t => treeRes_to_revResT t, fun π => revRes_to_dagRes π⟩,
   ⟨inCLS_iff_inPPADCapPLS, eopl_in_cls, sopl_in_ppads, sopl_in_pls,
    fp_strict_subset_cls, cls_strict_subset_ppad, cls_strict_subset_pls⟩⟩

/-- **Bounded-Arithmetic `PV₁ + EOPL ↔ CLS` Bridge (`pv1_eopl_cls_bounded_arith_bridge`):**
connects the query/proof-complexity characterization directly to the syntactic bounded-arithmetic
witnessing theorems of `PNP.TFNPBoundedArithLattice`:
1. `PV₁(Th_∀) + EOPL` proves `R.toSigma1b` iff `R` bounded-Turing reduces to `PV1CLSInstance`,
2. syntactic theory inclusion `PV₁ + EOPL ⊆ (PV₁ + EoL) ∩ (PV₁ + PLS)`,
3. finitary `PV₁ + PLS ⊆ T¹₂` and `T¹₂ ⊢ PLS` (`pls_totality_provable_in_t12`). -/
theorem pv1_eopl_cls_bounded_arith_bridge :
    (∀ {ctx : Nat} (R : PNP.TFNPBoundedArithLattice.PV1SearchProblem ctx),
      Nonempty (PNP.TFNPBoundedArithLattice.PV1PlusAxProof true .eopl [] [R.toSigma1b]) ↔
        ∃ I : PNP.TFNPBoundedArithLattice.PV1CLSInstance 1,
          Nonempty (PNP.TFNPBoundedArithLattice.BoundedTuringReduces R I.toSearchProblem)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (PNP.KPTStudentTeacherAndT12PLS.Sigma1bFormula ctx)},
      Nonempty (PNP.TFNPBoundedArithLattice.PV1PlusAxProof true .eopl Γ Δ) →
        Nonempty (PNP.TFNPBoundedArithLattice.PV1PlusAxProof true .eol Γ Δ) ∧
        Nonempty (PNP.TFNPBoundedArithLattice.PV1PlusAxProof true .pls Γ Δ)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (PNP.KPTStudentTeacherAndT12PLS.Sigma1bFormula ctx)},
      Nonempty (PNP.TFNPBoundedArithLattice.PV1PlusAxProof false .pls Γ Δ) →
        Nonempty (PNP.KPTStudentTeacherAndT12PLS.T12Proof Γ Δ)) ∧
    (∀ {ctx : Nat} (P : PNP.KPTStudentTeacherAndT12PLS.PV1PLSInstance ctx),
      Nonempty (PNP.KPTStudentTeacherAndT12PLS.T12Proof [] [P.totalityFormula])) :=
  ⟨fun R => (PNP.TFNPBoundedArithLattice.pv1_plus_eopl_iff_cls R).1,
   fun ⟨π⟩ => let p := PNP.TFNPBoundedArithLattice.pv1_eopl_subseteq_eol_and_pls π; ⟨⟨p.1⟩, ⟨p.2⟩⟩,
   fun ⟨π⟩ => ⟨PNP.TFNPBoundedArithLattice.pv1_pls_finitary_subseteq_t12 π⟩,
   fun P => ⟨PNP.KPTStudentTeacherAndT12PLS.pls_totality_provable_in_t12 P⟩⟩

end PNP.CLSEqualsPPADInterPLSTheorem

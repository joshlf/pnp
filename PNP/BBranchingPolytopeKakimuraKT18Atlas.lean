/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KakimuraKT18BBranchingSparsityCore
import PNP.KakimuraKT18MultiPhaseGreedyAndTDICore
import PNP.KakimuraKT18DisjointPackingAndIDPTheorem

/-!
# Atlas of b-Branching Polytopes, Packing Theorems, and Counterexample Separations

Unified public entry point and kernel-checked finite witnesses for Kakimura, Kamiyama, and
Takazawa (*"The b-branching problem in digraphs"*, `arXiv:1802.02381v1`, *MFCS 2018* LIPIcs
117:12, *DAM* 283 (2020)):

1. **Concrete Repairs & Counterexample Witnesses (`Section 2`):** `[KKT18-E1]` (negative
   reduced weight filtering), `[KKT18-E2]` (nested dual nonnegativity repair), `[KKT18-E3]`
   (disjoint-set Lemma 9 failure), `[W176-P2-F3-1]` (Theorem 8 `b`-vs-`b'` sparsity), and
   `[W176-P2-F3-2]` (Corollary 15 simple IDP vs raw Corollary 14 multiplicity).
2. **Necessity Controls (`Section 3`):** `NC-BI`, `NC-K2`, and `NC-B0`.
3. **Unified Theorem Suites (`Section 4`):** `SparsityAndLemma6Suite`,
   `MultiPhaseGreedyAndTDISuite`, `PackingCoveringAndIDPSuite`,
   `RepairsAndCounterexamplesSuite`, and `KakimuraKT18Master` (`kakimuraKT18_master`).
-/

set_option autoImplicit false

namespace PNP.BBranchingPolytopeKakimuraKT18Atlas

open PNP.KakimuraKT18
open PNP.Kamiyama10QuasiAdditiveLPDualityCore (ratListSum)

/-! ## Section 1: Kernel Decidability and `algBB` Unfolding Helpers -/

private def vec2 {α : Type} (a b : α) : Fin 2 → α := fun i => if i.val = 0 then a else b
private def vec3 {α : Type} (a b c : α) : Fin 3 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c
private def vec4 {α : Type} (a b c d : α) : Fin 4 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

private theorem posCap_of_bool {n : Nat} (b : Fin n → Nat)
    (h : (List.finRange n).all (fun v => decide (1 ≤ b v)) = true) : PosCap n b :=
  fun v => decide_eq_true_eq.mp (List.all_eq_true.mp h v (List.mem_finRange v))

private theorem isInIndep_of_bool {n : Nat} (D : Digraph n) (b : Fin n → Nat) (F : Fin D.m → Bool)
    (h : (List.finRange n).all (fun v => decide (dIn D F v ≤ b v)) = true) : IsInIndep D b F :=
  fun v => decide_eq_true_eq.mp (List.all_eq_true.mp h v (List.mem_finRange v))

private theorem forall_nonempty_fin_bool {n : Nat} (P : (Fin n → Bool) → Prop)
    (bP : (Fin n → Bool) → Bool) (hbP : ∀ X, bP X = true → P X)
    (h : (List.finRange (2 ^ n)).all (fun S => !nonemptyMask S || bP (memMask S)) = true) :
    ∀ X : Fin n → Bool, (∃ v, X v = true) → P X := by
  intro X ⟨v, hv⟩
  have hm := List.all_eq_true.mp h (ofPred X) (List.mem_finRange _)
  have hne : nonemptyMask (ofPred X) = true := (nonemptyMask_iff _).mpr ⟨v, by simpa [memMask_ofPred] using hv⟩
  have hmem : memMask (ofPred X) = X := funext fun w => memMask_ofPred X w
  simp only [hne, Bool.not_true, Bool.false_or] at hm
  exact hbP X (hmem ▸ hm)

private theorem isSparsityIndep_of_bool {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (F : Fin D.m → Bool)
    (h : (List.finRange (2 ^ n)).all (fun S =>
      !nonemptyMask S || decide (inducedCount D F (memMask S) + 1 ≤ capSum b (memMask S))) = true) :
    IsSparsityIndep D b F :=
  forall_nonempty_fin_bool _ _ (fun _ => decide_eq_true_eq.mp) h

private theorem isBBranching_of_bool {n : Nat} (D : Digraph n) (b : Fin n → Nat) (F : Fin D.m → Bool)
    (hin : (List.finRange n).all (fun v => decide (dIn D F v ≤ b v)) = true)
    (hsp : (List.finRange (2 ^ n)).all (fun S =>
      !nonemptyMask S || decide (inducedCount D F (memMask S) + 1 ≤ capSum b (memMask S))) = true) :
    IsBBranching D b F :=
  ⟨isInIndep_of_bool D b F hin, isSparsityIndep_of_bool D b F hsp⟩

private theorem algBB_step_none {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    (h : findTightStrongComponent D b (greedyArcs D b w) = none) :
    algBB D b w =
      { F := greedyArcs D b w, pv := greedyAlpha D b w,
        pS := fun _ => 0, q := fun a => max 0 (w a - greedyAlpha D b w (D.dst a)) } := by
  rw [algBB.eq_1, h]

private theorem algBB_step_some {n : Nat} (D : Digraph n) (b : Fin n → Nat) (w : Fin D.m → Int)
    {X : Mask n} {r : Fin n} {aX : Fin D.m}
    (h1 : findTightStrongComponent D b (greedyArcs D b w) = some X)
    (h2 : firstVertInMask X = some r) (h3 : findMinCompArc D w (greedyArcs D b w) X = some aX)
    (hlt : (contractDigraph D w (greedyAlpha D b w) (w aX) X r).m < D.m) :
    algBB D b w =
      let res' := algBB (contractDigraph D w (greedyAlpha D b w) (w aX) X r)
        (contractCap b X) (contractWeight D w (greedyAlpha D b w) (w aX) X r)
      let (pv, pS, q) := liftDual D b w X r aX res'
      { F := expandBranching D b w X r aX res'.F, pv := pv, pS := pS, q := q } := by
  rw [algBB.eq_1, h1]; dsimp only; rw [h2, h3]; dsimp only
  split
  · rfl
  · rename_i hneg; exact False.elim (hneg hlt)

/-! ## Section 2: Concrete Repairs & Counterexample Witnesses -/

/-- Witness `[KKT18-E1]`: 3-vertex loopless digraph with weighted arcs `(0,1,10), (1,0,2), (2,1,3)`. -/
abbrev e1Digraph : Digraph 3 := { m := 3, src := vec3 0 1 2, dst := vec3 1 0 1 }
/-- Unit capacities `b = (1,1,1)` for `[KKT18-E1]` and `[KKT18-E2]`. -/
abbrev capUnit3 : Fin 3 → Nat := vec3 1 1 1
/-- Arc weights `(10, 2, 3)` for `[KKT18-E1]`. -/
abbrev e1Weight : Fin 3 → Int := vec3 10 2 3
/-- Strong component mask `X = {0, 1}` in `e1Digraph` and `e2Digraph`. -/
abbrev mask01Of3 : Mask 3 := ofPred (fun v : Fin 3 => decide (v.val < 2))

private theorem e1_algBB_eq :
    algBB e1Digraph capUnit3 e1Weight =
      let a := greedyAlpha e1Digraph capUnit3 e1Weight
      let D1 := contractDigraph e1Digraph e1Weight a (e1Weight 1) mask01Of3 0
      let b1 := contractCap capUnit3 mask01Of3; let w1 := contractWeight e1Digraph e1Weight a (e1Weight 1) mask01Of3 0
      let res1 : AlgBBResult D1 :=
        { F := greedyArcs D1 b1 w1, pv := greedyAlpha D1 b1 w1, pS := fun _ => 0,
          q := fun e => max 0 (w1 e - greedyAlpha D1 b1 w1 (D1.dst e)) }
      let (pv, pS, q) := liftDual e1Digraph capUnit3 e1Weight mask01Of3 0 1 res1
      { F := expandBranching e1Digraph capUnit3 e1Weight mask01Of3 0 1 res1.F, pv := pv, pS := pS, q := q } := by
  rw [algBB_step_some e1Digraph capUnit3 e1Weight (X := mask01Of3) (r := 0) (aX := 1)
    (by decide) (by decide) (by decide) (by decide), algBB_step_none _ _ _ (by decide)]

/-- `[KKT18-E1]` separation: contracting `X = {0, 1}` with `theta = 2` assigns arc `(2, 1)` raw
reduced weight `-5 < 0`, while `algBB` filters it out and achieves exact optimum `10 = 10`. -/
theorem kkt18_e1_witness :
    reducedWeight e1Digraph e1Weight (greedyAlpha e1Digraph capUnit3 e1Weight) 2 mask01Of3 2 = -5 ∧
    let res := algBB e1Digraph capUnit3 e1Weight
    IsBBranching e1Digraph capUnit3 res.F ∧
    intPrimalObj e1Digraph e1Weight res.F = 10 ∧ intDualObj e1Digraph capUnit3 res.pv res.pS res.q = 10 ∧
    (∀ v, 0 ≤ res.pv v) ∧ (∀ S, 0 ≤ res.pS S) ∧ (∀ a, 0 ≤ res.q a) := by
  have hs := algBB_correct e1Digraph (posCap_of_bool capUnit3 (by decide)) e1Weight
  refine ⟨by decide, hs.is_bb, ?_, ?_, hs.pv_nonneg, hs.pS_nonneg, hs.q_nonneg⟩ <;> (rw [e1_algBB_eq]; decide)

/-- Witness `[KKT18-E2]`: 3-vertex loopless digraph with arcs `(0,1,2), (1,0,1), (2,1,2), (1,2,5)`. -/
abbrev e2Digraph : Digraph 3 := { m := 4, src := vec4 0 1 2 1, dst := vec4 1 0 1 2 }
/-- Arc weights `(2, 1, 2, 5)` for `[KKT18-E2]`. -/
abbrev e2Weight : Fin 4 → Int := vec4 2 1 2 5

private theorem e2_algBB_eq :
    algBB e2Digraph capUnit3 e2Weight =
      let a := greedyAlpha e2Digraph capUnit3 e2Weight
      let D1 := contractDigraph e2Digraph e2Weight a (e2Weight 1) mask01Of3 0
      let b1 := contractCap capUnit3 mask01Of3; let w1 := contractWeight e2Digraph e2Weight a (e2Weight 1) mask01Of3 0
      let X2 : Mask 3 := ofPred (fun v : Fin 3 => decide (v.val = 0 ∨ v.val = 2)); let aX2 : Fin D1.m := ⟨0, by decide⟩
      let D2 := contractDigraph D1 w1 (greedyAlpha D1 b1 w1) (w1 aX2) X2 0
      let b2 := contractCap b1 X2; let w2 := contractWeight D1 w1 (greedyAlpha D1 b1 w1) (w1 aX2) X2 0
      let res2 : AlgBBResult D2 :=
        { F := greedyArcs D2 b2 w2, pv := greedyAlpha D2 b2 w2, pS := fun _ => 0,
          q := fun e => max 0 (w2 e - greedyAlpha D2 b2 w2 (D2.dst e)) }
      let (pv1, pS1, q1) := liftDual D1 b1 w1 X2 0 aX2 res2
      let res1 : AlgBBResult D1 := { F := expandBranching D1 b1 w1 X2 0 aX2 res2.F, pv := pv1, pS := pS1, q := q1 }
      let (pv, pS, q) := liftDual e2Digraph capUnit3 e2Weight mask01Of3 0 1 res1
      { F := expandBranching e2Digraph capUnit3 e2Weight mask01Of3 0 1 res1.F, pv := pv, pS := pS, q := q } := by
  let a := greedyAlpha e2Digraph capUnit3 e2Weight
  let D1 := contractDigraph e2Digraph e2Weight a (e2Weight 1) mask01Of3 0
  let b1 := contractCap capUnit3 mask01Of3; let w1 := contractWeight e2Digraph e2Weight a (e2Weight 1) mask01Of3 0
  let X2 : Mask 3 := ofPred (fun v : Fin 3 => decide (v.val = 0 ∨ v.val = 2)); let aX2 : Fin D1.m := ⟨0, by decide⟩
  rw [algBB_step_some e2Digraph capUnit3 e2Weight (X := mask01Of3) (r := 0) (aX := 1)
    (by decide) (by decide) (by decide) (by decide)]
  rw [algBB_step_some D1 b1 w1 (X := X2) (r := 0) (aX := aX2) (by decide) (by decide) (by decide) (by decide)]
  rw [algBB_step_none _ _ _ (by decide)]

/-- `[KKT18-E2]` separation: nested contraction with `theta_1 = 1, theta_2 = 1` drives naive
forward-pass subtraction `alpha(0) - theta_1 - theta_2 = -1 < 0`, while `algBB` produces a
nonnegative integral dual with exact optimum `7 = 7`. -/
theorem kkt18_e2_witness :
    greedyAlpha e2Digraph capUnit3 e2Weight 0 = 1 ∧ greedyAlpha e2Digraph capUnit3 e2Weight 0 - 1 - 1 = -1 ∧
    let res := algBB e2Digraph capUnit3 e2Weight
    IsBBranching e2Digraph capUnit3 res.F ∧
    intPrimalObj e2Digraph e2Weight res.F = 7 ∧ intDualObj e2Digraph capUnit3 res.pv res.pS res.q = 7 ∧
    (∀ v, 0 ≤ res.pv v) ∧ (∀ S, 0 ≤ res.pS S) ∧ (∀ a, 0 ≤ res.q a) := by
  have hs := algBB_correct e2Digraph (posCap_of_bool capUnit3 (by decide)) e2Weight
  refine ⟨by decide, by decide, hs.is_bb, ?_, ?_, hs.pv_nonneg, hs.pS_nonneg, hs.q_nonneg⟩
  all_goals rw [e2_algBB_eq]; decide

/-- `[KKT18-E3]` disjoint-set Lemma 9 refutation: with `b = (1,1)`, `b_0 = (1,0)`, `b_1 = (0,1)`,
disjoint singletons `X = {0}` and `Y = {1}` satisfy `g(X) + g(Y) = 2 > 0 = g(X U Y) + g(emptyset)`. -/
theorem kkt18_e3_disjoint_supermod_fail :
    let b : Fin 2 → Nat := vec2 1 1; let bs : Fin 2 → Fin 2 → Nat := vec2 (vec2 1 0) (vec2 0 1)
    let X : Fin 2 → Bool := fun v => decide (v.val = 0); let Y : Fin 2 → Bool := fun v => decide (v.val = 1)
    satDemandCount b bs X + satDemandCount b bs Y = 2 ∧
    satDemandCount b bs (fun v => X v || Y v) + satDemandCount b bs (fun v => X v && Y v) = 0 :=
  ⟨by decide, by decide⟩

/-- Digraph for `[W176-P2-F3-1]`: parallel pair `(0,1), (0,1)` plus reverse arc `(1,0)`. -/
abbrev f31Digraph : Digraph 2 := { m := 3, src := vec3 0 0 1, dst := vec3 1 1 0 }

private theorem f31_all_true (B : Fin 3 → Bool) (h0 : dIn f31Digraph B 0 = 1)
    (h1 : dIn f31Digraph B 1 = 2) : ∀ a : Fin 3, B a = true := by
  have hv : ∀ b0 b1 b2 : Bool, dIn f31Digraph (vec3 b0 b1 b2) 0 = 1 →
      dIn f31Digraph (vec3 b0 b1 b2) 1 = 2 → b0 = true ∧ b1 = true ∧ b2 = true := by decide
  have hx : ∀ x : Fin 3, B x = vec3 (B 0) (B 1) (B 2) x := fun ⟨i, hi⟩ =>
    match i with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => False.elim (by omega)
  rw [funext hx] at h0 h1; obtain ⟨hb0, hb1, hb2⟩ := hv (B 0) (B 1) (B 2) h0 h1
  exact fun ⟨i, hi⟩ => match i with | 0 => hb0 | 1 => hb1 | 2 => hb2 | _ + 3 => False.elim (by omega)

/-- `[W176-P2-F3-1]` Theorem 8 repair witness: with `b = (2,2)` and `b' = (1,2)`, the full arc set
is a valid `b`-branching with indegree `b'`, yet violates `b'`-sparsity (`3 > 2`) so NO `b'`-branching
has indegree `b'`. -/
theorem f31_thm8_b_vs_bprime_witness :
    let b : Fin 2 → Nat := vec2 2 2; let b' : Fin 2 → Nat := vec2 1 2
    IsBBranching f31Digraph b (fun _ => true) ∧ (∀ v, dIn f31Digraph (fun _ => true) v = b' v) ∧
    ¬ IsBBranching f31Digraph b' (fun _ => true) ∧
    ¬ ∃ B : Fin 3 → Bool, IsBBranching f31Digraph b' B ∧ ∀ v, dIn f31Digraph B v = b' v := by
  refine ⟨isBBranching_of_bool _ _ _ (by decide) (by decide), by decide, ?_, ?_⟩
  · intro h; exact absurd (h.2 (fun _ => true) ⟨0, rfl⟩) (by decide)
  · rintro ⟨B, hB, hdeg⟩; have hall := f31_all_true B (hdeg 0) (hdeg 1)
    have hsp := hB.2 (fun _ => true) ⟨0, rfl⟩; unfold inducedCount at hsp
    rw [natListSum_congr (g := fun _ => 1) fun a _ => by simp [hall a]] at hsp
    exact absurd hsp (by decide)

/-- Digraph for `[W176-P2-F3-2]`: bidirectional 2-cycle `{(0,1), (1,0)}`. -/
abbrev f32Digraph : Digraph 2 := { m := 2, src := vec2 0 1, dst := vec2 1 0 }
/-- Duplicated multigraph `Dx` for `[W176-P2-F3-2]`. -/
abbrev f32Dx : Digraph 2 := { m := 4, src := vec4 0 0 1 1, dst := vec4 1 1 0 0 }
/-- Raw partition `B_1 = {(0,1),(0,1),(1,0)}, B_2 = {(1,0)}` of `f32Dx` with multiplicity `2 > 1`. -/
abbrev f32Braw : Fin 2 → Fin 4 → Bool := vec2 (vec4 true true true false) (vec4 false false false true)

/-- `[W176-P2-F3-2]` Corollary 15 IDP repair witness: for `A = {(0,1),(1,0)}`, `b = (2,2)`, `k = 2`,
`x = (2,2) in 2 P_b`, `f32Dx` permits a raw `Cor 14` partition `f32Braw` of multiplicity `2 > 1`,
whereas `Cor 15` gives the simple decomposition `B_0 = B_1 = {(0,1),(1,0)}`. -/
theorem f32_cor15_multiplicity_vs_simple_witness :
    let b : Fin 2 → Nat := vec2 2 2; let x : Fin 2 → Nat := vec2 2 2
    let Brep : Fin 2 → Fin 2 → Bool := fun _ _ => true
    (∀ v, multInDeg f32Digraph x v ≤ 2 * b v) ∧
    (∀ X : Fin 2 → Bool, (∃ v, X v = true) → multIndCount f32Digraph x X + 2 ≤ 2 * capSum b X) ∧
    (∀ a, x a ≤ 2) ∧ (∀ i : Fin 2, IsBBranching f32Dx b (f32Braw i)) ∧
    (∀ a : Fin 4, ∃ i : Fin 2, f32Braw i a = true) ∧
    natListSum (List.finRange 4) (fun e => if f32Braw 0 e && (vec4 0 0 1 1 e == 0) then 1 else 0) = 2 ∧
    (∀ i : Fin 2, IsBBranching f32Digraph b (Brep i)) ∧
    (∀ a : Fin 2, natListSum (List.finRange 2) (fun i => if Brep i a then 1 else 0) = x a) := by
  have hraw0 := isBBranching_of_bool f32Dx (vec2 2 2) (f32Braw 0) (by decide) (by decide)
  have hraw1 := isBBranching_of_bool f32Dx (vec2 2 2) (f32Braw 1) (by decide) (by decide)
  have hrep0 := isBBranching_of_bool f32Digraph (vec2 2 2) (fun _ => true) (by decide) (by decide)
  refine ⟨by decide, forall_nonempty_fin_bool _ _ (fun _ => decide_eq_true_eq.mp) (by decide), by decide,
    fun ⟨i, hi⟩ => match i with | 0 => hraw0 | 1 => hraw1 | _ + 2 => False.elim (by omega),
    by decide, by decide, fun _ => hrep0, by decide⟩

/-! ## Section 3: Necessity Controls (`NC-BI`, `NC-K2`, `NC-B0`) -/

private theorem no_strong_comp_of_no_enter_zero {D : Digraph 2} {F : Fin D.m → Bool}
    (hcut : cutIn D F (fun v => decide (v.val = 0)) = 0)
    (honly : ∀ a, F a = true → D.src a = 0 ∧ D.dst a = 1) {X : Fin 2 → Bool}
    (hsc : IsStrongComponent D F X) : inducedCount D F X = 0 := by
  by_cases h01 : X 0 = true ∧ X 1 = true
  · exfalso; have hreach := hsc.2.1 1 0 h01.2 h01.1
    cases reach_back_closed_of_cutIn_zero hcut hreach (by decide : decide ((0 : Fin 2).val = 0) = true)
  · exact natListSum_eq_zero_of_forall fun a _ => by
      cases hFa : F a with
      | false => simp
      | true => obtain ⟨hs, hd⟩ := honly a hFa; cases hX0 : X 0 <;> cases hX1 : X 1 <;> simp_all

/-- Necessity control `NC-BI`: with `b_in = (2,2)` and `b_sp = (1,1)`, `F = {(0,1),(0,1)}` belongs
to `I_in(b_in) \ I_sp(b_sp)`, yet NO strong component is tight for `b_sp`. -/
theorem nc_bi_split_bounds_witness :
    let D : Digraph 2 := { m := 2, src := vec2 0 0, dst := vec2 1 1 }
    let bin : Fin 2 → Nat := vec2 2 2; let bsp : Fin 2 → Nat := vec2 1 1; let F : Fin 2 → Bool := fun _ => true
    IsInIndep D bin F ∧ ¬ IsSparsityIndep D bsp F ∧
    ∀ X : Fin 2 → Bool, IsStrongComponent D F X → inducedCount D F X ≠ capSum bsp X := by
  refine ⟨isInIndep_of_bool _ _ _ (by decide), fun h => absurd (h (fun _ => true) ⟨0, rfl⟩) (by decide), ?_⟩
  intro X hsc heq
  have hz := no_strong_comp_of_no_enter_zero (by decide) (fun ⟨i, hi⟩ _ =>
    match i with | 0 => ⟨rfl, rfl⟩ | 1 => ⟨rfl, rfl⟩ | _ + 2 => False.elim (by dsimp only at hi; omega)) hsc
  obtain ⟨_, hv⟩ := hsc.1; have hpos := capSum_pos_of_nonempty (posCap_of_bool (vec2 1 1) (by decide)) hv; omega

/-- Necessity control `NC-K2`: with `b = (1,1)`, `F = {(0,1)}` violates `k = 2`-sparsity yet every
strong component has `|F[X]| = 0`. -/
theorem nc_k2_sparsity_witness :
    let D : Digraph 2 := { m := 1, src := fun _ => 0, dst := fun _ => 1 }
    let b : Fin 2 → Nat := vec2 1 1; let F : Fin 1 → Bool := fun _ => true
    IsInIndep D b F ∧ ¬ (∀ X : Fin 2 → Bool, (∃ v, X v = true) → inducedCount D F X + 2 ≤ capSum b X) ∧
    ∀ X : Fin 2 → Bool, IsStrongComponent D F X → inducedCount D F X = 0 :=
  ⟨isInIndep_of_bool _ _ _ (by decide), fun h => absurd (h (fun _ => true) ⟨0, rfl⟩) (by decide),
    fun _ hsc => no_strong_comp_of_no_enter_zero (by decide) (fun _ _ => ⟨rfl, rfl⟩) hsc⟩

/-- Necessity control `NC-B0`: on `V = {0}` with `b(0) = 0`, NO arc set satisfies `b`-sparsity. -/
theorem nc_b0_zero_cap_empty (D : Digraph 1) (F : Fin D.m → Bool) : ¬ IsSparsityIndep D (fun _ => 0) F := by
  intro h; have := h (fun _ => true) ⟨0, rfl⟩
  have h0 : capSum (fun _ : Fin 1 => 0) (fun _ => true) = 0 := by decide
  omega

/-! ## Section 4: Unified Theorem Suites and Master Packaging -/

/-- Unified suite for Section 2 sparsity, Lemma 6 characterization, and LP weak duality. -/
structure SparsityAndLemma6Suite : Prop where
  -- Constructive Lemma 6 strong-component sparsity circuit characterization.
  lemma6_circuit : ∀ {n : Nat} {D : Digraph n} {b : Fin n → Nat}, PosCap n b →
    ∀ {F : Fin D.m → Bool}, IsInIndep D b F → ∀ {X : Fin n → Bool},
      IsStrongComponent D F X → inducedCount D F X = capSum b X →
      cutIn D F X = 0 ∧ (∀ v : Fin n, X v = true → dIn D F v = b v) ∧
      (∀ X' : Fin n → Bool, (∃ v, X' v = true) → (∀ v, X' v = true → X v = true) →
        (∃ v, X v = true ∧ X' v = false) → inducedCount D F X' + 1 ≤ capSum b X') ∧
      IsSparsityCircuit D b (inducedSub D F X)
  -- Biconditional characterization of `IsSparsityIndep` via tight strong components.
  lemma6_iff : ∀ {n : Nat} {D : Digraph n} {b : Fin n → Nat}, PosCap n b →
    ∀ {F : Fin D.m → Bool}, IsInIndep D b F →
      (¬ IsSparsityIndep D b F ↔ ∃ X : Fin n → Bool, IsStrongComponent D F X ∧ inducedCount D F X = capSum b X)
  -- Weak duality between `PrimalFeasible` and `DualFeasible`.
  weak_duality : ∀ {n : Nat} {D : Digraph n} {b : Fin n → Nat} {w x : Fin D.m → Rat}
    {pv : Fin n → Rat} {pS : Mask n → Rat} {q : Fin D.m → Rat},
    PrimalFeasible D b x → DualFeasible D w pv pS q → primalObj D w x ≤ dualObj D b pv pS q
  -- Zero-duality-gap optimality certificate.
  zero_gap_opt : ∀ {n : Nat} {D : Digraph n} {b : Fin n → Nat} {w x : Fin D.m → Rat}
    {pv : Fin n → Rat} {pS : Mask n → Rat} {q : Fin D.m → Rat},
    PrimalFeasible D b x → DualFeasible D w pv pS q → primalObj D w x = dualObj D b pv pS q →
    (∀ x', PrimalFeasible D b x' → primalObj D w x' ≤ primalObj D w x) ∧
    (∀ pv' pS' q', DualFeasible D w pv' pS' q' → dualObj D b pv pS q ≤ dualObj D b pv' pS' q')

/-- Unified suite for Section 3 (`algBB`, backward-pass TDI dual lifting, and Theorem 7 LP integrality). -/
structure MultiPhaseGreedyAndTDISuite : Prop where
  -- Constructive correctness and integral strong duality of `algBB`.
  algBB_spec : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b →
    ∀ w : Fin D.m → Int, AlgBBSpec D b w (algBB D b w)
  -- Total Dual Integrality (`theorem7_tdi`): integer primal & dual achieve zero gap over `Rat`.
  tdi : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b → ∀ w : Fin D.m → Int,
    let res := algBB D b w; let wr := fun a => (w a : Rat)
    let pvr := fun v => (res.pv v : Rat); let pSr := fun S => (res.pS S : Rat); let qr := fun a => (res.q a : Rat)
    IsBBranching D b res.F ∧ PrimalFeasible D b (charVec res.F) ∧ DualFeasible D wr pvr pSr qr ∧
    primalObj D wr (charVec res.F) = dualObj D b pvr pSr qr ∧
    (∀ x, PrimalFeasible D b x → primalObj D wr x ≤ primalObj D wr (charVec res.F)) ∧
    (∀ pv' pS' q', DualFeasible D wr pv' pS' q' → dualObj D b pvr pSr qr ≤ dualObj D b pv' pS' q')
  -- Rational linear objective maximization over `P_b` is attained at a `b`-branching.
  rat_max : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b → ∀ w : Fin D.m → Rat,
    ∃ F : Fin D.m → Bool, IsBBranching D b F ∧
      ∀ x : Fin D.m → Rat, PrimalFeasible D b x → primalObj D w x ≤ primalObj D w (charVec F)
  -- Integer vectors in `P_b` are precisely `b`-branching characteristic vectors.
  integer_points : ∀ {n : Nat} (D : Digraph n) (b : Fin n → Nat) (z : Fin D.m → Int),
    PrimalFeasible D b (fun a => (z a : Rat)) ↔
      ∃ F : Fin D.m → Bool, IsBBranching D b F ∧ ∀ a : Fin D.m, (z a : Rat) = charVec F a
  -- Exposed vertices of `P_b` are `b`-branching characteristic vectors.
  exposed_vertex : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b →
    ∀ {x : Fin D.m → Rat}, PrimalFeasible D b x → ∀ w : Fin D.m → Rat,
    (∀ y : Fin D.m → Rat, PrimalFeasible D b y → y ≠ x → primalObj D w y < primalObj D w x) →
    ∃ F : Fin D.m → Bool, IsBBranching D b F ∧ x = charVec F

/-- Unified suite for Section 4 (Theorems 8 and 10, Corollary 14, Repaired Corollary 15 IDP, Theorem 7). -/
structure PackingCoveringAndIDPSuite : Prop where
  -- Theorem 10: disjoint `b`-branching packing with prescribed indegrees.
  thm10 : ∀ {n k : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b →
    ∀ (A : Fin D.m → Bool) (bs : Fin k → Fin n → Nat),
    (∃ B : Fin k → Fin D.m → Bool, (∀ i a, B i a = true → A a = true) ∧
      (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧
      (∀ i, IsBBranching D b (B i)) ∧ (∀ i v, dIn D (B i) v = bs i v)) ↔
    ((∀ i v, bs i v ≤ b v) ∧ (∀ v, natListSum (List.finRange k) (fun i => bs i v) ≤ dIn D A v) ∧
      (∀ X : Fin n → Bool, satDemandCount b bs X ≤ cutIn D A X))
  -- Theorem 8: `k = 1` specialization for a single `b`-branching with prescribed indegree `b'`.
  thm8 : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b →
    ∀ (A : Fin D.m → Bool) (b' : Fin n → Nat),
    (∃ B : Fin D.m → Bool, (∀ a, B a = true → A a = true) ∧ IsBBranching D b B ∧ ∀ v, dIn D B v = b' v) ↔
    ((∀ v, b' v ≤ b v) ∧ (∀ v, b' v ≤ dIn D A v) ∧
      (∀ X : Fin n → Bool, (∃ v, X v = true) → (∀ v, X v = true → b' v = b v) → 1 ≤ cutIn D A X))
  -- Corollary 14: equivalence of partitioning `A`, covering `A`, and `(45)-(46)`.
  cor14 : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b → ∀ (A : Fin D.m → Bool) {k : Nat}, 1 ≤ k →
    ((∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧
        (∀ i j a, i ≠ j → B i a = true → B j a = false) ∧ (∀ a, A a = true ↔ ∃ i, B i a = true)) ↔
      ((∀ v, dIn D A v ≤ k * b v) ∧
        (∀ X : Fin n → Bool, (∃ v, X v = true) → inducedCount D A X + k ≤ k * capSum b X))) ∧
    ((∃ B : Fin k → Fin D.m → Bool, (∀ i, IsBBranching D b (B i)) ∧ (∀ a, A a = true → ∃ i, B i a = true)) ↔
      ((∀ v, dIn D A v ≤ k * b v) ∧
        (∀ X : Fin n → Bool, (∃ v, X v = true) → inducedCount D A X + k ≤ k * capSum b X)))
  -- Repaired Corollary 15: integer decomposition property of `P_b`.
  cor15_idp : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b → ∀ {k : Nat}, 1 ≤ k →
    ∀ x : Fin D.m → Nat, (∀ v : Fin n, multInDeg D x v ≤ k * b v) →
    (∀ X : Fin n → Bool, (∃ v, X v = true) → multIndCount D x X + k ≤ k * capSum b X) → (∀ a : Fin D.m, x a ≤ k) →
    ∃ B : Fin k → Fin D.m → Bool, (∀ i : Fin k, IsBBranching D b (B i)) ∧
      (∀ a : Fin D.m, natListSum (List.finRange k) (fun i => if B i a then 1 else 0) = x a)
  -- Theorem 7: `PrimalFeasible D b x` iff `x` is a rational convex combination of `b`-branchings.
  thm7_convHull : ∀ {n : Nat} (D : Digraph n) {b : Fin n → Nat}, PosCap n b → ∀ x : Fin D.m → Rat,
    PrimalFeasible D b x ↔
      ∃ k : Nat, 1 ≤ k ∧ ∃ B : Fin k → Fin D.m → Bool, (∀ i : Fin k, IsBBranching D b (B i)) ∧
        (∀ a : Fin D.m, x a = ((k : Nat) : Rat)⁻¹ * ratListSum (List.finRange k) (fun i => charVec (B i) a))

/-- Unified suite bundling all concrete repair witnesses and necessity controls. -/
structure RepairsAndCounterexamplesSuite : Prop where
  -- `[KKT18-E1]` negative reduced weight filtering and exact optimum.
  e1_witness : reducedWeight e1Digraph e1Weight (greedyAlpha e1Digraph capUnit3 e1Weight) 2 mask01Of3 2 = -5 ∧
    let res := algBB e1Digraph capUnit3 e1Weight
    IsBBranching e1Digraph capUnit3 res.F ∧
    intPrimalObj e1Digraph e1Weight res.F = 10 ∧ intDualObj e1Digraph capUnit3 res.pv res.pS res.q = 10
  -- `[KKT18-E2]` naive forward-pass negative dual vs backward-pass `algBB` dual optimum.
  e2_witness : greedyAlpha e2Digraph capUnit3 e2Weight 0 - 1 - 1 = -1 ∧
    let res := algBB e2Digraph capUnit3 e2Weight
    IsBBranching e2Digraph capUnit3 res.F ∧
    intPrimalObj e2Digraph e2Weight res.F = 7 ∧ intDualObj e2Digraph capUnit3 res.pv res.pS res.q = 7 ∧
    (∀ v, 0 ≤ res.pv v) ∧ (∀ S, 0 ≤ res.pS S) ∧ (∀ a, 0 ≤ res.q a)
  -- `[KKT18-E3]` disjoint-set Lemma 9 supermodularity failure.
  e3_witness :
    let b : Fin 2 → Nat := vec2 1 1; let bs : Fin 2 → Fin 2 → Nat := vec2 (vec2 1 0) (vec2 0 1)
    let X : Fin 2 → Bool := fun v => decide (v.val = 0); let Y : Fin 2 → Bool := fun v => decide (v.val = 1)
    satDemandCount b bs X + satDemandCount b bs Y = 2 ∧
    satDemandCount b bs (fun v => X v || Y v) + satDemandCount b bs (fun v => X v && Y v) = 0
  -- `[W176-P2-F3-1]` Theorem 8 requires `b`-branching sparsity rather than `b'`.
  f31_witness :
    let b : Fin 2 → Nat := vec2 2 2; let b' : Fin 2 → Nat := vec2 1 2
    IsBBranching f31Digraph b (fun _ => true) ∧ ¬ IsBBranching f31Digraph b' (fun _ => true) ∧
    ¬ ∃ B : Fin 3 → Bool, IsBBranching f31Digraph b' B ∧ ∀ v, dIn f31Digraph B v = b' v
  -- `[W176-P2-F3-2]` raw `Cor 14` multiplicity vs simple `Cor 15` IDP decomposition.
  f32_witness :
    ∃ Brep : Fin 2 → Fin 2 → Bool, (∀ i : Fin 2, IsBBranching f32Digraph (vec2 2 2) (Brep i)) ∧
      (∀ a : Fin 2, natListSum (List.finRange 2) (fun i => if Brep i a then 1 else 0) = (vec2 2 2 : Fin 2 → Nat) a)
  -- `NC-BI` split-bound non-weakening witness.
  nc_bi : ∃ D : Digraph 2, ∃ F : Fin D.m → Bool,
    IsInIndep D (vec2 2 2) F ∧ ¬ IsSparsityIndep D (vec2 1 1) F ∧
    ∀ X : Fin 2 → Bool, IsStrongComponent D F X → inducedCount D F X ≠ capSum (vec2 1 1 : Fin 2 → Nat) X
  -- `NC-K2` `k = 2` sparsity non-reduction to strong components.
  nc_k2 : ∃ D : Digraph 2, ∃ F : Fin D.m → Bool, IsInIndep D (vec2 1 1) F ∧
    ¬ (∀ X : Fin 2 → Bool, (∃ v, X v = true) → inducedCount D F X + 2 ≤ capSum (vec2 1 1 : Fin 2 → Nat) X) ∧
    ∀ X : Fin 2 → Bool, IsStrongComponent D F X → inducedCount D F X = 0
  -- `NC-B0` zero-capacity impossibility.
  nc_b0 : ∀ (D : Digraph 1) (F : Fin D.m → Bool), ¬ IsSparsityIndep D (fun _ => 0) F

/-- Master suite unifying every main theorem and concrete separation in `KakimuraKT18`. -/
structure KakimuraKT18Master : Prop where
  -- Section 2 sparsity, Lemma 6, and weak duality.
  sparsity : SparsityAndLemma6Suite
  -- Section 3 `algBB` and Theorem 7 TDI/integrality.
  greedyTDI : MultiPhaseGreedyAndTDISuite
  -- Section 4 packing/covering, IDP, and polytope convex-hull equality.
  packingIDP : PackingCoveringAndIDPSuite
  -- Concrete repairs `[KKT18-E1..E3]`, `[W176-P2-F3-1..2]`, and necessity controls `NC-*`.
  repairs : RepairsAndCounterexamplesSuite

/-- Master verification certificate assembling `KakimuraKT18Master` with zero Mathlib dependencies. -/
theorem kakimuraKT18_master : KakimuraKT18Master where
  sparsity := ⟨fun hb _ hin _ hsc htight => lemma6_circuit_and_props hb hin hsc htight,
    fun hb _ hin => lemma6_inIndep_not_sp_iff hb hin,
    fun hp hd => bBranching_weak_duality hp hd, fun hp hd hgap => optimality_of_zero_gap hp hd hgap⟩
  greedyTDI := ⟨fun {_} D {_} hb w => algBB_correct D hb w, fun {_} D {_} hb w => theorem7_tdi D hb w,
    fun {_} D {_} hb w => theorem7_rat_max_attained_at_bBranching D hb w,
    fun {_} D b z => theorem7_integer_points_iff D b z,
    fun {_} D {_} hb {_} hx w huniq => theorem7_exposed_vertex_is_bBranching D hb hx w huniq⟩
  packingIDP := ⟨fun {_ _} D {_} hb A bs => theorem10_disjoint_bBranchings D hb A bs,
    fun {_} D {_} hb A b' => theorem8_prescribed_indegree D hb A b',
    fun {_} D {_} hb A {_} hk => corollary14_partition_and_covering D hb A hk,
    fun {_} D {_} hb {_} hk x h1 h2 h3 => corollary15_idp D hb hk x h1 h2 h3,
    fun {_} D {_} hb x => theorem7_polytope_eq_convHull D hb x⟩
  repairs := ⟨⟨kkt18_e1_witness.1, kkt18_e1_witness.2.1, kkt18_e1_witness.2.2.1, kkt18_e1_witness.2.2.2.1⟩,
    ⟨kkt18_e2_witness.2.1, kkt18_e2_witness.2.2.1, kkt18_e2_witness.2.2.2.1,
      kkt18_e2_witness.2.2.2.2.1, kkt18_e2_witness.2.2.2.2.2⟩,
    kkt18_e3_disjoint_supermod_fail,
    ⟨f31_thm8_b_vs_bprime_witness.1, f31_thm8_b_vs_bprime_witness.2.2.1, f31_thm8_b_vs_bprime_witness.2.2.2⟩,
    ⟨fun _ _ => true, f32_cor15_multiplicity_vs_simple_witness.2.2.2.2.2.2⟩,
    ⟨_, _, nc_bi_split_bounds_witness⟩, ⟨_, _, nc_k2_sparsity_witness⟩, nc_b0_zero_cap_empty⟩

end PNP.BBranchingPolytopeKakimuraKT18Atlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ThinPathsetDensityMeasureCore
import PNP.RossmanPathsetPotentialLBCore
import PNP.RossmanDistConnFormulaLowerBound
import PNP.Hastad14CommonDecisionTreeCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Unconditional Bounded-Depth De Morgan Formula Lower Bound for Distance-`k` Connectivity

This module completes the unconditional formalization of Benjamin Rossman's
*Formulas versus Circuits for Small Distance Connectivity* (*STOC 2014*, pp. 203–212,
`doi:10.1145/2591796.2591828`; *SIAM J. Comput.* 47(5):1986–2028, 2018,
`doi:10.1137/15m1027310`) and **directly discharges** the open bounded-depth formula lower bound
interface `PNP.RossmanDistConnFormulaLowerBound.RossmanBoundedDepthDistConnLB`:

1. **Sensitivity, Layered Embedding, and Formula Rebalancing (Section 1):**
   - Proves the elementary sensitivity lower bound `distConn_leafSize_ge_sub_two` (`n - 2 ≤ φ.leafSize`
     for `k ≥ 2`), which handles the small-`k` regime (`Nat.log 2 k < 128`).
   - Embeds the layered graph `P_{k, W}` injectively into `n`-vertex directed graphs
     (`embedVert`, `embedAssign`, `specializeLayered`) with exact equivalence
     `distConnFn_embedAssign`.
   - Rebalances any `DMFormula` into a binary formula of depth `≤ φ.acDepth none * Nat.clog 2 φ.leafSize`
     preserving semantics, leaf count, and alternating depth (`dmRebalance`, `dmRebalance_spec`,
     `dmRebalance_acDepth_le`).

2. **Gate Pathsets and Top-Down Pathset Complexity Lemma (Section 2):**
   - Defines Rossman's live-variable gate pathsets `gatePathset Γ f G` (`A^Γ_{f, G}`), verifies
     leaf and gate inclusions (`chiStar_leaf_sum_le`, `gatePathset_binary_subset`, Rossman
     Claims 6.3–6.4), and proves the Top-Down Lemma (`top_down_chiStar_le`, Rossman Lemma 6.7).

3. **Deterministic Output Pathset Inclusion (Section 3):**
   - Proves `mem_gatePathset_of_gammaIndep` (the deterministic core of Rossman Claim 6.5): every
     `Γ`-independent `s-t` path belongs to `gatePathset Γ f (PatternGraph.full k)`, connecting
     to `gammaIndep_density_ge` and `bad_gamma_prob_le` from `PNP.ThinPathsetDensityMeasureCore`.

4. **Biased Restriction Decomposition and Iterated Switching (Section 4):**
   - Defines Rossman's biased restriction distribution `R(p, q)` (`coordBiased`, `biasedRestrWeight`,
     `biasedRestrProb`) and proves exact pair pushforward (`biasedRestr_pair_sum`) and exact
     composition with Håstad's symmetric restrictions (`biasedRestr_comp_sum`) over `ℚ`.
   - Connects `DMFormula` (via `collectCluster`) directly to Håstad's Switching Lemma
     (`PNP.Hastad14CommonDecisionTreeCore.hastad14_single_switching_lemma`), proving Rossman
     Lemma 7.3/7.4 (`dm_iterated_switching`).

5. **Smallness Lemma and Unconditional Discharge of `RossmanBoundedDepthDistConnLB` (Section 5):**
   - Combines `critical_chebyshev_conc` and `dm_iterated_switching` to prove Rossman Lemma 7.5
     (`pre_main_rest_prob_le`) and Lemma 6.6 (`main_rest_smallness_prob_le`) via
     minimal-critical-restriction descent.
   - Extracts a good layered graph `Γ` simultaneously satisfying smallness for all subformulas and
     output density `≥ (1 / 2) * W ^ (-2)`, combines `top_down_chiStar_le` with `chiStar_full_lb`,
     and proves `rossman_bounded_depth_distConn_lb_explicit` (`c = 256`, `e = 6`, `n₀ = 16`),
     `rossman_bounded_depth_distConn_lb : RossmanBoundedDepthDistConnLB`, and
     `rossman_bounded_depth_superpoly_unconditional`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedDepthDistConnFormulaLB

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.ThinPathsetDensityMeasureCore
open PNP.RossmanPathsetPotentialLBCore
open PNP.RossmanDistConnCircuitCore (distLe distConnFn distLe_mono_steps distLe_succ_iff)
open PNP.RossmanDistConnFormulaLowerBound
  (DMFormula RossmanBoundedDepthDistConnLB rossmanBoundedDepth_superpoly)
open PNP.STConnMonotoneKWGameCore
  (stEdgeIdx stEdgeSrc stEdgeDst stEdgeSrc_stEdgeIdx stEdgeDst_stEdgeIdx stEdgeIdx_inj)
open PNP.Hastad14CommonDecisionTreeCore
  (Lit Term DNF Restr applyRestr compRestr applyRestr_compRestr compRestr_assoc
    restrWeight restrWeight_eq_prod sum_restrWeight restrWeight_nonneg
    restrProb restrProb_nonneg restrProb_mono restrProb_union_le
    DT dtToDNF dtToDNF_eval dtToDNF_width canonDT canonDT_eval
    hastad14_single_switching_lemma)

-- Align `DecidableEq (PathTuple k W)` with `ThinPathsetDensityMeasureCore`.
private local instance (priority := high) instDecEqPathTuple {k W : Nat} :
    DecidableEq (Fin (k + 1) → Fin W) :=
  Fintype.decidablePiFintype

/-! ## Section 1: Sensitivity, Layered Embedding, and Formula Rebalancing -/

/-- Set of variable indices occurring in leaves of a De Morgan formula. -/
def dmVars {m : Nat} : DMFormula m → Finset (Fin m)
  | .const _ => ∅
  | .lit v _ => {v}
  | .and l r => dmVars l ∪ dmVars r
  | .or l r => dmVars l ∪ dmVars r

/-- Number of distinct variables in `φ` is at most `φ.leafSize`. -/
theorem card_dmVars_le_leafSize {m : Nat} (φ : DMFormula m) :
    (dmVars φ).card ≤ φ.leafSize := by
  induction φ with
  | const _ => simp [dmVars, DMFormula.leafSize]
  | «lit» _ _ => simp [dmVars, DMFormula.leafSize]
  | and l r ihl ihr =>
      simp only [dmVars, DMFormula.leafSize]
      exact Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add ihl ihr)
  | or l r ihl ihr =>
      simp only [dmVars, DMFormula.leafSize]
      exact Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add ihl ihr)

/-- A De Morgan formula depends only on assignments to `dmVars φ`. -/
theorem eval_eq_of_eq_on_dmVars {m : Nat} (φ : DMFormula m)
    {z₁ z₂ : Assignment m} (h : ∀ v ∈ dmVars φ, z₁ v = z₂ v) :
    φ.eval z₁ = φ.eval z₂ := by
  induction φ with
  | const _ => rfl
  | «lit» v pos =>
      have hv := h v (by simp [dmVars])
      simp [DMFormula.eval, hv]
  | and l r ihl ihr =>
      simp only [DMFormula.eval]
      rw [ihl (fun v hv => h v (Finset.mem_union_left _ hv)),
        ihr (fun v hv => h v (Finset.mem_union_right _ hv))]
  | or l r ihl ihr =>
      simp only [DMFormula.eval]
      rw [ihl (fun v hv => h v (Finset.mem_union_left _ hv)),
        ihr (fun v hv => h v (Finset.mem_union_right _ hv))]

/-- `distLe z s u v` is `false` when `u ≠ v` and `u` has no outgoing edge in `z`. -/
private theorem distLe_eq_false_of_no_outEdge {n : Nat} (z : Assignment (n * n))
    (u : Fin n) (hno : ∀ w : Fin n, z (stEdgeIdx n u w) = false) :
    ∀ (s : Nat) (v : Fin n), u ≠ v → distLe z s u v = false
  | 0, v, hne => by simp [distLe, hne]
  | s + 1, v, hne => by
      cases h : distLe z (s + 1) u v with
      | false => rfl
      | true =>
          rcases (distLe_succ_iff z s u v).mp h with h1 | ⟨w, hw, hedge⟩
          · rw [distLe_eq_false_of_no_outEdge z u hno s v hne] at h1; cases h1
          · by_cases huw : u = w
            · subst huw; rw [hno v] at hedge; cases hedge
            · rw [distLe_eq_false_of_no_outEdge z u hno s w huw] at hw; cases hw

/-- Elementary sensitivity lower bound: every De Morgan formula computing `distConnFn n hn k`
for `3 ≤ n` and `2 ≤ k` has at least `n - 2` leaves. -/
theorem distConn_leafSize_ge_sub_two {n : Nat} (hn : 2 ≤ n) (hn3 : 3 ≤ n)
    {k : Nat} (hk : 2 ≤ k) (φ : DMFormula (n * n))
    (hcomp : ∀ z, φ.eval z = distConnFn n hn k z) :
    n - 2 ≤ φ.leafSize := by
  have hpos : 0 < n := by omega
  let sV : Fin n := ⟨0, by omega⟩
  let tV : Fin n := ⟨n - 1, by omega⟩
  let f : Fin (n - 2) → Fin (n * n) := fun i =>
    stEdgeIdx n sV ⟨i.val + 1, by omega⟩
  have hsub : Finset.univ.image f ⊆ dmVars φ := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    let mid : Fin n := ⟨i.val + 1, by omega⟩
    let e1 := stEdgeIdx n sV mid
    let e2 := stEdgeIdx n mid tV
    let z₁ : Assignment (n * n) := fun x => decide (x = e1 ∨ x = e2)
    let z₂ : Assignment (n * n) := fun x => decide (x = e2)
    have h1_true : distConnFn n hn k z₁ = true := by
      have h1 : distLe z₁ 1 sV mid = true :=
        (distLe_succ_iff z₁ 0 sV mid).mpr (Or.inr ⟨sV, by simp [distLe], by simp [z₁, e1]⟩)
      have h2 : distLe z₁ 2 sV tV = true :=
        (distLe_succ_iff z₁ 1 sV tV).mpr (Or.inr ⟨mid, h1, by simp [z₁, e2]⟩)
      exact distLe_mono_steps z₁ hk sV tV h2
    have h2_false : distConnFn n hn k z₂ = false := by
      apply distLe_eq_false_of_no_outEdge z₂ sV _ k tV
        (by intro h; have := congrArg Fin.val h; simp [sV, tV] at this; omega)
      intro w
      simp only [z₂, e2, decide_eq_false_iff_not]
      intro hEq
      have hsm : sV = mid :=
        (stEdgeSrc_stEdgeIdx hpos sV w).symm.trans (hEq ▸ stEdgeSrc_stEdgeIdx hpos mid tV)
      have := congrArg Fin.val hsm; simp [sV, mid] at this
    by_contra hnot
    have heq := eval_eq_of_eq_on_dmVars φ (z₁ := z₁) (z₂ := z₂) fun v hv => by
      have hvne : v ≠ e1 := fun hEq => hnot (by simpa [e1, hEq] using hv)
      simp [z₁, z₂, hvne]
    rw [hcomp z₁, hcomp z₂, h1_true, h2_false] at heq
    cases heq
  have hinj : Function.Injective f := fun i j hEq => by
    have hdst := congrArg (stEdgeDst hpos) hEq
    simp only [f, stEdgeDst_stEdgeIdx hpos] at hdst
    have := congrArg Fin.val hdst; simp at this; exact Fin.ext (by omega)
  calc n - 2 = (Finset.univ : Finset (Fin (n - 2))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (dmVars φ).card := Finset.card_le_card hsub
    _ ≤ φ.leafSize := card_dmVars_le_leafSize φ

/-- Embedding of layered vertices `(l, v) ∈ Fin (k + 1) × Fin W` into `Fin n`
when `(k + 1) * W + 1 ≤ n`, mapping `(0, 0) ↦ 0` (`s`) and `(k, 0) ↦ n - 1` (`t`). -/
def embedVert {k W n : Nat} (hkn : (k + 1) * W + 1 ≤ n)
    (l : Fin (k + 1)) (v : Fin W) : Fin n :=
  if l = Fin.last k ∧ v.val = 0 then ⟨n - 1, by omega⟩
  else ⟨l.val * W + v.val, by
    have hlt : l.val * W + v.val < (k + 1) * W := by
      calc l.val * W + v.val < (l.val + 1) * W := by nlinarith [v.isLt]
        _ ≤ (k + 1) * W := Nat.mul_le_mul_right W l.isLt
    omega⟩

/-- `(0, 0)` embeds to vertex `0`. -/
theorem embedVert_source {k W n : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    (hkn : (k + 1) * W + 1 ≤ n) :
    embedVert hkn ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  have hk0 : 0 ≠ k := by omega
  simp [embedVert, Fin.ext_iff, hk0]

/-- `(Fin.last k, 0)` embeds to vertex `n - 1`. -/
theorem embedVert_sink {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n) :
    embedVert hkn (Fin.last k) ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
  simp [embedVert]

/-- `embedVert` is injective on `Fin (k + 1) × Fin W`. -/
theorem embedVert_inj {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    {l₁ l₂ : Fin (k + 1)} {v₁ v₂ : Fin W}
    (h : embedVert hkn l₁ v₁ = embedVert hkn l₂ v₂) : l₁ = l₂ ∧ v₁ = v₂ := by
  unfold embedVert at h
  have hlt1 : l₁.val * W + v₁.val < n - 1 := by
    have : l₁.val * W + v₁.val < (k + 1) * W := by
      calc l₁.val * W + v₁.val < (l₁.val + 1) * W := by nlinarith [v₁.isLt]
        _ ≤ (k + 1) * W := Nat.mul_le_mul_right W l₁.isLt
    omega
  have hlt2 : l₂.val * W + v₂.val < n - 1 := by
    have : l₂.val * W + v₂.val < (k + 1) * W := by
      calc l₂.val * W + v₂.val < (l₂.val + 1) * W := by nlinarith [v₂.isLt]
        _ ≤ (k + 1) * W := Nat.mul_le_mul_right W l₂.isLt
    omega
  split_ifs at h with h1 h2 h2
  · exact ⟨h1.1.trans h2.1.symm, Fin.ext (h1.2.trans h2.2.symm)⟩
  · have := congrArg Fin.val h; simp at this; omega
  · have := congrArg Fin.val h; simp at this; omega
  · have hv := congrArg Fin.val h
    simp only [Fin.val_mk] at hv
    have hWpos : 0 < W := by omega
    have hl : l₁.val = l₂.val := by
      have d1 : (l₁.val * W + v₁.val) / W = l₁.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt v₁.isLt, Nat.add_zero]
      have d2 : (l₂.val * W + v₂.val) / W = l₂.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt v₂.isLt, Nat.add_zero]
      rw [← d1, ← d2, hv]
    have hv' : v₁.val = v₂.val := by nlinarith
    exact ⟨Fin.ext hl, Fin.ext hv'⟩

/-- Invert `embedVert` on a vertex `u : Fin n`. -/
def invEmbedVert {k W n : Nat} (hW : 1 ≤ W) (_hkn : (k + 1) * W + 1 ≤ n)
    (u : Fin n) : Option (Fin (k + 1) × Fin W) :=
  if u.val = n - 1 then some (Fin.last k, ⟨0, by omega⟩)
  else if h : u.val < (k + 1) * W then
    let l := u.val / W
    let v := u.val % W
    if l = k ∧ v = 0 then none
    else some (⟨l, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h)⟩,
      ⟨v, Nat.mod_lt u.val (by omega)⟩)
  else none

/-- `invEmbedVert` succeeds with `(l, v)` iff `u = embedVert hkn l v`. -/
theorem invEmbedVert_eq_some_iff {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (u : Fin n) (l : Fin (k + 1)) (v : Fin W) :
    invEmbedVert hW hkn u = some (l, v) ↔ u = embedVert hkn l v := by
  have hWpos : 0 < W := by omega
  constructor
  · intro h
    unfold invEmbedVert at h
    by_cases h1 : u.val = n - 1
    · simp only [h1, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [embedVert_sink hW hkn]; exact Fin.ext h1
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : u.val < (k + 1) * W
      · simp only [h2, ↓reduceDIte] at h
        by_cases h3 : u.val / W = k ∧ u.val % W = 0
        · simp only [h3, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold embedVert
          have hne : ¬ ((⟨u.val / W, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h2)⟩ :
              Fin (k + 1)) = Fin.last k ∧
              (⟨u.val % W, Nat.mod_lt u.val hWpos⟩ : Fin W).val = 0) := by
            intro hc
            exact h3 ⟨congrArg Fin.val hc.1, hc.2⟩
          simp only [hne, ↓reduceIte]
          ext
          simp only [Fin.val_mk]
          have := Nat.div_add_mod u.val W
          nlinarith
      · simp only [h2, ↓reduceDIte] at h; cases h
  · intro hu
    subst hu
    by_cases h1 : l = Fin.last k ∧ v.val = 0
    · have hev : embedVert hkn l v = ⟨n - 1, by omega⟩ := by simp [embedVert, h1]
      rw [hev]; unfold invEmbedVert; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨h1.1.symm, Fin.ext h1.2.symm⟩
    · unfold embedVert invEmbedVert
      simp only [h1, ↓reduceIte]
      have hlt : l.val * W + v.val < (k + 1) * W := by
        calc l.val * W + v.val < (l.val + 1) * W := by nlinarith [v.isLt]
          _ ≤ (k + 1) * W := Nat.mul_le_mul_right W l.isLt
      have hne_end : ¬ ((⟨l.val * W + v.val, by omega⟩ : Fin n).val = n - 1) := by
        simp only [Fin.val_mk]; omega
      simp only [hne_end, ↓reduceIte, show (⟨l.val * W + v.val, by omega⟩ : Fin n).val < (k + 1) * W
        from by simpa using hlt, ↓reduceDIte, Fin.val_mk]
      have hdiv : (l.val * W + v.val) / W = l.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hmod : (l.val * W + v.val) % W = v.val := by
        rw [Nat.mul_comm _ W, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      have hnot3 : ¬ ((l.val * W + v.val) / W = k ∧ (l.val * W + v.val) % W = 0) := by
        rw [hdiv, hmod]
        intro hc
        exact h1 ⟨Fin.ext hc.1, hc.2⟩
      simp only [hnot3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- Map a general `n`-vertex edge variable `e : Fin (n * n)` to its layered edge index, if any. -/
def invEmbedEdge {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (e : Fin (n * n)) : Option (Fin (k * W * W)) :=
  let u := stEdgeSrc (by omega : 0 < n) e
  let v := stEdgeDst (by omega : 0 < n) e
  match invEmbedVert hW hkn u, invEmbedVert hW hkn v with
  | some (l₁, a), some (l₂, b) =>
      if h : l₁.val + 1 = l₂.val then
        some (edgeIdx ⟨l₁.val, by have := l₂.isLt; omega⟩ a b)
      else none
  | _, _ => none

/-- `invEmbedEdge` recovers `edgeIdx l a b` on embedded layered edges. -/
theorem invEmbedEdge_layered {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (l : Fin k) (a b : Fin W) :
    invEmbedEdge hW hkn (stEdgeIdx n (embedVert hkn l.castSucc a) (embedVert hkn l.succ b)) =
      some (edgeIdx l a b) := by
  have hpos : 0 < n := by omega
  dsimp only [invEmbedEdge]
  rw [stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos,
    (invEmbedVert_eq_some_iff hW hkn _ _ _).mpr rfl,
    (invEmbedVert_eq_some_iff hW hkn _ _ _).mpr rfl]
  simp only [Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]

/-- Embed a layered graph `Γ : Assignment (k * W * W)` into an `n`-vertex graph `Assignment (n * n)`. -/
def embedAssign {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (Γ : Assignment (k * W * W)) : Assignment (n * n) :=
  fun e => match invEmbedEdge hW hkn e with
    | some idx => Γ idx
    | none => false

/-- Specialize a De Morgan formula on `n * n` edges to layered graphs on `k * W * W` edges. -/
def specializeLayered {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n) :
    DMFormula (n * n) → DMFormula (k * W * W)
  | .const b => .const b
  | .lit e pos =>
      match invEmbedEdge hW hkn e with
      | some idx => .lit idx pos
      | none => .const (!pos)
  | .and l r => .and (specializeLayered hW hkn l) (specializeLayered hW hkn r)
  | .or l r => .or (specializeLayered hW hkn l) (specializeLayered hW hkn r)

/-- `specializeLayered` evaluates identically to `φ` on `embedAssign Γ`. -/
theorem specializeLayered_eval {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (φ : DMFormula (n * n)) (Γ : Assignment (k * W * W)) :
    (specializeLayered hW hkn φ).eval Γ = φ.eval (embedAssign hW hkn Γ) := by
  induction φ with
  | const _ => rfl
  | «lit» e pos =>
      simp only [specializeLayered, DMFormula.eval, embedAssign]
      cases invEmbedEdge hW hkn e with
      | none => cases pos <;> rfl
      | some idx => rfl
  | and l r ihl ihr => simp [specializeLayered, DMFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [specializeLayered, DMFormula.eval, ihl, ihr]

/-- `specializeLayered` preserves `leafSize`. -/
theorem specializeLayered_leafSize {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (φ : DMFormula (n * n)) :
    (specializeLayered hW hkn φ).leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | «lit» e pos =>
      simp only [specializeLayered]
      cases invEmbedEdge hW hkn e <;> rfl
  | and l r ihl ihr => simp [specializeLayered, DMFormula.leafSize, ihl, ihr]
  | or l r ihl ihr => simp [specializeLayered, DMFormula.leafSize, ihl, ihr]

/-- `specializeLayered` does not increase `acDepth`. -/
theorem specializeLayered_acDepth_le {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (p : Option Bool) (φ : DMFormula (n * n)) :
    (specializeLayered hW hkn φ).acDepth p ≤ φ.acDepth p := by
  induction φ generalizing p with
  | const _ => rfl
  | «lit» e pos =>
      simp only [specializeLayered]
      cases invEmbedEdge hW hkn e <;> rfl
  | and l r ihl ihr =>
      simp only [specializeLayered, DMFormula.acDepth]
      exact Nat.add_le_add_left (max_le_max (ihl _) (ihr _)) _
  | or l r ihl ihr =>
      simp only [specializeLayered, DMFormula.acDepth]
      exact Nat.add_le_add_left (max_le_max (ihl _) (ihr _)) _

/-- Forward reachability: a layered `s-t` path in `Γ` yields `distConnFn = true` on `embedAssign Γ`. -/
theorem distConnFn_embedAssign_of_path {k W n : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hW : 1 ≤ W)
    (hkn : (k + 1) * W + 1 ≤ n) (Γ : Assignment (k * W * W))
    (x : PathTuple k W) (hx0 : x ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hxk : x (Fin.last k) = ⟨0, by omega⟩)
    (hpath : ∀ i : Fin k, Γ (edgeIdx i (x i.castSucc) (x i.succ)) = true) :
    distConnFn n hn k (embedAssign hW hkn Γ) = true := by
  have hreach : ∀ s : Nat, (hs : s ≤ k) →
      distLe (embedAssign hW hkn Γ) s
        (embedVert hkn ⟨0, Nat.zero_lt_succ k⟩ (x ⟨0, Nat.zero_lt_succ k⟩))
        (embedVert hkn ⟨s, by omega⟩ (x ⟨s, by omega⟩)) = true := by
    intro s
    induction s with
    | zero => intro _; simp [distLe]
    | succ s ih =>
        intro hs
        let l : Fin k := ⟨s, by omega⟩
        have hlc : (⟨s, by omega⟩ : Fin (k + 1)) = l.castSucc := rfl
        have hls : (⟨s + 1, by omega⟩ : Fin (k + 1)) = l.succ := rfl
        rw [distLe_succ_iff]
        right
        refine ⟨embedVert hkn l.castSucc (x l.castSucc), ?_, ?_⟩
        · simpa [hlc] using ih (by omega)
        · rw [hls]; dsimp only [embedAssign]
          rw [invEmbedEdge_layered hW hkn l (x l.castSucc) (x l.succ)]
          exact hpath l
  have h := hreach k (le_refl k)
  have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast, hx0, hxk, embedVert_source hk hW hkn, embedVert_sink hW hkn] at h
  exact h

/-- Reverse reachability: if `distLe (embedAssign Γ) s (embedVert l₁ a) (embedVert l₂ b) = true`
then `l₁.val ≤ l₂.val ≤ l₁.val + s` and there exists a layered path in `Γ` from `(l₁, a)` to `(l₂, b)`. -/
theorem exists_layered_path_of_distLe {k W n : Nat} (hW : 1 ≤ W) (hkn : (k + 1) * W + 1 ≤ n)
    (Γ : Assignment (k * W * W)) :
    ∀ (s : Nat) (l₁ l₂ : Fin (k + 1)) (a b : Fin W),
      distLe (embedAssign hW hkn Γ) s (embedVert hkn l₁ a) (embedVert hkn l₂ b) = true →
      l₁.val ≤ l₂.val ∧ l₂.val ≤ l₁.val + s ∧
        ∃ x : PathTuple k W, x l₁ = a ∧ x l₂ = b ∧
          ∀ i : Fin k, l₁.val ≤ i.val → i.val < l₂.val →
            Γ (edgeIdx i (x i.castSucc) (x i.succ)) = true := by
  intro s
  induction s with
  | zero =>
      intro l₁ l₂ a b h
      have heq : embedVert hkn l₁ a = embedVert hkn l₂ b := by simpa [distLe] using h
      obtain ⟨rfl, rfl⟩ := embedVert_inj hW hkn heq
      exact ⟨le_refl _, le_refl _, fun _ => a, rfl, rfl, fun _ h1 h2 => by omega⟩
  | succ s ih =>
      intro l₁ l₂ a b h
      rcases (distLe_succ_iff _ _ _ _).mp h with hprev | ⟨w, hrest, hedge⟩
      · obtain ⟨h1, h2, x, hx1, hx2, hxp⟩ := ih l₁ l₂ a b hprev
        exact ⟨h1, by omega, x, hx1, hx2, hxp⟩
      · have hpos : 0 < n := by omega
        dsimp only [embedAssign, invEmbedEdge] at hedge
        rw [stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos,
          (invEmbedVert_eq_some_iff hW hkn _ _ _).mpr rfl] at hedge
        cases hinv : invEmbedVert hW hkn w with
        | none => rw [hinv] at hedge; cases hedge
        | some lv =>
            rcases lv with ⟨l', c⟩
            rw [hinv] at hedge
            have hw_eq : w = embedVert hkn l' c :=
              (invEmbedVert_eq_some_iff hW hkn w l' c).mp hinv
            dsimp only at hedge
            split_ifs at hedge with hstep_l
            subst hw_eq
            obtain ⟨hle1, hle2, x', hx'1, hx'2, hx'p⟩ := ih l₁ l' a c hrest
            refine ⟨by omega, by omega,
              fun j => if j = l₂ then b else x' j, ?_, ?_, ?_⟩
            · have hne : l₁ ≠ l₂ := fun h => by have := congrArg Fin.val h; omega
              simp [hne, hx'1]
            · simp
            · intro i hi1 hi2
              by_cases hil : i.val = l'.val
              · have hcs : i.castSucc = l' := Fin.ext (by simp [hil])
                have hsc : i.succ = l₂ := Fin.ext (by simp [hil, hstep_l])
                have hcs_ne : i.castSucc ≠ l₂ := by rw [hcs]; intro h; have := congrArg Fin.val h; omega
                simp only [hcs_ne, hsc, ↓reduceIte]
                rw [hcs, hx'2]
                have hi_eq : i = ⟨l'.val, by have := l₂.isLt; omega⟩ := Fin.ext hil
                rwa [hi_eq]
              · have hcs_ne : i.castSucc ≠ l₂ := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                have hsc_ne : i.succ ≠ l₂ := fun h => hil (by
                  have := congrArg Fin.val h; simp at this; omega)
                simp only [hcs_ne, hsc_ne, ↓reduceIte]
                exact hx'p i hi1 (by omega)

/-- Exact characterization of `distConnFn` on an embedded layered graph `embedAssign Γ`. -/
theorem distConnFn_embedAssign {k W n : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hW : 1 ≤ W)
    (hkn : (k + 1) * W + 1 ≤ n) (Γ : Assignment (k * W * W)) :
    distConnFn n hn k (embedAssign hW hkn Γ) = true ↔
      ∃ x : PathTuple k W, x ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ x (Fin.last k) = ⟨0, by omega⟩ ∧
        ∀ i : Fin k, Γ (edgeIdx i (x i.castSucc) (x i.succ)) = true := by
  constructor
  · intro h
    have h' : distLe (embedAssign hW hkn Γ) k
        (embedVert hkn ⟨0, by omega⟩ ⟨0, by omega⟩)
        (embedVert hkn (Fin.last k) ⟨0, by omega⟩) = true := by
      rwa [embedVert_source hk hW hkn, embedVert_sink hW hkn]
    obtain ⟨_, _, x, hx0, hxk, hxp⟩ := exists_layered_path_of_distLe hW hkn Γ k _ _ _ _ h'
    exact ⟨x, hx0, hxk, fun i => hxp i (Nat.zero_le _) i.isLt⟩
  · rintro ⟨x, hx0, hxk, hxp⟩
    exact distConnFn_embedAssign_of_path hn hk hW hkn Γ x hx0 hxk hxp

/-- Binary tree depth of a De Morgan formula. -/
def dmBinDepth {m : Nat} : DMFormula m → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .and l r => 1 + max (dmBinDepth l) (dmBinDepth r)
  | .or l r => 1 + max (dmBinDepth l) (dmBinDepth r)

/-- `DMFormula.leafSize` is always at least `1`. -/
theorem dmLeafSize_pos {m : Nat} (φ : DMFormula m) : 1 ≤ φ.leafSize := by
  induction φ with
  | const _ => exact le_refl 1
  | «lit» _ _ => exact le_refl 1
  | and _ _ ihl ihr => simp [DMFormula.leafSize]; omega
  | or _ _ ihl ihr => simp [DMFormula.leafSize]; omega

/-- Collect maximal flat list of children of a same-polarity cluster (`isAnd = true` for `∧`,
`false` for `∨`). -/
def collectCluster {m : Nat} (isAnd : Bool) : DMFormula m → List (DMFormula m)
  | .and l r => if isAnd then collectCluster true l ++ collectCluster true r else [.and l r]
  | .or l r => if isAnd then [.or l r] else collectCluster false l ++ collectCluster false r
  | φ => [φ]

/-- Exact specification of `collectCluster`. -/
theorem collectCluster_spec {m : Nat} (isAnd : Bool) (φ : DMFormula m) :
    collectCluster isAnd φ ≠ [] ∧
    ((collectCluster isAnd φ).map DMFormula.leafSize).sum = φ.leafSize ∧
    (∀ z, (if isAnd then (collectCluster isAnd φ).all (·.eval z)
      else (collectCluster isAnd φ).any (·.eval z)) = φ.eval z) ∧
    (∀ ψ ∈ collectCluster isAnd φ, ψ.acDepth none = ψ.acDepth (some isAnd) ∧
      ψ.acDepth (some isAnd) ≤ φ.acDepth (some isAnd)) := by
  induction φ with
  | const _ => cases isAnd <;> simp [collectCluster, DMFormula.leafSize, DMFormula.eval, DMFormula.acDepth]
  | «lit» _ _ => cases isAnd <;> simp [collectCluster, DMFormula.leafSize, DMFormula.eval, DMFormula.acDepth]
  | and l r ihl ihr =>
      cases isAnd
      · simp [collectCluster, DMFormula.leafSize, DMFormula.eval, DMFormula.acDepth]
      · refine ⟨by simp [collectCluster, ihl.1],
          by simp [collectCluster, DMFormula.leafSize, ihl.2.1, ihr.2.1],
          fun z => by
            have h1 := ihl.2.2.1 z; have h2 := ihr.2.2.1 z
            simp only [↓reduceIte] at h1 h2
            simp [collectCluster, DMFormula.eval, h1, h2],
          fun ψ hψ => ?_⟩
        simp only [collectCluster, ↓reduceIte, List.mem_append] at hψ
        simp only [DMFormula.acDepth, ↓reduceIte, Nat.zero_add]
        rcases hψ with hl | hr
        · exact ⟨(ihl.2.2.2 ψ hl).1, Nat.le_trans (ihl.2.2.2 ψ hl).2 (le_max_left _ _)⟩
        · exact ⟨(ihr.2.2.2 ψ hr).1, Nat.le_trans (ihr.2.2.2 ψ hr).2 (le_max_right _ _)⟩
  | or l r ihl ihr =>
      cases isAnd
      · refine ⟨by simp [collectCluster, ihl.1],
          by simp [collectCluster, DMFormula.leafSize, ihl.2.1, ihr.2.1],
          fun z => by
            have h1 := ihl.2.2.1 z; have h2 := ihr.2.2.1 z
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
            simp [collectCluster, DMFormula.eval, h1, h2],
          fun ψ hψ => ?_⟩
        simp only [collectCluster, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hψ
        simp only [DMFormula.acDepth, ↓reduceIte, Nat.zero_add]
        rcases hψ with hl | hr
        · exact ⟨(ihl.2.2.2 ψ hl).1, Nat.le_trans (ihl.2.2.2 ψ hl).2 (le_max_left _ _)⟩
        · exact ⟨(ihr.2.2.2 ψ hr).1, Nat.le_trans (ihr.2.2.2 ψ hr).2 (le_max_right _ _)⟩
      · simp [collectCluster, DMFormula.leafSize, DMFormula.eval, DMFormula.acDepth]

/-- Balanced binary fold of a nonempty list of formulas using `isAnd` (`true` = `∧`, `false` = `∨`). -/
def balancedFold {m : Nat} (isAnd : Bool) (xs : List (DMFormula m)) : DMFormula m :=
  match xs with
  | [] => .const isAnd
  | [x] => x
  | x :: y :: rest =>
      let full := x :: y :: rest
      let half := full.length / 2
      have h1 : (full.take half).length < full.length := by
        simp only [List.length_take, full, half, List.length_cons]; omega
      have h2 : (full.drop half).length < full.length := by
        simp only [List.length_drop, full, half, List.length_cons]; omega
      let l := balancedFold isAnd (full.take half)
      let r := balancedFold isAnd (full.drop half)
      if isAnd then .and l r else .or l r
termination_by xs.length

/-- Properties of `balancedFold`: exact evaluation, exact leaf size, and logarithmic depth overhead. -/
theorem balancedFold_spec {m : Nat} (isAnd : Bool) (xs : List (DMFormula m)) (hne : xs ≠ []) :
    (balancedFold isAnd xs).leafSize = (xs.map DMFormula.leafSize).sum ∧
    (∀ z, (balancedFold isAnd xs).eval z =
      if isAnd then xs.all (fun φ => φ.eval z) else xs.any (fun φ => φ.eval z)) ∧
    (∀ D : Nat, (∀ φ ∈ xs, dmBinDepth φ ≤ D) →
      dmBinDepth (balancedFold isAnd xs) ≤ D + Nat.clog 2 xs.length) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => exact absurd rfl hne
    | [x] =>
        refine ⟨by simp [balancedFold], fun z => by cases isAnd <;> simp [balancedFold],
          fun D hD => by
            simp only [balancedFold]
            exact Nat.le_trans (hD x List.mem_cons_self) (Nat.le_add_right _ _)⟩
    | x :: y :: rest =>
        let full := x :: y :: rest
        let half := full.length / 2
        have hlen_ge : 2 ≤ full.length := by simp [full]
        have hfull_eq : full.length = n := hn
        have h1ne : full.take half ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take, List.length_nil] at this; dsimp only [half] at this; omega
        have h2ne : full.drop half ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_drop, List.length_nil] at this; dsimp only [half] at this; omega
        have h1lt : (full.take half).length < n := by
          rw [List.length_take]; dsimp only [half]; omega
        have h2lt : (full.drop half).length < n := by
          rw [List.length_drop]; dsimp only [half]; omega
        have ih1 := ih _ h1lt (full.take half) h1ne rfl
        have ih2 := ih _ h2lt (full.drop half) h2ne rfl
        have hsplit : full.take half ++ full.drop half = full := List.take_append_drop half full
        have hdef : balancedFold isAnd full =
            if isAnd then .and (balancedFold isAnd (full.take half)) (balancedFold isAnd (full.drop half))
            else .or (balancedFold isAnd (full.take half)) (balancedFold isAnd (full.drop half)) := by
          conv_lhs => unfold balancedFold
        refine ⟨?_, ?_, ?_⟩
        · rw [hdef]
          have hsum : (full.map DMFormula.leafSize).sum =
              ((full.take half).map DMFormula.leafSize).sum +
              ((full.drop half).map DMFormula.leafSize).sum := by
            rw [← List.sum_append, ← List.map_append, hsplit]
          rw [hsum]
          cases isAnd <;> simp only [↓reduceIte, Bool.false_eq_true, DMFormula.leafSize, ih1.1, ih2.1]
        · intro z
          rw [hdef]
          cases isAnd
          · simp only [Bool.false_eq_true, ↓reduceIte, DMFormula.eval, ih1.2.1 z, ih2.2.1 z]
            rw [← List.any_append, hsplit]
          · simp only [↓reduceIte, DMFormula.eval, ih1.2.1 z, ih2.2.1 z]
            rw [← List.all_append, hsplit]
        · intro D hD
          rw [hdef]
          have hmem1 : ∀ φ ∈ full.take half, φ ∈ full := fun φ h => hsplit ▸ List.mem_append_left _ h
          have hmem2 : ∀ φ ∈ full.drop half, φ ∈ full := fun φ h => hsplit ▸ List.mem_append_right _ h
          have hD1 := ih1.2.2 D (fun φ hφ => hD φ (hmem1 φ hφ))
          have hD2 := ih2.2.2 D (fun φ hφ => hD φ (hmem2 φ hφ))
          have hclog : ∀ k : Nat, k ≤ (full.length + 1) / 2 → Nat.clog 2 k + 1 ≤ Nat.clog 2 full.length := by
            intro k hk
            have hrhs : Nat.clog 2 full.length = Nat.clog 2 ((full.length + 1) / 2) + 1 := by
              rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < full.length),
                show full.length + 2 - 1 = full.length + 1 by omega]
            rw [hrhs]
            exact Nat.add_le_add_right (Nat.clog_mono_right 2 hk) 1
          have h1c := hclog (full.take half).length (by rw [List.length_take]; dsimp only [half]; omega)
          have h2c := hclog (full.drop half).length (by rw [List.length_drop]; dsimp only [half]; omega)
          rw [← hfull_eq]
          cases isAnd <;> (simp only [↓reduceIte, Bool.false_eq_true, dmBinDepth]; omega)

/-- Every member of a `≥ 2`-element list of formulas has strictly smaller `leafSize` than the sum. -/
private theorem leafSize_lt_sum_of_two_le {m : Nat} {xs : List (DMFormula m)} {a : DMFormula m}
    (ha : a ∈ xs) (hlen : 2 ≤ xs.length) : a.leafSize < (xs.map DMFormula.leafSize).sum := by
  induction xs with
  | nil => cases ha
  | cons u t _ =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hat
      · cases t with
        | nil => simp at hlen
        | cons v t' => have := dmLeafSize_pos v; simp only [List.map_cons, List.sum_cons]; omega
      · have := dmLeafSize_pos u
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := DMFormula.leafSize) hat)
        omega

/-- Rebalance each same-polarity cluster of a `DMFormula` into a balanced binary tree. -/
def dmRebalance {m : Nat} (φ : DMFormula m) : DMFormula m :=
  match φ with
  | .const b => .const b
  | .lit v pos => .lit v pos
  | .and l r =>
      let cs := collectCluster true (.and l r)
      balancedFold true (cs.attach.map fun (c : { x // x ∈ cs }) =>
        have _hlt : c.val.leafSize < (DMFormula.and l r).leafSize := by
          have hsp := collectCluster_spec true (.and l r)
          have hl1 := List.length_pos_of_ne_nil (collectCluster_spec true l).1
          have hr1 := List.length_pos_of_ne_nil (collectCluster_spec true r).1
          have hlen : 2 ≤ cs.length := by
            simp only [cs, collectCluster, ↓reduceIte, List.length_append]; omega
          have h := leafSize_lt_sum_of_two_le c.property hlen
          rwa [hsp.2.1] at h
        dmRebalance c.val)
  | .or l r =>
      let cs := collectCluster false (.or l r)
      balancedFold false (cs.attach.map fun (c : { x // x ∈ cs }) =>
        have _hlt : c.val.leafSize < (DMFormula.or l r).leafSize := by
          have hsp := collectCluster_spec false (.or l r)
          have hl1 := List.length_pos_of_ne_nil (collectCluster_spec false l).1
          have hr1 := List.length_pos_of_ne_nil (collectCluster_spec false r).1
          have hlen : 2 ≤ cs.length := by
            simp only [cs, collectCluster, Bool.false_eq_true, ↓reduceIte, List.length_append]; omega
          have h := leafSize_lt_sum_of_two_le c.property hlen
          rwa [hsp.2.1] at h
        dmRebalance c.val)
termination_by φ.leafSize

/-- Rebalancing preserves evaluation, leaf count, and achieves binary depth
`≤ φ.acDepth none * Nat.clog 2 φ.leafSize`. -/
theorem dmRebalance_spec {m : Nat} (φ : DMFormula m) :
    (dmRebalance φ).leafSize = φ.leafSize ∧
    (∀ z, (dmRebalance φ).eval z = φ.eval z) ∧
    dmBinDepth (dmRebalance φ) ≤ φ.acDepth none * Nat.clog 2 φ.leafSize := by
  induction hn : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    subst hn
    have hcluster : ∀ (isAnd : Bool) (φ₀ : DMFormula m),
        2 ≤ (collectCluster isAnd φ₀).length →
        φ₀.acDepth none = 1 + φ₀.acDepth (some isAnd) →
        φ₀.leafSize = φ.leafSize →
        dmRebalance φ₀ = balancedFold isAnd ((collectCluster isAnd φ₀).map dmRebalance) →
        (dmRebalance φ₀).leafSize = φ₀.leafSize ∧
        (∀ z, (dmRebalance φ₀).eval z = φ₀.eval z) ∧
        dmBinDepth (dmRebalance φ₀) ≤ φ₀.acDepth none * Nat.clog 2 φ₀.leafSize := by
      intro isAnd φ₀ hlen2 htop hsz hreb
      let cs := collectCluster isAnd φ₀
      have hsp := collectCluster_spec isAnd φ₀
      have hcs_lt : ∀ c ∈ cs, c.leafSize < φ₀.leafSize := fun c hc => by
        rw [← hsp.2.1]; exact leafSize_lt_sum_of_two_le hc hlen2
      have hne_map : cs.map dmRebalance ≠ [] := fun h => hsp.1 (List.map_eq_nil_iff.mp h)
      have hbf := balancedFold_spec isAnd (cs.map dmRebalance) hne_map
      have hcs_len : cs.length ≤ φ₀.leafSize := by
        have aux : ∀ xs : List (DMFormula m), xs.length ≤ (xs.map DMFormula.leafSize).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons a t iht => have := dmLeafSize_pos a; simp; omega
        rw [← hsp.2.1]; exact aux cs
      rw [hreb]
      refine ⟨?_, ?_, ?_⟩
      · rw [hbf.1, List.map_map]
        have heq : cs.map (DMFormula.leafSize ∘ dmRebalance) = cs.map DMFormula.leafSize :=
          List.map_congr_left fun c hc => (ih c.leafSize (hsz ▸ hcs_lt c hc) c rfl).1
        rw [heq, hsp.2.1]
      · intro z
        rw [hbf.2.1 z, ← hsp.2.2.1 z]
        cases isAnd
        · simp only [Bool.false_eq_true, ↓reduceIte, List.any_map]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, Function.comp_apply]
          exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, (ih c.leafSize (hsz ▸ hcs_lt c hc) c rfl).2.1 z ▸ h⟩,
            fun ⟨c, hc, h⟩ => ⟨c, hc, ((ih c.leafSize (hsz ▸ hcs_lt c hc) c rfl).2.1 z).symm ▸ h⟩⟩
        · simp only [↓reduceIte, List.all_map]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, Function.comp_apply]
          exact ⟨fun h c hc => (ih c.leafSize (hsz ▸ hcs_lt c hc) c rfl).2.1 z ▸ h c hc,
            fun h c hc => ((ih c.leafSize (hsz ▸ hcs_lt c hc) c rfl).2.1 z).symm ▸ h c hc⟩
      · have hD : ∀ ψ ∈ cs.map dmRebalance,
            dmBinDepth ψ ≤ φ₀.acDepth (some isAnd) * Nat.clog 2 φ₀.leafSize := by
          intro ψ hψ
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
          have hih := (ih c.leafSize (hsz ▸ hcs_lt c hc) c rfl).2.2
          have hac_c : c.acDepth none ≤ φ₀.acDepth (some isAnd) := by
            rw [(hsp.2.2.2 c hc).1]; exact (hsp.2.2.2 c hc).2
          exact Nat.le_trans hih (Nat.mul_le_mul hac_c (Nat.clog_mono_right 2 (le_of_lt (hcs_lt c hc))))
        have hbd := hbf.2.2 _ hD
        rw [List.length_map] at hbd
        have hclog_cs := Nat.clog_mono_right 2 hcs_len
        dsimp only [cs] at hbd hclog_cs
        rw [htop, Nat.add_mul, Nat.one_mul]; omega
    cases φ with
    | const b =>
        have h : dmRebalance (DMFormula.const (m := m) b) = .const b := by unfold dmRebalance; rfl
        simp [h, DMFormula.leafSize, DMFormula.eval, dmBinDepth]
    | «lit» v pos =>
        have h : dmRebalance (DMFormula.lit v pos) = .lit v pos := by unfold dmRebalance; rfl
        simp [h, DMFormula.leafSize, DMFormula.eval, dmBinDepth]
    | and l r =>
        apply hcluster true (.and l r)
        · have hl1 := List.length_pos_of_ne_nil (collectCluster_spec true l).1
          have hr1 := List.length_pos_of_ne_nil (collectCluster_spec true r).1
          simp only [collectCluster, ↓reduceIte, List.length_append]; omega
        · simp [DMFormula.acDepth]
        · rfl
        · conv_lhs => unfold dmRebalance
          change balancedFold true ((collectCluster true (.and l r)).attach.map _) = _
          congr 1; rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    | or l r =>
        apply hcluster false (.or l r)
        · have hl1 := List.length_pos_of_ne_nil (collectCluster_spec false l).1
          have hr1 := List.length_pos_of_ne_nil (collectCluster_spec false r).1
          simp only [collectCluster, Bool.false_eq_true, ↓reduceIte, List.length_append]; omega
        · simp [DMFormula.acDepth]
        · rfl
        · conv_lhs => unfold dmRebalance
          change balancedFold false ((collectCluster false (.or l r)).attach.map _) = _
          congr 1; rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Alternating depth from a fixed parent polarity is at most the top-level alternating depth. -/
private theorem acDepth_some_le_none {m : Nat} (isAnd : Bool) (φ : DMFormula m) :
    φ.acDepth (some isAnd) ≤ φ.acDepth none := by
  cases φ <;> cases isAnd <;> simp [DMFormula.acDepth]

/-- Top-level alternating depth exceeds `acDepth (some isAnd)` by at most `1`. -/
private theorem acDepth_none_le_succ_some {m : Nat} (isAnd : Bool) (φ : DMFormula m) :
    φ.acDepth none ≤ 1 + φ.acDepth (some isAnd) := by
  cases φ <;> cases isAnd <;> simp [DMFormula.acDepth]

/-- `balancedFold isAnd` preserves an upper bound on `acDepth (some isAnd)`. -/
private theorem balancedFold_acDepth_le {m : Nat} (isAnd : Bool) (xs : List (DMFormula m))
    (hne : xs ≠ []) (D : Nat) (hD : ∀ φ ∈ xs, φ.acDepth (some isAnd) ≤ D) :
    (balancedFold isAnd xs).acDepth (some isAnd) ≤ D := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => exact absurd rfl hne
    | [x] => simpa [balancedFold] using hD x List.mem_cons_self
    | x :: y :: rest =>
        let full := x :: y :: rest
        let half := full.length / 2
        have hlen_ge : 2 ≤ full.length := by simp [full]
        have hfull_eq : full.length = n := hn
        have h1ne : full.take half ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take, List.length_nil] at this; dsimp only [half] at this; omega
        have h2ne : full.drop half ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_drop, List.length_nil] at this; dsimp only [half] at this; omega
        have h1lt : (full.take half).length < n := by
          rw [List.length_take]; dsimp only [half]; omega
        have h2lt : (full.drop half).length < n := by
          rw [List.length_drop]; dsimp only [half]; omega
        have hsplit : full.take half ++ full.drop half = full := List.take_append_drop half full
        have hmem1 : ∀ φ ∈ full.take half, φ ∈ full := fun φ h => hsplit ▸ List.mem_append_left _ h
        have hmem2 : ∀ φ ∈ full.drop half, φ ∈ full := fun φ h => hsplit ▸ List.mem_append_right _ h
        have h1 := ih _ h1lt (full.take half) h1ne (fun φ hφ => hD φ (hmem1 φ hφ)) rfl
        have h2 := ih _ h2lt (full.drop half) h2ne (fun φ hφ => hD φ (hmem2 φ hφ)) rfl
        have hdef : balancedFold isAnd full =
            if isAnd then .and (balancedFold isAnd (full.take half)) (balancedFold isAnd (full.drop half))
            else .or (balancedFold isAnd (full.take half)) (balancedFold isAnd (full.drop half)) := by
          conv_lhs => unfold balancedFold
        rw [hdef]; cases isAnd <;> simp [DMFormula.acDepth, h1, h2]

/-- Rebalancing does not increase alternating depth `acDepth none`. -/
theorem dmRebalance_acDepth_le {m : Nat} (φ : DMFormula m) :
    (dmRebalance φ).acDepth none ≤ φ.acDepth none := by
  induction hn : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    subst hn
    have hcl : ∀ (isAnd : Bool) (φ₀ : DMFormula m),
        2 ≤ (collectCluster isAnd φ₀).length →
        φ₀.acDepth none = 1 + φ₀.acDepth (some isAnd) →
        φ₀.leafSize = φ.leafSize →
        dmRebalance φ₀ = balancedFold isAnd ((collectCluster isAnd φ₀).map dmRebalance) →
        (dmRebalance φ₀).acDepth none ≤ φ₀.acDepth none := by
      intro isAnd φ₀ hlen2 htop hsz hreb
      let cs := collectCluster isAnd φ₀
      have hsp := collectCluster_spec isAnd φ₀
      have hne_map : cs.map dmRebalance ≠ [] := fun h => hsp.1 (List.map_eq_nil_iff.mp h)
      have hD : ∀ ψ ∈ cs.map dmRebalance, ψ.acDepth (some isAnd) ≤ φ₀.acDepth (some isAnd) := by
        intro ψ hψ
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
        have hlt : c.leafSize < φ₀.leafSize := by
          rw [← hsp.2.1]; exact leafSize_lt_sum_of_two_le hc hlen2
        have hih := ih c.leafSize (hsz ▸ hlt) c rfl
        have hcc := hsp.2.2.2 c hc
        exact Nat.le_trans (acDepth_some_le_none isAnd _) (Nat.le_trans hih (hcc.1.symm ▸ hcc.2))
      rw [hreb, htop]
      exact Nat.le_trans (acDepth_none_le_succ_some isAnd _)
        (Nat.add_le_add_left (balancedFold_acDepth_le isAnd _ hne_map _ hD) 1)
    cases φ with
    | const b =>
        have h : dmRebalance (DMFormula.const (m := m) b) = .const b := by unfold dmRebalance; rfl
        simp [h]
    | «lit» v pos =>
        have h : dmRebalance (DMFormula.lit v pos) = .lit v pos := by unfold dmRebalance; rfl
        simp [h]
    | and l r =>
        apply hcl true (.and l r)
        · have hl1 := List.length_pos_of_ne_nil (collectCluster_spec true l).1
          have hr1 := List.length_pos_of_ne_nil (collectCluster_spec true r).1
          simp only [collectCluster, ↓reduceIte, List.length_append]; omega
        · simp [DMFormula.acDepth]
        · rfl
        · conv_lhs => unfold dmRebalance
          change balancedFold true ((collectCluster true (.and l r)).attach.map _) = _
          congr 1; rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    | or l r =>
        apply hcl false (.or l r)
        · have hl1 := List.length_pos_of_ne_nil (collectCluster_spec false l).1
          have hr1 := List.length_pos_of_ne_nil (collectCluster_spec false r).1
          simp only [collectCluster, Bool.false_eq_true, ↓reduceIte, List.length_append]; omega
        · simp [DMFormula.acDepth]
        · rfl
        · conv_lhs => unfold dmRebalance
          change balancedFold false ((collectCluster false (.or l r)).attach.map _) = _
          congr 1; rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-! ## Section 2: Gate Pathsets `A^Γ_{f, G}` and Top-Down Lemma (Rossman Lemma 6.7) -/

/-- Restriction `ρ^Γ_{G, x}`: leaves edges of `pathEdges G x` live (`none`) and fixes all other
edges to their value in `Γ`. -/
def pathRestr {k W : Nat} (Γ : Assignment (k * W * W))
    (G : PatternGraph k) (x : PathTuple k W) : Restr (k * W * W) :=
  fun e => if e ∈ pathEdges G x then none else some (Γ e)

/-- A Boolean function `f` is live on coordinate `e` under restriction `ρ` if there exist
two completions of `ρ` differing only at `e` on which `f` takes different values. -/
def IsLiveCoord {m : Nat} (f : Assignment m → Bool) (ρ : Restr m) (e : Fin m) : Prop :=
  ρ e = none ∧ ∃ z : Assignment m,
    f (applyRestr ρ (Function.update z e false)) ≠ f (applyRestr ρ (Function.update z e true))

/-- Finite set of live coordinates of `f` under restriction `ρ`. -/
noncomputable def liveCoords {m : Nat} (f : Assignment m → Bool) (ρ : Restr m) : Finset (Fin m) := by
  classical exact Finset.univ.filter (fun e => IsLiveCoord f ρ e)

/-- Membership characterization for `liveCoords`. -/
@[simp] theorem mem_liveCoords_iff {m : Nat} {f : Assignment m → Bool} {ρ : Restr m} {e : Fin m} :
    e ∈ liveCoords f ρ ↔ IsLiveCoord f ρ e := by
  unfold liveCoords
  simp

/-- Live coordinates under a weaker restriction contain those under a stronger restriction:
if `ρ₁` extends `ρ₂` (`∀ e b, ρ₂ e = some b → ρ₁ e = some b`), then
`liveCoords f ρ₁ ⊆ liveCoords f ρ₂`. -/
theorem liveCoords_mono_restr {m : Nat} (f : Assignment m → Bool) {ρ₁ ρ₂ : Restr m}
    (hext : ∀ e b, ρ₂ e = some b → ρ₁ e = some b) :
    liveCoords f ρ₁ ⊆ liveCoords f ρ₂ := by
  intro e he
  rw [mem_liveCoords_iff, IsLiveCoord] at he ⊢
  obtain ⟨hnone1, z, hne⟩ := he
  have hnone2 : ρ₂ e = none := by
    cases h2 : ρ₂ e with
    | none => rfl
    | some b => rw [hext e b h2] at hnone1; cases hnone1
  refine ⟨hnone2, applyRestr ρ₁ z, ?_⟩
  have hupd : ∀ b : Bool,
      applyRestr ρ₂ (Function.update (applyRestr ρ₁ z) e b) =
        applyRestr ρ₁ (Function.update z e b) := by
    intro b; funext i
    by_cases hie : i = e
    · subst hie; simp [applyRestr, hnone1, hnone2]
    · simp only [applyRestr, Function.update_of_ne hie]
      cases h2 : ρ₂ i with
      | none => rfl
      | some c => rw [hext i c h2]; rfl
  rw [hupd false, hupd true]
  exact hne

/-- Gate pathset `A^Γ_{f, G}` (Rossman Def. 6.2): tuples `x` such that every edge of `pathEdges G x`
is live for `f` under `pathRestr Γ G x`. -/
noncomputable def gatePathset {k W : Nat} (Γ : Assignment (k * W * W))
    (f : Assignment (k * W * W) → Bool) (G : PatternGraph k) : CylPathset k W := by
  classical
  exact Finset.univ.filter (fun x => pathEdges G x ⊆ liveCoords f (pathRestr Γ G x))

/-- Membership characterization for `gatePathset`. -/
@[simp] theorem mem_gatePathset_iff {k W : Nat} {Γ : Assignment (k * W * W)}
    {f : Assignment (k * W * W) → Bool} {G : PatternGraph k} {x : PathTuple k W} :
    x ∈ gatePathset Γ f G ↔ pathEdges G x ⊆ liveCoords f (pathRestr Γ G x) := by
  unfold gatePathset
  simp

/-- `gatePathset Γ f G` depends only on `G.verts`. -/
theorem dependsOn_gatePathset {k W : Nat} (Γ : Assignment (k * W * W))
    (f : Assignment (k * W * W) → Bool) (G : PatternGraph k) :
    DependsOn G.verts (gatePathset Γ f G) := by
  intro x y hxy
  have hpe : pathEdges G x = pathEdges G y := by
    unfold pathEdges
    apply Finset.image_congr
    intro i hi
    dsimp only
    rw [hxy i.castSucc (mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩),
      hxy i.succ (mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩)]
  have hpr : pathRestr Γ G x = pathRestr Γ G y := by
    funext e; simp [pathRestr, hpe]
  simp only [mem_gatePathset_iff, hpe, hpr]

/-- **Input Claim (Rossman Claim 6.3):** for a leaf formula (`.const` or `.lit`),
the total `chiStar` over all `G : PatternGraph k` is at most `2` (`1` for `G = ∅` plus at most `1`
for the unique single-edge `G = {l}`). -/
theorem chiStar_leaf_sum_le {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W) (m : ℚ)
    (Γ : Assignment (k * W * W)) (φ : DMFormula (k * W * W))
    (hleaf : (∃ b, φ = .const b) ∨ (∃ e pos, φ = .lit e pos)) :
    ∑ G : PatternGraph k, chiStar m G (gatePathset Γ φ.eval G) ≤ 2 := by
  classical
  rcases hleaf with ⟨b, rfl⟩ | ⟨e0, pos, rfl⟩
  · have hzero : ∀ G : PatternGraph k, G ≠ ∅ → gatePathset Γ (DMFormula.const b).eval G = ∅ := by
      intro G hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      ext x
      simp only [mem_gatePathset_iff, Finset.notMem_empty, iff_false]
      intro hsub
      have hm := mem_liveCoords_iff.mp (hsub (Finset.mem_image_of_mem _ hi))
      obtain ⟨_, _, hne'⟩ := hm
      exact hne' rfl
    calc ∑ G : PatternGraph k, chiStar m G (gatePathset Γ (DMFormula.const b).eval G)
        = chiStar m ∅ (gatePathset Γ (DMFormula.const b).eval ∅) := by
            apply Finset.sum_eq_single ∅
            · intro G _ hG; rw [hzero G hG, chiStar_empty_set]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ ≤ 1 := by rw [chiStar_empty]; split_ifs <;> omega
      _ ≤ 2 := by omega
  · rcases hd : edgeDecode hk hW e0 with ⟨l0, a0, b0⟩
    have he0 : edgeIdx l0 a0 b0 = e0 := by
      have h := edgeIdx_edgeDecode hk hW e0
      dsimp only at h
      rwa [hd] at h
    have hlive_only : ∀ (ρ : Restr (k * W * W)) (e : Fin (k * W * W)),
        e ∈ liveCoords (DMFormula.lit e0 pos).eval ρ → e = e0 := by
      intro ρ e he
      obtain ⟨_, z, hne⟩ := mem_liveCoords_iff.mp he
      by_contra hne0
      have : applyRestr ρ (Function.update z e false) e0 =
          applyRestr ρ (Function.update z e true) e0 := by
        simp [applyRestr, Function.update_of_ne (Ne.symm hne0)]
      simp only [DMFormula.eval, this] at hne
      exact hne rfl
    have hother : ∀ G : PatternGraph k, G ≠ ∅ → G ≠ {l0} →
        gatePathset Γ (DMFormula.lit e0 pos).eval G = ∅ := by
      intro G hne0 hne1
      ext x
      simp only [mem_gatePathset_iff, Finset.notMem_empty, iff_false]
      intro hsub
      have hall : ∀ i ∈ G, i = l0 := by
        intro i hi
        have heq := hlive_only _ _ (hsub (Finset.mem_image_of_mem _ hi))
        rw [← he0] at heq
        exact (edgeIdx_inj hk hW heq).1
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne0
      have : G = {l0} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨hall j, fun h => h ▸ hall i hi ▸ hi⟩
      exact hne1 this
    have hsingle_le : chiStar m {l0} (gatePathset Γ (DMFormula.lit e0 pos).eval {l0}) ≤ 1 := by
      rw [chiStar_singleton]
      unfold edgePairCount
      have hsub_pair :
          ((Finset.univ : Finset (Fin W × Fin W)).filter fun p =>
            ∃ x ∈ gatePathset Γ (DMFormula.lit e0 pos).eval {l0},
              x l0.castSucc = p.1 ∧ x l0.succ = p.2) ⊆ {(a0, b0)} := by
        intro p hp
        obtain ⟨_, x, hx, h1, h2⟩ := Finset.mem_filter.mp hp
        have heq := hlive_only _ _
          ((mem_gatePathset_iff.mp hx) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self l0)))
        rw [← he0] at heq
        obtain ⟨_, ha, hb⟩ := edgeIdx_inj hk hW heq
        simp [Finset.mem_singleton, Prod.ext_iff, ← h1, ← h2, ha, hb]
      exact Nat.le_trans (Finset.card_le_card hsub_pair) (by simp)
    have hne_pair : (∅ : PatternGraph k) ≠ {l0} := by
      intro h; exact Finset.notMem_empty l0 (h ▸ Finset.mem_singleton_self l0)
    have hsum : ∑ G : PatternGraph k, chiStar m G (gatePathset Γ (DMFormula.lit e0 pos).eval G) =
        chiStar m ∅ (gatePathset Γ (DMFormula.lit e0 pos).eval ∅) +
        chiStar m {l0} (gatePathset Γ (DMFormula.lit e0 pos).eval {l0}) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({∅, {l0}} : Finset (PatternGraph k)))]
      · rw [Finset.sum_pair hne_pair]
      · intro G _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hother G hnot.1 hnot.2, chiStar_empty_set]
    rw [hsum, chiStar_empty]
    split_ifs <;> omega

/-- **Gate Inclusion (Rossman Claim 6.4):** if `f z = op (f₁ z) (f₂ z)` for any binary Boolean
connective `op`, then `A^Γ_{f, G}` is covered by `A^Γ_{f₁, G} ∪ A^Γ_{f₂, G}` together with all
proper-subgraph joins `A^Γ_{f₁, G₁} ∩ A^Γ_{f₂, G₂}` (`G₁, G₂ ⊂ G`, `G₁ ∪ G₂ = G`). -/
theorem gatePathset_binary_subset {k W : Nat} (Γ : Assignment (k * W * W))
    (op : Bool → Bool → Bool) (f₁ f₂ : Assignment (k * W * W) → Bool) (G : PatternGraph k) :
    gatePathset Γ (fun z => op (f₁ z) (f₂ z)) G ⊆
      gatePathset Γ f₁ G ∪ gatePathset Γ f₂ G ∪
      (G.powerset.filter (· ≠ G)).biUnion fun G₁ =>
        (G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G)).biUnion fun G₂ =>
          gatePathset Γ f₁ G₁ ∩ gatePathset Γ f₂ G₂ := by
  classical
  intro x hx
  rw [mem_gatePathset_iff] at hx
  let G₁ : PatternGraph k := G.filter fun i =>
    edgeIdx i (x i.castSucc) (x i.succ) ∈ liveCoords f₁ (pathRestr Γ G x)
  let G₂ : PatternGraph k := G.filter fun i =>
    edgeIdx i (x i.castSucc) (x i.succ) ∈ liveCoords f₂ (pathRestr Γ G x)
  have hcov : G₁ ∪ G₂ = G := by
    ext i
    simp only [G₁, G₂, Finset.mem_union, Finset.mem_filter, mem_liveCoords_iff, IsLiveCoord]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      let ei := edgeIdx i (x i.castSucc) (x i.succ)
      obtain ⟨hnone, z, hne⟩ := mem_liveCoords_iff.mp (hx (Finset.mem_image_of_mem _ hi))
      by_cases h1 : f₁ (applyRestr (pathRestr Γ G x) (Function.update z ei false)) ≠
          f₁ (applyRestr (pathRestr Γ G x) (Function.update z ei true))
      · exact Or.inl ⟨hi, hnone, z, h1⟩
      · push Not at h1
        have h2 : f₂ (applyRestr (pathRestr Γ G x) (Function.update z ei false)) ≠
            f₂ (applyRestr (pathRestr Γ G x) (Function.update z ei true)) := by
          intro h2; dsimp only [ei] at h1 h2; dsimp only at hne; rw [h1, h2] at hne; exact hne rfl
        exact Or.inr ⟨hi, hnone, z, h2⟩
  have hstill : ∀ (g : Assignment (k * W * W) → Bool) (H : PatternGraph k),
      H = G.filter (fun i => edgeIdx i (x i.castSucc) (x i.succ) ∈ liveCoords g (pathRestr Γ G x)) →
      x ∈ gatePathset Γ g H := by
    intro g H hH
    have hHsub : H ⊆ G := hH ▸ Finset.filter_subset _ _
    rw [mem_gatePathset_iff]
    intro e he
    obtain ⟨i, hiH, rfl⟩ := Finset.mem_image.mp he
    have hliveG : edgeIdx i (x i.castSucc) (x i.succ) ∈ liveCoords g (pathRestr Γ G x) := by
      rw [hH] at hiH; exact (Finset.mem_filter.mp hiH).2
    obtain ⟨_, z, hne⟩ := mem_liveCoords_iff.mp hliveG
    have hnoneH : pathRestr Γ H x (edgeIdx i (x i.castSucc) (x i.succ)) = none := by
      simp [pathRestr, pathEdges, Finset.mem_image_of_mem _ hiH]
    rw [mem_liveCoords_iff]
    refine ⟨hnoneH, z, ?_⟩
    have hconst_nonlive : ∀ (u v : Assignment (k * W * W)),
        (∀ e', e' ∈ liveCoords g (pathRestr Γ G x) → u e' = v e') →
        g (applyRestr (pathRestr Γ G x) u) = g (applyRestr (pathRestr Γ G x) v) := by
      intro u v huv
      let D := Finset.univ.filter (fun e' : Fin (k * W * W) => u e' ≠ v e')
      induction hD : D.card generalizing u with
      | zero =>
          have heq : u = v := by
            funext e'; by_contra hne'
            have : e' ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
            have := Finset.card_pos.mpr ⟨e', this⟩; omega
          rw [heq]
      | succ d ihd =>
          obtain ⟨e', he'D⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
          have he'ne : u e' ≠ v e' := (Finset.mem_filter.mp he'D).2
          have he'not : e' ∉ liveCoords g (pathRestr Γ G x) := fun hl => he'ne (huv e' hl)
          let u' := Function.update u e' (v e')
          have hstep : g (applyRestr (pathRestr Γ G x) u) = g (applyRestr (pathRestr Γ G x) u') := by
            cases hρ : pathRestr Γ G x e' with
            | some b =>
                congr 1; funext j
                by_cases hje : j = e'
                · subst hje; simp [applyRestr, hρ]
                · simp [applyRestr, u', Function.update_of_ne hje]
            | none =>
                have hnotlive : ¬ (g (applyRestr (pathRestr Γ G x) (Function.update u e' false)) ≠
                    g (applyRestr (pathRestr Γ G x) (Function.update u e' true))) :=
                  fun hcontra => he'not (mem_liveCoords_iff.mpr ⟨hρ, u, hcontra⟩)
                push Not at hnotlive
                have h1 : u = Function.update u e' (u e') := by
                  funext j; by_cases hje : j = e' <;> simp [hje]
                cases hu_e : u e' <;> cases hv_e : v e'
                · exact absurd (hu_e.trans hv_e.symm) he'ne
                · conv_lhs => rw [h1, hu_e]
                  dsimp only [u']; rw [hv_e]; exact hnotlive
                · conv_lhs => rw [h1, hu_e]
                  dsimp only [u']; rw [hv_e]; exact hnotlive.symm
                · exact absurd (hu_e.trans hv_e.symm) he'ne
          have hD' : (Finset.univ.filter (fun e'' => u' e'' ≠ v e'')).card = d := by
            have hEq : Finset.univ.filter (fun e'' => u' e'' ≠ v e'') = D.erase e' := by
              ext e''
              simp only [D, u', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases h : e'' = e'
              · subst h; simp
              · simp [Function.update_of_ne h, h]
            rw [hEq, Finset.card_erase_of_mem he'D, hD]; simp
          rw [hstep]
          exact ihd u' (fun j hj => by
            by_cases hje : j = e'
            · subst hje; simp [u']
            · simp [u', Function.update_of_ne hje, huv j hj]) hD'
    have hagree : ∀ b : Bool,
        g (applyRestr (pathRestr Γ H x) (Function.update z (edgeIdx i (x i.castSucc) (x i.succ)) b)) =
        g (applyRestr (pathRestr Γ G x) (Function.update z (edgeIdx i (x i.castSucc) (x i.succ)) b)) := by
      intro b
      have hrewrite : applyRestr (pathRestr Γ H x) (Function.update z (edgeIdx i (x i.castSucc) (x i.succ)) b) =
          applyRestr (pathRestr Γ G x)
            (fun e' =>
              if e' ∈ pathEdges H x then
                Function.update z (edgeIdx i (x i.castSucc) (x i.succ)) b e'
              else Γ e') := by
        funext e'
        by_cases h1 : e' ∈ pathEdges H x
        · have h2 : e' ∈ pathEdges G x := Finset.image_subset_image hHsub h1
          simp [applyRestr, pathRestr, h1, h2]
        · by_cases h2 : e' ∈ pathEdges G x <;> simp [applyRestr, pathRestr, h1, h2]
      rw [hrewrite]
      apply hconst_nonlive
      intro e' he'
      have he'G : e' ∈ pathEdges G x := by
        have hnone := (mem_liveCoords_iff.mp he').1
        unfold pathRestr at hnone
        split_ifs at hnone with hm
        exact hm
      obtain ⟨j, hjG, rfl⟩ := Finset.mem_image.mp he'G
      have hjH : j ∈ H := by rw [hH]; exact Finset.mem_filter.mpr ⟨hjG, he'⟩
      have he'H : edgeIdx j (x j.castSucc) (x j.succ) ∈ pathEdges H x := Finset.mem_image_of_mem _ hjH
      simp [he'H]
    rw [hagree false, hagree true]
    exact hne
  have hx1 : x ∈ gatePathset Γ f₁ G₁ := hstill f₁ G₁ rfl
  have hx2 : x ∈ gatePathset Γ f₂ G₂ := hstill f₂ G₂ rfl
  by_cases h1 : G₁ = G
  · rw [h1] at hx1; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1)
  · by_cases h2 : G₂ = G
    · rw [h2] at hx2; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx2)
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.mpr ⟨G₁, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), h1⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨G₂, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), h2, hcov⟩, ?_⟩
      exact Finset.mem_inter.mpr ⟨hx1, hx2⟩

/-- List of all subformulas of a De Morgan formula `φ`. -/
def dmSubformulas {m : Nat} : DMFormula m → List (DMFormula m)
  | .const b => [.const b]
  | .lit v pos => [.lit v pos]
  | .and l r => .and l r :: (dmSubformulas l ++ dmSubformulas r)
  | .or l r => .or l r :: (dmSubformulas l ++ dmSubformulas r)

/-- `φ` is a member of `dmSubformulas φ`. -/
theorem self_mem_dmSubformulas {m : Nat} (φ : DMFormula m) :
    φ ∈ dmSubformulas φ := by
  cases φ <;> simp [dmSubformulas]

/-- Exact node count of `dmSubformulas φ`: equals `2 * φ.leafSize - 1` (hence `≤ 2 * φ.leafSize`). -/
theorem length_dmSubformulas_eq {m : Nat} (φ : DMFormula m) :
    (dmSubformulas φ).length = 2 * φ.leafSize - 1 := by
  induction φ with
  | const _ => simp [dmSubformulas, DMFormula.leafSize]
  | «lit» _ _ => simp [dmSubformulas, DMFormula.leafSize]
  | and l r ihl ihr =>
      have := dmLeafSize_pos l; have := dmLeafSize_pos r
      simp [dmSubformulas, DMFormula.leafSize]; omega
  | or l r ihl ihr =>
      have := dmLeafSize_pos l; have := dmLeafSize_pos r
      simp [dmSubformulas, DMFormula.leafSize]; omega

/-- Number of subformulas of `φ` is at most `2 * φ.leafSize`. -/
theorem length_dmSubformulas_le {m : Nat} (φ : DMFormula m) :
    (dmSubformulas φ).length ≤ 2 * φ.leafSize := by
  rw [length_dmSubformulas_eq]; omega

/-- Every subformula `ψ ∈ dmSubformulas φ` has `ψ.leafSize ≤ φ.leafSize` and
`ψ.acDepth none ≤ φ.acDepth none`. -/
theorem dmSubformula_bounds {m : Nat} {φ ψ : DMFormula m} (hψ : ψ ∈ dmSubformulas φ) :
    ψ.leafSize ≤ φ.leafSize ∧ ψ.acDepth none ≤ φ.acDepth none := by
  have hac_le : ∀ (p : Option Bool) (a : DMFormula m), a.acDepth none ≤ a.acDepth p + 1 := by
    intro p a; cases a <;> simp [DMFormula.acDepth] <;> split_ifs <;> omega
  induction φ with
  | const _ => simp only [dmSubformulas, List.mem_singleton] at hψ; subst hψ; exact ⟨le_refl _, le_refl _⟩
  | «lit» _ _ => simp only [dmSubformulas, List.mem_singleton] at hψ; subst hψ; exact ⟨le_refl _, le_refl _⟩
  | and l r ihl ihr =>
      simp only [dmSubformulas, List.mem_cons, List.mem_append] at hψ
      rcases hψ with rfl | hl | hr
      · exact ⟨le_refl _, le_refl _⟩
      · have := ihl hl; have := hac_le (some true) l
        simp only [DMFormula.leafSize, DMFormula.acDepth, show (none : Option Bool) ≠ some true by simp, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · have := ihr hr; have := hac_le (some true) r
        simp only [DMFormula.leafSize, DMFormula.acDepth, show (none : Option Bool) ≠ some true by simp, ↓reduceIte]
        exact ⟨by omega, by omega⟩
  | or l r ihl ihr =>
      simp only [dmSubformulas, List.mem_cons, List.mem_append] at hψ
      rcases hψ with rfl | hl | hr
      · exact ⟨le_refl _, le_refl _⟩
      · have := ihl hl; have := hac_le (some false) l
        simp only [DMFormula.leafSize, DMFormula.acDepth, show (none : Option Bool) ≠ some false by simp, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · have := ihr hr; have := hac_le (some false) r
        simp only [DMFormula.leafSize, DMFormula.acDepth, show (none : Option Bool) ≠ some false by simp, ↓reduceIte]
        exact ⟨by omega, by omega⟩

/-- Sub-additivity of `chiStar` over a finite `biUnion`. -/
private theorem chiStar_biUnion_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    {ι : Type*} [DecidableEq ι] (G : PatternGraph k) (I : Finset ι) (F : ι → CylPathset k W) :
    chiStar m G (I.biUnion F) ≤ ∑ i ∈ I, chiStar m G (F i) := by
  induction I using Finset.induction with
  | empty => simp [chiStar_empty_set]
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact Nat.le_trans (chiStar_union_le hW hm1 hmW G _ _) (Nat.add_le_add_left ih _)

/-- **Top-Down Lemma (Rossman Lemma 6.7 / `la:halcali`):**
If `gatePathset Γ ψ.eval H` is `m`-small for every subformula `ψ ∈ dmSubformulas φ` and every
`H : PatternGraph k`, then for every `G : PatternGraph k`,
`chiStar m G (gatePathset Γ φ.eval G) ≤ 2 * (2 ^ (2 * k) * (dmBinDepth φ + 1)) ^ G.card * φ.leafSize`. -/
theorem top_down_chiStar_le {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W) {m : ℚ}
    (hm1 : 1 ≤ m) (hmW : m ≤ W) (Γ : Assignment (k * W * W)) (φ : DMFormula (k * W * W))
    (hsmall : ∀ ψ ∈ dmSubformulas φ, ∀ H : PatternGraph k, IsSmall m H (gatePathset Γ ψ.eval H)) :
    ∀ G : PatternGraph k,
      chiStar m G (gatePathset Γ φ.eval G) ≤
        2 * (2 ^ (2 * k) * (dmBinDepth φ + 1)) ^ G.card * φ.leafSize := by
  have hstep_bin : ∀ (op : Bool → Bool → Bool) (l r : DMFormula (k * W * W))
      (D : Nat) (hlD : dmBinDepth l + 1 ≤ D) (hrD : dmBinDepth r + 1 ≤ D)
      (hsm_l : ∀ H, IsSmall m H (gatePathset Γ l.eval H))
      (hsm_r : ∀ H, IsSmall m H (gatePathset Γ r.eval H))
      (ihl : ∀ H : PatternGraph k,
        chiStar m H (gatePathset Γ l.eval H) ≤ 2 * (2 ^ (2 * k) * (dmBinDepth l + 1)) ^ H.card * l.leafSize)
      (ihr : ∀ H : PatternGraph k,
        chiStar m H (gatePathset Γ r.eval H) ≤ 2 * (2 ^ (2 * k) * (dmBinDepth r + 1)) ^ H.card * r.leafSize)
      (G : PatternGraph k),
      chiStar m G (gatePathset Γ (fun z => op (l.eval z) (r.eval z)) G) ≤
        2 * (2 ^ (2 * k) * (D + 1)) ^ G.card * (l.leafSize + r.leafSize) := by
    intro op l r D hlD hrD hsm_l hsm_r ihl ihr G
    have hsub := gatePathset_binary_subset Γ op l.eval r.eval G
    have hmono := chiStar_mono hW hm1 hmW G hsub
    have hu1 := chiStar_union_le hW hm1 hmW G (gatePathset Γ l.eval G ∪ gatePathset Γ r.eval G)
      ((G.powerset.filter (· ≠ G)).biUnion fun G₁ =>
        (G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G)).biUnion fun G₂ =>
          gatePathset Γ l.eval G₁ ∩ gatePathset Γ r.eval G₂)
    have hu2 := chiStar_union_le hW hm1 hmW G (gatePathset Γ l.eval G) (gatePathset Γ r.eval G)
    have hbi1 := chiStar_biUnion_le hW hm1 hmW G (G.powerset.filter (· ≠ G))
      (fun G₁ => (G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G)).biUnion
        fun G₂ => gatePathset Γ l.eval G₁ ∩ gatePathset Γ r.eval G₂)
    have hbi2 : ∀ G₁ ∈ G.powerset.filter (· ≠ G),
        chiStar m G ((G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G)).biUnion
          fun G₂ => gatePathset Γ l.eval G₁ ∩ gatePathset Γ r.eval G₂) ≤
        ∑ G₂ ∈ G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G),
          (chiStar m G₁ (gatePathset Γ l.eval G₁) + chiStar m G₂ (gatePathset Γ r.eval G₂)) := by
      intro G₁ hG₁
      refine Nat.le_trans (chiStar_biUnion_le hW hm1 hmW G _ _) (Finset.sum_le_sum fun G₂ hG₂ => ?_)
      have h1 := Finset.mem_filter.mp hG₁
      have h2 := Finset.mem_filter.mp hG₂
      have hG₁_ss : G₁ ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp h1.1, h1.2⟩
      have hG₂_ss : G₂ ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp h2.1, h2.2.1⟩
      have heq := h2.2.2
      rw [← heq] at hG₁_ss hG₂_ss ⊢
      exact chiStar_join_rule hG₁_ss hG₂_ss (hsm_l G₁) (hsm_r G₂)
    have hcard_le : (G.powerset.filter (· ≠ G)).card ≤ 2 ^ k := by
      calc (G.powerset.filter (· ≠ G)).card ≤ G.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ G.card := Finset.card_powerset G
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by simpa using Finset.card_le_univ G)
    have hdouble :
        ∑ G₁ ∈ G.powerset.filter (· ≠ G),
          ∑ G₂ ∈ G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G),
            (chiStar m G₁ (gatePathset Γ l.eval G₁) + chiStar m G₂ (gatePathset Γ r.eval G₂)) ≤
        2 ^ k * ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ l.eval H) +
        2 ^ k * ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ r.eval H) := by
      have hsplit : ∀ G₁ ∈ G.powerset.filter (· ≠ G),
          ∑ G₂ ∈ G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G),
            (chiStar m G₁ (gatePathset Γ l.eval G₁) + chiStar m G₂ (gatePathset Γ r.eval G₂)) ≤
          2 ^ k * chiStar m G₁ (gatePathset Γ l.eval G₁) +
          ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ r.eval H) := by
        intro G₁ _
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        have hsubf : G.powerset.filter (fun G₂ => G₂ ≠ G ∧ G₁ ∪ G₂ = G) ⊆ G.powerset.filter (· ≠ G) :=
          fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
        exact Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.le_trans (Finset.card_le_card hsubf) hcard_le))
          (Finset.sum_le_sum_of_subset hsubf)
      calc ∑ G₁ ∈ G.powerset.filter (· ≠ G), _
          ≤ ∑ G₁ ∈ G.powerset.filter (· ≠ G),
              (2 ^ k * chiStar m G₁ (gatePathset Γ l.eval G₁) +
               ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ r.eval H)) :=
            Finset.sum_le_sum hsplit
        _ = 2 ^ k * ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ l.eval H) +
            (G.powerset.filter (· ≠ G)).card *
              ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ r.eval H) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard_le) _
    have hhalf : ∀ (c : DMFormula (k * W * W)),
        dmBinDepth c + 1 ≤ D →
        (∀ H : PatternGraph k,
          chiStar m H (gatePathset Γ c.eval H) ≤ 2 * (2 ^ (2 * k) * (dmBinDepth c + 1)) ^ H.card * c.leafSize) →
        chiStar m G (gatePathset Γ c.eval G) +
          2 ^ k * ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ c.eval H) ≤
        2 * (2 ^ (2 * k) * (D + 1)) ^ G.card * c.leafSize := by
      intro c hcD ihc
      cases hG : G.card with
      | zero =>
          have hfilt : G.powerset.filter (· ≠ G) = ∅ := by rw [Finset.card_eq_zero.mp hG]; ext H; simp
          rw [hfilt, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
          simpa [hG] using ihc G
      | succ g =>
          have h1 : chiStar m G (gatePathset Γ c.eval G) ≤ 2 * (2 ^ (2 * k) * D) ^ (g + 1) * c.leafSize := by
            refine Nat.le_trans (ihc G) ?_; rw [hG]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcD) _))
          have h2 : ∑ H ∈ G.powerset.filter (· ≠ G), chiStar m H (gatePathset Γ c.eval H) ≤
              2 ^ k * (2 * (2 ^ (2 * k) * D) ^ g * c.leafSize) := by
            have hterm : ∀ H ∈ G.powerset.filter (· ≠ G),
                chiStar m H (gatePathset Γ c.eval H) ≤ 2 * (2 ^ (2 * k) * D) ^ g * c.leafSize := by
              intro H hH
              have hm := Finset.mem_filter.mp hH
              have hHle : H.card ≤ g := by
                have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hm.1, hm.2⟩)
                omega
              have hbase : 1 ≤ 2 ^ (2 * k) * D := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
              refine Nat.le_trans (ihc H) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
              exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcD) _)
                (Nat.pow_le_pow_right hbase hHle)
            calc ∑ H ∈ G.powerset.filter (· ≠ G), _
                ≤ (G.powerset.filter (· ≠ G)).card * (2 * (2 ^ (2 * k) * D) ^ g * c.leafSize) := by
                  simpa using Finset.sum_le_sum hterm
              _ ≤ 2 ^ k * (2 * (2 ^ (2 * k) * D) ^ g * c.leafSize) := Nat.mul_le_mul_right _ hcard_le
          have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add, two_mul]
          have halg : 2 * (2 ^ (2 * k) * D) ^ (g + 1) * c.leafSize +
                2 ^ k * (2 ^ k * (2 * (2 ^ (2 * k) * D) ^ g * c.leafSize)) ≤
              2 * (2 ^ (2 * k) * (D + 1)) ^ (g + 1) * c.leafSize := by
            have hlhs : 2 * (2 ^ (2 * k) * D) ^ (g + 1) * c.leafSize +
                  2 ^ k * (2 ^ k * (2 * (2 ^ (2 * k) * D) ^ g * c.leafSize)) =
                2 * ((2 ^ (2 * k) * D) ^ g * (2 ^ (2 * k) * (D + 1))) * c.leafSize := by
              rw [← Nat.mul_assoc (2 ^ k) (2 ^ k), h2k, Nat.pow_succ]; ring
            rw [hlhs, Nat.pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ D)) g)))
          have h2' := Nat.mul_le_mul_left (2 ^ k) h2
          omega
    have hL := hhalf l hlD ihl
    have hR := hhalf r hrD ihr
    have htot := Nat.le_trans hmono (Nat.le_trans hu1
      (Nat.add_le_add hu2 (Nat.le_trans hbi1 (Nat.le_trans (Finset.sum_le_sum hbi2) hdouble))))
    have hmul : 2 * (2 ^ (2 * k) * (D + 1)) ^ G.card * l.leafSize +
        2 * (2 ^ (2 * k) * (D + 1)) ^ G.card * r.leafSize =
        2 * (2 ^ (2 * k) * (D + 1)) ^ G.card * (l.leafSize + r.leafSize) := by ring
    omega
  induction φ with
  | const b =>
      intro G
      have h1 := chiStar_leaf_sum_le hk hW m Γ (.const b) (Or.inl ⟨b, rfl⟩)
      have h2 := Finset.single_le_sum (f := fun H => chiStar m H (gatePathset Γ (DMFormula.const b).eval H))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ G)
      simp only [dmBinDepth, Nat.zero_add, DMFormula.leafSize, Nat.mul_one]
      have hpow : 1 ≤ (2 ^ (2 * k)) ^ G.card := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
      omega
  | «lit» e pos =>
      intro G
      have h1 := chiStar_leaf_sum_le hk hW m Γ (.lit e pos) (Or.inr ⟨e, pos, rfl⟩)
      have h2 := Finset.single_le_sum (f := fun H => chiStar m H (gatePathset Γ (DMFormula.lit e pos).eval H))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ G)
      simp only [dmBinDepth, Nat.zero_add, DMFormula.leafSize, Nat.mul_one]
      have hpow : 1 ≤ (2 ^ (2 * k)) ^ G.card := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
      omega
  | and l r ihl ihr =>
      intro G
      have hsm_l : ∀ ψ ∈ dmSubformulas l, ∀ H, IsSmall m H (gatePathset Γ ψ.eval H) :=
        fun ψ hψ => hsmall ψ (by simp [dmSubformulas, hψ])
      have hsm_r : ∀ ψ ∈ dmSubformulas r, ∀ H, IsSmall m H (gatePathset Γ ψ.eval H) :=
        fun ψ hψ => hsmall ψ (by simp [dmSubformulas, hψ])
      have h := hstep_bin (· && ·) l r (1 + max (dmBinDepth l) (dmBinDepth r))
        (by omega) (by omega) (hsm_l l (self_mem_dmSubformulas l))
        (hsm_r r (self_mem_dmSubformulas r)) (ihl hsm_l) (ihr hsm_r) G
      simpa [DMFormula.eval, dmBinDepth, DMFormula.leafSize] using h
  | or l r ihl ihr =>
      intro G
      have hsm_l : ∀ ψ ∈ dmSubformulas l, ∀ H, IsSmall m H (gatePathset Γ ψ.eval H) :=
        fun ψ hψ => hsmall ψ (by simp [dmSubformulas, hψ])
      have hsm_r : ∀ ψ ∈ dmSubformulas r, ∀ H, IsSmall m H (gatePathset Γ ψ.eval H) :=
        fun ψ hψ => hsmall ψ (by simp [dmSubformulas, hψ])
      have h := hstep_bin (· || ·) l r (1 + max (dmBinDepth l) (dmBinDepth r))
        (by omega) (by omega) (hsm_l l (self_mem_dmSubformulas l))
        (hsm_r r (self_mem_dmSubformulas r)) (ihl hsm_l) (ihr hsm_r) G
      simpa [DMFormula.eval, dmBinDepth, DMFormula.leafSize] using h

/-! ## Section 3: Random Layered Graphs and Output Pathset Density (Rossman Claim 6.5) -/

/-- Every `Γ`-independent `s-t` path belongs to `gatePathset Γ f (PatternGraph.full k)` whenever
`f` computes layered distance-`k` connectivity! (Rossman Claim 6.5 deterministic core.) -/
theorem mem_gatePathset_of_gammaIndep {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    (Γ : Assignment (k * W * W)) (f : Assignment (k * W * W) → Bool)
    (hf : ∀ G : Assignment (k * W * W), f G = true ↔
      ∃ y : PathTuple k W, y ⟨0, Nat.zero_lt_succ k⟩ = ⟨0, hW⟩ ∧ y (Fin.last k) = ⟨0, hW⟩ ∧
        ∀ i : Fin k, G (edgeIdx i (y i.castSucc) (y i.succ)) = true)
    {x : PathTuple k W} (hx : IsGammaIndep hW Γ x) :
    x ∈ gatePathset Γ f (PatternGraph.full k) := by
  classical
  rw [mem_gatePathset_iff]
  intro e he
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp he
  rw [mem_liveCoords_iff]
  have hnone : pathRestr Γ (PatternGraph.full k) x (edgeIdx i₀ (x i₀.castSucc) (x i₀.succ)) = none := by
    simp [pathRestr, pathEdges, PatternGraph.full]
  refine ⟨hnone, fun _ => true, ?_⟩
  let G_true := applyRestr (pathRestr Γ (PatternGraph.full k) x)
    (Function.update (fun _ => true) (edgeIdx i₀ (x i₀.castSucc) (x i₀.succ)) true)
  let G_false := applyRestr (pathRestr Γ (PatternGraph.full k) x)
    (Function.update (fun _ => true) (edgeIdx i₀ (x i₀.castSucc) (x i₀.succ)) false)
  have hT : f G_true = true := (hf G_true).mpr ⟨x, hx.1, hx.2.1, fun i => by
    have hmem : edgeIdx i (x i.castSucc) (x i.succ) ∈ pathEdges (PatternGraph.full k) x :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [G_true, applyRestr, pathRestr, hmem, ↓reduceIte, Option.getD_none]
    by_cases h : edgeIdx i (x i.castSucc) (x i.succ) = edgeIdx i₀ (x i₀.castSucc) (x i₀.succ) <;> simp [h]⟩
  have hF : f G_false = false := by
    cases hfv : f G_false with
    | false => rfl
    | true =>
        obtain ⟨y, hy0, hyk, hyp⟩ := (hf G_false).mp hfv
        -- Edge `i₀` of `y` cannot be `e_{i₀}` (since `G_false e_{i₀} = false`), so it lies in `Γ`.
        have hnot_eq : edgeIdx i₀ (y i₀.castSucc) (y i₀.succ) ≠
            edgeIdx i₀ (x i₀.castSucc) (x i₀.succ) := by
          intro hEq
          have ht := hyp i₀
          rw [hEq] at ht
          have hmem : edgeIdx i₀ (x i₀.castSucc) (x i₀.succ) ∈ pathEdges (PatternGraph.full k) x :=
            Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
          simp [G_false, applyRestr, pathRestr, hmem] at ht
        -- Find maximal `p ≤ i₀.val` with `y p = x p` and minimal `q ≥ i₀.val + 1` with `y q = x q`.
        let Pset := Finset.univ.filter (fun p : Fin (k + 1) => p.val ≤ i₀.val ∧ y p = x p)
        let Qset := Finset.univ.filter (fun q : Fin (k + 1) => i₀.val + 1 ≤ q.val ∧ y q = x q)
        have hPne : Pset.Nonempty := ⟨⟨0, Nat.zero_lt_succ k⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hy0.trans hx.1.symm⟩⟩
        have hQne : Qset.Nonempty := ⟨Fin.last k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.last], hyk.trans hx.2.1.symm⟩⟩
        obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image Pset (fun v => v.val) hPne
        obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_min_image Qset (fun v => v.val) hQne
        have hp' := (Finset.mem_filter.mp hp_mem).2
        have hq' := (Finset.mem_filter.mp hq_mem).2
        have hpq : p.val < q.val := by omega
        -- Every edge `j ∈ [p, q)` of `y` is NOT an edge of `x`, hence lies in `Γ`!
        have hreach : LayeredReach Γ p q (x p) (x q) := by
          refine ⟨hpq, y, hp'.2, hq'.2, fun j hj1 hj2 => ?_⟩
          have hj_ne : edgeIdx j (y j.castSucc) (y j.succ) ∉ pathEdges (PatternGraph.full k) x := by
            intro hmem
            obtain ⟨j', _, hEq⟩ := Finset.mem_image.mp hmem
            obtain ⟨hjj, ha, hb⟩ := edgeIdx_inj hk hW hEq
            subst hjj
            by_cases hjlt : j'.val < i₀.val
            · have hsucc_in : j'.succ ∈ Pset :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega, hb.symm⟩
              have := hp_max j'.succ hsucc_in; simp at this; omega
            · by_cases hjeq : j' = i₀
              · subst hjeq; exact hnot_eq (by rw [ha, hb])
              · have hjgt : i₀.val + 1 ≤ j'.val := by
                  have : j'.val ≠ i₀.val := fun h => hjeq (Fin.ext h); omega
                have hcs_in : j'.castSucc ∈ Qset :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega, ha.symm⟩
                have := hq_min j'.castSucc hcs_in; simp at this; omega
          have ht := hyp j
          simp only [G_false, applyRestr, pathRestr, hj_ne, ↓reduceIte, Option.getD_some] at ht
          exact ht
        exact absurd hreach (hx.2.2 p q hpq)
  rw [hT, hF]; decide


/-! ## Section 4: Biased Restrictions `R(p, q)` and Iterated Switching (Rossman Lemma 7.3) -/

/-- Single-coordinate probability weight for the biased restriction distribution `R(p, q)`:
leaves a coordinate live (`none`) with probability `q`, fixes it to `true` with probability
`p - q / 2`, and fixes it to `false` with probability `1 - p - q / 2`. -/
def coordBiased (p q : ℚ) : Option Bool → ℚ
  | none => q
  | some true => p - q / 2
  | some false => 1 - p - q / 2

/-- Single-coordinate biased weights sum to `1`. -/
theorem sum_coordBiased (p q : ℚ) : ∑ o : Option Bool, coordBiased p q o = 1 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, coordBiased]; ring

/-- Nonnegativity of `coordBiased p q`. -/
theorem coordBiased_nonneg {p q : ℚ} (hq : 0 ≤ q) (hlo : q / 2 ≤ p) (hhi : p + q / 2 ≤ 1)
    (o : Option Bool) : 0 ≤ coordBiased p q o := by
  cases o with
  | none => exact hq
  | some b => cases b <;> simp only [coordBiased] <;> linarith

/-- Exact single-coordinate composition identity: composing `coordBiased p q` with an independent
symmetric `coordWeight q₁` restriction yields `coordBiased p (q * q₁)`. -/
theorem coordBiased_comp (p q q₁ : ℚ) (o : Option Bool) :
    ∑ o₁ : Option Bool, coordBiased p q o₁ *
      (∑ o₂ : Option Bool, if (match o₁ with | some b => some b | none => o₂) = o
        then Hastad14CommonDecisionTreeCore.coordWeight q₁ o₂ else 0) =
      coordBiased p (q * q₁) o := by
  cases o with
  | none =>
      simp only [Fintype.sum_option, Fintype.sum_bool, coordBiased,
        Hastad14CommonDecisionTreeCore.coordWeight]
      norm_num
  | some b =>
      cases b <;> (simp only [Fintype.sum_option, Fintype.sum_bool, coordBiased,
        Hastad14CommonDecisionTreeCore.coordWeight]; norm_num; ring)

/-- Product probability weight for biased random restrictions `ρ ~ R(p, q)`. -/
def biasedRestrWeight {m : Nat} (p q : ℚ) (ρ : Restr m) : ℚ :=
  ∏ i : Fin m, coordBiased p q (ρ i)

/-- `biasedRestrWeight p q` sums to `1`. -/
theorem sum_biasedRestrWeight {m : Nat} (p q : ℚ) :
    ∑ ρ : Restr m, biasedRestrWeight p q ρ = 1 := by
  unfold biasedRestrWeight
  rw [← Fintype.prod_sum (fun (_ : Fin m) (o : Option Bool) => coordBiased p q o)]
  simp only [sum_coordBiased, Finset.prod_const_one]

/-- Nonnegativity of `biasedRestrWeight p q`. -/
theorem biasedRestrWeight_nonneg {m : Nat} {p q : ℚ} (hq : 0 ≤ q) (hlo : q / 2 ≤ p)
    (hhi : p + q / 2 ≤ 1) (ρ : Restr m) : 0 ≤ biasedRestrWeight p q ρ :=
  Finset.prod_nonneg fun i _ => coordBiased_nonneg hq hlo hhi (ρ i)

/-- Probability of an event `P` under `biasedRestrWeight p q`. -/
def biasedRestrProb {m : Nat} (p q : ℚ) (P : Restr m → Prop) [DecidablePred P] : ℚ :=
  ∑ ρ : Restr m, if P ρ then biasedRestrWeight p q ρ else 0

/-- Restriction `θ^Γ_X` formed from independent `Γ` and star-set `X`: leaves `X` live (`none`)
and fixes `Xᶜ` to `Γ`. -/
def pairRestr {m : Nat} (Γ X : Assignment m) : Restr m :=
  fun e => if X e then none else some (Γ e)

/-- Exact pushforward law of `pairRestr Γ X`: for independent `Γ ~ prodWeight p` and
`X ~ prodWeight q`, `pairRestr Γ X` has exact distribution `biasedRestrWeight ((1 - q) * p + q / 2) q`. -/
theorem biasedRestr_pair_sum {m : Nat} (p q : ℚ) (F : Restr m → ℚ) :
    ∑ Γ : Assignment m, ∑ X : Assignment m,
        prodWeight p Γ * prodWeight q X * F (pairRestr Γ X) =
      ∑ ρ : Restr m, biasedRestrWeight ((1 - q) * p + q / 2) q ρ * F ρ := by
  have hfib : ∀ ρ : Restr m,
      (∑ Γ : Assignment m, ∑ X : Assignment m,
        if pairRestr Γ X = ρ then prodWeight p Γ * prodWeight q X else 0) =
      biasedRestrWeight ((1 - q) * p + q / 2) q ρ := by
    intro ρ
    let e : (Assignment m × Assignment m) ≃ (Fin m → Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun u => (fun i => (u i).1, fun i => (u i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrew : (∑ Γ : Assignment m, ∑ X : Assignment m,
        if pairRestr Γ X = ρ then prodWeight p Γ * prodWeight q X else 0) =
        ∑ u : Fin m → Bool × Bool, ∏ i : Fin m,
          (if (if (u i).2 then none else some (u i).1) = ρ i
            then (if (u i).1 then p else 1 - p) * (if (u i).2 then q else 1 - q) else 0) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e]
      intro ⟨Γ, X⟩
      dsimp only [e]
      by_cases h : pairRestr Γ X = ρ
      · simp only [h, ↓reduceIte]
        unfold prodWeight
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        have hi : (if X i then none else some (Γ i)) = ρ i := congrFun h i
        simp [hi]
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin m, (if X i then none else some (Γ i)) ≠ ρ i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        simp [hi₀]
    rw [hrew, ← Fintype.prod_sum (fun (i : Fin m) (bc : Bool × Bool) =>
      if (if bc.2 then none else some bc.1) = ρ i
        then (if bc.1 then p else 1 - p) * (if bc.2 then q else 1 - q) else 0)]
    unfold biasedRestrWeight
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    cases hρ : ρ i with
    | none => simp only [Fintype.sum_bool, coordBiased]; norm_num; ring
    | some b => cases b <;> (simp only [Fintype.sum_bool, coordBiased]; norm_num; ring)
  calc ∑ Γ : Assignment m, ∑ X : Assignment m,
          prodWeight p Γ * prodWeight q X * F (pairRestr Γ X)
      = ∑ Γ : Assignment m, ∑ X : Assignment m, ∑ ρ : Restr m,
          (if pairRestr Γ X = ρ then prodWeight p Γ * prodWeight q X else 0) * F ρ := by
        apply Finset.sum_congr rfl; intro Γ _
        apply Finset.sum_congr rfl; intro X _
        rw [Finset.sum_eq_single (pairRestr Γ X)]
        · simp
        · intro ρ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ ρ : Restr m, (∑ Γ : Assignment m, ∑ X : Assignment m,
          if pairRestr Γ X = ρ then prodWeight p Γ * prodWeight q X else 0) * F ρ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext Γ
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ρ _
        rw [Finset.sum_comm]
    _ = ∑ ρ : Restr m, biasedRestrWeight ((1 - q) * p + q / 2) q ρ * F ρ := by
        apply Finset.sum_congr rfl; intro ρ _; rw [hfib ρ]

/-- Exact composition identity for biased restrictions: sampling `ρ₁ ~ R(p, q)` and independently
`ρ₂ ~ R_{q₁}` yields `compRestr ρ₁ ρ₂ ~ R(p, q * q₁)`. -/
theorem biasedRestr_comp_sum {m : Nat} (p q q₁ : ℚ) (F : Restr m → ℚ) :
    ∑ ρ₁ : Restr m, biasedRestrWeight p q ρ₁ *
        (∑ ρ₂ : Restr m, restrWeight q₁ ρ₂ * F (compRestr ρ₁ ρ₂)) =
      ∑ ρ : Restr m, biasedRestrWeight p (q * q₁) ρ * F ρ := by
  have hfib : ∀ ρ : Restr m,
      (∑ ρ₁ : Restr m, ∑ ρ₂ : Restr m,
        if compRestr ρ₁ ρ₂ = ρ then biasedRestrWeight p q ρ₁ * restrWeight q₁ ρ₂ else 0) =
      biasedRestrWeight p (q * q₁) ρ := by
    intro ρ
    let e : (Restr m × Restr m) ≃ (Fin m → Option Bool × Option Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun u => (fun i => (u i).1, fun i => (u i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrew : (∑ ρ₁ : Restr m, ∑ ρ₂ : Restr m,
        if compRestr ρ₁ ρ₂ = ρ then biasedRestrWeight p q ρ₁ * restrWeight q₁ ρ₂ else 0) =
        ∑ u : Fin m → Option Bool × Option Bool, ∏ i : Fin m,
          (if (match (u i).1 with | some b => some b | none => (u i).2) = ρ i
            then coordBiased p q (u i).1 * Hastad14CommonDecisionTreeCore.coordWeight q₁ (u i).2
            else 0) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e]
      intro ⟨ρ₁, ρ₂⟩
      dsimp only [e]
      by_cases h : compRestr ρ₁ ρ₂ = ρ
      · simp only [h, ↓reduceIte]
        rw [biasedRestrWeight, restrWeight_eq_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        have hi := congrFun h i
        simp only [compRestr] at hi
        exact (ite_eq_left_iff.mpr fun hn => absurd hi hn).symm
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin m, (match ρ₁ i with | some b => some b | none => ρ₂ i) ≠ ρ i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        simp [hi₀]
    rw [hrew, ← Fintype.prod_sum (fun (i : Fin m) (oo : Option Bool × Option Bool) =>
      if (match oo.1 with | some b => some b | none => oo.2) = ρ i
        then coordBiased p q oo.1 * Hastad14CommonDecisionTreeCore.coordWeight q₁ oo.2 else 0)]
    unfold biasedRestrWeight
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ o₁ : Option Bool,
        (∑ o₂ : Option Bool, if (match o₁ with | some b => some b | none => o₂) = ρ i
          then coordBiased p q o₁ * Hastad14CommonDecisionTreeCore.coordWeight q₁ o₂ else 0) =
        coordBiased p q o₁ * (∑ o₂ : Option Bool,
          if (match o₁ with | some b => some b | none => o₂) = ρ i
            then Hastad14CommonDecisionTreeCore.coordWeight q₁ o₂ else 0) := by
      intro o₁; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro o₂ _; split_ifs <;> ring
    simp_rw [hsplit]
    exact coordBiased_comp p q q₁ (ρ i)
  calc ∑ ρ₁ : Restr m, biasedRestrWeight p q ρ₁ *
          (∑ ρ₂ : Restr m, restrWeight q₁ ρ₂ * F (compRestr ρ₁ ρ₂))
      = ∑ ρ₁ : Restr m, ∑ ρ₂ : Restr m, ∑ ρ : Restr m,
          (if compRestr ρ₁ ρ₂ = ρ then biasedRestrWeight p q ρ₁ * restrWeight q₁ ρ₂ else 0) * F ρ := by
        apply Finset.sum_congr rfl; intro ρ₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ρ₂ _
        rw [Finset.sum_eq_single (compRestr ρ₁ ρ₂)]
        · simp [mul_assoc]
        · intro ρ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ ρ : Restr m, (∑ ρ₁ : Restr m, ∑ ρ₂ : Restr m,
          if compRestr ρ₁ ρ₂ = ρ then biasedRestrWeight p q ρ₁ * restrWeight q₁ ρ₂ else 0) * F ρ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext ρ₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ρ _
        rw [Finset.sum_comm]
    _ = ∑ ρ : Restr m, biasedRestrWeight p (q * q₁) ρ * F ρ := by
        apply Finset.sum_congr rfl; intro ρ _; rw [hfib ρ]

/-- Predicate asserting that `f|_{ρ}` is computed by a Boolean decision tree of depth `≤ r`. -/
def HasDTDepth {m : Nat} (f : Assignment m → Bool) (ρ : Restr m) (r : Nat) : Prop :=
  ∃ T : DT m Bool, T.depth ≤ r ∧ ∀ x, T.eval x = f (applyRestr ρ x)

/-- Set of variables queried anywhere in a decision tree `T`. -/
def dtVars {m : Nat} : DT m Bool → Finset (Fin m)
  | .leaf _ => ∅
  | .branch v lo hi => insert v (dtVars lo ∪ dtVars hi)

/-- A decision tree of depth `d` queries at most `2 ^ d - 1` variables (`(dtVars T).card + 1 ≤ 2 ^ d`). -/
theorem card_dtVars_add_one_le {m : Nat} (T : DT m Bool) :
    (dtVars T).card + 1 ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp [dtVars, DT.depth]
  | branch v lo hi ihlo ihhi =>
      have h1 : (dtVars (.branch v lo hi)).card ≤ 1 + (dtVars lo).card + (dtVars hi).card := by
        simp only [dtVars]
        have ha := Finset.card_insert_le v (dtVars lo ∪ dtVars hi)
        have hb := Finset.card_union_le (dtVars lo) (dtVars hi)
        omega
      have h2 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have h3 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      simp only [DT.depth, Nat.add_comm 1, Nat.pow_succ]; omega

/-- Evaluation of `T` depends only on coordinates in `dtVars T`. -/
theorem dt_eval_eq_of_eq_on_dtVars {m : Nat} (T : DT m Bool) {x y : Assignment m}
    (h : ∀ v ∈ dtVars T, x v = y v) : T.eval x = T.eval y := by
  induction T with
  | leaf _ => rfl
  | branch v lo hi ihlo ihhi =>
      have hv : x v = y v := h v (Finset.mem_insert_self v _)
      simp only [DT.eval, hv]
      split_ifs
      · exact ihhi fun w hw => h w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
      · exact ihlo fun w hw => h w (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))

/-- Every live coordinate of `f|_{ρ}` is queried by any decision tree computing `f|_{ρ}`,
so `HasDTDepth f ρ r` implies `(liveCoords f ρ).card ≤ 2 ^ r`. -/
theorem card_liveCoords_le_of_hasDTDepth {m : Nat} {f : Assignment m → Bool} {ρ : Restr m}
    {r : Nat} (h : HasDTDepth f ρ r) : (liveCoords f ρ).card ≤ 2 ^ r := by
  obtain ⟨T, hTd, hTe⟩ := h
  have hsub : liveCoords f ρ ⊆ dtVars T := by
    intro e he
    by_contra hnot
    obtain ⟨_, z, hne⟩ := mem_liveCoords_iff.mp he
    have heq : T.eval (Function.update z e false) = T.eval (Function.update z e true) :=
      dt_eval_eq_of_eq_on_dtVars T fun v hv => by
        have hve : v ≠ e := fun hEq => hnot (hEq ▸ hv)
        simp [Function.update_of_ne hve]
    rw [hTe, hTe] at heq
    exact hne heq
  have hc := card_dtVars_add_one_le T
  have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hTd
  have hle := Finset.card_le_card hsub
  omega

/-- Restrict a decision tree `T` by a restriction `ρ₂` without increasing depth. -/
def dtRestrict {m : Nat} : DT m Bool → Restr m → DT m Bool
  | .leaf b, _ => .leaf b
  | .branch v lo hi, ρ =>
      match ρ v with
      | some true => dtRestrict hi ρ
      | some false => dtRestrict lo ρ
      | none => .branch v (dtRestrict lo ρ) (dtRestrict hi ρ)

/-- `dtRestrict` preserves semantics under `applyRestr` and does not increase depth. -/
theorem dtRestrict_spec {m : Nat} (T : DT m Bool) (ρ : Restr m) :
    (dtRestrict T ρ).depth ≤ T.depth ∧ ∀ x, (dtRestrict T ρ).eval x = T.eval (applyRestr ρ x) := by
  induction T with
  | leaf _ => exact ⟨le_refl _, fun _ => rfl⟩
  | branch v lo hi ihlo ihhi =>
      cases hρ : ρ v with
      | none =>
          refine ⟨by simp [dtRestrict, hρ, DT.depth]; omega, fun x => ?_⟩
          simp only [dtRestrict, hρ, DT.eval, applyRestr, Option.getD_none]
          split_ifs <;> [exact ihhi.2 x; exact ihlo.2 x]
      | some b =>
          cases b
          · refine ⟨by simp [dtRestrict, hρ, DT.depth]; omega, fun x => ?_⟩
            simp [dtRestrict, hρ, DT.eval, applyRestr, ihlo.2 x]
          · refine ⟨by simp [dtRestrict, hρ, DT.depth]; omega, fun x => ?_⟩
            simp [dtRestrict, hρ, DT.eval, applyRestr, ihhi.2 x]

/-- `HasDTDepth` is preserved under further restriction (`compRestr ρ₁ ρ₂`). -/
theorem hasDTDepth_comp {m : Nat} {f : Assignment m → Bool} {ρ₁ ρ₂ : Restr m} {r : Nat}
    (h : HasDTDepth f ρ₁ r) : HasDTDepth f (compRestr ρ₁ ρ₂) r := by
  obtain ⟨T, hTd, hTe⟩ := h
  refine ⟨dtRestrict T ρ₂, Nat.le_trans (dtRestrict_spec T ρ₂).1 hTd, fun x => ?_⟩
  rw [(dtRestrict_spec T ρ₂).2 x, hTe, applyRestr_compRestr]

open Classical in
/-- Single-level switching step for a same-polarity cluster `cs` whose children all have
depth-`≤ r` decision trees under `ρ₁`, via `hastad14_single_switching_lemma`. -/
private theorem dm_cluster_switch_prob {m r : Nat} (hr : 1 ≤ r) {q₁ : ℚ}
    (hq0 : 0 ≤ q₁) (hq_le : q₁ ≤ 1 / (96 * (r : ℚ)))
    (isAnd : Bool) (cs : List (DMFormula m)) (ρ₁ : Restr m)
    (hcs : ∀ c ∈ cs, HasDTDepth c.eval ρ₁ r) :
    restrProb q₁ (fun ρ₂ => ¬ HasDTDepth
        (fun z => if isAnd then cs.all (·.eval z) else cs.any (·.eval z))
        (compRestr ρ₁ ρ₂) r) ≤
      2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r := by
  have hq1 : q₁ ≤ 1 := by
    have h1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
    have h2 : 1 / (96 * (r : ℚ)) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  -- Choose a depth-`≤ r` decision tree for each child `c ∈ cs` and compile to a clean `r`-DNF.
  let Tof : DMFormula m → DT m Bool := fun c =>
    if hc : c ∈ cs then Classical.choose (hcs c hc) else .leaf false
  have hTof : ∀ c ∈ cs, (Tof c).depth ≤ r ∧ ∀ x, (Tof c).eval x = c.eval (applyRestr ρ₁ x) := by
    intro c hc
    simp only [Tof, hc, ↓reduceDIte]
    exact Classical.choose_spec (hcs c hc)
  let rawDNF : DNF m :=
    cs.flatMap fun c => dtToDNF (if isAnd then (Tof c).map (! ·) else Tof c)
  let F : DNF m := rawDNF.normalize
  have hF_kdnf : F.IsKDNF r := by
    apply DNF.isKDNF_normalize
    intro t ht
    obtain ⟨c, hc, htc⟩ := List.mem_flatMap.mp ht
    have hw := dtToDNF_width _ t htc
    have hd : (if isAnd then (Tof c).map (! ·) else Tof c).depth ≤ r := by
      cases isAnd <;> simp [DT.depth_map, (hTof c hc).1]
    omega
  have hF_eval : ∀ x : Assignment m, DNF.eval F x =
      if isAnd then !(cs.all fun c => c.eval (applyRestr ρ₁ x))
      else cs.any fun c => c.eval (applyRestr ρ₁ x) := by
    intro x
    rw [DNF.eval_normalize]
    have hflat : DNF.eval rawDNF x =
        cs.any fun c => DNF.eval (dtToDNF (if isAnd then (Tof c).map (! ·) else Tof c)) x := by
      simp only [rawDNF, DNF.eval, List.any_flatMap]
    rw [hflat]
    cases isAnd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, by rw [dtToDNF_eval, (hTof c hc).2] at h; exact h⟩,
        fun ⟨c, hc, h⟩ => ⟨c, hc, by rw [dtToDNF_eval, (hTof c hc).2]; exact h⟩⟩
    · simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.not_eq_true', List.all_eq_false]
      constructor
      · rintro ⟨c, hc, h⟩
        rw [dtToDNF_eval, DT.eval_map, (hTof c hc).2, Bool.not_eq_true'] at h
        exact ⟨c, hc, by simp [h]⟩
      · rintro ⟨c, hc, h⟩
        refine ⟨c, hc, ?_⟩
        rw [dtToDNF_eval, DT.eval_map, (hTof c hc).2]
        have hf : c.eval (applyRestr ρ₁ x) = false := Bool.eq_false_iff.mpr h
        rw [hf]; rfl
  have himp : ∀ ρ₂ : Restr m,
      ¬ HasDTDepth (fun z => if isAnd then cs.all (·.eval z) else cs.any (·.eval z))
        (compRestr ρ₁ ρ₂) r →
      r ≤ (canonDT F ρ₂).depth := by
    intro ρ₂ hnot
    by_contra hlt
    have hle : (canonDT F ρ₂).depth ≤ r := by omega
    apply hnot
    cases isAnd
    · refine ⟨canonDT F ρ₂, hle, fun x => ?_⟩
      rw [canonDT_eval, hF_eval]
      simp only [Bool.false_eq_true, ↓reduceIte, applyRestr_compRestr]
    · refine ⟨(canonDT F ρ₂).map (! ·), by simpa [DT.depth_map] using hle, fun x => ?_⟩
      rw [DT.eval_map, canonDT_eval, hF_eval]
      simp only [↓reduceIte, Bool.not_not, applyRestr_compRestr]
  exact le_trans (restrProb_mono hq0 hq1 himp)
    (hastad14_single_switching_lemma hr hF_kdnf hr hq0 hq_le)

open Classical in
/-- **Iterated Switching Lemma for `DMFormula` under `R(p, q)` (Rossman Lemma 7.3):**
For any De Morgan formula `φ` with `φ.acDepth none ≤ d`, `1 ≤ r`, `0 ≤ q₁ ≤ 1 / (96 * r)`,
and valid initial biased restriction parameters `(p, q₀)`,
`Pr_{ρ ~ R(p, q₀ * q₁ ^ d)}[¬ HasDTDepth φ.eval ρ r] ≤ (2 * φ.leafSize - 1) * 2 * (24 * q₁ * r / (1 - q₁)) ^ r`. -/
theorem dm_iterated_switching {m r : Nat} (hr : 1 ≤ r) {p q₀ q₁ : ℚ}
    (hq₀0 : 0 ≤ q₀) (hlo : q₀ / 2 ≤ p) (hhi : p + q₀ / 2 ≤ 1)
    (hq₁0 : 0 ≤ q₁) (hq₁_le : q₁ ≤ 1 / (96 * (r : ℚ))) :
    ∀ (d : Nat) (φ : DMFormula m), φ.acDepth none ≤ d →
      biasedRestrProb p (q₀ * q₁ ^ d) (fun ρ => ¬ HasDTDepth φ.eval ρ r) ≤
        ((2 * φ.leafSize - 1 : Nat) : ℚ) * (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r) := by
  have hq₁_half : q₁ ≤ 1 / 2 := by
    have h1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
    have h2 : 1 / (96 * (r : ℚ)) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hq₁1 : q₁ ≤ 1 := by linarith
  have hε0 : 0 ≤ 2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r := by
    have h1q : 0 < 1 - q₁ := by linarith
    positivity
  let ε : ℚ := 2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r
  intro d
  induction d with
  | zero =>
      intro φ hd
      have hhas : ∀ ρ : Restr m, HasDTDepth φ.eval ρ r := by
        intro ρ
        cases φ with
        | const b => exact ⟨.leaf b, Nat.zero_le r, fun _ => rfl⟩
        | «lit» v pos =>
            cases hρv : ρ v with
            | some b =>
                refine ⟨.leaf (if pos then b else !b), Nat.zero_le r, fun x => ?_⟩
                simp [DT.eval, DMFormula.eval, applyRestr, hρv]
            | none =>
                refine ⟨.branch v (.leaf (!pos)) (.leaf pos), by simpa [DT.depth] using hr, fun x => ?_⟩
                simp only [DT.eval, DMFormula.eval, applyRestr, hρv, Option.getD_none]
                cases x v <;> cases pos <;> rfl
        | and _ _ => simp [DMFormula.acDepth] at hd
        | or _ _ => simp [DMFormula.acDepth] at hd
      have hzero : biasedRestrProb p (q₀ * q₁ ^ 0) (fun ρ => ¬ HasDTDepth φ.eval ρ r) = 0 := by
        unfold biasedRestrProb
        exact Finset.sum_eq_zero fun ρ _ => by simp [hhas ρ]
      rw [hzero]; positivity
  | succ d ih =>
      intro φ hd
      have hqd0 : 0 ≤ q₀ * q₁ ^ d := mul_nonneg hq₀0 (pow_nonneg hq₁0 d)
      have hqd_le : q₀ * q₁ ^ d ≤ q₀ := mul_le_of_le_one_right hq₀0 (pow_le_one₀ hq₁0 hq₁1)
      have hw_nn : ∀ ρ₁ : Restr m, 0 ≤ biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ :=
        biasedRestrWeight_nonneg hqd0 (by linarith) (by linarith)
      have hstep_eq : q₀ * q₁ ^ (d + 1) = (q₀ * q₁ ^ d) * q₁ := by rw [pow_succ]; ring
      rw [hstep_eq]
      by_cases hdle : φ.acDepth none ≤ d
      · -- Already depth `≤ d`: preserve `HasDTDepth` through the last restriction step.
        have hprob : biasedRestrProb p ((q₀ * q₁ ^ d) * q₁) (fun ρ => ¬ HasDTDepth φ.eval ρ r) ≤
            biasedRestrProb p (q₀ * q₁ ^ d) (fun ρ => ¬ HasDTDepth φ.eval ρ r) := by
          unfold biasedRestrProb
          have hrew := (biasedRestr_comp_sum p (q₀ * q₁ ^ d) q₁
            (fun ρ => if ¬ HasDTDepth φ.eval ρ r then (1 : ℚ) else 0)).symm
          simp only [mul_ite, mul_one, mul_zero] at hrew
          rw [hrew]
          apply Finset.sum_le_sum
          intro ρ₁ _
          by_cases h1 : HasDTDepth φ.eval ρ₁ r
          · simp only [h1, not_true_eq_false, ↓reduceIte]
            have h0 : (∑ ρ₂ : Restr m, if ¬ HasDTDepth φ.eval (compRestr ρ₁ ρ₂) r
                then restrWeight q₁ ρ₂ else 0) = 0 :=
              Finset.sum_eq_zero fun ρ₂ _ => by simp [hasDTDepth_comp h1]
            rw [h0, mul_zero]
          · simp only [h1, not_false_eq_true, ↓reduceIte]
            have hle1 : (∑ ρ₂ : Restr m, if ¬ HasDTDepth φ.eval (compRestr ρ₁ ρ₂) r
                then restrWeight q₁ ρ₂ else 0) ≤ 1 := by
              rw [← sum_restrWeight (n := m) q₁]
              apply Finset.sum_le_sum; intro ρ₂ _
              split_ifs <;> linarith [restrWeight_nonneg hq₁0 hq₁1 ρ₂]
            exact mul_le_of_le_one_right (hw_nn ρ₁) hle1
        exact le_trans hprob (ih φ hdle)
      · -- Exact depth `d + 1`: collect the top same-polarity cluster `cs` and switch!
        have hcluster_step : ∀ (isAnd : Bool),
            2 ≤ (collectCluster isAnd φ).length →
            (∀ c ∈ collectCluster isAnd φ, c.acDepth none ≤ d) →
            biasedRestrProb p ((q₀ * q₁ ^ d) * q₁) (fun ρ => ¬ HasDTDepth φ.eval ρ r) ≤
              ((2 * φ.leafSize - 1 : Nat) : ℚ) * ε := by
          intro isAnd hlen2 hcd
          let cs := collectCluster isAnd φ
          have hsp := collectCluster_spec isAnd φ
          have hfeq : φ.eval = fun z => if isAnd then cs.all (·.eval z) else cs.any (·.eval z) :=
            funext fun z => (hsp.2.2.1 z).symm
          have hrew := (biasedRestr_comp_sum p (q₀ * q₁ ^ d) q₁
            (fun ρ => if ¬ HasDTDepth φ.eval ρ r then (1 : ℚ) else 0)).symm
          simp only [mul_ite, mul_one, mul_zero] at hrew
          have hsplit : biasedRestrProb p ((q₀ * q₁ ^ d) * q₁) (fun ρ => ¬ HasDTDepth φ.eval ρ r) ≤
              (∑ c ∈ cs.toFinset, biasedRestrProb p (q₀ * q₁ ^ d) (fun ρ₁ => ¬ HasDTDepth c.eval ρ₁ r)) +
              ε := by
            unfold biasedRestrProb
            rw [hrew]
            have hbound_inner : ∀ ρ₁ : Restr m,
                biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ *
                  (∑ ρ₂ : Restr m, if ¬ HasDTDepth φ.eval (compRestr ρ₁ ρ₂) r
                    then restrWeight q₁ ρ₂ else 0) ≤
                (∑ c ∈ cs.toFinset, if ¬ HasDTDepth c.eval ρ₁ r
                  then biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ else 0) +
                biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ * ε := by
              intro ρ₁
              by_cases hall : ∀ c ∈ cs, HasDTDepth c.eval ρ₁ r
              · have hsw := dm_cluster_switch_prob hr hq₁0 hq₁_le isAnd cs ρ₁ hall
                rw [← hfeq] at hsw
                have hnonneg : 0 ≤ ∑ c ∈ cs.toFinset, if ¬ HasDTDepth c.eval ρ₁ r
                    then biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ else 0 :=
                  Finset.sum_nonneg fun c _ => by split_ifs <;> linarith [hw_nn ρ₁]
                have hle : biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ *
                    restrProb q₁ (fun ρ₂ => ¬ HasDTDepth φ.eval (compRestr ρ₁ ρ₂) r) ≤
                    biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ * ε :=
                  mul_le_mul_of_nonneg_left hsw (hw_nn ρ₁)
                unfold restrProb at hle; linarith
              · push Not at hall
                obtain ⟨c₀, hc₀, hnc₀⟩ := hall
                have hle1 : (∑ ρ₂ : Restr m, if ¬ HasDTDepth φ.eval (compRestr ρ₁ ρ₂) r
                    then restrWeight q₁ ρ₂ else 0) ≤ 1 := by
                  rw [← sum_restrWeight (n := m) q₁]
                  apply Finset.sum_le_sum; intro ρ₂ _
                  split_ifs <;> linarith [restrWeight_nonneg hq₁0 hq₁1 ρ₂]
                have h1 : biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ * _ ≤
                    biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ :=
                  mul_le_of_le_one_right (hw_nn ρ₁) hle1
                have h2 : biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ ≤
                    ∑ c ∈ cs.toFinset, if ¬ HasDTDepth c.eval ρ₁ r
                      then biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ else 0 := by
                  calc biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁
                      = (if ¬ HasDTDepth c₀.eval ρ₁ r then biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ else 0) := by
                        simp [hnc₀]
                    _ ≤ _ := Finset.single_le_sum
                        (f := fun c => if ¬ HasDTDepth c.eval ρ₁ r
                          then biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ else 0)
                        (fun c _ => by split_ifs <;> linarith [hw_nn ρ₁])
                        (List.mem_toFinset.mpr hc₀)
                have h3 : 0 ≤ biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ * ε := mul_nonneg (hw_nn ρ₁) hε0
                linarith
            calc ∑ ρ₁ : Restr m, biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ * _
                ≤ ∑ ρ₁ : Restr m, ((∑ c ∈ cs.toFinset, if ¬ HasDTDepth c.eval ρ₁ r
                    then biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ else 0) +
                    biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ * ε) :=
                  Finset.sum_le_sum fun ρ₁ _ => hbound_inner ρ₁
              _ = (∑ c ∈ cs.toFinset, ∑ ρ₁ : Restr m, if ¬ HasDTDepth c.eval ρ₁ r
                    then biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁ else 0) +
                  (∑ ρ₁ : Restr m, biasedRestrWeight p (q₀ * q₁ ^ d) ρ₁) * ε := by
                  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul]
              _ = _ := by rw [sum_biasedRestrWeight, one_mul]
          have hsum_ih : ∑ c ∈ cs.toFinset,
                biasedRestrProb p (q₀ * q₁ ^ d) (fun ρ₁ => ¬ HasDTDepth c.eval ρ₁ r) ≤
              ((2 * φ.leafSize - 2 : Nat) : ℚ) * ε := by
            have hnat : (∑ c ∈ cs.toFinset, (2 * c.leafSize - 1)) ≤ 2 * φ.leafSize - 2 := by
              have hle_list : ∀ xs : List (DMFormula m),
                  (∑ c ∈ xs.toFinset, (2 * c.leafSize - 1)) ≤
                    (xs.map fun c => 2 * c.leafSize - 1).sum := by
                intro xs; induction xs with
                | nil => simp
                | cons a t iht =>
                    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
                    by_cases ha : a ∈ t.toFinset
                    · rw [Finset.insert_eq_of_mem ha]; omega
                    · rw [Finset.sum_insert ha]; omega
              have hlist_sum : ∀ xs : List (DMFormula m),
                  (xs.map fun c => 2 * c.leafSize - 1).sum + xs.length =
                    2 * (xs.map DMFormula.leafSize).sum := by
                intro xs; induction xs with
                | nil => simp
                | cons a t iht => have := dmLeafSize_pos a; simp; omega
              have h1 := hle_list cs
              have h2 := hlist_sum cs
              rw [hsp.2.1] at h2
              dsimp only [cs] at h1 h2 ⊢
              omega
            calc ∑ c ∈ cs.toFinset, biasedRestrProb p (q₀ * q₁ ^ d) (fun ρ₁ => ¬ HasDTDepth c.eval ρ₁ r)
                ≤ ∑ c ∈ cs.toFinset, ((2 * c.leafSize - 1 : Nat) : ℚ) * ε :=
                  Finset.sum_le_sum fun c hc => ih c (hcd c (List.mem_toFinset.mp hc))
              _ = ((∑ c ∈ cs.toFinset, (2 * c.leafSize - 1) : Nat) : ℚ) * ε := by
                  rw [← Finset.sum_mul, Nat.cast_sum]
              _ ≤ ((2 * φ.leafSize - 2 : Nat) : ℚ) * ε :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hε0
          have hpos : 2 ≤ φ.leafSize := by
            have h1 : cs.length ≤ (cs.map DMFormula.leafSize).sum := by
              have aux : ∀ xs : List (DMFormula m), xs.length ≤ (xs.map DMFormula.leafSize).sum := by
                intro xs; induction xs with
                | nil => simp
                | cons a t iht => have := dmLeafSize_pos a; simp; omega
              exact aux cs
            rw [hsp.2.1] at h1; dsimp only [cs] at h1; omega
          have hcast : ((2 * φ.leafSize - 2 : Nat) : ℚ) + 1 = ((2 * φ.leafSize - 1 : Nat) : ℚ) := by
            have : (2 * φ.leafSize - 2) + 1 = 2 * φ.leafSize - 1 := by omega
            exact_mod_cast this
          calc biasedRestrProb p ((q₀ * q₁ ^ d) * q₁) (fun ρ => ¬ HasDTDepth φ.eval ρ r)
              ≤ ((2 * φ.leafSize - 2 : Nat) : ℚ) * ε + ε := by linarith
            _ = (((2 * φ.leafSize - 2 : Nat) : ℚ) + 1) * ε := by ring
            _ = ((2 * φ.leafSize - 1 : Nat) : ℚ) * ε := by rw [hcast]
        cases φ with
        | const _ => simp [DMFormula.acDepth] at hdle
        | «lit» _ _ => simp [DMFormula.acDepth] at hdle
        | and l r =>
            apply hcluster_step true
            · have hl1 := List.length_pos_of_ne_nil (collectCluster_spec true l).1
              have hr1 := List.length_pos_of_ne_nil (collectCluster_spec true r).1
              simp only [collectCluster, ↓reduceIte, List.length_append]; omega
            · intro c hc
              have hsp := (collectCluster_spec true (.and l r)).2.2.2 c hc
              have htop : (DMFormula.and l r).acDepth none =
                  1 + (DMFormula.and l r).acDepth (some true) := by simp [DMFormula.acDepth]
              omega
        | or l r =>
            apply hcluster_step false
            · have hl1 := List.length_pos_of_ne_nil (collectCluster_spec false l).1
              have hr1 := List.length_pos_of_ne_nil (collectCluster_spec false r).1
              simp only [collectCluster, Bool.false_eq_true, ↓reduceIte, List.length_append]; omega
            · intro c hc
              have hsp := (collectCluster_spec false (.or l r)).2.2.2 c hc
              have htop : (DMFormula.or l r).acDepth none =
                  1 + (DMFormula.or l r).acDepth (some false) := by simp [DMFormula.acDepth]
              omega

/-- Input-XOR shift of a `DMFormula`: negates literals on coordinates where `I e = true`. -/
def dmXor {m : Nat} (I : Assignment m) : DMFormula m → DMFormula m
  | .const b => .const b
  | .lit e pos => .lit e (if I e then !pos else pos)
  | .and l r => .and (dmXor I l) (dmXor I r)
  | .or l r => .or (dmXor I l) (dmXor I r)

/-- `dmXor` preserves `leafSize`, preserves `acDepth`, and shifts evaluation by `xor · I`. -/
theorem dmXor_spec {m : Nat} (I : Assignment m) (φ : DMFormula m) :
    (dmXor I φ).leafSize = φ.leafSize ∧
    (∀ p, (dmXor I φ).acDepth p = φ.acDepth p) ∧
    (∀ z, (dmXor I φ).eval z = φ.eval (fun e => xor (z e) (I e))) := by
  induction φ with
  | const _ => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | «lit» e pos =>
      refine ⟨rfl, fun _ => rfl, fun z => ?_⟩
      simp only [dmXor, DMFormula.eval]
      cases I e <;> cases pos <;> cases z e <;> rfl
  | and l r ihl ihr =>
      exact ⟨by simp [dmXor, DMFormula.leafSize, ihl.1, ihr.1],
        fun p => by simp [dmXor, DMFormula.acDepth, ihl.2.1, ihr.2.1],
        fun z => by simp [dmXor, DMFormula.eval, ihl.2.2 z, ihr.2.2 z]⟩
  | or l r ihl ihr =>
      exact ⟨by simp [dmXor, DMFormula.leafSize, ihl.1, ihr.1],
        fun p => by simp [dmXor, DMFormula.acDepth, ihl.2.1, ihr.2.1],
        fun z => by simp [dmXor, DMFormula.eval, ihl.2.2 z, ihr.2.2 z]⟩

/-! ## Section 5: Smallness Lemma and Unconditional Discharge of `RossmanBoundedDepthDistConnLB` -/

/-- Restricted gate pathset `B^Γ_{G, H, y}` (Rossman Lemma 7.5): tuples `x` such that every edge of
`pathEdges G x` is live for `f` under `pathRestr Γ (G ∪ H) (coordSwap G.verts x y)`. -/
noncomputable def slicePathset {k W : Nat} (Γ : Assignment (k * W * W))
    (f : Assignment (k * W * W) → Bool) (G H : PatternGraph k) (y : PathTuple k W) :
    CylPathset k W := by
  classical
  exact Finset.univ.filter fun x =>
    pathEdges G x ⊆ liveCoords f (pathRestr Γ (G ∪ H) (coordSwap G.verts x y))

/-- Membership characterization for `slicePathset`. -/
@[simp] theorem mem_slicePathset_iff {k W : Nat} {Γ : Assignment (k * W * W)}
    {f : Assignment (k * W * W) → Bool} {G H : PatternGraph k} {y x : PathTuple k W} :
    x ∈ slicePathset Γ f G H y ↔
      pathEdges G x ⊆ liveCoords f (pathRestr Γ (G ∪ H) (coordSwap G.verts x y)) := by
  unfold slicePathset; simp

/-- When `G` and `H` have disjoint vertex sets, `pathEdges (G ∪ H) (coordSwap G.verts x y)` equals
`pathEdges G x ∪ pathEdges H y`. -/
private theorem pathEdges_union_coordSwap {k W : Nat} {G H : PatternGraph k}
    (hdisj : Disjoint G.verts H.verts) (x y : PathTuple k W) :
    pathEdges (G ∪ H) (coordSwap G.verts x y) = pathEdges G x ∪ pathEdges H y := by
  ext e
  simp only [pathEdges, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases hi with hiG | hiH
    · left
      refine ⟨i, hiG, ?_⟩
      rw [coordSwap_of_mem (mem_verts_iff.mpr ⟨i, hiG, Or.inl rfl⟩),
        coordSwap_of_mem (mem_verts_iff.mpr ⟨i, hiG, Or.inr rfl⟩)]
    · right
      refine ⟨i, hiH, ?_⟩
      have h1 : i.castSucc ∉ G.verts :=
        Finset.disjoint_right.mp hdisj (mem_verts_iff.mpr ⟨i, hiH, Or.inl rfl⟩)
      have h2 : i.succ ∉ G.verts :=
        Finset.disjoint_right.mp hdisj (mem_verts_iff.mpr ⟨i, hiH, Or.inr rfl⟩)
      rw [coordSwap_of_notMem h1, coordSwap_of_notMem h2]
  · rintro (⟨i, hiG, rfl⟩ | ⟨i, hiH, rfl⟩)
    · refine ⟨i, Or.inl hiG, ?_⟩
      rw [coordSwap_of_mem (mem_verts_iff.mpr ⟨i, hiG, Or.inl rfl⟩),
        coordSwap_of_mem (mem_verts_iff.mpr ⟨i, hiG, Or.inr rfl⟩)]
    · refine ⟨i, Or.inr hiH, ?_⟩
      have h1 : i.castSucc ∉ G.verts :=
        Finset.disjoint_right.mp hdisj (mem_verts_iff.mpr ⟨i, hiH, Or.inl rfl⟩)
      have h2 : i.succ ∉ G.verts :=
        Finset.disjoint_right.mp hdisj (mem_verts_iff.mpr ⟨i, hiH, Or.inr rfl⟩)
      rw [coordSwap_of_notMem h1, coordSwap_of_notMem h2]

/-- `slicePathset Γ f G H y` depends only on `G.verts` whenever `Disjoint G.verts H.verts`. -/
theorem dependsOn_slicePathset {k W : Nat} (Γ : Assignment (k * W * W))
    (f : Assignment (k * W * W) → Bool) {G H : PatternGraph k}
    (hdisj : Disjoint G.verts H.verts) (y : PathTuple k W) :
    DependsOn G.verts (slicePathset Γ f G H y) := by
  intro x₁ x₂ hx
  have hpeG : pathEdges G x₁ = pathEdges G x₂ := by
    unfold pathEdges; apply Finset.image_congr; intro i hi; dsimp only
    rw [hx i.castSucc (mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩),
      hx i.succ (mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩)]
  have hpr : pathRestr Γ (G ∪ H) (coordSwap G.verts x₁ y) =
      pathRestr Γ (G ∪ H) (coordSwap G.verts x₂ y) := by
    funext e; simp [pathRestr, pathEdges_union_coordSwap hdisj, hpeG]
  simp only [mem_slicePathset_iff, hpeG, hpr]

/-- Set of XOR shifts supported on `pathEdges H y`. -/
private def shiftSet {k W : Nat} (H : PatternGraph k) (y : PathTuple k W) :
    Finset (Assignment (k * W * W)) :=
  Finset.univ.filter fun I => ∀ e, e ∉ pathEdges H y → I e = false

/-- Cardinality of `shiftSet H y` is at most `2 ^ k`. -/
private theorem card_shiftSet_le {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W)
    (H : PatternGraph k) (y : PathTuple k W) :
    (shiftSet H y).card ≤ 2 ^ k := by
  let E := pathEdges H y
  let emb : (E → Bool) → Assignment (k * W * W) := fun g e => if he : e ∈ E then g ⟨e, he⟩ else false
  have hinj : Function.Injective emb := fun g₁ g₂ h => funext fun ⟨e, he⟩ => by
    have := congrFun h e; simpa [emb, he] using this
  have hsub : shiftSet H y ⊆ Finset.univ.image emb := by
    intro I hI
    have h0 := (Finset.mem_filter.mp hI).2
    refine Finset.mem_image.mpr ⟨fun e => I e.val, Finset.mem_univ _, funext fun e => ?_⟩
    by_cases he : e ∈ E
    · simp [emb, he]
    · simp [emb, he, h0 e he]
  have hcard : (Finset.univ.image emb).card = 2 ^ E.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
  have hEk : E.card ≤ k := by
    dsimp only [E]; rw [card_pathEdges hk hW]
    simpa using Finset.card_le_univ H
  calc (shiftSet H y).card ≤ 2 ^ E.card := hcard ▸ Finset.card_le_card hsub
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hEk

open Classical in
/-- **Preliminary Critical-Pathset Bound (Rossman Lemma 7.5):**
Under `Γ ~ prodWeight (W⁻¹)`, the probability that `slicePathset Γ φ.eval G H y` is `G`-critical
is at most `4 * 2 ^ k * φ.leafSize * 2 * (24 * q₁ * r / (1 - q₁)) ^ r`. -/
theorem pre_main_rest_prob_le {k W u r d a : Nat} (hk : 1 ≤ k) (hW : 2 ≤ W) (hu : 2 ≤ u)
    (hr : 1 ≤ r) (hα : a * d * k ≤ u / 2)
    (hconc_half : 4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2) ≤ 1 / 2)
    (hgap : k * (k + r) + 2 ≤ u / 2)
    {G H : PatternGraph k} (_hGne : G.Nonempty) (hdisj : Disjoint G.verts H.verts)
    (y : PathTuple k W) (φ : DMFormula (k * W * W)) (hdep : φ.acDepth none ≤ d)
    (hq₁_le : (2 : ℚ)⁻¹ ^ a ≤ 1 / (96 * (r : ℚ))) :
    let p : ℚ := (W : ℚ)⁻¹
    let q₁ : ℚ := (2 : ℚ)⁻¹ ^ a
    let m : ℚ := (W : ℚ) * (2 : ℚ)⁻¹ ^ u
    prodProb p (fun Γ => IsCritical m G (slicePathset Γ φ.eval G H y)) ≤
      4 * (2 : ℚ) ^ k * (φ.leafSize : ℚ) * (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r) := by
  intro p q₁ m
  have hW1 : 1 ≤ W := by omega
  let q : ℚ := (W : ℚ)⁻¹ * (2 : ℚ)⁻¹ ^ (a * d)
  have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
  have hp_half : p ≤ 1 / 2 := by
    have hW2 : (2 : ℚ) ≤ W := by exact_mod_cast hW
    dsimp only [p]; rw [inv_eq_one_div]
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hp1 : p ≤ 1 := by linarith
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq_le_p : q ≤ p := by
    have h1 : (2 : ℚ)⁻¹ ^ (a * d) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc q = p * (2 : ℚ)⁻¹ ^ (a * d) := rfl
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left h1 hp0
      _ = p := mul_one p
  have hq1 : q ≤ 1 := le_trans hq_le_p hp1
  let ε : ℚ := 2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r
  let C (Γ X : Assignment (k * W * W)) : CylPathset k W :=
    (canonSlice hW1 G.verts (slicePathset Γ φ.eval G H y)).filter fun x =>
      ∀ e ∈ pathEdges G x, X e = true
  -- Deterministic key step: `2^(u/2)/2 < |C Γ X|` implies some `I ∈ shiftSet H y` fails `HasDTDepth`.
  have hdet : ∀ (Γ X : Assignment (k * W * W)),
      (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ) →
      ∃ I ∈ shiftSet H y, ¬ HasDTDepth (dmXor I φ).eval (pairRestr Γ X) r := by
    intro Γ X hbig
    by_contra hall
    push Not at hall
    let L : Finset (Fin (k * W * W)) :=
      (shiftSet H y).biUnion fun I => liveCoords (dmXor I φ).eval (pairRestr Γ X)
    -- Every `x ∈ C Γ X` has `pathEdges G x ⊆ L`.
    have hpe_sub_L : ∀ x ∈ C Γ X, pathEdges G x ⊆ L := by
      intro x hx e he
      have hxS := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hxX := (Finset.mem_filter.mp hx).2
      have hlive := mem_liveCoords_iff.mp ((mem_slicePathset_iff.mp hxS) he)
      obtain ⟨_, z, hne⟩ := hlive
      let I : Assignment (k * W * W) := fun e' =>
        if e' ∈ pathEdges H y then xor (z e') (Γ e') else false
      have hI : I ∈ shiftSet H y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' => by simp [I, he']⟩
      refine Finset.mem_biUnion.mpr ⟨I, hI, mem_liveCoords_iff.mpr ⟨?_, ?_⟩⟩
      · simp [pairRestr, hxX e he]
      · let z' : Assignment (k * W * W) := fun e' => if e' ∈ pathEdges G x then z e' else Γ e'
        refine ⟨z', ?_⟩
        have hdisjE : Disjoint (pathEdges G x) (pathEdges H y) := by
          rw [Finset.disjoint_left]
          intro e' h1 h2
          obtain ⟨i, hiG, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, hjH, hEq⟩ := Finset.mem_image.mp h2
          obtain ⟨hji, _, _⟩ := edgeIdx_inj hk hW1 hEq
          subst hji
          exact Finset.disjoint_left.mp hdisj
            (mem_verts_iff.mpr ⟨j, hiG, Or.inl rfl⟩) (mem_verts_iff.mpr ⟨j, hjH, Or.inl rfl⟩)
        have hagree : ∀ b : Bool,
            (dmXor I φ).eval (applyRestr (pairRestr Γ X) (Function.update z' e b)) =
              φ.eval (applyRestr (pathRestr Γ (G ∪ H) (coordSwap G.verts x y))
                (Function.update z e b)) := by
          intro b
          rw [(dmXor_spec I φ).2.2]
          congr 1; funext e'
          have hpu := pathEdges_union_coordSwap hdisj x y
          by_cases hG' : e' ∈ pathEdges G x
          · have hH' : e' ∉ pathEdges H y := Finset.disjoint_left.mp hdisjE hG'
            have hX' : X e' = true := hxX e' hG'
            by_cases heq : e' = e
            · subst heq
              simp [I, hH', applyRestr, pairRestr, pathRestr, hpu, hG', hX']
            · simp [I, z', hH', applyRestr, pairRestr, pathRestr, hpu, hG', hX',
                Function.update_of_ne heq]
          · have heq : e' ≠ e := fun h => hG' (h ▸ he)
            by_cases hH' : e' ∈ pathEdges H y
            · have hleft : applyRestr (pairRestr Γ X) (Function.update z' e b) e' = Γ e' := by
                simp only [applyRestr, pairRestr, Function.update_of_ne heq, z', hG', ↓reduceIte]
                cases X e' <;> rfl
              rw [hleft]
              simp only [I, hH', ↓reduceIte, applyRestr, pathRestr, hpu, Finset.mem_union,
                or_true, Option.getD_none, Function.update_of_ne heq]
              cases z e' <;> cases Γ e' <;> rfl
            · have hleft : applyRestr (pairRestr Γ X) (Function.update z' e b) e' = Γ e' := by
                simp only [applyRestr, pairRestr, Function.update_of_ne heq, z', hG', ↓reduceIte]
                cases X e' <;> rfl
              rw [hleft]
              simp [I, hH', applyRestr, pathRestr, hpu, hG']
        rw [hagree false, hagree true]; exact hne
    -- Bound `|L| ≤ 2 ^ (k + r)` and inject `C Γ X` into `G → L`.
    have hL_le : L.card ≤ 2 ^ (k + r) := by
      calc L.card ≤ ∑ I ∈ shiftSet H y, (liveCoords (dmXor I φ).eval (pairRestr Γ X)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _I ∈ shiftSet H y, 2 ^ r :=
            Finset.sum_le_sum fun I hI => card_liveCoords_le_of_hasDTDepth (hall I hI)
        _ = (shiftSet H y).card * 2 ^ r := by simp
        _ ≤ 2 ^ k * 2 ^ r := Nat.mul_le_mul_right _ (card_shiftSet_le hk hW1 H y)
        _ = 2 ^ (k + r) := (Nat.pow_add 2 k r).symm
    let enc : PathTuple k W → (G → Fin (k * W * W)) := fun x i =>
      edgeIdx i.val (x i.val.castSucc) (x i.val.succ)
    have henc_inj : Set.InjOn enc (C Γ X) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have h10 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
      have h20 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
      funext v
      by_cases hv : v ∈ G.verts
      · obtain ⟨i, hiG, hvi⟩ := mem_verts_iff.mp hv
        have hei := congrFun hEq ⟨i, hiG⟩
        obtain ⟨_, ha, hb⟩ := edgeIdx_inj hk hW1 hei
        rcases hvi with rfl | rfl <;> [exact ha; exact hb]
      · exact (h10 v hv).trans (h20 v hv).symm
    have hsub_enc : (C Γ X).image enc ⊆ Finset.univ.filter (fun g : G → Fin (k * W * W) => ∀ i, g i ∈ L) := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hpe_sub_L x hx (Finset.mem_image_of_mem _ i.property)⟩
    have htarget_card : (Finset.univ.filter (fun g : G → Fin (k * W * W) => ∀ i, g i ∈ L)).card =
        L.card ^ G.card := by
      let f : (G → L) → (G → Fin (k * W * W)) := fun g i => (g i).val
      have hfinj : Function.Injective f := fun g₁ g₂ h => funext fun i => Subtype.ext (congrFun h i)
      have heq : Finset.univ.filter (fun g : G → Fin (k * W * W) => ∀ i, g i ∈ L) = Finset.univ.image f := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨fun i => ⟨g i, h i⟩, rfl⟩, fun ⟨g', hg'⟩ i => by subst hg'; exact (g' i).property⟩
      rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_coe]
    have hGk : G.card ≤ k := by simpa using Finset.card_le_univ G
    have hC_le : (C Γ X).card ≤ 2 ^ (k * (k + r)) := by
      calc (C Γ X).card = ((C Γ X).image enc).card := (Finset.card_image_of_injOn henc_inj).symm
        _ ≤ L.card ^ G.card := htarget_card ▸ Finset.card_le_card hsub_enc
        _ ≤ (2 ^ (k + r)) ^ G.card := Nat.pow_le_pow_left hL_le _
        _ = 2 ^ ((k + r) * G.card) := (Nat.pow_mul 2 (k + r) G.card).symm
        _ ≤ 2 ^ (k * (k + r)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hC_q : ((C Γ X).card : ℚ) ≤ (2 : ℚ) ^ (u / 2) / 2 := by
      have hnat : 2 * (C Γ X).card ≤ 2 ^ (u / 2) := by
        calc 2 * (C Γ X).card ≤ 2 * 2 ^ (k * (k + r)) := Nat.mul_le_mul_left 2 hC_le
          _ = 2 ^ (k * (k + r) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (u / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hq' : 2 * ((C Γ X).card : ℚ) ≤ (2 : ℚ) ^ (u / 2) := by exact_mod_cast hnat
      linarith
    linarith
  -- Step 1: Chebyshev + Markov over `(Γ, X)`.
  have hmarkov : (1 / 2 : ℚ) * prodProb p (fun Γ => IsCritical m G (slicePathset Γ φ.eval G H y)) ≤
      ∑ Γ : Assignment (k * W * W), ∑ X : Assignment (k * W * W),
        prodWeight p Γ * prodWeight q X *
          (if (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ) then (1 : ℚ) else 0) := by
    unfold prodProb
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Γ _
    have hwΓ := prodWeight_nonneg hp0 hp1 Γ
    by_cases hcr : IsCritical m G (slicePathset Γ φ.eval G H y)
    · simp only [hcr, ↓reduceIte]
      have hcheb := le_trans (critical_chebyshev_conc hk hW1 hu hα hcr) hconc_half
      have hcompl : 1 - prodProb q (fun X => ((C Γ X).card : ℚ) ≤ (2 : ℚ) ^ (u / 2) / 2) =
          prodProb q (fun X => (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ)) := by
        unfold prodProb
        rw [← sum_prodWeight (M := k * W * W) q, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro X _
        by_cases h : ((C Γ X).card : ℚ) ≤ (2 : ℚ) ^ (u / 2) / 2
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      have hhalf : (1 / 2 : ℚ) ≤ prodProb q (fun X => (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ)) := by
        dsimp only [q, C] at hcompl ⊢
        linarith
      calc (1 / 2 : ℚ) * prodWeight p Γ
          = prodWeight p Γ * (1 / 2 : ℚ) := mul_comm _ _
        _ ≤ prodWeight p Γ * prodProb q (fun X => (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ)) :=
            mul_le_mul_of_nonneg_left hhalf hwΓ
        _ = _ := by
            unfold prodProb; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro X _
            split_ifs <;> ring
    · simp only [hcr, ↓reduceIte, mul_zero]
      exact Finset.sum_nonneg fun X _ => by
        have hwX := prodWeight_nonneg hq0 hq1 X
        split_ifs <;> positivity
  -- Step 2: Push forward via `biasedRestr_pair_sum` and apply `dm_iterated_switching`.
  let p' : ℚ := (1 - q) * p + q / 2
  have hlo : p / 2 ≤ p' := by dsimp only [p']; nlinarith
  have hhi : p' + p / 2 ≤ 1 := by dsimp only [p']; nlinarith
  have hq_eq : q = p * q₁ ^ d := by
    dsimp only [q, p, q₁]; rw [← pow_mul]
  have hpush : (∑ Γ : Assignment (k * W * W), ∑ X : Assignment (k * W * W),
        prodWeight p Γ * prodWeight q X *
          (if (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ) then (1 : ℚ) else 0)) ≤
      ∑ I ∈ shiftSet H y, biasedRestrProb p' q (fun ρ => ¬ HasDTDepth (dmXor I φ).eval ρ r) := by
    have hstep1 : (∑ Γ : Assignment (k * W * W), ∑ X : Assignment (k * W * W),
          prodWeight p Γ * prodWeight q X *
            (if (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ) then (1 : ℚ) else 0)) ≤
        ∑ Γ : Assignment (k * W * W), ∑ X : Assignment (k * W * W),
          prodWeight p Γ * prodWeight q X *
            (if ∃ I ∈ shiftSet H y, ¬ HasDTDepth (dmXor I φ).eval (pairRestr Γ X) r then (1 : ℚ) else 0) := by
      apply Finset.sum_le_sum; intro Γ _
      apply Finset.sum_le_sum; intro X _
      have hw := mul_nonneg (prodWeight_nonneg hp0 hp1 Γ) (prodWeight_nonneg hq0 hq1 X)
      by_cases h1 : (2 : ℚ) ^ (u / 2) / 2 < ((C Γ X).card : ℚ)
      · simp only [h1, hdet Γ X h1, ↓reduceIte, le_refl]
      · simp only [h1, ↓reduceIte, mul_zero]; split_ifs <;> linarith
    rw [biasedRestr_pair_sum p q (fun ρ =>
      if ∃ I ∈ shiftSet H y, ¬ HasDTDepth (dmXor I φ).eval ρ r then (1 : ℚ) else 0)] at hstep1
    refine le_trans hstep1 ?_
    unfold biasedRestrProb
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro ρ _
    have hwρ := biasedRestrWeight_nonneg (p := p') hq0 (by linarith) (by linarith) ρ
    by_cases hex : ∃ I ∈ shiftSet H y, ¬ HasDTDepth (dmXor I φ).eval ρ r
    · simp only [hex, ↓reduceIte, mul_one]
      obtain ⟨I₀, hI₀, hnot₀⟩ := hex
      calc biasedRestrWeight p' q ρ
          = (if ¬ HasDTDepth (dmXor I₀ φ).eval ρ r then biasedRestrWeight p' q ρ else 0) := by simp [hnot₀]
        _ ≤ _ := Finset.single_le_sum
            (f := fun I => if ¬ HasDTDepth (dmXor I φ).eval ρ r then biasedRestrWeight p' q ρ else 0)
            (fun I _ => by split_ifs <;> linarith) hI₀
    · simp only [hex, ↓reduceIte, mul_zero]
      exact Finset.sum_nonneg fun I _ => by split_ifs <;> linarith
  have hε0 : 0 ≤ ε := by
    have hq₁_half : q₁ ≤ 1 / 2 := by
      have h1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
      have h2 : 1 / (96 * (r : ℚ)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      dsimp only [q₁]; linarith
    have : 0 < 1 - q₁ := by linarith
    positivity
  have hsum_sw : (∑ I ∈ shiftSet H y, biasedRestrProb p' q (fun ρ => ¬ HasDTDepth (dmXor I φ).eval ρ r)) ≤
      (2 : ℚ) ^ k * (2 * (φ.leafSize : ℚ)) * ε := by
    have heach : ∀ I ∈ shiftSet H y,
        biasedRestrProb p' q (fun ρ => ¬ HasDTDepth (dmXor I φ).eval ρ r) ≤
          (2 * (φ.leafSize : ℚ)) * ε := by
      intro I _
      rw [hq_eq]
      have hsw := dm_iterated_switching hr hp0 hlo hhi hq₁0 hq₁_le d (dmXor I φ)
        (by rw [(dmXor_spec I φ).2.1]; exact hdep)
      rw [(dmXor_spec I φ).1] at hsw
      have hle : ((2 * φ.leafSize - 1 : Nat) : ℚ) ≤ 2 * (φ.leafSize : ℚ) := by
        exact_mod_cast (Nat.sub_le (2 * φ.leafSize) 1)
      exact le_trans hsw (mul_le_mul_of_nonneg_right hle hε0)
    calc ∑ I ∈ shiftSet H y, _
        ≤ ∑ _I ∈ shiftSet H y, (2 * (φ.leafSize : ℚ)) * ε := Finset.sum_le_sum heach
      _ = ((shiftSet H y).card : ℚ) * ((2 * (φ.leafSize : ℚ)) * ε) := by simp
      _ ≤ (2 : ℚ) ^ k * ((2 * (φ.leafSize : ℚ)) * ε) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_shiftSet_le hk hW1 H y) (by positivity)
      _ = (2 : ℚ) ^ k * (2 * (φ.leafSize : ℚ)) * ε := by ring
  linarith

open Classical in
/-- **Main Smallness Lemma (Rossman Lemma 6.6):**
For any pattern graph `K` and formula `φ` of depth `≤ d`, the probability under `Γ ~ prodWeight (W⁻¹)`
that `gatePathset Γ φ.eval K` fails to be `m`-small (`m = W * 2^(-u)`) is at most
`4 * (2 * W) ^ (k + 1) * 2 ^ k * φ.leafSize * 2 * (24 * q₁ * r / (1 - q₁)) ^ r`. -/
theorem main_rest_smallness_prob_le {k W u r d a : Nat} (hk : 1 ≤ k) (hW : 2 ≤ W) (hu : 2 ≤ u)
    (hr : 1 ≤ r) (hα : a * d * k ≤ u / 2)
    (hconc_half : 4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2) ≤ 1 / 2)
    (hgap : k * (k + r) + 2 ≤ u / 2)
    (K : PatternGraph k) (φ : DMFormula (k * W * W)) (hdep : φ.acDepth none ≤ d)
    (hq₁_le : (2 : ℚ)⁻¹ ^ a ≤ 1 / (96 * (r : ℚ))) :
    let p : ℚ := (W : ℚ)⁻¹
    let q₁ : ℚ := (2 : ℚ)⁻¹ ^ a
    let m : ℚ := (W : ℚ) * (2 : ℚ)⁻¹ ^ u
    prodProb p (fun Γ => ¬ IsSmall m K (gatePathset Γ φ.eval K)) ≤
      4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (φ.leafSize : ℚ) *
        (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r) := by
  intro p q₁ m
  have hW1 : 1 ≤ W := by omega
  have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hW1)
  have hresp_verts : ∀ S ⊆ K.verts, IsRespecting K S → (K.restrict S).verts = S := by
    intro S hSsub hSresp
    ext v; constructor
    · intro hv
      obtain ⟨i, hiR, hvi⟩ := mem_verts_iff.mp hv
      have hR := (Finset.mem_filter.mp hiR).2
      rcases hvi with rfl | rfl <;> [exact hR.1; exact hR.2]
    · intro hv
      obtain ⟨i, hiK, hvi⟩ := mem_verts_iff.mp (hSsub hv)
      have hboth : i.castSucc ∈ S ∧ i.succ ∈ S := by
        rcases hvi with rfl | rfl
        · exact ⟨hv, (hSresp i hiK).mp hv⟩
        · exact ⟨(hSresp i hiK).mpr hv, hv⟩
      exact mem_verts_iff.mpr ⟨i, Finset.mem_filter.mpr ⟨hiK, hboth⟩, hvi⟩
  have hresp_union : ∀ S ⊆ K.verts, IsRespecting K S →
      K.restrict S ∪ K.restrict (K.verts \ S) = K := by
    intro S hSsub hSresp
    ext i; simp only [PatternGraph.restrict, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have h1 : i.castSucc ∈ K.verts := mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩
      have h2 : i.succ ∈ K.verts := mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩
      by_cases hs : i.castSucc ∈ S
      · exact Or.inl ⟨hi, hs, (hSresp i hi).mp hs⟩
      · exact Or.inr ⟨hi, ⟨h1, hs⟩, ⟨h2, fun hs2 => hs ((hSresp i hi).mpr hs2)⟩⟩
  -- Deterministic minimal-critical-restriction descent (Rossman Lemma 6.6).
  let CanonY (S : Finset (Fin (k + 1))) : Finset (PathTuple k W) :=
    Finset.univ.filter fun y => ∀ v, v ∉ K.verts \ S → y v = ⟨0, hW1⟩
  let RespS : Finset (Finset (Fin (k + 1))) :=
    K.verts.powerset.filter fun S => IsRespecting K S ∧ (K.restrict S).Nonempty
  have hdescent : ∀ Γ : Assignment (k * W * W),
      ¬ IsSmall m K (gatePathset Γ φ.eval K) →
      ∃ S ∈ RespS, ∃ y ∈ CanonY S,
        IsCritical m (K.restrict S) (slicePathset Γ φ.eval (K.restrict S) (K.restrict (K.verts \ S)) y) := by
    intro Γ hnot
    -- Helper: strong induction on `S.card` from any witness `(S, y)` with `m⁻¹ ^ (K|_S).compCount < density B`.
    have hind : ∀ (c : Nat) (S : Finset (Fin (k + 1))), S.card = c →
        S ⊆ K.verts → IsRespecting K S → ∀ y ∈ CanonY S,
        m⁻¹ ^ (K.restrict S).compCount <
          density (slicePathset Γ φ.eval (K.restrict S) (K.restrict (K.verts \ S)) y) →
        ∃ S' ∈ RespS, ∃ y' ∈ CanonY S',
          IsCritical m (K.restrict S')
            (slicePathset Γ φ.eval (K.restrict S') (K.restrict (K.verts \ S')) y') := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
        intro S hSc hSsub hSresp y hy hdens
        let G := K.restrict S
        let H := K.restrict (K.verts \ S)
        let B := slicePathset Γ φ.eval G H y
        have hGv : G.verts = S := hresp_verts S hSsub hSresp
        have hHv : H.verts = K.verts \ S :=
          hresp_verts (K.verts \ S) Finset.sdiff_subset (fun i hi => by
            simp only [Finset.mem_sdiff, mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩,
              mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩, true_and]
            exact not_congr (hSresp i hi))
        have hdisj : Disjoint G.verts H.verts := by rw [hGv, hHv]; exact Finset.disjoint_sdiff
        have hGH : G ∪ H = K := hresp_union S hSsub hSresp
        have hGne : G.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hcc0 : G.compCount = 0 := by rw [hemp]; simp [PatternGraph.compCount, PatternGraph.verts]
          have hle1 : density B ≤ 1 := density_le_one hW1 B
          rw [hcc0, pow_zero] at hdens
          linarith
        have hdepB : DependsOn G.verts B := dependsOn_slicePathset Γ φ.eval hdisj y
        by_cases hcrit : ∀ T : Finset (Fin (k + 1)), IsRespecting G T → T ⊆ G.verts → T ≠ G.verts →
            condDensity T B ≤ m⁻¹ ^ (G.restrict T).compCount
        · exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSresp, hGne⟩,
            y, hy, ⟨hGne, hdepB, hdens, hcrit⟩⟩
        · push Not at hcrit
          obtain ⟨T, hTrespG, hTsubG, hTneG, hTbig⟩ := hcrit
          have hTsubS : T ⊆ S := hGv ▸ hTsubG
          have hTsubK : T ⊆ K.verts := hTsubS.trans hSsub
          have hTrespK : IsRespecting K T := by
            intro i hiK
            by_cases hiG : i ∈ G
            · exact hTrespG i hiG
            · have hnotS : i.castSucc ∉ S ∧ i.succ ∉ S := by
                have h1 : ¬ (i.castSucc ∈ S ∧ i.succ ∈ S) := fun hb =>
                  hiG (Finset.mem_filter.mpr ⟨hiK, hb⟩)
                have hiff := hSresp i hiK
                exact ⟨fun h => h1 ⟨h, hiff.mp h⟩, fun h => h1 ⟨hiff.mpr h, h⟩⟩
              exact iff_of_false (fun h => hnotS.1 (hTsubS h)) (fun h => hnotS.2 (hTsubS h))
          have hKT_eq : K.restrict T = G.restrict T := by
            ext i; simp only [G, PatternGraph.restrict, Finset.mem_filter]
            exact ⟨fun ⟨hi, h1, h2⟩ => ⟨⟨hi, hTsubS h1, hTsubS h2⟩, h1, h2⟩, fun ⟨⟨hi, _⟩, h⟩ => ⟨hi, h⟩⟩
          obtain ⟨z, hz⟩ := exists_restrict_eq_condDensity hW1 T B
          rw [← hz, ← hKT_eq] at hTbig
          let y' : PathTuple k W := fun v =>
            if v ∈ K.verts \ T then (if v ∈ S then z v else y v) else ⟨0, hW1⟩
          have hy' : y' ∈ CanonY T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp only [y', hv, ↓reduceIte]⟩
          have hsub_sl : restrict T z B ⊆
              slicePathset Γ φ.eval (K.restrict T) (K.restrict (K.verts \ T)) y' := by
            intro x hx
            have hxB := mem_slicePathset_iff.mp (mem_restrict_iff.mp hx)
            rw [hGH] at hxB
            rw [mem_slicePathset_iff, hresp_union T hTsubK hTrespK, hresp_verts T hTsubK hTrespK]
            have hpe_eq : pathEdges K (coordSwap S (coordSwap T x z) y) =
                pathEdges K (coordSwap T x y') := by
              unfold pathEdges; apply Finset.image_congr; intro i hiK; dsimp only
              have hv_eq : ∀ v ∈ K.verts, coordSwap S (coordSwap T x z) y v = coordSwap T x y' v := by
                intro v hvK
                by_cases hvT : v ∈ T
                · simp only [coordSwap, hvT, hTsubS hvT, ↓reduceIte]
                · have hvD : v ∈ K.verts \ T := Finset.mem_sdiff.mpr ⟨hvK, hvT⟩
                  by_cases hvS : v ∈ S <;> simp only [coordSwap, y', hvT, hvS, hvD, ↓reduceIte]
              rw [hv_eq _ (mem_verts_iff.mpr ⟨i, hiK, Or.inl rfl⟩),
                hv_eq _ (mem_verts_iff.mpr ⟨i, hiK, Or.inr rfl⟩)]
            have hpr_eq : pathRestr Γ K (coordSwap G.verts (coordSwap T x z) y) =
                pathRestr Γ K (coordSwap T x y') := by
              rw [hGv]; funext e; simp [pathRestr, hpe_eq]
            rw [← hpr_eq]
            refine Finset.Subset.trans ?_ hxB
            intro e he
            obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp he
            have hiG : i ∈ G := by
              have hT := Finset.mem_filter.mp hiT
              exact Finset.mem_filter.mpr ⟨hT.1, hTsubS hT.2.1, hTsubS hT.2.2⟩
            have hT := (Finset.mem_filter.mp hiT).2
            refine Finset.mem_image.mpr ⟨i, hiG, ?_⟩
            rw [coordSwap_of_mem hT.1, coordSwap_of_mem hT.2]
          have hTlt : T.card < c := by
            rw [← hSc]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsubS, hGv ▸ hTneG⟩)
          exact ih T.card hTlt T rfl hTsubK hTrespK y' hy'
            (lt_of_lt_of_le hTbig (density_mono hsub_sl))
    -- Kick off descent from a violated `K`-respecting `S₀`.
    have hviol : ∃ S₀ : Finset (Fin (k + 1)), IsRespecting K S₀ ∧
        m⁻¹ ^ (K.restrict S₀).compCount < condDensity S₀ (gatePathset Γ φ.eval K) := by
      by_contra hall; push Not at hall
      exact hnot ⟨dependsOn_gatePathset Γ φ.eval K, hall⟩
    obtain ⟨S₀, hS₀resp, hS₀big⟩ := hviol
    let S₁ := S₀ ∩ K.verts
    have hS₁sub : S₁ ⊆ K.verts := Finset.inter_subset_right
    have hS₁resp : IsRespecting K S₁ := fun i hi => by
      simp only [S₁, Finset.mem_inter, mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩,
        mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩, and_true]
      exact hS₀resp i hi
    have hres_eq : K.restrict S₁ = K.restrict S₀ := by
      ext i; simp only [PatternGraph.restrict, S₁, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨hi, h1, h2⟩ => ⟨hi, h1.1, h2.1⟩, fun ⟨hi, h1, h2⟩ =>
        ⟨hi, ⟨h1, mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩⟩, ⟨h2, mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩⟩⟩⟩
    obtain ⟨y₁, hy₁⟩ := exists_restrict_eq_condDensity hW1 S₀ (gatePathset Γ φ.eval K)
    rw [← hy₁, restrict_inter_support (dependsOn_gatePathset Γ φ.eval K) y₁, ← hres_eq] at hS₀big
    let y₁' : PathTuple k W := fun v => if v ∈ K.verts \ S₁ then y₁ v else ⟨0, hW1⟩
    have hy₁' : y₁' ∈ CanonY S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp only [y₁', hv, ↓reduceIte]⟩
    have hsub1 : restrict S₁ y₁ (gatePathset Γ φ.eval K) ⊆
        slicePathset Γ φ.eval (K.restrict S₁) (K.restrict (K.verts \ S₁)) y₁' := by
      intro x hx
      have hxG := mem_gatePathset_iff.mp (mem_restrict_iff.mp hx)
      rw [mem_slicePathset_iff, hresp_union S₁ hS₁sub hS₁resp, hresp_verts S₁ hS₁sub hS₁resp]
      have hpe_eq : pathEdges K (coordSwap S₁ x y₁) = pathEdges K (coordSwap S₁ x y₁') := by
        unfold pathEdges; apply Finset.image_congr; intro i hiK; dsimp only
        have hv_eq : ∀ v ∈ K.verts, coordSwap S₁ x y₁ v = coordSwap S₁ x y₁' v := by
          intro v hvK
          by_cases hv1 : v ∈ S₁
          · simp only [coordSwap, hv1, ↓reduceIte]
          · simp only [coordSwap, y₁', hv1, Finset.mem_sdiff.mpr ⟨hvK, hv1⟩, ↓reduceIte]
        rw [hv_eq _ (mem_verts_iff.mpr ⟨i, hiK, Or.inl rfl⟩),
          hv_eq _ (mem_verts_iff.mpr ⟨i, hiK, Or.inr rfl⟩)]
      have hpr_eq : pathRestr Γ K (coordSwap S₁ x y₁) = pathRestr Γ K (coordSwap S₁ x y₁') := by
        funext e; simp [pathRestr, hpe_eq]
      rw [← hpr_eq]
      refine Finset.Subset.trans ?_ hxG
      intro e he
      obtain ⟨i, hi1, rfl⟩ := Finset.mem_image.mp he
      have h1 := Finset.mem_filter.mp hi1
      refine Finset.mem_image.mpr ⟨i, h1.1, ?_⟩
      rw [coordSwap_of_mem h1.2.1, coordSwap_of_mem h1.2.2]
    exact hind S₁.card S₁ rfl hS₁sub hS₁resp y₁' hy₁' (lt_of_lt_of_le hS₀big (density_mono hsub1))
  -- Union bound over `(S, y) ∈ RespS.sigma CanonY`.
  let Idx := RespS.sigma CanonY
  have hIdx_card : (Idx.card : ℚ) ≤ (2 * (W : ℚ)) ^ (k + 1) := by
    have hResp_le : RespS.card ≤ 2 ^ (k + 1) := by
      calc RespS.card ≤ K.verts.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ K.verts.card := Finset.card_powerset _
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by simpa using Finset.card_le_univ K.verts)
    have hCan_le : ∀ S : Finset (Fin (k + 1)), (CanonY S).card ≤ W ^ (k + 1) := fun S => by
      calc (CanonY S).card ≤ Fintype.card (PathTuple k W) := Finset.card_le_univ _
        _ = W ^ (k + 1) := by simp
    have hnat : Idx.card ≤ (2 * W) ^ (k + 1) := by
      rw [Finset.card_sigma]
      calc ∑ S ∈ RespS, (CanonY S).card
          ≤ ∑ _S ∈ RespS, W ^ (k + 1) := Finset.sum_le_sum fun S _ => hCan_le S
        _ = RespS.card * W ^ (k + 1) := by simp
        _ ≤ 2 ^ (k + 1) * W ^ (k + 1) := Nat.mul_le_mul_right _ hResp_le
        _ = (2 * W) ^ (k + 1) := (Nat.mul_pow 2 W (k + 1)).symm
    exact_mod_cast hnat
  have himp : ∀ Γ, ¬ IsSmall m K (gatePathset Γ φ.eval K) →
      ∃ p ∈ Idx, IsCritical m (K.restrict p.1)
        (slicePathset Γ φ.eval (K.restrict p.1) (K.restrict (K.verts \ p.1)) p.2) := by
    intro Γ hnot
    obtain ⟨S, hS, y, hy, hcr⟩ := hdescent Γ hnot
    exact ⟨⟨S, y⟩, Finset.mem_sigma.mpr ⟨hS, hy⟩, hcr⟩
  have hε0 : 0 ≤ 4 * (2 : ℚ) ^ k * (φ.leafSize : ℚ) * (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r) := by
    have hq₁_half : q₁ ≤ 1 / 2 := by
      have h1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
      have h2 : 1 / (96 * (r : ℚ)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      dsimp only [q₁]; linarith
    have : 0 < 1 - q₁ := by linarith
    positivity
  calc prodProb p (fun Γ => ¬ IsSmall m K (gatePathset Γ φ.eval K))
      ≤ prodProb p (fun Γ => ∃ idx ∈ Idx, IsCritical m (K.restrict idx.1)
          (slicePathset Γ φ.eval (K.restrict idx.1) (K.restrict (K.verts \ idx.1)) idx.2)) :=
        prodProb_mono hp0 hp1 himp
    _ ≤ ∑ idx ∈ Idx, prodProb p (fun Γ => IsCritical m (K.restrict idx.1)
          (slicePathset Γ φ.eval (K.restrict idx.1) (K.restrict (K.verts \ idx.1)) idx.2)) :=
        prodProb_exists_le Idx hp0 hp1 _
    _ ≤ ∑ _idx ∈ Idx, (4 * (2 : ℚ) ^ k * (φ.leafSize : ℚ) *
          (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r)) := by
        apply Finset.sum_le_sum
        intro ⟨S, y⟩ hidx
        have hS := Finset.mem_filter.mp (Finset.mem_sigma.mp hidx).1
        have hSsub : S ⊆ K.verts := Finset.mem_powerset.mp hS.1
        have hGv := hresp_verts S hSsub hS.2.1
        have hHv := hresp_verts (K.verts \ S) Finset.sdiff_subset (fun i hi => by
          simp only [Finset.mem_sdiff, mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩,
            mem_verts_iff.mpr ⟨i, hi, Or.inr rfl⟩, true_and]
          exact not_congr (hS.2.1 i hi))
        have hdisj : Disjoint (K.restrict S).verts (K.restrict (K.verts \ S)).verts := by
          rw [hGv, hHv]; exact Finset.disjoint_sdiff
        exact pre_main_rest_prob_le hk hW hu hr hα hconc_half hgap hS.2.2 hdisj y φ hdep hq₁_le
    _ = (Idx.card : ℚ) * (4 * (2 : ℚ) ^ k * (φ.leafSize : ℚ) *
          (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r)) := by simp
    _ ≤ (2 * (W : ℚ)) ^ (k + 1) * (4 * (2 : ℚ) ^ k * (φ.leafSize : ℚ) *
          (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r)) := mul_le_mul_of_nonneg_right hIdx_card hε0
    _ = 4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (φ.leafSize : ℚ) *
          (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r) := by ring

/-- Elementary exponential growth helper: `2 ^ 16 * t ^ 8 ≤ 2 ^ t` for all `t ≥ 64`. -/
private theorem two_pow_ge_mul_pow_eight {t : Nat} (ht : 64 ≤ t) : 2 ^ 16 * t ^ 8 ≤ 2 ^ t := by
  have hbase : 2 ^ 16 * 64 ^ 8 ≤ 2 ^ 64 := by decide
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
      have hstep : (m + 1) ^ 8 ≤ 2 * m ^ 8 := by
        have h1 : 16 * (m + 1) ≤ 17 * m := by omega
        have h2 : (16 * (m + 1)) ^ 8 ≤ (17 * m) ^ 8 := Nat.pow_le_pow_left h1 8
        have h3 : 17 ^ 8 ≤ 2 * 16 ^ 8 := by decide
        have h4 : 16 ^ 8 * (m + 1) ^ 8 ≤ 16 ^ 8 * (2 * m ^ 8) := by
          calc 16 ^ 8 * (m + 1) ^ 8 = (16 * (m + 1)) ^ 8 := (Nat.mul_pow _ _ 8).symm
            _ ≤ (17 * m) ^ 8 := h2
            _ = 17 ^ 8 * m ^ 8 := Nat.mul_pow _ _ 8
            _ ≤ (2 * 16 ^ 8) * m ^ 8 := Nat.mul_le_mul_right _ h3
            _ = 16 ^ 8 * (2 * m ^ 8) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by decide)
      calc 2 ^ 16 * (m + 1) ^ 8 ≤ 2 ^ 16 * (2 * m ^ 8) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (2 ^ 16 * m ^ 8) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Arithmetic parameter bundle for the large-`k` (`128 ≤ Nat.log 2 k`) branch of
`rossman_bounded_depth_distConn_lb_explicit`. -/
private theorem rossman_param_bounds {n k d s : Nat} (hn0 : 16 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ Nat.log 2 (Nat.log 2 n))
    (hd : d * Nat.log 2 (Nat.log 2 n) ^ 6 ≤ Nat.log 2 n)
    (hj128 : 128 ≤ Nat.log 2 k) (hs1 : 1 ≤ s) (hlt : 256 * s ^ 256 < n ^ Nat.log 2 k) :
    let ℓ := Nat.log 2 n
    let b := Nat.log 2 ℓ
    let j := Nat.log 2 k
    let w := ℓ - b - 2
    let W := 2 ^ w
    let u := w / (4 * j)
    let r := u / (4 * k)
    let a := 256 * b ^ 3
    (4 ≤ W ∧ 48 ≤ w ∧ (k + 1) * W + 1 ≤ n ∧ s < 2 ^ (w * j / 48)) ∧
    (2 ≤ u ∧ 1 ≤ r ∧ a * d * k ≤ u / 2 ∧
      4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2) ≤ 1 / 2 ∧
      k * (k + r) + 2 ≤ u / 2 ∧ (2 : ℚ)⁻¹ ^ a ≤ 1 / (96 * (r : ℚ))) ∧
    (2 * (24 * ((2 : ℚ)⁻¹ ^ a) * (r : ℚ) / (1 - (2 : ℚ)⁻¹ ^ a)) ^ r ≤ (2 : ℚ)⁻¹ ^ (10 * k * w) ∧
      (2 * (s : ℚ) * (2 : ℚ) ^ k) *
        (4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (s : ℚ) * (2 : ℚ)⁻¹ ^ (10 * k * w)) ≤ 1 / 4 ∧
      (W : ℚ)⁻¹ + ((k + 1) * W : ℚ) * (2 : ℚ)⁻¹ ^ (3 * w) ≤ 1 / 4) ∧
    (2 * k ^ 2 * w ^ k ≤ W ∧ d * Nat.clog 2 s + 1 ≤ 2 ^ (3 * b + 3) ∧
      4 * 2 ^ k ≤ 8 * w ∧ u ≤ w ∧
      10 * w + 2 + 5 * b ^ 2 + 3 * b + w * j / 48 ≤ (w - u) * (j / 6) + (w - u)) := by
  intro ℓ b j w W u r a
  have hℓ4 : 4 ≤ ℓ := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hℓ_pow : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hℓ_lt : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hb_pow : 2 ^ b ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
  have hb_lt : ℓ < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) ℓ
  have hj_pow : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hb_ge16 : 2 ^ 16 ≤ b :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ j)) (le_trans hj_pow hkn)
  have hb64 : 64 ≤ b := le_trans (by decide : 64 ≤ 2 ^ 16) hb_ge16
  have hb_pow8 : 2 ^ 16 * b ^ 8 ≤ ℓ := le_trans (two_pow_ge_mul_pow_eight hb64) hb_pow
  have hj_le_b : j ≤ b := le_trans (Nat.log_le_self 2 k) hkn
  have hkb : k ≤ b := hkn
  have hb_le_b8 : b ≤ b ^ 8 := Nat.le_self_pow (by decide) b
  have hb_sq_le : b ^ 2 ≤ b ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw_ge_half : ℓ / 2 ≤ w := by omega
  have hw_big : 2 ^ 15 * b ^ 8 ≤ w := by omega
  have hw_le_ℓ : w ≤ ℓ := by omega
  have hw48 : 48 ≤ w := by have : 1 ≤ b ^ 8 := Nat.one_le_pow 8 b (by omega); omega
  have hW4 : 4 ≤ W := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ w))
  have hW_emb : (k + 1) * W + 1 ≤ n := by
    have hk1_le : k + 1 ≤ 2 ^ (b + 1) := by
      have := Nat.lt_two_pow_self (n := b + 1); omega
    have hmul : (k + 1) * W ≤ 2 ^ (b + 1 + w) := by
      calc (k + 1) * W ≤ 2 ^ (b + 1) * 2 ^ w := Nat.mul_le_mul_right W hk1_le
        _ = 2 ^ (b + 1 + w) := (Nat.pow_add 2 (b + 1) w).symm
    have h1le : 1 ≤ 2 ^ (b + 1 + w) := Nat.one_le_two_pow
    calc (k + 1) * W + 1 ≤ 2 ^ (b + 1 + w) + 2 ^ (b + 1 + w) := by omega
      _ = 2 ^ (b + 2 + w) := by rw [show b + 2 + w = (b + 1 + w) + 1 by omega, Nat.pow_succ]; ring
      _ = 2 ^ ℓ := by congr 1; omega
      _ ≤ n := hℓ_pow
  have hn_lt_W2 : n < W ^ 2 := by
    calc n < 2 ^ (ℓ + 1) := hℓ_lt
      _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = W ^ 2 := by dsimp only [W]; rw [Nat.mul_comm, Nat.pow_mul]
  have hs_lt : s < 2 ^ (w * j / 48) := by
    by_contra hs_ge
    push Not at hs_ge
    have hq96 : 96 ≤ w * j / 48 := by
      have : 48 * 96 ≤ w * j := by nlinarith
      exact (Nat.le_div_iff_mul_le (by decide)).mpr this
    have hexp : 2 * w * j ≤ 97 * (w * j / 48) := by
      have hrem : w * j ≤ 48 * (w * j / 48) + 48 := by omega
      nlinarith
    have hup : n ^ j < 2 ^ (2 * w * j) := by
      calc n ^ j < (W ^ 2) ^ j := Nat.pow_lt_pow_left hn_lt_W2 (by omega)
        _ = 2 ^ (2 * w * j) := by dsimp only [W]; rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
    have hlo : 2 ^ (2 * w * j) ≤ 256 * s ^ 256 := by
      calc 2 ^ (2 * w * j) ≤ 2 ^ (97 * (w * j / 48)) := Nat.pow_le_pow_right (by decide) hexp
        _ = (2 ^ (w * j / 48)) ^ 97 := by rw [Nat.mul_comm, Nat.pow_mul]
        _ ≤ s ^ 97 := Nat.pow_le_pow_left hs_ge 97
        _ ≤ s ^ 256 := Nat.pow_le_pow_right hs1 (by decide)
        _ ≤ 256 * s ^ 256 := Nat.le_mul_of_pos_left _ (by decide)
    exact absurd (lt_of_lt_of_le (lt_trans hlt hup) hlo) (lt_irrefl _)
  have hu_ge : 2 ^ 13 * b ^ 7 ≤ u := by
    have h1 : (2 ^ 13 * b ^ 7) * (4 * j) ≤ w := by
      calc (2 ^ 13 * b ^ 7) * (4 * j) ≤ (2 ^ 13 * b ^ 7) * (4 * b) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ 15 * b ^ 8 := by ring
        _ ≤ w := hw_big
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hr_ge : 2 ^ 11 * b ^ 6 ≤ r := by
    have h1 : (2 ^ 11 * b ^ 6) * (4 * k) ≤ u := by
      calc (2 ^ 11 * b ^ 6) * (4 * k) ≤ (2 ^ 11 * b ^ 6) * (4 * b) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ 13 * b ^ 7 := by ring
        _ ≤ u := hu_ge
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hu2 : 2 ≤ u := by have := Nat.one_le_pow 7 b (by omega); omega
  have hr1 : 1 ≤ r := by have := Nat.one_le_pow 6 b (by omega); omega
  have hα : a * d * k ≤ u / 2 := by
    have hstep : 4096 * (b ^ 5 * d) ≤ d * b ^ 6 / 2 := by
      have h1 : 8192 * (b ^ 5 * d) ≤ b * (b ^ 5 * d) := Nat.mul_le_mul_right _ (by omega)
      have h2 : b * (b ^ 5 * d) = d * b ^ 6 := by ring
      omega
    have hkjb : k * j ≤ b ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkb hj_le_b
    have hle : (a * d * k) * (8 * j) * 2 ≤ 4096 * (b ^ 5 * d) := by
      calc (256 * b ^ 3 * d * k) * (8 * j) * 2 = 4096 * b ^ 3 * d * (k * j) := by ring
        _ ≤ 4096 * b ^ 3 * d * b ^ 2 := Nat.mul_le_mul_left _ hkjb
        _ = 4096 * (b ^ 5 * d) := by ring
    have hmul_le : (a * d * k) * (8 * j) * 2 ≤ ℓ / 2 :=
      le_trans hle (le_trans hstep (Nat.div_le_div_right hd))
    have h1 : (a * d * k) * (8 * j) ≤ w / 2 := by omega
    have h3 : ((a * d * k) * 2) * (4 * j) ≤ w := by
      calc ((a * d * k) * 2) * (4 * j) = (a * d * k) * (8 * j) := by ring
        _ ≤ w / 2 := h1
        _ ≤ w := Nat.div_le_self w 2
    have h2 : (a * d * k) * 2 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr h3
    omega
  have hconc_half : 4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2) ≤ 1 / 2 := by
    have hexp : k + 4 ≤ u / 2 := by have := Nat.le_self_pow (by decide : 7 ≠ 0) b; omega
    have hnat : 8 * (1 + 2 ^ k) ≤ 2 ^ (u / 2) := by
      have h1k : 1 + 2 ^ k ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      calc 8 * (1 + 2 ^ k) ≤ 8 * 2 ^ (k + 1) := Nat.mul_le_mul_left 8 h1k
        _ = 2 ^ (k + 4) := by rw [show k + 4 = (k + 1) + 3 by omega, Nat.pow_add]; ring
        _ ≤ 2 ^ (u / 2) := Nat.pow_le_pow_right (by decide) hexp
    have hq' : 8 * (1 + (2 : ℚ) ^ k) ≤ (2 : ℚ) ^ (u / 2) := by exact_mod_cast hnat
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hgap : k * (k + r) + 2 ≤ u / 2 := by
    have hkr : k * r ≤ u / 4 := by
      have h1 : 4 * (k * r) ≤ u := by
        calc 4 * (k * r) = 4 * k * (u / (4 * k)) := by dsimp only [r]; ring
          _ ≤ u := Nat.mul_div_le u (4 * k)
      omega
    have hk2 : k ^ 2 + 2 ≤ u / 4 := by
      have h1 : k ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hkb 2
      have h2 : b ^ 2 ≤ b ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
      have h3 : 1 ≤ b ^ 7 := Nat.one_le_pow 7 b (by omega)
      omega
    have hmul : k * (k + r) = k ^ 2 + k * r := by ring
    omega
  have hr_le_ℓ : r ≤ ℓ := le_trans (Nat.div_le_self u _) (le_trans (Nat.div_le_self w _) hw_le_ℓ)
  have h96r : 96 * r ≤ 2 ^ (b + 8) := by
    calc 96 * r ≤ 128 * ℓ := by omega
      _ ≤ 128 * 2 ^ (b + 1) := Nat.mul_le_mul_left 128 (le_of_lt hb_lt)
      _ = 2 ^ (b + 8) := by rw [show b + 8 = (b + 1) + 7 by omega, Nat.pow_add]; ring
  have hba : b + 8 ≤ a := by have := Nat.le_self_pow (by decide : 3 ≠ 0) b; omega
  have hq₁_le : (2 : ℚ)⁻¹ ^ a ≤ 1 / (96 * (r : ℚ)) := by
    have hnat : 96 * r ≤ 2 ^ a := le_trans h96r (Nat.pow_le_pow_right (by decide) hba)
    have hq' : 96 * (r : ℚ) ≤ (2 : ℚ) ^ a := by exact_mod_cast hnat
    rw [inv_pow, one_div]; exact inv_anti₀ (by positivity) hq'
  have hsw_tiny : 2 * (24 * ((2 : ℚ)⁻¹ ^ a) * (r : ℚ) / (1 - (2 : ℚ)⁻¹ ^ a)) ^ r ≤
      (2 : ℚ)⁻¹ ^ (10 * k * w) := by
    let q₁ : ℚ := (2 : ℚ)⁻¹ ^ a
    have h1q : (1 / 2 : ℚ) ≤ 1 - q₁ := by
      have ha1 : 1 ≤ a := by omega
      have hqhalf : q₁ ≤ 1 / 2 := by
        dsimp only [q₁]; rw [inv_pow, one_div]
        exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha1)
      linarith
    have hbase_le : 24 * q₁ * (r : ℚ) / (1 - q₁) ≤ (2 : ℚ)⁻¹ ^ (a - (b + 8)) := by
      have h48r : 48 * (r : ℚ) ≤ (2 : ℚ) ^ (b + 8) := by exact_mod_cast (le_trans (by omega) h96r)
      have h1 : 24 * q₁ * (r : ℚ) / (1 - q₁) ≤ 48 * (r : ℚ) * q₁ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ q₁ * (r : ℚ) by positivity]
      have h2 : (2 : ℚ) ^ (b + 8) * q₁ = (2 : ℚ)⁻¹ ^ (a - (b + 8)) := by
        dsimp only [q₁]; rw [inv_pow, inv_pow]
        have ha_eq : (2 : ℚ) ^ a = (2 : ℚ) ^ (b + 8) * (2 : ℚ) ^ (a - (b + 8)) := by
          rw [← pow_add, Nat.add_sub_of_le hba]
        rw [ha_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      calc 24 * q₁ * (r : ℚ) / (1 - q₁) ≤ 48 * (r : ℚ) * q₁ := h1
        _ ≤ (2 : ℚ) ^ (b + 8) * q₁ := mul_le_mul_of_nonneg_right h48r (by positivity)
        _ = (2 : ℚ)⁻¹ ^ (a - (b + 8)) := h2
    have hexp_sw : 10 * k * w + 1 ≤ (a - (b + 8)) * r := by
      have h20r : w ≤ 20 * k * j * r := by
        have hu_mul : w < 4 * j * u + 4 * j := by
          have := Nat.lt_div_mul_add (a := w) (by omega : 0 < 4 * j)
          dsimp only [u]; linarith
        have hr_mul : u < 4 * k * r + 4 * k := by
          have := Nat.lt_div_mul_add (a := u) (by omega : 0 < 4 * k)
          dsimp only [r]; linarith
        have h16 : w ≤ 16 * k * j * r + (16 * k * j + 4 * j) := by
          have hmul : 4 * j * u ≤ 4 * j * (4 * k * r + 4 * k) := Nat.mul_le_mul_left _ (le_of_lt hr_mul)
          have hrw : 4 * j * (4 * k * r + 4 * k) = 16 * k * j * r + 16 * k * j := by ring
          omega
        have hr5 : 5 ≤ r := by have := Nat.one_le_pow 6 b (by omega); omega
        have hkr_big : 16 * k * j + 4 * j ≤ 4 * k * j * r := by
          have h1 : 4 * j ≤ 4 * k * j := Nat.mul_le_mul_right j (by omega)
          have h2 : 20 * (k * j) ≤ 4 * r * (k * j) := Nat.mul_le_mul_right _ (by omega)
          calc 16 * k * j + 4 * j ≤ 16 * k * j + 4 * k * j := Nat.add_le_add_left h1 _
            _ = 20 * (k * j) := by ring
            _ ≤ 4 * r * (k * j) := h2
            _ = 4 * k * j * r := by ring
        calc w ≤ 16 * k * j * r + (16 * k * j + 4 * j) := h16
          _ ≤ 16 * k * j * r + 4 * k * j * r := Nat.add_le_add_left hkr_big _
          _ = 20 * k * j * r := by ring
      have ha_sub : 250 * b ^ 3 ≤ a - (b + 8) := by have := Nat.le_self_pow (by decide : 3 ≠ 0) b; omega
      have hkj : k * k * j ≤ b ^ 3 := by
        calc k * k * j ≤ b * b * b := Nat.mul_le_mul (Nat.mul_le_mul hkb hkb) hj_le_b
          _ = b ^ 3 := by ring
      have hmul : 20 * k * j * (10 * k * w + 1) ≤ 20 * k * j * ((a - (b + 8)) * r) := by
        have h1 : 20 * k * j * (10 * k * w + 1) ≤ 201 * (k * k * j) * w := by
          have hle1 : 20 * k * j ≤ (k * k * j) * w := by
            have h20kw : 20 ≤ k * w := le_trans (by decide : 20 ≤ 2 * 48) (Nat.mul_le_mul hk hw48)
            calc 20 * k * j = 20 * (k * j) := by ring
              _ ≤ (k * w) * (k * j) := Nat.mul_le_mul_right _ h20kw
              _ = (k * k * j) * w := by ring
          calc 20 * k * j * (10 * k * w + 1) = 200 * (k * k * j) * w + 20 * k * j := by ring
            _ ≤ 200 * (k * k * j) * w + (k * k * j) * w := Nat.add_le_add_left hle1 _
            _ = 201 * (k * k * j) * w := by ring
        calc 20 * k * j * (10 * k * w + 1) ≤ 201 * (k * k * j) * w := h1
          _ ≤ 201 * b ^ 3 * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 201 hkj)
          _ ≤ (a - (b + 8)) * w := Nat.mul_le_mul_right w (by omega)
          _ ≤ (a - (b + 8)) * (20 * k * j * r) := Nat.mul_le_mul_left _ h20r
          _ = 20 * k * j * ((a - (b + 8)) * r) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hnn : 0 ≤ 24 * q₁ * (r : ℚ) / (1 - q₁) := div_nonneg (by positivity) (by linarith)
    calc 2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r
        ≤ 2 * ((2 : ℚ)⁻¹ ^ (a - (b + 8))) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hbase_le r) (by norm_num)
      _ = 2 * (2 : ℚ)⁻¹ ^ ((a - (b + 8)) * r) := by rw [← pow_mul]
      _ ≤ 2 * (2 : ℚ)⁻¹ ^ (10 * k * w + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_sw) (by norm_num)
      _ = (2 : ℚ)⁻¹ ^ (10 * k * w) := by rw [pow_succ]; ring
  have htot_small : (2 * (s : ℚ) * (2 : ℚ) ^ k) *
      (4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (s : ℚ) * (2 : ℚ)⁻¹ ^ (10 * k * w)) ≤ 1 / 4 := by
    have hs2_le : s ^ 2 ≤ 2 ^ (w * j / 24) := by
      calc s ^ 2 ≤ (2 ^ (w * j / 48)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hs_lt) 2
        _ = 2 ^ (2 * (w * j / 48)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (w * j / 24) := Nat.pow_le_pow_right (by decide) (by omega)
    have hexp_all : 5 + 3 * k + 1 + w * (k + 1) + w * j / 24 ≤ 10 * k * w := by
      have hkj : j ≤ k := Nat.log_le_self 2 k
      have hdiv : w * j / 24 ≤ w * k := le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left w hkj)
      have hwk : w * (k + 1) = w * k + w := by ring
      have h10 : 10 * k * w = 10 * (w * k) := by ring
      have hw1 : w ≤ w * k := Nat.le_mul_of_pos_right w (by omega)
      have h3k : 3 * k + 6 ≤ w := by omega
      omega
    have hnat : 32 * s ^ 2 * (2 * W) ^ (k + 1) * 2 ^ (2 * k) ≤ 2 ^ (10 * k * w) := by
      have h2W : (2 * W) ^ (k + 1) = 2 ^ (k + 1 + w * (k + 1)) := by
        dsimp only [W]; rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_add]
      calc 32 * s ^ 2 * (2 * W) ^ (k + 1) * 2 ^ (2 * k)
          ≤ 2 ^ 5 * 2 ^ (w * j / 24) * 2 ^ (k + 1 + w * (k + 1)) * 2 ^ (2 * k) := by
            rw [h2W]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hs2_le))
        _ = 2 ^ (5 + 3 * k + 1 + w * (k + 1) + w * j / 24) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
        _ ≤ 2 ^ (10 * k * w) := Nat.pow_le_pow_right (by decide) hexp_all
    have hq' : 32 * (s : ℚ) ^ 2 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ (2 * k) ≤ (2 : ℚ) ^ (10 * k * w) := by
      exact_mod_cast hnat
    have hrew : (2 * (s : ℚ) * (2 : ℚ) ^ k) *
          (4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (s : ℚ) * (2 : ℚ)⁻¹ ^ (10 * k * w)) =
        (8 * (s : ℚ) ^ 2 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ (2 * k)) / (2 : ℚ) ^ (10 * k * w) := by
      rw [inv_pow, div_eq_mul_inv, show (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ k * (2 : ℚ) ^ k by rw [two_mul, pow_add]]
      ring
    rw [hrew, div_le_iff₀ (by positivity)]; linarith
  have hbad_q : (W : ℚ)⁻¹ + ((k + 1) * W : ℚ) * (2 : ℚ)⁻¹ ^ (3 * w) ≤ 1 / 4 := by
    have hW8 : (W : ℚ)⁻¹ ≤ 1 / 8 := by
      have : 8 ≤ W := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ w))
      have hq' : (8 : ℚ) ≤ W := by exact_mod_cast this
      rw [inv_eq_one_div]; exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hdeg_term : ((k + 1) * W : ℚ) * (2 : ℚ)⁻¹ ^ (3 * w) ≤ 1 / 8 := by
      have hk1 : k + 1 ≤ 2 ^ b := by have := Nat.lt_two_pow_self (n := b); omega
      have hnat : 8 * ((k + 1) * W) ≤ 2 ^ (3 * w) := by
        calc 8 * ((k + 1) * W) ≤ 2 ^ 3 * (2 ^ b * 2 ^ w) :=
              Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right W hk1)
          _ = 2 ^ (3 + b + w) := by rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc]
          _ ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      have hq' : 8 * (((k + 1) * W : Nat) : ℚ) ≤ (2 : ℚ) ^ (3 * w) := by exact_mod_cast hnat
      push_cast at hq'
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hWD : 2 * k ^ 2 * w ^ k ≤ W := by
    have hwk : w ^ k ≤ 2 ^ ((b + 1) * k) := by
      calc w ^ k ≤ (2 ^ (b + 1)) ^ k := Nat.pow_le_pow_left (le_of_lt (lt_of_le_of_lt hw_le_ℓ hb_lt)) k
        _ = 2 ^ ((b + 1) * k) := (Nat.pow_mul 2 (b + 1) k).symm
    have h2k2 : 2 * k ^ 2 ≤ 2 ^ (2 * b) := by
      have : k ≤ 2 ^ (b - 1) := by have := Nat.lt_two_pow_self (n := b - 1); omega
      calc 2 * k ^ 2 ≤ 2 * (2 ^ (b - 1)) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left this 2)
        _ = 2 ^ (2 * (b - 1) + 1) := by rw [← Nat.pow_mul, Nat.mul_comm (b - 1) 2, Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    have hexp : 2 * b + (b + 1) * k ≤ w := by
      have h1 : (b + 1) * k ≤ b ^ 2 + b := by
        calc (b + 1) * k ≤ (b + 1) * b := Nat.mul_le_mul_left _ hkb
          _ = b ^ 2 + b := by ring
      omega
    calc 2 * k ^ 2 * w ^ k ≤ 2 ^ (2 * b) * 2 ^ ((b + 1) * k) := Nat.mul_le_mul h2k2 hwk
      _ = 2 ^ (2 * b + (b + 1) * k) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hexp
  have hbin_ub : d * Nat.clog 2 s + 1 ≤ 2 ^ (3 * b + 3) := by
    have hclog_s : Nat.clog 2 s ≤ w * j / 48 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hs_lt)
    have hd_le : d ≤ ℓ := by
      have : 1 ≤ b ^ 6 := Nat.one_le_pow 6 b (by omega)
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * b ^ 6 := Nat.mul_le_mul_left d this
        _ ≤ ℓ := hd
    have h1 : d * Nat.clog 2 s + 1 ≤ ℓ * ℓ * b := by
      have hdiv : w * j / 48 + 1 ≤ ℓ * b := by
        have hwj : w * j ≤ ℓ * b := Nat.mul_le_mul hw_le_ℓ hj_le_b
        have h48 : 48 * (w * j / 48) ≤ w * j := Nat.mul_div_le (w * j) 48
        have hpos : 48 ≤ ℓ * b := le_trans (by decide : 48 ≤ 4 * 64) (Nat.mul_le_mul hℓ4 hb64)
        omega
      calc d * Nat.clog 2 s + 1 ≤ ℓ * (w * j / 48) + ℓ := by
            have := Nat.mul_le_mul hd_le hclog_s; omega
        _ = ℓ * (w * j / 48 + 1) := by ring
        _ ≤ ℓ * (ℓ * b) := Nat.mul_le_mul_left ℓ hdiv
        _ = ℓ * ℓ * b := by ring
    calc d * Nat.clog 2 s + 1 ≤ ℓ * ℓ * b := h1
      _ ≤ 2 ^ (b + 1) * 2 ^ (b + 1) * 2 ^ b := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (le_of_lt hb_lt) (le_of_lt hb_lt)) (le_of_lt Nat.lt_two_pow_self)
      _ = 2 ^ (3 * b + 2) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (3 * b + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4_2k : 4 * 2 ^ k ≤ 8 * w := by
    have : 2 ^ k ≤ ℓ := le_trans (Nat.pow_le_pow_right (by decide) hkb) hb_pow
    omega
  have hu_le_w : u ≤ w := Nat.div_le_self w (4 * j)
  have hexp_contra : 10 * w + 2 + 5 * b ^ 2 + 3 * b + w * j / 48 ≤ (w - u) * (j / 6) + (w - u) := by
    have hu_q : 4 * u ≤ w := by
      have h1 : 4 * u ≤ 4 * j * u := Nat.mul_le_mul_right u (by omega)
      have h2 : 4 * j * u ≤ w := Nat.mul_div_le w (4 * j)
      omega
    have hw_b : 5 * b ^ 2 + 3 * b + 2 ≤ w := by omega
    have hdiv48 : 48 * (w * j / 48) ≤ w * j := Nat.mul_div_le (w * j) 48
    have hwu : 3 * w ≤ 4 * (w - u) := by omega
    have hprod : 6 * w * (j - 5) ≤ 48 * ((w - u) * (j / 6)) := by
      have h1 : 8 * (w - u) * (6 * (j / 6)) = 48 * ((w - u) * (j / 6)) := by ring
      rw [← h1]
      exact Nat.mul_le_mul (by omega : 6 * w ≤ 8 * (w - u)) (by omega : j - 5 ≤ 6 * (j / 6))
    have h48_lhs : 48 * (10 * w + 2 + 5 * b ^ 2 + 3 * b + w * j / 48) ≤ 528 * w + w * j := by omega
    have h48_rhs : 528 * w + w * j ≤ 48 * ((w - u) * (j / 6) + (w - u)) := by
      have h1 : 528 * w + w * j ≤ 6 * w * (j - 5) + 36 * w := by
        have hstep : 522 * w ≤ 5 * w * j := by
          have : 522 ≤ 5 * j := by omega
          calc 522 * w ≤ (5 * j) * w := Nat.mul_le_mul_right w this
            _ = 5 * w * j := by ring
        have hsub : 6 * w * (j - 5) + 30 * w = 6 * w * j := by
          rw [Nat.mul_sub_left_distrib]; have : 30 * w ≤ 6 * w * j := by
            have : 30 ≤ 6 * j := by omega
            calc 30 * w ≤ (6 * j) * w := Nat.mul_le_mul_right w this
              _ = 6 * w * j := by ring
          omega
        have h6 : 6 * w * j = 5 * w * j + w * j := by ring
        omega
      have h2 : 36 * w ≤ 48 * (w - u) := by omega
      omega
    omega
  exact ⟨⟨hW4, hw48, hW_emb, hs_lt⟩, ⟨hu2, hr1, hα, hconc_half, hgap, hq₁_le⟩,
    ⟨hsw_tiny, htot_small, hbad_q⟩, ⟨hWD, hbin_ub, h4_2k, hu_le_w, hexp_contra⟩⟩

open Classical in
/-- **Main Theorem (Explicit Constants):**
For every `n ≥ 16`, `2 ≤ k ≤ log₂ log₂ n`, and unbounded fan-in depth `d` with
`d * (log₂ log₂ n) ^ 6 ≤ log₂ n`, every De Morgan formula `φ` of depth `≤ d` computing
`distConnFn n hn k` satisfies `n ^ Nat.log 2 k ≤ 256 * φ.leafSize ^ 256`. -/
theorem rossman_bounded_depth_distConn_lb_explicit :
    ∀ (n : Nat) (hn : 2 ≤ n) (k d : Nat) (φ : DMFormula (n * n)),
      16 ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) →
      d * Nat.log 2 (Nat.log 2 n) ^ 6 ≤ Nat.log 2 n →
      φ.acDepth none ≤ d → (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ Nat.log 2 k ≤ 256 * φ.leafSize ^ 256 := by
  intro n hn k d φ hn0 hk hkn hd hdep hcomp
  set ℓ : Nat := Nat.log 2 n
  set b : Nat := Nat.log 2 ℓ
  set j : Nat := Nat.log 2 k
  -- Case 1: Small `k` (`j < 128`): immediate from elementary sensitivity `n - 2 ≤ φ.leafSize`.
  by_cases hj128 : j < 128
  · have hsens := distConn_leafSize_ge_sub_two hn (by omega : 3 ≤ n) hk φ hcomp
    have hs2 : 2 ≤ φ.leafSize := by omega
    have hn_le : n ≤ φ.leafSize ^ 2 := by
      calc n ≤ 2 * φ.leafSize := by omega
        _ ≤ φ.leafSize * φ.leafSize := Nat.mul_le_mul_right _ hs2
        _ = φ.leafSize ^ 2 := (sq _).symm
    calc n ^ j ≤ (φ.leafSize ^ 2) ^ j := Nat.pow_le_pow_left hn_le j
      _ = φ.leafSize ^ (2 * j) := (Nat.pow_mul _ 2 j).symm
      _ ≤ φ.leafSize ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 256 * φ.leafSize ^ 256 := Nat.le_mul_of_pos_left _ (by decide)
  -- Case 2: Large `k` (`128 ≤ j`): full Rossman pathset lower bound by contradiction.
  push Not at hj128
  by_contra hcontra
  set s : Nat := φ.leafSize
  have hs1 : 1 ≤ s := dmLeafSize_pos φ
  have hlt_size : 256 * s ^ 256 < n ^ j := Nat.lt_of_not_ge hcontra
  obtain ⟨⟨hW4, hw48, hW_emb, hs_lt⟩, ⟨hu2, hr1, hα, hconc_half, hgap, hq₁_le⟩,
    ⟨hsw_tiny, htot_le, hbad_q⟩, ⟨hWD, hbin_ub0, h4_2k, hu_le_w, hexp_contra⟩⟩ :=
    rossman_param_bounds hn0 hk hkn hd hj128 hs1 hlt_size
  set w : Nat := ℓ - b - 2
  set W : Nat := 2 ^ w
  set u : Nat := w / (4 * j)
  set r : Nat := u / (4 * k)
  set a : Nat := 256 * b ^ 3
  have hW1 : 1 ≤ W := by omega
  have hj_pow : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkb : k ≤ b := hkn
  -- Specialize `φ` to the layered graph `P_{k, W}` and rebalance clusters.
  let ψ₀ : DMFormula (k * W * W) := specializeLayered hW1 hW_emb φ
  let ψ : DMFormula (k * W * W) := dmRebalance ψ₀
  have hψ_sz : ψ.leafSize = s := by
    rw [(dmRebalance_spec ψ₀).1, specializeLayered_leafSize]
  have hψ_dep : ψ.acDepth none ≤ d :=
    le_trans (dmRebalance_acDepth_le ψ₀) (le_trans (specializeLayered_acDepth_le hW1 hW_emb none φ) hdep)
  have hψ_eval : ∀ Γ : Assignment (k * W * W), ψ.eval Γ = true ↔
      ∃ x : PathTuple k W, x ⟨0, Nat.zero_lt_succ k⟩ = ⟨0, hW1⟩ ∧ x (Fin.last k) = ⟨0, hW1⟩ ∧
        ∀ i : Fin k, Γ (edgeIdx i (x i.castSucc) (x i.succ)) = true := by
    intro Γ
    rw [(dmRebalance_spec ψ₀).2.1 Γ, specializeLayered_eval, hcomp, distConnFn_embedAssign hn (by omega) hW1 hW_emb]
  have hψ_bin : dmBinDepth ψ ≤ d * Nat.clog 2 s := by
    have h1 := (dmRebalance_spec ψ₀).2.2
    rw [specializeLayered_leafSize] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (le_trans (specializeLayered_acDepth_le hW1 hW_emb none φ) hdep))
  let p : ℚ := (W : ℚ)⁻¹
  let q₁ : ℚ := (2 : ℚ)⁻¹ ^ a
  let m : ℚ := (W : ℚ) * (2 : ℚ)⁻¹ ^ u
  have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hW1)
  -- Probability of failure of ANY smallness event across all subformulas and pattern graphs is `≤ 1/4`.
  let SubList := (dmSubformulas ψ).toFinset
  let AllPairs := SubList ×ˢ (Finset.univ : Finset (PatternGraph k))
  have hProb_small : prodProb p (fun Γ => ∃ pair ∈ AllPairs,
      ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2)) ≤ 1 / 4 := by
    have hcard_pairs : (AllPairs.card : ℚ) ≤ 2 * (s : ℚ) * (2 : ℚ) ^ k := by
      have hsub_len : SubList.card ≤ 2 * s := by
        calc SubList.card ≤ (dmSubformulas ψ).length := List.toFinset_card_le _
          _ ≤ 2 * ψ.leafSize := length_dmSubformulas_le ψ
          _ = 2 * s := by rw [hψ_sz]
      have hnat : AllPairs.card ≤ 2 * s * 2 ^ k := by
        rw [Finset.card_product, Finset.card_univ]
        have hpg : Fintype.card (PatternGraph k) = 2 ^ k := by
          simp [PatternGraph, Fintype.card_finset, Fintype.card_fin]
        rw [hpg]; exact Nat.mul_le_mul_right _ hsub_len
      exact_mod_cast hnat
    have heach : ∀ pair ∈ AllPairs,
        prodProb p (fun Γ => ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2)) ≤
          4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (s : ℚ) * (2 : ℚ)⁻¹ ^ (10 * k * w) := by
      intro ⟨χ, K⟩ hpair
      have hχ : χ ∈ dmSubformulas ψ := List.mem_toFinset.mp (Finset.mem_product.mp hpair).1
      have hbd := dmSubformula_bounds hχ
      have h1 := main_rest_smallness_prob_le (by omega) (by omega) hu2 hr1 hα hconc_half hgap
        K χ (le_trans hbd.2 hψ_dep) hq₁_le
      have hsz_q : (χ.leafSize : ℚ) ≤ (s : ℚ) := by rw [← hψ_sz]; exact_mod_cast hbd.1
      have hsw0 : 0 ≤ 2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r := by
        have hq₁_half : q₁ ≤ 1 / 2 := by
          have h1 : (1 : ℚ) ≤ r := by exact_mod_cast hr1
          have h2 : 1 / (96 * (r : ℚ)) ≤ 1 / 2 :=
            (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
          dsimp only [q₁]; linarith
        have : 0 < 1 - q₁ := by linarith
        positivity
      calc prodProb p (fun Γ => ¬ IsSmall m K (gatePathset Γ χ.eval K))
          ≤ 4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (χ.leafSize : ℚ) *
              (2 * (24 * q₁ * (r : ℚ) / (1 - q₁)) ^ r) := h1
        _ ≤ 4 * (2 * (W : ℚ)) ^ (k + 1) * (2 : ℚ) ^ k * (s : ℚ) * (2 : ℚ)⁻¹ ^ (10 * k * w) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsz_q (by positivity)) hsw_tiny hsw0 (by positivity)
    calc prodProb p (fun Γ => ∃ pair ∈ AllPairs, ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2))
        ≤ ∑ pair ∈ AllPairs, prodProb p (fun Γ => ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2)) :=
          prodProb_exists_le AllPairs hp0 hp1 _
      _ ≤ ∑ _pair ∈ AllPairs, _ := Finset.sum_le_sum heach
      _ = (AllPairs.card : ℚ) * _ := by simp
      _ ≤ (2 * (s : ℚ) * (2 : ℚ) ^ k) * _ := mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
      _ ≤ 1 / 4 := htot_le
  -- Probability of Claim 6.5 failure (`s-t` path or degree `≥ w`) is `≤ 1/4`.
  let v0 : Fin W := ⟨0, hW1⟩
  have hProb_bad : prodProb p (fun Γ : Assignment (k * W * W) =>
      LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
      ∃ l : Fin (k + 1), ∃ v : Fin W, w ≤ vertexDeg Γ l v) ≤ 1 / 4 :=
    le_trans (bad_gamma_prob_le (k := k) (W := W) (D := w) (by omega) hW4 hw48) hbad_q
  -- Hence there exists a good layered graph `Γ` avoiding BOTH bad events!
  have hex_good : ∃ Γ : Assignment (k * W * W),
      (∀ χ ∈ dmSubformulas ψ, ∀ H : PatternGraph k, IsSmall m H (gatePathset Γ χ.eval H)) ∧
      ¬ LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∧
      (∀ l v, vertexDeg Γ l v ≤ w) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ Γ : Assignment (k * W * W),
        (∃ pair ∈ AllPairs, ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2)) ∨
        (LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
          ∃ l : Fin (k + 1), ∃ v : Fin W, w ≤ vertexDeg Γ l v) := by
      intro Γ
      by_cases h1 : ∀ χ ∈ dmSubformulas ψ, ∀ H : PatternGraph k, IsSmall m H (gatePathset Γ χ.eval H)
      · right
        by_cases h2 : LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0
        · exact Or.inl h2
        · right
          obtain ⟨l, v, hlv⟩ := hnone Γ h1 h2
          exact ⟨l, v, le_of_lt hlv⟩
      · left
        push Not at h1
        obtain ⟨χ, hχ, H, hnot⟩ := h1
        exact ⟨(χ, H), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hχ, Finset.mem_univ H⟩, hnot⟩
    have h1eq : prodProb p (fun Γ =>
        (∃ pair ∈ AllPairs, ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2)) ∨
        (LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
          ∃ l : Fin (k + 1), ∃ v : Fin W, w ≤ vertexDeg Γ l v)) = 1 := by
      unfold prodProb
      rw [← sum_prodWeight (M := k * W * W) p]
      apply Finset.sum_congr rfl; intro Γ _; simp only [hall Γ, ↓reduceIte]
    have hle_sum : prodProb p (fun Γ =>
        (∃ pair ∈ AllPairs, ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2)) ∨
        (LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
          ∃ l : Fin (k + 1), ∃ v : Fin W, w ≤ vertexDeg Γ l v)) ≤
        prodProb p (fun Γ => ∃ pair ∈ AllPairs, ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2)) +
        prodProb p (fun Γ => LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
          ∃ l : Fin (k + 1), ∃ v : Fin W, w ≤ vertexDeg Γ l v) := by
      unfold prodProb; rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro Γ _
      have hw := prodWeight_nonneg hp0 hp1 Γ
      by_cases hA : ∃ pair ∈ AllPairs, ¬ IsSmall m pair.2 (gatePathset Γ pair.1.eval pair.2) <;>
      by_cases hB : LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) v0 v0 ∨
          ∃ l : Fin (k + 1), ∃ v : Fin W, w ≤ vertexDeg Γ l v <;>
      (simp only [hA, hB, or_true, or_false, ↓reduceIte]; linarith)
    linarith
  obtain ⟨Γ, hsmall_all, hnost, hdeg_le⟩ := hex_good
  -- Combine Top-Down Upper Bound (Lemma 6.7), Output Density (Claim 6.5), and Potential LB (Thm 5.4)!
  let A : CylPathset k W := gatePathset Γ ψ.eval (PatternGraph.full k)
  have hm_eq : m = (2 : ℚ) ^ (w - u) := by
    dsimp only [m, W]
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    nth_rw 1 [show w = u + (w - u) by omega]
    rw [pow_add]; field_simp
  have hm1 : 1 ≤ m := by rw [hm_eq]; exact one_le_pow₀ (by norm_num)
  have hmW : m ≤ W := by
    dsimp only [m]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hdens_lb : (1 / 2 : ℚ) * (W : ℚ)⁻¹ ^ 2 ≤ density A := by
    have hsub : (Finset.univ.filter fun x : PathTuple k W => IsGammaIndep hW1 Γ x) ⊆ A :=
      fun x hx => mem_gatePathset_of_gammaIndep (by omega) hW1 Γ ψ.eval hψ_eval (Finset.mem_filter.mp hx).2
    exact le_trans (gammaIndep_density_ge (by omega) hW1 (by omega) Γ hnost hdeg_le hWD)
      (density_mono hsub)
  have htop_ub : chiStar m (PatternGraph.full k) A ≤
      2 * (2 ^ (2 * k) * (dmBinDepth ψ + 1)) ^ k * s := by
    have h := top_down_chiStar_le (by omega) hW1 hm1 hmW Γ ψ hsmall_all (PatternGraph.full k)
    have hcard_full : (PatternGraph.full k).card = k := by simp [PatternGraph.full]
    rwa [hcard_full, hψ_sz] at h
  have hpot_lb := chiStar_full_lb (by omega) hW1 hm1 hmW A
  have hnat_lb : 2 ^ ((w - u) * (j / 6) + (w - u)) ≤
      2 ^ (2 * w + 1) * 2 ^ (4 * 2 ^ k) * chiStar m (PatternGraph.full k) A := by
    have hmR : (m : ℝ) = (2 : ℝ) ^ (w - u : Nat) := by rw [hm_eq]; push_cast; rfl
    have hj_logb : (j : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (show 0 < k by omega))]
      rw [Real.rpow_natCast]; exact_mod_cast hj_pow
    have hexp_le : ((j / 6 + 1 : Nat) : ℝ) ≤ (1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1 := by
      have hdiv : ((j / 6 : Nat) : ℝ) ≤ (j : ℝ) / 6 := by
        have hnat : 6 * (j / 6) ≤ j := Nat.mul_div_le j 6
        have hq' : (6 : ℝ) * ((j / 6 : Nat) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnat
        linarith
      push_cast; linarith
    have hm_rpow : ((2 : ℝ) ^ ((w - u) * (j / 6) + (w - u) : Nat)) ≤
        (m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) := by
      rw [hmR]
      calc (2 : ℝ) ^ ((w - u) * (j / 6) + (w - u) : Nat)
          = ((2 : ℝ) ^ (w - u : Nat)) ^ (j / 6 + 1 : Nat) := by
            rw [← pow_mul, show (w - u) * (j / 6 + 1) = (w - u) * (j / 6) + (w - u) by ring]
        _ = ((2 : ℝ) ^ (w - u : Nat)) ^ (((j / 6 + 1 : Nat) : ℝ)) := (Real.rpow_natCast _ _).symm
        _ ≤ ((2 : ℝ) ^ (w - u : Nat)) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hexp_le
    have hdensR : ((2 : ℝ) ^ (2 * w + 1))⁻¹ ≤ (density A : ℝ) := by
      have hdq : ((2 : ℚ) ^ (2 * w + 1))⁻¹ ≤ density A := by
        refine le_trans ?_ hdens_lb
        dsimp only [W]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← inv_pow (2 : ℚ) w, ← pow_mul, one_div,
          show 2 * w + 1 = 1 + w * 2 by ring, pow_add, pow_one, mul_inv, inv_pow]
      have hR' : ((((2 : ℚ) ^ (2 * w + 1))⁻¹ : ℚ) : ℝ) ≤ (density A : ℝ) := by exact_mod_cast hdq
      simpa using hR'
    have hR : ((2 : ℝ) ^ ((w - u) * (j / 6) + (w - u) : Nat)) ≤
        ((2 : ℝ) ^ (2 * w + 1)) * ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) *
          (chiStar m (PatternGraph.full k) A : ℝ) := by
      have hprod := mul_le_mul hm_rpow hdensR (by positivity) (by positivity)
      have hcomb := le_trans hprod hpot_lb
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * w + 1))
      have hcancel : (2 : ℝ) ^ (2 * w + 1) *
          ((2 : ℝ) ^ ((w - u) * (j / 6) + (w - u) : Nat) * ((2 : ℝ) ^ (2 * w + 1))⁻¹) =
          (2 : ℝ) ^ ((w - u) * (j / 6) + (w - u) : Nat) := by
        rw [mul_comm ((2 : ℝ) ^ ((w - u) * (j / 6) + (w - u) : Nat)), ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
      rw [hcancel] at hmul; linarith
    exact_mod_cast hR
  have hbin_ub : dmBinDepth ψ + 1 ≤ 2 ^ (3 * b + 3) :=
    le_trans (Nat.add_le_add_right hψ_bin 1) hbin_ub0
  have hrhs_lt : 2 ^ (2 * w + 1) * 2 ^ (4 * 2 ^ k) * chiStar m (PatternGraph.full k) A <
      2 ^ (10 * w + 2 + 5 * b ^ 2 + 3 * b + w * j / 48) := by
    have hfac : (2 ^ (2 * k) * (dmBinDepth ψ + 1)) ^ k ≤ 2 ^ (5 * b ^ 2 + 3 * b) := by
      calc (2 ^ (2 * k) * (dmBinDepth ψ + 1)) ^ k
          ≤ (2 ^ (2 * b) * 2 ^ (3 * b + 3)) ^ b :=
            le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hbin_ub) k)
              (Nat.pow_le_pow_right (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hkb)
        _ = 2 ^ ((5 * b + 3) * b) := by
            rw [← Nat.pow_add, ← Nat.pow_mul, show 2 * b + (3 * b + 3) = 5 * b + 3 by omega]
        _ = 2 ^ (5 * b ^ 2 + 3 * b) := by congr 1; ring
    have hchi_lt : chiStar m (PatternGraph.full k) A < 2 ^ (1 + 5 * b ^ 2 + 3 * b + w * j / 48) := by
      calc chiStar m (PatternGraph.full k) A
          ≤ 2 * (2 ^ (2 * k) * (dmBinDepth ψ + 1)) ^ k * s := htop_ub
        _ < 2 * 2 ^ (5 * b ^ 2 + 3 * b) * 2 ^ (w * j / 48) := by
            have h1 : 2 * (2 ^ (2 * k) * (dmBinDepth ψ + 1)) ^ k * s ≤
                2 * 2 ^ (5 * b ^ 2 + 3 * b) * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hfac)
            have h2 : 2 * 2 ^ (5 * b ^ 2 + 3 * b) * s < 2 * 2 ^ (5 * b ^ 2 + 3 * b) * 2 ^ (w * j / 48) :=
              Nat.mul_lt_mul_of_pos_left hs_lt (by positivity)
            exact lt_of_le_of_lt h1 h2
        _ = 2 ^ (1 + 5 * b ^ 2 + 3 * b + w * j / 48) := by
            nth_rw 1 [show (2 : Nat) = 2 ^ 1 from rfl]
            rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
    calc 2 ^ (2 * w + 1) * 2 ^ (4 * 2 ^ k) * chiStar m (PatternGraph.full k) A
        < 2 ^ (2 * w + 1) * 2 ^ (8 * w) * 2 ^ (1 + 5 * b ^ 2 + 3 * b + w * j / 48) := by
          have h1 : 2 ^ (2 * w + 1) * 2 ^ (4 * 2 ^ k) ≤ 2 ^ (2 * w + 1) * 2 ^ (8 * w) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h4_2k)
          exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
            (Nat.mul_lt_mul_of_pos_left hchi_lt (by positivity))
      _ = 2 ^ (10 * w + 2 + 5 * b ^ 2 + 3 * b + w * j / 48) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
  have hpow_le : 2 ^ (10 * w + 2 + 5 * b ^ 2 + 3 * b + w * j / 48) ≤
      2 ^ ((w - u) * (j / 6) + (w - u)) := Nat.pow_le_pow_right (by decide) hexp_contra
  omega

/-- **Main Theorem — Unconditional Discharge of `RossmanBoundedDepthDistConnLB`:**
Directly proves the open interface `PNP.RossmanDistConnFormulaLowerBound.RossmanBoundedDepthDistConnLB`
with explicit constants `c = 256`, `e = 6`, `n₀ = 16`. -/
theorem rossman_bounded_depth_distConn_lb : RossmanBoundedDepthDistConnLB :=
  ⟨256, 6, 16, rossman_bounded_depth_distConn_lb_explicit⟩

/-- **Unconditional Super-Polynomial Bounded-Depth Formula Lower Bound for Distance-`k` Connectivity:**
Direct unconditional instantiation of `rossmanBoundedDepth_superpoly` via
`rossman_bounded_depth_distConn_lb_explicit`. For every polynomial exponent `q`, every `n ≥ 257`,
`2 ≤ k ≤ log₂ log₂ n` with `256 * (q + 1) ≤ Nat.log 2 k`, and unbounded fan-in depth `d` with
`d * (log₂ log₂ n) ^ 6 ≤ log₂ n`, every De Morgan formula of depth `≤ d` computing distance-`k`
connectivity has strictly more than `n ^ q` leaves. -/
theorem rossman_bounded_depth_superpoly_unconditional (q : Nat) :
    ∀ (n : Nat) (hn : 2 ≤ n) (k d : Nat) (φ : DMFormula (n * n)),
      257 ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) →
      256 * (q + 1) ≤ Nat.log 2 k →
      d * Nat.log 2 (Nat.log 2 n) ^ 6 ≤ Nat.log 2 n →
      φ.acDepth none ≤ d → (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ q < φ.leafSize :=
  fun n hn k d φ hn1 hk hkn hq hd hdep hcomp =>
    rossmanBoundedDepth_superpoly 256 6 16 rossman_bounded_depth_distConn_lb_explicit
      q n hn (by omega) (by omega) k d hk hkn hq hd φ hdep hcomp

end PNP.BoundedDepthDistConnFormulaLB


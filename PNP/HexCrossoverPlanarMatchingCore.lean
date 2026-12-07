/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PlanarBipartiteMatchingsCore

/-!
# Planar 6-Vertex Crossover Gadget & `VBP ⊆ SPM(planar)` (`SPM(planar) = VBP`)

This module establishes the `VBP ⊆ SPM(planar)` direction of the planar signed bipartite matching
theorem (`FKL '07/'10`, *WG '07*, `doi:10.1007/978-3-540-77120-3_13`, `arXiv:0705.3751`;
*Theory Comput. Syst.* 2010, `doi:10.1007/s00224-009-9241-3`; *AJMV '98*,
`doi:10.1016/S0304-3975(97)00227-2`; *Kasteleyn '67*; *Valiant '79*; *Mahajan–Vinay '97*) over every
commutative ring `[CommRing F]`:

1. **Normalized DAG-Ordered ABPs (`NormABP`):**
   - Reduces arbitrary `WellFormed` `ABP F n` instances (handling `snk < src`, `snk = src`, and
     `src < snk` uniformly) to normalized DAG ABPs `NormABP F n` with `V ≥ 2`, `src = 0`,
     `snk = V - 1`, and `e.u < e.v < V` (`normABP_eval_eq`, `normABP_size_le`).
2. **1-Page Orthogonal Track + `M_hex` Crossover Construction (`abpToPlanarBip`):**
   - Draws `V` vertex gadgets `(v_in, v_out)` horizontally along `y = 0` with `V - 2` `-1`-signed
     bypass loops, a bottom back-bridge `(V - 1)_out — b_back — w_back — 0_in`, and orthogonal
     `(riser, track, drop)` routes for every ABP edge `k : Fin E`, replacing every wire crossing by
     the strictly convex `6`-vertex, `7`-edge bipartite planar crossover gadget `M_hex`.
3. **Coordinate Separation & Planar Drawing Prerequisites (`Section 3`):**
   - Proves `abpBipEdges_simple`, injective lattice placement `abpPos_inj`, coordinate band
     classification (`slotPos_y_trichotomy`, `RawEdgeGeom`), and vertical/horizontal segment
     disjointness (`vertSeg_disjoint_of_ne`, `horizTrack_disjoint_of_ne`,
     `vertSeg_horizTrack_disjoint`).
4. **Companion Split Modules (`HexPlanarGeometryCore` & `HexPlanarKasteleynSignCore`):**
   - `PNP.HexPlanarGeometryCore` proves `abpBipEdges_planar` (`ValidDrawing` + `crossingCount = 0`).
   - `PNP.HexPlanarKasteleynSignCore` proves `HasBipKasteleynSign edges 1`,
     `matPerm ((abpToPlanarBip A).weightMat φ x) = A.evalRing φ x`, `inVBP_iff_inSPMPlanar`, and
     the computable `decide` witness `planar_abp_decide_witness`.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.HexCrossoverPlanarMatchingCore

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.WeaklySkewAndABPEquivCore
open PNP.MahajanVinayDetCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.PlanarBipartiteMatchingsCore

/-! ## Section 1: Normalized DAG Algebraic Branching Programs (`NormABP`) -/

/-- Edge of a normalized `NormABP F n` with strictly increasing vertex indices `u < v`. -/
structure NormEdge (F : Type) (n : Nat) where
  u : Nat
  v : Nat
  label : ABPLabel F n
  deriving DecidableEq, Repr

/-- Normalized DAG-ordered ABP (`V ≥ 2`, `src = 0`, `snk = V - 1`, every edge `e.u < e.v < V`). -/
structure NormABP (F : Type) (n : Nat) where
  V : Nat
  hV : 2 ≤ V
  edges : List (NormEdge F n)
  wf : ∀ e ∈ edges, e.u < e.v ∧ e.v < V

/-- Layered DP value at vertex `v` of a `NormABP F n` (with `src = 0`). -/
def NormABP.evalVert {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (edges : List (NormEdge F n)) (φ : F →+* R) (x : Fin n → R) (v : Nat) : R :=
  (if v = 0 then 1 else 0) +
    ((edges.filter fun e => decide (e.v = v)).map fun e =>
      if _ : e.u < v then NormABP.evalVert edges φ x e.u * e.label.eval φ x else 0).sum
termination_by v

/-- Evaluate a normalized `NormABP F n` at `snk = V - 1`. -/
def NormABP.eval {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : NormABP F n) (φ : F →+* R) (x : Fin n → R) : R :=
  NormABP.evalVert A.edges φ x (A.V - 1)

private theorem evalABPVerts_len {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ k : Nat, (evalABPVerts src edges φ x k).length = k
  | 0 => rfl
  | k + 1 => by
      simp only [evalABPVerts, List.length_append, List.length_singleton,
        evalABPVerts_len src edges φ x k]

private theorem getD_append_lt {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

private theorem evalABPVerts_getD_eq {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v)
    (φ : F →+* R) (x : Fin n → R) :
    ∀ {k v : Nat}, v < k →
      (evalABPVerts src edges φ x k).getD v 0 =
        (if v = src then 1 else 0) +
          ((edges.filter fun e => e.v == v).map fun e =>
            (evalABPVerts src edges φ x k).getD e.u 0 * e.label.eval φ x).sum
  | 0, _, hv => absurd hv (Nat.not_lt_zero _)
  | k + 1, v, hv => by
      have hlen : (evalABPVerts src edges φ x k).length = k := evalABPVerts_len src edges φ x k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq_v
      · have ih := evalABPVerts_getD_eq src edges hwf φ x hlt
        dsimp only [evalABPVerts]
        rw [getD_append_lt _ _ 0 (by rw [hlen]; exact hlt), ih]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        have hev : e.v = v := beq_iff_eq.mp (List.mem_filter.mp he).2
        have heu_lt : e.u < k := Nat.lt_trans (hwf e (List.mem_filter.mp he).1) (hev ▸ hlt)
        rw [getD_append_lt _ _ 0 (by rw [hlen]; exact heu_lt)]
      · subst heq_v
        dsimp only [evalABPVerts]
        have hstep : (evalABPVerts src edges φ x v ++
            [stepABPVal src edges φ x (evalABPVerts src edges φ x v)]).getD v 0 =
            stepABPVal src edges φ x (evalABPVerts src edges φ x v) := by
          simp [List.getD, hlen]
        rw [hstep]
        dsimp only [stepABPVal]
        rw [hlen]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        have hev : e.v = v := beq_iff_eq.mp (List.mem_filter.mp he).2
        have heu_lt : e.u < v := hev ▸ hwf e (List.mem_filter.mp he).1
        rw [getD_append_lt _ _ 0 (by rw [hlen]; exact heu_lt)]

/-- Normalize an arbitrary `WellFormed` `ABP F n` into a `NormABP F n`. -/
def normABP {F : Type} [CommRing F] {n : Nat} (A : ABP F n) (hWF : A.WellFormed = true) :
    NormABP F n :=
  if hlt : A.src < A.snk then
    { V := A.snk - A.src + 1
      hV := by omega
      edges := (A.edges.filter fun e => decide (A.src ≤ e.u ∧ e.v ≤ A.snk)).map fun e =>
        { u := e.u - A.src, v := e.v - A.src, label := e.label }
      wf := fun e he => by
        rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at he₀
        have hwf : e₀.u < e₀.v := by
          simp only [ABP.WellFormed, Bool.and_eq_true, List.all_eq_true] at hWF
          exact of_decide_eq_true (hWF.2 e₀ he₀.1).1
        have : A.src ≤ e₀.u ∧ e₀.v ≤ A.snk := he₀.2
        dsimp only; omega }
  else if heq : A.src = A.snk then
    { V := 2
      hV := le_rfl
      edges := [{ u := 0, v := 1, label := .const 1 }]
      wf := fun e he => by rw [List.mem_singleton.mp he]; exact ⟨Nat.zero_lt_one, Nat.one_lt_two⟩ }
  else
    { V := 2
      hV := le_rfl
      edges := []
      wf := fun _ he => by cases he }

/-- Vertex bound `(normABP A hWF).V ≤ A.numVerts + 2` for normalized ABPs. -/
theorem normABP_V_le {F : Type} [CommRing F] {n : Nat} (A : ABP F n)
    (hWF : A.WellFormed = true) : (normABP A hWF).V ≤ A.numVerts + 2 := by
  dsimp only [normABP]
  split_ifs with hlt heq
  · have hsnk : A.snk < A.numVerts := by
      simp only [ABP.WellFormed, Bool.and_eq_true] at hWF
      exact of_decide_eq_true hWF.1.2
    dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

/-- Edge count bound `(normABP A hWF).edges.length ≤ A.edges.length + 1`. -/
theorem normABP_edges_length_le {F : Type} [CommRing F] {n : Nat} (A : ABP F n)
    (hWF : A.WellFormed = true) : (normABP A hWF).edges.length ≤ A.edges.length + 1 := by
  dsimp only [normABP]
  split_ifs
  · simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (Nat.le_succ _)
  · simp
  · simp

private theorem evalABPVerts_lt_src_eq_zero {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : ABP F n) (hWF : A.WellFormed = true) (φ : F →+* R) (x : Fin n → R) :
    ∀ v : Nat, v < A.numVerts → v < A.src →
      (evalABPVerts A.src A.edges φ x A.numVerts).getD v 0 = 0 := by
  have hwf : ∀ e ∈ A.edges, e.u < e.v := by
    simp only [ABP.WellFormed, Bool.and_eq_true, List.all_eq_true] at hWF
    exact fun e he => of_decide_eq_true (hWF.2 e he).1
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv hvs
      rw [evalABPVerts_getD_eq A.src A.edges hwf φ x hv]
      have hne : v ≠ A.src := Nat.ne_of_lt hvs
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add]
      apply List.sum_eq_zero
      intro r hr
      rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
      have hev : e.v = v := beq_iff_eq.mp (List.mem_filter.mp he).2
      have heu_lt : e.u < v := hev ▸ hwf e (List.mem_filter.mp he).1
      rw [ih e.u heu_lt (Nat.lt_trans heu_lt hv) (Nat.lt_trans heu_lt hvs), zero_mul]

private theorem evalABPVerts_ge_src_eq {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : ABP F n) (hWF : A.WellFormed = true) (φ : F →+* R) (x : Fin n → R)
    (hlt : A.src < A.snk) :
    ∀ k : Nat, k ≤ A.snk - A.src →
      (evalABPVerts A.src A.edges φ x A.numVerts).getD (A.src + k) 0 =
        NormABP.evalVert (normABP A hWF).edges φ x k := by
  have hsnk : A.snk < A.numVerts := by
    simp only [ABP.WellFormed, Bool.and_eq_true] at hWF
    exact of_decide_eq_true hWF.1.2
  have hwf : ∀ e ∈ A.edges, e.u < e.v := by
    simp only [ABP.WellFormed, Bool.and_eq_true, List.all_eq_true] at hWF
    exact fun e he => of_decide_eq_true (hWF.2 e he).1
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk_le
      have hlt_num : A.src + k < A.numVerts := by omega
      rw [evalABPVerts_getD_eq A.src A.edges hwf φ x hlt_num]
      rw [NormABP.evalVert]
      have hbase : (if A.src + k = A.src then (1 : R) else 0) = (if k = 0 then 1 else 0) := by
        split_ifs with h1 h2 <;> first | rfl | omega
      rw [hbase]
      congr 1
      have hnorm : (normABP A hWF).edges =
          (A.edges.filter fun e => decide (A.src ≤ e.u ∧ e.v ≤ A.snk)).map fun e =>
            { u := e.u - A.src, v := e.v - A.src, label := e.label } := by
        simp [normABP, hlt]
      have hsplit_sum : ∀ xs : List (ABPEdge F n),
          (∀ e ∈ xs, e.u < e.v) →
          ((xs.filter fun e => e.v == A.src + k).map fun e =>
            (evalABPVerts A.src A.edges φ x A.numVerts).getD e.u 0 * e.label.eval φ x).sum =
          (((xs.filter (fun e => decide (e.v - A.src = k) &&
              decide (A.src ≤ e.u ∧ e.v ≤ A.snk))).map
            (fun e => if _ : e.u - A.src < k then
              NormABP.evalVert (normABP A hWF).edges φ x (e.u - A.src) * e.label.eval φ x
            else 0))).sum := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons e es ihes =>
            have he_uv := hxs e List.mem_cons_self
            have ihes' := ihes fun z hz => hxs z (List.mem_cons_of_mem e hz)
            by_cases hev : e.v = A.src + k
            · have hev_le : e.v ≤ A.snk := by omega
              have hbeq : (e.v == A.src + k) = true := beq_iff_eq.mpr hev
              by_cases heu : A.src ≤ e.u
              · have huk : e.u - A.src < k := by omega
                have hsk : A.src + k ≤ A.snk := by omega
                have hc : (decide (e.v - A.src = k) && decide (A.src ≤ e.u ∧ e.v ≤ A.snk)) = true := by
                  simp [heu, hev, hsk]
                simp only [List.filter_cons, hbeq, hc, ↓reduceIte, List.map_cons,
                  List.sum_cons, ihes']
                rw [dite_eq_left_iff.mpr (fun h => absurd huk h),
                  show (evalABPVerts A.src A.edges φ x A.numVerts).getD e.u 0 =
                    (evalABPVerts A.src A.edges φ x A.numVerts).getD (A.src + (e.u - A.src)) 0 from
                    congrArg (fun idx => (evalABPVerts A.src A.edges φ x A.numVerts).getD idx 0)
                      (by omega),
                  ih _ huk (by omega)]
              · have hc : (decide (e.v - A.src = k) && decide (A.src ≤ e.u ∧ e.v ≤ A.snk)) = false := by
                  simp [heu]
                simp only [List.filter_cons, hbeq, hc, Bool.false_eq_true, ↓reduceIte,
                  List.map_cons, List.sum_cons, ihes']
                have hu_num : e.u < A.numVerts := by omega
                rw [evalABPVerts_lt_src_eq_zero A hWF φ x e.u hu_num (by omega), zero_mul, zero_add]
            · have hbeq : (e.v == A.src + k) = false := beq_false_of_ne hev
              have hc : (decide (e.v - A.src = k) && decide (A.src ≤ e.u ∧ e.v ≤ A.snk)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                by_cases hvs : A.src ≤ e.v
                · left; omega
                · right; omega
              simp only [List.filter_cons, hbeq, hc, Bool.false_eq_true, ↓reduceIte, ihes']
      rw [hsplit_sum A.edges hwf, hnorm, List.filter_map, List.map_map, List.filter_filter]
      dsimp only [Function.comp_def]

/-- Exact evaluation preservation under `normABP`: `(normABP A hWF).eval φ x = A.evalRing φ x`. -/
theorem normABP_eval_eq {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : ABP F n) (hWF : A.WellFormed = true) (φ : F →+* R) (x : Fin n → R) :
    (normABP A hWF).eval φ x = A.evalRing φ x := by
  dsimp only [NormABP.eval, ABP.evalRing]
  have hbounds : A.src < A.numVerts ∧ A.snk < A.numVerts := by
    simp only [ABP.WellFormed, Bool.and_eq_true] at hWF
    exact ⟨of_decide_eq_true hWF.1.1, of_decide_eq_true hWF.1.2⟩
  have hwf : ∀ e ∈ A.edges, e.u < e.v := by
    simp only [ABP.WellFormed, Bool.and_eq_true, List.all_eq_true] at hWF
    exact fun e he => of_decide_eq_true (hWF.2 e he).1
  by_cases hlt : A.src < A.snk
  · have hnormV : (normABP A hWF).V = A.snk - A.src + 1 := by simp [normABP, hlt]
    rw [hnormV, Nat.add_sub_cancel]
    have heq := evalABPVerts_ge_src_eq A hWF φ x hlt (A.snk - A.src) le_rfl
    rw [show A.src + (A.snk - A.src) = A.snk by omega] at heq
    exact heq.symm
  · by_cases heq : A.src = A.snk
    · have hnorm : normABP A hWF = {
          V := 2, hV := le_rfl, edges := [{ u := 0, v := 1, label := .const 1 }],
          wf := fun e he => by
            rw [List.mem_singleton.mp he]; exact ⟨Nat.zero_lt_one, Nat.one_lt_two⟩ } := by
        simp [normABP, heq]
      rw [hnorm]
      dsimp only
      rw [NormABP.evalVert, show (2 - 1 : Nat) = 1 by rfl,
        ite_eq_right_iff.mpr (fun h => absurd h (by decide)), zero_add]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [dite_eq_left_iff.mpr (fun h => absurd (by decide : 0 < 1) h),
        NormABP.evalVert]
      simp only [ABPLabel.eval, List.filter_cons, List.filter_nil, decide_eq_true_eq,
        Nat.one_ne_zero, ↓reduceIte, List.map_nil, List.sum_nil, add_zero, map_one, mul_one]
      rw [evalABPVerts_getD_eq A.src A.edges hwf φ x hbounds.2, ← heq]
      simp only [↓reduceIte]
      symm
      rw [add_eq_left]
      apply List.sum_eq_zero
      intro r hr
      rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
      have hev : e.v = A.src := beq_iff_eq.mp (List.mem_filter.mp he).2
      have heu_lt : e.u < A.src := hev ▸ hwf e (List.mem_filter.mp he).1
      rw [evalABPVerts_lt_src_eq_zero A hWF φ x e.u (by omega) heu_lt, zero_mul]
    · have hlt' : A.snk < A.src := by omega
      have hnorm : normABP A hWF = {
          V := 2, hV := le_rfl, edges := [], wf := fun _ he => by cases he } := by
        simp [normABP, hlt, heq]
      rw [hnorm]
      dsimp only
      rw [NormABP.evalVert, show (2 - 1 : Nat) = 1 by rfl,
        ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero]
      exact (evalABPVerts_lt_src_eq_zero A hWF φ x A.snk hbounds.2 hlt').symm

/-! ## Section 2: 1-Page Track + `M_hex` Crossover Coordinates & Graph Schema -/

/-- Crossing descriptor `(i, isDrop, k)` where track `i < k` crosses riser (`false`) or drop
(`true`) of edge `k`. -/
structure CrossDesc (E : Nat) where
  i : Fin E
  k : Fin E
  isDrop : Bool
  hik : i.val < k.val
  deriving DecidableEq, Repr

/-- Horizontal spacing between adjacent vertex gadgets `v` and `v + 1`. -/
def vertStride (E : Nat) : Nat := 20 * (E + 3)

/-- Riser `x`-coordinate of edge `k : Fin A.edges.length`. -/
def edgeXp {F : Type} {n : Nat} (A : NormABP F n) (k : Fin A.edges.length) : Nat :=
  A.edges[k.val].u * vertStride A.edges.length + 20 + 10 * k.val

/-- Drop `x`-coordinate of edge `k : Fin A.edges.length`. -/
def edgeXq {F : Type} {n : Nat} (A : NormABP F n) (k : Fin A.edges.length) : Nat :=
  A.edges[k.val].v * vertStride A.edges.length - 10 - 10 * k.val

/-- Track `y`-coordinate of edge `k : Nat`. -/
def edgeY (k : Nat) : Nat := 20 * (k + 2)

/-- Center `x`-coordinate of crossing `c : CrossDesc A.edges.length`. -/
def crossX {F : Type} {n : Nat} (A : NormABP F n) (c : CrossDesc A.edges.length) : Nat :=
  if c.isDrop then edgeXq A c.k else edgeXp A c.k

/-- Center `y`-coordinate of crossing `c : CrossDesc A.edges.length`. -/
def crossY {F : Type} {n : Nat} (A : NormABP F n) (c : CrossDesc A.edges.length) : Nat :=
  edgeY c.i.val

/-- Strict horizontal separation `edgeXp A k + 50 ≤ edgeXq A k` for edge `k`. -/
theorem edgeXp_lt_edgeXq {F : Type} {n : Nat} (A : NormABP F n) (k : Fin A.edges.length) :
    edgeXp A k + 50 ≤ edgeXq A k := by
  have hk := k.isLt
  have hwf := A.wf A.edges[k.val] (List.getElem_mem hk)
  have hu1 : A.edges[k.val].u + 1 ≤ A.edges[k.val].v := hwf.1
  have hmul : (A.edges[k.val].u + 1) * vertStride A.edges.length ≤
      A.edges[k.val].v * vertStride A.edges.length :=
    Nat.mul_le_mul_right _ hu1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [edgeXp, edgeXq, vertStride] at *
  omega

/-- Canonical `Nodup` list of all crossings `(i, isDrop, k)` (`i < k`) where `crossX` lies strictly
between `edgeXp A i` and `edgeXq A i`. -/
def normCrossings {F : Type} {n : Nat} (A : NormABP F n) : List (CrossDesc A.edges.length) :=
  (List.finRange A.edges.length).flatMap fun i =>
    (List.finRange A.edges.length).flatMap fun k =>
      if hik : i.val < k.val then
        ([false, true].filter fun (isDrop : Bool) =>
          let xc := if isDrop then edgeXq A k else edgeXp A k
          decide (edgeXp A i < xc ∧ xc < edgeXq A i)).map fun isDrop =>
            ⟨i, k, isDrop, hik⟩
      else []

/-- Quadratic upper bound `(normCrossings A).length ≤ 2 * E * E`. -/
theorem normCrossings_length_le {F : Type} {n : Nat} (A : NormABP F n) :
    (normCrossings A).length ≤ 2 * A.edges.length * A.edges.length := by
  let E := A.edges.length
  have hsub : ∀ xs : List (Fin E),
      (xs.flatMap fun i =>
        (List.finRange E).flatMap fun k =>
          if hik : i.val < k.val then
            ([false, true].filter fun (isDrop : Bool) =>
              let xc := if isDrop then edgeXq A k else edgeXp A k
              decide (edgeXp A i < xc ∧ xc < edgeXq A i)).map fun isDrop =>
                (⟨i, k, isDrop, hik⟩ : CrossDesc E)
          else []).length ≤ xs.length * (2 * E) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i is ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hinner : ∀ ks : List (Fin E),
            (ks.flatMap fun k =>
              if hik : i.val < k.val then
                ([false, true].filter fun (isDrop : Bool) =>
                  let xc := if isDrop then edgeXq A k else edgeXp A k
                  decide (edgeXp A i < xc ∧ xc < edgeXq A i)).map fun isDrop =>
                    (⟨i, k, isDrop, hik⟩ : CrossDesc E)
              else []).length ≤ ks.length * 2 := by
          intro ks
          induction ks with
          | nil => simp
          | cons k ks ihk =>
              rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
              have h2 : (if hik : i.val < k.val then
                  ([false, true].filter fun (isDrop : Bool) =>
                    let xc := if isDrop then edgeXq A k else edgeXp A k
                    decide (edgeXp A i < xc ∧ xc < edgeXq A i)).map fun isDrop =>
                      (⟨i, k, isDrop, hik⟩ : CrossDesc E)
                  else []).length ≤ 2 := by
                split_ifs
                · rw [List.length_map]
                  exact (List.length_filter_le _ _).trans (by decide)
                · simp
              omega
        have hfin := hinner (List.finRange E)
        rw [List.length_finRange] at hfin
        omega
  have h1 := hsub (List.finRange E)
  rw [List.length_finRange] at h1
  calc (normCrossings A).length ≤ E * (2 * E) := h1
    _ = 2 * E * E := by ring

/-- Duplicate-freeness of `(normCrossings A)`. -/
theorem normCrossings_nodup {F : Type} {n : Nat} (A : NormABP F n) :
    (normCrossings A).Nodup := by
  let f : CrossDesc A.edges.length → Fin A.edges.length × Fin A.edges.length × Bool :=
    fun c => (c.i, c.k, c.isDrop)
  have hf : Function.Injective f := by
    intro a b h
    cases a; cases b; simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  refine List.Nodup.of_map f ?_
  dsimp only [normCrossings]
  have hnd : ∀ (is : List (Fin A.edges.length)), is.Nodup →
      ((is.flatMap fun i =>
        (List.finRange A.edges.length).flatMap fun k =>
          if hik : i.val < k.val then
            ([false, true].filter fun (isDrop : Bool) =>
              let xc := if isDrop then edgeXq A k else edgeXp A k
              decide (edgeXp A i < xc ∧ xc < edgeXq A i)).map fun isDrop =>
                ⟨i, k, isDrop, hik⟩
          else []).map f).Nodup := by
    intro is his
    induction is with
    | nil => simp
    | cons i is ih =>
        obtain ⟨hi_nin, his_nd⟩ := List.nodup_cons.mp his
        rw [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨?_, ih his_nd, ?_⟩
        · have hks : ∀ (ks : List (Fin A.edges.length)), ks.Nodup →
              ((ks.flatMap fun k =>
                if hik : i.val < k.val then
                  ([false, true].filter fun (isDrop : Bool) =>
                    let xc := if isDrop then edgeXq A k else edgeXp A k
                    decide (edgeXp A i < xc ∧ xc < edgeXq A i)).map fun isDrop =>
                      ⟨i, k, isDrop, hik⟩
                else []).map f).Nodup := by
            intro ks hks'
            induction ks with
            | nil => simp
            | cons k ks ihk =>
                obtain ⟨hk_nin, hks_nd⟩ := List.nodup_cons.mp hks'
                rw [List.flatMap_cons, List.map_append, List.nodup_append]
                refine ⟨?_, ihk hks_nd, ?_⟩
                · split_ifs
                  · rw [List.map_map]
                    refine ((List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩).filter
                      _).map ?_
                    intro a b hab
                    simp only [Function.comp_def, f, Prod.mk.injEq] at hab
                    exact hab.2.2
                  · simp
                · intro p hp1 p hp2 heq
                  subst heq
                  rw [List.mem_map] at hp1 hp2
                  rcases hp1 with ⟨c1, hc1, rfl⟩
                  rcases hp2 with ⟨c2, hc2, heq'⟩
                  have hk1 : c1.k = k := by
                    split_ifs at hc1
                    · rcases List.mem_map.mp hc1 with ⟨_, _, rfl⟩; rfl
                    · cases hc1
                  have hk2 : c2.k ∈ ks := by
                    rcases List.mem_flatMap.mp hc2 with ⟨k', hk', hmem⟩
                    split_ifs at hmem
                    · rcases List.mem_map.mp hmem with ⟨_, _, rfl⟩; exact hk'
                    · cases hmem
                  have heqk : c1.k = c2.k := by
                    simp only [f, Prod.mk.injEq] at heq'; exact heq'.2.1.symm
                  exact hk_nin (hk1 ▸ heqk ▸ hk2)
          exact hks (List.finRange _) (List.nodup_finRange _)
        · intro p hp1 p hp2 heq
          subst heq
          rw [List.mem_map] at hp1 hp2
          rcases hp1 with ⟨c1, hc1, rfl⟩
          rcases hp2 with ⟨c2, hc2, heq'⟩
          have hi1 : c1.i = i := by
            rcases List.mem_flatMap.mp hc1 with ⟨k', _, hmem⟩
            split_ifs at hmem
            · rcases List.mem_map.mp hmem with ⟨_, _, rfl⟩; rfl
            · cases hmem
          have hi2 : c2.i ∈ is := by
            rcases List.mem_flatMap.mp hc2 with ⟨i', hi', hmem⟩
            rcases List.mem_flatMap.mp hmem with ⟨k', _, hmem2⟩
            split_ifs at hmem2
            · rcases List.mem_map.mp hmem2 with ⟨_, _, rfl⟩; exact hi'
            · cases hmem2
          have heqi : c1.i = c2.i := by
            simp only [f, Prod.mk.injEq] at heq'; exact heq'.1.symm
          exact hi_nin (hi1 ▸ heqi ▸ hi2)
  exact hnd (List.finRange _) (List.nodup_finRange _)

/-- Canonical slot index identifying both the `m` B-vertices and `m` W-vertices of `abpToPlanarBip`.
Each slot `s` pairs `(b_s, w_s)` at the exact same index in `Fin (V + 1 + 3 * C + 4 * E)`. -/
inductive SideSlot (V E C : Nat) where
  | v (idx : Fin V)
  | back
  | hex (c : Fin C) (p : Fin 3)
  | seg (k : Fin E) (s : Fin 4)
  deriving DecidableEq, Repr

/-- Total bipartite side size `V + 1 + 3 * C + 4 * E`. -/
def sideCard (V E C : Nat) : Nat := V + 1 + 3 * C + 4 * E

/-- Encode `SideSlot V E C` into `Fin (sideCard V E C)`. -/
def sideToFin {V E C : Nat} : SideSlot V E C → Fin (sideCard V E C)
  | .v idx => ⟨idx.val, by dsimp [sideCard]; omega⟩
  | .back => ⟨V, by dsimp [sideCard]; omega⟩
  | .hex c p => ⟨V + 1 + 3 * c.val + p.val, by dsimp [sideCard]; omega⟩
  | .seg k s => ⟨V + 1 + 3 * C + 4 * k.val + s.val, by dsimp [sideCard]; omega⟩

/-- Decode `Fin (sideCard V E C)` into `SideSlot V E C`. -/
def finToSide {V E C : Nat} (x : Fin (sideCard V E C)) : SideSlot V E C :=
  if h1 : x.val < V then
    .v ⟨x.val, h1⟩
  else if h2 : x.val = V then
    .back
  else if h3 : x.val < V + 1 + 3 * C then
    let r := x.val - (V + 1)
    .hex ⟨r / 3, by omega⟩ ⟨r % 3, Nat.mod_lt _ (by decide)⟩
  else
    let r := x.val - (V + 1 + 3 * C)
    have hx : x.val < V + 1 + 3 * C + 4 * E := x.isLt
    .seg ⟨r / 4, by omega⟩ ⟨r % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact equivalence `SideSlot V E C ≃ Fin (sideCard V E C)`. -/
def sideEquiv (V E C : Nat) : SideSlot V E C ≃ Fin (sideCard V E C) where
  toFun := sideToFin
  invFun := finToSide
  left_inv s := by
    cases s with
    | v idx =>
        simp [sideToFin, finToSide, idx.isLt]
    | back =>
        simp [sideToFin, finToSide]
    | hex c p =>
        have hlt : V + 1 + 3 * c.val + p.val < V + 1 + 3 * C := by omega
        have hnot1 : ¬ V + 1 + 3 * c.val + p.val < V := by omega
        have hnot2 : ¬ V + 1 + 3 * c.val + p.val = V := by omega
        simp only [sideToFin, finToSide, hnot1, hnot2, hlt, ↓reduceDIte]
        have hr : V + 1 + 3 * c.val + p.val - (V + 1) = 3 * c.val + p.val := by omega
        have hdiv : (3 * c.val + p.val) / 3 = c.val := by omega
        have hmod : (3 * c.val + p.val) % 3 = p.val := by omega
        simp [hr, hdiv, hmod]
    | seg k s =>
        have hnot1 : ¬ V + 1 + 3 * C + 4 * k.val + s.val < V := by omega
        have hnot2 : ¬ V + 1 + 3 * C + 4 * k.val + s.val = V := by omega
        have hnot3 : ¬ V + 1 + 3 * C + 4 * k.val + s.val < V + 1 + 3 * C := by omega
        simp only [sideToFin, finToSide, hnot1, hnot2, hnot3, ↓reduceDIte]
        have hr : V + 1 + 3 * C + 4 * k.val + s.val - (V + 1 + 3 * C) = 4 * k.val + s.val := by omega
        have hdiv : (4 * k.val + s.val) / 4 = k.val := by omega
        have hmod : (4 * k.val + s.val) % 4 = s.val := by omega
        simp [hr, hdiv, hmod]
  right_inv x := by
    dsimp only [finToSide]
    split_ifs with h1 h2 h3
    · simp [sideToFin]
    · simp [sideToFin, Fin.ext_iff, h2]
    · simp [sideToFin, Fin.ext_iff]
      omega
    · simp [sideToFin, Fin.ext_iff]
      omega

/-- Geometric lattice coordinates `slotPos A cs isW s : GridPoint` (`false` = B, `true` = W). -/
def slotPos {F : Type} {n : Nat} (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (isW : Bool) : SideSlot A.V A.edges.length cs.length → GridPoint
  | .v idx =>
      ⟨(idx.val : Int) * vertStride A.edges.length + if isW then 10 else 0, 0⟩
  | .back =>
      if isW then ⟨0, -20⟩
      else ⟨((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10, -20⟩
  | .hex c p =>
      let cr := cs[c.val]'(c.isLt)
      let xc : Int := crossX A cr
      let yc : Int := crossY A cr
      match isW, p.val with
      | false, 0 => ⟨xc - 3, yc⟩
      | false, 1 => ⟨xc, if cr.isDrop then yc + 3 else yc - 3⟩
      | false, _ => ⟨xc + 2, if cr.isDrop then yc - 2 else yc + 2⟩
      | true, 0 => ⟨xc + 3, yc⟩
      | true, 1 => ⟨xc, if cr.isDrop then yc - 3 else yc + 3⟩
      | true, _ => ⟨xc - 2, if cr.isDrop then yc + 2 else yc - 2⟩
  | .seg k s =>
      let xp : Int := edgeXp A k
      let xq : Int := edgeXq A k
      let yk : Int := edgeY k.val
      match isW, s.val with
      | false, 0 => ⟨xp, 10⟩
      | false, 1 => ⟨xp, yk - 1⟩
      | false, 2 => ⟨xq - 2, yk⟩
      | false, _ => ⟨xq, 12⟩
      | true, 0 => ⟨xp, 12⟩
      | true, 1 => ⟨xp + 2, yk⟩
      | true, 2 => ⟨xq, yk - 1⟩
      | true, _ => ⟨xq, 10⟩

/-- Helper collecting the ordered list of crossing indices on edge `k`'s riser (`isDrop = false`). -/
def riserCrossIdxs {F : Type} {n : Nat} (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (k : Fin A.edges.length) : List (Fin cs.length) :=
  (List.finRange cs.length).filter fun c =>
    decide (cs[c.val].k = k ∧ cs[c.val].isDrop = false)

/-- Helper collecting the ordered list of crossing indices on edge `k`'s track (sorted by `crossX`). -/
def trackCrossIdxs {F : Type} {n : Nat} (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (k : Fin A.edges.length) : List (Fin cs.length) :=
  ((List.finRange cs.length).filter fun c => decide (cs[c.val].i = k)).mergeSort
    fun c₁ c₂ => decide (crossX A cs[c₁.val] ≤ crossX A cs[c₂.val])

/-- Helper collecting the ordered list of crossing indices on edge `k`'s drop (decreasing `i`,
obtained by reversing the ascending-`i` `normCrossings` order). -/
def dropCrossIdxs {F : Type} {n : Nat} (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (k : Fin A.edges.length) : List (Fin cs.length) :=
  ((List.finRange cs.length).filter fun c =>
    decide (cs[c.val].k = k ∧ cs[c.val].isDrop = true)).reverse

/-- Raw signed bipartite edge over `SideSlot V E C` carrying its verified `±1` sign proof. -/
structure RawBipEdge (F : Type) (n V E C : Nat) where
  u : SideSlot V E C
  v : SideSlot V E C
  sgn : Int
  hsgn : sgn = 1 ∨ sgn = -1
  label : ABPLabel F n

/-- Wire chain builder connecting `wStart` sequentially through `(h.b, h.w)` pairs and returning
the list of generated edges together with the final `W`-port. -/
def chainCrossings {F : Type} [CommRing F] {n V E C : Nat} (pPort : Fin 3)
    (wStart : SideSlot V E C) :
    List (Fin C) → List (RawBipEdge F n V E C) × SideSlot V E C
  | [] => ([], wStart)
  | c :: cs =>
      let (rest, wEnd) := chainCrossings pPort (.hex c pPort) cs
      (⟨.hex c pPort, wStart, 1, Or.inl rfl, .const 1⟩ :: rest, wEnd)

/-- Bipartite edges generated along the orthogonal `(riser, track, drop)` path of ABP edge `k`. -/
def wireEdgesOfEdge {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (k : Fin A.edges.length) :
    List (RawBipEdge F n A.V A.edges.length cs.length) :=
  let e := A.edges[k.val]'(k.isLt)
  have he_mem : e ∈ A.edges := List.getElem_mem k.isLt
  have he_wf := A.wf e he_mem
  let u : Fin A.V := ⟨e.u, Nat.lt_trans he_wf.1 he_wf.2⟩
  let v : Fin A.V := ⟨e.v, he_wf.2⟩
  let r1 := chainCrossings (1 : Fin 3) (.seg k 0) (riserCrossIdxs A cs k)
  let t1 := chainCrossings (0 : Fin 3) (.seg k 1) (trackCrossIdxs A cs k)
  let d1 := chainCrossings (1 : Fin 3) (.seg k 2) (dropCrossIdxs A cs k)
  [ ⟨.seg k 0, .v u, 1, Or.inl rfl, e.label⟩,
    ⟨.seg k 0, .seg k 0, 1, Or.inl rfl, .const 1⟩ ] ++ r1.1 ++
  [ ⟨.seg k 1, r1.2, 1, Or.inl rfl, .const 1⟩,
    ⟨.seg k 1, .seg k 1, 1, Or.inl rfl, .const 1⟩ ] ++ t1.1 ++
  [ ⟨.seg k 2, t1.2, 1, Or.inl rfl, .const 1⟩,
    ⟨.seg k 2, .seg k 2, 1, Or.inl rfl, .const 1⟩ ] ++ d1.1 ++
  [ ⟨.seg k 3, d1.2, 1, Or.inl rfl, .const 1⟩,
    ⟨.seg k 3, .seg k 3, 1, Or.inl rfl, .const 1⟩,
    ⟨.v v, .seg k 3, 1, Or.inl rfl, .const 1⟩ ]

/-- Raw signed bipartite edges over `SideSlot A.V A.edges.length cs.length`. -/
def abpRawEdges {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) :
    List (RawBipEdge F n A.V A.edges.length cs.length) :=
  let V := A.V
  let E := A.edges.length
  let C := cs.length
  let vloops : List (RawBipEdge F n V E C) :=
    (List.finRange V).filterMap fun v =>
      if 1 ≤ v.val ∧ v.val ≤ V - 2 then
        some ⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩
      else none
  let back0Sgn : Int := if V % 2 = 0 then 1 else -1
  let back0Hsgn : back0Sgn = 1 ∨ back0Sgn = -1 := by
    dsimp only [back0Sgn]; split_ifs <;> simp
  let backEdges : List (RawBipEdge F n V E C) :=
    [ ⟨.back, .v ⟨V - 1, by have := A.hV; omega⟩, back0Sgn, back0Hsgn, .const 1⟩,
      ⟨.back, .back, 1, Or.inl rfl, .const 1⟩,
      ⟨.v ⟨0, by have := A.hV; omega⟩, .back, 1, Or.inl rfl, .const 1⟩ ]
  let hexEdges : List (RawBipEdge F n V E C) :=
    (List.finRange C).flatMap fun c =>
      [ ⟨.hex c 1, .hex c 0, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 2, .hex c 0, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 0, .hex c 1, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 2, .hex c 1, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 0, .hex c 2, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 1, .hex c 2, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 2, .hex c 2, -1, Or.inr rfl, .const (-1)⟩ ]
  let wireEdges : List (RawBipEdge F n V E C) :=
    (List.finRange E).flatMap (wireEdgesOfEdge A cs)
  vloops ++ backEdges ++ hexEdges ++ wireEdges

/-- Convert `abpRawEdges A cs` into `List (BipEdge F n (sideCard A.V A.edges.length cs.length))`. -/
def abpBipEdges {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) :
    List (BipEdge F n (sideCard A.V A.edges.length cs.length)) :=
  (abpRawEdges A cs).map fun e =>
    { u := sideToFin e.u
      v := sideToFin e.v
      sgn := e.sgn
      hsgn := e.hsgn
      label := e.label }

/-- Polynomial edge-count upper bound on `abpBipEdges A (normCrossings A)`. -/
theorem abpBipEdges_length_le {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    (abpBipEdges A (normCrossings A)).length ≤
      A.V + 3 + 7 * (normCrossings A).length +
        A.edges.length * (10 + 3 * (normCrossings A).length) := by
  dsimp only [abpBipEdges, abpRawEdges]
  simp only [List.length_map, List.length_append]
  have hv : ((List.finRange A.V).filterMap fun v =>
      if 1 ≤ v.val ∧ v.val ≤ A.V - 2 then
        some (⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩ :
          RawBipEdge F n A.V A.edges.length (normCrossings A).length)
      else none).length ≤ A.V :=
    (List.length_filterMap_le _ _).trans (by simp)
  have hhex : ((List.finRange (normCrossings A).length).flatMap fun c =>
      ([⟨.hex c 1, .hex c 0, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 2, .hex c 0, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 0, .hex c 1, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 2, .hex c 1, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 0, .hex c 2, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 1, .hex c 2, 1, Or.inl rfl, .const 1⟩,
        ⟨.hex c 2, .hex c 2, -1, Or.inr rfl, .const (-1)⟩] :
          List (RawBipEdge F n A.V A.edges.length (normCrossings A).length))).length =
      7 * (normCrossings A).length := by
    have haux : ∀ xs : List (Fin (normCrossings A).length),
        (xs.flatMap fun c => ([⟨.hex c 1, .hex c 0, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 0, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 0, .hex c 1, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 1, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 0, .hex c 2, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 1, .hex c 2, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 2, -1, Or.inr rfl, .const (-1)⟩] :
            List (RawBipEdge F n A.V A.edges.length (normCrossings A).length))).length =
          7 * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
    rw [haux, List.length_finRange]
  have hchain : ∀ (pPort : Fin 3) (w0 : SideSlot A.V A.edges.length (normCrossings A).length)
      (ls : List (Fin (normCrossings A).length)),
      (chainCrossings (F := F) (n := n) pPort w0 ls).1.length = ls.length := by
    intro pPort w0 ls; induction ls generalizing w0 with
    | nil => rfl
    | cons _ _ ih => simp [chainCrossings, ih]
  have hitem : ∀ k : Fin A.edges.length,
      (wireEdgesOfEdge A (normCrossings A) k).length ≤ 10 + 3 * (normCrossings A).length := by
    intro k
    dsimp only [wireEdgesOfEdge]
    simp only [List.length_append, List.length_cons, List.length_nil, hchain]
    have hr : (riserCrossIdxs A (normCrossings A) k).length ≤ (normCrossings A).length := by
      dsimp only [riserCrossIdxs]; exact (List.length_filter_le _ _).trans (by simp)
    have ht : (trackCrossIdxs A (normCrossings A) k).length ≤ (normCrossings A).length := by
      dsimp only [trackCrossIdxs]
      rw [List.length_mergeSort]
      exact (List.length_filter_le _ _).trans (by simp)
    have hd : (dropCrossIdxs A (normCrossings A) k).length ≤ (normCrossings A).length := by
      dsimp only [dropCrossIdxs]
      rw [List.length_reverse]
      exact (List.length_filter_le _ _).trans (by simp)
    omega
  have hwire_aux : ∀ ks : List (Fin A.edges.length),
      (ks.flatMap (wireEdgesOfEdge A (normCrossings A))).length ≤
        ks.length * (10 + 3 * (normCrossings A).length) := by
    intro ks; induction ks with
    | nil => simp
    | cons k ks ihk =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have := hitem k; omega
  have hwire := hwire_aux (List.finRange A.edges.length)
  rw [List.length_finRange] at hwire
  simp only [List.length_cons, List.length_nil]
  omega

/-- Horizontal coordinate `edgeXp A k` (when `isDrop = false`) or `edgeXq A k` (`true`). -/
def portX {F : Type} {n : Nat} (A : NormABP F n) (isDrop : Bool)
    (k : Fin A.edges.length) : Nat :=
  if isDrop then edgeXq A k else edgeXp A k

private def portBlock {F : Type} {n : Nat} (A : NormABP F n) (isDrop : Bool)
    (k : Fin A.edges.length) : Nat :=
  if isDrop then A.edges[k.val].v - 1 else A.edges[k.val].u

/-- Horizontal port coordinate bounds for `portX A isDrop k`. -/
theorem portX_bounds {F : Type} {n : Nat} (A : NormABP F n) (isDrop : Bool)
    (k : Fin A.edges.length) :
    let E := A.edges.length
    let S := vertStride E
    let b := portBlock A isDrop k
    b < A.V ∧
    (if isDrop then b * S + 10 * E + 60 ≤ portX A isDrop k ∧ portX A isDrop k ≤ b * S + 20 * E + 50
     else b * S + 20 ≤ portX A isDrop k ∧ portX A isDrop k ≤ b * S + 10 * E + 10) := by
  have he := A.wf A.edges[k.val] (List.getElem_mem k.isLt)
  have hk := k.isLt
  dsimp only [portBlock, portX, edgeXp, edgeXq, vertStride]
  cases isDrop
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, by omega, by omega⟩
  · simp only [↓reduceIte]
    have hv1 : 1 ≤ A.edges[k.val].v := by omega
    have hmul : A.edges[k.val].v * (20 * (A.edges.length + 3)) =
        (A.edges[k.val].v - 1) * (20 * (A.edges.length + 3)) + 20 * (A.edges.length + 3) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hv1]
    rw [hmul]
    refine ⟨by omega, by omega, by omega⟩

/-- Every distinct pair `(d₁, k₁) ≠ (d₂, k₂)` has `|portX A d₁ k₁ - portX A d₂ k₂| ≥ 10`. -/
theorem portX_sep {F : Type} {n : Nat} (A : NormABP F n)
    (d₁ d₂ : Bool) (k₁ k₂ : Fin A.edges.length) (hne : (d₁, k₁) ≠ (d₂, k₂)) :
    portX A d₁ k₁ + 10 ≤ portX A d₂ k₂ ∨ portX A d₂ k₂ + 10 ≤ portX A d₁ k₁ := by
  let E := A.edges.length
  let S := vertStride E
  let b₁ := portBlock A d₁ k₁
  let b₂ := portBlock A d₂ k₂
  have hb₁ := portX_bounds A d₁ k₁
  have hb₂ := portX_bounds A d₂ k₂
  dsimp only at hb₁ hb₂
  dsimp only [vertStride] at hb₁ hb₂
  by_cases hlt : b₁ < b₂
  · left
    have hmul : (b₁ + 1) * S ≤ b₂ * S := Nat.mul_le_mul_right S hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [b₁, b₂, S, E, vertStride] at hmul
    cases d₁ <;> cases d₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂ <;> omega
  · by_cases hgt : b₂ < b₁
    · right
      have hmul : (b₂ + 1) * S ≤ b₁ * S := Nat.mul_le_mul_right S hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [b₁, b₂, S, E, vertStride] at hmul
      cases d₁ <;> cases d₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂ <;> omega
    · have hbeq : b₁ = b₂ := by omega
      have hbeq' : portBlock A d₁ k₁ = portBlock A d₂ k₂ := hbeq
      have hmul_eq : portBlock A d₁ k₁ * vertStride A.edges.length =
          portBlock A d₂ k₂ * vertStride A.edges.length := congrArg (· * vertStride A.edges.length) hbeq'
      dsimp only [vertStride] at hmul_eq
      rw [hmul_eq] at hb₁
      cases d₁ <;> cases d₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂
      · have hkne : k₁.val ≠ k₂.val := fun h => hne (by ext <;> simp [Fin.ext h])
        dsimp only [portBlock] at hbeq'
        simp only [Bool.false_eq_true, ↓reduceIte] at hbeq'
        dsimp only [portX, edgeXp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbeq']
        rcases lt_or_gt_of_ne hkne with hlt' | hgt'
        · left; omega
        · right; omega
      · left; omega
      · right; omega
      · have hkne : k₁.val ≠ k₂.val := fun h => hne (by ext <;> simp [Fin.ext h])
        dsimp only [portBlock] at hbeq'
        simp only [↓reduceIte] at hbeq'
        have h1 := (A.wf A.edges[k₁.val] (List.getElem_mem k₁.isLt)).1
        have h2 := (A.wf A.edges[k₂.val] (List.getElem_mem k₂.isLt)).1
        have hkv : A.edges[k₁.val].v = A.edges[k₂.val].v := by omega
        have hv2 : 1 ≤ A.edges[k₂.val].v := by omega
        have hm : 20 * (A.edges.length + 3) ≤ A.edges[k₂.val].v * (20 * (A.edges.length + 3)) := by
          simpa [Nat.one_mul] using Nat.mul_le_mul_right (20 * (A.edges.length + 3)) hv2
        dsimp only [portX, edgeXq]
        simp only [↓reduceIte]
        rw [hkv]
        rcases lt_or_gt_of_ne hkne with hlt' | hgt'
        · right; dsimp only [vertStride] at *; omega
        · left; dsimp only [vertStride] at *; omega

/-- Every port `portX A d k` is separated by at least `10` from every vertex gadget `(v*S, v*S+10)`. -/
theorem portX_vert_sep {F : Type} {n : Nat} (A : NormABP F n) (v : Fin A.V)
    (d : Bool) (k : Fin A.edges.length) :
    let S := vertStride A.edges.length
    (v.val * S + 20 ≤ portX A d k ∨ portX A d k + 10 ≤ v.val * S) ∧
    (v.val * S + 10 + 10 ≤ portX A d k ∨ portX A d k + 10 ≤ v.val * S) := by
  let E := A.edges.length
  let S := vertStride E
  let b := portBlock A d k
  have hb := portX_bounds A d k
  dsimp only at hb
  dsimp only [vertStride] at hb
  by_cases hvb : v.val ≤ b
  · have hmul : v.val * S ≤ b * S := Nat.mul_le_mul_right S hvb
    dsimp only [b, S, E, vertStride] at hmul
    dsimp only [vertStride]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;>
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · have hbv : b + 1 ≤ v.val := by omega
    have hmul : (b + 1) * S ≤ v.val * S := Nat.mul_le_mul_right S hbv
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [b, S, E, vertStride] at hmul
    dsimp only [vertStride]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;>
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

/-- Local relative coordinate `(dx, dy)` of `M_hex` port `(isDrop, isW, p)`. -/
def hexLocalPt (isDrop isW : Bool) (p : Fin 3) : Int × Int :=
  match isW, p.val with
  | false, 0 => (-3, 0)
  | false, 1 => (0, if isDrop then 3 else -3)
  | false, _ => (2, if isDrop then -2 else 2)
  | true, 0 => (3, 0)
  | true, 1 => (0, if isDrop then -3 else 3)
  | true, _ => (-2, if isDrop then 2 else -2)

private theorem hexLocalPt_inj :
    ∀ (d isW₁ isW₂ : Bool) (p₁ p₂ : Fin 3),
      hexLocalPt d isW₁ p₁ = hexLocalPt d isW₂ p₂ → isW₁ = isW₂ ∧ p₁ = p₂ := by
  decide

private theorem hexLocalPt_box :
    ∀ (d isW : Bool) (p : Fin 3),
      -3 ≤ (hexLocalPt d isW p).1 ∧ (hexLocalPt d isW p).1 ≤ 3 ∧
      -3 ≤ (hexLocalPt d isW p).2 ∧ (hexLocalPt d isW p).2 ≤ 3 := by
  decide

/-- Shift a crossing `M_hex` port by its center `(crossX, crossY)`. -/
theorem slotPos_hex_eq_add {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) (p : Fin 3) :
    let cr := cs[c.val]'(c.isLt)
    let lp := hexLocalPt cr.isDrop isW p
    slotPos A cs isW (.hex c p) = ⟨(crossX A cr : Int) + lp.1, (crossY A cr : Int) + lp.2⟩ := by
  rcases p with ⟨pv, hp⟩
  rcases (show pv = 0 ∨ pv = 1 ∨ pv = 2 by omega) with rfl | rfl | rfl <;>
  cases isW <;> cases hd : cs[c.val].isDrop <;>
    (dsimp only [slotPos, hexLocalPt]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
     try (rw [GridPoint.mk.injEq]; exact ⟨by omega, by omega⟩))

/-- Bounding box `[xc - 3, xc + 3] × [yc - 3, yc + 3]` (`yc - 3 ≥ 37`) for `M_hex` vertices. -/
theorem slotPos_hex_box {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) (p : Fin 3) :
    let cr := cs[c.val]'(c.isLt)
    (crossX A cr : Int) - 3 ≤ (slotPos A cs isW (.hex c p)).x ∧
    (slotPos A cs isW (.hex c p)).x ≤ (crossX A cr : Int) + 3 ∧
    (crossY A cr : Int) - 3 ≤ (slotPos A cs isW (.hex c p)).y ∧
    (slotPos A cs isW (.hex c p)).y ≤ (crossY A cr : Int) + 3 ∧
    37 ≤ (slotPos A cs isW (.hex c p)).y := by
  have hcy : 40 ≤ (crossY A cs[c.val] : Int) := by dsimp only [crossY, edgeY]; omega
  rw [slotPos_hex_eq_add]
  have hbox := hexLocalPt_box cs[c.val].isDrop isW p
  dsimp only
  omega

/-- Bounding box and `y`-band coordinates for edge segment vertices `.seg k s`. -/
theorem slotPos_seg_box {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (k : Fin A.edges.length) (s : Fin 4) :
    let px : Int := portX A (decide (s.val ≥ 2)) k
    px - 2 ≤ (slotPos A cs isW (.seg k s)).x ∧
    (slotPos A cs isW (.seg k s)).x ≤ px + 2 ∧
    ((s.val = 0 ∨ s.val = 3) →
      (slotPos A cs isW (.seg k s)).y = 10 ∨ (slotPos A cs isW (.seg k s)).y = 12) ∧
    ((s.val = 1 ∨ s.val = 2) →
      (edgeY k.val : Int) - 1 ≤ (slotPos A cs isW (.seg k s)).y ∧
      (slotPos A cs isW (.seg k s)).y ≤ (edgeY k.val : Int)) ∧
    10 ≤ (slotPos A cs isW (.seg k s)).y := by
  have hky : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
  dsimp only [slotPos, portX]
  cases isW <;> fin_cases s <;> simp <;> omega

private def segLocalPt (xp xq yk : Int) (isW : Bool) (s : Nat) : GridPoint :=
  match isW, s with
  | false, 0 => ⟨xp, 10⟩
  | false, 1 => ⟨xp, yk - 1⟩
  | false, 2 => ⟨xq - 2, yk⟩
  | false, _ => ⟨xq, 12⟩
  | true, 0 => ⟨xp, 12⟩
  | true, 1 => ⟨xp + 2, yk⟩
  | true, 2 => ⟨xq, yk - 1⟩
  | true, _ => ⟨xq, 10⟩

private theorem segLocalPt_inj (xp xq yk : Int) (hx : xp + 10 ≤ xq) (hy : 40 ≤ yk)
    (isW₁ isW₂ : Bool) (s₁ s₂ : Fin 4)
    (h : segLocalPt xp xq yk isW₁ s₁.val = segLocalPt xp xq yk isW₂ s₂.val) :
    isW₁ = isW₂ ∧ s₁ = s₂ := by
  rcases s₁ with ⟨s₁v, hs₁⟩; rcases s₂ with ⟨s₂v, hs₂⟩
  rcases (show s₁v = 0 ∨ s₁v = 1 ∨ s₁v = 2 ∨ s₁v = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show s₂v = 0 ∨ s₂v = 1 ∨ s₂v = 2 ∨ s₂v = 3 by omega) with rfl | rfl | rfl | rfl <;>
  cases isW₁ <;> cases isW₂ <;>
    (simp only [segLocalPt, GridPoint.mk.injEq] at h
     first | exact ⟨rfl, rfl⟩ | omega)

/-- Identity `crossX A c = portX A c.isDrop c.k`. -/
theorem crossX_eq_portX {F : Type} {n : Nat} (A : NormABP F n)
    (c : CrossDesc A.edges.length) :
    crossX A c = portX A c.isDrop c.k := rfl

/-- Injectivity of lattice embedding `slotPos` across `(isW, SideSlot)`. -/
theorem slotPos_inj {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (hcs_nd : cs.Nodup)
    (isW₁ isW₂ : Bool) (s₁ s₂ : SideSlot A.V A.edges.length cs.length)
    (h : slotPos A cs isW₁ s₁ = slotPos A cs isW₂ s₂) :
    isW₁ = isW₂ ∧ s₁ = s₂ := by
  have hx := congrArg GridPoint.x h
  have hy := congrArg GridPoint.y h
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hv_x : ∀ w i, (slotPos A cs w (.v i)).x =
      (i.val : Int) * vertStride A.edges.length + if w then 10 else 0 := fun _ _ => rfl
  have hv_y : ∀ w i, (slotPos A cs w (.v i)).y = 0 := fun _ _ => rfl
  have hbk_y : ∀ w, (slotPos A cs w .back).y = -20 := fun w => by cases w <;> rfl
  cases s₁ with
  | v i₁ =>
      cases s₂ with
      | v i₂ =>
          rw [hv_x, hv_x] at hx
          have hi : i₁ = i₂ := Fin.ext (by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hm : (i₁.val + 1) * vertStride A.edges.length ≤
                  i₂.val * vertStride A.edges.length := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, Nat.one_mul] at hm
              cases isW₁ <;> cases isW₂ <;> simp at hx <;> omega
            · have hm : (i₂.val + 1) * vertStride A.edges.length ≤
                  i₁.val * vertStride A.edges.length := Nat.mul_le_mul_right _ hgt
              rw [Nat.add_mul, Nat.one_mul] at hm
              cases isW₁ <;> cases isW₂ <;> simp at hx <;> omega)
          subst hi
          cases isW₁ <;> cases isW₂ <;> simp at hx <;> exact ⟨rfl, rfl⟩
      | back => rw [hv_y, hbk_y] at hy; omega
      | hex c₂ p₂ =>
          have hb := (slotPos_hex_box A cs isW₂ c₂ p₂).2.2.2.2
          rw [hv_y] at hy; omega
      | seg k₂ s₂ =>
          have hb := (slotPos_seg_box A cs isW₂ k₂ s₂).2.2.2.2
          rw [hv_y] at hy; omega
  | back =>
      cases s₂ with
      | v i₂ => rw [hbk_y, hv_y] at hy; omega
      | back =>
          have hV := A.hV
          have hS1 : (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
            have : 1 ≤ A.V - 1 := by omega
            nlinarith
          cases isW₁ <;> cases isW₂ <;> simp only [slotPos, Bool.false_eq_true, ↓reduceIte] at hx <;>
            first | exact ⟨rfl, rfl⟩ | omega
      | hex c₂ p₂ =>
          have hb := (slotPos_hex_box A cs isW₂ c₂ p₂).2.2.2.2
          rw [hbk_y] at hy; omega
      | seg k₂ s₂ =>
          have hb := (slotPos_seg_box A cs isW₂ k₂ s₂).2.2.2.2
          rw [hbk_y] at hy; omega
  | hex c₁ p₁ =>
      have hb₁ := slotPos_hex_box A cs isW₁ c₁ p₁
      cases s₂ with
      | v i₂ => rw [hv_y] at hy; omega
      | back => rw [hbk_y] at hy; omega
      | hex c₂ p₂ =>
          have hb₂ := slotPos_hex_box A cs isW₂ c₂ p₂
          dsimp only at hb₁ hb₂
          rw [crossX_eq_portX] at hb₁ hb₂
          have hport_eq : (cs[c₁.val].isDrop, cs[c₁.val].k) =
              (cs[c₂.val].isDrop, cs[c₂.val].k) := by
            by_contra hne
            have hsep := portX_sep A cs[c₁.val].isDrop cs[c₂.val].isDrop
              cs[c₁.val].k cs[c₂.val].k hne
            omega
          have hi_eq : cs[c₁.val].i = cs[c₂.val].i := by
            dsimp only [crossY, edgeY] at hb₁ hb₂
            exact Fin.ext (by omega)
          have hcr_eq : cs[c₁.val] = cs[c₂.val] := by
            cases h1 : cs[c₁.val] with | mk i₁ k₁ d₁ hk1 =>
            cases h2 : cs[c₂.val] with | mk i₂ k₂ d₂ hk2 =>
            rw [h1, h2] at hport_eq hi_eq
            simp only [Prod.mk.injEq] at hport_eq
            rcases hport_eq with ⟨rfl, rfl⟩
            simp only at hi_eq; subst hi_eq; rfl
          have hc_eq : c₁ = c₂ := (List.nodup_iff_injective_getElem.mp hcs_nd)
            (a₁ := c₁) (a₂ := c₂) hcr_eq
          subst hc_eq
          rw [slotPos_hex_eq_add, slotPos_hex_eq_add] at hx hy
          dsimp only at hx hy
          have hl : hexLocalPt cs[c₁.val].isDrop isW₁ p₁ =
              hexLocalPt cs[c₁.val].isDrop isW₂ p₂ := by
            ext <;> omega
          obtain ⟨hw, hp⟩ := hexLocalPt_inj cs[c₁.val].isDrop isW₁ isW₂ p₁ p₂ hl
          exact ⟨hw, congrArg (SideSlot.hex c₁) hp⟩
      | seg k₂ s₂ =>
          have hb₂ := slotPos_seg_box A cs isW₂ k₂ s₂
          dsimp only at hb₁ hb₂
          rw [crossX_eq_portX] at hb₁
          have hport_eq : (cs[c₁.val].isDrop, cs[c₁.val].k) = (decide (s₂.val ≥ 2), k₂) := by
            by_contra hne
            have hsep := portX_sep A cs[c₁.val].isDrop (decide (s₂.val ≥ 2)) cs[c₁.val].k k₂ hne
            omega
          have hki : cs[c₁.val].k = k₂ := (Prod.mk.inj hport_eq).2
          have hik : cs[c₁.val].i.val < k₂.val := hki ▸ cs[c₁.val].hik
          exfalso
          by_cases hs03 : s₂.val = 0 ∨ s₂.val = 3
          · rcases hb₂.2.2.1 hs03 with h10 | h12 <;> omega
          · have hs12 : s₂.val = 1 ∨ s₂.val = 2 := by omega
            have hsegY := hb₂.2.2.2.1 hs12
            dsimp only [crossY, edgeY] at hb₁ hsegY
            omega
  | seg k₁ s₁ =>
      have hb₁ := slotPos_seg_box A cs isW₁ k₁ s₁
      cases s₂ with
      | v i₂ => rw [hv_y] at hy; omega
      | back => rw [hbk_y] at hy; omega
      | hex c₂ p₂ =>
          have hb₂ := slotPos_hex_box A cs isW₂ c₂ p₂
          dsimp only at hb₁ hb₂
          rw [crossX_eq_portX] at hb₂
          have hport_eq : (decide (s₁.val ≥ 2), k₁) = (cs[c₂.val].isDrop, cs[c₂.val].k) := by
            by_contra hne
            have hsep := portX_sep A (decide (s₁.val ≥ 2)) cs[c₂.val].isDrop k₁ cs[c₂.val].k hne
            omega
          have hki : cs[c₂.val].k = k₁ := (Prod.mk.inj hport_eq).2.symm
          have hik : cs[c₂.val].i.val < k₁.val := hki ▸ cs[c₂.val].hik
          exfalso
          by_cases hs03 : s₁.val = 0 ∨ s₁.val = 3
          · rcases hb₁.2.2.1 hs03 with h10 | h12 <;> omega
          · have hs12 : s₁.val = 1 ∨ s₁.val = 2 := by omega
            have hsegY := hb₁.2.2.2.1 hs12
            dsimp only [crossY, edgeY] at hb₂ hsegY
            omega
      | seg k₂ s₂ =>
          have hb₂ := slotPos_seg_box A cs isW₂ k₂ s₂
          dsimp only at hb₁ hb₂
          have hport_eq : (decide (s₁.val ≥ 2), k₁) = (decide (s₂.val ≥ 2), k₂) := by
            by_contra hne
            have hsep := portX_sep A (decide (s₁.val ≥ 2)) (decide (s₂.val ≥ 2)) k₁ k₂ hne
            omega
          have hk_eq : k₁ = k₂ := (Prod.mk.inj hport_eq).2
          subst hk_eq
          have hxpq : (edgeXp A k₁ : Int) + 10 ≤ (edgeXq A k₁ : Int) := by
            have := edgeXp_lt_edgeXq A k₁; omega
          have hY40 : 40 ≤ (edgeY k₁.val : Int) := by dsimp only [edgeY]; omega
          have hseg : segLocalPt (edgeXp A k₁) (edgeXq A k₁) (edgeY k₁.val) isW₁ s₁.val =
              segLocalPt (edgeXp A k₁) (edgeXq A k₁) (edgeY k₁.val) isW₂ s₂.val := by
            simpa only [slotPos, segLocalPt] using h
          obtain ⟨hw, hs⟩ := segLocalPt_inj _ _ _ hxpq hY40 isW₁ isW₂ s₁ s₂ hseg
          exact ⟨hw, congrArg (SideSlot.seg k₁) hs⟩

/-! ## Section 3: Graph Simplicity & Straight-Line Planar Drawing Verification -/

private theorem list_nodup_filterMap_of_inj {α β : Type} {f : α → Option β}
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    ∀ {xs : List α}, xs.Nodup → (xs.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      dsimp only [List.filterMap_cons]
      cases hfx : f x with
      | none => exact list_nodup_filterMap_of_inj hinj hxs
      | some b =>
          rw [List.nodup_cons]
          refine ⟨fun hb => ?_, list_nodup_filterMap_of_inj hinj hxs⟩
          rcases List.mem_filterMap.mp hb with ⟨y, hy, hfy⟩
          exact hx ((hinj x y b hfx hfy) ▸ hy)

private theorem chainCrossings_mem_u {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) (w0 : SideSlot V E C) (ls : List (Fin C))
    {e : RawBipEdge F n V E C} (he : e ∈ (chainCrossings pPort w0 ls).1) :
    ∃ c ∈ ls, e.u = .hex c pPort ∧
      ((∃ c' ∈ ls, e.v = .hex c' pPort) ∨ e.v = w0) ∧
      e.sgn = 1 ∧ e.label = .const 1 := by
  induction ls generalizing w0 with
  | nil => simp [chainCrossings] at he
  | cons c cs ih =>
      dsimp only [chainCrossings] at he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact ⟨c, List.mem_cons_self, rfl, Or.inr rfl, rfl, rfl⟩
      · obtain ⟨c', hc', hu, hv, hs, hl⟩ := ih (.hex c pPort) hrest
        refine ⟨c', List.mem_cons_of_mem c hc', hu, ?_, hs, hl⟩
        rcases hv with ⟨c'', hc'', hv'⟩ | hv'
        · exact Or.inl ⟨c'', List.mem_cons_of_mem c hc'', hv'⟩
        · exact Or.inl ⟨c, List.mem_cons_self, hv'⟩

private theorem chainCrossings_pairs_nodup {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) (w0 : SideSlot V E C) (ls : List (Fin C)) (hls : ls.Nodup) :
    ((chainCrossings (F := F) (n := n) pPort w0 ls).1.map fun e => (e.u, e.v)).Nodup := by
  induction ls generalizing w0 with
  | nil => simp [chainCrossings]
  | cons c cs ih =>
      obtain ⟨hc, hcs⟩ := List.nodup_cons.mp hls
      dsimp only [chainCrossings]
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (.hex c pPort) hcs⟩
      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
      obtain ⟨c', hc', hu, _⟩ := chainCrossings_mem_u pPort (.hex c pPort) cs he
      dsimp only at heq
      rw [hu] at heq
      have hcc' : c = c' := (SideSlot.hex.inj (Prod.mk.inj heq).1).1.symm
      exact hc (hcc' ▸ hc')

private theorem list_nodup_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ x, x ∈ f a₁ → x ∈ f a₂ → a₁ = a₂) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: as, hnd, hf, hdj => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf a List.mem_cons_self,
        list_nodup_flatMap has (fun x hx => hf x (List.mem_cons_of_mem a hx))
          (fun a₁ h1 a₂ h2 => hdj a₁ (List.mem_cons_of_mem a h1) a₂ (List.mem_cons_of_mem a h2)),
        fun x hx1 y hy2 heq => ?_⟩
      subst heq
      rcases List.mem_flatMap.mp hy2 with ⟨b, hb, hxb⟩
      have hab := hdj a List.mem_cons_self b (List.mem_cons_of_mem a hb) x hx1 hxb
      exact ha (hab ▸ hb)

private theorem riserCrossIdxs_nodup_mem {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (k : Fin A.edges.length) :
    (riserCrossIdxs A cs k).Nodup ∧
    ∀ c ∈ riserCrossIdxs A cs k, cs[c.val].k = k ∧ cs[c.val].isDrop = false := by
  refine ⟨(List.nodup_finRange _).filter _, fun c hc => ?_⟩
  simp only [riserCrossIdxs, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hc
  exact hc

private theorem trackCrossIdxs_nodup_mem {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (k : Fin A.edges.length) :
    (trackCrossIdxs A cs k).Nodup ∧
    ∀ c ∈ trackCrossIdxs A cs k, cs[c.val].i = k := by
  have hnd : ((List.finRange cs.length).filter fun c => decide (cs[c.val].i = k)).Nodup :=
    (List.nodup_finRange _).filter _
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr hnd, fun c hc => ?_⟩
  have hc' := (List.mergeSort_perm _ _).mem_iff.mp hc
  simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hc'
  exact hc'

private theorem dropCrossIdxs_nodup_mem {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (k : Fin A.edges.length) :
    (dropCrossIdxs A cs k).Nodup ∧
    ∀ c ∈ dropCrossIdxs A cs k, cs[c.val].k = k ∧ cs[c.val].isDrop = true := by
  refine ⟨List.nodup_reverse.mpr ((List.nodup_finRange _).filter _), fun c hc => ?_⟩
  simp only [dropCrossIdxs, List.mem_reverse, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at hc
  exact hc

private theorem chainCrossings_end_mem {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) (w0 : SideSlot V E C) (ls : List (Fin C)) :
    (chainCrossings (F := F) (n := n) pPort w0 ls).2 = w0 ∨
    ∃ c ∈ ls, (chainCrossings (F := F) (n := n) pPort w0 ls).2 = .hex c pPort := by
  induction ls generalizing w0 with
  | nil => left; rfl
  | cons a as ih =>
      dsimp only [chainCrossings]
      rcases ih (.hex a pPort) with h | ⟨c, hc, h⟩
      · exact Or.inr ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem a hc, h⟩

private theorem list_nodup_disjoint_of_append {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ → x ∉ l₂) → (l₁ ++ l₂).Nodup :=
  fun h1 h2 hdj => List.nodup_append.mpr ⟨h1, h2, fun a ha _b hb heq => hdj a ha (heq ▸ hb)⟩

private def wireTag? {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) :
    SideSlot A.V A.edges.length cs.length × SideSlot A.V A.edges.length cs.length →
      Option (Fin A.edges.length)
  | (.seg k _, _) => some k
  | (.v _, .seg k _) => some k
  | (.hex c p, _) =>
      if p.val = 0 then some cs[c.val].i
      else if p.val = 1 then some cs[c.val].k
      else none
  | _ => none

private def edgeSectionTag {V E C : Nat} :
    SideSlot V E C × SideSlot V E C → Nat
  | (.v _, .v _) => 0
  | (.back, _) => 1
  | (_, .back) => 1
  | (.hex _ p₁, .hex _ p₂) =>
      if (p₁.val = 0 ∧ p₂.val = 0) ∨ (p₁.val = 1 ∧ p₂.val = 1) then 3 else 2
  | _ => 3

private theorem wireEdgesOfEdge_pairs_nodup {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (k : Fin A.edges.length) :
    ((wireEdgesOfEdge A cs k).map fun e => (e.u, e.v)).Nodup ∧
    ∀ e ∈ wireEdgesOfEdge A cs k,
      wireTag? A cs (e.u, e.v) = some k ∧ edgeSectionTag (e.u, e.v) = 3 := by
  dsimp only [wireEdgesOfEdge]
  let r1 := chainCrossings (F := F) (n := n) (V := A.V) (1 : Fin 3)
    (.seg k 0) (riserCrossIdxs A cs k)
  let t1 := chainCrossings (F := F) (n := n) (V := A.V) (0 : Fin 3)
    (.seg k 1) (trackCrossIdxs A cs k)
  let d1 := chainCrossings (F := F) (n := n) (V := A.V) (1 : Fin 3)
    (.seg k 2) (dropCrossIdxs A cs k)
  have hr := riserCrossIdxs_nodup_mem A cs k
  have ht := trackCrossIdxs_nodup_mem A cs k
  have hd := dropCrossIdxs_nodup_mem A cs k
  have hr_u : ∀ e ∈ r1.1,
      ∃ c, e.u = .hex c 1 ∧ cs[c.val].k = k ∧ cs[c.val].isDrop = false ∧
        (e.v = .seg k 0 ∨ ∃ c', e.v = .hex c' 1) := fun e he => by
    obtain ⟨c, hc, hu, hv, _⟩ := chainCrossings_mem_u 1 (.seg k 0) _ he
    exact ⟨c, hu, (hr.2 c hc).1, (hr.2 c hc).2, hv.elim (fun ⟨c', _, h⟩ => Or.inr ⟨c', h⟩) Or.inl⟩
  have ht_u : ∀ e ∈ t1.1,
      ∃ c, e.u = .hex c 0 ∧ cs[c.val].i = k ∧
        (e.v = .seg k 1 ∨ ∃ c', e.v = .hex c' 0) := fun e he => by
    obtain ⟨c, hc, hu, hv, _⟩ := chainCrossings_mem_u 0 (.seg k 1) _ he
    exact ⟨c, hu, ht.2 c hc, hv.elim (fun ⟨c', _, h⟩ => Or.inr ⟨c', h⟩) Or.inl⟩
  have hd_u : ∀ e ∈ d1.1,
      ∃ c, e.u = .hex c 1 ∧ cs[c.val].k = k ∧ cs[c.val].isDrop = true ∧
        (e.v = .seg k 2 ∨ ∃ c', e.v = .hex c' 1) := fun e he => by
    obtain ⟨c, hc, hu, hv, _⟩ := chainCrossings_mem_u 1 (.seg k 2) _ he
    exact ⟨c, hu, (hd.2 c hc).1, (hd.2 c hc).2, hv.elim (fun ⟨c', _, h⟩ => Or.inr ⟨c', h⟩) Or.inl⟩
  have hdisj_of_u : ∀ {l₁ l₂ : List (RawBipEdge F n A.V A.edges.length cs.length)},
      (l₁.map fun e => (e.u, e.v)).Nodup → (l₂.map fun e => (e.u, e.v)).Nodup →
      (∀ e₁ ∈ l₁, ∀ e₂ ∈ l₂, e₁.u ≠ e₂.u) →
      ((l₁ ++ l₂).map fun e => (e.u, e.v)).Nodup := by
    intro l₁ l₂ h1 h2 hne
    rw [List.map_append]
    refine list_nodup_disjoint_of_append h1 h2 fun p hp1 hp2 => ?_
    rcases List.mem_map.mp hp1 with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨e₂, he₂, heq⟩
    exact hne e₁ he₁ e₂ he₂ (Prod.mk.inj heq).1.symm
  have hr2_ne : r1.2 ≠ .seg k 1 := by
    rcases chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 0) (riserCrossIdxs A cs k) with h | ⟨c, _, h⟩
    · rw [h]; intro heq; exact absurd (SideSlot.seg.inj heq).2 (by decide)
    · rw [h]; intro heq; cases heq
  have ht2_ne : t1.2 ≠ .seg k 2 := by
    rcases chainCrossings_end_mem (F := F) (n := n) 0 (.seg k 1) (trackCrossIdxs A cs k) with h | ⟨c, _, h⟩
    · rw [h]; intro heq; exact absurd (SideSlot.seg.inj heq).2 (by decide)
    · rw [h]; intro heq; cases heq
  have hd2_ne : d1.2 ≠ .seg k 3 := by
    rcases chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 2) (dropCrossIdxs A cs k) with h | ⟨c, _, h⟩
    · rw [h]; intro heq; exact absurd (SideSlot.seg.inj heq).2 (by decide)
    · rw [h]; intro heq; cases heq
  have hr_nd := chainCrossings_pairs_nodup (F := F) (n := n) (V := A.V) 1 (.seg k 0) _ hr.1
  have ht_nd := chainCrossings_pairs_nodup (F := F) (n := n) (V := A.V) 0 (.seg k 1) _ ht.1
  have hd_nd := chainCrossings_pairs_nodup (F := F) (n := n) (V := A.V) 1 (.seg k 2) _ hd.1
  have hu_pair : ∀ {a b c d : SideSlot A.V A.edges.length cs.length}, b ≠ d →
      List.Nodup (([⟨a, b, 1, Or.inl rfl, .const 1⟩, ⟨c, d, 1, Or.inl rfl, .const 1⟩] :
        List (RawBipEdge F n A.V A.edges.length cs.length)).map fun e => (e.u, e.v)) := by
    intro a b c d hne
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, Prod.mk.injEq,
      not_and, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact fun _ => hne
  let vSrc : Fin A.V := ⟨A.edges[k.val].u,
    Nat.lt_trans (A.wf _ (List.getElem_mem k.isLt)).1 (A.wf _ (List.getElem_mem k.isLt)).2⟩
  let vDst : Fin A.V := ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩
  let b0L : List (RawBipEdge F n A.V A.edges.length cs.length) :=
    [⟨.seg k 0, .v vSrc, 1, Or.inl rfl, A.edges[k.val].label⟩,
     ⟨.seg k 0, .seg k 0, 1, Or.inl rfl, .const 1⟩]
  let b1L : List (RawBipEdge F n A.V A.edges.length cs.length) :=
    [⟨.seg k 1, r1.2, 1, Or.inl rfl, .const 1⟩, ⟨.seg k 1, .seg k 1, 1, Or.inl rfl, .const 1⟩]
  let b2L : List (RawBipEdge F n A.V A.edges.length cs.length) :=
    [⟨.seg k 2, t1.2, 1, Or.inl rfl, .const 1⟩, ⟨.seg k 2, .seg k 2, 1, Or.inl rfl, .const 1⟩]
  let b3L : List (RawBipEdge F n A.V A.edges.length cs.length) :=
    [⟨.seg k 3, d1.2, 1, Or.inl rfl, .const 1⟩, ⟨.seg k 3, .seg k 3, 1, Or.inl rfl, .const 1⟩,
     ⟨.v vDst, .seg k 3, 1, Or.inl rfl, .const 1⟩]
  have hb3_nd : (b3L.map fun e => (e.u, e.v)).Nodup := by
    simp only [b3L, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false, not_and, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨fun _ => hd2_ne, fun h => by cases h⟩, fun h => by cases h⟩
  constructor
  · have h6 : ((d1.1 ++ b3L).map fun e => (e.u, e.v)).Nodup := by
      refine hdisj_of_u hd_nd hb3_nd fun e₁ he₁ e₂ he₂ heq => ?_
      obtain ⟨c, hc, _⟩ := hd_u e₁ he₁
      rw [hc] at heq
      simp only [b3L, List.mem_cons, List.not_mem_nil, or_false] at he₂
      rcases he₂ with rfl | rfl | rfl <;> cases heq
    have h5 : ((b2L ++ (d1.1 ++ b3L)).map fun e => (e.u, e.v)).Nodup := by
      refine hdisj_of_u (hu_pair ht2_ne) h6 fun e₁ he₁ e₂ he₂ heq => ?_
      simp only [b2L, List.mem_cons, List.not_mem_nil, or_false] at he₁
      have hu1 : e₁.u = .seg k 2 := by rcases he₁ with rfl | rfl <;> rfl
      rw [hu1] at heq
      rcases List.mem_append.mp he₂ with h₂ | h₂
      · obtain ⟨c, hc, _⟩ := hd_u e₂ h₂; rw [hc] at heq; cases heq
      · simp only [b3L, List.mem_cons, List.not_mem_nil, or_false] at h₂
        rcases h₂ with rfl | rfl | rfl
        · exact absurd (SideSlot.seg.inj heq).2 (by decide)
        · exact absurd (SideSlot.seg.inj heq).2 (by decide)
        · cases heq
    have h4 : ((t1.1 ++ (b2L ++ (d1.1 ++ b3L))).map fun e => (e.u, e.v)).Nodup := by
      refine hdisj_of_u ht_nd h5 fun e₁ he₁ e₂ he₂ heq => ?_
      obtain ⟨c, hc, _⟩ := ht_u e₁ he₁
      rw [hc] at heq
      rcases List.mem_append.mp he₂ with h₂ | h₂
      · simp only [b2L, List.mem_cons, List.not_mem_nil, or_false] at h₂
        rcases h₂ with rfl | rfl <;> cases heq
      · rcases List.mem_append.mp h₂ with h₂ | h₂
        · obtain ⟨c', hc', _⟩ := hd_u e₂ h₂; rw [hc'] at heq
          exact absurd (SideSlot.hex.inj heq).2 (by decide)
        · simp only [b3L, List.mem_cons, List.not_mem_nil, or_false] at h₂
          rcases h₂ with rfl | rfl | rfl <;> cases heq
    have h3 : ((b1L ++ (t1.1 ++ (b2L ++ (d1.1 ++ b3L)))).map fun e => (e.u, e.v)).Nodup := by
      refine hdisj_of_u (hu_pair hr2_ne) h4 fun e₁ he₁ e₂ he₂ heq => ?_
      simp only [b1L, List.mem_cons, List.not_mem_nil, or_false] at he₁
      have hu1 : e₁.u = .seg k 1 := by rcases he₁ with rfl | rfl <;> rfl
      rw [hu1] at heq
      rcases List.mem_append.mp he₂ with h₂ | h₂
      · obtain ⟨c, hc, _⟩ := ht_u e₂ h₂; rw [hc] at heq; cases heq
      · rcases List.mem_append.mp h₂ with h₂ | h₂
        · simp only [b2L, List.mem_cons, List.not_mem_nil, or_false] at h₂
          rcases h₂ with rfl | rfl <;> exact absurd (SideSlot.seg.inj heq).2 (by decide)
        · rcases List.mem_append.mp h₂ with h₂ | h₂
          · obtain ⟨c, hc, _⟩ := hd_u e₂ h₂; rw [hc] at heq; cases heq
          · simp only [b3L, List.mem_cons, List.not_mem_nil, or_false] at h₂
            rcases h₂ with rfl | rfl | rfl
            · exact absurd (SideSlot.seg.inj heq).2 (by decide)
            · exact absurd (SideSlot.seg.inj heq).2 (by decide)
            · cases heq
    have h2 : ((r1.1 ++ (b1L ++ (t1.1 ++ (b2L ++ (d1.1 ++ b3L))))).map fun e => (e.u, e.v)).Nodup := by
      refine hdisj_of_u hr_nd h3 fun e₁ he₁ e₂ he₂ heq => ?_
      obtain ⟨c, hc, _, hd_f, _⟩ := hr_u e₁ he₁
      rw [hc] at heq
      rcases List.mem_append.mp he₂ with h₂ | h₂
      · simp only [b1L, List.mem_cons, List.not_mem_nil, or_false] at h₂
        rcases h₂ with rfl | rfl <;> cases heq
      · rcases List.mem_append.mp h₂ with h₂ | h₂
        · obtain ⟨c', hc', _⟩ := ht_u e₂ h₂; rw [hc'] at heq
          exact absurd (SideSlot.hex.inj heq).2 (by decide)
        · rcases List.mem_append.mp h₂ with h₂ | h₂
          · simp only [b2L, List.mem_cons, List.not_mem_nil, or_false] at h₂
            rcases h₂ with rfl | rfl <;> cases heq
          · rcases List.mem_append.mp h₂ with h₂ | h₂
            · obtain ⟨c', hc', _, hd_t, _⟩ := hd_u e₂ h₂; rw [hc'] at heq
              have hcc := (SideSlot.hex.inj heq).1
              rw [hcc, hd_t] at hd_f; cases hd_f
            · simp only [b3L, List.mem_cons, List.not_mem_nil, or_false] at h₂
              rcases h₂ with rfl | rfl | rfl <;> cases heq
    have hb0_nd : (b0L.map fun e => (e.u, e.v)).Nodup := hu_pair (fun h => by cases h)
    have h1 := hdisj_of_u hb0_nd h2 fun e₁ he₁ e₂ he₂ heq => by
      simp only [b0L, List.mem_cons, List.not_mem_nil, or_false] at he₁
      have hu1 : e₁.u = .seg k 0 := by rcases he₁ with rfl | rfl <;> rfl
      rw [hu1] at heq
      rcases List.mem_append.mp he₂ with h₂ | h₂
      · obtain ⟨c, hc, _⟩ := hr_u e₂ h₂; rw [hc] at heq; cases heq
      · rcases List.mem_append.mp h₂ with h₂ | h₂
        · simp only [b1L, List.mem_cons, List.not_mem_nil, or_false] at h₂
          rcases h₂ with rfl | rfl <;> exact absurd (SideSlot.seg.inj heq).2 (by decide)
        · rcases List.mem_append.mp h₂ with h₂ | h₂
          · obtain ⟨c, hc, _⟩ := ht_u e₂ h₂; rw [hc] at heq; cases heq
          · rcases List.mem_append.mp h₂ with h₂ | h₂
            · simp only [b2L, List.mem_cons, List.not_mem_nil, or_false] at h₂
              rcases h₂ with rfl | rfl <;> exact absurd (SideSlot.seg.inj heq).2 (by decide)
            · rcases List.mem_append.mp h₂ with h₂ | h₂
              · obtain ⟨c, hc, _⟩ := hd_u e₂ h₂; rw [hc] at heq; cases heq
              · simp only [b3L, List.mem_cons, List.not_mem_nil, or_false] at h₂
                rcases h₂ with rfl | rfl | rfl
                · exact absurd (SideSlot.seg.inj heq).2 (by decide)
                · exact absurd (SideSlot.seg.inj heq).2 (by decide)
                · cases heq
    simpa only [b0L, b1L, b2L, b3L, List.append_assoc] using h1
  · intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · obtain ⟨c, hu, hc, _, hv⟩ := hr_u e h_r
      rw [hu]; refine ⟨by simp [wireTag?, hc], ?_⟩
      rcases hv with hv | ⟨c', hv⟩ <;> rw [hv] <;> simp [edgeSectionTag]
    · refine ⟨rfl, ?_⟩
      rcases chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 0) (riserCrossIdxs A cs k) with
        h | ⟨_, _, h⟩ <;> rw [h] <;> simp [edgeSectionTag]
    · exact ⟨rfl, rfl⟩
    · obtain ⟨c, hu, hc, hv⟩ := ht_u e h_t
      rw [hu]; refine ⟨by simp [wireTag?, hc], ?_⟩
      rcases hv with hv | ⟨c', hv⟩ <;> rw [hv] <;> simp [edgeSectionTag]
    · refine ⟨rfl, ?_⟩
      rcases chainCrossings_end_mem (F := F) (n := n) 0 (.seg k 1) (trackCrossIdxs A cs k) with
        h | ⟨_, _, h⟩ <;> rw [h] <;> simp [edgeSectionTag]
    · exact ⟨rfl, rfl⟩
    · obtain ⟨c, hu, hc, _, hv⟩ := hd_u e h_d
      rw [hu]; refine ⟨by simp [wireTag?, hc], ?_⟩
      rcases hv with hv | ⟨c', hv⟩ <;> rw [hv] <;> simp [edgeSectionTag]
    · refine ⟨rfl, ?_⟩
      rcases chainCrossings_end_mem (F := F) (n := n) 1 (.seg k 2) (dropCrossIdxs A cs k) with
        h | ⟨_, _, h⟩ <;> rw [h] <;> simp [edgeSectionTag]
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- Every crossing-resolved ABP graph `abpBipEdges A cs` is bipartite-simple (`BipEdgesSimple`). -/
theorem abpBipEdges_simple {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) :
    BipEdgesSimple (abpBipEdges A cs) := by
  have hraw : ((abpRawEdges A cs).map fun e => (e.u, e.v)).Nodup := by
    dsimp only [abpRawEdges]
    have hv_nd : (((List.finRange A.V).filterMap fun v =>
        if 1 ≤ v.val ∧ v.val ≤ A.V - 2 then
          some (⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩ :
            RawBipEdge F n A.V A.edges.length cs.length)
        else none).map fun e => (e.u, e.v)).Nodup := by
      have hfm := list_nodup_filterMap_of_inj (f := fun v : Fin A.V =>
        if 1 ≤ v.val ∧ v.val ≤ A.V - 2 then
          some (⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩ :
            RawBipEdge F n A.V A.edges.length cs.length)
        else none) (fun a₁ a₂ b h1 h2 => by
          split_ifs at h1 h2
          have heq := Option.some.inj (h1.trans h2.symm)
          injection heq with hu
          exact SideSlot.v.inj hu) (List.nodup_finRange A.V)
      have hinj : ∀ e₁ ∈ ((List.finRange A.V).filterMap fun v =>
            if 1 ≤ v.val ∧ v.val ≤ A.V - 2 then
              some (⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩ :
                RawBipEdge F n A.V A.edges.length cs.length)
            else none),
          ∀ e₂ ∈ ((List.finRange A.V).filterMap fun v =>
            if 1 ≤ v.val ∧ v.val ≤ A.V - 2 then
              some (⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩ :
                RawBipEdge F n A.V A.edges.length cs.length)
            else none),
          (e₁.u, e₁.v) = (e₂.u, e₂.v) → e₁ = e₂ := by
        intro e₁ he1 e₂ he2 heq
        rcases List.mem_filterMap.mp he1 with ⟨v₁, _, hv1⟩
        rcases List.mem_filterMap.mp he2 with ⟨v₂, _, hv2⟩
        split_ifs at hv1 hv2
        have h1 := Option.some.inj hv1; have h2 := Option.some.inj hv2
        subst h1; subst h2
        have : v₁ = v₂ := SideSlot.v.inj (Prod.mk.inj heq).1
        subst this; rfl
      exact List.Nodup.map_on hinj hfm
    have hbk_nd : List.Nodup (([⟨.back, .v ⟨A.V - 1, by have := A.hV; omega⟩,
          if A.V % 2 = 0 then 1 else -1, by split_ifs <;> simp, .const 1⟩,
        ⟨.back, .back, 1, Or.inl rfl, .const 1⟩,
        ⟨.v ⟨0, by have := A.hV; omega⟩, .back, 1, Or.inl rfl, .const 1⟩] :
        List (RawBipEdge F n A.V A.edges.length cs.length)).map fun e => (e.u, e.v)) := by
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
        List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => ?_, ?_, List.nodup_nil⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        cases h.1
      · simp only [List.not_mem_nil, not_false_eq_true]
    have hhex_nd : (((List.finRange cs.length).flatMap fun c =>
        ([⟨.hex c 1, .hex c 0, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 0, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 0, .hex c 1, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 1, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 0, .hex c 2, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 1, .hex c 2, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 2, -1, Or.inr rfl, .const (-1)⟩] :
            List (RawBipEdge F n A.V A.edges.length cs.length))).map
          fun e => (e.u, e.v)).Nodup := by
      rw [List.map_flatMap]
      refine list_nodup_flatMap (List.nodup_finRange cs.length) (fun c _ => ?_) (fun c₁ _ c₂ _ p hx1 hx2 => by
        rcases List.mem_map.mp hx1 with ⟨e₁, he1, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨e₂, he2, heq⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he1 he2
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (SideSlot.hex.inj (Prod.mk.inj heq).1).1.symm)
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        Prod.mk.injEq, SideSlot.hex.injEq, List.not_mem_nil, or_false, not_and, not_or,
        List.nodup_nil, and_true]
      repeat' (constructor <;> try decide)
    have hwire_nd : (((List.finRange A.edges.length).flatMap (wireEdgesOfEdge A cs)).map
        fun e => (e.u, e.v)).Nodup := by
      rw [List.map_flatMap]
      refine list_nodup_flatMap (List.nodup_finRange A.edges.length)
        (fun k _ => (wireEdgesOfEdge_pairs_nodup A cs k).1) fun k₁ _ k₂ _ p hp1 hp2 => by
          rcases List.mem_map.mp hp1 with ⟨e₁, he1, rfl⟩
          rcases List.mem_map.mp hp2 with ⟨e₂, he2, heq⟩
          have h1 := (wireEdgesOfEdge_pairs_nodup A cs k₁).2 e₁ he1 |>.1
          have h2 := (wireEdgesOfEdge_pairs_nodup A cs k₂).2 e₂ he2 |>.1
          rw [heq] at h2
          exact Option.some.inj (h1.symm.trans h2)
    have htag0 : ∀ e ∈ ((List.finRange A.V).filterMap fun v =>
        if 1 ≤ v.val ∧ v.val ≤ A.V - 2 then
          some (⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩ :
            RawBipEdge F n A.V A.edges.length cs.length)
        else none), edgeSectionTag (e.u, e.v) = 0 := by
      intro e he; rcases List.mem_filterMap.mp he with ⟨v, _, hv⟩
      split_ifs at hv; cases Option.some.inj hv; rfl
    have htag1 : ∀ e ∈ ([⟨.back, .v ⟨A.V - 1, by have := A.hV; omega⟩,
          if A.V % 2 = 0 then 1 else -1, by split_ifs <;> simp, .const 1⟩,
        ⟨.back, .back, 1, Or.inl rfl, .const 1⟩,
        ⟨.v ⟨0, by have := A.hV; omega⟩, .back, 1, Or.inl rfl, .const 1⟩] :
        List (RawBipEdge F n A.V A.edges.length cs.length)), edgeSectionTag (e.u, e.v) = 1 := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> rfl
    have htag2 : ∀ e ∈ ((List.finRange cs.length).flatMap fun c =>
        ([⟨.hex c 1, .hex c 0, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 0, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 0, .hex c 1, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 1, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 0, .hex c 2, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 1, .hex c 2, 1, Or.inl rfl, .const 1⟩,
          ⟨.hex c 2, .hex c 2, -1, Or.inr rfl, .const (-1)⟩] :
            List (RawBipEdge F n A.V A.edges.length cs.length))),
        edgeSectionTag (e.u, e.v) = 2 := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨c, _, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have htag3 : ∀ e ∈ ((List.finRange A.edges.length).flatMap (wireEdgesOfEdge A cs)),
        edgeSectionTag (e.u, e.v) = 3 := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨k, _, hk⟩
      exact (wireEdgesOfEdge_pairs_nodup A cs k).2 e hk |>.2
    have hsec : ∀ {l₁ l₂ : List (RawBipEdge F n A.V A.edges.length cs.length)},
        (l₁.map fun e => (e.u, e.v)).Nodup → (l₂.map fun e => (e.u, e.v)).Nodup →
        (∀ e₁ ∈ l₁, ∀ e₂ ∈ l₂, edgeSectionTag (e₁.u, e₁.v) ≠ edgeSectionTag (e₂.u, e₂.v)) →
        ((l₁ ++ l₂).map fun e => (e.u, e.v)).Nodup := by
      intro l₁ l₂ h1 h2 hne
      rw [List.map_append]
      refine list_nodup_disjoint_of_append h1 h2 fun p hp1 hp2 => ?_
      rcases List.mem_map.mp hp1 with ⟨e₁, he1, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨e₂, he2, heq⟩
      have ha := hne e₁ he1 e₂ he2
      rw [heq] at ha; exact ha rfl
    have h01 := hsec hv_nd hbk_nd fun e₁ h1 e₂ h2 => by
      rw [htag0 e₁ h1, htag1 e₂ h2]; decide
    have h012 := hsec h01 hhex_nd fun e₁ h1 e₂ h2 => by
      rw [htag2 e₂ h2]
      rcases List.mem_append.mp h1 with h0 | h1'
      · rw [htag0 e₁ h0]; decide
      · rw [htag1 e₁ h1']; decide
    exact hsec h012 hwire_nd fun e₁ h1 e₂ h2 => by
      rw [htag3 e₂ h2]
      rcases List.mem_append.mp h1 with h01' | h2'
      · rcases List.mem_append.mp h01' with h0 | h1'
        · rw [htag0 e₁ h0]; decide
        · rw [htag1 e₁ h1']; decide
      · rw [htag2 e₁ h2']; decide
  dsimp only [BipEdgesSimple]
  have heq : (abpBipEdges A cs).map (fun e => (e.u, e.v)) =
      ((abpRawEdges A cs).map fun e => (e.u, e.v)).map
        fun p => (sideToFin p.1, sideToFin p.2) := by
    simp only [abpBipEdges, List.map_map]; rfl
  rw [heq]
  have hinj : Function.Injective (fun p : SideSlot A.V A.edges.length cs.length ×
      SideSlot A.V A.edges.length cs.length => (sideToFin p.1, sideToFin p.2)) := by
    intro p₁ p₂ heq
    exact Prod.ext ((sideEquiv A.V A.edges.length cs.length).injective (Prod.mk.inj heq).1)
      ((sideEquiv A.V A.edges.length cs.length).injective (Prod.mk.inj heq).2)
  exact List.Nodup.map hinj hraw
/-! ## Section 3B: Straight-Line Planar Drawing & Zero-Crossing Certification -/

/-- Shift a `GridPoint` by `(dx, dy)`. -/
def shiftPt (dx dy : Int) (p : GridPoint) : GridPoint :=
  ⟨dx + p.x, dy + p.y⟩

/-- Translation invariance of `orient2` under integer grid shifts `(dx, dy)`. -/
theorem orient2_shift (dx dy : Int) (a b c : GridPoint) :
    orient2 (shiftPt dx dy a) (shiftPt dx dy b) (shiftPt dx dy c) = orient2 a b c := by
  dsimp only [shiftPt, orient2]
  have h1 : dx + b.x - (dx + a.x) = b.x - a.x := by omega
  have h2 : dy + c.y - (dy + a.y) = c.y - a.y := by omega
  have h3 : dy + b.y - (dy + a.y) = b.y - a.y := by omega
  have h4 : dx + c.x - (dx + a.x) = c.x - a.x := by omega
  rw [h1, h2, h3, h4]

/-- Translation invariance of `onClosedSeg` under integer grid shifts. -/
theorem onClosedSeg_shift (dx dy : Int) (a b c : GridPoint) :
    onClosedSeg (shiftPt dx dy a) (shiftPt dx dy b) (shiftPt dx dy c) = onClosedSeg a b c := by
  dsimp only [onClosedSeg]
  rw [decide_eq_decide, orient2_shift]
  dsimp only [shiftPt]
  constructor
  · rintro ⟨ho, hx1, hx2, hy1, hy2⟩
    exact ⟨ho, by omega, by omega, by omega, by omega⟩
  · rintro ⟨ho, hx1, hx2, hy1, hy2⟩
    exact ⟨ho, by omega, by omega, by omega, by omega⟩

/-- Translation invariance of `segsOverlapAtShared` under shifts. -/
theorem segsOverlapAtShared_shift (dx dy : Int) (s a b : GridPoint) :
    segsOverlapAtShared (shiftPt dx dy s) (shiftPt dx dy a) (shiftPt dx dy b) =
      segsOverlapAtShared s a b := by
  dsimp only [segsOverlapAtShared]
  rw [decide_eq_decide, orient2_shift]
  dsimp only [shiftPt]
  have h1 : dx + a.x - (dx + s.x) = a.x - s.x := by omega
  have h2 : dx + b.x - (dx + s.x) = b.x - s.x := by omega
  have h3 : dy + a.y - (dy + s.y) = a.y - s.y := by omega
  have h4 : dy + b.y - (dy + s.y) = b.y - s.y := by omega
  rw [h1, h2, h3, h4]

/-- Translation invariance of `disjointSegsIntersect` under shifts. -/
theorem disjointSegsIntersect_shift (dx dy : Int) (p₁ q₁ p₂ q₂ : GridPoint) :
    disjointSegsIntersect (shiftPt dx dy p₁) (shiftPt dx dy q₁)
      (shiftPt dx dy p₂) (shiftPt dx dy q₂) = disjointSegsIntersect p₁ q₁ p₂ q₂ := by
  dsimp only [disjointSegsIntersect]
  have hbox : decide (min (shiftPt dx dy p₁).x (shiftPt dx dy q₁).x ≤
        max (shiftPt dx dy p₂).x (shiftPt dx dy q₂).x ∧
      min (shiftPt dx dy p₂).x (shiftPt dx dy q₂).x ≤
        max (shiftPt dx dy p₁).x (shiftPt dx dy q₁).x ∧
      min (shiftPt dx dy p₁).y (shiftPt dx dy q₁).y ≤
        max (shiftPt dx dy p₂).y (shiftPt dx dy q₂).y ∧
      min (shiftPt dx dy p₂).y (shiftPt dx dy q₂).y ≤
        max (shiftPt dx dy p₁).y (shiftPt dx dy q₁).y) =
      decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) := by
    rw [decide_eq_decide]; dsimp only [shiftPt]; omega
  rw [hbox]
  split_ifs
  · rfl
  · simp only [orient2_shift, onClosedSeg_shift]

/-- Six-vertex hexagonal crossover gadget bipartite graph. -/
def hexGadgetGraph : GJSGraph 6 :=
  graphFromEdges 6 [(1, 3), (2, 3), (0, 4), (2, 4), (0, 5), (1, 5), (2, 5)]

/-- Local integer-grid coordinates for the `6`-vertex crossover gadget. -/
def hexGadgetPos (isDrop : Bool) (v : Fin 6) : GridPoint :=
  let lp := if h : v.val < 3 then hexLocalPt isDrop false ⟨v.val, h⟩
    else hexLocalPt isDrop true ⟨v.val - 3, by omega⟩
  ⟨lp.1, lp.2⟩

private theorem hexGadget_valid_false :
    drawingValidBool hexGadgetGraph (hexGadgetPos false) = true := by
  decide

private theorem hexGadget_valid_true :
    drawingValidBool hexGadgetGraph (hexGadgetPos true) = true := by
  decide

private theorem list_unorderedPair_mem {α : Type} {l : List α} {a b : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (a, b) ∈ allUnorderedPairs l ∨ (b, a) ∈ allUnorderedPairs l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨_, hxnd⟩
      rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · left; exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb', rfl⟩)
      · right; exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha', rfl⟩)
      · rcases ih hxnd ha' hb' with h | h
        · left; exact List.mem_append_right _ h
        · right; exact List.mem_append_right _ h

/-- Zero internal crossings/overlaps inside `hexGadgetGraph`. -/
theorem hexGadget_internal_no_hit (d : Bool) :
    (∀ u₁ v₁ u₂ v₂ : Fin 6,
      hexGadgetGraph.adj u₁ v₁ = true → hexGadgetGraph.adj u₂ v₂ = true →
      u₁.val < v₁.val → u₂.val < v₂.val → (u₁, v₁) ≠ (u₂, v₂) →
      edgesIntersect (hexGadgetPos d) (u₁, v₁) (u₂, v₂) = false) ∧
    (∀ u₁ v₁ w : Fin 6,
      hexGadgetGraph.adj u₁ v₁ = true → u₁.val < v₁.val → w ≠ u₁ → w ≠ v₁ →
      onClosedSeg (hexGadgetPos d u₁) (hexGadgetPos d v₁) (hexGadgetPos d w) = false) := by
  cases d
  · have hv := validDrawing_of_drawingValidBool _ _ hexGadget_valid_false
    refine ⟨fun u₁ v₁ u₂ v₂ ha1 ha2 h1 h2 hne => ?_, fun u₁ v₁ w ha1 h1 hw1 hw2 => ?_⟩
    · have hnd := PNP.GraphKColoringCNFCore.nodup_orderedEdges hexGadgetGraph
      have hc := hv.2
      dsimp only [crossingCount] at hc
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hc
      have hm1 := (PNP.GraphKColoringCNFCore.mem_orderedEdges_iff hexGadgetGraph u₁ v₁).mpr ⟨h1, ha1⟩
      have hm2 := (PNP.GraphKColoringCNFCore.mem_orderedEdges_iff hexGadgetGraph u₂ v₂).mpr ⟨h2, ha2⟩
      have hsym : ∀ p₁ p₂ : Fin 6 × Fin 6, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          edgesIntersect (hexGadgetPos false) p₁ p₂ =
            edgesIntersect (hexGadgetPos false) p₂ p₁ := by
        decide
      rcases list_unorderedPair_mem hnd hm1 hm2 hne with h | h
      · cases hb : edgesIntersect (hexGadgetPos false) (u₁, v₁) (u₂, v₂)
        · rfl
        · exact absurd hb (hc _ h)
      · rw [hsym _ _ (Fin.ne_of_lt h1) (Fin.ne_of_lt h2)]
        cases hb : edgesIntersect (hexGadgetPos false) (u₂, v₂) (u₁, v₁)
        · rfl
        · exact absurd hb (hc _ h)
    · exact hv.1.2 (u₁, v₁)
        ((PNP.GraphKColoringCNFCore.mem_orderedEdges_iff hexGadgetGraph u₁ v₁).mpr ⟨h1, ha1⟩)
        w hw1 hw2
  · have hv := validDrawing_of_drawingValidBool _ _ hexGadget_valid_true
    refine ⟨fun u₁ v₁ u₂ v₂ ha1 ha2 h1 h2 hne => ?_, fun u₁ v₁ w ha1 h1 hw1 hw2 => ?_⟩
    · have hnd := PNP.GraphKColoringCNFCore.nodup_orderedEdges hexGadgetGraph
      have hc := hv.2
      dsimp only [crossingCount] at hc
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hc
      have hm1 := (PNP.GraphKColoringCNFCore.mem_orderedEdges_iff hexGadgetGraph u₁ v₁).mpr ⟨h1, ha1⟩
      have hm2 := (PNP.GraphKColoringCNFCore.mem_orderedEdges_iff hexGadgetGraph u₂ v₂).mpr ⟨h2, ha2⟩
      have hsym : ∀ p₁ p₂ : Fin 6 × Fin 6, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          edgesIntersect (hexGadgetPos true) p₁ p₂ =
            edgesIntersect (hexGadgetPos true) p₂ p₁ := by
        decide
      rcases list_unorderedPair_mem hnd hm1 hm2 hne with h | h
      · cases hb : edgesIntersect (hexGadgetPos true) (u₁, v₁) (u₂, v₂)
        · rfl
        · exact absurd hb (hc _ h)
      · rw [hsym _ _ (Fin.ne_of_lt h1) (Fin.ne_of_lt h2)]
        cases hb : edgesIntersect (hexGadgetPos true) (u₂, v₂) (u₁, v₁)
        · rfl
        · exact absurd hb (hc _ h)
    · exact hv.1.2 (u₁, v₁)
        ((PNP.GraphKColoringCNFCore.mem_orderedEdges_iff hexGadgetGraph u₁ v₁).mpr ⟨h1, ha1⟩)
        w hw1 hw2

/-- Characterization of `cr ∈ normCrossings A` via strict x-order. -/
theorem mem_normCrossings_iff {F : Type} {n : Nat} (A : NormABP F n)
    (cr : CrossDesc A.edges.length) :
    cr ∈ normCrossings A ↔
      edgeXp A cr.i < portX A cr.isDrop cr.k ∧ portX A cr.isDrop cr.k < edgeXq A cr.i := by
  dsimp only [normCrossings, portX]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hi⟩
    rw [List.mem_flatMap] at hi
    rcases hi with ⟨k, _, hk⟩
    split_ifs at hk with hik
    · rw [List.mem_map] at hk
      rcases hk with ⟨d, hd, rfl⟩
      rw [List.mem_filter] at hd
      exact of_decide_eq_true hd.2
    · cases hk
  · intro h
    refine ⟨cr.i, List.mem_finRange _, List.mem_flatMap.mpr ⟨cr.k, List.mem_finRange _, ?_⟩⟩
    rw [dite_eq_left cr.hik, List.mem_map]
    refine ⟨cr.isDrop, List.mem_filter.mpr ⟨by cases cr.isDrop <;> simp, decide_eq_true h⟩, ?_⟩
    cases cr; rfl

private theorem list_pairwise_flatMap {α β : Type} {R : β → β → Prop}
    {f : α → List β} {l : List α} {S : α → α → Prop}
    (hl : l.Pairwise S)
    (hf : ∀ a ∈ l, (f a).Pairwise R)
    (hcross : ∀ a ∈ l, ∀ b ∈ l, S a b → ∀ x ∈ f a, ∀ y ∈ f b, R x y) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rcases List.pairwise_cons.mp hl with ⟨hS, htl⟩
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hf a List.mem_cons_self,
        ih htl (fun x hx => hf x (List.mem_cons_of_mem a hx))
          (fun x hx y hy => hcross x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)), ?_⟩
      intro x hx y hy
      rcases List.mem_flatMap.mp hy with ⟨b, hb, hyb⟩
      exact hcross a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hS b hb) x hx y hyb

private theorem normCrossings_pairwise_i_le {F : Type} {n : Nat} (A : NormABP F n) :
    (normCrossings A).Pairwise fun a b => a.i.val ≤ b.i.val := by
  have hfin : ∀ m : Nat, (List.finRange m).Pairwise fun a b : Fin m => a.val < b.val := by
    intro m
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_finRange]
    exact hij
  refine list_pairwise_flatMap (hfin A.edges.length) ?_ ?_
  · intro i _
    refine list_pairwise_flatMap (hfin A.edges.length) ?_ ?_
    · intro k _
      split_ifs with hik
      · rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro _ _ _ _ _
        simp only [Nat.le_refl]
      · simp
    · intro k₁ _ k₂ _ _ x hx y hy
      split_ifs at hx hy
      · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
        exact Nat.le_refl _
      · cases hy
      · cases hx
      · cases hx
  · intro i₁ _ i₂ _ hlt x hx y hy
    rcases List.mem_flatMap.mp hx with ⟨k₁, _, hx1⟩
    rcases List.mem_flatMap.mp hy with ⟨k₂, _, hy2⟩
    split_ifs at hx1 <;> [rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩; cases hx1]
    split_ifs at hy2 <;> [rcases List.mem_map.mp hy2 with ⟨_, _, rfl⟩; cases hy2]
    exact Nat.le_of_lt hlt

private theorem pairwise_getElem_finRange_filter {C : Nat} (p : Fin C → Bool) :
    ((List.finRange C).filter p).Pairwise fun a b => a.val < b.val := by
  refine List.Pairwise.filter p ?_
  rw [List.pairwise_iff_getElem]
  intro i j _ _ hij
  simp [hij]

private theorem pairwise_reverse_iff {α : Type} {R : α → α → Prop} {l : List α} :
    l.reverse.Pairwise R ↔ l.Pairwise (fun a b => R b a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.reverse_cons, List.pairwise_append, List.pairwise_cons, ih]
      simp only [List.mem_reverse, List.mem_singleton]
      constructor
      · rintro ⟨h1, _, h3⟩
        exact List.pairwise_cons.mpr ⟨fun b hb => h3 b hb a rfl, h1⟩
      · intro h
        rcases List.pairwise_cons.mp h with ⟨h1, h2⟩
        exact ⟨h2, ⟨fun b hb => False.elim (List.not_mem_nil hb), List.Pairwise.nil⟩,
          fun b hb x hx => hx ▸ h1 b hb⟩

private theorem normCrossings_getElem_i_le {F : Type} {n : Nat} (A : NormABP F n)
    {c₁ c₂ : Fin (normCrossings A).length} (hlt : c₁.val < c₂.val) :
    let cs := normCrossings A
    cs[c₁.val].i.val ≤ cs[c₂.val].i.val :=
  (List.pairwise_iff_getElem.mp (normCrossings_pairwise_i_le A)) c₁.val c₂.val c₁.isLt c₂.isLt hlt

private theorem vertCrossIdxs_pairwise_i_lt {F : Type} {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) (isDrop : Bool) :
    let cs := normCrossings A
    ((List.finRange cs.length).filter fun c =>
      decide (cs[c.val].k = k ∧ cs[c.val].isDrop = isDrop)).Pairwise fun c₁ c₂ =>
      cs[c₁.val].i.val < cs[c₂.val].i.val := by
  let cs := normCrossings A
  have hp := pairwise_getElem_finRange_filter (fun c : Fin cs.length =>
    decide (cs[c.val].k = k ∧ cs[c.val].isDrop = isDrop))
  refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ hlt => ?_) hp
  have h1 : cs[c₁.val].k = k ∧ cs[c₁.val].isDrop = isDrop :=
    of_decide_eq_true (List.mem_filter.mp hc₁).2
  have h2 : cs[c₂.val].k = k ∧ cs[c₂.val].isDrop = isDrop :=
    of_decide_eq_true (List.mem_filter.mp hc₂).2
  have hle : cs[c₁.val].i.val ≤ cs[c₂.val].i.val := normCrossings_getElem_i_le A hlt
  have hne : cs[c₁.val] ≠ cs[c₂.val] := fun heq =>
    Nat.ne_of_lt hlt (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
      (normCrossings_nodup A)) (a₁ := c₁) (a₂ := c₂) heq))
  by_contra hnot
  dsimp only [cs] at hle hnot
  have hi : cs[c₁.val].i = cs[c₂.val].i := Fin.ext (by dsimp only [cs]; omega)
  apply hne
  cases hcr1 : cs[c₁.val] with | mk i₁ k₁ d₁ hi1 =>
  cases hcr2 : cs[c₂.val] with | mk i₂ k₂ d₂ hi2 =>
  rw [hcr1] at hi h1
  rw [hcr2] at hi h2
  dsimp only at hi h1 h2
  rcases h1 with ⟨rfl, rfl⟩
  rcases h2 with ⟨rfl, rfl⟩
  subst hi; rfl

private theorem riserCrossIdxs_pairwise_i_lt {F : Type} {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) :
    let cs := normCrossings A
    (riserCrossIdxs A cs k).Pairwise fun c₁ c₂ => cs[c₁.val].i.val < cs[c₂.val].i.val :=
  vertCrossIdxs_pairwise_i_lt A k false

private theorem dropCrossIdxs_pairwise_i_gt {F : Type} {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) :
    let cs := normCrossings A
    (dropCrossIdxs A cs k).Pairwise fun c₁ c₂ => cs[c₂.val].i.val < cs[c₁.val].i.val := by
  dsimp only [dropCrossIdxs]
  rw [pairwise_reverse_iff]
  exact vertCrossIdxs_pairwise_i_lt A k true

private theorem trackCrossIdxs_pairwise_x_sep {F : Type} {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) :
    let cs := normCrossings A
    (trackCrossIdxs A cs k).Pairwise fun c₁ c₂ => crossX A cs[c₁.val] + 10 ≤ crossX A cs[c₂.val] := by
  let cs := normCrossings A
  dsimp only [trackCrossIdxs]
  let p : Fin cs.length → Fin cs.length → Bool :=
    fun c₁ c₂ => decide (crossX A cs[c₁.val] ≤ crossX A cs[c₂.val])
  have hle : (((List.finRange cs.length).filter fun c =>
      decide (cs[c.val].i = k)).mergeSort p).Pairwise (fun a b => p a b = true) :=
    List.pairwise_mergeSort (le := p)
      (fun a b c hab hbc =>
        decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rw [Bool.or_eq_true]
        cases h : p a b with
        | true => exact Or.inl rfl
        | false =>
            right; simp only [p, decide_eq_false_iff_not, not_le] at h
            exact decide_eq_true (Nat.le_of_lt h)) _
  have hmem : ∀ c ∈ ((List.finRange cs.length).filter fun c =>
      decide (cs[c.val].i = k)).mergeSort p, cs[c.val].i = k := by
    intro c hc
    rw [List.mem_mergeSort, List.mem_filter] at hc
    exact of_decide_eq_true hc.2
  have hnd : (((List.finRange cs.length).filter fun c =>
      decide (cs[c.val].i = k)).mergeSort p).Nodup := by
    rw [(List.mergeSort_perm _ p).nodup_iff]
    exact (List.nodup_finRange _).filter _
  have hand : (((List.finRange cs.length).filter fun c =>
      decide (cs[c.val].i = k)).mergeSort p).Pairwise (fun a b => p a b = true ∧ a ≠ b) :=
    List.Pairwise.and hle hnd
  refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ hpc => ?_) hand
  have hle_x := of_decide_eq_true hpc.1
  have hne : c₁ ≠ c₂ := hpc.2
  have hcr_ne : cs[c₁.val] ≠ cs[c₂.val] := fun heq =>
    hne ((List.nodup_iff_injective_getElem.mp (normCrossings_nodup A))
      (a₁ := c₁) (a₂ := c₂) heq)
  have hi1 := hmem c₁ hc₁
  have hi2 := hmem c₂ hc₂
  have hport_ne : (cs[c₁.val].isDrop, cs[c₁.val].k) ≠ (cs[c₂.val].isDrop, cs[c₂.val].k) := by
    intro heq; apply hcr_ne
    cases h1 : cs[c₁.val] with | mk i₁ k₁ d₁ hi₁ =>
    cases h2 : cs[c₂.val] with | mk i₂ k₂ d₂ hi₂ =>
    rw [h1] at hi1 heq
    rw [h2] at hi2 heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    dsimp only at hi1 hi2
    subst hi1; subst hi2; rfl
  rcases portX_sep A _ _ _ _ hport_ne with h12 | h21
  · exact h12
  · exact False.elim (by dsimp only [crossX, portX] at hle_x h21; omega)

/-- X-interval separation implies `disjointSegsIntersect = false`. -/
theorem disjointSegsIntersect_of_x_disjoint (p₁ q₁ p₂ q₂ : GridPoint)
    (hx : max p₁.x q₁.x < min p₂.x q₂.x ∨ max p₂.x q₂.x < min p₁.x q₁.x) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = false := by
  dsimp only [disjointSegsIntersect]
  have hf : decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) = false := by
    rw [decide_eq_false_iff_not]; omega
  rw [hf]; rfl

/-- Y-interval separation implies `disjointSegsIntersect = false`. -/
theorem disjointSegsIntersect_of_y_disjoint (p₁ q₁ p₂ q₂ : GridPoint)
    (hy : max p₁.y q₁.y < min p₂.y q₂.y ∨ max p₂.y q₂.y < min p₁.y q₁.y) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = false := by
  dsimp only [disjointSegsIntersect]
  have hf : decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) = false := by
    rw [decide_eq_false_iff_not]; omega
  rw [hf]; rfl

/-- X-out-of-bounds implies `onClosedSeg = false`. -/
theorem onClosedSeg_of_x_out (a b c : GridPoint)
    (hx : c.x < min a.x b.x ∨ max a.x b.x < c.x) : onClosedSeg a b c = false := by
  dsimp only [onClosedSeg]; rw [decide_eq_false_iff_not]; omega

/-- Y-out-of-bounds implies `onClosedSeg = false`. -/
theorem onClosedSeg_of_y_out (a b c : GridPoint)
    (hy : c.y < min a.y b.y ∨ max a.y b.y < c.y) : onClosedSeg a b c = false := by
  dsimp only [onClosedSeg]; rw [decide_eq_false_iff_not]; omega

/-- Non-collinearity (`orient2 ≠ 0`) implies `onClosedSeg = false`. -/
theorem onClosedSeg_of_orient_ne (a b c : GridPoint)
    (ho : orient2 a b c ≠ 0) : onClosedSeg a b c = false := by
  dsimp only [onClosedSeg]; rw [decide_eq_false_iff_not]; intro h; exact ho h.1

/-- Non-collinearity implies `segsOverlapAtShared = false`. -/
theorem segsOverlapAtShared_of_orient_ne (s a b : GridPoint)
    (ho : orient2 s a b ≠ 0) : segsOverlapAtShared s a b = false := by
  dsimp only [segsOverlapAtShared]; rw [decide_eq_false_iff_not]; intro h; exact ho h.1

/-- Non-positive dot product implies `segsOverlapAtShared = false`. -/
theorem segsOverlapAtShared_of_dot_le (s a b : GridPoint)
    (hd : (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y) ≤ 0) :
    segsOverlapAtShared s a b = false := by
  dsimp only [segsOverlapAtShared]; rw [decide_eq_false_iff_not]; intro h; omega

/-- Horizontal ray separation witness for `segsOverlapAtShared = false`. -/
theorem segsOverlapAtShared_horiz_vs (s a b : GridPoint)
    (ha : a.y = s.y) (hne : a.x ≠ s.x)
    (hb : b.y ≠ s.y ∨ (a.x - s.x) * (b.x - s.x) ≤ 0) :
    segsOverlapAtShared s a b = false := by
  rcases hb with hby | hdot
  · refine segsOverlapAtShared_of_orient_ne s a b ?_
    dsimp only [orient2]; rw [ha]
    have h0 : s.y - s.y = 0 := by omega
    rw [h0, zero_mul, sub_zero]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hby)
  · refine segsOverlapAtShared_of_dot_le s a b ?_
    rw [ha]
    have h0 : s.y - s.y = 0 := by omega
    rw [h0, zero_mul, add_zero]
    exact hdot

/-- Vertical ray separation witness for `segsOverlapAtShared = false`. -/
theorem segsOverlapAtShared_vert_vs (s a b : GridPoint)
    (ha : a.x = s.x) (hne : a.y ≠ s.y)
    (hb : b.x ≠ s.x ∨ (a.y - s.y) * (b.y - s.y) ≤ 0) :
    segsOverlapAtShared s a b = false := by
  rcases hb with hbx | hdot
  · refine segsOverlapAtShared_of_orient_ne s a b ?_
    dsimp only [orient2]; rw [ha]
    have h0 : s.x - s.x = 0 := by omega
    rw [h0, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hbx)
  · refine segsOverlapAtShared_of_dot_le s a b ?_
    rw [ha]
    have h0 : s.x - s.x = 0 := by omega
    rw [h0, zero_mul, zero_add]
    exact hdot

/-- Disjointness of distinct fan-out spokes from self-loops. -/
theorem fanOut_seg0Self_no_hit (ux xp1 xp2 : Int) (hux : ux < xp1) (hne : xp1 ≠ xp2) :
    disjointSegsIntersect ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 10⟩ ⟨xp2, 12⟩ = false := by
  by_cases hx12 : xp1 < xp2
  · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by simp; omega))
  · have hlt : xp2 < xp1 := by omega
    by_cases hux2 : xp2 < ux
    · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by simp; omega))
    · have hux_le : ux ≤ xp2 := by omega
      dsimp only [disjointSegsIntersect]
      split_ifs
      · rfl
      · have hd3 : orient2 ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 10⟩ < 0 := by
          dsimp only [orient2]; simp; omega
        have hd4 : orient2 ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 12⟩ < 0 := by
          dsimp only [orient2]; omega
        have hprop : decide (((orient2 ⟨xp2, 10⟩ ⟨xp2, 12⟩ ⟨xp1, 10⟩ > 0 ∧
              orient2 ⟨xp2, 10⟩ ⟨xp2, 12⟩ ⟨ux, 0⟩ < 0) ∨
            (orient2 ⟨xp2, 10⟩ ⟨xp2, 12⟩ ⟨xp1, 10⟩ < 0 ∧
              orient2 ⟨xp2, 10⟩ ⟨xp2, 12⟩ ⟨ux, 0⟩ > 0)) ∧
            ((orient2 ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 10⟩ > 0 ∧
              orient2 ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 12⟩ < 0) ∨
            (orient2 ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 10⟩ < 0 ∧
              orient2 ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 12⟩ > 0))) = false := by
          rw [decide_eq_false_iff_not]; omega
        have ho1 : onClosedSeg ⟨xp2, 10⟩ ⟨xp2, 12⟩ ⟨xp1, 10⟩ = false :=
          onClosedSeg_of_x_out _ _ _ (Or.inr (by simp; omega))
        have ho2 : onClosedSeg ⟨xp2, 10⟩ ⟨xp2, 12⟩ ⟨ux, 0⟩ = false :=
          onClosedSeg_of_y_out _ _ _ (Or.inl (by simp))
        have ho3 : onClosedSeg ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 10⟩ = false :=
          onClosedSeg_of_orient_ne _ _ _ (by omega)
        have ho4 : onClosedSeg ⟨xp1, 10⟩ ⟨ux, 0⟩ ⟨xp2, 12⟩ = false :=
          onClosedSeg_of_orient_ne _ _ _ (by omega)
        simp only [hprop, ho1, ho2, ho3, ho4, Bool.false_or]

/-- Disjointness of distinct fan-in spokes from self-loops. -/
theorem fanIn_seg3Self_no_hit (vx xq1 xq2 : Int) (hxv : xq1 < vx) (hne : xq1 ≠ xq2) :
    disjointSegsIntersect ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 12⟩ ⟨xq2, 10⟩ = false := by
  by_cases hx21 : xq2 < xq1
  · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by simp; omega))
  · have hlt : xq1 < xq2 := by omega
    by_cases hvx2 : vx < xq2
    · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by simp; omega))
    · have hle : xq2 ≤ vx := by omega
      dsimp only [disjointSegsIntersect]
      split_ifs
      · rfl
      · have hd3 : orient2 ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 12⟩ < 0 := by
          dsimp only [orient2]; omega
        have hd4 : orient2 ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 10⟩ < 0 := by
          dsimp only [orient2]; omega
        have hprop : decide (((orient2 ⟨xq2, 12⟩ ⟨xq2, 10⟩ ⟨vx, 0⟩ > 0 ∧
              orient2 ⟨xq2, 12⟩ ⟨xq2, 10⟩ ⟨xq1, 10⟩ < 0) ∨
            (orient2 ⟨xq2, 12⟩ ⟨xq2, 10⟩ ⟨vx, 0⟩ < 0 ∧
              orient2 ⟨xq2, 12⟩ ⟨xq2, 10⟩ ⟨xq1, 10⟩ > 0)) ∧
            ((orient2 ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 12⟩ > 0 ∧
              orient2 ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 10⟩ < 0) ∨
            (orient2 ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 12⟩ < 0 ∧
              orient2 ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 10⟩ > 0))) = false := by
          rw [decide_eq_false_iff_not]; omega
        have ho1 : onClosedSeg ⟨xq2, 12⟩ ⟨xq2, 10⟩ ⟨vx, 0⟩ = false :=
          onClosedSeg_of_y_out _ _ _ (Or.inl (by simp))
        have ho2 : onClosedSeg ⟨xq2, 12⟩ ⟨xq2, 10⟩ ⟨xq1, 10⟩ = false :=
          onClosedSeg_of_x_out _ _ _ (Or.inl (by simp; omega))
        have ho3 : onClosedSeg ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 12⟩ = false :=
          onClosedSeg_of_orient_ne _ _ _ (by omega)
        have ho4 : onClosedSeg ⟨vx, 0⟩ ⟨xq1, 10⟩ ⟨xq2, 10⟩ = false :=
          onClosedSeg_of_orient_ne _ _ _ (by omega)
        simp only [hprop, ho1, ho2, ho3, ho4, Bool.false_or]

/-- Specification predicate for vertical grid edge segments at `(d, k)`. -/
def VertSegInfo {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length)
    (d : Bool) (k : Fin A.edges.length) (yLo yHi : Int) : Prop :=
  12 ≤ yLo ∧ yLo + 4 ≤ yHi ∧ yHi ≤ (edgeY k.val : Int) - 1 ∧
  (slotPos A cs false e.u).x = portX A d k ∧
  (slotPos A cs true e.v).x = portX A d k ∧
  (if d then (slotPos A cs false e.u).y = yLo ∧ (slotPos A cs true e.v).y = yHi
   else (slotPos A cs true e.v).y = yLo ∧ (slotPos A cs false e.u).y = yHi) ∧
  (∀ c : Fin cs.length, cs[c.val].k = k → cs[c.val].isDrop = d →
    (crossY A cs[c.val] : Int) + 3 ≤ yLo ∨ yHi ≤ (crossY A cs[c.val] : Int) - 3) ∧
  (∀ y : Int, y = yLo →
    (y = 12 ↔ (if d then e.u = .seg k 3 else e.v = .seg k 0)) ∧
    (∀ c : Fin cs.length, cs[c.val].k = k → cs[c.val].isDrop = d →
      y = (crossY A cs[c.val] : Int) + 3 → (if d then e.u = .hex c 1 else e.v = .hex c 1))) ∧
  (∀ y : Int, y = yHi →
    (y = (edgeY k.val : Int) - 1 ↔ (if d then e.v = .seg k 2 else e.u = .seg k 1)) ∧
    (∀ c : Fin cs.length, cs[c.val].k = k → cs[c.val].isDrop = d →
      y = (crossY A cs[c.val] : Int) - 3 → (if d then e.v = .hex c 1 else e.u = .hex c 1))) ∧
  (yLo = 12 ∨ ∃ c : Fin cs.length, cs[c.val].k = k ∧ cs[c.val].isDrop = d ∧
    yLo = (crossY A cs[c.val] : Int) + 3)

/-- Specification predicate for horizontal grid track segments on edge `k`. -/
def HorizTrackInfo {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length)
    (k : Fin A.edges.length) (xLo xHi : Int) : Prop :=
  (edgeXp A k : Int) + 2 ≤ xLo ∧ xLo + 4 ≤ xHi ∧ xHi ≤ (edgeXq A k : Int) - 2 ∧
  (slotPos A cs false e.u).y = edgeY k.val ∧
  (slotPos A cs true e.v).y = edgeY k.val ∧
  (slotPos A cs true e.v).x = xLo ∧
  (slotPos A cs false e.u).x = xHi ∧
  (∀ c : Fin cs.length, cs[c.val].i = k →
    (crossX A cs[c.val] : Int) + 3 ≤ xLo ∨ xHi ≤ (crossX A cs[c.val] : Int) - 3) ∧
  ((xLo = (edgeXp A k : Int) + 2 ↔ e.v = .seg k 1) ∧
    (∀ c : Fin cs.length, cs[c.val].i = k →
      xLo = (crossX A cs[c.val] : Int) + 3 → e.v = .hex c 0)) ∧
  ((xHi = (edgeXq A k : Int) - 2 ↔ e.u = .seg k 2) ∧
    (∀ c : Fin cs.length, cs[c.val].i = k →
      xHi = (crossX A cs[c.val] : Int) - 3 → e.u = .hex c 0)) ∧
  (xLo = (edgeXp A k : Int) + 2 ∨ ∃ c : Fin cs.length, cs[c.val].i = k ∧
    xLo = (crossX A cs[c.val] : Int) + 3)

/-- Structural geometric classification of every edge in `abpRawEdges`. -/
inductive RawEdgeGeom {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) : Prop
  | vloop (v : Fin A.V) (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ A.V - 2)
      (he : e.u = .v v ∧ e.v = .v v)
  | back0 (he : e.u = .back ∧ e.v = .v ⟨A.V - 1, by have := A.hV; omega⟩)
  | back1 (he : e.u = .back ∧ e.v = .back)
  | back2 (he : e.u = .v ⟨0, by have := A.hV; omega⟩ ∧ e.v = .back)
  | hex (c : Fin cs.length) (a b : Fin 3)
      (hhex : hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩ = true)
      (he : e.u = .hex c a ∧ e.v = .hex c b)
  | fanOut (k : Fin A.edges.length) (u : Fin A.V)
      (hu : u.val = A.edges[k.val].u) (he : e.u = .seg k 0 ∧ e.v = .v u)
  | seg0Self (k : Fin A.edges.length) (he : e.u = .seg k 0 ∧ e.v = .seg k 0)
  | vertSeg (d : Bool) (k : Fin A.edges.length) (yLo yHi : Int)
      (hvs : VertSegInfo A cs e d k yLo yHi)
  | seg1Self (k : Fin A.edges.length) (he : e.u = .seg k 1 ∧ e.v = .seg k 1)
  | horizTrack (k : Fin A.edges.length) (xLo xHi : Int)
      (htr : HorizTrackInfo A cs e k xLo xHi)
  | seg2Self (k : Fin A.edges.length) (he : e.u = .seg k 2 ∧ e.v = .seg k 2)
  | seg3Self (k : Fin A.edges.length) (he : e.u = .seg k 3 ∧ e.v = .seg k 3)
  | fanIn (k : Fin A.edges.length) (v : Fin A.V)
      (hv : v.val = A.edges[k.val].v) (he : e.u = .v v ∧ e.v = .seg k 3)

private theorem hexGadgetGraph_adj_pairs :
    ∀ a b : Fin 3,
      ((a.val = 1 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 0) ∨
       (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 1) ∨
       (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) ∨
       (a.val = 2 ∧ b.val = 2)) →
      hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩ = true := by
  decide

/-- Strict vertical row separation `edgeY a + 20 ≤ edgeY b` for `a < b`. -/
theorem edgeY_lt_add_20 (a b : Nat) (h : a < b) :
    (edgeY a : Int) + 20 ≤ edgeY b := by
  dsimp only [edgeY]; omega

private theorem crossDesc_inj_of_k_drop_i {E : Nat} {cs : List (CrossDesc E)} (hnd : cs.Nodup)
    {c₁ c₂ : Fin cs.length} (hi : cs[c₁.val].i = cs[c₂.val].i)
    (hk : cs[c₁.val].k = cs[c₂.val].k) (hd : cs[c₁.val].isDrop = cs[c₂.val].isDrop) :
    c₁ = c₂ := by
  refine (List.nodup_iff_injective_getElem.mp hnd) (a₁ := c₁) (a₂ := c₂) ?_
  dsimp only
  cases h1 : cs[c₁.val] with | mk i₁ k₁ d₁ hi₁ =>
  cases h2 : cs[c₂.val] with | mk i₂ k₂ d₂ hi₂ =>
  rw [h1] at hi hk hd
  rw [h2] at hi hk hd
  dsimp only at hi hk hd
  subst hi; subst hk; subst hd; rfl

private theorem riser_chain_vertSeg {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (k : Fin A.edges.length)
    (cs : List (CrossDesc A.edges.length)) (hcs : cs = normCrossings A)
    (ls : List (Fin cs.length))
    (hmem : ∀ c ∈ ls, cs[c.val].k = k ∧ cs[c.val].isDrop = false)
    (hpw : ls.Pairwise fun c₁ c₂ => cs[c₁.val].i.val < cs[c₂.val].i.val)
    (wStart : SideSlot A.V A.edges.length cs.length)
    (yStart : Int)
    (hwStart : (wStart = .seg k 0 ∧ yStart = 12) ∨
      ∃ c0 : Fin cs.length,
        wStart = .hex c0 1 ∧ cs[c0.val].k = k ∧ cs[c0.val].isDrop = false ∧
        yStart = (crossY A cs[c0.val] : Int) + 3 ∧
        ∀ c ∈ ls, cs[c0.val].i.val < cs[c.val].i.val)
    (hskip : ∀ c : Fin cs.length, cs[c.val].k = k → cs[c.val].isDrop = false →
      c ∈ ls ∨ (crossY A cs[c.val] : Int) + 3 ≤ yStart) :
    ∀ e ∈ (chainCrossings (F := F) (n := n) (V := A.V) 1 wStart ls).1 ++
        [⟨.seg k 1, (chainCrossings (F := F) (n := n) (V := A.V) 1 wStart ls).2,
          1, Or.inl rfl, .const 1⟩],
      ∃ yLo yHi, VertSegInfo A cs e false k yLo yHi := by
  have hnod_cs : cs.Nodup := hcs ▸ normCrossings_nodup A
  have hmem_cs : ∀ c : Fin cs.length,
      edgeXp A cs[c.val].i < portX A cs[c.val].isDrop cs[c.val].k ∧
      portX A cs[c.val].isDrop cs[c.val].k < edgeXq A cs[c.val].i := fun c => by
    let cr := cs[c.val]
    have hcr_mem : cr ∈ normCrossings A := hcs ▸ List.getElem_mem c.isLt
    exact (mem_normCrossings_iff A cr).mp hcr_mem
  induction ls generalizing wStart yStart with
  | nil =>
      intro e he
      dsimp only [chainCrossings] at he; simp only [List.nil_append, List.mem_singleton] at he
      subst he
      refine ⟨yStart, (edgeY k.val : Int) - 1, ?_⟩
      rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hk0, hd0, rfl, _⟩
      · refine ⟨by omega, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩
        · dsimp only [edgeY]; omega
        · dsimp only [slotPos, portX]; simp
        · dsimp only [slotPos, portX]; simp
        · refine ⟨?_, ?_⟩ <;> [dsimp only [slotPos]; dsimp only [slotPos]] <;> simp
        · intro c hc hd
          rcases hskip c hc hd with hmemc | hle
          · cases hmemc
          · exact Or.inl hle
        · intro y hy; subst hy
          refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c hc hd heq => ?_⟩
          exfalso; dsimp only [crossY, edgeY] at heq; omega
        · intro y hy; subst hy
          refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c hc hd heq => ?_⟩
          exfalso; dsimp only [crossY, edgeY] at heq; omega
      · have hci := cs[c0.val].hik
        rw [hk0] at hci
        have hyc0 := edgeY_lt_add_20 _ _ hci
        have hy40 : 40 ≤ (edgeY cs[c0.val].i.val : Int) := by dsimp only [edgeY]; omega
        refine ⟨by dsimp only [crossY]; omega, by dsimp only [crossY]; omega,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨c0, hk0, hd0, rfl⟩⟩
        · dsimp only [slotPos, portX]; simp
        · rw [slotPos_hex_eq_add]
          dsimp only [hexLocalPt, Fin.val_one, Fin.val_zero]; simp [crossX_eq_portX, hk0, hd0]
        · refine ⟨?_, ?_⟩
          · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hd0]
          · dsimp only [slotPos]; simp
        · intro c hc hd
          rcases hskip c hc hd with hmemc | hle
          · cases hmemc
          · exact Or.inl hle
        · intro y hy; subst hy
          refine ⟨⟨fun heq => by exfalso; dsimp only [crossY, edgeY] at heq; omega,
              fun h => by cases h⟩, fun c hc hd heq => ?_⟩
          have hi : cs[c.val].i = cs[c0.val].i := by
            dsimp only [crossY, edgeY] at heq; exact Fin.ext (by omega)
          have hc_eq : c = c0 :=
            crossDesc_inj_of_k_drop_i hnod_cs hi (hc.trans hk0.symm) (hd.trans hd0.symm)
          subst hc_eq; rfl
        · intro y hy; subst hy
          refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c hc hd heq => ?_⟩
          exfalso
          have hci' := cs[c.val].hik
          rw [hc] at hci'
          have hgap := edgeY_lt_add_20 _ _ hci'
          dsimp only [crossY] at heq; omega
  | cons c cs' ih =>
      intro e he
      rcases List.pairwise_cons.mp hpw with ⟨hc_pw, hcs'_pw⟩
      dsimp only [chainCrossings] at he
      rw [List.cons_append, List.mem_cons] at he
      rcases he with rfl | he'
      · have hck := (hmem c List.mem_cons_self).1
        have hcd := (hmem c List.mem_cons_self).2
        have hci := cs[c.val].hik
        rw [hck] at hci
        have hyc := edgeY_lt_add_20 _ _ hci
        have hy40 : 40 ≤ (edgeY cs[c.val].i.val : Int) := by dsimp only [edgeY]; omega
        refine ⟨yStart, (crossY A cs[c.val] : Int) - 3, ?_⟩
        have hgap : yStart + 4 ≤ (crossY A cs[c.val] : Int) - 3 ∧
            12 ≤ yStart ∧
            (slotPos A cs true wStart).x = portX A false k ∧
            (slotPos A cs true wStart).y = yStart := by
          rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hk0, hd0, rfl, hc0_lt⟩
          · refine ⟨by dsimp only [crossY]; omega, by omega,
              by dsimp only [slotPos, portX]; simp, by dsimp only [slotPos]; simp⟩
          · have hc0_c := hc0_lt c List.mem_cons_self
            have h0c := edgeY_lt_add_20 _ _ hc0_c
            have hy040 : 40 ≤ (edgeY cs[c0.val].i.val : Int) := by
              dsimp only [edgeY]; omega
            refine ⟨by dsimp only [crossY]; omega, by dsimp only [crossY]; omega, ?_, ?_⟩
            · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossX_eq_portX, hk0, hd0]
            · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hd0]
        refine ⟨hgap.2.1, hgap.1, by dsimp only [crossY]; omega, ?_, hgap.2.2.1, ?_, ?_, ?_, ?_,
          hwStart.elim (fun h => Or.inl h.2)
            (fun ⟨c0, _, hk0, hd0, hy0, _⟩ => Or.inr ⟨c0, hk0, hd0, hy0⟩)⟩
        · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossX_eq_portX, hck, hcd]
        · refine ⟨hgap.2.2.2, ?_⟩
          rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hcd]; omega
        · intro d' hd'_k hd'_d
          rcases hskip d' hd'_k hd'_d with hd'_mem | hd'_le
          · simp only [List.mem_cons] at hd'_mem
            rcases hd'_mem with rfl | hd'_tl
            · exact Or.inr (le_refl _)
            · have hdy := edgeY_lt_add_20 _ _ (hc_pw d' hd'_tl)
              right; dsimp only [crossY]; omega
          · exact Or.inl hd'_le
        · intro y hy; subst hy
          rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hk0, hd0, rfl, _⟩
          · refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c' _ _ heq => ?_⟩
            exfalso; dsimp only [crossY, edgeY] at heq; omega
          · refine ⟨⟨fun heq => by exfalso; dsimp only [crossY, edgeY] at heq; omega,
                fun h => by cases h⟩, fun c' hc' hd' heq => ?_⟩
            have hi : cs[c'.val].i = cs[c0.val].i := by
              dsimp only [crossY, edgeY] at heq; exact Fin.ext (by omega)
            have hc_eq : c' = c0 :=
              crossDesc_inj_of_k_drop_i hnod_cs hi (hc'.trans hk0.symm) (hd'.trans hd0.symm)
            subst hc_eq; rfl
        · intro y hy; subst hy
          refine ⟨⟨fun heq => by exfalso; dsimp only [crossY] at heq; omega,
              fun h => by cases h⟩, fun c' hc' hd' heq => ?_⟩
          have hi : cs[c'.val].i = cs[c.val].i := by
            dsimp only [crossY, edgeY] at heq; exact Fin.ext (by omega)
          have hc_eq : c' = c :=
            crossDesc_inj_of_k_drop_i hnod_cs hi (hc'.trans hck.symm) (hd'.trans hcd.symm)
          subst hc_eq; rfl
      · refine ih (fun x hx => hmem x (List.mem_cons_of_mem c hx)) hcs'_pw
          (.hex c 1) ((crossY A cs[c.val] : Int) + 3) ?_ ?_ e he'
        · exact Or.inr ⟨c, rfl, (hmem c List.mem_cons_self).1, (hmem c List.mem_cons_self).2, rfl, hc_pw⟩
        · intro d' hd'_k hd'_d
          rcases hskip d' hd'_k hd'_d with hd'_mem | hd'_le
          · simp only [List.mem_cons] at hd'_mem
            rcases hd'_mem with rfl | hd'_tl
            · right; exact le_refl _
            · exact Or.inl hd'_tl
          · right
            rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, _, _, _, rfl, hc0_lt⟩
            · dsimp only [crossY, edgeY] at hd'_le ⊢; omega
            · have h0c := edgeY_lt_add_20 _ _ (hc0_lt c List.mem_cons_self)
              dsimp only [crossY] at hd'_le ⊢; omega

private theorem drop_chain_vertSeg {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (k : Fin A.edges.length)
    (cs : List (CrossDesc A.edges.length)) (hcs : cs = normCrossings A)
    (ls : List (Fin cs.length))
    (hmem : ∀ c ∈ ls, cs[c.val].k = k ∧ cs[c.val].isDrop = true)
    (hpw : ls.Pairwise fun c₁ c₂ => cs[c₂.val].i.val < cs[c₁.val].i.val)
    (wStart : SideSlot A.V A.edges.length cs.length)
    (yEnd : Int)
    (hwStart : (wStart = .seg k 2 ∧ yEnd = (edgeY k.val : Int) - 1) ∨
      ∃ c0 : Fin cs.length,
        wStart = .hex c0 1 ∧ cs[c0.val].k = k ∧ cs[c0.val].isDrop = true ∧
        yEnd = (crossY A cs[c0.val] : Int) - 3 ∧
        ∀ c ∈ ls, cs[c.val].i.val < cs[c0.val].i.val)
    (hskip : ∀ c : Fin cs.length, cs[c.val].k = k → cs[c.val].isDrop = true →
      c ∈ ls ∨ yEnd ≤ (crossY A cs[c.val] : Int) - 3) :
    ∀ e ∈ (chainCrossings (F := F) (n := n) (V := A.V) 1 wStart ls).1 ++
        [⟨.seg k 3, (chainCrossings (F := F) (n := n) (V := A.V) 1 wStart ls).2,
          1, Or.inl rfl, .const 1⟩],
      ∃ yLo yHi, VertSegInfo A cs e true k yLo yHi := by
  have hnod_cs : cs.Nodup := hcs ▸ normCrossings_nodup A
  have hmem_cs : ∀ c : Fin cs.length,
      edgeXp A cs[c.val].i < portX A cs[c.val].isDrop cs[c.val].k ∧
      portX A cs[c.val].isDrop cs[c.val].k < edgeXq A cs[c.val].i := fun c => by
    let cr := cs[c.val]
    have hcr_mem : cr ∈ normCrossings A := hcs ▸ List.getElem_mem c.isLt
    exact (mem_normCrossings_iff A cr).mp hcr_mem
  induction ls generalizing wStart yEnd with
  | nil =>
      intro e he
      dsimp only [chainCrossings] at he; simp only [List.nil_append, List.mem_singleton] at he
      subst he
      refine ⟨12, yEnd, ?_⟩
      rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hk0, hd0, rfl, _⟩
      · refine ⟨by omega, by dsimp only [edgeY]; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩
        · dsimp only [slotPos, portX]; simp
        · dsimp only [slotPos, portX]; simp
        · refine ⟨by dsimp only [slotPos]; simp, by dsimp only [slotPos]; simp⟩
        · intro c hc hd
          rcases hskip c hc hd with hmemc | hle
          · cases hmemc
          · exact Or.inr hle
        · intro y hy; subst hy
          refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c _ _ heq => ?_⟩
          exfalso; dsimp only [crossY, edgeY] at heq; omega
        · intro y hy; subst hy
          refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c hc hd heq => ?_⟩
          exfalso
          have hci' := cs[c.val].hik; rw [hc] at hci'
          have hgap := edgeY_lt_add_20 _ _ hci'
          dsimp only [crossY] at heq; omega
      · have hci := cs[c0.val].hik; rw [hk0] at hci
        have hyc0 := edgeY_lt_add_20 _ _ hci
        have hy40 : 40 ≤ (edgeY cs[c0.val].i.val : Int) := by dsimp only [edgeY]; omega
        refine ⟨by omega, by dsimp only [crossY]; omega, by dsimp only [crossY]; omega,
          ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩
        · dsimp only [slotPos, portX]; simp
        · rw [slotPos_hex_eq_add]; dsimp only [hexLocalPt, Fin.val_one, Fin.val_zero]; simp [crossX_eq_portX, hk0, hd0]
        · refine ⟨by dsimp only [slotPos]; simp, ?_⟩
          rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hd0]; omega
        · intro c hc hd
          rcases hskip c hc hd with hmemc | hle
          · cases hmemc
          · exact Or.inr hle
        · intro y hy; subst hy
          refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c _ _ heq => ?_⟩
          exfalso; dsimp only [crossY, edgeY] at heq; omega
        · intro y hy; subst hy
          refine ⟨⟨fun heq => by exfalso; dsimp only [crossY] at heq; omega,
              fun h => by cases h⟩, fun c hc hd heq => ?_⟩
          have hi : cs[c.val].i = cs[c0.val].i := by
            dsimp only [crossY, edgeY] at heq; exact Fin.ext (by omega)
          have hc_eq : c = c0 :=
            crossDesc_inj_of_k_drop_i hnod_cs hi (hc.trans hk0.symm) (hd.trans hd0.symm)
          subst hc_eq; rfl
  | cons c cs' ih =>
      intro e he
      rcases List.pairwise_cons.mp hpw with ⟨hc_pw, hcs'_pw⟩
      dsimp only [chainCrossings] at he
      rw [List.cons_append, List.mem_cons] at he
      rcases he with rfl | he'
      · have hck := (hmem c List.mem_cons_self).1
        have hcd := (hmem c List.mem_cons_self).2
        have hci := cs[c.val].hik; rw [hck] at hci
        have hyc := edgeY_lt_add_20 _ _ hci
        have hy40 : 40 ≤ (edgeY cs[c.val].i.val : Int) := by dsimp only [edgeY]; omega
        refine ⟨(crossY A cs[c.val] : Int) + 3, yEnd, ?_⟩
        have hgap : (crossY A cs[c.val] : Int) + 3 + 4 ≤ yEnd ∧
            yEnd ≤ (edgeY k.val : Int) - 1 ∧
            (slotPos A cs true wStart).x = portX A true k ∧
            (slotPos A cs true wStart).y = yEnd := by
          rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hk0, hd0, rfl, hc0_gt⟩
          · refine ⟨by dsimp only [crossY]; omega, le_refl _,
              by dsimp only [slotPos, portX]; simp, by dsimp only [slotPos]; simp⟩
          · have hcc0 := edgeY_lt_add_20 _ _ (hc0_gt c List.mem_cons_self)
            have hci0 := cs[c0.val].hik; rw [hk0] at hci0
            have hyc0 := edgeY_lt_add_20 _ _ hci0
            refine ⟨by dsimp only [crossY]; omega, by dsimp only [crossY]; omega, ?_, ?_⟩
            · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossX_eq_portX, hk0, hd0]
            · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hd0]; omega
        refine ⟨by dsimp only [crossY]; omega, hgap.1, hgap.2.1, ?_, hgap.2.2.1, ?_, ?_, ?_, ?_,
          Or.inr ⟨c, hck, hcd, rfl⟩⟩
        · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossX_eq_portX, hck, hcd]
        · refine ⟨?_, hgap.2.2.2⟩
          rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hcd]
        · intro d' hd'_k hd'_d
          rcases hskip d' hd'_k hd'_d with hd'_mem | hd'_ge
          · simp only [List.mem_cons] at hd'_mem
            rcases hd'_mem with rfl | hd'_tl
            · exact Or.inl (le_refl _)
            · have hdy := edgeY_lt_add_20 _ _ (hc_pw d' hd'_tl)
              left; dsimp only [crossY]; omega
          · exact Or.inr hd'_ge
        · intro y hy; subst hy
          refine ⟨⟨fun heq => by exfalso; dsimp only [crossY, edgeY] at heq; omega,
              fun h => by cases h⟩, fun c' hc' hd' heq => ?_⟩
          have hi : cs[c'.val].i = cs[c.val].i := by
            dsimp only [crossY, edgeY] at heq; exact Fin.ext (by omega)
          have hc_eq : c' = c :=
            crossDesc_inj_of_k_drop_i hnod_cs hi (hc'.trans hck.symm) (hd'.trans hcd.symm)
          subst hc_eq; rfl
        · intro y hy; subst hy
          rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hk0, hd0, rfl, _⟩
          · refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c' hc' _ heq => ?_⟩
            exfalso
            have hci' := cs[c'.val].hik; rw [hc'] at hci'
            have hgap' := edgeY_lt_add_20 _ _ hci'
            dsimp only [crossY] at heq; omega
          · refine ⟨⟨fun heq => by
                exfalso
                have hci0 := cs[c0.val].hik; rw [hk0] at hci0
                have hgap0 := edgeY_lt_add_20 _ _ hci0
                dsimp only [crossY] at heq; omega,
              fun h => by cases h⟩, fun c' hc' hd' heq => ?_⟩
            have hi : cs[c'.val].i = cs[c0.val].i := by
              dsimp only [crossY, edgeY] at heq; exact Fin.ext (by omega)
            have hc_eq : c' = c0 :=
              crossDesc_inj_of_k_drop_i hnod_cs hi (hc'.trans hk0.symm) (hd'.trans hd0.symm)
            subst hc_eq; rfl
      · refine ih (fun x hx => hmem x (List.mem_cons_of_mem c hx)) hcs'_pw
          (.hex c 1) ((crossY A cs[c.val] : Int) - 3) ?_ ?_ e he'
        · exact Or.inr ⟨c, rfl, (hmem c List.mem_cons_self).1, (hmem c List.mem_cons_self).2, rfl, hc_pw⟩
        · intro d' hd'_k hd'_d
          rcases hskip d' hd'_k hd'_d with hd'_mem | hd'_ge
          · simp only [List.mem_cons] at hd'_mem
            rcases hd'_mem with rfl | hd'_tl
            · exact Or.inr (le_refl _)
            · exact Or.inl hd'_tl
          · right
            rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, _, _, _, rfl, hc0_gt⟩
            · have hci := cs[c.val].hik; rw [(hmem c List.mem_cons_self).1] at hci
              have hgap := edgeY_lt_add_20 _ _ hci
              dsimp only [crossY] at hd'_ge ⊢; omega
            · have hcc0 := edgeY_lt_add_20 _ _ (hc0_gt c List.mem_cons_self)
              dsimp only [crossY] at hd'_ge ⊢; omega

private theorem track_chain_horizTrack {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (k : Fin A.edges.length)
    (cs : List (CrossDesc A.edges.length)) (hcs : cs = normCrossings A)
    (ls : List (Fin cs.length))
    (hmem : ∀ c ∈ ls, cs[c.val].i = k)
    (hpw : ls.Pairwise fun c₁ c₂ => crossX A cs[c₁.val] + 10 ≤ crossX A cs[c₂.val])
    (wStart : SideSlot A.V A.edges.length cs.length)
    (xStart : Int)
    (hwStart : (wStart = .seg k 1 ∧ xStart = (edgeXp A k : Int) + 2) ∨
      ∃ c0 : Fin cs.length,
        wStart = .hex c0 0 ∧ cs[c0.val].i = k ∧
        xStart = (crossX A cs[c0.val] : Int) + 3 ∧
        ∀ c ∈ ls, crossX A cs[c0.val] + 10 ≤ crossX A cs[c.val])
    (hskip : ∀ c : Fin cs.length, cs[c.val].i = k →
      c ∈ ls ∨ (crossX A cs[c.val] : Int) + 3 ≤ xStart) :
    ∀ e ∈ (chainCrossings (F := F) (n := n) (V := A.V) 0 wStart ls).1 ++
        [⟨.seg k 2, (chainCrossings (F := F) (n := n) (V := A.V) 0 wStart ls).2,
          1, Or.inl rfl, .const 1⟩],
      ∃ xLo xHi, HorizTrackInfo A cs e k xLo xHi := by
  have hnod_cs : cs.Nodup := hcs ▸ normCrossings_nodup A
  have hmem_cs : ∀ c : Fin cs.length,
      edgeXp A cs[c.val].i < portX A cs[c.val].isDrop cs[c.val].k ∧
      portX A cs[c.val].isDrop cs[c.val].k < edgeXq A cs[c.val].i := fun c => by
    let cr := cs[c.val]
    have hcr_mem : cr ∈ normCrossings A := hcs ▸ List.getElem_mem c.isLt
    exact (mem_normCrossings_iff A cr).mp hcr_mem
  have hcr_xsep : ∀ c : Fin cs.length,
      cs[c.val].i = k →
      edgeXp A k + 10 ≤ crossX A cs[c.val] ∧
      crossX A cs[c.val] + 10 ≤ edgeXq A k := by
    intro c hci
    have hm := hmem_cs c
    rw [hci] at hm
    have hne_f : (cs[c.val].isDrop, cs[c.val].k) ≠ (false, k) := by
      intro heq
      have hkt := (Prod.mk.inj heq).2
      have hlt := cs[c.val].hik
      omega
    have hne_t : (cs[c.val].isDrop, cs[c.val].k) ≠ (true, k) := by
      intro heq
      have hkt := (Prod.mk.inj heq).2
      have hlt := cs[c.val].hik
      omega
    have h1 := portX_sep A _ false _ k hne_f
    have h2 := portX_sep A _ true _ k hne_t
    dsimp only [crossX, portX] at hm h1 h2 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    omega
  have hcx_inj : ∀ c₁ c₂ : Fin cs.length,
      cs[c₁.val].i = k → cs[c₂.val].i = k →
      crossX A cs[c₁.val] = crossX A cs[c₂.val] → c₁ = c₂ := by
    intro c₁ c₂ hi1 hi2 heqx
    by_contra hne
    have hcr_ne : cs[c₁.val] ≠ cs[c₂.val] := fun heq =>
      hne ((List.nodup_iff_injective_getElem.mp (hnod_cs)) (a₁ := c₁) (a₂ := c₂) heq)
    have hport_ne : (cs[c₁.val].isDrop, cs[c₁.val].k) ≠
        (cs[c₂.val].isDrop, cs[c₂.val].k) := by
      intro heq; apply hcr_ne
      cases h1 : cs[c₁.val] with | mk i₁ k₁ d₁ hi₁ =>
      cases h2 : cs[c₂.val] with | mk i₂ k₂ d₂ hi₂ =>
      rw [h1] at hi1 heq; rw [h2] at hi2 heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      dsimp only at hi1 hi2; subst hi1; subst hi2; rfl
    have hs := portX_sep A _ _ _ _ hport_ne
    dsimp only [crossX, portX] at heqx hs; omega
  induction ls generalizing wStart xStart with
  | nil =>
      intro e he
      dsimp only [chainCrossings] at he; simp only [List.nil_append, List.mem_singleton] at he
      subst he
      have hexpq := edgeXp_lt_edgeXq A k
      refine ⟨xStart, (edgeXq A k : Int) - 2, ?_⟩
      rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hi0, rfl, _⟩
      · refine ⟨le_refl _, by omega, le_refl _,
          by dsimp only [slotPos]; simp, by dsimp only [slotPos]; simp,
          by dsimp only [slotPos]; simp, by dsimp only [slotPos]; simp,
          ?_, ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c hc heq => ?_⟩,
          ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c hc heq => ?_⟩, Or.inl rfl⟩
        · intro c hc; rcases hskip c hc with hm | hl
          · cases hm
          · exact Or.inl hl
        · have hx := (hcr_xsep c hc).1; omega
        · have hx := (hcr_xsep c hc).2; omega
      · have hx0 := hcr_xsep c0 hi0
        refine ⟨by omega, by omega, le_refl _,
          by dsimp only [slotPos]; simp, ?_, ?_, by dsimp only [slotPos]; simp,
          ?_, ⟨⟨fun heq => by omega, fun h => by cases h⟩, fun c hc heq => ?_⟩,
          ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c hc heq => ?_⟩, Or.inr ⟨c0, hi0, rfl⟩⟩
        · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hi0]
        · rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        · intro c hc; rcases hskip c hc with hm | hl
          · cases hm
          · exact Or.inl hl
        · have hceq := hcx_inj c c0 hc hi0 (by omega); subst hceq; rfl
        · have hx := (hcr_xsep c hc).2; omega
  | cons c cs' ih =>
      intro e he
      rcases List.pairwise_cons.mp hpw with ⟨hc_pw, hcs'_pw⟩
      dsimp only [chainCrossings] at he
      rw [List.cons_append, List.mem_cons] at he
      rcases he with rfl | he'
      · have hci := hmem c List.mem_cons_self
        have hxc := hcr_xsep c hci
        refine ⟨xStart, (crossX A cs[c.val] : Int) - 3, ?_⟩
        have hgap : (edgeXp A k : Int) + 2 ≤ xStart ∧
            xStart + 4 ≤ (crossX A cs[c.val] : Int) - 3 ∧
            (slotPos A cs true wStart).y = edgeY k.val ∧
            (slotPos A cs true wStart).x = xStart := by
          rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hi0, rfl, hc0_lt⟩
          · refine ⟨le_refl _, by omega, by dsimp only [slotPos]; simp,
              by dsimp only [slotPos]; simp⟩
          · have hx0 := hcr_xsep c0 hi0
            have h0c := hc0_lt c List.mem_cons_self
            refine ⟨by omega, by omega, ?_, ?_⟩
            · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hi0]
            · rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        refine ⟨hgap.1, hgap.2.1, by omega, ?_, hgap.2.2.1, hgap.2.2.2, ?_, ?_, ?_, ?_,
          hwStart.elim (fun h => Or.inl h.2) (fun ⟨c0, _, hi0, hx0, _⟩ => Or.inr ⟨c0, hi0, hx0⟩)⟩
        · rw [slotPos_hex_eq_add]; simp [hexLocalPt, crossY, hci]
        · rw [slotPos_hex_eq_add]; simp [hexLocalPt]; omega
        · intro d' hd'_i
          rcases hskip d' hd'_i with hd'_mem | hd'_le
          · simp only [List.mem_cons] at hd'_mem
            rcases hd'_mem with rfl | hd'_tl
            · exact Or.inr (le_refl _)
            · have hlt := hc_pw d' hd'_tl; right; omega
          · exact Or.inl hd'_le
        · rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, rfl, hi0, rfl, _⟩
          · refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun c' hc' heq => ?_⟩
            exfalso; have hx := (hcr_xsep c' hc').1; omega
          · refine ⟨⟨fun heq => by exfalso; have hx := (hcr_xsep c0 hi0).1; omega,
                fun h => by cases h⟩, fun c' hc' heq => ?_⟩
            have hceq := hcx_inj c' c0 hc' hi0 (by omega); subst hceq; rfl
        · refine ⟨⟨fun heq => by omega, fun h => by cases h⟩, fun c' hc' heq => ?_⟩
          have hceq := hcx_inj c' c hc' hci (by omega); subst hceq; rfl
      · refine ih (fun x hx => hmem x (List.mem_cons_of_mem c hx)) hcs'_pw
          (.hex c 0) ((crossX A cs[c.val] : Int) + 3) ?_ ?_ e he'
        · exact Or.inr ⟨c, rfl, hmem c List.mem_cons_self, rfl, hc_pw⟩
        · intro d' hd'_i
          rcases hskip d' hd'_i with hd'_mem | hd'_le
          · simp only [List.mem_cons] at hd'_mem
            rcases hd'_mem with rfl | hd'_tl
            · right; exact le_refl _
            · exact Or.inl hd'_tl
          · right
            rcases hwStart with ⟨rfl, rfl⟩ | ⟨c0, _, _, rfl, hc0_lt⟩
            · have hxc := hcr_xsep c (hmem c List.mem_cons_self); omega
            · have h0c := hc0_lt c List.mem_cons_self; omega

/-- Every edge in `abpRawEdges A cs` satisfies `RawEdgeGeom A cs e`. -/
theorem rawEdgeGeom_of_mem {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e : RawBipEdge F n A.V A.edges.length cs.length} (he : e ∈ abpRawEdges A cs) :
    RawEdgeGeom A cs e := by
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v, hv⟩ | (rfl | rfl | rfl)) | ⟨c, hc⟩) | ⟨k, hk⟩)
  · split_ifs at hv with h12
    · cases Option.some.inj hv
      exact RawEdgeGeom.vloop v h12.1 h12.2 ⟨rfl, rfl⟩
  · exact RawEdgeGeom.back0 ⟨rfl, rfl⟩
  · exact RawEdgeGeom.back1 ⟨rfl, rfl⟩
  · exact RawEdgeGeom.back2 ⟨rfl, rfl⟩
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact RawEdgeGeom.hex c 1 0 (hexGadgetGraph_adj_pairs 1 0 (Or.inl ⟨rfl, rfl⟩)) ⟨rfl, rfl⟩
    · exact RawEdgeGeom.hex c 2 0
        (hexGadgetGraph_adj_pairs 2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))) ⟨rfl, rfl⟩
    · exact RawEdgeGeom.hex c 0 1
        (hexGadgetGraph_adj_pairs 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ⟨rfl, rfl⟩
    · exact RawEdgeGeom.hex c 2 1
        (hexGadgetGraph_adj_pairs 2 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) ⟨rfl, rfl⟩
    · exact RawEdgeGeom.hex c 0 2
        (hexGadgetGraph_adj_pairs 0 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        ⟨rfl, rfl⟩
    · exact RawEdgeGeom.hex c 1 2
        (hexGadgetGraph_adj_pairs 1 2
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) ⟨rfl, rfl⟩
    · exact RawEdgeGeom.hex c 2 2
        (hexGadgetGraph_adj_pairs 2 2
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))) ⟨rfl, rfl⟩
  · dsimp only [wireEdgesOfEdge] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · exact RawEdgeGeom.fanOut k _ rfl ⟨rfl, rfl⟩
    · exact RawEdgeGeom.seg0Self k ⟨rfl, rfl⟩
    · have hrs := riser_chain_vertSeg A k cs hcs (riserCrossIdxs A cs k)
        (fun c hc => by
          dsimp only [riserCrossIdxs] at hc
          exact of_decide_eq_true (List.mem_filter.mp hc).2)
        (by subst hcs; exact riserCrossIdxs_pairwise_i_lt A k)
        (.seg k 0) 12 (Or.inl ⟨rfl, rfl⟩)
        (fun c hc hd => Or.inl (by
          dsimp only [riserCrossIdxs]
          exact List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true ⟨hc, hd⟩⟩))
        e (List.mem_append_left _ h_r)
      rcases hrs with ⟨yLo, yHi, hvs⟩
      exact RawEdgeGeom.vertSeg false k yLo yHi hvs
    · have hrs := riser_chain_vertSeg A k cs hcs (riserCrossIdxs A cs k)
        (fun c hc => by
          dsimp only [riserCrossIdxs] at hc
          exact of_decide_eq_true (List.mem_filter.mp hc).2)
        (by subst hcs; exact riserCrossIdxs_pairwise_i_lt A k)
        (.seg k 0) 12 (Or.inl ⟨rfl, rfl⟩)
        (fun c hc hd => Or.inl (by
          dsimp only [riserCrossIdxs]
          exact List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true ⟨hc, hd⟩⟩))
        _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rcases hrs with ⟨yLo, yHi, hvs⟩
      exact RawEdgeGeom.vertSeg false k yLo yHi hvs
    · exact RawEdgeGeom.seg1Self k ⟨rfl, rfl⟩
    · have hts := track_chain_horizTrack A k cs hcs (trackCrossIdxs A cs k)
        (fun c hc => by
          dsimp only [trackCrossIdxs] at hc
          rw [List.mem_mergeSort, List.mem_filter] at hc
          exact of_decide_eq_true hc.2)
        (by subst hcs; exact trackCrossIdxs_pairwise_x_sep A k)
        (.seg k 1) ((edgeXp A k : Int) + 2) (Or.inl ⟨rfl, rfl⟩)
        (fun c hc => Or.inl (by
          dsimp only [trackCrossIdxs]
          rw [List.mem_mergeSort, List.mem_filter]
          exact ⟨List.mem_finRange c, decide_eq_true hc⟩))
        e (List.mem_append_left _ h_t)
      rcases hts with ⟨xLo, xHi, htr⟩
      exact RawEdgeGeom.horizTrack k xLo xHi htr
    · have hts := track_chain_horizTrack A k cs hcs (trackCrossIdxs A cs k)
        (fun c hc => by
          dsimp only [trackCrossIdxs] at hc
          rw [List.mem_mergeSort, List.mem_filter] at hc
          exact of_decide_eq_true hc.2)
        (by subst hcs; exact trackCrossIdxs_pairwise_x_sep A k)
        (.seg k 1) ((edgeXp A k : Int) + 2) (Or.inl ⟨rfl, rfl⟩)
        (fun c hc => Or.inl (by
          dsimp only [trackCrossIdxs]
          rw [List.mem_mergeSort, List.mem_filter]
          exact ⟨List.mem_finRange c, decide_eq_true hc⟩))
        _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rcases hts with ⟨xLo, xHi, htr⟩
      exact RawEdgeGeom.horizTrack k xLo xHi htr
    · exact RawEdgeGeom.seg2Self k ⟨rfl, rfl⟩
    · have hds := drop_chain_vertSeg A k cs hcs (dropCrossIdxs A cs k)
        (fun c hc => by
          dsimp only [dropCrossIdxs] at hc
          rw [List.mem_reverse, List.mem_filter] at hc
          exact of_decide_eq_true hc.2)
        (by subst hcs; exact dropCrossIdxs_pairwise_i_gt A k)
        (.seg k 2) ((edgeY k.val : Int) - 1) (Or.inl ⟨rfl, rfl⟩)
        (fun c hc hd => Or.inl (by
          dsimp only [dropCrossIdxs]
          rw [List.mem_reverse, List.mem_filter]
          exact ⟨List.mem_finRange c, decide_eq_true ⟨hc, hd⟩⟩))
        e (List.mem_append_left _ h_d)
      rcases hds with ⟨yLo, yHi, hvs⟩
      exact RawEdgeGeom.vertSeg true k yLo yHi hvs
    · have hds := drop_chain_vertSeg A k cs hcs (dropCrossIdxs A cs k)
        (fun c hc => by
          dsimp only [dropCrossIdxs] at hc
          rw [List.mem_reverse, List.mem_filter] at hc
          exact of_decide_eq_true hc.2)
        (by subst hcs; exact dropCrossIdxs_pairwise_i_gt A k)
        (.seg k 2) ((edgeY k.val : Int) - 1) (Or.inl ⟨rfl, rfl⟩)
        (fun c hc hd => Or.inl (by
          dsimp only [dropCrossIdxs]
          rw [List.mem_reverse, List.mem_filter]
          exact ⟨List.mem_finRange c, decide_eq_true ⟨hc, hd⟩⟩))
        _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rcases hds with ⟨yLo, yHi, hvs⟩
      exact RawEdgeGeom.vertSeg true k yLo yHi hvs
    · exact RawEdgeGeom.seg3Self k ⟨rfl, rfl⟩
    · exact RawEdgeGeom.fanIn k _ rfl ⟨rfl, rfl⟩

/-- Combined straight-line lattice embedding `Fin (2 * sideCard ...) → GridPoint` for
`bipSimpleGraph (abpBipEdges A cs)` (`0..m-1` = B-vertices, `m..2m-1` = W-vertices). -/
def abpPos {F : Type} {n : Nat} (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) :
    Fin (2 * sideCard A.V A.edges.length cs.length) → GridPoint := fun idx =>
  let m := sideCard A.V A.edges.length cs.length
  if h : idx.val < m then
    slotPos A cs false (finToSide ⟨idx.val, h⟩)
  else
    slotPos A cs true (finToSide ⟨idx.val - m, by omega⟩)

/-- Left-side lattice position projection formula for `abpPos`. -/
theorem abpPos_left {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (s : SideSlot A.V A.edges.length cs.length)
    (hlt : (sideToFin s).val < 2 * sideCard A.V A.edges.length cs.length) :
    abpPos A cs ⟨(sideToFin s).val, hlt⟩ = slotPos A cs false s := by
  dsimp only [abpPos]
  rw [dite_eq_left (sideToFin s).isLt]
  congr 1
  exact (sideEquiv A.V A.edges.length cs.length).left_inv s

/-- Right-side lattice position projection formula for `abpPos`. -/
theorem abpPos_right {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (s : SideSlot A.V A.edges.length cs.length)
    (hlt : sideCard A.V A.edges.length cs.length + (sideToFin s).val <
      2 * sideCard A.V A.edges.length cs.length) :
    abpPos A cs ⟨sideCard A.V A.edges.length cs.length + (sideToFin s).val, hlt⟩ =
      slotPos A cs true s := by
  dsimp only [abpPos]
  have hnot : ¬ (sideCard A.V A.edges.length cs.length + (sideToFin s).val <
      sideCard A.V A.edges.length cs.length) := by omega
  rw [dite_eq_right (fun h => absurd h hnot)]
  congr 1
  have hr : sideCard A.V A.edges.length cs.length + (sideToFin s).val -
      sideCard A.V A.edges.length cs.length = (sideToFin s).val := by omega
  simp only [hr, Fin.eta]
  exact (sideEquiv A.V A.edges.length cs.length).left_inv s

/-- Every distinct pair of vertices maps to distinct lattice points under `abpPos`. -/
theorem abpPos_inj {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (hnd : cs.Nodup) :
    Function.Injective (abpPos A cs) := by
  intro u v huv
  let m := sideCard A.V A.edges.length cs.length
  dsimp only [abpPos] at huv
  by_cases hu : u.val < m <;> by_cases hv : v.val < m
  · rw [dite_eq_left hu, dite_eq_left hv] at huv
    have hs := ((slotPos_inj A cs hnd _ _ _ _ huv).2)
    have hfin := congrArg Fin.val ((sideEquiv A.V A.edges.length cs.length).symm.injective hs)
    exact Fin.ext hfin
  · rw [dite_eq_left hu, dite_eq_right hv] at huv
    exact absurd (slotPos_inj A cs hnd _ _ _ _ huv).1 (by decide)
  · rw [dite_eq_right hu, dite_eq_left hv] at huv
    exact absurd (slotPos_inj A cs hnd _ _ _ _ huv).1 (by decide)
  · rw [dite_eq_right hu, dite_eq_right hv] at huv
    have hs := ((slotPos_inj A cs hnd _ _ _ _ huv).2)
    have hfin := congrArg Fin.val ((sideEquiv A.V A.edges.length cs.length).symm.injective hs)
    dsimp only at hfin
    exact Fin.ext (by omega)

/-- Membership characterization in `bipSimpleGraph.orderedEdges`. -/
theorem mem_orderedEdges_bipSimpleGraph {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {p : Fin (2 * sideCard A.V A.edges.length cs.length) ×
      Fin (2 * sideCard A.V A.edges.length cs.length)}
    (hp : p ∈ PNP.GraphKColoringCNFCore.orderedEdges (bipSimpleGraph (abpBipEdges A cs))) :
    ∃ e ∈ abpRawEdges A cs,
      p.1.val = (sideToFin e.u).val ∧
      p.2.val = sideCard A.V A.edges.length cs.length + (sideToFin e.v).val := by
  let m := sideCard A.V A.edges.length cs.length
  obtain ⟨hlt, hadj⟩ := (PNP.GraphKColoringCNFCore.mem_orderedEdges_iff _ p.1 p.2).mp hp
  dsimp only [bipSimpleGraph] at hadj
  obtain ⟨_, edgePair, hmem, hcase⟩ := (graphFromEdges_adj_true _ p.1 p.2).mp hadj
  rcases List.mem_map.mp hmem with ⟨be, hbe, rfl⟩
  rcases List.mem_map.mp hbe with ⟨re, hre, rfl⟩
  dsimp only at hcase
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨re, hre, h1.symm, h2.symm⟩
  · exfalso
    have hlt1 := (sideToFin re.u).isLt
    omega

/-- Y-coordinate trichotomy of `slotPos` across vertex/edge/hex slots. -/
theorem slotPos_y_trichotomy {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length) :
    (sw = .back ∧ (slotPos A cs isW sw).y = -20) ∨
    (∃ v, sw = .v v ∧ (slotPos A cs isW sw).y = 0) ∨
    (∃ k s, sw = .seg k s ∧ (s.val = 0 ∨ s.val = 3) ∧
      ((slotPos A cs isW sw).y = 10 ∨ (slotPos A cs isW sw).y = 12)) ∨
    (37 ≤ (slotPos A cs isW sw).y ∧
      ((∃ k s, sw = .seg k s ∧ (s.val = 1 ∨ s.val = 2) ∧
        (edgeY k.val : Int) - 1 ≤ (slotPos A cs isW sw).y ∧
        (slotPos A cs isW sw).y ≤ edgeY k.val) ∨
       (∃ c p, sw = .hex c p))) := by
  cases sw with
  | back => left; cases isW <;> exact ⟨rfl, rfl⟩
  | v i => right; left; exact ⟨i, rfl, rfl⟩
  | hex c p =>
      right; right; right
      exact ⟨(slotPos_hex_box A cs isW c p).2.2.2.2, Or.inr ⟨c, p, rfl⟩⟩
  | seg k s =>
      have hb := slotPos_seg_box A cs isW k s
      by_cases hs03 : s.val = 0 ∨ s.val = 3
      · right; right; left; exact ⟨k, s, rfl, hs03, hb.2.2.1 hs03⟩
      · have hs12 : s.val = 1 ∨ s.val = 2 := by omega
        have hseg := hb.2.2.2.1 hs12
        have hy40 : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
        right; right; right
        exact ⟨by omega, Or.inl ⟨k, s, rfl, hs12, hseg⟩⟩

/-- Box containment forces a slot to be a `hex` gadget vertex. -/
theorem slotPos_hex_of_box {F : Type} {n : Nat} (A : NormABP F n)
    {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (c : Fin cs.length) (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hx1 : (crossX A cs[c.val] : Int) - 3 ≤ (slotPos A cs isW sw).x)
    (hx2 : (slotPos A cs isW sw).x ≤ (crossX A cs[c.val] : Int) + 3)
    (hy1 : (crossY A cs[c.val] : Int) - 3 ≤ (slotPos A cs isW sw).y)
    (hy2 : (slotPos A cs isW sw).y ≤ (crossY A cs[c.val] : Int) + 3) :
    ∃ p : Fin 3, sw = .hex c p := by
  have hnd : cs.Nodup := hcs ▸ normCrossings_nodup A
  have hcy40 : 40 ≤ (crossY A cs[c.val] : Int) := by dsimp only [crossY, edgeY]; omega
  rcases slotPos_y_trichotomy A cs isW sw with
    ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨_, ⟨k, s, rfl, _, hsy⟩ | ⟨c', p', rfl⟩⟩
  · omega
  · omega
  · omega
  · omega
  · have hb := slotPos_seg_box A cs isW k s
    dsimp only at hb
    rw [crossX_eq_portX] at hx1 hx2
    have hport : (decide (s.val ≥ 2), k) = (cs[c.val].isDrop, cs[c.val].k) := by
      by_contra hne
      have hsep := portX_sep A _ _ _ _ hne
      omega
    have hk : k = cs[c.val].k := (Prod.mk.inj hport).2
    have hik : cs[c.val].i.val < k.val := hk ▸ cs[c.val].hik
    have hgap := edgeY_lt_add_20 _ _ hik
    dsimp only [crossY] at hy2
    omega
  · have hb := slotPos_hex_box A cs isW c' p'
    dsimp only at hb
    rw [crossX_eq_portX] at hx1 hx2 hb
    have hport : (cs[c'.val].isDrop, cs[c'.val].k) = (cs[c.val].isDrop, cs[c.val].k) := by
      by_contra hne
      have hsep := portX_sep A _ _ _ _ hne
      omega
    have hi : cs[c'.val].i = cs[c.val].i := by
      dsimp only [crossY, edgeY] at hy1 hy2 hb
      exact Fin.ext (by omega)
    have hceq : c' = c := crossDesc_inj_of_k_drop_i hnd hi
      (congrArg Prod.snd hport) (congrArg Prod.fst hport)
    subst hceq
    exact ⟨p', rfl⟩

private theorem chainCrossings_u_map {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) (w0 endU : SideSlot V E C) (ls : List (Fin C)) :
    ((chainCrossings (F := F) (n := n) pPort w0 ls).1 ++
      [(⟨endU, (chainCrossings (F := F) (n := n) pPort w0 ls).2,
        1, Or.inl rfl, .const 1⟩ : RawBipEdge F n V E C)]).map (·.u) =
      ls.map (fun c => .hex c pPort) ++ [endU] := by
  induction ls generalizing w0 with
  | nil => simp [chainCrossings]
  | cons c cs ih => simp [chainCrossings, ih (.hex c pPort)]

private theorem chainCrossings_v_map {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) (w0 endU : SideSlot V E C) (ls : List (Fin C)) :
    ((chainCrossings (F := F) (n := n) pPort w0 ls).1 ++
      [(⟨endU, (chainCrossings (F := F) (n := n) pPort w0 ls).2,
        1, Or.inl rfl, .const 1⟩ : RawBipEdge F n V E C)]).map (·.v) =
      w0 :: ls.map (fun c => .hex c pPort) := by
  induction ls generalizing w0 with
  | nil => simp [chainCrossings]
  | cons c cs ih => simp [chainCrossings, ih (.hex c pPort)]

private theorem nodup_map_inj_mem {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: as, hnd, x, hx, y, hy, hxy => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact False.elim (ha (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩))
      · exact False.elim (ha (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩))
      · exact nodup_map_inj_mem has x hx' y hy' hxy

/-- Equal `x` with `portX` forces local `hex` slot `a = 0`. -/
theorem hex_x_zero_of_eq_portX {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (c : Fin cs.length) (a : Fin 3) (isW : Bool)
    (d : Bool) (k : Fin A.edges.length)
    (hx : (slotPos A cs isW (.hex c a)).x = portX A d k) :
    a.val = 1 ∧ cs[c.val].k = k ∧ cs[c.val].isDrop = d := by
  have hb := slotPos_hex_box A cs isW c a
  dsimp only at hb
  rw [crossX_eq_portX] at hb
  have hport : (cs[c.val].isDrop, cs[c.val].k) = (d, k) := by
    by_contra hne
    have hsep := portX_sep A _ _ _ _ hne
    omega
  obtain ⟨hd, hk⟩ := Prod.mk.inj hport
  have hpx : portX A cs[c.val].isDrop cs[c.val].k = portX A d k := by rw [hd, hk]
  rw [slotPos_hex_eq_add] at hx
  dsimp only at hx
  rw [crossX_eq_portX, hpx] at hx
  have hl0 : (hexLocalPt cs[c.val].isDrop isW a).1 = 0 := by omega
  rcases a with ⟨av, ha⟩
  rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
  · cases isW <;> simp [hexLocalPt] at hl0
  · exact ⟨rfl, hk, hd⟩
  · cases isW <;> simp [hexLocalPt] at hl0

private theorem mem_riserChain_of_vertSeg {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) (k : Fin A.edges.length)
    (yLo yHi : Int) (he : e ∈ abpRawEdges A cs) (hv : VertSegInfo A cs e false k yLo yHi) :
    e ∈ (chainCrossings (F := F) (n := n) 1 (.seg k 0) (riserCrossIdxs A cs k)).1 ++
      [⟨.seg k 1, (chainCrossings (F := F) (n := n) 1 (.seg k 0) (riserCrossIdxs A cs k)).2,
        1, Or.inl rfl, .const 1⟩] := by
  obtain ⟨hyLo, hy4, hyHi, hxu, hxv, hyuv, _⟩ := hv
  simp only [Bool.false_eq_true, ↓reduceIte] at hyuv
  have hxk_eq : ∀ d k₁, portX A d k₁ = portX A false k → d = false ∧ k₁ = k := fun d k₁ h => by
    by_contra hne
    have hsep := portX_sep A d false k₁ k (fun hp => hne ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
    omega
  have hxk_p2 : ∀ k₁, (portX A false k₁ : Int) + 2 ≠ portX A false k := fun k₁ h => by
    by_cases heq : (false, k₁) = (false, k)
    · rw [(Prod.mk.inj heq).2] at h; omega
    · have hsep := portX_sep A false false k₁ k heq; omega
  have hxk_m2 : ∀ k₁, (portX A true k₁ : Int) - 2 ≠ portX A false k := fun k₁ h => by
    have hsep := portX_sep A true false k₁ k (fun hp => absurd (Prod.mk.inj hp).1 (by decide))
    omega
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v, hv'⟩ | (rfl | rfl | rfl)) | ⟨c, hc⟩) | ⟨k', hk'⟩)
  · split_ifs at hv'
    cases Option.some.inj hv'
    simp [slotPos] at hyuv; omega
  · simp [slotPos] at hyuv; omega
  · simp [slotPos] at hyuv; omega
  · simp [slotPos] at hyuv; omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only at hxu hxv
     obtain ⟨ha, _⟩ := hex_x_zero_of_eq_portX A cs c _ false false k hxu
     obtain ⟨hb, _⟩ := hex_x_zero_of_eq_portX A cs c _ true false k hxv
     omega)
  · dsimp only [wireEdgesOfEdge] at hk'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · simp [slotPos] at hyuv; omega
    · simp [slotPos] at hyuv; omega
    · obtain ⟨c, hc, hu, _⟩ := chainCrossings_mem_u 1 (.seg k' 0) _ h_r
      rw [hu] at hxu
      obtain ⟨_, hck, _⟩ := hex_x_zero_of_eq_portX A cs c _ false false k hxu
      have hck' := ((riserCrossIdxs_nodup_mem A cs k').2 c hc).1
      have hk_eq : k' = k := hck'.symm.trans hck
      subst hk_eq; exact List.mem_append_left _ h_r
    · dsimp only [slotPos, portX] at hxu
      have hk_eq := (hxk_eq false k' (by simpa [portX] using hxu)).2
      subst hk_eq; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · dsimp only [slotPos] at hxv
      exact False.elim (hxk_p2 k' (by simpa [portX] using hxv))
    · obtain ⟨c, _, hu, _⟩ := chainCrossings_mem_u 0 (.seg k' 1) _ h_t
      rw [hu] at hxu
      obtain ⟨h01, _⟩ := hex_x_zero_of_eq_portX A cs c _ false false k hxu
      simp at h01
    · dsimp only [slotPos] at hxu
      exact False.elim (hxk_m2 k' (by simpa [portX] using hxu))
    · dsimp only [slotPos] at hxv
      have hf := hxk_eq true k' (by simpa [portX] using hxv)
      exact absurd hf.1 (by decide)
    · obtain ⟨c, hc, hu, _⟩ := chainCrossings_mem_u 1 (.seg k' 2) _ h_d
      rw [hu] at hxu
      obtain ⟨_, _, hcd⟩ := hex_x_zero_of_eq_portX A cs c _ false false k hxu
      have hcd' := ((dropCrossIdxs_nodup_mem A cs k').2 c hc).2
      rw [hcd'] at hcd; cases hcd
    · dsimp only [slotPos] at hxu
      have hf := hxk_eq true k' (by simpa [portX] using hxu)
      exact absurd hf.1 (by decide)
    · dsimp only [slotPos] at hxu
      have hf := hxk_eq true k' (by simpa [portX] using hxu)
      exact absurd hf.1 (by decide)
    · dsimp only [slotPos] at hxv
      have hf := hxk_eq true k' (by simpa [portX] using hxv)
      exact absurd hf.1 (by decide)

private theorem mem_dropChain_of_vertSeg {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) (k : Fin A.edges.length)
    (yLo yHi : Int) (he : e ∈ abpRawEdges A cs) (hv : VertSegInfo A cs e true k yLo yHi) :
    e ∈ (chainCrossings (F := F) (n := n) 1 (.seg k 2) (dropCrossIdxs A cs k)).1 ++
      [⟨.seg k 3, (chainCrossings (F := F) (n := n) 1 (.seg k 2) (dropCrossIdxs A cs k)).2,
        1, Or.inl rfl, .const 1⟩] := by
  obtain ⟨hyLo, hy4, hyHi, hxu, hxv, hyuv, _⟩ := hv
  simp only [↓reduceIte] at hyuv
  have hxk_eq : ∀ d k₁, portX A d k₁ = portX A true k → d = true ∧ k₁ = k := fun d k₁ h => by
    by_contra hne
    have hsep := portX_sep A d true k₁ k (fun hp => hne ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
    omega
  have hxk_m2 : ∀ k₁, (portX A true k₁ : Int) - 2 ≠ portX A true k := fun k₁ h => by
    by_cases heq : (true, k₁) = (true, k)
    · rw [(Prod.mk.inj heq).2] at h; omega
    · have hsep := portX_sep A true true k₁ k heq; omega
  have hxk_p2 : ∀ k₁, (portX A false k₁ : Int) + 2 ≠ portX A true k := fun k₁ h => by
    have hsep := portX_sep A false true k₁ k (fun hp => absurd (Prod.mk.inj hp).1 (by decide))
    omega
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v, hv'⟩ | (rfl | rfl | rfl)) | ⟨c, hc⟩) | ⟨k', hk'⟩)
  · split_ifs at hv'
    cases Option.some.inj hv'
    simp [slotPos] at hyuv; omega
  · simp [slotPos] at hyuv; omega
  · simp [slotPos] at hyuv; omega
  · simp [slotPos] at hyuv; omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only at hxu hxv
     obtain ⟨ha, _⟩ := hex_x_zero_of_eq_portX A cs c _ false true k hxu
     obtain ⟨hb, _⟩ := hex_x_zero_of_eq_portX A cs c _ true true k hxv
     omega)
  · dsimp only [wireEdgesOfEdge] at hk'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · dsimp only [slotPos] at hxu
      exact absurd (hxk_eq false k' (by simpa [portX] using hxu)).1 (by decide)
    · dsimp only [slotPos] at hxu
      exact absurd (hxk_eq false k' (by simpa [portX] using hxu)).1 (by decide)
    · obtain ⟨c, hc, hu, _⟩ := chainCrossings_mem_u 1 (.seg k' 0) _ h_r
      rw [hu] at hxu
      obtain ⟨_, _, hcd⟩ := hex_x_zero_of_eq_portX A cs c _ false true k hxu
      have hcd' := ((riserCrossIdxs_nodup_mem A cs k').2 c hc).2
      rw [hcd'] at hcd; cases hcd
    · dsimp only [slotPos] at hxu
      exact absurd (hxk_eq false k' (by simpa [portX] using hxu)).1 (by decide)
    · dsimp only [slotPos] at hxv
      exact False.elim (hxk_p2 k' (by simpa [portX] using hxv))
    · obtain ⟨c, _, hu, _⟩ := chainCrossings_mem_u 0 (.seg k' 1) _ h_t
      rw [hu] at hxu
      obtain ⟨h01, _⟩ := hex_x_zero_of_eq_portX A cs c _ false true k hxu
      simp at h01
    · dsimp only [slotPos] at hxu
      exact False.elim (hxk_m2 k' (by simpa [portX] using hxu))
    · dsimp only [slotPos] at hxu
      exact False.elim (hxk_m2 k' (by simpa [portX] using hxu))
    · obtain ⟨c, hc, hu, _⟩ := chainCrossings_mem_u 1 (.seg k' 2) _ h_d
      rw [hu] at hxu
      obtain ⟨_, hck, _⟩ := hex_x_zero_of_eq_portX A cs c _ false true k hxu
      have hck' := ((dropCrossIdxs_nodup_mem A cs k').2 c hc).1
      have hk_eq : k' = k := hck'.symm.trans hck
      subst hk_eq; exact List.mem_append_left _ h_d
    · dsimp only [slotPos] at hxu
      have hk_eq := (hxk_eq true k' (by simpa [portX] using hxu)).2
      subst hk_eq; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · simp [slotPos] at hyuv; omega
    · simp [slotPos] at hyuv; omega

/-- Equal `y` with `edgeY` forces local `hex` slot `a = 0`. -/
theorem hex_y_zero_of_eq_edgeY {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (c : Fin cs.length) (a : Fin 3) (isW : Bool)
    (k : Fin A.edges.length) (hy : (slotPos A cs isW (.hex c a)).y = edgeY k.val) :
    a.val = 0 ∧ cs[c.val].i = k := by
  have hb := slotPos_hex_box A cs isW c a
  dsimp only at hb
  have hi : cs[c.val].i = k := by
    dsimp only [crossY, edgeY] at hb hy
    exact Fin.ext (by omega)
  rw [slotPos_hex_eq_add] at hy
  dsimp only [crossY] at hy
  rw [hi] at hy
  have hl0 : (hexLocalPt cs[c.val].isDrop isW a).2 = 0 := by omega
  rcases a with ⟨av, ha⟩
  rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
  · exact ⟨rfl, hi⟩
  · cases isW <;> cases hd' : cs[c.val].isDrop <;> simp [hexLocalPt, hd'] at hl0
  · cases isW <;> cases hd' : cs[c.val].isDrop <;> simp [hexLocalPt, hd'] at hl0

private theorem mem_trackChain_of_horizTrack {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) (k : Fin A.edges.length)
    (xLo xHi : Int) (he : e ∈ abpRawEdges A cs) (ht : HorizTrackInfo A cs e k xLo xHi) :
    e ∈ (chainCrossings (F := F) (n := n) 0 (.seg k 1) (trackCrossIdxs A cs k)).1 ++
      [⟨.seg k 2, (chainCrossings (F := F) (n := n) 0 (.seg k 1) (trackCrossIdxs A cs k)).2,
        1, Or.inl rfl, .const 1⟩] := by
  obtain ⟨_, _, _, hyu, hyv, _⟩ := ht
  have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v, hv'⟩ | (rfl | rfl | rfl)) | ⟨c, hc⟩) | ⟨k', hk'⟩)
  · split_ifs at hv'; cases Option.some.inj hv'; simp [slotPos] at hyu; omega
  · simp [slotPos] at hyu
  · simp [slotPos] at hyu
  · simp [slotPos] at hyu; omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only at hyu hyv
     obtain ⟨ha, _⟩ := hex_y_zero_of_eq_edgeY A cs c _ false k hyu
     obtain ⟨hb, _⟩ := hex_y_zero_of_eq_edgeY A cs c _ true k hyv
     omega)
  · dsimp only [wireEdgesOfEdge] at hk'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · simp [slotPos, edgeY] at hyu; omega
    · simp [slotPos, edgeY] at hyu; omega
    · obtain ⟨c, _, hu, _⟩ := chainCrossings_mem_u 1 (.seg k' 0) _ h_r
      rw [hu] at hyu
      obtain ⟨h10, _⟩ := hex_y_zero_of_eq_edgeY A cs c _ false k hyu
      simp at h10
    · simp [slotPos, edgeY] at hyu; omega
    · simp [slotPos, edgeY] at hyu; omega
    · obtain ⟨c, hc, hu, _⟩ := chainCrossings_mem_u 0 (.seg k' 1) _ h_t
      rw [hu] at hyu
      obtain ⟨_, hci⟩ := hex_y_zero_of_eq_edgeY A cs c _ false k hyu
      have hci' := (trackCrossIdxs_nodup_mem A cs k').2 c hc
      have hk_eq : k' = k := hci'.symm.trans hci
      subst hk_eq; exact List.mem_append_left _ h_t
    · simp [slotPos, edgeY] at hyu
      have hk_eq : k' = k := Fin.ext (by omega)
      subst hk_eq; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · simp [slotPos, edgeY] at hyv; omega
    · obtain ⟨c, _, hu, _⟩ := chainCrossings_mem_u 1 (.seg k' 2) _ h_d
      rw [hu] at hyu
      obtain ⟨h10, _⟩ := hex_y_zero_of_eq_edgeY A cs c _ false k hyu
      simp at h10
    · simp [slotPos, edgeY] at hyu; omega
    · simp [slotPos, edgeY] at hyu; omega
    · simp [slotPos, edgeY] at hyv; omega

/-- Disjointness of distinct vertical segments at `(d, k)`. -/
theorem vertSeg_disjoint_of_ne {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length} (d : Bool) (k : Fin A.edges.length)
    {yLo₁ yHi₁ yLo₂ yHi₂ : Int}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs) (hne : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v))
    (hv1 : VertSegInfo A cs e₁ d k yLo₁ yHi₁) (hv2 : VertSegInfo A cs e₂ d k yLo₂ yHi₂) :
    yHi₁ < yLo₂ ∨ yHi₂ < yLo₁ := by
  obtain ⟨ha1, hb1, hc1, hxu1, hxv1, hyuv1, hsk1, hLo1, hHi1, hCase1⟩ := hv1
  obtain ⟨ha2, hb2, hc2, hxu2, hxv2, hyuv2, hsk2, hLo2, hHi2, hCase2⟩ := hv2
  have hne_y : yLo₁ ≠ yLo₂ := by
    intro heq
    subst heq
    rcases d with _ | _
    · have hv_eq : e₁.v = e₂.v := by
        rcases hCase1 with h12 | ⟨c, hck, hcd, hyc⟩
        · exact ((hLo1 yLo₁ rfl).1.mp h12).trans ((hLo2 yLo₁ rfl).1.mp h12).symm
        · exact ((hLo1 yLo₁ rfl).2 c hck hcd hyc).trans
            ((hLo2 yLo₁ rfl).2 c hck hcd hyc).symm
      have hr1 := mem_riserChain_of_vertSeg A cs e₁ k yLo₁ yHi₁ he1
        ⟨ha1, hb1, hc1, hxu1, hxv1, hyuv1, hsk1, hLo1, hHi1, hCase1⟩
      have hr2 := mem_riserChain_of_vertSeg A cs e₂ k yLo₁ yHi₂ he2
        ⟨ha2, hb2, hc2, hxu2, hxv2, hyuv2, hsk2, hLo2, hHi2, hCase2⟩
      have hnd : (((chainCrossings (F := F) (n := n) 1 (.seg k 0) (riserCrossIdxs A cs k)).1 ++
          [(⟨.seg k 1, (chainCrossings (F := F) (n := n) 1 (.seg k 0) (riserCrossIdxs A cs k)).2,
            1, Or.inl rfl, .const 1⟩ : RawBipEdge F n A.V A.edges.length cs.length)]).map
            fun x : RawBipEdge F n A.V A.edges.length cs.length => x.v).Nodup := by
        rw [chainCrossings_v_map, List.nodup_cons]
        refine ⟨fun hm => ?_, (riserCrossIdxs_nodup_mem A cs k).1.map
          fun a b h => (SideSlot.hex.inj h).1⟩
        rcases List.mem_map.mp hm with ⟨_, _, hm'⟩; cases hm'
      have heeq := nodup_map_inj_mem hnd e₁ hr1 e₂ hr2 hv_eq
      exact hne (by rw [heeq])
    · have hu_eq : e₁.u = e₂.u := by
        rcases hCase1 with h12 | ⟨c, hck, hcd, hyc⟩
        · exact ((hLo1 yLo₁ rfl).1.mp h12).trans ((hLo2 yLo₁ rfl).1.mp h12).symm
        · exact ((hLo1 yLo₁ rfl).2 c hck hcd hyc).trans
            ((hLo2 yLo₁ rfl).2 c hck hcd hyc).symm
      have hd1 := mem_dropChain_of_vertSeg A cs e₁ k yLo₁ yHi₁ he1
        ⟨ha1, hb1, hc1, hxu1, hxv1, hyuv1, hsk1, hLo1, hHi1, hCase1⟩
      have hd2 := mem_dropChain_of_vertSeg A cs e₂ k yLo₁ yHi₂ he2
        ⟨ha2, hb2, hc2, hxu2, hxv2, hyuv2, hsk2, hLo2, hHi2, hCase2⟩
      have hnd : (((chainCrossings (F := F) (n := n) 1 (.seg k 2) (dropCrossIdxs A cs k)).1 ++
          [(⟨.seg k 3, (chainCrossings (F := F) (n := n) 1 (.seg k 2) (dropCrossIdxs A cs k)).2,
            1, Or.inl rfl, .const 1⟩ : RawBipEdge F n A.V A.edges.length cs.length)]).map
            fun x : RawBipEdge F n A.V A.edges.length cs.length => x.u).Nodup := by
        rw [chainCrossings_u_map, List.nodup_append]
        refine ⟨(dropCrossIdxs_nodup_mem A cs k).1.map fun a b h => (SideSlot.hex.inj h).1,
          List.nodup_singleton _, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        rcases List.mem_map.mp hx with ⟨_, _, hx'⟩
        rw [← hx'] at heq; cases heq
      have heeq := nodup_map_inj_mem hnd e₁ hd1 e₂ hd2 hu_eq
      exact hne (by rw [heeq])
  rcases lt_or_gt_of_ne hne_y with hlt | hgt
  · left
    rcases hCase2 with h12 | ⟨c, hck, hcd, hyc⟩
    · omega
    · rcases hsk1 c hck hcd with hc1 | hc2 <;> omega
  · right
    rcases hCase1 with h12 | ⟨c, hck, hcd, hyc⟩
    · omega
    · rcases hsk2 c hck hcd with hc1 | hc2 <;> omega

/-- Disjointness of distinct horizontal tracks on edge `k`. -/
theorem horizTrack_disjoint_of_ne {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length} (k : Fin A.edges.length)
    {xLo₁ xHi₁ xLo₂ xHi₂ : Int}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs) (hne : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v))
    (ht1 : HorizTrackInfo A cs e₁ k xLo₁ xHi₁) (ht2 : HorizTrackInfo A cs e₂ k xLo₂ xHi₂) :
    xHi₁ < xLo₂ ∨ xHi₂ < xLo₁ := by
  obtain ⟨ha1, hb1, hc1, hyu1, hyv1, hxv1, hxu1, hsk1, hLo1, hHi1, hCase1⟩ := ht1
  obtain ⟨ha2, hb2, hc2, hyu2, hyv2, hxv2, hxu2, hsk2, hLo2, hHi2, hCase2⟩ := ht2
  have hne_x : xLo₁ ≠ xLo₂ := by
    intro heq
    subst heq
    have hv_eq : e₁.v = e₂.v := by
      rcases hCase1 with hxp | ⟨c, hci, hxc⟩
      · exact (hLo1.1.mp hxp).trans (hLo2.1.mp hxp).symm
      · exact (hLo1.2 c hci hxc).trans (hLo2.2 c hci hxc).symm
    have htr1 := mem_trackChain_of_horizTrack A cs e₁ k xLo₁ xHi₁ he1
      ⟨ha1, hb1, hc1, hyu1, hyv1, hxv1, hxu1, hsk1, hLo1, hHi1, hCase1⟩
    have htr2 := mem_trackChain_of_horizTrack A cs e₂ k xLo₁ xHi₂ he2
      ⟨ha2, hb2, hc2, hyu2, hyv2, hxv2, hxu2, hsk2, hLo2, hHi2, hCase2⟩
    have hnd : (((chainCrossings (F := F) (n := n) 0 (.seg k 1) (trackCrossIdxs A cs k)).1 ++
        [(⟨.seg k 2, (chainCrossings (F := F) (n := n) 0 (.seg k 1) (trackCrossIdxs A cs k)).2,
          1, Or.inl rfl, .const 1⟩ : RawBipEdge F n A.V A.edges.length cs.length)]).map
          fun x : RawBipEdge F n A.V A.edges.length cs.length => x.v).Nodup := by
      rw [chainCrossings_v_map, List.nodup_cons]
      refine ⟨fun hm => ?_, (trackCrossIdxs_nodup_mem A cs k).1.map
        fun a b h => (SideSlot.hex.inj h).1⟩
      rcases List.mem_map.mp hm with ⟨_, _, hm'⟩; cases hm'
    have heeq := nodup_map_inj_mem hnd e₁ htr1 e₂ htr2 hv_eq
    exact hne (by rw [heeq])
  rcases lt_or_gt_of_ne hne_x with hlt | hgt
  · left
    rcases hCase2 with hxp | ⟨c, hci, hxc⟩
    · omega
    · rcases hsk1 c hci with hc1 | hc2 <;> omega
  · right
    rcases hCase1 with hxp | ⟨c, hci, hxc⟩
    · omega
    · rcases hsk2 c hci with hc1 | hc2 <;> omega

/-- Disjointness of any vertical segment and horizontal track. -/
theorem vertSeg_horizTrack_disjoint {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length} (d : Bool) (k₁ k₂ : Fin A.edges.length)
    {yLo yHi xLo xHi : Int}
    (hv : VertSegInfo A cs e₁ d k₁ yLo yHi) (ht : HorizTrackInfo A cs e₂ k₂ xLo xHi) :
    yHi < edgeY k₂.val ∨ (edgeY k₂.val : Int) < yLo ∨
    (portX A d k₁ : Int) < xLo ∨ xHi < portX A d k₁ := by
  by_contra hnot
  have h1 : yLo ≤ edgeY k₂.val ∧ (edgeY k₂.val : Int) ≤ yHi ∧
      xLo ≤ portX A d k₁ ∧ (portX A d k₁ : Int) ≤ xHi := by omega
  have hyHi_le := hv.2.2.1
  have hk21 : k₂.val < k₁.val := by dsimp only [edgeY] at h1 hyHi_le; omega
  have hxp_lt : edgeXp A k₂ < portX A d k₁ := by have hx1 := ht.1; omega
  have hxq_lt : portX A d k₁ < edgeXq A k₂ := by have hx2 := ht.2.2.1; omega
  let cr : CrossDesc A.edges.length := ⟨k₂, k₁, d, hk21⟩
  have hcr_mem : cr ∈ cs := hcs ▸ (mem_normCrossings_iff A cr).mpr ⟨hxp_lt, hxq_lt⟩
  obtain ⟨c, hc_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr_mem
  let cF : Fin cs.length := ⟨c, hc_lt⟩
  have hck : cs[cF.val].k = k₁ := congrArg CrossDesc.k hcr_eq
  have hcd : cs[cF.val].isDrop = d := congrArg CrossDesc.isDrop hcr_eq
  have hci : cs[cF.val].i = k₂ := congrArg CrossDesc.i hcr_eq
  rcases hv.2.2.2.2.2.2.1 cF hck hcd with hlo | hhi
  · dsimp only [crossY, cF] at hlo; rw [hci] at hlo; omega
  · dsimp only [crossY, cF] at hhi; rw [hci] at hhi; omega

end PNP.HexCrossoverPlanarMatchingCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz10UniversalCircuitParametrization
import PNP.Valiant76UniversalCircuitTheorem

/-!
# Universal Depth-4 Arithmetic Circuit Graphs and Parametrization Mappings

Formalization of Ran Raz (*Theory of Computing* 6(7):135–177, 2010,
`doi:10.4086/toc.2010.v006a007`), Sections 2.3 and 5.1–5.2 (`gammaDepth4`,
`univDepth4Graph`, Propositions 2.9, 5.1, 5.2, 5.3), together with the explicit structural
contrast against Valiant's (1976) universal Boolean circuit (`valiant76_contrasted_with_raz10`).
-/

namespace PNP.Raz10UniversalDepth4Parametrization

open MvPolynomial
open scoped BigOperators
open PNP.ElusivePolynomialMapsCore
open PNP.Raz10CutObstructionAndNormalForms
open PNP.Raz10UniversalCircuitParametrization

/-! ## Section 5: Universal Depth-4 Circuit-Graph `univDepth4Graph` and `Γ_D` (Raz §§2.3, 5.1–5.2) -/

section Depth4Parametrization

/-- Offset of incoming edges to depth-2 `.sum` gates strictly preceding node `v` in `G`. -/
def depth2SumEdgeOffset {n m : ℕ} (G : UArithGraph n m) (v : ℕ) : ℕ :=
  ((List.range v).map fun u =>
    match G.nodes[u]? with
    | some nd => if nd.kind = .sum ∧ G.nodeDepths.getD u 0 = 2 then nd.children.length else 0
    | none => 0).sum

/-- Total number `S_D(G)` of edges entering depth-2 `.sum` gates of `G`. -/
def depth2SumEdges {n m : ℕ} (G : UArithGraph n m) : ℕ :=
  depth2SumEdgeOffset G G.nodes.length

/-- Instantiate every incoming edge of every depth-2 `.sum` gate in `G` with weights `y`,
setting all other edges (depth-1, depth-3, depth-4) to `1`. -/
def assignDepth2SumEdges {R : Type} [One R] {n m : ℕ}
    (G : UArithGraph n m) (y : ℕ → R) : UArithCircuit R n m where
  nodes := G.nodes.mapIdx fun v nd =>
    { kind := nd.kind
      edges :=
        if nd.kind = .sum ∧ G.nodeDepths.getD v 0 = 2 then
          nd.children.mapIdx fun j u => (u, y (depth2SumEdgeOffset G v + j))
        else nd.children.map fun u => (u, (1 : R)) }
  outputs := G.outputs

/-- Assigning depth-2 `.sum` edge weights preserves the underlying circuit-graph `G`. -/
@[simp] theorem assignDepth2SumEdges_toGraph {R : Type} [One R] {n m : ℕ}
    (G : UArithGraph n m) (y : ℕ → R) : (assignDepth2SumEdges G y).toGraph = G := by
  rcases G with ⟨nodes, outputs⟩
  simp only [UArithCircuit.toGraph, assignDepth2SumEdges]; congr 1
  refine List.ext_getElem (by simp) fun v hv _ => ?_
  simp only [List.length_map, List.length_mapIdx] at hv
  simp only [List.getElem_map, List.getElem_mapIdx]; rcases nodes[v] with ⟨k, ch⟩
  congr 1; split_ifs
  · refine List.ext_getElem (by simp) fun j hj _ => by simp
  · simp [List.map_map, Function.comp_def]

/-- Monotonicity of `depth2SumEdgeOffset G` in the node index. -/
theorem depth2SumEdgeOffset_mono {n m : ℕ} (G : UArithGraph n m) {a b : ℕ} (hab : a ≤ b) :
    depth2SumEdgeOffset G a ≤ depth2SumEdgeOffset G b := by
  unfold depth2SumEdgeOffset
  rw [show b = a + (b - a) by omega, List.range_add, List.map_append, List.sum_append]; omega

/-- Recurrence advancing `depth2SumEdgeOffset G` by one node. -/
theorem depth2SumEdgeOffset_succ {n m : ℕ} (G : UArithGraph n m) {v : ℕ}
    (hv : v < G.nodes.length) :
    depth2SumEdgeOffset G (v + 1) = depth2SumEdgeOffset G v +
      (if (G.nodes[v]'hv).kind = .sum ∧ G.nodeDepths.getD v 0 = 2 then
        (G.nodes[v]'hv).children.length else 0) := by
  unfold depth2SumEdgeOffset
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.getElem?_eq_getElem hv]

/-- Every edge index `depth2SumEdgeOffset G v + j` at a depth-2 `.sum` node `v` is `< depth2SumEdges G`. -/
theorem depth2SumEdgeOffset_add_lt {n m : ℕ} (G : UArithGraph n m) {v j : ℕ}
    (hv : v < G.nodes.length) (hk : (G.nodes[v]'hv).kind = .sum) (hd2 : G.nodeDepths.getD v 0 = 2)
    (hj : j < (G.nodes[v]'hv).children.length) :
    depth2SumEdgeOffset G v + j < depth2SumEdges G := by
  have h1 := depth2SumEdgeOffset_succ G hv
  have h2 := depth2SumEdgeOffset_mono G (show v + 1 ≤ G.nodes.length by omega)
  simp only [hk, hd2, and_self, ↓reduceIte] at h1; unfold depth2SumEdges; omega

/-- Congruence for `assignDepth2SumEdges` on edge indices `< depth2SumEdges G`. -/
theorem assignDepth2SumEdges_congr_lt {R : Type} [One R] {n m : ℕ}
    (G : UArithGraph n m) (y₁ y₂ : ℕ → R) (h : ∀ k < depth2SumEdges G, y₁ k = y₂ k) :
    assignDepth2SumEdges G y₁ = assignDepth2SumEdges G y₂ := by
  rcases G with ⟨nodes, outputs⟩
  simp only [assignDepth2SumEdges]; congr 1
  apply List.ext_getElem <;> [simp; intro v hv _]
  simp only [List.length_mapIdx] at hv; simp only [List.getElem_mapIdx]
  split_ifs with hs
  · simp only [UCircNode.mk.injEq, true_and]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_mapIdx] at hj; simp only [List.getElem_mapIdx, Prod.mk.injEq, true_and]
    exact h _ (depth2SumEdgeOffset_add_lt
      ({ nodes := nodes, outputs := outputs } : UArithGraph n m) hv hs.1 hs.2 hj)
  · rfl

private theorem map_toMvPolyWire_assignDepth2SumEdges {A B : Type} [CommRing A] [CommRing B]
    {n m : ℕ} (G : UArithGraph n m) (φ : A →+* B) (y : ℕ → A) (v : ℕ) :
    MvPolynomial.map φ ((assignDepth2SumEdges G y).toMvPolyWire v) =
      (assignDepth2SumEdges G fun k => φ (y k)).toMvPolyWire v := by
  let ψ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) B := MvPolynomial.map φ
  have hnodes : ((assignDepth2SumEdges G y).nodes.map fun nd =>
      ({ kind := nd.kind, edges := nd.edges.map fun p => (p.1, φ p.2) } : UCircNode B n)) =
      (assignDepth2SumEdges G fun k => φ (y k)).nodes := by
    simp only [assignDepth2SumEdges]; apply List.ext_getElem <;> [simp; intro k hk _]
    simp only [List.length_map, List.length_mapIdx] at hk; simp only [List.getElem_map, List.getElem_mapIdx]
    split_ifs
    · simp only [UCircNode.mk.injEq, true_and]
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map, List.length_mapIdx] at hj; simp [List.getElem_map, List.getElem_mapIdx]
    · simp [List.map_map, Function.comp_def]
  have hrec : ∀ (ns : List (UCircNode A n)) (acc : List (MvPolynomial (Fin n) A)),
      (ns.map fun nd => ({ kind := nd.kind, edges := nd.edges.map fun p => (p.1, φ p.2) } :
          UCircNode B n)).foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
          (acc.map ψ) =
        (ns.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) acc).map ψ := by
    intro ns; induction ns with
    | nil => intro acc; rfl
    | cons nd ns ih =>
        intro acc
        have hgd : ∀ k, (acc.map ψ).getD k 0 = ψ (acc.getD k 0) := fun k => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
          cases acc[k]? <;> simp [map_zero]
        have hstep : ({ kind := nd.kind, edges := nd.edges.map fun p => (p.1, φ p.2) } :
            UCircNode B n).evalStep MvPolynomial.C MvPolynomial.X (acc.map ψ) =
            ψ (nd.evalStep MvPolynomial.C MvPolynomial.X acc) := by
          cases hk : nd.kind <;>
            simp only [UCircNode.evalStep, hk, hgd, map_list_sum, map_list_prod, List.map_map,
              Function.comp_def, map_mul, map_one, MvPolynomial.map_X, ψ, MvPolynomial.map_C]
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep, ← List.map_singleton, ← List.map_append]
        exact ih (acc ++ [nd.evalStep MvPolynomial.C MvPolynomial.X acc])
  have hw := hrec (assignDepth2SumEdges G y).nodes []
  rw [List.map_nil, hnodes] at hw
  have hgd : ∀ xs : List (MvPolynomial (Fin n) A), (xs.map ψ).getD v 0 = ψ (xs.getD v 0) := fun xs => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases xs[v]? <;> simp [map_zero]
  dsimp only [UArithCircuit.toMvPolyWire, UArithCircuit.evalWires]
  change ψ (((assignDepth2SumEdges G y).evalWires MvPolynomial.C MvPolynomial.X).getD v 0) = _
  rw [← hgd]; exact congrArg (fun l => l.getD v 0) hw.symm

/-- **Raz (2010) `Γ_D` Depth-4 Polynomial Map (`gammaDepth4`):**
for `G : UArithGraph n 1`, maps weights `(y₀, …, y_{S_D(G)-1})` on incoming edges of depth-2
`.sum` gates (with depth-1, depth-3, and depth-4 weights fixed to `1`) to `H(g) ∈ F^{C(n+r-1, r)}`
where `g` is computed by `assignDepth2SumEdges G y`. -/
noncomputable def gammaDepth4 {F : Type} [CommRing F] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (G : UArithGraph n 1) :
    Fin (Nat.choose (n + r - 1) r) → MvPolynomial (Fin (depth2SumEdges G)) F :=
  let s := depth2SumEdges G
  let ΦY : UArithCircuit (MvPolynomial (Fin s) F) n 1 :=
    assignDepth2SumEdges G fun idx => if h : idx < s then MvPolynomial.X ⟨idx, h⟩ else 0
  coeffIsoSingle hn r (ΦY.toMvPolyVec 0)

/-- Evaluating `gammaDepth4 hn r G` at `y : Fin (depth2SumEdges G) → F` equals `coeffIsoSingle` on
`assignDepth2SumEdges G y`. -/
theorem gammaDepth4_evalAt {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (G : UArithGraph n 1) (y : Fin (depth2SumEdges G) → F) :
    PolyMap.evalAt (gammaDepth4 (F := F) hn r G) y =
      coeffIsoSingle hn r
        ((assignDepth2SumEdges G fun idx => if h : idx < depth2SumEdges G then y ⟨idx, h⟩ else 0).toMvPolyVec 0) := by
  funext k; let φ : MvPolynomial (Fin (depth2SumEdges G)) F →+* F := MvPolynomial.eval y
  have hfn : (fun idx => φ (if h : idx < depth2SumEdges G then
      (MvPolynomial.X ⟨idx, h⟩ : MvPolynomial (Fin (depth2SumEdges G)) F) else 0)) =
      (fun idx => if h : idx < depth2SumEdges G then y ⟨idx, h⟩ else 0) := by
    funext idx; split_ifs <;> simp [φ]
  dsimp only [PolyMap.evalAt, gammaDepth4]; rw [← coeffIsoSingle_map hn r φ]; congr 2
  change MvPolynomial.map φ ((assignDepth2SumEdges G _).toMvPolyWire (G.outputs 0)) = _
  rw [map_toMvPolyWire_assignDepth2SumEdges G φ, hfn]; rfl

/-- Over any `[CommRing F]`, `gammaDepth4` is the `Int.castRingHom F` pushforward of `ℤ`. -/
theorem gammaDepth4_eq_map_int {F : Type} [CommRing F] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (G : UArithGraph n 1) (k : Fin (Nat.choose (n + r - 1) r)) :
    gammaDepth4 (F := F) hn r G k = MvPolynomial.map (Int.castRingHom F) (gammaDepth4 (F := ℤ) hn r G k) := by
  let φ : MvPolynomial (Fin (depth2SumEdges G)) ℤ →+* MvPolynomial (Fin (depth2SumEdges G)) F :=
    MvPolynomial.map (Int.castRingHom F)
  have hfn : (fun idx => φ (if h : idx < depth2SumEdges G then
      (MvPolynomial.X ⟨idx, h⟩ : MvPolynomial (Fin (depth2SumEdges G)) ℤ) else 0)) =
      (fun idx => if h : idx < depth2SumEdges G then
        (MvPolynomial.X ⟨idx, h⟩ : MvPolynomial (Fin (depth2SumEdges G)) F) else 0) := by
    funext idx; split_ifs <;> simp [φ]
  dsimp only [gammaDepth4]; rw [← coeffIsoSingle_map hn r φ]; congr 2
  change _ = MvPolynomial.map φ ((assignDepth2SumEdges G _).toMvPolyWire (G.outputs 0))
  rw [map_toMvPolyWire_assignDepth2SumEdges G φ, hfn]; rfl

private def gD2WeightsGo {F : Type} [Zero F] {n m : ℕ} (G : UArithGraph n m)
    (w : ℕ → ℕ → F) : ℕ → ℕ → List (UGraphNode n) → F
  | _, _, [] => 0
  | off, k, nd :: rest =>
      if nd.kind = .sum ∧ G.nodeDepths.getD off 0 = 2 then
        if k < nd.children.length then w off k else gD2WeightsGo G w (off + 1) (k - nd.children.length) rest
      else gD2WeightsGo G w (off + 1) k rest

private theorem gD2WeightsGo_spec {F : Type} [Zero F] {n m : ℕ} (G : UArithGraph n m) (w : ℕ → ℕ → F)
    {v j : ℕ} (hv : v < G.nodes.length) (hks : (G.nodes[v]'hv).kind = .sum)
    (hd2 : G.nodeDepths.getD v 0 = 2) (hj : j < (G.nodes[v]'hv).children.length) :
    ∀ (d off0 : ℕ), off0 + d = v →
      gD2WeightsGo G w off0 (depth2SumEdgeOffset G v + j - depth2SumEdgeOffset G off0) (G.nodes.drop off0) =
        w v j
  | 0, off0, h0 => by
      rw [Nat.add_zero] at h0; subst h0
      rw [List.drop_eq_getElem_cons hv, gD2WeightsGo]
      have hs : (G.nodes[off0]'hv).kind = .sum ∧ G.nodeDepths.getD off0 0 = 2 := ⟨hks, hd2⟩
      simp only [hs, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hj]
  | d + 1, off0, hd => by
      have hoff : off0 < G.nodes.length := by omega
      have hsucc := depth2SumEdgeOffset_succ G hoff
      have hmono := depth2SumEdgeOffset_mono G (show off0 + 1 ≤ v by omega)
      have ih := gD2WeightsGo_spec G w hv hks hd2 hj d (off0 + 1) (by omega)
      rw [List.drop_eq_getElem_cons hoff, gD2WeightsGo]
      by_cases hs : (G.nodes[off0]'hoff).kind = .sum ∧ G.nodeDepths.getD off0 0 = 2
      · simp only [hs, and_self, ↓reduceIte]
        have hnot : ¬ (depth2SumEdgeOffset G v + j - depth2SumEdgeOffset G off0 <
            (G.nodes[off0]'hoff).children.length) := by
          simp only [hs, and_self, ↓reduceIte] at hsucc; omega
        simp only [hnot, ↓reduceIte]
        rw [show depth2SumEdgeOffset G v + j - depth2SumEdgeOffset G off0 -
            (G.nodes[off0]'hoff).children.length =
            depth2SumEdgeOffset G v + j - depth2SumEdgeOffset G (off0 + 1) by
          simp only [hs, and_self, ↓reduceIte] at hsucc; omega]
        exact ih
      · simp only [hs, ↓reduceIte]
        rw [show depth2SumEdgeOffset G off0 = depth2SumEdgeOffset G (off0 + 1) by
          rw [hsucc]; simp only [hs, ↓reduceIte, add_zero]]
        exact ih

private theorem assignDepth2SumEdges_gD2Weights_wire {F : Type} [CommRing F] {n m : ℕ}
    (G : UArithGraph n m) (w : ℕ → ℕ → F) (v : ℕ) (hv : v < G.nodes.length) :
    let Γ := assignDepth2SumEdges G (fun idx => gD2WeightsGo G w 0 idx G.nodes)
    (Γ.nodes[v]'(by simpa [Γ, assignDepth2SumEdges] using hv)).edges =
      if (G.nodes[v]'hv).kind = .sum ∧ G.nodeDepths.getD v 0 = 2 then
        (G.nodes[v]'hv).children.mapIdx fun j u => (u, w v j)
      else (G.nodes[v]'hv).children.map fun u => (u, (1 : F)) := by
  simp only [assignDepth2SumEdges, List.getElem_mapIdx]; split_ifs with hs
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_mapIdx] at hj; simp only [List.getElem_mapIdx, Prod.mk.injEq, true_and]
    simpa [depth2SumEdgeOffset] using gD2WeightsGo_spec G w hv hs.1 hs.2 hj v 0 (Nat.zero_add v)
  · rfl

private theorem list_count_sum_unique_parent {n : ℕ} (ns : List (UGraphNode n)) {v p₁ p₂ : ℕ}
    (hp1 : p₁ < ns.length) (hp2 : p₂ < ns.length)
    (hcnt : (ns.map fun nd => nd.children.count v).sum ≤ 1)
    (hv1 : v ∈ (ns[p₁]'hp1).children) (hv2 : v ∈ (ns[p₂]'hp2).children) : p₁ = p₂ := by
  by_contra hne
  have h12 := Finset.add_le_sum (f := fun i : Fin ns.length => (ns[i.val]).children.count v)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨p₁, hp1⟩ : Fin ns.length))
    (Finset.mem_univ (⟨p₂, hp2⟩ : Fin ns.length)) (fun h => hne (congrArg Fin.val h))
  dsimp only at h12
  have hsum_eq : (ns.map fun nd => nd.children.count v).sum =
      ∑ i : Fin ns.length, (ns[i.val]).children.count v := by
    have hm : (ns.map fun nd => nd.children.count v) =
        (List.finRange ns.length).map fun i : Fin ns.length => (ns[i.val]).children.count v :=
      List.ext_getElem (by simp) fun k hk _ => by simp at hk ⊢
    rw [hm]; exact list_sum_finRange_eq ns.length _
  have hc1 : 1 ≤ (ns[p₁]'hp1).children.count v := List.count_pos_iff.mpr hv1
  have hc2 : 1 ≤ (ns[p₂]'hp2).children.count v := List.count_pos_iff.mpr hv2
  omega

private theorem sumOutCount_children_nodup {n m : ℕ} (G : UArithGraph n m)
    (hcnt : ∀ v < G.nodes.length, G.sumOutCount v ≤ 1) (hWF : G.WellFormed = true)
    {p : ℕ} (hp : p < G.nodes.length) : (G.nodes[p]'hp).children.Nodup := by
  refine List.nodup_iff_count_le_one.mpr fun v => ?_
  by_cases hv : v < G.nodes.length
  · have h1 := hcnt v hv; dsimp only [UArithGraph.sumOutCount] at h1
    have hmem : (G.nodes[p]'hp).children.count v ∈ G.nodes.map (fun nd => nd.children.count v) :=
      List.mem_map.mpr ⟨G.nodes[p]'hp, List.getElem_mem hp, rfl⟩
    have hle := List.le_sum_of_mem hmem; omega
  · have hWF' := hWF; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF'
    have hloc := uGraphNodesValidFrom_take_elem G.nodes 0 p hWF'.1 hp
    simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
    have hnot : v ∉ (G.nodes[p]'hp).children := fun hm => hv ((hloc.2 v hm).trans hp)
    simp [List.count_eq_zero.mpr hnot]

private theorem list_prod_C_mul_monomial {F : Type} [CommRing F] {n : ℕ} :
    ∀ {α : Type} (es : List (α × F)) (val : α → MvPolynomial (Fin n) F),
      (es.map fun p => MvPolynomial.C p.2 * val p.1).prod =
        MvPolynomial.C (es.map Prod.snd).prod * (es.map fun p => val p.1).prod
  | _, [], _ => by simp
  | _, p :: ps, val => by simp only [List.map_cons, List.prod_cons, map_mul, list_prod_C_mul_monomial ps val]; ring

private theorem filter_snd_sum_of_nodup {α F : Type} [CommRing F] [DecidableEq α] :
    ∀ (xs : List (α × F)), (xs.map Prod.fst).Nodup → ∀ p ∈ xs,
      ((xs.filter fun q => decide (q.1 = p.1)).map Prod.snd).sum = p.2
  | [], _, _, hp => by cases hp
  | x :: xs, hnd, p, hp => by
      rcases List.nodup_cons.mp hnd with ⟨hxn, hnd'⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · have hnil : xs.filter (fun q => decide (q.1 = p.1)) = [] := List.filter_eq_nil_iff.mpr fun q hq => by
          simp only [decide_eq_true_eq]; intro hqe; exact hxn (hqe ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp [hnil]
      · have hne : x.1 ≠ p.1 := fun h => hxn (h ▸ List.mem_map.mpr ⟨p, hmem, rfl⟩)
        simp [hne, filter_snd_sum_of_nodup xs hnd' p hmem]

private def d2EdgeWeight {F : Type} [CommRing F] {n : ℕ} (Φ : UArithCircuit F n 1) (v j : ℕ) : F :=
  match Φ.nodes[v]? with
  | none => 0
  | some nd =>
      let e := nd.edges.getD j (0, 0)
      let wProd := match Φ.nodes[e.1]? with | some ndu => (ndu.edges.map Prod.snd).prod | none => 0
      match (List.range Φ.nodes.length).find? fun p => decide (Φ.toGraph.nodeDepths.getD p 0 = 3) &&
          match Φ.nodes[p]? with
          | some ndp => decide ((ndp.edges.getD 0 (0, 0)).1 = v ∨ (ndp.edges.getD 1 (0, 0)).1 = v)
          | none => false with
      | none => 0
      | some p => match Φ.nodes[p]? with
          | none => 0
          | some ndp =>
              let e0 := ndp.edges.getD 0 (0, 0); let e1 := ndp.edges.getD 1 (0, 0)
              let γ := match Φ.nodes[Φ.outputs 0]? with
                | some ndo => ((ndo.edges.filter fun q => decide (q.1 = p)).map Prod.snd).sum | none => 0
              if e0.1 = v then e.2 * wProd * e0.2 * γ else e.2 * wProd * e1.2

/-- **Raz Proposition 5.1 (`gammaDepth4_mem_image_iff`):**
For any circuit-graph `G : UArithGraph n 1` in `InNormalDepth4Form G r`, a degree-`r`
homogeneous polynomial `g ∈ F[x₁, …, x_n]` satisfies
`coeffIsoSingle hn r g ∈ Set.range (gammaDepth4 hn r G).evalAt` iff there exists a circuit `Φ`
with underlying graph `Φ.toGraph = G` computing `g`. -/
theorem gammaDepth4_mem_image_iff {F : Type} [Field F] {n r : ℕ} (hn : 1 ≤ n)
    (G : UArithGraph n 1) (hin4 : InNormalDepth4Form G r) {g : MvPolynomial (Fin n) F}
    (hg : g.IsHomogeneous r) :
    coeffIsoSingle hn r g ∈ Set.range (PolyMap.evalAt (gammaDepth4 (F := F) hn r G)) ↔
      ∃ Φ : UArithCircuit F n 1, Φ.toGraph = G ∧ Φ.toMvPolyVec 0 = g := by
  constructor
  · rintro ⟨y, hy⟩
    let Φ := assignDepth2SumEdges G fun idx => if h : idx < depth2SumEdges G then y ⟨idx, h⟩ else 0
    have hΦ_gr : Φ.toGraph = G := assignDepth2SumEdges_toGraph G _
    have hWFΦ : Φ.WellFormed = true := by simpa [UArithCircuit.WellFormed, hΦ_gr] using hin4.1
    have hj_lt : Φ.outputs 0 < Φ.nodes.length := by
      have h := hin4.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true,
        List.mem_finRange, decide_eq_true_eq, true_implies] at h
      simpa [Φ, assignDepth2SumEdges] using h.2 0
    have hΦ_hom : (Φ.toMvPolyVec 0).IsHomogeneous r := by
      have hw := Φ.toMvPolyWire_isHomogeneous hWFΦ (hΦ_gr.symm ▸ hin4.2.2.1.1) (Φ.outputs 0) hj_lt
      have hd : Φ.toGraph.syntacticDeg (Φ.outputs 0) = r := by rw [hΦ_gr]; exact hin4.2.2.1.2 0
      rwa [hd] at hw
    have hcoeff : coeffIsoSingle hn r (Φ.toMvPolyVec 0) = coeffIsoSingle hn r g := by
      rw [← gammaDepth4_evalAt hn r G y]; exact hy
    exact ⟨Φ, hΦ_gr, coeffIsoSingle_inj hn hΦ_hom hg hcoeff⟩
  · rintro ⟨Φ, rfl, rfl⟩
    let yFn := fun idx => gD2WeightsGo Φ.toGraph (d2EdgeWeight Φ) 0 idx Φ.toGraph.nodes
    let ΓΦ := assignDepth2SumEdges Φ.toGraph yFn
    have hWF : Φ.toGraph.WellFormed = true := hin4.1
    have hWF_Φ : Φ.WellFormed = true := hWF
    simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF
    have hΓlen : ΓΦ.nodes.length = Φ.nodes.length := by
      simp [ΓΦ, assignDepth2SumEdges, UArithCircuit.toGraph]
    have hcnt : ∀ v < Φ.toGraph.nodes.length, Φ.toGraph.sumOutCount v ≤ 1 := hin4.2.2.2.2.2.1
    have hsum_le1 : ∀ v < Φ.toGraph.nodes.length, (Φ.toGraph.nodes.map fun nd => nd.children.count v).sum ≤ 1 :=
      fun v hv => by have := hcnt v hv; dsimp only [UArithGraph.sumOutCount] at this; omega
    have hlayer := hin4.2.2.2.2.2.2.2
    have hΓwire : ∀ (v : ℕ) (hv : v < Φ.nodes.length),
        (ΓΦ.nodes[v]'(by omega)).edges =
          if (Φ.nodes[v]'hv).kind = .sum ∧ Φ.toGraph.nodeDepths.getD v 0 = 2 then
            ((Φ.nodes[v]'hv).edges.map Prod.fst).mapIdx fun j u => (u, d2EdgeWeight Φ v j)
          else ((Φ.nodes[v]'hv).edges.map Prod.fst).map fun u => (u, (1 : F)) := fun v hv => by
      have hvG : v < Φ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
      simpa [ΓΦ, yFn, UArithCircuit.toGraph] using
        assignDepth2SumEdges_gD2Weights_wire Φ.toGraph (d2EdgeWeight Φ) v hvG
    have hdepth3_unpack : ∀ (p : ℕ) (hp : p < Φ.nodes.length), Φ.toGraph.nodeDepths.getD p 0 = 3 →
        ∃ u₁ u₂ β₁ β₂, u₁ ≠ u₂ ∧ u₁ < p ∧ u₂ < p ∧ (Φ.nodes[p]'hp).kind = .prod ∧
          (Φ.nodes[p]'hp).edges = [(u₁, β₁), (u₂, β₂)] ∧
          Φ.toGraph.nodeDepths.getD u₁ 0 = 2 ∧ Φ.toGraph.nodeDepths.getD u₂ 0 = 2 := by
      intro p hp hd3
      have hpG : p < Φ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hp
      have hl := hlayer p hpG (Φ.toGraph.nodes[p]'hpG) (List.getElem?_eq_getElem hpG)
      rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hpk, hlen, hchd⟩ | ⟨h, _⟩ <;> try omega
      have hpk' : (Φ.nodes[p]'hp).kind = .prod := by simpa [UArithCircuit.toGraph] using hpk
      have hloc := uGraphNodesValidFrom_take_elem Φ.toGraph.nodes 0 p hWF.1 hpG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      cases he : (Φ.nodes[p]'hp).edges with
      | nil => simp [UArithCircuit.toGraph, he] at hlen
      | cons e1 r1 =>
        rcases r1 with _ | ⟨e2, r2⟩
        · simp [UArithCircuit.toGraph, he] at hlen
        · rcases r2 with _ | ⟨_, _⟩
          · have hndup := sumOutCount_children_nodup Φ.toGraph hcnt hin4.1 hpG
            have hu_ne : e1.1 ≠ e2.1 := by
              simpa [UArithCircuit.toGraph, he] using hndup
            have h1lt := hloc.2 e1.1 (by simp [UArithCircuit.toGraph, he])
            have h2lt := hloc.2 e2.1 (by simp [UArithCircuit.toGraph, he])
            have hd2_1 := hchd e1.1 (by simp [UArithCircuit.toGraph, he])
            have hd2_2 := hchd e2.1 (by simp [UArithCircuit.toGraph, he])
            exact ⟨e1.1, e2.1, e1.2, e2.2, hu_ne, h1lt, h2lt, hpk', rfl, hd2_1, hd2_2⟩
          · simp [UArithCircuit.toGraph, he] at hlen
    have hwire : ∀ (v : ℕ) (hv : v < Φ.nodes.length),
        let dv := Φ.toGraph.nodeDepths.getD v 0
        (dv = 0 → ΓΦ.toMvPolyWire v = Φ.toMvPolyWire v) ∧
        (dv = 1 → MvPolynomial.C ((Φ.nodes[v]'hv).edges.map Prod.snd).prod * ΓΦ.toMvPolyWire v =
          Φ.toMvPolyWire v) ∧
        (dv = 2 → ∀ (p : ℕ) (hp : p < Φ.nodes.length), Φ.toGraph.nodeDepths.getD p 0 = 3 →
          ∀ u₁ u₂ β₁ β₂, (Φ.nodes[p]'hp).edges = [(u₁, β₁), (u₂, β₂)] →
            let γ := match Φ.nodes[Φ.outputs 0]? with
              | some ndo => ((ndo.edges.filter fun q => decide (q.1 = p)).map Prod.snd).sum | none => 0
            (v = u₁ → ΓΦ.toMvPolyWire v = MvPolynomial.C (β₁ * γ) * Φ.toMvPolyWire v) ∧
            (v = u₂ → ΓΦ.toMvPolyWire v = MvPolynomial.C β₂ * Φ.toMvPolyWire v)) ∧
        (dv = 3 → ΓΦ.toMvPolyWire v = MvPolynomial.C
          (match Φ.nodes[Φ.outputs 0]? with
            | some ndo => ((ndo.edges.filter fun q => decide (q.1 = v)).map Prod.snd).sum | none => 0) *
          Φ.toMvPolyWire v) ∧
        (dv = 4 → ΓΦ.toMvPolyWire v = Φ.toMvPolyWire v) := by
      intro v; induction v using Nat.strong_induction_on with
      | h v ih =>
          intro hv
          have hvG : v < Φ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
          have hl := hlayer v hvG (Φ.toGraph.nodes[v]'hvG) (List.getElem?_eq_getElem hvG)
          have hloc := uGraphNodesValidFrom_take_elem Φ.toGraph.nodes 0 v hWF.1 hvG
          simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
          have hch_lt : ∀ p ∈ (Φ.nodes[v]'hv).edges, p.1 < v := fun p hp =>
            hloc.2 p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩)
          have hΓv : v < ΓΦ.nodes.length := by omega
          refine ⟨fun hd0 => ?_, fun hd1 => ?_, fun hd2 p hp hp3 u₁ u₂ β₁ β₂ hed_p => ?_, fun hd3 => ?_, fun hd4 => ?_⟩
          · rcases hl with ⟨_, i, hki⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
            have hkv : (Φ.nodes[v]'hv).kind = .var i := by simpa [UArithCircuit.toGraph] using hki
            have hΓk : (ΓΦ.nodes[v]'hΓv).kind = .var i := by
              simpa [ΓΦ, assignDepth2SumEdges, UArithCircuit.toGraph] using hkv
            rw [uCircEvalWires_step_prefix ΓΦ v hΓv, uCircEvalWires_step_prefix Φ v hv]
            simp [UCircNode.evalStep, hΓk, hkv]
          · rcases hl with ⟨h, _⟩ | ⟨_, hkp, _, _, hch0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
            have hkv : (Φ.nodes[v]'hv).kind = .prod := by simpa [UArithCircuit.toGraph] using hkp
            have hΓw := hΓwire v hv; simp only [hkv, reduceCtorEq, false_and, ↓reduceIte] at hΓw
            have hΓk : (ΓΦ.nodes[v]'hΓv).kind = .prod := by
              simpa [ΓΦ, assignDepth2SumEdges, UArithCircuit.toGraph] using hkv
            rw [uCircEvalWires_step_prefix ΓΦ v hΓv, uCircEvalStep_prod _ _ _ _ hΓk, hΓw,
              uCircEvalWires_step_prefix Φ v hv, uCircEvalStep_prod _ _ _ _ hkv]
            have h1 : ((((Φ.nodes[v]'hv).edges.map Prod.fst).map fun x => (x, (1 : F))).map
                fun p => MvPolynomial.C p.2 * ((ΓΦ.nodes.take v).foldl
                  (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD p.1 0) =
                (Φ.nodes[v]'hv).edges.map fun p => Φ.toMvPolyWire p.1 := by
              rw [List.map_map, List.map_map]; refine List.map_congr_left fun q hq => ?_
              have hqlt := hch_lt q hq
              have hq0 := hch0 q.1 (by simp [UArithCircuit.toGraph]; exact ⟨q.2, hq⟩)
              simp only [Function.comp_def, map_one, one_mul, uCircEvalWires_take ΓΦ hΓv hqlt]
              exact (ih q.1 hqlt (hqlt.trans hv)).1 hq0
            have h2 : ((Φ.nodes[v]'hv).edges.map fun p => MvPolynomial.C p.2 *
                ((Φ.nodes.take v).foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
                  []).getD p.1 0) =
                (Φ.nodes[v]'hv).edges.map fun p => MvPolynomial.C p.2 * Φ.toMvPolyWire p.1 :=
              List.map_congr_left fun q hq => by rw [uCircEvalWires_take Φ hv (hch_lt q hq)]
            rw [h1, h2, list_prod_C_mul_monomial (Φ.nodes[v]'hv).edges Φ.toMvPolyWire]
          · rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hks, _, hch1⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
            have hkv : (Φ.nodes[v]'hv).kind = .sum := by simpa [UArithCircuit.toGraph] using hks
            have hΓw := hΓwire v hv; simp only [hkv, hd2, and_self, ↓reduceIte] at hΓw
            have hΓk : (ΓΦ.nodes[v]'hΓv).kind = .sum := by
              simpa [ΓΦ, assignDepth2SumEdges, UArithCircuit.toGraph] using hkv
            obtain ⟨w1, w2, b1, b2, hwne, _, _, _, hedp, _, _⟩ := hdepth3_unpack p hp hp3
            have hpeq : w1 = u₁ ∧ w2 = u₂ ∧ b1 = β₁ ∧ b2 = β₂ := by
              rw [hed_p] at hedp; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hedp
              exact ⟨hedp.1.1.symm, hedp.2.1.symm, hedp.1.2.symm, hedp.2.2.symm⟩
            rcases hpeq with ⟨rfl, rfl, rfl, rfl⟩
            have hfind_p : ∀ hvu : v = w1 ∨ v = w2,
                (List.range Φ.nodes.length).find? (fun p' => decide (Φ.toGraph.nodeDepths.getD p' 0 = 3) &&
                  match Φ.nodes[p']? with
                  | some ndp => decide ((ndp.edges.getD 0 (0, 0)).1 = v ∨ (ndp.edges.getD 1 (0, 0)).1 = v)
                  | none => false) = some p := fun hvu => by
              refine list_find?_eq_some_of_unique _ _ p (List.mem_range.mpr hp) ?_ fun p' hp' hP' => ?_
              · simp only [hp3, decide_true, Bool.true_and, List.getElem?_eq_getElem hp, hed_p,
                  List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]
                rcases hvu with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
              · rw [List.mem_range] at hp'
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_eq_getElem hp'] at hP'
                obtain ⟨z1, z2, _, _, _, _, _, _, hed', _, _⟩ := hdepth3_unpack p' hp' hP'.1
                simp only [hed', List.getD_cons_zero, List.getD_cons_succ] at hP'
                have hv_in_p' : v ∈ (Φ.toGraph.nodes[p']'(by simpa [UArithCircuit.toGraph] using hp')).children := by
                  simp only [UArithCircuit.toGraph, List.getElem_map, hed']; rcases hP'.2 with rfl | rfl <;> simp
                have hv_in_p : v ∈ (Φ.toGraph.nodes[p]'(by simpa [UArithCircuit.toGraph] using hp)).children := by
                  simp only [UArithCircuit.toGraph, List.getElem_map, hed_p]; rcases hvu with rfl | rfl <;> simp
                exact list_count_sum_unique_parent Φ.toGraph.nodes _ _ (hsum_le1 v hvG) hv_in_p' hv_in_p
            have heval_scaled : ∀ (sc : F),
                (∀ j (hj : j < (Φ.nodes[v]'hv).edges.length),
                  d2EdgeWeight Φ v j = ((Φ.nodes[v]'hv).edges[j]'hj).2 *
                    ((Φ.nodes[((Φ.nodes[v]'hv).edges[j]'hj).1]'(by
                      have := hch_lt _ (List.getElem_mem hj); omega)).edges.map Prod.snd).prod * sc) →
                ΓΦ.toMvPolyWire v = MvPolynomial.C sc * Φ.toMvPolyWire v := fun sc hsc => by
              rw [uCircEvalWires_step_prefix ΓΦ v hΓv, uCircEvalStep_sum _ _ _ _ hΓk, hΓw,
                uCircEvalWires_step_prefix Φ v hv, uCircEvalStep_sum _ _ _ _ hkv]
              have hlen_eq : (((Φ.nodes[v]'hv).edges.map Prod.fst).mapIdx fun j u =>
                  (u, d2EdgeWeight Φ v j)).length = (Φ.nodes[v]'hv).edges.length := by simp
              have hlist : ((((Φ.nodes[v]'hv).edges.map Prod.fst).mapIdx fun j u =>
                  (u, d2EdgeWeight Φ v j)).map fun q => MvPolynomial.C q.2 *
                    ((ΓΦ.nodes.take v).foldl (fun vals nd =>
                      vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD q.1 0) =
                  ((Φ.nodes[v]'hv).edges.map fun q => MvPolynomial.C sc * (MvPolynomial.C q.2 *
                    ((Φ.nodes.take v).foldl (fun vals nd =>
                      vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD q.1 0)) := by
                apply List.ext_getElem <;> [simp; intro j hj1 hj2]
                simp only [List.length_map, List.length_mapIdx] at hj1 hj2
                have hqlt := hch_lt _ (List.getElem_mem hj2)
                simp only [List.getElem_map, List.getElem_mapIdx]
                rw [hsc j hj2, uCircEvalWires_take ΓΦ hΓv hqlt, uCircEvalWires_take Φ hv hqlt,
                  map_mul, map_mul, mul_assoc, mul_assoc, ← (ih _ hqlt (hqlt.trans hv)).2.1
                    (hch1 _ (by simp [UArithCircuit.toGraph]; exact ⟨_, List.getElem_mem hj2⟩))]
                ring
              rw [hlist]; clear hlist hΓw hΓk
              induction (Φ.nodes[v]'hv).edges with
              | nil => simp
              | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht, mul_add]
            constructor <;> intro heqv
            · refine heval_scaled _ fun j hj => ?_
              have hvu : v = w1 ∨ v = w2 := Or.inl heqv
              dsimp only [d2EdgeWeight]; rw [List.getElem?_eq_getElem hv, hfind_p hvu]; dsimp only
              rw [List.getElem?_eq_getElem hp]; dsimp only
              rw [hed_p, List.getD_cons_zero, List.getD_cons_succ, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hj, Option.getD_some,
                List.getElem?_eq_getElem (by have := hch_lt _ (List.getElem_mem hj); omega)]
              dsimp only; simp [← heqv, mul_assoc]
            · refine heval_scaled b2 fun j hj => ?_
              have hvu : v = w1 ∨ v = w2 := Or.inr heqv
              dsimp only [d2EdgeWeight]; rw [List.getElem?_eq_getElem hv, hfind_p hvu]; dsimp only
              rw [List.getElem?_eq_getElem hp]; dsimp only
              rw [hed_p, List.getD_cons_zero, List.getD_cons_succ, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hj, Option.getD_some,
                List.getElem?_eq_getElem (by have := hch_lt _ (List.getElem_mem hj); omega)]
              dsimp only; have hne1 : w1 ≠ v := heqv ▸ hwne; simp [hne1]
          · obtain ⟨u1, u2, b1, b2, _, h1lt, h2lt, hpk, hed, hd2_1, hd2_2⟩ := hdepth3_unpack v hv hd3
            have hΓw := hΓwire v hv; simp only [hpk, reduceCtorEq, false_and, ↓reduceIte] at hΓw
            have hΓk : (ΓΦ.nodes[v]'hΓv).kind = .prod := by
              simpa [ΓΦ, assignDepth2SumEdges, UArithCircuit.toGraph] using hpk
            have h1 := (ih u1 h1lt (h1lt.trans hv)).2.2.1 hd2_1 v hv hd3 u1 u2 b1 b2 hed |>.1 rfl
            have h2 := (ih u2 h2lt (h2lt.trans hv)).2.2.1 hd2_2 v hv hd3 u1 u2 b1 b2 hed |>.2 rfl
            rw [uCircEvalWires_step_prefix ΓΦ v hΓv, uCircEvalStep_prod _ _ _ _ hΓk, hΓw,
              uCircEvalWires_step_prefix Φ v hv, uCircEvalStep_prod _ _ _ _ hpk, hed]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one, one_mul,
              uCircEvalWires_take ΓΦ hΓv h1lt, uCircEvalWires_take ΓΦ hΓv h2lt,
              uCircEvalWires_take Φ hv h1lt, uCircEvalWires_take Φ hv h2lt, h1, h2]
            simp only [map_mul]; ring
          · rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvo, hks, _, hch3⟩ <;> try omega
            have hkv : (Φ.nodes[v]'hv).kind = .sum := by simpa [UArithCircuit.toGraph] using hks
            have hΓw := hΓwire v hv
            have hnot2 : ¬ ((Φ.nodes[v]'hv).kind = .sum ∧ Φ.toGraph.nodeDepths.getD v 0 = 2) := by omega
            simp only [hnot2, ↓reduceIte] at hΓw
            have hΓk : (ΓΦ.nodes[v]'hΓv).kind = .sum := by
              simpa [ΓΦ, assignDepth2SumEdges, UArithCircuit.toGraph] using hkv
            have hndup := sumOutCount_children_nodup Φ.toGraph hcnt hin4.1 hvG
            rw [uCircEvalWires_step_prefix ΓΦ v hΓv, uCircEvalStep_sum _ _ _ _ hΓk, hΓw,
              uCircEvalWires_step_prefix Φ v hv, uCircEvalStep_sum _ _ _ _ hkv, List.map_map, List.map_map]
            congr 1; refine List.map_congr_left fun p hp => ?_
            have hplt := hch_lt p hp
            have hp3 := hch3 p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩)
            simp only [Function.comp_def, map_one, one_mul, uCircEvalWires_take ΓΦ hΓv hplt,
              uCircEvalWires_take Φ hv hplt, (ih p.1 hplt (hplt.trans hv)).2.2.2.1 hp3]
            have hgam : (match Φ.nodes[Φ.outputs 0]? with
                | some ndo => ((ndo.edges.filter fun q => decide (q.1 = p.1)).map Prod.snd).sum | none => 0) = p.2 := by
              have hvo' : v = Φ.outputs 0 := hvo
              rw [← hvo', List.getElem?_eq_getElem hv]
              exact filter_snd_sum_of_nodup (Φ.nodes[v]'hv).edges (by simpa [UArithCircuit.toGraph] using hndup) p hp
            rw [hgam]
    have ho_lt : Φ.outputs 0 < Φ.nodes.length := by
      simpa [UArithCircuit.toGraph] using decide_eq_true_eq.mp ((List.all_eq_true.mp hWF.2) 0 (List.mem_finRange 0))
    have ho_ev := (hwire (Φ.outputs 0) ho_lt).2.2.2.2 hin4.2.2.2.2.2.2.1
    refine ⟨fun k => gD2WeightsGo Φ.toGraph (d2EdgeWeight Φ) 0 k.val Φ.toGraph.nodes, ?_⟩
    rw [gammaDepth4_evalAt hn r Φ.toGraph]
    have hcong : assignDepth2SumEdges Φ.toGraph (fun idx =>
        if h : idx < depth2SumEdges Φ.toGraph then
          gD2WeightsGo Φ.toGraph (d2EdgeWeight Φ) 0 idx Φ.toGraph.nodes else 0) = ΓΦ :=
      assignDepth2SumEdges_congr_lt _ _ _ fun k hk => by dsimp only [yFn]; simp [hk]
    rw [hcong]; change coeffIsoSingle hn r (ΓΦ.toMvPolyWire (Φ.outputs 0)) = _
    rw [ho_ev]; rfl

private noncomputable def gammaD4PhiZ {n : ℕ} (G : UArithGraph n 1) :
    UArithCircuit (MvPolynomial (Fin (depth2SumEdges G)) ℤ) n 1 :=
  assignDepth2SumEdges G fun idx => if h : idx < depth2SumEdges G then MvPolynomial.X ⟨idx, h⟩ else 0

private theorem gammaDepth4_normalDepth4_wire {n r : ℕ} (G : UArithGraph n 1)
    (hin4 : InNormalDepth4Form G r) :
    ∀ (v : ℕ) (hv : v < G.nodes.length),
      let dv := G.nodeDepths.getD v 0
      (dv ≤ 1 → ∃ m₀ : Fin n →₀ ℕ, (gammaD4PhiZ G).toMvPolyWire v = MvPolynomial.monomial m₀ 1) ∧
      (dv = 2 →
        (∀ mz my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my = 0 ∨
          (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my = 1) ∧
        (∀ mz my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my ≠ 0 →
          (∑ a : Fin (depth2SumEdges G), my a) = 1 ∧
          ∀ a ∈ my.support, depth2SumEdgeOffset G v ≤ a.val ∧ a.val < depth2SumEdgeOffset G (v + 1)) ∧
        (∀ mz₁ mz₂ my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz₁).coeff my ≠ 0 →
          (((gammaD4PhiZ G).toMvPolyWire v).coeff mz₂).coeff my ≠ 0 → mz₁ = mz₂)) ∧
      (dv = 3 →
        (∀ mz my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my = 0 ∨
          (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my = 1) ∧
        (∀ mz my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my ≠ 0 →
          (∑ a : Fin (depth2SumEdges G), my a) = 2 ∧
          ∀ u ∈ (G.nodes[v]'hv).children,
            ∃ a ∈ my.support, depth2SumEdgeOffset G u ≤ a.val ∧ a.val < depth2SumEdgeOffset G (u + 1))) ∧
      (dv = 4 → ∀ mz my,
        ((((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my = 0 ∨
          (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my = 1) ∧
        ((((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my ≠ 0 → (∑ a : Fin (depth2SumEdges G), my a) = 2)) := by
  have hWF := hin4.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF
  have hΦlen : (gammaD4PhiZ G).nodes.length = G.nodes.length := by
    simp [gammaD4PhiZ, assignDepth2SumEdges]
  have hlayer := hin4.2.2.2.2.2.2.2
  have hcnt := hin4.2.2.2.2.2.1
  have hsum_le1 : ∀ v < G.nodes.length, (G.nodes.map fun nd => nd.children.count v).sum ≤ 1 :=
    fun v hv => by have := hcnt v hv; dsimp only [UArithGraph.sumOutCount] at this; omega
  have hnode_eq : ∀ (v : ℕ) (hv : v < G.nodes.length) (hΦv : v < (gammaD4PhiZ G).nodes.length),
      (gammaD4PhiZ G).nodes[v]'hΦv =
        { kind := (G.nodes[v]'hv).kind
          edges := if (G.nodes[v]'hv).kind = .sum ∧ G.nodeDepths.getD v 0 = 2 then
              (G.nodes[v]'hv).children.mapIdx fun j u =>
                (u, if h : depth2SumEdgeOffset G v + j < depth2SumEdges G then
                  MvPolynomial.X ⟨depth2SumEdgeOffset G v + j, h⟩ else 0)
            else (G.nodes[v]'hv).children.map fun u => (u, (1 : MvPolynomial (Fin (depth2SumEdges G)) ℤ)) } :=
    fun v hv hΦv => by simp only [gammaD4PhiZ, assignDepth2SumEdges, List.getElem_mapIdx]
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      have hl := hlayer v hv (G.nodes[v]'hv) (List.getElem?_eq_getElem hv)
      have hloc := uGraphNodesValidFrom_take_elem G.nodes 0 v hWF.1 hv
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hΦv : v < (gammaD4PhiZ G).nodes.length := by omega
      refine ⟨fun hd1 => ?_, fun hd2 => ?_, fun hd3 => ?_, fun hd4 => ?_⟩
      · rcases hl with ⟨_, i, hki⟩ | ⟨_, hkp, _, _, hch0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
        · rw [uCircEvalWires_step_prefix (gammaD4PhiZ G) v hΦv, hnode_eq v hv hΦv]
          simp only [UCircNode.evalStep, hki]
          exact ⟨Finsupp.single i 1, by
            rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin (depth2SumEdges G)) ℤ)),
              MvPolynomial.X_pow_eq_monomial]⟩
        · rw [uCircEvalWires_step_prefix (gammaD4PhiZ G) v hΦv, hnode_eq v hv hΦv]
          simp only [hkp, reduceCtorEq, false_and, ↓reduceIte]
          rw [uCircEvalStep_prod _ _ _ _ rfl, List.map_map]
          have hgen : ∀ us : List ℕ, (∀ u ∈ us, u < v ∧ G.nodeDepths.getD u 0 = 0) →
              ∃ m₀ : Fin n →₀ ℕ, (us.map fun u => (MvPolynomial.C (1 : MvPolynomial (Fin (depth2SumEdges G)) ℤ) *
                (((gammaD4PhiZ G).nodes.take v).foldl (fun vals nd =>
                  vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0)).prod =
                MvPolynomial.monomial m₀ 1 := by
            intro us; induction us with
            | nil => intro _; exact ⟨0, by simp [MvPolynomial.monomial_zero']⟩
            | cons u us ihu =>
                intro hus
                obtain ⟨m1, hm1⟩ :=
                  (ih u (hus u List.mem_cons_self).1 ((hus u List.mem_cons_self).1.trans hv)).1 (by
                    have := (hus u List.mem_cons_self).2; omega)
                obtain ⟨m2, hm2⟩ := ihu fun w hw => hus w (List.mem_cons_of_mem u hw)
                refine ⟨m1 + m2, ?_⟩
                rw [List.map_cons, List.prod_cons, hm2]
                simp only [map_one, one_mul, uCircEvalWires_take (gammaD4PhiZ G) hΦv (hus u List.mem_cons_self).1,
                  hm1, MvPolynomial.monomial_mul_monomial, mul_one]
          exact hgen (G.nodes[v]'hv).children fun u hu => ⟨hloc.2 u hu, hch0 u hu⟩
      · rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hks, _, hch1⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
        have hex : ∀ j : Fin (G.nodes[v]'hv).children.length, ∃ m0,
            (gammaD4PhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val]) = MvPolynomial.monomial m0 1 := fun j =>
          (ih _ (hloc.2 _ (List.getElem_mem j.isLt)) ((hloc.2 _ (List.getElem_mem j.isLt)).trans hv)).1
            (by rw [hch1 _ (List.getElem_mem j.isLt)])
        let f : Fin (G.nodes[v]'hv).children.length → Fin n →₀ ℕ := fun j => Classical.choose (hex j)
        have hf : ∀ j, (gammaD4PhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val]) =
            MvPolynomial.monomial (f j) 1 := fun j => Classical.choose_spec (hex j)
        have hval_sum : ∀ mz my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my =
            ∑ j : Fin (G.nodes[v]'hv).children.length,
              if mz = f j ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j.val,
                depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ 1 then (1 : ℤ) else 0 := by
          intro mz my
          rw [uCircEvalWires_step_prefix (gammaD4PhiZ G) v hΦv, hnode_eq v hv hΦv]
          simp only [hks, hd2, and_self, ↓reduceIte]
          rw [uCircEvalStep_sum _ _ _ _ (by simp)]
          have hlst : (((G.nodes[v]'hv).children.mapIdx fun j u =>
              (u, if h : depth2SumEdgeOffset G v + j < depth2SumEdges G then
                MvPolynomial.X ⟨depth2SumEdgeOffset G v + j, h⟩ else 0)).map fun p =>
                MvPolynomial.C p.2 * (((gammaD4PhiZ G).nodes.take v).foldl
                  (fun vals (nd : UCircNode (MvPolynomial (Fin (depth2SumEdges G)) ℤ) n) =>
                    vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD p.1 0) =
              (List.finRange (G.nodes[v]'hv).children.length).map fun j : Fin (G.nodes[v]'hv).children.length =>
                MvPolynomial.C (MvPolynomial.X ⟨depth2SumEdgeOffset G v + j.val,
                  depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ : MvPolynomial (Fin (depth2SumEdges G)) ℤ) *
                  MvPolynomial.monomial (f j) 1 := by
            apply List.ext_getElem <;> [simp; intro j hj1 _]
            simp only [List.length_map, List.length_mapIdx] at hj1
            simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_finRange, Fin.val_cast]
            simp only [depth2SumEdgeOffset_add_lt G hv hks hd2 hj1, ↓reduceDIte]
            rw [uCircEvalWires_take (gammaD4PhiZ G) hΦv (hloc.2 _ (List.getElem_mem hj1)), hf ⟨j, hj1⟩]
          rw [hlst]; clear hlst
          have hfold_sum : ∀ ls : List (Fin (G.nodes[v]'hv).children.length),
              (((ls.map fun (j : Fin (G.nodes[v]'hv).children.length) =>
                  MvPolynomial.C (MvPolynomial.X ⟨depth2SumEdgeOffset G v + j.val,
                    depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ : MvPolynomial (Fin (depth2SumEdges G)) ℤ) *
                    MvPolynomial.monomial (f j) 1).sum.coeff mz).coeff my) =
                (ls.map fun (j : Fin (G.nodes[v]'hv).children.length) =>
                  if mz = f j ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j.val,
                    depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ 1 then (1 : ℤ) else 0).sum := by
            intro ls; induction ls with
            | nil => simp
            | cons j js ihj =>
                simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihj,
                  MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
                congr 1; by_cases hmf : f j = mz
                · subst hmf; simp only [ite_true, mul_one]
                  rw [← pow_one (MvPolynomial.X _ : MvPolynomial (Fin (depth2SumEdges G)) ℤ),
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
                  by_cases hy : my = Finsupp.single ⟨depth2SumEdgeOffset G v + j.val,
                    depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ 1
                  · simp [hy]
                  · simp [hy, Ne.symm hy]
                · have hne : mz ≠ f j := Ne.symm hmf
                  simp [hmf, hne]
          rw [hfold_sum, list_sum_finRange_eq]
        refine ⟨fun mz my => ?_, fun mz my hnz => ?_, fun mz₁ mz₂ my h1 h2 => ?_⟩
        · rw [hval_sum]
          by_cases hex' : ∃ j₀ : Fin (G.nodes[v]'hv).children.length,
              mz = f j₀ ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j₀.val,
                depth2SumEdgeOffset_add_lt G hv hks hd2 j₀.isLt⟩ 1
          · obtain ⟨j₀, hm0, hy0⟩ := hex'
            rw [Finset.sum_eq_single j₀]
            · right; simp [hm0, hy0]
            · intro j _ hne
              have hno : ¬ (mz = f j ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j.val,
                  depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ 1) := by
                rintro ⟨_, hy⟩
                have hfe := Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0) |>.mp (hy0.symm.trans hy)
                exact hne (Fin.ext (by have := congrArg Fin.val hfe; dsimp at this; omega))
              simp only [hno, ↓reduceIte]
            · intro hn0; exact absurd (Finset.mem_univ j₀) hn0
          · left; push Not at hex'
            refine Finset.sum_eq_zero fun j _ => ?_
            have hno : ¬ (mz = f j ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j.val,
                depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ 1) := fun h => hex' j h.1 h.2
            simp only [hno, ↓reduceIte]
        · rw [hval_sum] at hnz
          have hex' : ∃ j₀ : Fin (G.nodes[v]'hv).children.length,
              mz = f j₀ ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j₀.val,
                depth2SumEdgeOffset_add_lt G hv hks hd2 j₀.isLt⟩ 1 := by
            by_contra hno; push Not at hno; apply hnz
            exact Finset.sum_eq_zero fun j _ => by
              simp only [show ¬ (mz = f j ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j.val,
                depth2SumEdgeOffset_add_lt G hv hks hd2 j.isLt⟩ 1) from fun h => hno j h.1 h.2, ↓reduceIte]
          obtain ⟨j₀, _, rfl⟩ := hex'; refine ⟨by simp, fun a ha => ?_⟩
          rw [Finsupp.mem_support_iff, Finsupp.single_apply] at ha
          have ha_eq : a = ⟨depth2SumEdgeOffset G v + j₀.val, depth2SumEdgeOffset_add_lt G hv hks hd2 j₀.isLt⟩ := by
            by_contra hne; split_ifs at ha with h <;> [exact hne h.symm; exact ha rfl]
          rw [ha_eq]; dsimp only
          have hsucc := depth2SumEdgeOffset_succ G hv; simp only [hks, hd2, and_self, ↓reduceIte] at hsucc
          exact ⟨le_self_add, by omega⟩
        · rw [hval_sum] at h1 h2
          have hex1 : ∃ j₁, mz₁ = f j₁ ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j₁.val,
              depth2SumEdgeOffset_add_lt G hv hks hd2 j₁.isLt⟩ 1 := by
            by_contra hn; push Not at hn; exact h1 (Finset.sum_eq_zero fun j _ => by
              simp only [show ¬ (mz₁ = f j ∧ my = _) from fun h => hn j h.1 h.2, ↓reduceIte])
          have hex2 : ∃ j₂, mz₂ = f j₂ ∧ my = Finsupp.single ⟨depth2SumEdgeOffset G v + j₂.val,
              depth2SumEdgeOffset_add_lt G hv hks hd2 j₂.isLt⟩ 1 := by
            by_contra hn; push Not at hn; exact h2 (Finset.sum_eq_zero fun j _ => by
              simp only [show ¬ (mz₂ = f j ∧ my = _) from fun h => hn j h.1 h.2, ↓reduceIte])
          obtain ⟨j₁, rfl, hy1⟩ := hex1; obtain ⟨j₂, rfl, hy2⟩ := hex2
          have hfe := Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0) |>.mp (hy1.symm.trans hy2)
          exact congrArg f (Fin.ext (by have := congrArg Fin.val hfe; dsimp at this; omega))
      · rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkp, hlen, hch2⟩ | ⟨h, _⟩ <;> try omega
        cases hc : (G.nodes[v]'hv).children with
        | nil => simp [hc] at hlen
        | cons u₁ r1 =>
          cases r1 with
          | nil => simp [hc] at hlen
          | cons u₂ r2 =>
            cases r2 with
            | cons _ _ => simp [hc] at hlen
            | nil =>
              have hu1_lt : u₁ < v := hloc.2 u₁ (by simp [hc])
              have hu2_lt : u₂ < v := hloc.2 u₂ (by simp [hc])
              have hndup := sumOutCount_children_nodup G hcnt hin4.1 hv
              have hu_ne : u₁ ≠ u₂ := by simpa [hc] using hndup
              have ih1 := (ih u₁ hu1_lt (hu1_lt.trans hv)).2.1 (hch2 u₁ (by simp [hc]))
              have ih2 := (ih u₂ hu2_lt (hu2_lt.trans hv)).2.1 (hch2 u₂ (by simp [hc]))
              have heval_p : ∀ mz my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my =
                  ∑ m ∈ Finset.antidiagonal mz, ∑ q ∈ Finset.antidiagonal my,
                    (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m.1).coeff q.1 *
                      (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m.2).coeff q.2 := fun mz my => by
                rw [uCircEvalWires_step_prefix (gammaD4PhiZ G) v hΦv, hnode_eq v hv hΦv]
                simp only [hkp, reduceCtorEq, false_and, ↓reduceIte]
                rw [uCircEvalStep_prod _ _ _ _ rfl, hc]
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one,
                  one_mul, uCircEvalWires_take (gammaD4PhiZ G) hΦv hu1_lt,
                  uCircEvalWires_take (gammaD4PhiZ G) hΦv hu2_lt]
                rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
                exact Finset.sum_congr rfl fun m _ => MvPolynomial.coeff_mul _ _ _
              have hdisj_int : ∀ a, depth2SumEdgeOffset G u₁ ≤ a ∧ a < depth2SumEdgeOffset G (u₁ + 1) →
                  ¬ (depth2SumEdgeOffset G u₂ ≤ a ∧ a < depth2SumEdgeOffset G (u₂ + 1)) := fun a h1 h2 => by
                rcases Nat.lt_or_gt_of_ne hu_ne with hlt | hgt
                · have := depth2SumEdgeOffset_mono G (by omega : u₁ + 1 ≤ u₂); omega
                · have := depth2SumEdgeOffset_mono G (by omega : u₂ + 1 ≤ u₁); omega
              have hq_single : ∀ (q : Fin (depth2SumEdges G) →₀ ℕ) (a : Fin (depth2SumEdges G)),
                  (∑ b : Fin (depth2SumEdges G), q b) = 1 → a ∈ q.support → q = Finsupp.single a 1 := by
                intro q a hqs haq; ext b
                have ha_pos : 1 ≤ q a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp haq)
                have hle_a : q a ≤ ∑ x : Fin (depth2SumEdges G), q x :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
                by_cases hba : a = b
                · subst hba; simp only [Finsupp.single_eq_same]; omega
                · have hadd := Finset.add_le_sum (f := fun x : Fin (depth2SumEdges G) => q x)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a) (Finset.mem_univ b) hba
                  simp [hba]; omega
              have huniq : ∀ mz my (m₁ m₂ : Fin n →₀ ℕ) (q₁ q₂ : Fin (depth2SumEdges G) →₀ ℕ)
                  (m₁' m₂' : Fin n →₀ ℕ) (q₁' q₂' : Fin (depth2SumEdges G) →₀ ℕ),
                  m₁ + m₂ = mz → q₁ + q₂ = my → m₁' + m₂' = mz → q₁' + q₂' = my →
                  (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m₁).coeff q₁ ≠ 0 →
                  (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m₂).coeff q₂ ≠ 0 →
                  (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m₁').coeff q₁' ≠ 0 →
                  (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m₂').coeff q₂' ≠ 0 →
                  m₁ = m₁' ∧ q₁ = q₁' := by
                intro mz my m1 m2 q1 q2 m1' m2' q1' q2' _ hq _ hq' hne1 _ hne1' hne2'
                obtain ⟨hq1d, hq1s⟩ := ih1.2.1 m1 q1 hne1
                obtain ⟨hq1'd, hq1's⟩ := ih1.2.1 m1' q1' hne1'
                obtain ⟨_, hq2's⟩ := ih2.2.1 m2' q2' hne2'
                obtain ⟨a1, ha1⟩ := (Finsupp.support_nonempty_iff (f := q1)).mpr fun h => by
                  rw [h] at hq1d; simp at hq1d
                have ha1_my : a1 ∈ my.support := by
                  rw [← hq, Finsupp.mem_support_iff, Finsupp.add_apply]
                  have := Finsupp.mem_support_iff.mp ha1; omega
                have ha1_q' : a1 ∈ q1'.support ∨ a1 ∈ q2'.support := by
                  rw [← hq', Finsupp.mem_support_iff, Finsupp.add_apply] at ha1_my
                  by_cases h : q1' a1 ≠ 0 <;> [exact Or.inl (Finsupp.mem_support_iff.mpr h);
                    exact Or.inr (Finsupp.mem_support_iff.mpr (by omega))]
                rcases ha1_q' with ha1_1' | ha1_2'
                · have hqeq : q1 = q1' := (hq_single q1 a1 hq1d ha1).trans (hq_single q1' a1 hq1'd ha1_1').symm
                  exact ⟨ih1.2.2 m1 m1' q1 hne1 (hqeq ▸ hne1'), hqeq⟩
                · exact absurd (hq2's a1 ha1_2') (hdisj_int a1.val (hq1s a1 ha1))
              have hterm01 : ∀ (m : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) (q : (Fin (depth2SumEdges G) →₀ ℕ) ×
                  (Fin (depth2SumEdges G) →₀ ℕ)),
                  (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m.1).coeff q.1 *
                    (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m.2).coeff q.2 = 0 ∨
                  (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m.1).coeff q.1 *
                    (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m.2).coeff q.2 = 1 := fun m q => by
                rcases ih1.1 m.1 q.1 with h1 | h1 <;> rcases ih2.1 m.2 q.2 with h2 | h2 <;> simp [h1, h2]
              refine ⟨fun mz my => ?_, fun mz my hnz => ?_⟩
              · rw [heval_p mz my]
                by_cases hex : ∃ m ∈ Finset.antidiagonal mz, ∃ q ∈ Finset.antidiagonal my,
                    (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m.1).coeff q.1 *
                      (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m.2).coeff q.2 ≠ 0
                · obtain ⟨m0, hm0, q0, hq0, hnz0⟩ := hex
                  have hm0' : m0.1 + m0.2 = mz := Finset.mem_antidiagonal.mp hm0
                  have hq0' : q0.1 + q0.2 = my := Finset.mem_antidiagonal.mp hq0
                  have hn1 : (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m0.1).coeff q0.1 ≠ 0 :=
                    fun h => hnz0 (by simp [h])
                  have hn2 : (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m0.2).coeff q0.2 ≠ 0 :=
                    fun h => hnz0 (by simp [h])
                  rw [Finset.sum_eq_single m0]
                  · rw [Finset.sum_eq_single q0]
                    · right; exact (hterm01 m0 q0).resolve_left hnz0
                    · intro q hq hne; by_contra hnzq
                      have hne1q : (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m0.1).coeff q.1 ≠ 0 :=
                        fun h => hnzq (by simp [h])
                      have hne2q : (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m0.2).coeff q.2 ≠ 0 :=
                        fun h => hnzq (by simp [h])
                      have hq_1 := (huniq mz my m0.1 m0.2 q0.1 q0.2 m0.1 m0.2 q.1 q.2
                        hm0' hq0' hm0' (Finset.mem_antidiagonal.mp hq) hn1 hn2 hne1q hne2q).2
                      have hq_2 : q0.2 = q.2 :=
                        add_left_cancel (a := q0.1) (by rw [hq0', hq_1, Finset.mem_antidiagonal.mp hq])
                      exact hne (Prod.ext hq_1 hq_2).symm
                    · intro hno; exact absurd hq0 hno
                  · intro m hm hne; refine Finset.sum_eq_zero fun q hq => ?_; by_contra hnzmq
                    have hne1m : (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m.1).coeff q.1 ≠ 0 :=
                      fun h => hnzmq (by simp [h])
                    have hne2m : (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m.2).coeff q.2 ≠ 0 :=
                      fun h => hnzmq (by simp [h])
                    have hm_1 := (huniq mz my m0.1 m0.2 q0.1 q0.2 m.1 m.2 q.1 q.2
                      hm0' hq0' (Finset.mem_antidiagonal.mp hm) (Finset.mem_antidiagonal.mp hq) hn1 hn2 hne1m hne2m).1
                    have hm_2 : m0.2 = m.2 :=
                      add_left_cancel (a := m0.1) (by rw [hm0', hm_1, Finset.mem_antidiagonal.mp hm])
                    exact hne (Prod.ext hm_1 hm_2).symm
                  · intro hno; exact absurd hm0 hno
                · left; push Not at hex
                  exact Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun q hq => hex m hm q hq
              · rw [heval_p mz my] at hnz
                have hex : ∃ m ∈ Finset.antidiagonal mz, ∃ q ∈ Finset.antidiagonal my,
                    (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m.1).coeff q.1 *
                      (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m.2).coeff q.2 ≠ 0 := by
                  by_contra hno; push Not at hno
                  exact hnz (Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun q hq => hno m hm q hq)
                obtain ⟨m0, _, q0, hq0, hnz0⟩ := hex
                have hn1 : (((gammaD4PhiZ G).toMvPolyWire u₁).coeff m0.1).coeff q0.1 ≠ 0 :=
                  fun h => hnz0 (by simp [h])
                have hn2 : (((gammaD4PhiZ G).toMvPolyWire u₂).coeff m0.2).coeff q0.2 ≠ 0 :=
                  fun h => hnz0 (by simp [h])
                obtain ⟨hq1d, hq1s⟩ := ih1.2.1 m0.1 q0.1 hn1
                obtain ⟨hq2d, hq2s⟩ := ih2.2.1 m0.2 q0.2 hn2
                have hq0' : q0.1 + q0.2 = my := Finset.mem_antidiagonal.mp hq0
                refine ⟨by rw [← hq0']; simp [Finset.sum_add_distrib, hq1d, hq2d], fun u hu => ?_⟩
                rcases (by simpa using hu : u = u₁ ∨ u = u₂) with rfl | rfl
                · obtain ⟨a, ha⟩ := (Finsupp.support_nonempty_iff (f := q0.1)).mpr fun h => by
                    rw [h] at hq1d; simp at hq1d
                  refine ⟨a, ?_, hq1s a ha⟩
                  rw [← hq0', Finsupp.mem_support_iff, Finsupp.add_apply]
                  have := Finsupp.mem_support_iff.mp ha; omega
                · obtain ⟨a, ha⟩ := (Finsupp.support_nonempty_iff (f := q0.2)).mpr fun h => by
                    rw [h] at hq2d; simp at hq2d
                  refine ⟨a, ?_, hq2s a ha⟩
                  rw [← hq0', Finsupp.mem_support_iff, Finsupp.add_apply]
                  have := Finsupp.mem_support_iff.mp ha; omega
      · rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hks, _, hch3⟩ <;> try omega
        have heval_out : ∀ mz my, (((gammaD4PhiZ G).toMvPolyWire v).coeff mz).coeff my =
            ((G.nodes[v]'hv).children.map fun u => (((gammaD4PhiZ G).toMvPolyWire u).coeff mz).coeff my).sum := by
          intro mz my
          have hnot2 : ¬ ((G.nodes[v]'hv).kind = .sum ∧ G.nodeDepths.getD v 0 = 2) := by omega
          rw [uCircEvalWires_step_prefix (gammaD4PhiZ G) v hΦv, hnode_eq v hv hΦv]
          simp only [hnot2, ↓reduceIte]
          rw [uCircEvalStep_sum _ _ _ _ hks, List.map_map, list_sum_coeff, list_sum_coeff,
            List.map_map, List.map_map]
          congr 1; refine List.map_congr_left fun u hu => ?_
          simp only [Function.comp_def, map_one, one_mul, uCircEvalWires_take (gammaD4PhiZ G) hΦv (hloc.2 u hu)]
        have hndup := sumOutCount_children_nodup G hcnt hin4.1 hv
        have hdisj_u : ∀ u₁ ∈ (G.nodes[v]'hv).children, ∀ u₂ ∈ (G.nodes[v]'hv).children, u₁ ≠ u₂ → ∀ mz my,
            (((gammaD4PhiZ G).toMvPolyWire u₁).coeff mz).coeff my ≠ 0 →
            (((gammaD4PhiZ G).toMvPolyWire u₂).coeff mz).coeff my = 0 := by
          intro u₁ hu1 u₂ hu2 hne mz my hn1; by_contra hn2
          have hu1_lt := hloc.2 u₁ hu1; have hu2_lt := hloc.2 u₂ hu2
          have ih1 := (ih u₁ hu1_lt (hu1_lt.trans hv)).2.2.1 (hch3 u₁ hu1)
          have ih2 := (ih u₂ hu2_lt (hu2_lt.trans hv)).2.2.1 (hch3 u₂ hu2)
          obtain ⟨hmy2, ha2⟩ := ih2.2 mz my hn2
          obtain ⟨_, ha1⟩ := ih1.2 mz my hn1
          have hl2 := hlayer u₂ (hu2_lt.trans hv) (G.nodes[u₂]'(hu2_lt.trans hv))
            (List.getElem?_eq_getElem (hu2_lt.trans hv))
          have hd3_2 := hch3 u₂ hu2
          rcases hl2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hlen2, _⟩ | ⟨h, _⟩ <;> try omega
          cases hc2 : (G.nodes[u₂]'(hu2_lt.trans hv)).children with
          | nil => simp [hc2] at hlen2
          | cons w₁ r2 =>
            cases r2 with
            | nil => simp [hc2] at hlen2
            | cons w₂ r3 =>
              cases r3 with
              | cons _ _ => simp [hc2] at hlen2
              | nil =>
                have hw12 : w₁ ≠ w₂ := by
                  simpa [hc2] using sumOutCount_children_nodup G hcnt hin4.1 (hu2_lt.trans hv)
                have hl1 := hlayer u₁ (hu1_lt.trans hv) (G.nodes[u₁]'(hu1_lt.trans hv))
                  (List.getElem?_eq_getElem (hu1_lt.trans hv))
                have hd3_1 := hch3 u₁ hu1
                rcases hl1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hlen1, _⟩ | ⟨h, _⟩ <;> try omega
                cases hc1 : (G.nodes[u₁]'(hu1_lt.trans hv)).children with
                | nil => simp [hc1] at hlen1
                | cons z₁ _ =>
                    have hz1_mem : z₁ ∈ (G.nodes[u₁]'(hu1_lt.trans hv)).children := by simp [hc1]
                    obtain ⟨a1, ha1_s, ha1_i⟩ := ha1 z₁ hz1_mem
                    obtain ⟨a2, ha2_s, ha2_i⟩ := ha2 w₁ (by simp [hc2])
                    obtain ⟨a3, ha3_s, ha3_i⟩ := ha2 w₂ (by simp [hc2])
                    have hloc_u1 := uGraphNodesValidFrom_take_elem G.nodes 0 u₁ hWF.1 (hu1_lt.trans hv)
                    simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true,
                      decide_eq_true_eq] at hloc_u1
                    have hz1_lt : z₁ < G.nodes.length := (hloc_u1.2 z₁ hz1_mem).trans (hu1_lt.trans hv)
                    have hzw1 : z₁ ≠ w₁ := fun h => hne <| list_count_sum_unique_parent G.nodes
                      (hu1_lt.trans hv) (hu2_lt.trans hv) (hsum_le1 z₁ hz1_lt)
                      hz1_mem (by simp [hc2, h])
                    have hzw2 : z₁ ≠ w₂ := fun h => hne <| list_count_sum_unique_parent G.nodes
                      (hu1_lt.trans hv) (hu2_lt.trans hv) (hsum_le1 z₁ hz1_lt)
                      hz1_mem (by simp [hc2, h])
                    have hdisj_w : ∀ x y : ℕ, x ≠ y → ∀ a,
                        depth2SumEdgeOffset G x ≤ a ∧ a < depth2SumEdgeOffset G (x + 1) →
                        ¬ (depth2SumEdgeOffset G y ≤ a ∧ a < depth2SumEdgeOffset G (y + 1)) := by
                      intro x y hxy a hx hy
                      rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
                      · have := depth2SumEdgeOffset_mono G (by omega : x + 1 ≤ y); omega
                      · have := depth2SumEdgeOffset_mono G (by omega : y + 1 ≤ x); omega
                    have ha12 : a1 ≠ a2 := fun h => hdisj_w z₁ w₁ hzw1 a1.val ha1_i (h ▸ ha2_i)
                    have ha13 : a1 ≠ a3 := fun h => hdisj_w z₁ w₂ hzw2 a1.val ha1_i (h ▸ ha3_i)
                    have ha23 : a2 ≠ a3 := fun h => hdisj_w w₁ w₂ hw12 a2.val ha2_i (h ▸ ha3_i)
                    have hsub : {a1, a2, a3} ⊆ (Finset.univ : Finset (Fin (depth2SumEdges G))) := by simp
                    have hcard3 : ({a1, a2, a3} : Finset (Fin (depth2SumEdges G))).card = 3 := by
                      simp [Finset.card_insert_of_notMem, ha12, ha13, ha23]
                    have hsum_ge3 : 3 ≤ ∑ a ∈ ({a1, a2, a3} : Finset (Fin (depth2SumEdges G))), my a := by
                      have hge1 : ∀ a ∈ ({a1, a2, a3} : Finset (Fin (depth2SumEdges G))), 1 ≤ my a := fun a ha => by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                        rcases ha with rfl | rfl | rfl
                        · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha1_s)
                        · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha2_s)
                        · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha3_s)
                      simpa [hcard3] using
                        Finset.card_nsmul_le_sum ({a1, a2, a3} : Finset (Fin (depth2SumEdges G))) _ 1 hge1
                    have hsum_le : ∑ a ∈ ({a1, a2, a3} : Finset (Fin (depth2SumEdges G))), my a ≤
                        ∑ a : Fin (depth2SumEdges G), my a :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
                    omega
        intro mz my; rw [heval_out mz my]
        have hsum_single : ∀ xs : List ℕ, xs.Nodup → (∀ u ∈ xs, u < v ∧ G.nodeDepths.getD u 0 = 3) →
            (∀ u₁ u₂, u₁ ∈ xs → u₂ ∈ xs → u₁ ≠ u₂ →
              (((gammaD4PhiZ G).toMvPolyWire u₁).coeff mz).coeff my ≠ 0 →
              (((gammaD4PhiZ G).toMvPolyWire u₂).coeff mz).coeff my = 0) →
            ((xs.map fun u => (((gammaD4PhiZ G).toMvPolyWire u).coeff mz).coeff my).sum = 0 ∨
             (xs.map fun u => (((gammaD4PhiZ G).toMvPolyWire u).coeff mz).coeff my).sum = 1) ∧
            ((xs.map fun u => (((gammaD4PhiZ G).toMvPolyWire u).coeff mz).coeff my).sum ≠ 0 →
              (∑ a : Fin (depth2SumEdges G), my a) = 2) := by
          intro xs; induction xs with
          | nil => intro _ _ _; simp
          | cons u xs ihx =>
              intro hndu hus hd
              rcases List.nodup_cons.mp hndu with ⟨hun, hndu'⟩
              have ih1 := (ih u (hus u List.mem_cons_self).1 ((hus u List.mem_cons_self).1.trans hv)).2.2.1
                (hus u List.mem_cons_self).2
              have ihxs := ihx hndu' (fun w hw => hus w (List.mem_cons_of_mem u hw))
                fun u₁ u₂ h1 h2 => hd u₁ u₂ (List.mem_cons_of_mem u h1) (List.mem_cons_of_mem u h2)
              simp only [List.map_cons, List.sum_cons]
              by_cases hu0 : (((gammaD4PhiZ G).toMvPolyWire u).coeff mz).coeff my = 0
              · simpa [hu0] using ihxs
              · have hrest0 : (xs.map fun w => (((gammaD4PhiZ G).toMvPolyWire w).coeff mz).coeff my).sum = 0 :=
                  List.sum_eq_zero fun x hx => by
                    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
                    exact hd u w List.mem_cons_self (List.mem_cons_of_mem u hw) (fun h => hun (h ▸ hw)) hu0
                have hu1 : (((gammaD4PhiZ G).toMvPolyWire u).coeff mz).coeff my = 1 := (ih1.1 mz my).resolve_left hu0
                rw [hrest0, hu1, add_zero]; exact ⟨Or.inr rfl, fun _ => (ih1.2 mz my hu0).1⟩
        exact hsum_single (G.nodes[v]'hv).children hndup (fun u hu => ⟨hloc.2 u hu, hch3 u hu⟩)
          fun u₁ u₂ h1 h2 hne => hdisj_u u₁ h1 u₂ h2 hne mz my

/-- **Raz Proposition 5.2 (`gammaDepth4_normalDepth4_spec`):**
If `G : UArithGraph n 1` is in `InNormalDepth4Form G r`, then:
1. Every coordinate polynomial of `gammaDepth4 (F := F) hn r G` is homogeneous of degree `2`;
2. Over `ℤ`, every monomial coefficient of `gammaDepth4 (F := ℤ) hn r G` lies in `{0, 1}`. -/
theorem gammaDepth4_normalDepth4_spec {F : Type} [CommRing F] {n r : ℕ} (hn : 1 ≤ n)
    (G : UArithGraph n 1) (hin4 : InNormalDepth4Form G r) :
    (∀ k, (gammaDepth4 (F := F) hn r G k).IsHomogeneous 2) ∧
    (∀ k (my : Fin (depth2SumEdges G) →₀ ℕ),
      (gammaDepth4 (F := ℤ) hn r G k).coeff my = 0 ∨
      (gammaDepth4 (F := ℤ) hn r G k).coeff my = 1) := by
  have hWF := hin4.1
  simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_implies] at hWF
  have hz_out : ∀ k (my : Fin (depth2SumEdges G) →₀ ℕ),
      ((gammaDepth4 (F := ℤ) hn r G k).coeff my = 0 ∨ (gammaDepth4 (F := ℤ) hn r G k).coeff my = 1) ∧
      ((gammaDepth4 (F := ℤ) hn r G k).coeff my ≠ 0 → (∑ a : Fin (depth2SumEdges G), my a) = 2) := by
    intro k my
    have hcoeff : (gammaDepth4 (F := ℤ) hn r G k).coeff my =
        (((gammaD4PhiZ G).toMvPolyWire (G.outputs 0)).coeff (homogMonomAt hn r k)).coeff my := rfl
    rw [hcoeff]
    exact (gammaDepth4_normalDepth4_wire G hin4 (G.outputs 0) (hWF.2 0)).2.2.2
      hin4.2.2.2.2.2.2.1 (homogMonomAt hn r k) my
  refine ⟨fun k => ?_, fun k my => (hz_out k my).1⟩
  have hZ_hom : (gammaDepth4 (F := ℤ) hn r G k).IsHomogeneous 2 := fun my hne => by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [smul_eq_mul, Pi.one_apply, mul_one]; exact (hz_out k my).2 hne
  rw [gammaDepth4_eq_map_int hn r G k]; exact hZ_hom.map (Int.castRingHom F)

end Depth4Parametrization

section UnivDepth4GraphProp29And53

private theorem choose_add_mono_right (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Nat.choose (k + a) a ≤ Nat.choose (k + b) b := by
  rw [← Nat.choose_symm (Nat.le_add_left a k), Nat.add_sub_cancel,
    ← Nat.choose_symm (Nat.le_add_left b k), Nat.add_sub_cancel]
  exact Nat.choose_le_choose k (Nat.add_le_add_left hab k)

private theorem homogExps_length_le {n d r₀ : ℕ} (hn : 1 ≤ n) (hdr : d ≤ r₀) :
    (homogExps n d).length ≤ Nat.choose (n + r₀ - 1) r₀ := by
  rw [homogExps_length hn d, show n + d - 1 = (n - 1) + d by omega,
    show n + r₀ - 1 = (n - 1) + r₀ by omega]
  exact choose_add_mono_right (n - 1) hdr

private theorem homogExps_ne_nil {n d : ℕ} (hn : 1 ≤ n) : homogExps n d ≠ [] := by
  intro h
  have hlen := homogExps_length hn d
  rw [h, List.length_nil] at hlen
  have hpos : 1 ≤ Nat.choose (n + d - 1) d := Nat.choose_pos (by omega)
  omega

private theorem sum_homogExps_monomial {F : Type} [CommRing F] {n d : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial (Fin n) F) (hP : P.IsHomogeneous d) :
    ((homogExps n d).map fun f =>
      MvPolynomial.C (P.coeff (expToMonom f)) * MvPolynomial.monomial (expToMonom f) 1).sum = P := by
  have hlen : (homogExps n d).length = Nat.choose (n + d - 1) d := homogExps_length hn d
  let term : (Fin n → ℕ) → MvPolynomial (Fin n) F := fun f =>
    MvPolynomial.C (P.coeff (expToMonom f)) * MvPolynomial.monomial (expToMonom f) 1
  have hmap : (homogExps n d).map term = (List.finRange (Nat.choose (n + d - 1) d)).map
      fun k : Fin (Nat.choose (n + d - 1) d) =>
        MvPolynomial.C (coeffIsoSingle hn d P k) * MvPolynomial.monomial (homogMonomAt hn d k) 1 := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj _
      have hj' : j < Nat.choose (n + d - 1) d := by simpa [hlen] using hj
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, term, coeffIsoSingle,
        homogMonomAt, List.get_eq_getElem]
  rw [show (homogExps n d).map (fun f => MvPolynomial.C (P.coeff (expToMonom f)) *
      MvPolynomial.monomial (expToMonom f) 1) = (homogExps n d).map term from rfl,
    hmap, list_sum_finRange_eq]
  change polyFromCoeffs hn d (coeffIsoSingle hn d P) = P
  exact polyFromCoeffs_coeffIsoSingle hn hP

private def ud4ValidDegs (r : ℕ) : List ℕ :=
  ((List.range r).map (· + 1)).filter fun d =>
    decide (1 ≤ d ∧ d ≤ 2 * r / 3 ∧ 1 ≤ r - d ∧ r - d ≤ 2 * r / 3)

private theorem ud4ValidDegs_length_le (r : ℕ) : (ud4ValidDegs r).length ≤ r :=
  (List.length_filter_le _ _).trans (by simp)

private theorem ud4ValidDegs_nodup (r : ℕ) : (ud4ValidDegs r).Nodup :=
  (List.nodup_range.map fun _ _ h => Nat.succ_inj.mp h).filter _

private theorem mem_ud4ValidDegs_iff {r d : ℕ} :
    d ∈ ud4ValidDegs r ↔ 1 ≤ d ∧ d ≤ 2 * r / 3 ∧ 1 ≤ r - d ∧ r - d ≤ 2 * r / 3 := by
  simp only [ud4ValidDegs, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨d - 1, by omega, by omega⟩, h⟩

private theorem ud4ValidDegs_ne_nil {r : ℕ} (hr : 3 ≤ r) : ud4ValidDegs r ≠ [] :=
  List.ne_nil_of_mem (mem_ud4ValidDegs_iff (d := r / 2).mpr ⟨by omega, by omega, by omega, by omega⟩)

private def ud4VarExps (n : ℕ) (f : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (f i) i

private theorem ud4VarExps_len (n : ℕ) (f : Fin n → ℕ) :
    (ud4VarExps n f).length = ∑ i : Fin n, f i := by
  simp only [ud4VarExps, List.length_flatMap, List.length_replicate]; exact list_sum_finRange_eq n f

private theorem ud4VarExps_prod {R : Type} [CommRing R] {n : ℕ} (f : Fin n → ℕ) :
    ((ud4VarExps n f).map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R)).prod =
      MvPolynomial.monomial (expToMonom f) 1 := by
  have hrep : ∀ xs : List (Fin n),
      ((xs.flatMap fun i => List.replicate (f i) i).map fun i =>
        (MvPolynomial.X i : MvPolynomial (Fin n) R)).prod =
        (xs.map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ f i).prod := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hprod : ∀ (m : ℕ) (g : Fin m → MvPolynomial (Fin n) R),
      ((List.finRange m).map g).prod = ∏ i : Fin m, g i := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro g
        simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
          List.prod_cons, Fin.prod_univ_succ]
        exact congrArg (g 0 * ·) (ih _)
  have hmono : ∀ s : Finset (Fin n),
      (∏ i ∈ s, MvPolynomial.monomial (Finsupp.single i (f i)) (1 : R)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (f i)) 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial]
  rw [ud4VarExps, hrep, hprod]
  have hp : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ f i) =
      ∏ i : Fin n, MvPolynomial.monomial (Finsupp.single i (f i)) (1 : R) :=
    Finset.prod_congr rfl fun i _ => by simp [MvPolynomial.X_pow_eq_monomial]
  rw [hp, hmono Finset.univ]; rfl

private def ud4AddMonom {R : Type} [One R] {n : ℕ}
    (ns : List (UCircNode R n)) (vs : List (Fin n)) : List (UCircNode R n) × ℕ :=
  ((ns ++ vs.map fun i => ⟨.var i, []⟩) ++
    [⟨.prod, (List.range vs.length).map fun j => (ns.length + j, (1 : R))⟩], ns.length + vs.length)

private def ud4AddMonoms {R : Type} [One R] {n : ℕ} (w : (Fin n → ℕ) → R)
    (ns : List (UCircNode R n)) : List (Fin n → ℕ) → List (UCircNode R n) × List (ℕ × R)
  | [] => (ns, [])
  | f :: fs =>
      let r1 := ud4AddMonom ns (ud4VarExps n f)
      let r2 := ud4AddMonoms w r1.1 fs
      (r2.1, (r1.2, w f) :: r2.2)

private def ud4AddHalf {R : Type} [One R] (n d : ℕ) (w : (Fin n → ℕ) → R)
    (ns : List (UCircNode R n)) : List (UCircNode R n) × ℕ :=
  let r1 := ud4AddMonoms w ns (homogExps n d)
  (r1.1 ++ [⟨.sum, r1.2⟩], r1.1.length)

private def ud4AddPair {R : Type} [One R] (n r d₀ : ℕ)
    (wL wR : (Fin n → ℕ) → R) (ns : List (UCircNode R n)) : List (UCircNode R n) × ℕ :=
  let rL := ud4AddHalf n d₀ wL ns
  let rR := ud4AddHalf n (r - d₀) wR rL.1
  (rR.1 ++ [⟨.prod, [(rL.2, 1), (rR.2, 1)]⟩], rR.1.length)

private def ud4AddDegsForSlot {R : Type} [One R] (n r u : ℕ)
    (w : ℕ → ℕ → Bool → (Fin n → ℕ) → R) :
    List ℕ → List (UCircNode R n) → List (UCircNode R n) × List ℕ
  | [], ns => (ns, [])
  | d₀ :: ds, ns =>
      let r1 := ud4AddPair n r d₀ (w u d₀ true) (w u d₀ false) ns
      let r2 := ud4AddDegsForSlot n r u w ds r1.1
      (r2.1, r1.2 :: r2.2)

private def ud4AddSlots {R : Type} [One R] (n r : ℕ)
    (w : ℕ → ℕ → Bool → (Fin n → ℕ) → R) :
    ℕ → List (UCircNode R n) → List (UCircNode R n) × List ℕ
  | 0, ns => (ns, [])
  | m + 1, ns =>
      let r1 := ud4AddSlots n r w m ns
      let r2 := ud4AddDegsForSlot n r m w (ud4ValidDegs r) r1.1
      (r2.1, r1.2 ++ r2.2)

private def ud4Circ {R : Type} [One R] (n s₀ r : ℕ)
    (w : ℕ → ℕ → Bool → (Fin n → ℕ) → R) : UArithCircuit R n 1 :=
  let K := 3 * (s₀ + 1) * r ^ 2
  let res := ud4AddSlots n r w K []
  { nodes := res.1 ++ [⟨.sum, res.2.map fun p => (p, 1)⟩]
    outputs := fun _ => res.1.length }

/-- **Raz Proposition 2.9 Universal Depth-4 Circuit-Graph (`univDepth4Graph`):**
Constructs a fixed circuit-graph `G : UArithGraph n 1` in `InNormalDepth4Form G r` with at most
`6 * (s₀ + 1) * r³ * C(n + ⌊2r/3⌋ - 1, ⌊2r/3⌋)` depth-2 `.sum`-incoming edges and at most
`18 * (s₀ + 1) * r⁴ * C(n + ⌊2r/3⌋ - 1, ⌊2r/3⌋)` nodes and total edges, simulating every
well-formed single-output circuit of size `≤ s₀` computing a degree-`r` homogeneous polynomial
(`r ≥ 3`). -/
def univDepth4Graph (n s₀ r : ℕ) : UArithGraph n 1 :=
  (ud4Circ (R := ℤ) n s₀ r (fun _ _ _ _ => 1)).toGraph

private def ud4ToG {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : List (UGraphNode n) :=
  ns.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩

private theorem ud4ToG_addMonom {A B : Type} [One A] [One B] {n : ℕ}
    (nsA : List (UCircNode A n)) (nsB : List (UCircNode B n)) (vs : List (Fin n))
    (h : ud4ToG nsA = ud4ToG nsB) :
    ud4ToG (ud4AddMonom nsA vs).1 = ud4ToG (ud4AddMonom nsB vs).1 ∧
    (ud4AddMonom nsA vs).2 = (ud4AddMonom nsB vs).2 := by
  have hlen : nsA.length = nsB.length := by simpa [ud4ToG] using congrArg List.length h
  have hmap : ud4ToG nsA ++ ud4ToG (vs.map fun i => (⟨.var i, []⟩ : UCircNode A n)) =
      ud4ToG nsB ++ ud4ToG (vs.map fun i => (⟨.var i, []⟩ : UCircNode B n)) := by
    simp only [ud4ToG] at h ⊢; rw [h]; simp [List.map_map, Function.comp_def]
  simp only [ud4AddMonom, ud4ToG, List.map_append, List.map_singleton, hlen]
  refine ⟨congrArg₂ (fun a b => a ++ [b]) hmap (by simp [List.map_map, Function.comp_def]), trivial⟩

private theorem ud4ToG_addMonoms {A B : Type} [One A] [One B] {n : ℕ}
    (wA : (Fin n → ℕ) → A) (wB : (Fin n → ℕ) → B) :
    ∀ (fs : List (Fin n → ℕ)) (nsA : List (UCircNode A n)) (nsB : List (UCircNode B n)),
      ud4ToG nsA = ud4ToG nsB →
      ud4ToG (ud4AddMonoms wA nsA fs).1 = ud4ToG (ud4AddMonoms wB nsB fs).1 ∧
      (ud4AddMonoms wA nsA fs).2.map Prod.fst = (ud4AddMonoms wB nsB fs).2.map Prod.fst
  | [], _, _, h => ⟨h, rfl⟩
  | f :: fs, nsA, nsB, h => by
      obtain ⟨h1, h2⟩ := ud4ToG_addMonom nsA nsB (ud4VarExps n f) h
      obtain ⟨h3, h4⟩ := ud4ToG_addMonoms wA wB fs _ _ h1
      exact ⟨h3, by simp [ud4AddMonoms, h2, h4]⟩

private theorem ud4ToG_addHalf {A B : Type} [One A] [One B] {n : ℕ} (d : ℕ)
    (wA : (Fin n → ℕ) → A) (wB : (Fin n → ℕ) → B)
    (nsA : List (UCircNode A n)) (nsB : List (UCircNode B n)) (h : ud4ToG nsA = ud4ToG nsB) :
    ud4ToG (ud4AddHalf n d wA nsA).1 = ud4ToG (ud4AddHalf n d wB nsB).1 ∧
    (ud4AddHalf n d wA nsA).2 = (ud4AddHalf n d wB nsB).2 := by
  obtain ⟨h1, h2⟩ := ud4ToG_addMonoms wA wB (homogExps n d) nsA nsB h
  have hlen : (ud4AddMonoms wA nsA (homogExps n d)).1.length =
      (ud4AddMonoms wB nsB (homogExps n d)).1.length := by
    simpa [ud4ToG] using congrArg List.length h1
  constructor
  · simp only [ud4AddHalf, ud4ToG, List.map_append, List.map_singleton]
    exact congrArg₂ (fun a b => a ++ [b]) h1 (by simp [h2])
  · simp [ud4AddHalf, hlen]

private theorem ud4ToG_addPair {A B : Type} [One A] [One B] {n : ℕ} (r d₀ : ℕ)
    (wLA wRA : (Fin n → ℕ) → A) (wLB wRB : (Fin n → ℕ) → B)
    (nsA : List (UCircNode A n)) (nsB : List (UCircNode B n)) (h : ud4ToG nsA = ud4ToG nsB) :
    ud4ToG (ud4AddPair n r d₀ wLA wRA nsA).1 = ud4ToG (ud4AddPair n r d₀ wLB wRB nsB).1 ∧
    (ud4AddPair n r d₀ wLA wRA nsA).2 = (ud4AddPair n r d₀ wLB wRB nsB).2 := by
  obtain ⟨hL1, hL2⟩ := ud4ToG_addHalf d₀ wLA wLB nsA nsB h
  obtain ⟨hR1, hR2⟩ := ud4ToG_addHalf (r - d₀) wRA wRB _ _ hL1
  have hlen : (ud4AddHalf n (r - d₀) wRA (ud4AddHalf n d₀ wLA nsA).1).1.length =
      (ud4AddHalf n (r - d₀) wRB (ud4AddHalf n d₀ wLB nsB).1).1.length := by
    simpa [ud4ToG] using congrArg List.length hR1
  constructor
  · simp only [ud4AddPair, ud4ToG, List.map_append, List.map_singleton, hL2, hR2]
    exact congrArg₂ (fun a b => a ++ [b]) hR1 rfl
  · simp [ud4AddPair, hlen]

private theorem ud4ToG_addDegs {A B : Type} [One A] [One B] {n : ℕ} (r u : ℕ)
    (wA : ℕ → ℕ → Bool → (Fin n → ℕ) → A) (wB : ℕ → ℕ → Bool → (Fin n → ℕ) → B) :
    ∀ (ds : List ℕ) (nsA : List (UCircNode A n)) (nsB : List (UCircNode B n)),
      ud4ToG nsA = ud4ToG nsB →
      ud4ToG (ud4AddDegsForSlot n r u wA ds nsA).1 = ud4ToG (ud4AddDegsForSlot n r u wB ds nsB).1 ∧
      (ud4AddDegsForSlot n r u wA ds nsA).2 = (ud4AddDegsForSlot n r u wB ds nsB).2
  | [], _, _, h => ⟨h, rfl⟩
  | d₀ :: ds, nsA, nsB, h => by
      obtain ⟨h1, h2⟩ := ud4ToG_addPair r d₀ (wA u d₀ true) (wA u d₀ false)
        (wB u d₀ true) (wB u d₀ false) nsA nsB h
      obtain ⟨h3, h4⟩ := ud4ToG_addDegs r u wA wB ds _ _ h1
      exact ⟨h3, by simp [ud4AddDegsForSlot, h2, h4]⟩

private theorem ud4ToG_addSlots {A B : Type} [One A] [One B] {n : ℕ} (r : ℕ)
    (wA : ℕ → ℕ → Bool → (Fin n → ℕ) → A) (wB : ℕ → ℕ → Bool → (Fin n → ℕ) → B) :
    ∀ (m : ℕ) (nsA : List (UCircNode A n)) (nsB : List (UCircNode B n)),
      ud4ToG nsA = ud4ToG nsB →
      ud4ToG (ud4AddSlots n r wA m nsA).1 = ud4ToG (ud4AddSlots n r wB m nsB).1 ∧
      (ud4AddSlots n r wA m nsA).2 = (ud4AddSlots n r wB m nsB).2
  | 0, _, _, h => ⟨h, rfl⟩
  | m + 1, nsA, nsB, h => by
      obtain ⟨h1, h2⟩ := ud4ToG_addSlots r wA wB m nsA nsB h
      obtain ⟨h3, h4⟩ := ud4ToG_addDegs r m wA wB (ud4ValidDegs r) _ _ h1
      exact ⟨h3, by simp [ud4AddSlots, h2, h4]⟩

private theorem ud4Circ_toGraph {R : Type} [One R] (n s₀ r : ℕ)
    (w : ℕ → ℕ → Bool → (Fin n → ℕ) → R) :
    (ud4Circ n s₀ r w).toGraph = univDepth4Graph n s₀ r := by
  obtain ⟨h1, h2⟩ := ud4ToG_addSlots (A := R) (B := ℤ) r w (fun _ _ _ _ => 1)
    (3 * (s₀ + 1) * r ^ 2) [] [] rfl
  have hlen : (ud4AddSlots n r w (3 * (s₀ + 1) * r ^ 2) []).1.length =
      (ud4AddSlots (R := ℤ) n r (fun _ _ _ _ => 1) (3 * (s₀ + 1) * r ^ 2) []).1.length := by
    simpa [ud4ToG] using congrArg List.length h1
  simp only [univDepth4Graph, UArithCircuit.toGraph, ud4Circ]
  refine congrArg₂ UArithGraph.mk ?_ (funext fun _ => hlen)
  simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def]
  exact congrArg₂ (fun a b => a ++ [b]) h1 (by simp [h2])

private def ud4Depths {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : List ℕ :=
  (⟨ud4ToG ns, fun _ => 0⟩ : UArithGraph n 1).nodeDepths

private def ud4Degs {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : List ℕ :=
  (⟨ud4ToG ns, fun _ => 0⟩ : UArithGraph n 1).syntacticDegWires

private def ud4IntCount {R : Type} {n : ℕ} (ns : List (UCircNode R n)) (v : ℕ) : ℕ :=
  (ns.map fun nd => (nd.edges.map Prod.fst).count v).sum

private def ud4Sum2Count {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : ℕ :=
  (ns.map fun nd => if nd.kind = .sum then nd.edges.length else 0).sum

private def ud4EdgeCount {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : ℕ :=
  (ns.map fun nd => nd.edges.length).sum

private theorem ud4Depths_len {R : Type} {n : ℕ} (ns : List (UCircNode R n)) :
    (ud4Depths ns).length = ns.length := by
  simpa [ud4Depths, UArithGraph.nodeDepths, ud4ToG] using
    uGraphFoldl_len UGraphNode.depthStep (ud4ToG ns) []

private theorem ud4Depths_append_left {R : Type} {n : ℕ} (ns ext : List (UCircNode R n))
    {v : ℕ} (hv : v < ns.length) : (ud4Depths (ns ++ ext)).getD v 0 = (ud4Depths ns).getD v 0 := by
  simpa [ud4Depths, UArithGraph.nodeDepths, ud4ToG, List.map_append] using
    uGraphFoldl_take_nil UGraphNode.depthStep 0 (ud4ToG ns) (ud4ToG ext) v (by simpa [ud4ToG] using hv)

private theorem ud4Degs_append_left {R : Type} {n : ℕ} (ns ext : List (UCircNode R n))
    {v : ℕ} (hv : v < ns.length) : (ud4Degs (ns ++ ext)).getD v 0 = (ud4Degs ns).getD v 0 := by
  simpa [ud4Degs, UArithGraph.syntacticDegWires, ud4ToG, List.map_append] using
    uGraphFoldl_take_nil UGraphNode.syntacticDegStep 0 (ud4ToG ns) (ud4ToG ext) v
      (by simpa [ud4ToG] using hv)

private theorem ud4Depths_snoc {R : Type} {n : ℕ} (ns : List (UCircNode R n)) (nd : UCircNode R n) :
    (ud4Depths (ns ++ [nd])).getD ns.length 0 =
      UGraphNode.depthStep (ud4Depths ns) ⟨nd.kind, nd.edges.map Prod.fst⟩ := by
  simpa [ud4Depths, UArithGraph.nodeDepths, ud4ToG, List.map_append] using
    uGraphFoldl_snoc_val_nil UGraphNode.depthStep 0 (ud4ToG ns) ⟨nd.kind, nd.edges.map Prod.fst⟩

private theorem ud4Degs_snoc {R : Type} {n : ℕ} (ns : List (UCircNode R n)) (nd : UCircNode R n) :
    (ud4Degs (ns ++ [nd])).getD ns.length 0 =
      UGraphNode.syntacticDegStep (ud4Degs ns) ⟨nd.kind, nd.edges.map Prod.fst⟩ := by
  simpa [ud4Degs, UArithGraph.syntacticDegWires, ud4ToG, List.map_append] using
    uGraphFoldl_snoc_val_nil UGraphNode.syntacticDegStep 0 (ud4ToG ns) ⟨nd.kind, nd.edges.map Prod.fst⟩

private def UD4LayerProp {R : Type} {n : ℕ} (r : ℕ) (ns : List (UCircNode R n)) (v : ℕ) : Prop :=
  match ns[v]? with
  | none => True
  | some nd =>
      let dv := (ud4Depths ns).getD v 0
      (dv = 0 ∧ ∃ i, nd.kind = .var i) ∨
      (dv = 1 ∧ nd.kind = .prod ∧ nd.edges ≠ [] ∧ (ud4Degs ns).getD v 0 ≤ 2 * r / 3 ∧
        ∀ p ∈ nd.edges, (ud4Depths ns).getD p.1 0 = 0) ∨
      (dv = 2 ∧ nd.kind = .sum ∧ nd.edges ≠ [] ∧ (∃ d0, ∀ p ∈ nd.edges, (ud4Degs ns).getD p.1 0 = d0) ∧
        ∀ p ∈ nd.edges, (ud4Depths ns).getD p.1 0 = 1) ∨
      (dv = 3 ∧ nd.kind = .prod ∧ nd.edges.length = 2 ∧ ∀ p ∈ nd.edges, (ud4Depths ns).getD p.1 0 = 2)

private def UD4PrefOk {R : Type} {n : ℕ} (r : ℕ) (ns : List (UCircNode R n)) : Prop :=
  uGraphNodesValidFrom 0 (ud4ToG ns) = true ∧ (∀ v < ns.length, UD4LayerProp r ns v) ∧
  (∀ v < ns.length, ud4IntCount ns v ≤ 1)

private theorem ud4IntCount_eq_zero_ge {R : Type} {n : ℕ} :
    ∀ (k : ℕ) (xs : List (UCircNode R n)), uGraphNodesValidFrom k (ud4ToG xs) = true →
      ∀ v, k + xs.length ≤ v → ud4IntCount xs v = 0
  | _, [], _, _, _ => rfl
  | k, x :: xs, hval, v, hv => by
      simp only [ud4ToG, List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true, UGraphNode.valid,
        List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hval
      simp only [List.length_cons] at hv
      have hcnt : (x.edges.map Prod.fst).count v = 0 := List.count_eq_zero.mpr fun hm => by
        rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; have := hval.1.2 p hp; omega
      have ih := ud4IntCount_eq_zero_ge (k + 1) xs hval.2 v (by omega)
      simp only [ud4IntCount, List.map_cons, List.sum_cons, hcnt, zero_add]; exact ih

private theorem ud4IntCount_append {R : Type} {n : ℕ} (xs ys : List (UCircNode R n)) (v : ℕ) :
    ud4IntCount (xs ++ ys) v = ud4IntCount xs v + ud4IntCount ys v := by
  simp [ud4IntCount]

private theorem ud4LayerProp_snoc_left {R : Type} {n : ℕ} (r : ℕ)
    (ns : List (UCircNode R n)) (nd : UCircNode R n) (hval : uGraphNodesValidFrom 0 (ud4ToG ns) = true)
    {v : ℕ} (hv : v < ns.length) (hl : UD4LayerProp r ns v) : UD4LayerProp r (ns ++ [nd]) v := by
  dsimp only [UD4LayerProp] at hl ⊢; rw [List.getElem?_append_left hv]
  have hget : ns[v]? = some (ns[v]'hv) := List.getElem?_eq_getElem hv; rw [hget] at hl ⊢
  have hch : ∀ p ∈ (ns[v]'hv).edges, p.1 < ns.length := fun p hp => by
    have hloc := uGraphNodesValidFrom_take_elem (ud4ToG ns) 0 v hval (by simpa [ud4ToG] using hv)
    simp only [ud4ToG, List.getElem_map, UGraphNode.valid, Nat.zero_add, Bool.and_eq_true,
      List.all_eq_true, List.mem_map, decide_eq_true_eq] at hloc
    exact (hloc.2 p.1 ⟨p, hp, rfl⟩).trans hv
  have hdv := ud4Depths_append_left ns [nd] hv; have hsv := ud4Degs_append_left ns [nd] hv
  have hdc : ∀ p ∈ (ns[v]'hv).edges, (ud4Depths (ns ++ [nd])).getD p.1 0 = (ud4Depths ns).getD p.1 0 :=
    fun p hp => ud4Depths_append_left ns [nd] (hch p hp)
  have hsc : ∀ p ∈ (ns[v]'hv).edges, (ud4Degs (ns ++ [nd])).getD p.1 0 = (ud4Degs ns).getD p.1 0 :=
    fun p hp => ud4Degs_append_left ns [nd] (hch p hp)
  rcases hl with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, ⟨d0, h4⟩, h5⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨by rw [hdv, h1], h2⟩
  · exact Or.inr (Or.inl ⟨by rw [hdv, h1], h2, h3, by rw [hsv]; exact h4, fun p hp => by rw [hdc p hp, h5 p hp]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [hdv, h1], h2, h3,
      ⟨d0, fun p hp => by rw [hsc p hp, h4 p hp]⟩, fun p hp => by rw [hdc p hp, h5 p hp]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [hdv, h1], h2, h3, fun p hp => by rw [hdc p hp, h4 p hp]⟩))

private theorem ud4_append_single {R : Type} {n : ℕ} (r : ℕ) (ns : List (UCircNode R n)) (nd : UCircNode R n)
    (hok : UD4PrefOk r ns) (hnv : nd.kind = .sum ∨ nd.kind = .prod)
    (hed : ∀ p ∈ nd.edges, p.1 < ns.length ∧ ud4IntCount ns p.1 = 0)
    (hnodup : (nd.edges.map Prod.fst).Nodup) (hprop : UD4LayerProp r (ns ++ [nd]) ns.length) :
    UD4PrefOk r (ns ++ [nd]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ud4ToG, List.map_append, List.map_singleton, uGraphNodesValidFrom_append, Bool.and_eq_true,
      uGraphNodesValidFrom, UGraphNode.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
    refine ⟨hok.1, ⟨⟨by rcases hnv with hk | hk <;> simp [hk],
      fun u ⟨p, hp, hpe⟩ => hpe ▸ by simpa [ud4ToG] using (hed p hp).1⟩, trivial⟩⟩
  · intro v hv; rw [List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · exact ud4LayerProp_snoc_left r ns nd hok.1 hlt (hok.2.1 v hlt)
    · exact hprop
  · intro v hv; rw [List.length_append, List.length_singleton] at hv; rw [ud4IntCount_append]
    have hic1 : ud4IntCount [nd] v = (nd.edges.map Prod.fst).count v := by simp [ud4IntCount]
    rw [hic1]; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · by_cases hmem : v ∈ nd.edges.map Prod.fst
      · rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; rw [(hed p hp).2, zero_add, hnodup.count]; simp [hmem]
      · rw [List.count_eq_zero.mpr hmem, add_zero]; exact hok.2.2 v hlt
    · have hc0 := ud4IntCount_eq_zero_ge 0 ns hok.1 ns.length (by omega)
      have hnm : ns.length ∉ nd.edges.map Prod.fst :=
        fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, hpe⟩; have := (hed p hp).1; omega
      rw [hc0, List.count_eq_zero.mpr hnm]; exact Nat.zero_le _

private theorem ud4_foldl_max_const {xs : List ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hne : xs ≠ []) (h : ∀ u ∈ xs, f u = m) : xs.foldl (fun a u => max a (f u)) 0 = m := by
  have hg : ∀ (ys : List ℕ) (acc : ℕ), acc = m → (∀ y ∈ ys, f y = m) →
      ys.foldl (fun a u => max a (f u)) acc = m := by
    intro ys; induction ys with
    | nil => intro acc ha _; exact ha
    | cons y ys ih =>
        intro acc ha hy; rw [List.foldl_cons]
        have hm : max acc (f y) = m := by rw [ha, hy y List.mem_cons_self, max_self]
        exact ih (max acc (f y)) hm fun z hz => hy z (List.mem_cons_of_mem y hz)
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
      rw [List.foldl_cons, h x List.mem_cons_self, Nat.zero_max]
      exact hg xs m rfl fun z hz => h z (List.mem_cons_of_mem x hz)

private theorem ud4_append_vars {R : Type} [CommRing R] {n r : ℕ} (ns : List (UCircNode R n)) (vs : List (Fin n)) :
    let ns' := ns ++ vs.map fun i => (⟨.var i, []⟩ : UCircNode R n)
    (UD4PrefOk r ns → UD4PrefOk r ns') ∧
    (∀ u < ns.length, (ud4Depths ns').getD u 0 = (ud4Depths ns).getD u 0 ∧
      (ud4Degs ns').getD u 0 = (ud4Degs ns).getD u 0) ∧
    (∀ j (hj : j < vs.length), (ud4Depths ns').getD (ns.length + j) 0 = 0 ∧
      (ud4Degs ns').getD (ns.length + j) 0 = 1 ∧
      (uEvalList ns').getD (ns.length + j) 0 = MvPolynomial.X (vs[j]'hj)) ∧
    (∀ u, ud4IntCount ns' u = ud4IntCount ns u) := by
  induction vs using List.reverseRecOn with
  | nil => simp
  | append_singleton vs i ih =>
      have hsub : vs.map (fun k => (⟨.var k, []⟩ : UCircNode R n)) ++ [⟨.var i, []⟩] =
          (vs ++ [i]).map fun k => ⟨.var k, []⟩ := by simp
      have hlen : (ns ++ vs.map (fun k => (⟨.var k, []⟩ : UCircNode R n))).length = ns.length + vs.length := by simp
      refine ⟨fun hok => ?_, fun u hu => ?_, fun j hj => ?_, fun u => ?_⟩
      · have hok0 := ih.1 hok; set ns0 := ns ++ vs.map fun k => (⟨.var k, []⟩ : UCircNode R n)
        let nv : UCircNode R n := ⟨.var i, []⟩
        have hval' : uGraphNodesValidFrom 0 (ud4ToG (ns0 ++ [nv])) = true := by
          rw [ud4ToG, List.map_append, List.map_singleton, uGraphNodesValidFrom_append, Bool.and_eq_true]
          exact ⟨hok0.1, by simp [uGraphNodesValidFrom, UGraphNode.valid, nv]⟩
        rw [← hsub, ← List.append_assoc]; refine ⟨hval', fun v hv => ?_, fun v hv => ?_⟩
        · rw [List.length_append, List.length_singleton] at hv; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact ud4LayerProp_snoc_left r ns0 nv hok0.1 hlt (hok0.2.1 v hlt)
          · dsimp only [UD4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            exact Or.inl ⟨by rw [ud4Depths_snoc]; simp [UGraphNode.depthStep], i, rfl⟩
        · rw [ud4IntCount_append]
          simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.map_nil, List.count_nil, add_zero]
          rw [List.length_append, List.length_singleton] at hv; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact hok0.2.2 v hlt
          · have hc0 := ud4IntCount_eq_zero_ge 0 ns0 hok0.1 ns0.length (by omega)
            change ud4IntCount ns0 ns0.length ≤ 1; omega
      · rw [← hsub, ← List.append_assoc, ud4Depths_append_left _ [⟨.var i, []⟩] (by omega),
          ud4Degs_append_left _ [⟨.var i, []⟩] (by omega)]; exact ih.2.1 u hu
      · rw [List.length_append, List.length_singleton] at hj; rw [← hsub, ← List.append_assoc]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ⟨by rw [ud4Depths_append_left _ [⟨.var i, []⟩] (by omega)]; exact (ih.2.2.1 j hlt).1,
            by rw [ud4Degs_append_left _ [⟨.var i, []⟩] (by omega)]; exact (ih.2.2.1 j hlt).2.1, by
              rw [uCircEvalWires_append_eq _ [⟨.var i, []⟩] (by omega)]
              simpa [List.getElem_append_left hlt] using (ih.2.2.1 j hlt).2.2⟩
        · exact ⟨by rw [← hlen, ud4Depths_snoc]; simp [UGraphNode.depthStep],
            by rw [← hlen, ud4Degs_snoc]; simp [UGraphNode.syntacticDegStep],
            by rw [← hlen, uEvalList_snoc_self]; simp [UCircNode.evalStep]⟩
      · rw [← hsub, ← List.append_assoc, ud4IntCount_append, ih.2.2.2 u]; simp [ud4IntCount]

private theorem ud4AddMonom_spec {R : Type} [CommRing R] {n r : ℕ} (ns : List (UCircNode R n))
    (hok : UD4PrefOk r ns) (vs : List (Fin n)) (hne : 1 ≤ vs.length) (hle : vs.length ≤ 2 * r / 3) :
    let res := ud4AddMonom ns vs
    (∃ e, res.1 = ns ++ e) ∧ ns.length < res.1.length ∧ res.2 = res.1.length - 1 ∧ UD4PrefOk r res.1 ∧
    (ud4Depths res.1).getD res.2 0 = 1 ∧ (ud4Degs res.1).getD res.2 0 = vs.length ∧
    (uEvalList res.1).getD res.2 0 = (vs.map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R)).prod ∧
    ud4IntCount res.1 res.2 = 0 ∧ (∀ u < ns.length, ud4IntCount ns u = 0 → ud4IntCount res.1 u = 0) ∧
    res.1.length = ns.length + vs.length + 1 ∧ ud4Sum2Count res.1 = ud4Sum2Count ns ∧
    ud4EdgeCount res.1 = ud4EdgeCount ns + vs.length := by
  have hav := ud4_append_vars (r := r) ns vs; set nsV := ns ++ vs.map fun i => (⟨.var i, []⟩ : UCircNode R n)
  have hokV := hav.1 hok; have hlenV : nsV.length = ns.length + vs.length := by simp [nsV]
  let np : UCircNode R n := ⟨.prod, (List.range vs.length).map fun j => (ns.length + j, (1 : R))⟩
  have hed_np : ∀ p ∈ np.edges, p.1 < nsV.length ∧ ud4IntCount nsV p.1 = 0 := fun p hp => by
    simp only [np, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    exact ⟨by omega, by rw [hav.2.2.2]; exact ud4IntCount_eq_zero_ge 0 ns hok.1 _ (by omega)⟩
  have hnd_np : (np.edges.map Prod.fst).Nodup := by
    simp only [np, List.map_map, Function.comp_def]
    exact List.nodup_range.map fun a b h => by omega
  have hdep_np : (ud4Depths (nsV ++ [np])).getD nsV.length 0 = 1 := by
    have hne_rng : List.range vs.length ≠ [] := List.ne_nil_of_mem (a := 0) (List.mem_range.mpr hne)
    have hem : (List.range vs.length).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_rng
    have hne_u : ((List.range vs.length).map fun j => ns.length + j) ≠ [] := by simp [hne_rng]
    rw [ud4Depths_snoc]; simp only [np, UGraphNode.depthStep, List.isEmpty_map, hem,
      Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
    rw [ud4_foldl_max_const hne_u fun u hu => by
      rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩; exact (hav.2.2.1 j (List.mem_range.mp hj)).1]
  have hdeg_np : (ud4Degs (nsV ++ [np])).getD nsV.length 0 = vs.length := by
    rw [ud4Degs_snoc]; simp only [np, UGraphNode.syntacticDegStep, List.map_map, Function.comp_def]
    have hsum : ((List.range vs.length).map fun j => (ud4Degs nsV).getD (ns.length + j) 0).sum =
        ((List.range vs.length).map fun _ => 1).sum := by
      congr 1; refine List.map_congr_left fun j hj => (hav.2.2.1 j (List.mem_range.mp hj)).2.1
    simp only [hsum, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_range]
  have hne_np : np.edges ≠ [] := by
    intro h
    have h0 : ((List.range vs.length).map fun j => (ns.length + j, (1 : R))).length = 0 := congrArg List.length h
    rw [List.length_map, List.length_range] at h0
    exact (Nat.ne_of_gt hne) h0
  have hprop : UD4LayerProp r (nsV ++ [np]) nsV.length := by
    dsimp only [UD4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    exact Or.inr (Or.inl ⟨hdep_np, rfl, hne_np, by rw [hdeg_np]; exact hle, fun p hp => by
      simp only [np, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
      rw [ud4Depths_append_left _ _ (by omega)]; exact (hav.2.2.1 j hj).1⟩)
  have hev : (uEvalList (nsV ++ [np])).getD nsV.length 0 =
      (vs.map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R)).prod := by
    rw [uEvalList_snoc_self]; simp only [np, UCircNode.evalStep, List.map_map, Function.comp_def, map_one, one_mul]
    have hmap : ((List.range vs.length).map fun j => (uEvalList nsV).getD (ns.length + j) 0) =
        vs.map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R) :=
      List.ext_getElem (by simp) fun j hj _ => by
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range]; exact (hav.2.2.1 j hj).2.2
    rw [hmap]
  have hic_np : ud4IntCount (nsV ++ [np]) nsV.length = 0 := by
    rw [ud4IntCount_append, ud4IntCount_eq_zero_ge 0 nsV hokV.1 nsV.length (by omega), zero_add]
    simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map]
    rintro ⟨p, hp, hpe⟩; have := (hed_np p hp).1; omega
  have hsum2 : ud4Sum2Count (nsV ++ [np]) = ud4Sum2Count ns := by
    simp only [ud4Sum2Count, nsV, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_singleton, List.sum_singleton, np]
    have hz : (vs.map fun i => if (⟨.var i, []⟩ : UCircNode R n).kind = .sum then 0 else 0) =
        vs.map fun _ => 0 := rfl
    simp [List.map_const', List.sum_replicate]
  have hedg : ud4EdgeCount (nsV ++ [np]) = ud4EdgeCount ns + vs.length := by
    simp only [ud4EdgeCount, nsV, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_singleton, List.sum_singleton, np, List.length_map, List.length_range]
    simp [List.map_const', List.sum_replicate]
  have hic_old : ∀ u < ns.length, ud4IntCount ns u = 0 → ud4IntCount (nsV ++ [np]) u = 0 := fun u hu hu0 => by
    rw [ud4IntCount_append, hav.2.2.2, hu0, zero_add]
    simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map]
    rintro ⟨p, hp, hpe⟩; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    dsimp only at hpe; omega
  have hres1 : (ud4AddMonom ns vs).1 = nsV ++ [np] := rfl
  have hres2 : (ud4AddMonom ns vs).2 = nsV.length := hlenV.symm
  dsimp only; rw [hres1, hres2]
  refine ⟨⟨(vs.map fun i => (⟨.var i, []⟩ : UCircNode R n)) ++ [np], by simp [nsV, List.append_assoc]⟩,
    by simp [nsV], by simp,
    ud4_append_single r nsV np hokV (Or.inr rfl) hed_np hnd_np hprop,
    hdep_np, hdeg_np, hev, hic_np, hic_old,
    by simp [nsV]; omega, hsum2, hedg⟩

private theorem ud4AddMonoms_spec {R : Type} [CommRing R] {n r d : ℕ}
    (w : (Fin n → ℕ) → R) (hd1 : 1 ≤ d) (hdr : d ≤ 2 * r / 3) :
    ∀ (fs : List (Fin n → ℕ)) (ns : List (UCircNode R n)),
      UD4PrefOk r ns → (∀ f ∈ fs, (∑ i : Fin n, f i) = d) →
      let res := ud4AddMonoms w ns fs
      (∃ e, res.1 = ns ++ e) ∧ ns.length ≤ res.1.length ∧ UD4PrefOk r res.1 ∧
      res.2.length = fs.length ∧ (res.2.map Prod.fst).Nodup ∧
      (∀ p ∈ res.2, ns.length ≤ p.1 ∧ p.1 < res.1.length ∧ (ud4Depths res.1).getD p.1 0 = 1 ∧
        (ud4Degs res.1).getD p.1 0 = d ∧ ud4IntCount res.1 p.1 = 0) ∧
      (∀ u < ns.length, ud4IntCount ns u = 0 → ud4IntCount res.1 u = 0) ∧
      (res.2.map fun p => MvPolynomial.C p.2 * (uEvalList res.1).getD p.1 0).sum =
        (fs.map fun f => MvPolynomial.C (w f) * MvPolynomial.monomial (expToMonom f) 1).sum ∧
      res.1.length = ns.length + fs.length * (d + 1) ∧
      ud4Sum2Count res.1 = ud4Sum2Count ns ∧ ud4EdgeCount res.1 = ud4EdgeCount ns + fs.length * d
  | [], ns, hok, _ => ⟨⟨[], by simp [ud4AddMonoms]⟩, le_rfl, hok, rfl, List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ _ h => h,
      by simp [ud4AddMonoms], by simp [ud4AddMonoms], by simp [ud4AddMonoms], by simp [ud4AddMonoms]⟩
  | f :: fs, ns, hok, hfs => by
      have hf : (∑ i : Fin n, f i) = d := hfs f List.mem_cons_self
      have hvlen : (ud4VarExps n f).length = d := (ud4VarExps_len n f).trans hf
      obtain ⟨⟨e1, he1⟩, h1_lt0, _, h1_ok, h1_dep, h1_deg, h1_ev, h1_ic0, h1_icold, h1_len, h1_s2, h1_ed⟩ :=
        ud4AddMonom_spec ns hok (ud4VarExps n f) (by omega) (by omega)
      set r1 := ud4AddMonom ns (ud4VarExps n f)
      obtain ⟨⟨e2, he2⟩, h2_le, h2_ok, h2_len, h2_nd, h2_p, h2_ic, h2_ev, h2_l, h2_s2, h2_ed⟩ :=
        ud4AddMonoms_spec w hd1 hdr fs r1.1 h1_ok fun x hx => hfs x (List.mem_cons_of_mem f hx)
      set r2 := ud4AddMonoms w r1.1 fs
      have h1_lt : r1.2 < r2.1.length := by omega
      have hr2_1 : (ud4AddMonoms w ns (f :: fs)).1 = r2.1 := rfl
      have hr2_2 : (ud4AddMonoms w ns (f :: fs)).2 = (r1.2, w f) :: r2.2 := rfl
      refine ⟨⟨e1 ++ e2, by rw [hr2_1, he2, he1, List.append_assoc]⟩, by rw [hr2_1]; omega,
        by rw [hr2_1]; exact h2_ok, by rw [hr2_2]; simp [h2_len],
        by rw [hr2_2, List.map_cons, List.nodup_cons]
           exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, _⟩; have := (h2_p p hp).1; omega, h2_nd⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; rw [hr2_1]; rw [hr2_2] at hp; rcases List.mem_cons.mp hp with rfl | hp2
        · refine ⟨by omega, h1_lt, ?_, ?_, h2_ic r1.2 (by omega) h1_ic0⟩
          · rw [he2, ud4Depths_append_left _ _ (by omega)]; exact h1_dep
          · rw [he2, ud4Degs_append_left _ _ (by omega), h1_deg, hvlen]
        · obtain ⟨ha, hb, hc, hd, he⟩ := h2_p p hp2; exact ⟨by omega, hb, hc, hd, he⟩
      · intro u hu hu0; rw [hr2_1]; exact h2_ic u (by omega) (h1_icold u hu hu0)
      · rw [hr2_1, hr2_2]; simp only [List.map_cons, List.sum_cons]
        rw [he2, uCircEvalWires_append_eq _ _ (by omega), h1_ev, ud4VarExps_prod, ← he2, h2_ev]
      · rw [hr2_1, h2_l, h1_len, hvlen]; simp [Nat.add_mul]; ring
      · rw [hr2_1, h2_s2, h1_s2]
      · rw [hr2_1, h2_ed, h1_ed, hvlen]; simp [Nat.add_mul]; ring

private theorem ud4AddHalf_spec {R : Type} [CommRing R] {n r d : ℕ} (hn : 1 ≤ n)
    (w : (Fin n → ℕ) → R) (hd1 : 1 ≤ d) (hdr : d ≤ 2 * r / 3) (ns : List (UCircNode R n))
    (hok : UD4PrefOk r ns) :
    let res := ud4AddHalf n d w ns
    (∃ e, res.1 = ns ++ e) ∧ ns.length < res.1.length ∧ res.2 = res.1.length - 1 ∧
    UD4PrefOk r res.1 ∧ (ud4Depths res.1).getD res.2 0 = 2 ∧ (ud4Degs res.1).getD res.2 0 = d ∧
    (uEvalList res.1).getD res.2 0 =
      ((homogExps n d).map fun f => MvPolynomial.C (w f) * MvPolynomial.monomial (expToMonom f) 1).sum ∧
    ud4IntCount res.1 res.2 = 0 ∧ (∀ u < ns.length, ud4IntCount ns u = 0 → ud4IntCount res.1 u = 0) ∧
    res.1.length = ns.length + (homogExps n d).length * (d + 1) + 1 ∧
    ud4Sum2Count res.1 = ud4Sum2Count ns + (homogExps n d).length ∧
    ud4EdgeCount res.1 = ud4EdgeCount ns + (homogExps n d).length * (d + 1) := by
  obtain ⟨⟨e1, he1⟩, h1_le, h1_ok, h1_len, h1_nd, h1_p, h1_ic, h1_ev, h1_l, h1_s2, h1_ed⟩ :=
    ud4AddMonoms_spec w hd1 hdr (homogExps n d) ns hok fun _ hf => (mem_homogExps_iff _).mp hf
  set r1 := ud4AddMonoms w ns (homogExps n d); let nsum : UCircNode R n := ⟨.sum, r1.2⟩
  have h1_ne : r1.2 ≠ [] := by
    intro hemp; have := congrArg List.length hemp; rw [h1_len] at this
    exact homogExps_ne_nil hn (List.length_eq_zero_iff.mp this)
  have hdep : (ud4Depths (r1.1 ++ [nsum])).getD r1.1.length 0 = 2 := by
    rw [ud4Depths_snoc]; simp only [nsum, UGraphNode.depthStep, List.isEmpty_map,
      List.isEmpty_eq_false_iff.mpr h1_ne, Bool.false_eq_true, ↓reduceIte]
    have hne_fst : r1.2.map Prod.fst ≠ [] := by simp [h1_ne]
    rw [ud4_foldl_max_const hne_fst fun u hu => by rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact (h1_p p hp).2.2.1]
  have hdeg : (ud4Degs (r1.1 ++ [nsum])).getD r1.1.length 0 = d := by
    rw [ud4Degs_snoc]; simp only [nsum, UGraphNode.syntacticDegStep]
    have hne_fst : r1.2.map Prod.fst ≠ [] := by simp [h1_ne]
    rw [ud4_foldl_max_const hne_fst fun u hu => by
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact (h1_p p hp).2.2.2.1]
  have hprop : UD4LayerProp r (r1.1 ++ [nsum]) r1.1.length := by
    dsimp only [UD4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    exact Or.inr (Or.inr (Or.inl ⟨hdep, rfl, h1_ne,
      ⟨d, fun p hp => by rw [ud4Degs_append_left _ [nsum] (h1_p p hp).2.1]; exact (h1_p p hp).2.2.2.1⟩,
      fun p hp => by rw [ud4Depths_append_left _ [nsum] (h1_p p hp).2.1]; exact (h1_p p hp).2.2.1⟩))
  have hic_sum : ud4IntCount (r1.1 ++ [nsum]) r1.1.length = 0 := by
    rw [ud4IntCount_append, ud4IntCount_eq_zero_ge 0 r1.1 h1_ok.1 r1.1.length (by omega), zero_add]
    simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map]
    rintro ⟨p, hp, hpe⟩; have := (h1_p p hp).2.1; omega
  have hic_old : ∀ u < ns.length, ud4IntCount ns u = 0 → ud4IntCount (r1.1 ++ [nsum]) u = 0 := fun u hu hu0 => by
    rw [ud4IntCount_append, h1_ic u hu hu0, zero_add]
    simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map]
    rintro ⟨p, hp, hpe⟩; have := (h1_p p hp).1; omega
  have hres1 : (ud4AddHalf n d w ns).1 = r1.1 ++ [nsum] := rfl
  have hres2 : (ud4AddHalf n d w ns).2 = r1.1.length := rfl
  dsimp only; rw [hres1, hres2]
  refine ⟨⟨e1 ++ [nsum], by rw [he1, List.append_assoc]⟩, by simp; omega, by simp,
    ud4_append_single r r1.1 nsum h1_ok (Or.inl rfl) (fun p hp => ⟨(h1_p p hp).2.1, (h1_p p hp).2.2.2.2⟩)
      h1_nd hprop,
    hdep, hdeg, by rw [uEvalList_snoc_self]; exact h1_ev,
    hic_sum, hic_old, by simp [h1_l], ?_, ?_⟩
  · simp only [ud4Sum2Count, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [show (if nsum.kind = UNodeKind.sum then nsum.edges.length else 0) = r1.2.length from rfl]
    change ud4Sum2Count r1.1 + r1.2.length = _
    rw [h1_s2, h1_len]; rfl
  · simp only [ud4EdgeCount, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change ud4EdgeCount r1.1 + nsum.edges.length = _
    rw [h1_ed]; simp [nsum, h1_len]; dsimp only [ud4EdgeCount]; ring

private theorem ud4AddPair_spec {R : Type} [CommRing R] {n r d₀ : ℕ} (hn : 1 ≤ n)
    (wL wR : (Fin n → ℕ) → R) (ns : List (UCircNode R n)) (hok : UD4PrefOk r ns)
    (hd1 : 1 ≤ d₀) (hdr1 : d₀ ≤ 2 * r / 3) (hd2 : 1 ≤ r - d₀) (hdr2 : r - d₀ ≤ 2 * r / 3) :
    let res := ud4AddPair n r d₀ wL wR ns
    let C := Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)
    (∃ e, res.1 = ns ++ e) ∧ ns.length < res.1.length ∧ res.2 = res.1.length - 1 ∧
    UD4PrefOk r res.1 ∧ (ud4Depths res.1).getD res.2 0 = 3 ∧ (ud4Degs res.1).getD res.2 0 = r ∧
    (uEvalList res.1).getD res.2 0 =
      ((homogExps n d₀).map fun f => MvPolynomial.C (wL f) * MvPolynomial.monomial (expToMonom f) 1).sum *
      ((homogExps n (r - d₀)).map fun f =>
        MvPolynomial.C (wR f) * MvPolynomial.monomial (expToMonom f) 1).sum ∧
    ud4IntCount res.1 res.2 = 0 ∧ (∀ u < ns.length, ud4IntCount ns u = 0 → ud4IntCount res.1 u = 0) ∧
    res.1.length ≤ ns.length + C * (r + 5) ∧ ud4Sum2Count res.1 ≤ ud4Sum2Count ns + 2 * C ∧
    ud4EdgeCount res.1 ≤ ud4EdgeCount ns + C * (r + 4) := by
  obtain ⟨⟨eL, heL⟩, hL_lt, hL_eq, hL_ok, hL_dep, hL_deg, hL_ev, hL_ic, hL_icold, hL_l, hL_s2, hL_ed⟩ :=
    ud4AddHalf_spec hn wL hd1 hdr1 ns hok
  set rL := ud4AddHalf n d₀ wL ns
  obtain ⟨⟨extR, hextR⟩, hR_lt, hR_eq, hR_ok, hR_dep, hR_deg, hR_ev, hR_ic, hR_icold, hR_l, hR_s2, hR_ed⟩ :=
    ud4AddHalf_spec hn wR hd2 hdr2 rL.1 hL_ok
  set rR := ud4AddHalf n (r - d₀) wR rL.1; let np : UCircNode R n := ⟨.prod, [(rL.2, 1), (rR.2, 1)]⟩
  have hrL_lt : rL.2 < rL.1.length := (by omega); have hrR_lt : rR.2 < rR.1.length := (by omega)
  have hL_depR : (ud4Depths rR.1).getD rL.2 0 = 2 := by rw [hextR, ud4Depths_append_left _ _ hrL_lt]; exact hL_dep
  have hL_degR : (ud4Degs rR.1).getD rL.2 0 = d₀ := by rw [hextR, ud4Degs_append_left _ _ hrL_lt]; exact hL_deg
  have hdep : (ud4Depths (rR.1 ++ [np])).getD rR.1.length 0 = 3 := by
    rw [ud4Depths_snoc]; simp only [np, UGraphNode.depthStep, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [hL_depR, hR_dep]; decide
  have hdeg : (ud4Degs (rR.1 ++ [np])).getD rR.1.length 0 = r := by
    rw [ud4Degs_snoc]; simp only [np, UGraphNode.syntacticDegStep, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [hL_degR, hR_deg]; omega
  have hed_np : ∀ p ∈ np.edges, p.1 < rR.1.length ∧ ud4IntCount rR.1 p.1 = 0 := fun p hp => by
    simp only [np, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> [exact ⟨by omega, hR_icold rL.2 hrL_lt hL_ic⟩; exact ⟨by omega, hR_ic⟩]
  have hprop : UD4LayerProp r (rR.1 ++ [np]) rR.1.length := by
    dsimp only [UD4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    refine Or.inr (Or.inr (Or.inr ⟨hdep, rfl, by simp [np], fun p hp => ?_⟩))
    simp only [np, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> [rw [ud4Depths_append_left _ [np] (by omega), hL_depR];
      rw [ud4Depths_append_left _ [np] (by omega), hR_dep]]
  have hev : (uEvalList (rR.1 ++ [np])).getD rR.1.length 0 =
      ((homogExps n d₀).map fun f => MvPolynomial.C (wL f) * MvPolynomial.monomial (expToMonom f) 1).sum *
      ((homogExps n (r - d₀)).map fun f =>
        MvPolynomial.C (wR f) * MvPolynomial.monomial (expToMonom f) 1).sum := by
    rw [uEvalList_snoc_self]; simp only [np, UCircNode.evalStep, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_one, one_mul]
    rw [hextR, uCircEvalWires_append_eq _ _ hrL_lt, hL_ev, ← hextR, hR_ev]
  have hic_np : ud4IntCount (rR.1 ++ [np]) rR.1.length = 0 := by
    rw [ud4IntCount_append, ud4IntCount_eq_zero_ge 0 rR.1 hR_ok.1 rR.1.length (by omega), zero_add]
    simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map, np]
    rintro ⟨p, hp, hpe⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  have hic_old : ∀ u < ns.length, ud4IntCount ns u = 0 → ud4IntCount (rR.1 ++ [np]) u = 0 := fun u hu hu0 => by
    rw [ud4IntCount_append, hR_icold u (by omega) (hL_icold u hu hu0), zero_add]
    simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map, np]
    rintro ⟨p, hp, hpe⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  have hC1 := homogExps_length_le (n := n) (d := d₀) (r₀ := 2 * r / 3) hn hdr1
  have hC2 := homogExps_length_le (n := n) (d := r - d₀) (r₀ := 2 * r / 3) hn hdr2
  have hC_pos : 1 ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.choose_pos (by omega)
  have hprod_len : (homogExps n d₀).length * (d₀ + 1) + (homogExps n (r - d₀)).length * (r - d₀ + 1) ≤
      Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) := by
    calc (homogExps n d₀).length * (d₀ + 1) + (homogExps n (r - d₀)).length * (r - d₀ + 1)
        ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (d₀ + 1) +
          Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r - d₀ + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hC1) (Nat.mul_le_mul_right _ hC2)
      _ = Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (d₀ + 1 + (r - d₀ + 1)) := (mul_add _ _ _).symm
      _ = Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) := by
          rw [show d₀ + 1 + (r - d₀ + 1) = r + 2 by omega]
  have hres_eq : ud4AddPair n r d₀ wL wR ns = (rR.1 ++ [np], rR.1.length) := rfl
  rw [hres_eq]
  refine ⟨⟨eL ++ extR ++ [np], by rw [hextR, heL]; simp [List.append_assoc]⟩, by simp; omega, by simp,
    ud4_append_single r rR.1 np hR_ok (Or.inr rfl) hed_np (by simp [np]; omega) hprop, hdep, hdeg, hev,
    hic_np, hic_old, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton, hR_l, hL_l]
    have h3 : 3 ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * 3 := Nat.le_mul_of_pos_left 3 hC_pos
    calc ns.length + (homogExps n d₀).length * (d₀ + 1) + 1 +
          (homogExps n (r - d₀)).length * (r - d₀ + 1) + 1 + 1
        = ns.length + ((homogExps n d₀).length * (d₀ + 1) +
            (homogExps n (r - d₀)).length * (r - d₀ + 1)) + 3 := by ring
      _ ≤ ns.length + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) +
            Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * 3 :=
          Nat.add_le_add (Nat.add_le_add_left hprod_len _) h3
      _ = ns.length + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5) := by ring
  · rw [show ud4Sum2Count (rR.1 ++ [np]) = ud4Sum2Count rR.1 by
      simp [ud4Sum2Count, np, List.map_append, List.sum_append]]
    calc ud4Sum2Count rR.1 ≤ ud4Sum2Count rL.1 + (homogExps n (r - d₀)).length := hR_s2.le
      _ ≤ (ud4Sum2Count ns + (homogExps n d₀).length) + (homogExps n (r - d₀)).length :=
          Nat.add_le_add_right hL_s2.le _
      _ ≤ (ud4Sum2Count ns + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) +
            Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) :=
          Nat.add_le_add (Nat.add_le_add_left hC1 _) hC2
      _ = ud4Sum2Count ns + 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by ring
  · rw [show ud4EdgeCount (rR.1 ++ [np]) = ud4EdgeCount rR.1 + 2 by
      simp [ud4EdgeCount, np, List.map_append, List.sum_append]]
    have h2 : 2 ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * 2 := Nat.le_mul_of_pos_left 2 hC_pos
    calc ud4EdgeCount rR.1 + 2
        = (ud4EdgeCount ns + (homogExps n d₀).length * (d₀ + 1) +
            (homogExps n (r - d₀)).length * (r - d₀ + 1)) + 2 := by rw [hR_ed, hL_ed]
      _ = ud4EdgeCount ns + ((homogExps n d₀).length * (d₀ + 1) +
            (homogExps n (r - d₀)).length * (r - d₀ + 1)) + 2 := by ring
      _ ≤ ud4EdgeCount ns + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) +
            Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * 2 :=
          Nat.add_le_add (Nat.add_le_add_left hprod_len _) h2
      _ = ud4EdgeCount ns + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4) := by ring

private theorem ud4AddDegs_spec {R : Type} [CommRing R] {n r u : ℕ} (hn : 1 ≤ n)
    (w : ℕ → ℕ → Bool → (Fin n → ℕ) → R) :
    ∀ (ds : List ℕ) (ns : List (UCircNode R n)),
      UD4PrefOk r ns → (∀ d₀ ∈ ds, 1 ≤ d₀ ∧ d₀ ≤ 2 * r / 3 ∧ 1 ≤ r - d₀ ∧ r - d₀ ≤ 2 * r / 3) →
      let res := ud4AddDegsForSlot n r u w ds ns
      let C := Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)
      (∃ e, res.1 = ns ++ e) ∧ ns.length ≤ res.1.length ∧ UD4PrefOk r res.1 ∧
      res.2.length = ds.length ∧ res.2.Nodup ∧
      (∀ p ∈ res.2, ns.length ≤ p ∧ p < res.1.length ∧ (ud4Depths res.1).getD p 0 = 3 ∧
        (ud4Degs res.1).getD p 0 = r ∧ ud4IntCount res.1 p = 0) ∧
      (∀ v < ns.length, ud4IntCount ns v = 0 → ud4IntCount res.1 v = 0) ∧
      (res.2.map fun p => (uEvalList res.1).getD p 0) = ds.map (fun d₀ =>
        ((homogExps n d₀).map fun f =>
          MvPolynomial.C (w u d₀ true f) * MvPolynomial.monomial (expToMonom f) 1).sum *
        ((homogExps n (r - d₀)).map fun f =>
          MvPolynomial.C (w u d₀ false f) * MvPolynomial.monomial (expToMonom f) 1).sum) ∧
      res.1.length ≤ ns.length + ds.length * (C * (r + 5)) ∧
      ud4Sum2Count res.1 ≤ ud4Sum2Count ns + ds.length * (2 * C) ∧
      ud4EdgeCount res.1 ≤ ud4EdgeCount ns + ds.length * (C * (r + 4))
  | [], ns, hok, _ => ⟨⟨[], by simp [ud4AddDegsForSlot]⟩, le_rfl, hok, rfl, List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ _ h => h, by simp [ud4AddDegsForSlot],
      by simp [ud4AddDegsForSlot], by simp [ud4AddDegsForSlot], by simp [ud4AddDegsForSlot]⟩
  | d₀ :: ds, ns, hok, hds => by
      have hd := hds d₀ List.mem_cons_self
      obtain ⟨⟨e1, he1⟩, h1_lt0, _, h1_ok, h1_dep, h1_deg, h1_ev, h1_ic0, h1_icold, h1_l, h1_s2, h1_ed⟩ :=
        ud4AddPair_spec hn (w u d₀ true) (w u d₀ false) ns hok hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
      set r1 := ud4AddPair n r d₀ (w u d₀ true) (w u d₀ false) ns
      obtain ⟨⟨e2, he2⟩, h2_le, h2_ok, h2_len, h2_nd, h2_p, h2_ic, h2_ev, h2_l, h2_s2, h2_ed⟩ :=
        ud4AddDegs_spec hn w ds r1.1 h1_ok fun x hx => hds x (List.mem_cons_of_mem d₀ hx)
      set r2 := ud4AddDegsForSlot n r u w ds r1.1
      have hr1_lt : r1.2 < r2.1.length := by omega
      have hr2_1 : (ud4AddDegsForSlot n r u w (d₀ :: ds) ns).1 = r2.1 := rfl
      have hr2_2 : (ud4AddDegsForSlot n r u w (d₀ :: ds) ns).2 = r1.2 :: r2.2 := rfl
      refine ⟨⟨e1 ++ e2, by rw [hr2_1, he2, he1, List.append_assoc]⟩, by rw [hr2_1]; omega,
        by rw [hr2_1]; exact h2_ok, by rw [hr2_2]; simp [h2_len],
        by rw [hr2_2, List.nodup_cons]; exact ⟨fun hm => by have := (h2_p _ hm).1; omega, h2_nd⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; rw [hr2_1]; rw [hr2_2] at hp; rcases List.mem_cons.mp hp with rfl | hp2
        · exact ⟨by omega, hr1_lt, by rw [he2, ud4Depths_append_left _ _ (by omega)]; exact h1_dep,
            by rw [he2, ud4Degs_append_left _ _ (by omega)]; exact h1_deg, h2_ic r1.2 (by omega) h1_ic0⟩
        · obtain ⟨ha, hb, hc, hd', he⟩ := h2_p p hp2; exact ⟨by omega, hb, hc, hd', he⟩
      · intro v hv hv0; rw [hr2_1]; exact h2_ic v (by omega) (h1_icold v hv hv0)
      · rw [hr2_1, hr2_2]; simp only [List.map_cons, List.cons.injEq]
        exact ⟨by rw [he2, uCircEvalWires_append_eq _ _ (by omega)]; exact h1_ev, h2_ev⟩
      · rw [hr2_1]; simp only [List.length_cons, Nat.add_mul, one_mul]
        calc r2.1.length ≤ r1.1.length + ds.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5)) := h2_l
          _ ≤ (ns.length + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5)) +
                ds.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5)) := Nat.add_le_add_right h1_l _
          _ = ns.length + (ds.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5)) +
                Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5)) := by ring
      · rw [hr2_1]; simp only [List.length_cons, Nat.add_mul, one_mul]
        calc ud4Sum2Count r2.1
            ≤ ud4Sum2Count r1.1 + ds.length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := h2_s2
          _ ≤ (ud4Sum2Count ns + 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) +
                ds.length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := Nat.add_le_add_right h1_s2 _
          _ = ud4Sum2Count ns + (ds.length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) +
                2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := by ring
      · rw [hr2_1]; simp only [List.length_cons, Nat.add_mul, one_mul]
        calc ud4EdgeCount r2.1
            ≤ ud4EdgeCount r1.1 +
                ds.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4)) := h2_ed
          _ ≤ (ud4EdgeCount ns + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4)) +
                ds.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4)) := Nat.add_le_add_right h1_ed _
          _ = ud4EdgeCount ns + (ds.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4)) +
                Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4)) := by ring

private theorem ud4AddSlots_spec {R : Type} [CommRing R] {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (w : ℕ → ℕ → Bool → (Fin n → ℕ) → R) :
    ∀ (m : ℕ) (ns : List (UCircNode R n)), UD4PrefOk r ns →
      let res := ud4AddSlots n r w m ns
      let C := Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)
      (∃ e, res.1 = ns ++ e) ∧ ns.length ≤ res.1.length ∧ UD4PrefOk r res.1 ∧
      res.2.Nodup ∧ (1 ≤ m → res.2 ≠ []) ∧ res.2.length ≤ m * r ∧
      (∀ p ∈ res.2, ns.length ≤ p ∧ p < res.1.length ∧ (ud4Depths res.1).getD p 0 = 3 ∧
        (ud4Degs res.1).getD p 0 = r ∧ ud4IntCount res.1 p = 0) ∧
      (∀ v < ns.length, ud4IntCount ns v = 0 → ud4IntCount res.1 v = 0) ∧
      (res.2.map fun p => (uEvalList res.1).getD p 0).sum =
        ((List.range m).map fun u => ((ud4ValidDegs r).map fun d₀ =>
          ((homogExps n d₀).map fun f =>
            MvPolynomial.C (w u d₀ true f) * MvPolynomial.monomial (expToMonom f) 1).sum *
          ((homogExps n (r - d₀)).map fun f =>
            MvPolynomial.C (w u d₀ false f) * MvPolynomial.monomial (expToMonom f) 1).sum).sum).sum ∧
      res.1.length ≤ ns.length + m * (3 * r ^ 2 * C) ∧
      ud4Sum2Count res.1 ≤ ud4Sum2Count ns + m * (2 * r * C) ∧
      ud4EdgeCount res.1 ≤ ud4EdgeCount ns + m * (3 * r ^ 2 * C)
  | 0, ns, hok => ⟨⟨[], by simp [ud4AddSlots]⟩, le_rfl, hok, List.nodup_nil, fun h => by omega,
      by simp [ud4AddSlots], fun _ h => absurd h List.not_mem_nil, fun _ _ h => h,
      by simp [ud4AddSlots], by simp [ud4AddSlots], by simp [ud4AddSlots], by simp [ud4AddSlots]⟩
  | m + 1, ns, hok => by
      obtain ⟨⟨e1, he1⟩, h1_le, h1_ok, h1_nd, _, h1_plen, h1_p, h1_ic, h1_ev, h1_l, h1_s2, h1_ed⟩ :=
        ud4AddSlots_spec hn hr w m ns hok
      set r1 := ud4AddSlots n r w m ns
      obtain ⟨⟨e2, he2⟩, h2_le, h2_ok, h2_len, h2_nd, h2_p, h2_ic, h2_ev, h2_l, h2_s2, h2_ed⟩ :=
        ud4AddDegs_spec hn w (ud4ValidDegs r) r1.1 h1_ok fun _ hd => mem_ud4ValidDegs_iff.mp hd
      set r2 := ud4AddDegsForSlot n r m w (ud4ValidDegs r) r1.1
      have hd_len := ud4ValidDegs_length_le r
      have hr2_1 : (ud4AddSlots n r w (m + 1) ns).1 = r2.1 := rfl
      have hr2_2 : (ud4AddSlots n r w (m + 1) ns).2 = r1.2 ++ r2.2 := rfl
      have hC_pos : 1 ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.choose_pos (by omega)
      have hr_mul : (ud4ValidDegs r).length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5)) ≤
          3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by
        calc (ud4ValidDegs r).length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5))
            ≤ r * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (3 * r)) :=
              Nat.mul_le_mul hd_len (Nat.mul_le_mul_left _ (by omega))
          _ = 3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by ring
      have hr_ed : (ud4ValidDegs r).length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4)) ≤
          3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by
        calc (ud4ValidDegs r).length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4))
            ≤ r * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (3 * r)) :=
              Nat.mul_le_mul hd_len (Nat.mul_le_mul_left _ (by omega))
          _ = 3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by ring
      have hr_s2 : (ud4ValidDegs r).length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) ≤
          2 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by
        calc (ud4ValidDegs r).length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3))
            ≤ r * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := Nat.mul_le_mul_right _ hd_len
          _ = 2 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by ring
      refine ⟨⟨e1 ++ e2, by rw [hr2_1, he2, he1, List.append_assoc]⟩, by rw [hr2_1]; omega,
        by rw [hr2_1]; exact h2_ok, ?_, ?_,
        by rw [hr2_2, List.length_append, h2_len, Nat.add_mul, one_mul]; exact Nat.add_le_add h1_plen hd_len,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr2_2, List.nodup_append]
        exact ⟨h1_nd, h2_nd, fun a ha b hb => by
          have := (h1_p a ha).2.1; have := (h2_p b hb).1; omega⟩
      · intro _; rw [hr2_2]; intro hemp
        have h0 := (List.append_eq_nil_iff.mp hemp).2
        have hlen0 : r2.2.length = 0 := by rw [h0]; rfl
        rw [h2_len] at hlen0; exact ud4ValidDegs_ne_nil hr (List.length_eq_zero_iff.mp hlen0)
      · intro p hp; rw [hr2_1]; rw [hr2_2] at hp; rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨ha, hb, hc, hd', he⟩ := h1_p p hp1
          exact ⟨by omega, by omega, by rw [he2, ud4Depths_append_left _ _ hb]; exact hc,
            by rw [he2, ud4Degs_append_left _ _ hb]; exact hd', h2_ic p hb he⟩
        · obtain ⟨ha, hb, hc, hd', he⟩ := h2_p p hp2; exact ⟨by omega, hb, hc, hd', he⟩
      · intro v hv hv0; rw [hr2_1]; exact h2_ic v (by omega) (h1_ic v hv hv0)
      · rw [hr2_1, hr2_2, List.map_append, List.sum_append, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        have hmap1 : (r1.2.map fun p => (uEvalList r2.1).getD p 0) =
            r1.2.map fun p => (uEvalList r1.1).getD p 0 :=
          List.map_congr_left fun p hp => by rw [he2, uCircEvalWires_append_eq _ _ (h1_p p hp).2.1]
        have h2s : (r2.2.map fun p => (uEvalList r2.1).getD p 0).sum =
            ((ud4ValidDegs r).map fun d₀ =>
              ((homogExps n d₀).map fun f =>
                MvPolynomial.C (w m d₀ true f) * MvPolynomial.monomial (expToMonom f) 1).sum *
              ((homogExps n (r - d₀)).map fun f =>
                MvPolynomial.C (w m d₀ false f) * MvPolynomial.monomial (expToMonom f) 1).sum).sum := by
          exact congrArg List.sum h2_ev
        rw [hmap1, h1_ev, h2s]
      · rw [hr2_1]; simp only [Nat.add_mul, one_mul]
        calc r2.1.length
            ≤ r1.1.length + (ud4ValidDegs r).length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 5)) := h2_l
          _ ≤ (ns.length + m * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3))) +
                3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.add_le_add h1_l hr_mul
          _ = ns.length + (m * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) +
                3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := by ring
      · rw [hr2_1]; simp only [Nat.add_mul, one_mul]
        calc ud4Sum2Count r2.1
            ≤ ud4Sum2Count r1.1 + (ud4ValidDegs r).length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := h2_s2
          _ ≤ (ud4Sum2Count ns + m * (2 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3))) +
                2 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.add_le_add h1_s2 hr_s2
          _ = ud4Sum2Count ns + (m * (2 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) +
                2 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := by ring
      · rw [hr2_1]; simp only [Nat.add_mul, one_mul]
        calc ud4EdgeCount r2.1
            ≤ ud4EdgeCount r1.1 +
                (ud4ValidDegs r).length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 4)) := h2_ed
          _ ≤ (ud4EdgeCount ns + m * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3))) +
                3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.add_le_add h1_ed hr_ed
          _ = ud4EdgeCount ns + (m * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) +
                3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := by ring

private theorem list_sum_map_eq_single_of_nodup {F : Type} [CommRing F] {n : ℕ} {α : Type} [DecidableEq α]
    (a : α) (f : α → MvPolynomial (Fin n) F) :
    ∀ ds : List α, ds.Nodup → a ∈ ds → (∀ d ∈ ds, d ≠ a → f d = 0) → (ds.map f).sum = f a
  | [], _, ha, _ => by cases ha
  | d :: ds, hnd, ha, hz => by
      rcases List.nodup_cons.mp hnd with ⟨hdn, hnd'⟩
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hrest : (ds.map f).sum = 0 := List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hz y (List.mem_cons_of_mem _ hy) fun h => hdn (h ▸ hy)
        rw [hrest, add_zero]
      · have hd0 : f d = 0 := hz d List.mem_cons_self fun h => hdn (h ▸ ha')
        rw [hd0, zero_add]; exact list_sum_map_eq_single_of_nodup a f ds hnd' ha'
          fun y hy => hz y (List.mem_cons_of_mem d hy)

private theorem ud4_depth_eq_4 (xs : List ℕ) (h4 : 4 ∈ xs) (hle : ∀ x ∈ xs, x ≤ 4) : xs.foldl max 0 = 4 := by
  suffices ∀ (ys : List ℕ) (acc : ℕ), acc ≤ 4 → (∀ y ∈ ys, y ≤ 4) → (4 ∈ ys ∨ acc = 4) → ys.foldl max acc = 4 from
    this xs 0 (by omega) hle (Or.inl h4)
  intro ys; induction ys with
  | nil => intro acc _ _ h; rcases h with h | h <;> simp_all
  | cons y ys ih =>
      intro acc ha hys hor; have hy4 := hys y List.mem_cons_self; simp only [List.foldl_cons]
      refine ih (max acc y) (max_le ha hy4) (fun z hz => hys z (List.mem_cons_of_mem y hz)) ?_
      rcases hor with hm | rfl
      · rcases List.mem_cons.mp hm with rfl | hm' <;> [exact Or.inr (by omega); exact Or.inl hm']
      · exact Or.inr (by omega)

/-- **Raz Propositions 2.9 and 5.3 (`univDepth4Graph_spec`):**
For all `1 ≤ n`, `3 ≤ r`, and `s₀ : ℕ`:
1. `univDepth4Graph n s₀ r` is in `InNormalDepth4Form` of degree `r` with
   `depth2SumEdges G ≤ 6 * (s₀ + 1) * r³ * C(n + ⌊2r/3⌋ - 1, ⌊2r/3⌋)` depth-2 `.sum` edges and
   `G.nodes.length, G.size ≤ 18 * (s₀ + 1) * r⁴ * C(n + ⌊2r/3⌋ - 1, ⌊2r/3⌋)`;
2. `gammaDepth4 hn r (univDepth4Graph n s₀ r)` is homogeneous of degree `2` with all integer
   coefficients in `{0, 1}`;
3. Every single-output well-formed circuit `Φ` of size `≤ s₀` computing a degree-`r` homogeneous
   polynomial satisfies
   `coeffIsoSingle hn r (Φ.toMvPolyVec 0) ∈ Set.range (gammaDepth4 hn r (univDepth4Graph n s₀ r)).evalAt`;
4. Conversely, every degree-`r` homogeneous `g` in the image is computed over `univDepth4Graph n s₀ r`. -/
theorem univDepth4Graph_spec {F : Type} [Field F] {n s₀ r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) :
    let G := univDepth4Graph n s₀ r
    let C := Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)
    InNormalDepth4Form G r ∧ depth2SumEdges G ≤ 6 * (s₀ + 1) * r ^ 3 * C ∧
    G.nodes.length ≤ 18 * (s₀ + 1) * r ^ 4 * C ∧ G.size ≤ 18 * (s₀ + 1) * r ^ 4 * C ∧
    ((∀ k, (gammaDepth4 (F := F) hn r G k).IsHomogeneous 2) ∧
     (∀ k (my : Fin (depth2SumEdges G) →₀ ℕ),
       (gammaDepth4 (F := ℤ) hn r G k).coeff my = 0 ∨
       (gammaDepth4 (F := ℤ) hn r G k).coeff my = 1)) ∧
    (∀ Φ : UArithCircuit F n 1, Φ.WellFormed = true → Φ.size ≤ s₀ →
      (Φ.toMvPolyVec 0).IsHomogeneous r →
      coeffIsoSingle hn r (Φ.toMvPolyVec 0) ∈ Set.range (PolyMap.evalAt (gammaDepth4 (F := F) hn r G))) ∧
    (∀ g : MvPolynomial (Fin n) F, g.IsHomogeneous r →
      coeffIsoSingle hn r g ∈ Set.range (PolyMap.evalAt (gammaDepth4 (F := F) hn r G)) →
      ∃ Ψ : UArithCircuit F n 1, Ψ.toGraph = G ∧ Ψ.toMvPolyVec 0 = g) := by
  let K := 3 * (s₀ + 1) * r ^ 2
  have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith
  let ΦZ := ud4Circ (R := ℤ) n s₀ r (fun _ _ _ _ => 1)
  let G := univDepth4Graph n s₀ r
  have hG_def : G = ΦZ.toGraph := rfl
  have hok0 : UD4PrefOk (R := ℤ) (n := n) r [] :=
    ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨_, _, hok, hnd, hne_fun, hplen, hp, _, _, hlen_le, hs2_le, hed_le⟩ :=
    ud4AddSlots_spec (R := ℤ) hn hr (fun _ _ _ _ => 1) K [] hok0
  set res := ud4AddSlots (R := ℤ) n r (fun _ _ _ _ => 1) K []
  have hne : res.2 ≠ [] := hne_fun hK1
  let nout : UCircNode ℤ n := ⟨.sum, res.2.map fun p => (p, (1 : ℤ))⟩
  have hΦZ_nodes : ΦZ.nodes = res.1 ++ [nout] := rfl
  have hG_nodes : G.nodes = ud4ToG ΦZ.nodes := rfl
  have hed_nout : ∀ q ∈ nout.edges, q.1 < res.1.length ∧ ud4IntCount res.1 q.1 = 0 := fun q hq => by
    simp only [nout, List.mem_map] at hq; rcases hq with ⟨p, hp', rfl⟩
    exact ⟨(hp p hp').2.1, (hp p hp').2.2.2.2⟩
  have hnd_nout : (nout.edges.map Prod.fst).Nodup := by simpa [nout, List.map_map, Function.comp_def] using hnd
  have hdep_out : (ud4Depths ΦZ.nodes).getD res.1.length 0 = 4 := by
    rw [hΦZ_nodes, ud4Depths_snoc]
    simp only [nout, UGraphNode.depthStep, List.map_map, Function.comp_def, List.map_id',
      List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    rw [ud4_foldl_max_const hne fun p hp' => (hp p hp').2.2.1]
  have hdeg_out : (ud4Degs ΦZ.nodes).getD res.1.length 0 = r := by
    rw [hΦZ_nodes, ud4Degs_snoc]
    simp only [nout, UGraphNode.syntacticDegStep, List.map_map, Function.comp_def, List.map_id']
    exact ud4_foldl_max_const hne fun p hp' => (hp p hp').2.2.2.1
  have hlayer_old : ∀ v < res.1.length, UD4LayerProp r ΦZ.nodes v := fun v hv =>
    ud4LayerProp_snoc_left r res.1 nout hok.1 hv (hok.2.1 v hv)
  have hWF : G.WellFormed = true := by
    simp only [hG_def, ΦZ, ud4Circ, UArithGraph.WellFormed, UArithCircuit.toGraph, Bool.and_eq_true,
      List.map_append, List.map_singleton, uGraphNodesValidFrom_append, uGraphNodesValidFrom, UGraphNode.valid,
      List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies]
    refine ⟨⟨by simpa [ud4ToG] using hok.1, ⟨⟨by simp, fun u hu => ?_⟩, trivial⟩⟩, fun _ => by simp⟩
    rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩
    simp only [List.length_map, Nat.zero_add]; change q.1 < res.1.length; exact (hed_nout q hq).1
  have hdepth4 : G.depth = 4 := by
    change (ud4Depths ΦZ.nodes).foldl max 0 = 4
    refine ud4_depth_eq_4 _ ?_ fun x hx => ?_
    · rw [← hdep_out, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [ud4Depths_len, hΦZ_nodes]; simp)]
      exact List.getElem_mem _
    · rcases List.mem_iff_getElem.mp hx with ⟨v, hv, rfl⟩
      let dlist := ud4Depths ΦZ.nodes
      have hxe : dlist[v]'hv = dlist.getD v 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
      change dlist[v]'hv ≤ 4; rw [hxe]; dsimp only [dlist]
      rw [ud4Depths_len, hΦZ_nodes, List.length_append, List.length_singleton] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · have hl := hlayer_old v hlt; dsimp only [UD4LayerProp] at hl
        rw [show ΦZ.nodes[v]? = some (res.1[v]'hlt) from by simp [hΦZ_nodes, List.getElem?_append_left hlt]] at hl
        rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · exact hdep_out.le
  have hg_mem : ∀ {nd}, nd ∈ G.nodes → (∃ v, ∃ (hlt : v < res.1.length), nd = ⟨(res.1[v]'hlt).kind,
      (res.1[v]'hlt).edges.map Prod.fst⟩ ∧ UD4LayerProp r ΦZ.nodes v ∧ ΦZ.nodes[v]? = some (res.1[v]'hlt)) ∨
      nd = ⟨nout.kind, nout.edges.map Prod.fst⟩ := fun hnd => by
    simp only [hG_nodes, ud4ToG, List.mem_map] at hnd; rcases hnd with ⟨nd0, hnd0, rfl⟩
    rcases List.mem_iff_getElem.mp hnd0 with ⟨v, hv, hveq⟩
    simp only [hΦZ_nodes, List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · have hnd_eq : nd0 = res.1[v]'hlt := by rw [← hveq]; simp [hΦZ_nodes, List.getElem_append_left hlt]
      exact Or.inl ⟨v, hlt, by rw [hnd_eq], hlayer_old v hlt, by simp [hΦZ_nodes, List.getElem?_append_left hlt]⟩
    · exact Or.inr (by rw [← hveq]; simp [hΦZ_nodes])
  have hhom : G.IsHomogOfDeg r := by
    refine ⟨fun nd hnd hks => ?_, fun _ => hdeg_out⟩
    rcases hg_mem hnd with ⟨v, _, rfl, hl, hnv⟩ | rfl
    · dsimp only [UD4LayerProp] at hl; rw [hnv] at hl
      rcases hl with ⟨_, _, hk⟩ | ⟨_, hk, _⟩ | ⟨_, _, _, ⟨d0, hd0⟩, _⟩ | ⟨_, hk, _⟩
      · simp [hk] at hks
      · simp [hk] at hks
      · exact ⟨d0, fun u hu => by rcases List.mem_map.mp hu with ⟨p, hp', rfl⟩; exact hd0 p hp'⟩
      · simp [hk] at hks
    · exact ⟨r, fun u hu => by
        rcases List.mem_map.mp hu with ⟨p, hp', rfl⟩
        rcases List.mem_map.mp (by simpa [nout] using hp') with ⟨w, hw, rfl⟩
        change (ud4Degs ΦZ.nodes).getD w 0 = r
        rw [hΦZ_nodes, ud4Degs_append_left _ _ (hp w hw).2.1]; exact (hp w hw).2.2.2.1⟩
  have hin4 : InNormalDepth4Form G r := by
    refine ⟨hWF, hr, hhom, hdepth4, fun nd hnd => ?_, fun v hv => ?_, hdep_out, fun v hv nd hnd => ?_⟩
    · rcases hg_mem hnd with ⟨_, _, rfl, hl, hnv⟩ | rfl
      · dsimp only [UD4LayerProp] at hl; rw [hnv] at hl
        rcases hl with ⟨_, _, hk⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;> simp [hk]
      · simp [nout]
    · rw [UArithGraph.sumOutCount, hG_nodes, ud4ToG]; simp only [List.map_map, Function.comp_def]
      change ud4IntCount ΦZ.nodes v + _ ≤ 1
      rw [hG_nodes, ud4ToG, List.length_map, hΦZ_nodes, List.length_append, List.length_singleton] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · have hout0 : ((List.finRange 1).filter fun j => G.outputs j = v) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp only [decide_eq_true_eq]; change ¬ (res.1.length = v); omega
        rw [hout0, List.length_nil, add_zero, hΦZ_nodes, ud4IntCount_append]
        have hic1 : ud4IntCount [nout] v = (nout.edges.map Prod.fst).count v := by simp [ud4IntCount]
        rw [hic1]; by_cases hmem : v ∈ nout.edges.map Prod.fst
        · rcases List.mem_map.mp hmem with ⟨p, h, rfl⟩
          rw [(hed_nout p h).2, zero_add, hnd_nout.count]; simp [hmem]
        · rw [List.count_eq_zero.mpr hmem, add_zero]; exact hok.2.2 v hlt
      · rw [hΦZ_nodes, ud4IntCount_append, ud4IntCount_eq_zero_ge 0 res.1 hok.1 res.1.length (by omega), zero_add]
        have hnm : res.1.length ∉ nout.edges.map Prod.fst := fun hm => by
          rcases List.mem_map.mp hm with ⟨p, h, hpe⟩; have := (hed_nout p h).1; omega
        simp only [ud4IntCount, List.map_singleton, List.sum_singleton, List.count_eq_zero.mpr hnm, zero_add]
        exact (List.length_filter_le _ _).trans (by simp)
    · simp only [hG_nodes, ud4ToG, List.length_map, hΦZ_nodes, List.length_append, List.length_singleton] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · simp only [hG_nodes, ud4ToG, hΦZ_nodes, List.getElem?_map, List.getElem?_append_left hlt,
          Option.map_eq_some_iff] at hnd
        rcases hnd with ⟨nd0, hnd0, rfl⟩; have hl := hlayer_old v hlt; dsimp only [UD4LayerProp] at hl
        rw [show ΦZ.nodes[v]? = some nd0 from by simpa [hΦZ_nodes, List.getElem?_append_left hlt] using hnd0] at hl
        rcases hl with ⟨a, b⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, _, e⟩ | ⟨a, b, c, d⟩
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr (Or.inl ⟨a, b, by simpa [ne_eq, List.map_eq_nil_iff] using c, d,
            fun u hu => by rcases List.mem_map.mp hu with ⟨p, h, rfl⟩; exact e p h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, b, by simpa [ne_eq, List.map_eq_nil_iff] using c,
            fun u hu => by rcases List.mem_map.mp hu with ⟨p, h, rfl⟩; exact e p h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by simpa using c,
            fun u hu => by rcases List.mem_map.mp hu with ⟨p, h, rfl⟩; exact d p h⟩)))
      · have hnd_eq : nd = ⟨nout.kind, nout.edges.map Prod.fst⟩ := by
          simp only [hG_nodes, ud4ToG, hΦZ_nodes, List.getElem?_map, List.getElem?_append_right le_rfl,
            Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hnd
          exact hnd.symm
        subst hnd_eq
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hdep_out, rfl, rfl, by simp [nout, hne], fun u hu => ?_⟩)))
        simp only [nout, List.mem_map] at hu; rcases hu with ⟨p, ⟨w, hw, rfl⟩, rfl⟩
        change (ud4Depths ΦZ.nodes).getD w 0 = 3
        rw [hΦZ_nodes, ud4Depths_append_left _ _ (hp w hw).2.1]; exact (hp w hw).2.2.1
  have hC_pos : 1 ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.choose_pos (by omega)
  have hd2_le : depth2SumEdges G ≤ 6 * (s₀ + 1) * r ^ 3 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by
    have heq_sum2 : depth2SumEdges G ≤ ud4Sum2Count res.1 := by
      have hterm : ∀ u : ℕ, (match G.nodes[u]? with
          | some (nd : UGraphNode n) =>
              if nd.kind = UNodeKind.sum ∧ G.nodeDepths.getD u 0 = 2 then nd.children.length else 0
          | none => 0) ≤
          match res.1[u]? with
          | some (nd : UCircNode ℤ n) => if nd.kind = UNodeKind.sum then nd.edges.length else 0
          | none => 0 := fun u => by
        by_cases hu : u < res.1.length
        · have hnd_g : G.nodes[u]? = some ⟨(res.1[u]'hu).kind, (res.1[u]'hu).edges.map Prod.fst⟩ := by
            rw [hG_nodes, hΦZ_nodes, ud4ToG, List.map_append, List.getElem?_append_left (by simp [hu]),
              List.getElem?_map, List.getElem?_eq_getElem hu]; rfl
          rw [hnd_g, List.getElem?_eq_getElem hu]; dsimp only
          simp only [List.length_map]; split_ifs with h1 h2 <;> first | omega | exact absurd h1.1 h2
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hu)]
          by_cases heq : u = res.1.length
          · subst heq; have hnd_g : G.nodes[res.1.length]? = some ⟨nout.kind, nout.edges.map Prod.fst⟩ := by
              simp [hG_nodes, ud4ToG, hΦZ_nodes, List.map_append]
            rw [hnd_g]; have hd4 : G.nodeDepths.getD res.1.length 0 = 4 := hdep_out; rw [hd4]; simp
          · have hge : G.nodes.length ≤ u := by simp [hG_nodes, ud4ToG, hΦZ_nodes]; omega
            rw [List.getElem?_eq_none hge]
      have hlist : ∀ (xs : List (UCircNode ℤ n)),
          ((List.range xs.length).map fun u => match xs[u]? with
            | some (nd : UCircNode ℤ n) => if nd.kind = UNodeKind.sum then nd.edges.length else 0 | none => 0).sum =
            ud4Sum2Count xs := by
        intro xs; induction xs using List.reverseRecOn with
        | nil => simp [ud4Sum2Count]
        | append_singleton xs x ih =>
            rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            have hleft : ((List.range xs.length).map fun u =>
                let ys := xs ++ [x]
                match ys[u]? with
                | some (nd : UCircNode ℤ n) => if nd.kind = UNodeKind.sum then nd.edges.length else 0
                | none => 0) =
                (List.range xs.length).map fun u => match xs[u]? with
                  | some (nd : UCircNode ℤ n) => if nd.kind = UNodeKind.sum then nd.edges.length else 0
                  | none => 0 :=
              List.map_congr_left fun u hu => by
                dsimp only; rw [List.getElem?_append_left (List.mem_range.mp hu)]
            rw [hleft, ih, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            simp [ud4Sum2Count, List.map_append, List.sum_append]
      have hsum_le : ∀ (m : ℕ) (f g : ℕ → ℕ), (∀ u < m, f u ≤ g u) →
          ((List.range m).map f).sum ≤ ((List.range m).map g).sum := fun m f g hfg => by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            exact Nat.add_le_add (ih fun u hu => hfg u (Nat.lt_succ_of_lt hu)) (hfg m (Nat.lt_succ_self m))
      have hsplit : G.nodes.length = res.1.length + 1 := by simp [hG_nodes, ud4ToG, hΦZ_nodes]
      dsimp only [depth2SumEdges, depth2SumEdgeOffset]
      rw [hsplit, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hlast : (match G.nodes[res.1.length]? with
          | some (nd : UGraphNode n) =>
              if nd.kind = UNodeKind.sum ∧ G.nodeDepths.getD res.1.length 0 = 2 then nd.children.length else 0
          | none => 0) = 0 := by
        have hnd_g : G.nodes[res.1.length]? = some ⟨nout.kind, nout.edges.map Prod.fst⟩ := by
          simp [hG_nodes, ud4ToG, hΦZ_nodes, List.map_append]
        have hd4 : G.nodeDepths.getD res.1.length 0 = 4 := hdep_out
        rw [hnd_g]; dsimp only; rw [hd4]; simp
      rw [hlast, add_zero]
      exact (hsum_le res.1.length _ _ fun u _ => hterm u).trans (hlist res.1).le
    have h0 : ud4Sum2Count ([] : List (UCircNode ℤ n)) = 0 := rfl
    rw [h0, zero_add] at hs2_le
    refine heq_sum2.trans (hs2_le.trans ?_)
    dsimp only [K]; rw [show 3 * (s₀ + 1) * r ^ 2 * (2 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) =
      6 * (s₀ + 1) * r ^ 3 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) by ring]
  have hnodes_le : G.nodes.length ≤ 18 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by
    rw [hG_nodes, ud4ToG, List.length_map, hΦZ_nodes, List.length_append, List.length_singleton]
    have h0 : ([] : List (UCircNode ℤ n)).length = 0 := rfl
    have hr4 : 1 ≤ r ^ 4 := Nat.one_le_pow 4 r (by omega)
    have h1 : 1 ≤ (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s₀) hr4) hC_pos
    rw [h0, zero_add] at hlen_le
    have hK9 : K * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) =
        9 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by dsimp only [K]; ring
    calc res.1.length + 1 ≤ K * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) + 1 :=
          Nat.add_le_add_right hlen_le 1
      _ = 9 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) + 1 := by rw [hK9]
      _ ≤ 9 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) +
            (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.add_le_add_left h1 _
      _ = 10 * ((s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := by ring
      _ ≤ 18 * ((s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := Nat.mul_le_mul_right _ (by decide)
      _ = 18 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by ring
  have hsize_le : G.size ≤ 18 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by
    have hge : G.size = ud4EdgeCount ΦZ.nodes := by
      simp [UArithGraph.size, hG_nodes, ud4ToG, ud4EdgeCount, List.map_map, Function.comp_def]
    rw [hge, hΦZ_nodes, show ud4EdgeCount (res.1 ++ [nout]) = ud4EdgeCount res.1 + res.2.length by
      simp [ud4EdgeCount, nout, List.map_append, List.sum_append]]
    have hr3_4 : r ^ 3 ≤ r ^ 4 := by
      calc r ^ 3 = r ^ 3 * 1 := by ring
        _ ≤ r ^ 3 * r := Nat.mul_le_mul_left _ (by omega)
        _ = r ^ 4 := by ring
    have h1 : K * r ≤ 3 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by
      dsimp only [K]
      calc 3 * (s₀ + 1) * r ^ 2 * r = 3 * (s₀ + 1) * r ^ 3 * 1 := by ring
        _ ≤ 3 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hr3_4) hC_pos
    have h0 : ud4EdgeCount ([] : List (UCircNode ℤ n)) = 0 := rfl
    rw [h0, zero_add] at hed_le
    have hK9 : K * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) =
        9 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by dsimp only [K]; ring
    calc ud4EdgeCount res.1 + res.2.length
        ≤ K * (3 * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) + K * r := Nat.add_le_add hed_le hplen
      _ ≤ 9 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) +
            3 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.add_le_add hK9.le h1
      _ = 12 * ((s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := by ring
      _ ≤ 18 * ((s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)) := Nat.mul_le_mul_right _ (by decide)
      _ = 18 * (s₀ + 1) * r ^ 4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := by ring
  refine ⟨hin4, hd2_le, hnodes_le, hsize_le, gammaDepth4_normalDepth4_spec (F := F) hn _ hin4, ?_, fun g hg hm => ?_⟩
  · intro Φ hWF hΦ_sz hhom
    obtain ⟨ts, hts_ne, hts_len, hts_ok, hts_sum⟩ := raz_prop_2_7_pair_decomp hr hn Φ hWF hhom
    let w : ℕ → ℕ → Bool → (Fin n → ℕ) → F := fun u d₀ side f =>
      if h : u < ts.length then
        let t := ts[u]'h
        if d₀ = t.2.2 then (if side then t.1 else t.2.1).coeff (expToMonom f) else 0
      else 0
    let Ψ := ud4Circ (R := F) n s₀ r w
    have hΨ_gr : Ψ.toGraph = G := ud4Circ_toGraph n s₀ r w
    have hslots := (ud4AddSlots_spec hn hr w K [] ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩)
    set resF := ud4AddSlots n r w K []
    have hu_ev : ∀ u < K,
        ((ud4ValidDegs r).map fun d₀ =>
          ((homogExps n d₀).map fun f =>
            MvPolynomial.C (w u d₀ true f) * MvPolynomial.monomial (expToMonom f) 1).sum *
          ((homogExps n (r - d₀)).map fun f =>
            MvPolynomial.C (w u d₀ false f) * MvPolynomial.monomial (expToMonom f) 1).sum).sum =
        if h : u < ts.length then (ts[u]'h).1 * (ts[u]'h).2.1 else 0 := fun u _ => by
      by_cases hu : u < ts.length
      · simp only [hu, ↓reduceDIte]; set t := ts[u]'hu; have ht := hts_ok t (List.getElem_mem hu)
        have hm := mem_ud4ValidDegs_iff.mpr ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
        rw [list_sum_map_eq_single_of_nodup t.2.2 _ (ud4ValidDegs r) (ud4ValidDegs_nodup r) hm]
        · have hL_ev : (fun f => MvPolynomial.C (w u t.2.2 true f) * MvPolynomial.monomial (expToMonom f) 1) =
              fun f => MvPolynomial.C (t.1.coeff (expToMonom f)) * MvPolynomial.monomial (expToMonom f) 1 := by
            funext f; simp [w, hu, t]
          have hR_ev : (fun f => MvPolynomial.C (w u t.2.2 false f) * MvPolynomial.monomial (expToMonom f) 1) =
              fun f => MvPolynomial.C (t.2.1.coeff (expToMonom f)) * MvPolynomial.monomial (expToMonom f) 1 := by
            funext f; simp [w, hu, t]
          rw [hL_ev, hR_ev, sum_homogExps_monomial hn t.1 ht.2.2.2.2.1,
            sum_homogExps_monomial hn t.2.1 ht.2.2.2.2.2]
        · intro d₀ _ hdne
          have hL0 : ((homogExps n d₀).map fun f =>
              MvPolynomial.C (w u d₀ true f) * MvPolynomial.monomial (expToMonom f) 1).sum = 0 :=
            List.sum_eq_zero fun x hx => by
              rcases List.mem_map.mp hx with ⟨f, _, rfl⟩; simp [w, hu, t, hdne]
          rw [hL0, zero_mul]
      · simp only [hu, ↓reduceDIte]
        exact List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨d₀, _, rfl⟩
          have hL0 : ((homogExps n d₀).map fun f =>
              MvPolynomial.C (w u d₀ true f) * MvPolynomial.monomial (expToMonom f) 1).sum = 0 :=
            List.sum_eq_zero fun y hy => by
              rcases List.mem_map.mp hy with ⟨f, _, rfl⟩; simp [w, hu]
          rw [hL0, zero_mul]
    have hK_ts : ts.length ≤ K := by
      dsimp only [K]
      exact hts_len.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hΦ_sz 1)))
    have hrange_sum : ((List.range K).map fun u => if h : u < ts.length then (ts[u]'h).1 * (ts[u]'h).2.1 else 0).sum =
        (ts.map fun t => t.1 * t.2.1).sum := by
      have hm_eq : ∀ (m : ℕ), m ≤ ts.length →
          ((List.range m).map fun u => if h : u < ts.length then (ts[u]'h).1 * (ts[u]'h).2.1 else 0).sum =
          ((ts.take m).map fun t => t.1 * t.2.1).sum := fun m => by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hm1
            have hmlt : m < ts.length := by omega
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            simp only [hmlt, ↓reduceDIte]
            rw [List.take_succ_eq_append_getElem hmlt, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, ih (by omega)]
      have hsplit : List.range K = List.range ts.length ++ (List.range (K - ts.length)).map (ts.length + ·) := by
        rw [← List.range_add, Nat.add_sub_cancel' hK_ts]
      rw [hsplit, List.map_append, List.sum_append, hm_eq ts.length le_rfl, List.take_length]
      have hzero : (((List.range (K - ts.length)).map (ts.length + ·)).map fun u =>
          if h : u < ts.length then (ts[u]'h).1 * (ts[u]'h).2.1 else 0).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          rcases List.mem_map.mp hu with ⟨k, _, rfl⟩; simp [show ¬ (ts.length + k < ts.length) by omega]
      rw [hzero, add_zero]
    have hΨ_ev : Ψ.toMvPolyVec 0 = Φ.toMvPolyVec 0 := by
      change (uEvalList (resF.1 ++ [⟨.sum, resF.2.map fun p => (p, (1 : F))⟩])).getD resF.1.length 0 = _
      rw [uEvalList_snoc_self]; simp only [UCircNode.evalStep, List.map_map, Function.comp_def, map_one, one_mul]
      rw [hslots.2.2.2.2.2.2.2.2.1]
      have hmap : ((List.range K).map fun u => ((ud4ValidDegs r).map fun d₀ =>
          ((homogExps n d₀).map fun f =>
            MvPolynomial.C (w u d₀ true f) * MvPolynomial.monomial (expToMonom f) 1).sum *
          ((homogExps n (r - d₀)).map fun f =>
            MvPolynomial.C (w u d₀ false f) * MvPolynomial.monomial (expToMonom f) 1).sum).sum) =
          (List.range K).map fun u => if h : u < ts.length then (ts[u]'h).1 * (ts[u]'h).2.1 else 0 :=
        List.map_congr_left fun u hu => hu_ev u (List.mem_range.mp hu)
      rw [hmap, hrange_sum, hts_sum]
    exact (gammaDepth4_mem_image_iff hn G hin4 hhom).mpr ⟨Ψ, hΨ_gr, hΨ_ev⟩
  · exact (gammaDepth4_mem_image_iff hn G hin4 hg).mp hm

end UnivDepth4GraphProp29And53

section ValiantContrast

/-- **Contrast with Valiant's (1976) Universal Boolean Circuit (`valiant76_contrasted_with_raz10`):**
While Valiant's universal Boolean circuit `universalCircuitFor n s` achieves `O((s + n) log(s + n))`
gate count (`valiant76_universal_circuit_size_bound`) with matching `Ω(s log s)` program-bit and
gate-count lower bounds (`universal_circuit_size_lower_bound`) by rewiring switching/MUX topology
via Boolean program bits `Fin (ucProgBits k) → Bool`, Raz's arithmetic universal circuit-graphs use
fixed topology (`univHomogGraph` and `univDepth4Graph`) and encode arbitrary degree-`r` / size-`s₀`
circuits purely through continuous field weights on `.sum` edges (`gammaGraph` of degree `2 * r - 1`
with integer `{0, …, (3 * r)!}` coefficients, and `gammaDepth4` of degree `2` with `{0, 1}`
coefficients). -/
theorem valiant76_contrasted_with_raz10 {F : Type} [Field F] {n s₀ r : ℕ}
    (hn : 1 ≤ n) (hr : 3 ≤ r) :
    ((PNP.Valiant76UniversalCircuitTheorem.universalCircuitFor n s₀).size ≤
      3840 * (s₀ + n) * Nat.log2 (s₀ + n + 2) + 240 ∧
     (∀ C : PNP.Valiant76BenesSwitchNetworkCore.BoolCircuit n, C.size ≤ s₀ →
       ∃ prog : Fin (PNP.Valiant76UniversalCircuitTheorem.ucProgBits
           (Nat.log2 (n + 3 * s₀) + 1)) → Bool,
         ∀ x : Fin n → Bool,
           (PNP.Valiant76UniversalCircuitTheorem.universalCircuitFor n s₀).eval
             (PNP.Valiant76UniversalCircuitTheorem.combineInputs x prog) = C.eval x) ∧
     (∀ (k P : ℕ) (_hk : 1 ≤ k)
       (U : PNP.Valiant76BenesSwitchNetworkCore.BoolCircuit (2 * k + P)),
       (∀ C : PNP.Valiant76BenesSwitchNetworkCore.BoolCircuit (2 * k), C.size ≤ 8 * 2 ^ k →
         ∃ p : Fin P → Bool, ∀ x : Fin (2 * k) → Bool,
           U.eval (PNP.Valiant76UniversalCircuitTheorem.combineInputs x p) = C.eval x) →
       (k - 1) * 2 ^ (k - 1) ≤ P ∧ (k - 1) * 2 ^ (k - 1) ≤ 2 * U.size + 1)) ∧
    ((∀ k, (gammaGraph (F := F) hn r (univHomogGraph n s₀ r) k).IsHomogeneous (2 * r - 1)) ∧
     (∀ Φ : UArithCircuit F n n, Φ.WellFormed = true → Φ.size ≤ s₀ →
       (∀ j : Fin n, (Φ.toMvPolyVec j).IsHomogeneous r) →
       coeffIsoVec hn r Φ.toMvPolyVec ∈
         Set.range (PolyMap.evalAt (gammaGraph (F := F) hn r (univHomogGraph n s₀ r))))) ∧
    ((∀ k, (gammaDepth4 (F := F) hn r (univDepth4Graph n s₀ r) k).IsHomogeneous 2) ∧
     (∀ Φ : UArithCircuit F n 1, Φ.WellFormed = true → Φ.size ≤ s₀ →
       (Φ.toMvPolyVec 0).IsHomogeneous r →
       coeffIsoSingle hn r (Φ.toMvPolyVec 0) ∈
         Set.range (PolyMap.evalAt (gammaDepth4 (F := F) hn r (univDepth4Graph n s₀ r))))) := by
  have huh := univHomogGraph_spec (F := F) (n := n) (s₀ := s₀) (r := r) hn (by omega)
  have hud := univDepth4Graph_spec (F := F) (n := n) (s₀ := s₀) (r := r) hn hr
  refine ⟨⟨PNP.Valiant76UniversalCircuitTheorem.valiant76_universal_circuit_size_bound n s₀,
      fun C hC => PNP.Valiant76UniversalCircuitTheorem.valiant76_universal_circuit_for_simulates
        n s₀ C hC,
      fun k P hk U hu => PNP.Valiant76UniversalCircuitTheorem.universal_circuit_size_lower_bound
        hk U hu⟩,
    ⟨huh.2.2.2.2.1.1, huh.2.2.2.2.2.1⟩, ⟨hud.2.2.2.2.1.1, hud.2.2.2.2.2.1⟩⟩

end ValiantContrast

end PNP.Raz10UniversalDepth4Parametrization

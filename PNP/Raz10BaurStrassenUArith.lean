/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz10CutObstructionAndNormalForms
import PNP.VSBRDepthReductionCore
import PNP.IdealProofSystemAndValiant

/-!
# Depth-Preserving Baur–Strassen Gradient & `AlgCircuit` Bridge on `UArithCircuit`

This module develops the depth-preserving reverse-mode automatic differentiation
(**Baur–Strassen 1983**, *"The complexity of partial derivatives"*, *Theoretical Computer Science*
22(3):317–330, `doi:10.1016/0304-3975(83)90110-X`) and product-fanin binarization infrastructure on
the unbounded-fanin edge-weighted arithmetic circuits `UArithCircuit` used in **Ran Raz (2010)**,
*"Elusive Functions and Lower Bounds for Arithmetic Circuits"*, *Theory of Computing* 6(7):135–177,
`doi:10.4086/toc.2010.v006a007`:

1. **Wire Evaluation & Edge Accounting Helpers:** Monomorphic `MvPolynomial` wire-evaluation
   invariants (`uWirePoly`, `uWirePoly_append_left`, `uWirePoly_getD_eq_step`, `uCircEvalStep_sum`,
   `uCircEvalStep_prod`, `uTotalEdges`, `uCirc_size_eq_uTotalEdges`, `uGraphNodesValidFrom_iff`).
2. **Binary-Product Depth-Preserving Baur–Strassen (`uCircGradBinary`, `uCircGradBinary_spec`):**
   Given a single-output `UArithCircuit R N 1` of size `E`, depth `D`, and `maxProdFanin ≤ 2`,
   constructs a multi-output circuit of size `≤ 5 * E`, depth `≤ 3 * D`, and `maxProdFanin ≤ 2`
   computing `(f, ∂f/∂x_0, …, ∂f/∂x_{N-1})` simultaneously over any commutative ring `R`.
3. **Balanced Product Binarization & General Baur–Strassen (`uCircBinarizeProd`,
   `uCircBinarizeProd_spec`, `uCircGradGeneral`, `uCircGradGeneral_spec`):**
   Replaces every product gate of fanin `≤ B` with a balanced binary product tree, achieving
   `size ≤ 2 * E`, `depth ≤ ceilLog2 (max 2 B) * D`, and combining with `uCircGradBinary` to give
   a general-fanin gradient circuit of size `≤ 10 * E` and depth `≤ 3 * ceilLog2 (max 2 B) * D`.
4. **Standard `AlgCircuit` Embedding (`uCircOfAlgCircuit`, `uCircOfAlgCircuit_spec`):**
   Unconditionally translates every `AlgCircuit R N` into a well-formed binary-product
   `UArithCircuit R N 1` of size `≤ 2 * C.size` computing the identical polynomial.
-/

namespace PNP.Raz10BaurStrassenUArith

open MvPolynomial
open scoped BigOperators
open PNP.Raz10CutObstructionAndNormalForms
open PNP.VSBRDepthReduction
open PNP.IdealProofSystem

/-! ## Section 1: Depth-Preserving Baur-Strassen Reverse Gradient on Unbounded-Fanin Circuits -/

section DepthPreservingBaurStrassen

private theorem foldl_max_eq_max_of_le (xs : List ℕ) (a : ℕ) :
    xs.foldl max a = max a (xs.foldl max 0) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (max a x), ih (max 0 x), Nat.zero_max, max_assoc]

private theorem foldl_max_le_iff {xs : List ℕ} {a B : ℕ} :
    xs.foldl max a ≤ B ↔ a ≤ B ∧ ∀ x ∈ xs, x ≤ B := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem uGraphNode_depthStep_le {n : ℕ} (ds : List ℕ) (nd : UGraphNode n) (B : ℕ)
    (h : nd.children.isEmpty = false → (nd.kind = .sum ∨ nd.kind = .prod) →
      1 + nd.children.foldl (fun acc u => max acc (ds.getD u 0)) 0 ≤ B) :
    nd.depthStep ds ≤ B := by
  unfold UGraphNode.depthStep
  cases he : nd.children.isEmpty with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk : nd.kind with
      | constOne => simp
      | var _ => simp
      | sum => exact h he (Or.inl hk)
      | prod => exact h he (Or.inr hk)

private theorem list_foldl_max_getD_le (ds : List ℕ) (us : List ℕ) (B : ℕ)
    (h : ∀ u ∈ us, ds.getD u 0 ≤ B) :
    us.foldl (fun acc u => max acc (ds.getD u 0)) 0 ≤ B := by
  have hgen : ∀ a, a ≤ B → us.foldl (fun acc u => max acc (ds.getD u 0)) a ≤ B := by
    induction us with
    | nil => intro a ha; exact ha
    | cons u us ih =>
        intro a ha
        simp only [List.foldl_cons]
        exact ih (fun v hv => h v (List.mem_cons_of_mem u hv)) (max a (ds.getD u 0))
          (max_le ha (h u List.mem_cons_self))
  exact hgen 0 (Nat.zero_le _)

private theorem le_list_foldl_max_getD (ds : List ℕ) (us : List ℕ) {u : ℕ} (hu : u ∈ us) :
    ds.getD u 0 ≤ us.foldl (fun acc v => max acc (ds.getD v 0)) 0 := by
  have hmono : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl (fun acc v => max acc (ds.getD v 0)) b := by
    intro l
    induction l with
    | nil => intro b; exact le_rfl
    | cons y ys ihy => intro b; simp only [List.foldl_cons]; exact le_trans (le_max_left b _) (ihy _)
  have hmem : ∀ (l : List ℕ) (a : ℕ), u ∈ l → ds.getD u 0 ≤ l.foldl (fun acc v => max acc (ds.getD v 0)) a := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons w ws ih =>
        intro a h
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp h with rfl | hws
        · exact le_trans (le_max_right a _) (hmono ws _)
        · exact ih _ hws
  exact hmem us 0 hu

/-- Characterization of `uGraphNodesValidFrom k ns = true` via index-wise child bounds and leaf emptiness. -/
theorem uGraphNodesValidFrom_iff {n : ℕ} (ns : List (UGraphNode n)) (k : ℕ) :
    uGraphNodesValidFrom k ns = true ↔
      ∀ (j : ℕ) (hj : j < ns.length), (ns[j]).valid (k + j) = true := by
  induction ns generalizing k with
  | nil => simp [uGraphNodesValidFrom]
  | cons nd ns ih =>
      simp only [uGraphNodesValidFrom, Bool.and_eq_true, ih (k + 1)]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ j =>
            have hj' : j < ns.length := Nat.lt_of_succ_lt_succ hj
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest j hj'
      · intro hall
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hall (j + 1) (Nat.succ_lt_succ hj)

private theorem uGraphNodesValidFrom_append {n : ℕ} (ns₁ ns₂ : List (UGraphNode n)) (k : ℕ) :
    uGraphNodesValidFrom k (ns₁ ++ ns₂) = true ↔
      uGraphNodesValidFrom k ns₁ = true ∧ uGraphNodesValidFrom (k + ns₁.length) ns₂ = true := by
  induction ns₁ generalizing k with
  | nil => simp [uGraphNodesValidFrom]
  | cons nd ns₁ ih =>
      simp only [List.cons_append, uGraphNodesValidFrom, Bool.and_eq_true, ih (k + 1),
        List.length_cons, Nat.add_assoc, Nat.add_comm 1 ns₁.length, and_assoc]

private theorem uGraphNodesValidFrom_snoc {n : ℕ} (ns : List (UGraphNode n)) (nd : UGraphNode n) :
    uGraphNodesValidFrom 0 (ns ++ [nd]) = true ↔
      uGraphNodesValidFrom 0 ns = true ∧ nd.valid ns.length = true := by
  rw [uGraphNodesValidFrom_append]
  simp [uGraphNodesValidFrom]

private theorem uGraphNodeDepths_foldl_len {n : ℕ} (ns : List (UGraphNode n)) (acc : List ℕ) :
    (ns.foldl (fun ds nd => ds ++ [nd.depthStep ds]) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => simp
  | cons nd ns ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem uGraphNodeDepths_foldl_prefix {n : ℕ} (ns : List (UGraphNode n)) (acc : List ℕ) :
    ∃ ext, ns.foldl (fun ds nd => ds ++ [nd.depthStep ds]) acc = acc ++ ext := by
  induction ns generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons nd ns ih =>
      simp only [List.foldl_cons]
      obtain ⟨ext, hext⟩ := ih (acc ++ [nd.depthStep acc])
      exact ⟨nd.depthStep acc :: ext, by simpa [List.append_assoc] using hext⟩

private theorem uGraphNodeDepths_append_left {n : ℕ} (ns₁ ns₂ : List (UGraphNode n)) {v : ℕ}
    (hv : v < ns₁.length) :
    ((ns₁ ++ ns₂).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []).getD v 0 =
      (ns₁.foldl (fun ds nd => ds ++ [nd.depthStep ds]) []).getD v 0 := by
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := uGraphNodeDepths_foldl_prefix ns₂
    (ns₁.foldl (fun ds nd => ds ++ [nd.depthStep ds]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [uGraphNodeDepths_foldl_len]; simpa using hv)]

private theorem uGraphNodeDepths_snoc_last {n : ℕ} (ns : List (UGraphNode n)) (nd : UGraphNode n) :
    ((ns ++ [nd]).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []).getD ns.length 0 =
      nd.depthStep (ns.foldl (fun ds nd => ds ++ [nd.depthStep ds]) []) := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  set ds := ns.foldl (fun ds nd => ds ++ [nd.depthStep ds]) []
  have hlen : ds.length = ns.length := by
    simpa [ds] using uGraphNodeDepths_foldl_len ns []
  rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl]
  simp

private theorem uGraphNodeDepths_getD_eq_step {n : ℕ} (ns : List (UGraphNode n)) {v : ℕ}
    (hv : v < ns.length) :
    let ds := ns.foldl (fun ds nd => ds ++ [nd.depthStep ds]) []
    ds.getD v 0 = (ns[v]).depthStep ((ns.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []) := by
  have hsplit : ns = ns.take v ++ [ns[v]] ++ ns.drop (v + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  have hlen_take : (ns.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv)
  have hlt1 : v < (ns.take v ++ [ns[v]]).length := by
    rw [List.length_append, hlen_take]; simp
  dsimp only
  conv_lhs => rw [hsplit]
  rw [uGraphNodeDepths_append_left (ns.take v ++ [ns[v]]) (ns.drop (v + 1)) hlt1]
  have hlast := uGraphNodeDepths_snoc_last (ns.take v) (ns[v])
  rwa [hlen_take] at hlast

private theorem uGraphNodeDepths_child_lt_parent {n : ℕ} (ns : List (UGraphNode n))
    (hval : uGraphNodesValidFrom 0 ns = true) {v u : ℕ} (hv : v < ns.length)
    (hkind : (ns[v]).kind = .sum ∨ (ns[v]).kind = .prod) (hu : u ∈ (ns[v]).children) :
    let ds := ns.foldl (fun ds nd => ds ++ [nd.depthStep ds]) []
    ds.getD u 0 + 1 ≤ ds.getD v 0 := by
  dsimp only
  have hv_valid := (uGraphNodesValidFrom_iff ns 0).mp hval v hv
  simp only [Nat.zero_add, UGraphNode.valid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv_valid
  have hu_lt : u < v := hv_valid.2 u hu
  rw [uGraphNodeDepths_getD_eq_step ns hv]
  have hne : (ns[v]).children.isEmpty = false := by
    cases hch : (ns[v]).children with
    | nil => rw [hch] at hu; cases hu
    | cons _ _ => rfl
  have htake_eq : ((ns.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []).getD u 0 =
      (ns.foldl (fun ds nd => ds ++ [nd.depthStep ds]) []).getD u 0 := by
    have hsplit : ns = ns.take v ++ ns.drop v := (List.take_append_drop v ns).symm
    have hlt_take : u < (ns.take v).length := by
      rw [List.length_take_of_le (Nat.le_of_lt hv)]; exact hu_lt
    conv_rhs => rw [hsplit]
    exact (uGraphNodeDepths_append_left (ns.take v) (ns.drop v) hlt_take).symm
  have hle := le_list_foldl_max_getD
    ((ns.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []) (ns[v]).children hu
  rw [htake_eq] at hle
  have hstep_eq : (ns[v]).depthStep ((ns.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []) =
      1 + (ns[v]).children.foldl (fun acc w => max acc
        (((ns.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []).getD w 0)) 0 := by
    unfold UGraphNode.depthStep
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hkind with hk | hk <;> rw [hk]
  rw [hstep_eq]
  omega

private theorem uGraphNodeDepths_le_depth {n m : ℕ} (G : UArithGraph n m) (v : ℕ) :
    G.nodeDepths.getD v 0 ≤ G.depth := by
  unfold UArithGraph.depth
  by_cases hv : v < G.nodeDepths.length
  · have hmem : G.nodeDepths[v] ∈ G.nodeDepths := List.getElem_mem hv
    have hget : G.nodeDepths.getD v 0 = G.nodeDepths[v] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
    rw [hget]
    exact (foldl_max_le_iff.mp le_rfl).2 _ hmem
  · have hget : G.nodeDepths.getD v 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]; rfl
    rw [hget]
    exact Nat.zero_le _

private theorem uCirc_maxProdFanin_le_iff {R : Type} {n m : ℕ} (C : UArithCircuit R n m) (B : ℕ) :
    C.maxProdFanin ≤ B ↔ ∀ nd ∈ C.nodes, nd.kind = .prod → nd.edges.length ≤ B := by
  unfold UArithCircuit.maxProdFanin UArithGraph.maxProdFanin UArithCircuit.toGraph
  dsimp only
  have hgen : ∀ (ns : List (UCircNode R n)) (a : ℕ),
      (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).foldl
        (fun acc gnd => if gnd.kind = .prod then max acc gnd.children.length else acc) a ≤ B ↔
      a ≤ B ∧ ∀ nd ∈ ns, nd.kind = .prod → nd.edges.length ≤ B := by
    intro ns
    induction ns with
    | nil => intro a; simp
    | cons nd ns ih =>
        intro a
        simp only [List.map_cons, List.foldl_cons, ih, List.length_map, List.mem_cons,
          forall_eq_or_imp]
        by_cases hk : nd.kind = .prod
        · simp [hk, and_assoc]
        · simp [hk]
  simpa using hgen C.nodes 0

/-- State for the reverse-mode Baur-Strassen sweep on a binary-product `UArithCircuit`. -/
private structure BSBinState (R : Type) (N : ℕ) where
  nodes : List (UCircNode R N)
  wireAcc : ℕ → Bool × List (ℕ × R)
  varAcc : Fin N → Bool × List (ℕ × R)

/-- Emit a wire realizing the accumulator `(b, es)` using pre-allocated `oneIdx` (`1`) and
`zeroIdx` (`0`), adding zero edges when `es` is empty. -/
private def bsEmitAcc {R : Type} [One R] {N : ℕ} (oneIdx zeroIdx : ℕ)
    (nodes : List (UCircNode R N)) (acc : Bool × List (ℕ × R)) :
    List (UCircNode R N) × ℕ :=
  match acc with
  | (false, []) => (nodes, zeroIdx)
  | (true, []) => (nodes, oneIdx)
  | (false, es) => (nodes ++ [⟨.sum, es⟩], nodes.length)
  | (true, es) => (nodes ++ [⟨.sum, (oneIdx, 1) :: es⟩], nodes.length)

/-- Route a single adjoint contribution `(srcWire, w)` to target wire `u` of `origNodes`:
if `u` is a `.var i` leaf, push directly into `varAcc i`; if `u` is `.sum`/`.prod`, push into
`wireAcc u`; if `u` is `.constOne`, discard it (derivative of `1` is `0`). -/
private def bsPushEdge {R : Type} {N : ℕ} (origNodes : List (UCircNode R N))
    (st : BSBinState R N) (u : ℕ) (srcWire : ℕ) (w : R) : BSBinState R N :=
  match origNodes[u]? with
  | some nd =>
      match nd.kind with
      | .constOne => st
      | .var i =>
          { st with
            varAcc := fun j =>
              if j = i then ((st.varAcc j).1, (srcWire, w) :: (st.varAcc j).2)
              else st.varAcc j }
      | .sum | .prod =>
          { st with
            wireAcc := fun v =>
              if v = u then ((st.wireAcc v).1, (srcWire, w) :: (st.wireAcc v).2)
              else st.wireAcc v }
  | none => st

/-- Push a list of `.sum`-style incoming edges `(u, w)` from adjoint wire `adjWire`. -/
private def bsPushSumEdges {R : Type} {N : ℕ} (origNodes : List (UCircNode R N))
    (adjWire : ℕ) (st : BSBinState R N) : List (ℕ × R) → BSBinState R N
  | [] => st
  | (u, w) :: es => bsPushSumEdges origNodes adjWire (bsPushEdge origNodes st u adjWire w) es

/-- Process node `v` during the reverse sweep on a binary-product circuit (`maxProdFanin ≤ 2`). -/
private def bsStepNode {R : Type} [CommRing R] {N : ℕ}
    (origNodes : List (UCircNode R N)) (oneIdx zeroIdx : ℕ)
    (v : ℕ) (st : BSBinState R N) : BSBinState R N :=
  match origNodes[v]? with
  | none => st
  | some nd =>
      match nd.kind with
      | .constOne | .var _ => st
      | .sum =>
          match nd.edges with
          | [] => st
          | es =>
              let (nodes1, adjW) := bsEmitAcc oneIdx zeroIdx st.nodes (st.wireAcc v)
              bsPushSumEdges origNodes adjW { st with nodes := nodes1 } es
      | .prod =>
          match nd.edges with
          | [] => st
          | [(u₁, w₁)] =>
              let (nodes1, adjW) := bsEmitAcc oneIdx zeroIdx st.nodes (st.wireAcc v)
              bsPushEdge origNodes { st with nodes := nodes1 } u₁ adjW w₁
          | (u₁, w₁) :: (u₂, w₂) :: _ =>
              let (nodes1, adjW) := bsEmitAcc oneIdx zeroIdx st.nodes (st.wireAcc v)
              let p1Idx := nodes1.length
              let p2Idx := nodes1.length + 1
              let nodes2 := nodes1 ++
                [⟨.prod, [(u₂, w₁ * w₂), (adjW, 1)]⟩, ⟨.prod, [(u₁, w₁ * w₂), (adjW, 1)]⟩]
              let st1 := bsPushEdge origNodes { st with nodes := nodes2 } u₁ p1Idx 1
              bsPushEdge origNodes st1 u₂ p2Idx 1

/-- Reverse sweep `k - 1, k - 2, ..., 0`. -/
private def bsReverseSweep {R : Type} [CommRing R] {N : ℕ}
    (origNodes : List (UCircNode R N)) (oneIdx zeroIdx : ℕ) :
    ℕ → BSBinState R N → BSBinState R N
  | 0, st => st
  | k + 1, st => bsReverseSweep origNodes oneIdx zeroIdx k (bsStepNode origNodes oneIdx zeroIdx k st)

/-- Emit final gradient output wires for variables `0, 1, ..., t - 1`. -/
private def bsEmitVarOuts {R : Type} [One R] {N : ℕ} (oneIdx zeroIdx : ℕ)
    (varAcc : Fin N → Bool × List (ℕ × R)) :
    (t : ℕ) → t ≤ N → List (UCircNode R N) × (Fin N → ℕ) → List (UCircNode R N) × (Fin N → ℕ)
  | 0, _, res => res
  | t + 1, ht, res =>
      let (nodes1, outs1) := bsEmitVarOuts oneIdx zeroIdx varAcc t (Nat.le_of_succ_le ht) res
      let i : Fin N := ⟨t, ht⟩
      let (nodes2, wi) := bsEmitAcc oneIdx zeroIdx nodes1 (varAcc i)
      (nodes2, fun j => if j = i then wi else outs1 j)

/-- Initial reverse-mode state seeding output wire `outIdx` with derivative `1`. -/
private def bsInitState {R : Type} {N : ℕ} (origNodes : List (UCircNode R N)) (outIdx : ℕ) :
    BSBinState R N :=
  let initNodes := origNodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩]
  match origNodes[outIdx]? with
  | some ⟨.var i, _⟩ =>
      ⟨initNodes, fun _ => (false, []), fun j => (decide (j = i), [])⟩
  | some ⟨.sum, _⟩ | some ⟨.prod, _⟩ =>
      ⟨initNodes, fun v => (decide (v = outIdx), []), fun _ => (false, [])⟩
  | _ =>
      ⟨initNodes, fun _ => (false, []), fun _ => (false, [])⟩

/-- Depth-preserving Baur-Strassen reverse-mode gradient construction on a binary-product
(`maxProdFanin ≤ 2`) single-output `UArithCircuit R N 1`, producing a single `UArithCircuit R N (N + 1)`
with output `0` computing `C` and output `j.succ` computing `∂(C)/∂x_j`, with `size ≤ 5 * C.size`
and `depth ≤ 3 * C.depth`. -/
def uCircGradBinary {R : Type} [CommRing R] {N : ℕ} (C : UArithCircuit R N 1) :
    UArithCircuit R N (N + 1) :=
  let L := C.nodes.length
  let oneIdx := L
  let zeroIdx := L + 1
  let st0 := bsInitState C.nodes (C.outputs 0)
  let stEnd := bsReverseSweep C.nodes oneIdx zeroIdx L st0
  let (finalNodes, varOuts) := bsEmitVarOuts oneIdx zeroIdx stEnd.varAcc N le_rfl
    (stEnd.nodes, fun _ => zeroIdx)
  { nodes := finalNodes
    outputs := Fin.cases (C.outputs 0) varOuts }

/-! ### Correctness, Size, and Depth Invariants for `uCircGradBinary` -/

/-- Polynomial computed at wire `v` of a `UCircNode` list over `MvPolynomial (Fin N) R`. -/
noncomputable def uWirePoly {R : Type} [CommRing R] {N : ℕ} (ns : List (UCircNode R N)) (v : ℕ) :
    MvPolynomial (Fin N) R :=
  (ns.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD v 0

private def uWireDepth {R : Type} {N : ℕ} (ns : List (UCircNode R N)) (v : ℕ) : ℕ :=
  ((ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
    (fun ds gnd => ds ++ [gnd.depthStep ds]) []).getD v 0

/-- Total edge count `∑ nd ∈ ns, nd.edges.length` of a `UCircNode` list. -/
def uTotalEdges {R : Type} {N : ℕ} (ns : List (UCircNode R N)) : ℕ :=
  (ns.map fun nd => nd.edges.length).sum

private noncomputable def accPoly {R : Type} [CommRing R] {N : ℕ}
    (ns : List (UCircNode R N)) (acc : Bool × List (ℕ × R)) : MvPolynomial (Fin N) R :=
  (if acc.1 then 1 else 0) + (acc.2.map fun (u, w) => MvPolynomial.C w * uWirePoly ns u).sum

private def accEdges {R : Type} (acc : Bool × List (ℕ × R)) : ℕ :=
  acc.2.length + (if acc.1 then 1 else 0)

private theorem uFoldl_len {α β : Type} (step : List β → α → β) :
    ∀ (ns : List α) (acc : List β),
      (ns.foldl (fun vals nd => vals ++ [step vals nd]) acc).length = acc.length + ns.length
  | [], acc => by simp
  | nd :: ns, acc => by
      simp only [List.foldl_cons, uFoldl_len step ns, List.length_append, List.length_cons,
        List.length_nil]
      omega

private theorem uFoldl_prefix {α β : Type} (step : List β → α → β) :
    ∀ (ns : List α) (acc : List β),
      ∃ ext, ns.foldl (fun vals nd => vals ++ [step vals nd]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | nd :: ns, acc => by
      simp only [List.foldl_cons]
      obtain ⟨ext, hext⟩ := uFoldl_prefix step ns (acc ++ [step acc nd])
      exact ⟨step acc nd :: ext, by simpa [List.append_assoc] using hext⟩

/-- Evaluation step of a `.sum` node as the weighted sum of its children. -/
theorem uCircEvalStep_sum {R S : Type} [NonAssocSemiring R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (x : Fin N → S) (vals : List S) (nd : UCircNode R N) (hk : nd.kind = .sum) :
    nd.evalStep φ x vals = (nd.edges.map fun (u, w) => φ w * vals.getD u 0).sum := by
  simp [UCircNode.evalStep, hk]

/-- Evaluation step of a `.prod` node as the weighted product of its children. -/
theorem uCircEvalStep_prod {R S : Type} [NonAssocSemiring R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (x : Fin N → S) (vals : List S) (nd : UCircNode R N) (hk : nd.kind = .prod) :
    nd.evalStep φ x vals = (nd.edges.map fun (u, w) => φ w * vals.getD u 0).prod := by
  simp [UCircNode.evalStep, hk]

/-- Appending nodes to a circuit list preserves `uWirePoly` on all pre-existing wire indices. -/
theorem uWirePoly_append_left {R : Type} [CommRing R] {N : ℕ}
    (ns₁ ns₂ : List (UCircNode R N)) {v : ℕ} (hv : v < ns₁.length) :
    uWirePoly (ns₁ ++ ns₂) v = uWirePoly ns₁ v := by
  unfold uWirePoly
  let step : List (MvPolynomial (Fin N) R) → UCircNode R N → MvPolynomial (Fin N) R :=
    fun vals nd => nd.evalStep MvPolynomial.C MvPolynomial.X vals
  change ((ns₁ ++ ns₂).foldl (fun vals nd => vals ++ [step vals nd]) []).getD v 0 =
    (ns₁.foldl (fun vals nd => vals ++ [step vals nd]) []).getD v 0
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := uFoldl_prefix step ns₂ (ns₁.foldl (fun vals nd => vals ++ [step vals nd]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [uFoldl_len step ns₁ []]; simpa using hv)]

private theorem uWirePoly_snoc_last {R : Type} [CommRing R] {N : ℕ}
    (ns : List (UCircNode R N)) (nd : UCircNode R N) :
    uWirePoly (ns ++ [nd]) ns.length =
      nd.evalStep MvPolynomial.C MvPolynomial.X
        (ns.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) := by
  unfold uWirePoly
  let step : List (MvPolynomial (Fin N) R) → UCircNode R N → MvPolynomial (Fin N) R :=
    fun vals nd => nd.evalStep MvPolynomial.C MvPolynomial.X vals
  change ((ns ++ [nd]).foldl (fun vals nd => vals ++ [step vals nd]) []).getD ns.length 0 =
    step (ns.foldl (fun vals nd => vals ++ [step vals nd]) []) nd
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  set vals := ns.foldl (fun vals nd => vals ++ [step vals nd]) []
  have hlen : vals.length = ns.length := by simpa [vals] using uFoldl_len step ns []
  rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl]
  simp

/-- Wire `v` evaluates as `UCircNode.evalStep` applied to the prefix evaluation of `ns.take v`. -/
theorem uWirePoly_getD_eq_step {R : Type} [CommRing R] {N : ℕ}
    (ns : List (UCircNode R N)) {v : ℕ} (hv : v < ns.length) :
    uWirePoly ns v =
      (ns[v]).evalStep MvPolynomial.C MvPolynomial.X
        ((ns.take v).foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) := by
  have hsplit : ns = ns.take v ++ [ns[v]] ++ ns.drop (v + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  have hlen_take : (ns.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv)
  have hlt1 : v < (ns.take v ++ [ns[v]]).length := by rw [List.length_append, hlen_take]; simp
  conv_lhs => rw [hsplit]
  rw [uWirePoly_append_left (ns.take v ++ [ns[v]]) (ns.drop (v + 1)) hlt1]
  have hlast := uWirePoly_snoc_last (ns.take v) (ns[v])
  rwa [hlen_take] at hlast

private theorem uWireDepth_append_left {R : Type} {N : ℕ}
    (ns₁ ns₂ : List (UCircNode R N)) {v : ℕ} (hv : v < ns₁.length) :
    uWireDepth (ns₁ ++ ns₂) v = uWireDepth ns₁ v := by
  unfold uWireDepth
  rw [List.map_append]
  exact uGraphNodeDepths_append_left _ _ (by simpa using hv)

private theorem accPoly_append_left {R : Type} [CommRing R] {N : ℕ}
    (ns₁ ns₂ : List (UCircNode R N)) (acc : Bool × List (ℕ × R))
    (hlt : ∀ e ∈ acc.2, e.1 < ns₁.length) :
    accPoly (ns₁ ++ ns₂) acc = accPoly ns₁ acc := by
  unfold accPoly
  congr 1
  congr 1
  apply List.map_congr_left
  intro e he
  rcases e with ⟨u, w⟩
  simp only
  rw [uWirePoly_append_left ns₁ ns₂ (hlt _ he)]

private theorem bsEmitAcc_spec {R : Type} [CommRing R] {N : ℕ}
    (oneIdx zeroIdx : ℕ) (ns : List (UCircNode R N)) (acc : Bool × List (ℕ × R))
    (hone_lt : oneIdx < ns.length) (hzero_lt : zeroIdx < ns.length)
    (hone_poly : uWirePoly ns oneIdx = 1) (hzero_poly : uWirePoly ns zeroIdx = 0)
    (hone_dep : uWireDepth ns oneIdx = 0) (hzero_dep : uWireDepth ns zeroIdx = 0)
    (hval : uGraphNodesValidFrom 0 (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true)
    (hlt : ∀ e ∈ acc.2, e.1 < ns.length)
    (D : ℕ) (hdep_bound : ∀ e ∈ acc.2, uWireDepth ns e.1 + 1 ≤ D) :
    let res := bsEmitAcc oneIdx zeroIdx ns acc
    (∃ ext, res.1 = ns ++ ext) ∧
    res.2 < res.1.length ∧
    uGraphNodesValidFrom 0 (res.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true ∧
    uWirePoly res.1 res.2 = accPoly ns acc ∧
    uWireDepth res.1 res.2 ≤ D ∧
    (∀ v < res.1.length, v ≥ ns.length → uWireDepth res.1 v ≤ D) ∧
    uTotalEdges res.1 ≤ uTotalEdges ns + accEdges acc ∧
    (acc.2 = [] → res.1 = ns) := by
  rcases acc with ⟨b, es⟩
  cases b with
  | false =>
      cases es with
      | nil =>
          refine ⟨⟨[], by simp [bsEmitAcc]⟩, hzero_lt, hval, ?_, ?_, ?_, ?_, fun _ => rfl⟩
          · simp [bsEmitAcc, accPoly, hzero_poly]
          · simp [bsEmitAcc, hzero_dep]
          · intro v hv hge; simp only [bsEmitAcc] at hv; omega
          · simp [bsEmitAcc, accEdges]
      | cons e es' =>
          let nd : UCircNode R N := ⟨.sum, e :: es'⟩
          have hsnoc_val : uGraphNodesValidFrom 0
              ((ns ++ [nd]).map fun nd =>
                (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := by
            rw [List.map_append, List.map_singleton, uGraphNodesValidFrom_snoc]
            refine ⟨hval, ?_⟩
            simp only [nd, UGraphNode.valid, List.length_map, Bool.true_and, List.all_eq_true,
              List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂]
            intro x hx; exact hlt x hx
          have hpoly : uWirePoly (ns ++ [nd]) ns.length = accPoly ns (false, e :: es') := by
            rw [uWirePoly_snoc_last]
            simp [nd, accPoly, UCircNode.evalStep, uWirePoly]
          have hdep : uWireDepth (ns ++ [nd]) ns.length ≤ D := by
            unfold uWireDepth
            rw [List.map_append, List.map_singleton]
            have hlen : (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = ns.length :=
              List.length_map _
            rw [← hlen, uGraphNodeDepths_snoc_last]
            apply uGraphNode_depthStep_le
            intro _ _
            have hmax : ((e :: es').map Prod.fst).foldl (fun acc u =>
                max acc (((ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
                  (fun ds gnd => ds ++ [gnd.depthStep ds]) []).getD u 0)) 0 ≤ D - 1 := by
              apply list_foldl_max_getD_le
              intro u hu
              rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
              have hxd := hdep_bound x hx
              change uWireDepth ns x.1 ≤ D - 1
              omega
            have hD1 : 1 ≤ D := by have := hdep_bound e List.mem_cons_self; omega
            dsimp only [nd]
            exact le_trans (Nat.add_le_add_left hmax 1) (by omega)
          refine ⟨⟨[nd], rfl⟩, by simp [bsEmitAcc], hsnoc_val, hpoly, hdep, ?_, ?_,
            fun h => by cases h⟩
          · intro v hv hge
            simp only [bsEmitAcc, List.length_append, List.length_singleton] at hv ⊢
            have hv_eq : v = ns.length := by omega
            subst hv_eq; exact hdep
          · simp [bsEmitAcc, uTotalEdges, accEdges]
  | true =>
      cases es with
      | nil =>
          refine ⟨⟨[], by simp [bsEmitAcc]⟩, hone_lt, hval, ?_, ?_, ?_, ?_, fun _ => rfl⟩
          · simp [bsEmitAcc, accPoly, hone_poly]
          · simp [bsEmitAcc, hone_dep]
          · intro v hv hge; simp only [bsEmitAcc] at hv; omega
          · simp [bsEmitAcc, accEdges]
      | cons e es' =>
          let nd : UCircNode R N := ⟨.sum, (oneIdx, 1) :: e :: es'⟩
          have hsnoc_val : uGraphNodesValidFrom 0
              ((ns ++ [nd]).map fun nd =>
                (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := by
            rw [List.map_append, List.map_singleton, uGraphNodesValidFrom_snoc]
            refine ⟨hval, ?_⟩
            simp only [nd, UGraphNode.valid, List.length_map, Bool.true_and, List.all_eq_true,
              List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hone_lt
            · exact hlt x hx'
          have hpoly : uWirePoly (ns ++ [nd]) ns.length = accPoly ns (true, e :: es') := by
            rw [uWirePoly_snoc_last]
            simp only [nd, accPoly, UCircNode.evalStep, List.map_cons, List.sum_cons, map_one,
              one_mul, ↓reduceIte]
            change uWirePoly ns oneIdx + _ = _
            rw [hone_poly]
            rfl
          have hdep : uWireDepth (ns ++ [nd]) ns.length ≤ D := by
            unfold uWireDepth
            rw [List.map_append, List.map_singleton]
            have hlen : (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = ns.length :=
              List.length_map _
            rw [← hlen, uGraphNodeDepths_snoc_last]
            apply uGraphNode_depthStep_le
            intro _ _
            have hD1 : 1 ≤ D := by have := hdep_bound e List.mem_cons_self; omega
            have hmax : (((oneIdx, (1 : R)) :: e :: es').map Prod.fst).foldl (fun acc u =>
                max acc (((ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
                  (fun ds gnd => ds ++ [gnd.depthStep ds]) []).getD u 0)) 0 ≤ D - 1 := by
              apply list_foldl_max_getD_le
              intro u hu
              rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · change uWireDepth ns oneIdx ≤ D - 1; rw [hone_dep]; exact Nat.zero_le _
              · have hxd := hdep_bound x hx'
                change uWireDepth ns x.1 ≤ D - 1; omega
            dsimp only [nd]
            exact le_trans (Nat.add_le_add_left hmax 1) (by omega)
          refine ⟨⟨[nd], rfl⟩, by simp [bsEmitAcc], hsnoc_val, hpoly, hdep, ?_, ?_,
            fun h => by cases h⟩
          · intro v hv hge
            simp only [bsEmitAcc, List.length_append, List.length_singleton] at hv ⊢
            have hv_eq : v = ns.length := by omega
            subst hv_eq; exact hdep
          · simp [bsEmitAcc, uTotalEdges, accEdges]

/-- Loop invariant for `bsReverseSweep` at step `k` (`0 ≤ k ≤ C.nodes.length`). -/
private structure BSBinInv {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (k : ℕ) (st : BSBinState R N) : Prop where
  prefix_nodes : ∃ ext, st.nodes = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext
  valid : uGraphNodesValidFrom 0
    (st.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true
  wire_lt : ∀ u < k, ∀ e ∈ (st.wireAcc u).2, e.1 < st.nodes.length
  var_lt : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2, e.1 < st.nodes.length
  wire_var_empty : ∀ u < k, ∀ i, (C.nodes[u]?.map UCircNode.kind) = some (.var i) →
    st.wireAcc u = (false, [])
  wire_const_empty : ∀ u < k, (C.nodes[u]?.map UCircNode.kind) = some .constOne →
    st.wireAcc u = (false, [])
  wire_dep : ∀ u < k, ∀ e ∈ (st.wireAcc u).2,
    uWireDepth st.nodes e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u
  var_dep : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2,
    uWireDepth st.nodes e.1 + 1 ≤ 3 * C.depth
  all_dep : ∀ v < st.nodes.length, uWireDepth st.nodes v ≤ 3 * C.depth
  edge_budget :
    uTotalEdges st.nodes +
      (∑ u ∈ Finset.range k, accEdges (st.wireAcc u)) +
      (∑ i : Fin N, accEdges (st.varAcc i)) +
      3 * (∑ u ∈ Finset.range k, (C.nodes.getD u ⟨.constOne, []⟩).edges.length) ≤
    4 * C.size + 1
  zero_edges : C.size = 0 →
    st.nodes = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ∧
    (∀ u < k, (st.wireAcc u).2 = []) ∧
    (∀ i : Fin N, (st.varAcc i).2 = [])
  pderiv_inv : ∀ j : Fin N,
    MvPolynomial.pderiv j (C.toMvPolyVec 0) =
      (∑ u ∈ Finset.range k, accPoly st.nodes (st.wireAcc u) *
        MvPolynomial.pderiv j (C.toMvPolyWire u)) +
      accPoly st.nodes (st.varAcc j)

private theorem uCirc_toMvPolyWire_eq_uWirePoly {R : Type} [CommRing R] {N m : ℕ}
    (C : UArithCircuit R N m) (v : ℕ) :
    C.toMvPolyWire v = uWirePoly C.nodes v := rfl

/-- Circuit size `C.size` equals `uTotalEdges C.nodes`. -/
theorem uCirc_size_eq_uTotalEdges {R : Type} {N m : ℕ} (C : UArithCircuit R N m) :
    C.size = uTotalEdges C.nodes := by
  simp [UArithCircuit.size, UArithGraph.size, UArithCircuit.toGraph, uTotalEdges,
    List.map_map, Function.comp_def]

private theorem sum_range_edges_eq_uTotalEdges {R : Type} {N : ℕ} (ns : List (UCircNode R N)) :
    (∑ u ∈ Finset.range ns.length, (ns.getD u ⟨.constOne, []⟩).edges.length) = uTotalEdges ns := by
  unfold uTotalEdges
  have h1 : ∀ k ≤ ns.length,
      (∑ u ∈ Finset.range k, (ns.getD u ⟨.constOne, []⟩).edges.length) =
        ((ns.take k).map fun nd => nd.edges.length).sum := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hk)]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        congr 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_succ_le hk)]
        rfl
  simpa using h1 ns.length le_rfl

private theorem uCirc_depth_ge_uWireDepth {R : Type} {N m : ℕ} (C : UArithCircuit R N m) (v : ℕ) :
    uWireDepth C.nodes v ≤ C.depth :=
  uGraphNodeDepths_le_depth C.toGraph v

private theorem bs_prefix_one_zero {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) {ns : List (UCircNode R N)}
    (hpref : ∃ ext, ns = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext) :
    C.nodes.length < ns.length ∧
    C.nodes.length + 1 < ns.length ∧
    uWirePoly ns C.nodes.length = 1 ∧
    uWirePoly ns (C.nodes.length + 1) = 0 ∧
    uWireDepth ns C.nodes.length = 0 ∧
    uWireDepth ns (C.nodes.length + 1) = 0 ∧
    (∀ v < C.nodes.length, uWirePoly ns v = C.toMvPolyWire v) ∧
    (∀ v < C.nodes.length, uWireDepth ns v = uWireDepth C.nodes v) := by
  obtain ⟨ext, rfl⟩ := hpref
  set L := C.nodes.length
  let cOne : UCircNode R N := ⟨.constOne, []⟩
  let cZero : UCircNode R N := ⟨.sum, []⟩
  let base : List (UCircNode R N) := C.nodes ++ [cOne, cZero]
  have hlt1 : L < (base ++ ext).length := by simp [base, L]
  have hlt2 : L + 1 < (base ++ ext).length := by simp [base, L]
  have h1p : uWirePoly (base ++ ext) L = 1 := by
    rw [uWirePoly_append_left base ext (by simp [base, L])]
    have hsplit : base = (C.nodes ++ [cOne]) ++ [cZero] := by simp [base]
    rw [hsplit, uWirePoly_append_left (C.nodes ++ [cOne]) [cZero] (by simp [L])]
    rw [uWirePoly_snoc_last]; rfl
  have h2p : uWirePoly (base ++ ext) (L + 1) = 0 := by
    rw [uWirePoly_append_left base ext (by simp [base, L])]
    have hsplit : base = (C.nodes ++ [cOne]) ++ [cZero] := by simp [base]
    rw [hsplit]
    have hlen : (C.nodes ++ [cOne]).length = L + 1 := by simp [L]
    rw [← hlen, uWirePoly_snoc_last]; simp [cZero, UCircNode.evalStep]
  have h1d : uWireDepth (base ++ ext) L = 0 := by
    rw [uWireDepth_append_left base ext (by simp [base, L])]
    have hsplit : base = (C.nodes ++ [cOne]) ++ [cZero] := by simp [base]
    rw [hsplit, uWireDepth_append_left (C.nodes ++ [cOne]) [cZero] (by simp [L])]
    unfold uWireDepth
    rw [List.map_append, List.map_singleton]
    have hlen : (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = L :=
      List.length_map _
    rw [← hlen, uGraphNodeDepths_snoc_last]; rfl
  have h2d : uWireDepth (base ++ ext) (L + 1) = 0 := by
    rw [uWireDepth_append_left base ext (by simp [base, L])]
    have hsplit : base = (C.nodes ++ [cOne]) ++ [cZero] := by simp [base]
    rw [hsplit]
    unfold uWireDepth
    rw [List.map_append, List.map_singleton]
    have hlen : ((C.nodes ++ [cOne]).map fun nd =>
        (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = L + 1 := by simp [L]
    rw [← hlen, uGraphNodeDepths_snoc_last]; rfl
  refine ⟨hlt1, hlt2, h1p, h2p, h1d, h2d, ?_, ?_⟩
  · intro v hv
    rw [List.append_assoc, uWirePoly_append_left C.nodes _ hv]; rfl
  · intro v hv
    rw [List.append_assoc, uWireDepth_append_left C.nodes _ hv]

private theorem bsInitState_inv {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (hwf : C.WellFormed = true) :
    BSBinInv C C.nodes.length (bsInitState C.nodes (C.outputs 0)) := by
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true] at hwf'
  have hvalC : uGraphNodesValidFrom 0
      (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := hwf'.1
  have hout_lt : C.outputs 0 < C.nodes.length := by
    simpa [decide_eq_true_eq] using hwf'.2 0 (List.mem_finRange 0)
  let base : List (UCircNode R N) := C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩]
  have hpref0 : ∃ ext, base = base ++ ext := ⟨[], by simp⟩
  have hval0 : uGraphNodesValidFrom 0
      (base.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := by
    rw [List.map_append, uGraphNodesValidFrom_append]
    refine ⟨hvalC, ?_⟩
    simp [uGraphNodesValidFrom, UGraphNode.valid]
  have hall_dep0 : ∀ v < base.length, uWireDepth base v ≤ 3 * C.depth := by
    obtain ⟨_, _, _, _, h1d, h2d, _, hprefd⟩ := bs_prefix_one_zero C hpref0
    intro v hv
    simp only [base, List.length_append, List.length_cons, List.length_nil] at hv
    by_cases hvL : v < C.nodes.length
    · rw [hprefd v hvL]; have := uCirc_depth_ge_uWireDepth C v; omega
    · by_cases hv1 : v = C.nodes.length
      · subst hv1; rw [h1d]; exact Nat.zero_le _
      · have hv2 : v = C.nodes.length + 1 := by omega
        subst hv2; rw [h2d]; exact Nat.zero_le _
  have htot0 : uTotalEdges (C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩]) = C.size := by
    rw [uCirc_size_eq_uTotalEdges]; simp [uTotalEdges]
  have hout_poly : C.toMvPolyVec 0 = C.toMvPolyWire (C.outputs 0) := rfl
  have hgetOut : C.nodes[C.outputs 0]? = some (C.nodes[C.outputs 0]) :=
    List.getElem?_eq_getElem hout_lt
  have hwireOut : C.toMvPolyWire (C.outputs 0) =
      (C.nodes[C.outputs 0]).evalStep MvPolynomial.C MvPolynomial.X
        ((C.nodes.take (C.outputs 0)).foldl
          (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) :=
    uWirePoly_getD_eq_step C.nodes hout_lt
  unfold bsInitState
  rw [hgetOut]
  cases hnd : C.nodes[C.outputs 0] with
  | mk kind edges =>
      cases kind with
      | constOne =>
          refine ⟨hpref0, hval0, ?_, ?_, ?_, ?_, ?_, ?_, hall_dep0, ?_, ?_, ?_⟩
          · intro u _ e he; cases he
          · intro i e he; cases he
          · intro u _ i _; rfl
          · intro u _ _; rfl
          · intro u _ e he; cases he
          · intro i e he; cases he
          · simp only [htot0, accEdges, Bool.false_eq_true, ↓reduceIte, List.length_nil,
              Finset.sum_const_zero, add_zero, sum_range_edges_eq_uTotalEdges,
              ← uCirc_size_eq_uTotalEdges]
            omega
          · intro _; exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
          · intro j
            rw [hout_poly, hwireOut, hnd]
            simp [UCircNode.evalStep, accPoly]
      | var i =>
          refine ⟨hpref0, hval0, ?_, ?_, ?_, ?_, ?_, ?_, hall_dep0, ?_, ?_, ?_⟩
          · intro u _ e he; cases he
          · intro k e he; cases he
          · intro u _ k _; rfl
          · intro u _ _; rfl
          · intro u _ e he; cases he
          · intro k e he; cases he
          · have hsum_var : (∑ k : Fin N, accEdges (decide (k = i), ([] : List (ℕ × R)))) = 1 := by
              rw [Finset.sum_eq_single i]
              · simp [accEdges]
              · intro k _ hk; simp [accEdges, hk]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            simp only [htot0, accEdges, Bool.false_eq_true, ↓reduceIte, List.length_nil,
              Finset.sum_const_zero, add_zero, sum_range_edges_eq_uTotalEdges,
              ← uCirc_size_eq_uTotalEdges]
            have hsum_var' : (∑ k : Fin N, (0 + if decide (k = i) = true then 1 else 0)) = 1 := hsum_var
            rw [hsum_var']
            omega
          · intro _; exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
          · intro j
            rw [hout_poly, hwireOut, hnd]
            simp only [UCircNode.evalStep, accPoly, Bool.false_eq_true, ↓reduceIte, List.map_nil,
              List.sum_nil, add_zero, zero_mul, Finset.sum_const_zero, zero_add, decide_eq_true_eq,
              MvPolynomial.pderiv_X]
            by_cases hji : j = i <;> simp [hji]
      | sum =>
          refine ⟨hpref0, hval0, ?_, ?_, ?_, ?_, ?_, ?_, hall_dep0, ?_, ?_, ?_⟩
          · intro u _ e he; cases he
          · intro k e he; cases he
          · intro u _ k hk
            have hne : u ≠ C.outputs 0 := by
              intro heq; subst heq; rw [hgetOut, hnd] at hk; cases hk
            simp [hne]
          · intro u _ hk
            have hne : u ≠ C.outputs 0 := by
              intro heq; subst heq; rw [hgetOut, hnd] at hk; cases hk
            simp [hne]
          · intro u _ e he; cases he
          · intro k e he; cases he
          · have hsum_w : (∑ u ∈ Finset.range C.nodes.length,
                accEdges (decide (u = C.outputs 0), ([] : List (ℕ × R)))) = 1 := by
              rw [Finset.sum_eq_single (C.outputs 0)]
              · simp [accEdges]
              · intro u _ hu; simp [accEdges, hu]
              · intro hmem; exact absurd (Finset.mem_range.mpr hout_lt) hmem
            simp only [htot0, accEdges, Bool.false_eq_true, ↓reduceIte, List.length_nil,
              Finset.sum_const_zero, add_zero, sum_range_edges_eq_uTotalEdges,
              ← uCirc_size_eq_uTotalEdges]
            have hsum_w' : (∑ u ∈ Finset.range C.nodes.length,
                (0 + if decide (u = C.outputs 0) = true then 1 else 0)) = 1 := hsum_w
            rw [hsum_w']
            omega
          · intro _; exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
          · intro j
            rw [hout_poly]
            simp only [accPoly, List.map_nil, List.sum_nil, add_zero, Bool.false_eq_true,
              ↓reduceIte, decide_eq_true_eq]
            rw [Finset.sum_eq_single (C.outputs 0)]
            · simp
            · intro u _ hu; simp [hu]
            · intro hmem; exact absurd (Finset.mem_range.mpr hout_lt) hmem
      | prod =>
          refine ⟨hpref0, hval0, ?_, ?_, ?_, ?_, ?_, ?_, hall_dep0, ?_, ?_, ?_⟩
          · intro u _ e he; cases he
          · intro k e he; cases he
          · intro u _ k hk
            have hne : u ≠ C.outputs 0 := by
              intro heq; subst heq; rw [hgetOut, hnd] at hk; cases hk
            simp [hne]
          · intro u _ hk
            have hne : u ≠ C.outputs 0 := by
              intro heq; subst heq; rw [hgetOut, hnd] at hk; cases hk
            simp [hne]
          · intro u _ e he; cases he
          · intro k e he; cases he
          · have hsum_w : (∑ u ∈ Finset.range C.nodes.length,
                accEdges (decide (u = C.outputs 0), ([] : List (ℕ × R)))) = 1 := by
              rw [Finset.sum_eq_single (C.outputs 0)]
              · simp [accEdges]
              · intro u _ hu; simp [accEdges, hu]
              · intro hmem; exact absurd (Finset.mem_range.mpr hout_lt) hmem
            simp only [htot0, accEdges, Bool.false_eq_true, ↓reduceIte, List.length_nil,
              Finset.sum_const_zero, add_zero, sum_range_edges_eq_uTotalEdges,
              ← uCirc_size_eq_uTotalEdges]
            have hsum_w' : (∑ u ∈ Finset.range C.nodes.length,
                (0 + if decide (u = C.outputs 0) = true then 1 else 0)) = 1 := hsum_w
            rw [hsum_w']
            omega
          · intro _; exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
          · intro j
            rw [hout_poly]
            simp only [accPoly, List.map_nil, List.sum_nil, add_zero, Bool.false_eq_true,
              ↓reduceIte, decide_eq_true_eq]
            rw [Finset.sum_eq_single (C.outputs 0)]
            · simp
            · intro u _ hu; simp [hu]
            · intro hmem; exact absurd (Finset.mem_range.mpr hout_lt) hmem

private theorem bsPushEdge_preserves {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (k u srcWire : ℕ) (w : R) (st : BSBinState R N)
    (hk : k < C.nodes.length) (hu : u < k)
    (hsrc_lt : srcWire < st.nodes.length)
    (hsrc_dep : uWireDepth st.nodes srcWire + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u)
    (hwire_lt : ∀ v < k, ∀ e ∈ (st.wireAcc v).2, e.1 < st.nodes.length)
    (hvar_lt : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2, e.1 < st.nodes.length)
    (hvar_empty : ∀ v < k, ∀ i, (C.nodes[v]?.map UCircNode.kind) = some (.var i) →
      st.wireAcc v = (false, []))
    (hconst_empty : ∀ v < k, (C.nodes[v]?.map UCircNode.kind) = some .constOne →
      st.wireAcc v = (false, []))
    (hwire_dep : ∀ v < k, ∀ e ∈ (st.wireAcc v).2,
      uWireDepth st.nodes e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes v)
    (hvar_dep : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2,
      uWireDepth st.nodes e.1 + 1 ≤ 3 * C.depth) :
    let st' := bsPushEdge C.nodes st u srcWire w
    st'.nodes = st.nodes ∧
    (∀ v < k, ∀ e ∈ (st'.wireAcc v).2, e.1 < st'.nodes.length) ∧
    (∀ i : Fin N, ∀ e ∈ (st'.varAcc i).2, e.1 < st'.nodes.length) ∧
    (∀ v < k, ∀ i, (C.nodes[v]?.map UCircNode.kind) = some (.var i) →
      st'.wireAcc v = (false, [])) ∧
    (∀ v < k, (C.nodes[v]?.map UCircNode.kind) = some .constOne →
      st'.wireAcc v = (false, [])) ∧
    (∀ v < k, ∀ e ∈ (st'.wireAcc v).2,
      uWireDepth st'.nodes e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes v) ∧
    (∀ i : Fin N, ∀ e ∈ (st'.varAcc i).2,
      uWireDepth st'.nodes e.1 + 1 ≤ 3 * C.depth) ∧
    (∑ v ∈ Finset.range k, accEdges (st'.wireAcc v)) +
      (∑ i : Fin N, accEdges (st'.varAcc i)) ≤
      (∑ v ∈ Finset.range k, accEdges (st.wireAcc v)) +
      (∑ i : Fin N, accEdges (st.varAcc i)) + 1 ∧
    (∀ j : Fin N,
      (∑ v ∈ Finset.range k, accPoly st'.nodes (st'.wireAcc v) *
        MvPolynomial.pderiv j (C.toMvPolyWire v)) + accPoly st'.nodes (st'.varAcc j) =
      (∑ v ∈ Finset.range k, accPoly st.nodes (st.wireAcc v) *
        MvPolynomial.pderiv j (C.toMvPolyWire v)) + accPoly st.nodes (st.varAcc j) +
        (MvPolynomial.C w * uWirePoly st.nodes srcWire) *
          MvPolynomial.pderiv j (C.toMvPolyWire u)) := by
  have huL : u < C.nodes.length := lt_trans hu hk
  have hgetu : C.nodes[u]? = some (C.nodes[u]) := List.getElem?_eq_getElem huL
  have hwireu : C.toMvPolyWire u =
      (C.nodes[u]).evalStep MvPolynomial.C MvPolynomial.X
        ((C.nodes.take u).foldl
          (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) :=
    uWirePoly_getD_eq_step C.nodes huL
  unfold bsPushEdge
  rw [hgetu]
  cases hnd : C.nodes[u] with
  | mk kind edges =>
      cases kind with
      | constOne =>
          refine ⟨rfl, hwire_lt, hvar_lt, hvar_empty, hconst_empty, hwire_dep, hvar_dep,
            Nat.le_succ _, fun j => ?_⟩
          rw [hwireu, hnd]
          simp [UCircNode.evalStep]
      | var i =>
          have hdep_u0 : uWireDepth C.nodes u = 0 := by
            unfold uWireDepth
            have huL' : u < (C.nodes.map fun nd =>
                (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length := by simpa using huL
            rw [uGraphNodeDepths_getD_eq_step _ huL']
            simp [List.getElem_map, hnd, UGraphNode.depthStep]
          have hsrc_dep' : uWireDepth st.nodes srcWire + 1 ≤ 3 * C.depth := by
            simpa [hdep_u0] using hsrc_dep
          refine ⟨rfl, hwire_lt, ?_, hvar_empty, hconst_empty, hwire_dep, ?_, ?_, ?_⟩
          · intro j e he
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte, List.mem_cons] at he
              rcases he with rfl | he'
              · exact hsrc_lt
              · exact hvar_lt j e he'
            · simp only [hji, ↓reduceIte] at he; exact hvar_lt j e he
          · intro j e he
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte, List.mem_cons] at he
              rcases he with rfl | he'
              · exact hsrc_dep'
              · exact hvar_dep j e he'
            · simp only [hji, ↓reduceIte] at he; exact hvar_dep j e he
          · have hsum_var : (∑ j : Fin N, accEdges (if j = i then
                ((st.varAcc j).1, (srcWire, w) :: (st.varAcc j).2) else st.varAcc j)) =
                (∑ j : Fin N, accEdges (st.varAcc j)) + 1 := by
              have hpt : ∀ j : Fin N, accEdges (if j = i then
                  ((st.varAcc j).1, (srcWire, w) :: (st.varAcc j).2) else st.varAcc j) =
                  accEdges (st.varAcc j) + (if j = i then 1 else 0) := by
                intro j; by_cases hji : j = i
                · subst hji; simp [accEdges]; omega
                · simp [hji]
              simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            dsimp only
            rw [hsum_var]; omega
          · intro j
            dsimp only
            rw [hwireu, hnd]
            simp only [UCircNode.evalStep, MvPolynomial.pderiv_X]
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte, accPoly, List.map_cons, List.sum_cons, Pi.single_eq_same,
                mul_one]
              ring
            · simp [hji]
      | sum =>
          refine ⟨rfl, ?_, hvar_lt, ?_, ?_, ?_, hvar_dep, ?_, ?_⟩
          · intro v hv e he
            by_cases hvu : v = u
            · subst hvu; simp only [↓reduceIte, List.mem_cons] at he
              rcases he with rfl | he'
              · exact hsrc_lt
              · exact hwire_lt v hv e he'
            · simp only [hvu, ↓reduceIte] at he; exact hwire_lt v hv e he
          · intro v hv i hvi
            have hvu : v ≠ u := by
              intro heq; subst heq; rw [hgetu, hnd] at hvi; cases hvi
            simp only [hvu, ↓reduceIte]; exact hvar_empty v hv i hvi
          · intro v hv hvc
            have hvu : v ≠ u := by
              intro heq; subst heq; rw [hgetu, hnd] at hvc; cases hvc
            simp only [hvu, ↓reduceIte]; exact hconst_empty v hv hvc
          · intro v hv e he
            by_cases hvu : v = u
            · subst hvu; simp only [↓reduceIte, List.mem_cons] at he
              rcases he with rfl | he'
              · exact hsrc_dep
              · exact hwire_dep v hv e he'
            · simp only [hvu, ↓reduceIte] at he; exact hwire_dep v hv e he
          · have hsum_w : (∑ v ∈ Finset.range k, accEdges (if v = u then
                ((st.wireAcc v).1, (srcWire, w) :: (st.wireAcc v).2) else st.wireAcc v)) =
                (∑ v ∈ Finset.range k, accEdges (st.wireAcc v)) + 1 := by
              have hpt : ∀ v ∈ Finset.range k, accEdges (if v = u then
                  ((st.wireAcc v).1, (srcWire, w) :: (st.wireAcc v).2) else st.wireAcc v) =
                  accEdges (st.wireAcc v) + (if v = u then 1 else 0) := by
                intro v _; by_cases hvu : v = u
                · subst hvu; simp [accEdges]; omega
                · simp [hvu]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp only [Finset.mem_range.mpr hu, ↓reduceIte]
            dsimp only
            rw [hsum_w]; omega
          · intro j
            dsimp only
            have hpt : ∀ v ∈ Finset.range k,
                accPoly st.nodes (if v = u then
                  ((st.wireAcc v).1, (srcWire, w) :: (st.wireAcc v).2) else st.wireAcc v) *
                  MvPolynomial.pderiv j (C.toMvPolyWire v) =
                accPoly st.nodes (st.wireAcc v) * MvPolynomial.pderiv j (C.toMvPolyWire v) +
                  (if v = u then (MvPolynomial.C w * uWirePoly st.nodes srcWire) *
                    MvPolynomial.pderiv j (C.toMvPolyWire u) else 0) := by
              intro v _; by_cases hvu : v = u
              · subst hvu; simp only [↓reduceIte, accPoly, List.map_cons, List.sum_cons]; ring
              · simp [hvu]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_range.mpr hu, ↓reduceIte]
            ring
      | prod =>
          refine ⟨rfl, ?_, hvar_lt, ?_, ?_, ?_, hvar_dep, ?_, ?_⟩
          · intro v hv e he
            by_cases hvu : v = u
            · subst hvu; simp only [↓reduceIte, List.mem_cons] at he
              rcases he with rfl | he'
              · exact hsrc_lt
              · exact hwire_lt v hv e he'
            · simp only [hvu, ↓reduceIte] at he; exact hwire_lt v hv e he
          · intro v hv i hvi
            have hvu : v ≠ u := by
              intro heq; subst heq; rw [hgetu, hnd] at hvi; cases hvi
            simp only [hvu, ↓reduceIte]; exact hvar_empty v hv i hvi
          · intro v hv hvc
            have hvu : v ≠ u := by
              intro heq; subst heq; rw [hgetu, hnd] at hvc; cases hvc
            simp only [hvu, ↓reduceIte]; exact hconst_empty v hv hvc
          · intro v hv e he
            by_cases hvu : v = u
            · subst hvu; simp only [↓reduceIte, List.mem_cons] at he
              rcases he with rfl | he'
              · exact hsrc_dep
              · exact hwire_dep v hv e he'
            · simp only [hvu, ↓reduceIte] at he; exact hwire_dep v hv e he
          · have hsum_w : (∑ v ∈ Finset.range k, accEdges (if v = u then
                ((st.wireAcc v).1, (srcWire, w) :: (st.wireAcc v).2) else st.wireAcc v)) =
                (∑ v ∈ Finset.range k, accEdges (st.wireAcc v)) + 1 := by
              have hpt : ∀ v ∈ Finset.range k, accEdges (if v = u then
                  ((st.wireAcc v).1, (srcWire, w) :: (st.wireAcc v).2) else st.wireAcc v) =
                  accEdges (st.wireAcc v) + (if v = u then 1 else 0) := by
                intro v _; by_cases hvu : v = u
                · subst hvu; simp [accEdges]; omega
                · simp [hvu]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp only [Finset.mem_range.mpr hu, ↓reduceIte]
            dsimp only
            rw [hsum_w]; omega
          · intro j
            dsimp only
            have hpt : ∀ v ∈ Finset.range k,
                accPoly st.nodes (if v = u then
                  ((st.wireAcc v).1, (srcWire, w) :: (st.wireAcc v).2) else st.wireAcc v) *
                  MvPolynomial.pderiv j (C.toMvPolyWire v) =
                accPoly st.nodes (st.wireAcc v) * MvPolynomial.pderiv j (C.toMvPolyWire v) +
                  (if v = u then (MvPolynomial.C w * uWirePoly st.nodes srcWire) *
                    MvPolynomial.pderiv j (C.toMvPolyWire u) else 0) := by
              intro v _; by_cases hvu : v = u
              · subst hvu; simp only [↓reduceIte, accPoly, List.map_cons, List.sum_cons]; ring
              · simp [hvu]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_range.mpr hu, ↓reduceIte]
            ring

private theorem bsPushSumEdges_preserves {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (k adjWire : ℕ) (es : List (ℕ × R)) (st : BSBinState R N)
    (hk : k < C.nodes.length)
    (hes_lt : ∀ e ∈ es, e.1 < k)
    (hadj_lt : adjWire < st.nodes.length)
    (hadj_dep : ∀ e ∈ es, uWireDepth st.nodes adjWire + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes e.1)
    (hwire_lt : ∀ v < k, ∀ e ∈ (st.wireAcc v).2, e.1 < st.nodes.length)
    (hvar_lt : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2, e.1 < st.nodes.length)
    (hvar_empty : ∀ v < k, ∀ i, (C.nodes[v]?.map UCircNode.kind) = some (.var i) →
      st.wireAcc v = (false, []))
    (hconst_empty : ∀ v < k, (C.nodes[v]?.map UCircNode.kind) = some .constOne →
      st.wireAcc v = (false, []))
    (hwire_dep : ∀ v < k, ∀ e ∈ (st.wireAcc v).2,
      uWireDepth st.nodes e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes v)
    (hvar_dep : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2,
      uWireDepth st.nodes e.1 + 1 ≤ 3 * C.depth) :
    let st' := bsPushSumEdges C.nodes adjWire st es
    st'.nodes = st.nodes ∧
    (∀ v < k, ∀ e ∈ (st'.wireAcc v).2, e.1 < st'.nodes.length) ∧
    (∀ i : Fin N, ∀ e ∈ (st'.varAcc i).2, e.1 < st'.nodes.length) ∧
    (∀ v < k, ∀ i, (C.nodes[v]?.map UCircNode.kind) = some (.var i) →
      st'.wireAcc v = (false, [])) ∧
    (∀ v < k, (C.nodes[v]?.map UCircNode.kind) = some .constOne →
      st'.wireAcc v = (false, [])) ∧
    (∀ v < k, ∀ e ∈ (st'.wireAcc v).2,
      uWireDepth st'.nodes e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes v) ∧
    (∀ i : Fin N, ∀ e ∈ (st'.varAcc i).2,
      uWireDepth st'.nodes e.1 + 1 ≤ 3 * C.depth) ∧
    (∑ v ∈ Finset.range k, accEdges (st'.wireAcc v)) +
      (∑ i : Fin N, accEdges (st'.varAcc i)) ≤
      (∑ v ∈ Finset.range k, accEdges (st.wireAcc v)) +
      (∑ i : Fin N, accEdges (st.varAcc i)) + es.length ∧
    (∀ j : Fin N,
      (∑ v ∈ Finset.range k, accPoly st'.nodes (st'.wireAcc v) *
        MvPolynomial.pderiv j (C.toMvPolyWire v)) + accPoly st'.nodes (st'.varAcc j) =
      (∑ v ∈ Finset.range k, accPoly st.nodes (st.wireAcc v) *
        MvPolynomial.pderiv j (C.toMvPolyWire v)) + accPoly st.nodes (st.varAcc j) +
        uWirePoly st.nodes adjWire *
          (es.map fun (u, w) => MvPolynomial.C w * MvPolynomial.pderiv j (C.toMvPolyWire u)).sum) := by
  induction es generalizing st with
  | nil =>
      refine ⟨rfl, hwire_lt, hvar_lt, hvar_empty, hconst_empty, hwire_dep, hvar_dep, le_rfl,
        fun j => by simp [bsPushSumEdges]⟩
  | cons e es ih =>
      rcases e with ⟨u, w⟩
      obtain ⟨hnd1, hwl1, hvl1, hve1, hce1, hwd1, hvd1, hbud1, hpd1⟩ :=
        bsPushEdge_preserves C k u adjWire w st hk (hes_lt _ List.mem_cons_self) hadj_lt
          (hadj_dep _ List.mem_cons_self) hwire_lt hvar_lt hvar_empty hconst_empty hwire_dep hvar_dep
      set st1 := bsPushEdge C.nodes st u adjWire w
      have ih' := ih st1
        (fun e he => hes_lt e (List.mem_cons_of_mem _ he))
        (by rw [hnd1]; exact hadj_lt)
        (fun e he => by rw [hnd1]; exact hadj_dep e (List.mem_cons_of_mem _ he))
        hwl1 hvl1 hve1 hce1 hwd1 hvd1
      obtain ⟨hnd2, hwl2, hvl2, hve2, hce2, hwd2, hvd2, hbud2, hpd2⟩ := ih'
      refine ⟨by simpa [bsPushSumEdges, st1] using hnd2.trans hnd1, hwl2, hvl2, hve2, hce2,
        hwd2, hvd2, ?_, ?_⟩
      · change (∑ v ∈ Finset.range k, accEdges ((bsPushSumEdges C.nodes adjWire st1 es).wireAcc v)) +
            (∑ i : Fin N, accEdges ((bsPushSumEdges C.nodes adjWire st1 es).varAcc i)) ≤ _
        simp only [List.length_cons]
        omega
      · intro j
        change (∑ v ∈ Finset.range k,
            accPoly (bsPushSumEdges C.nodes adjWire st1 es).nodes
              ((bsPushSumEdges C.nodes adjWire st1 es).wireAcc v) *
              MvPolynomial.pderiv j (C.toMvPolyWire v)) +
            accPoly (bsPushSumEdges C.nodes adjWire st1 es).nodes
              ((bsPushSumEdges C.nodes adjWire st1 es).varAcc j) = _
        rw [hpd2 j, hpd1 j, hnd1]
        simp only [List.map_cons, List.sum_cons]
        ring

private theorem pderiv_list_sum {R : Type} [CommRing R] {N : ℕ} (j : Fin N)
    (ps : List (MvPolynomial (Fin N) R)) :
    MvPolynomial.pderiv j ps.sum = (ps.map (MvPolynomial.pderiv j)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [map_add, ih]

private theorem bsStepNode_inv {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (hwf : C.WellFormed = true) (hbin : C.maxProdFanin ≤ 2)
    (k : ℕ) (hk : k < C.nodes.length) (st : BSBinState R N) (hinv : BSBinInv C (k + 1) st) :
    BSBinInv C k (bsStepNode C.nodes C.nodes.length (C.nodes.length + 1) k st) := by
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true] at hwf'
  have hvalC : uGraphNodesValidFrom 0
      (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := hwf'.1
  have hgetk : C.nodes[k]? = some (C.nodes[k]) := List.getElem?_eq_getElem hk
  have hgetDk : C.nodes.getD k ⟨.constOne, []⟩ = C.nodes[k] := by
    rw [List.getD_eq_getElem?_getD, hgetk]; rfl
  have hk_valid : ((C.nodes[k]).kind = .constOne ∨ (∃ i, (C.nodes[k]).kind = .var i) →
      (C.nodes[k]).edges = []) ∧
      ∀ e ∈ (C.nodes[k]).edges, e.1 < k := by
    have hv := (uGraphNodesValidFrom_iff _ 0).mp hvalC k (by simpa using hk)
    simp only [Nat.zero_add, List.getElem_map, UGraphNode.valid, Bool.and_eq_true,
      List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hv
    refine ⟨?_, hv.2⟩
    intro hk_leaf
    have hemp : ((C.nodes[k]).edges.map Prod.fst).isEmpty = true := by
      rcases hk_leaf with h | ⟨i, h⟩ <;> simpa [h] using hv.1
    cases hed : (C.nodes[k]).edges with
    | nil => rfl
    | cons _ _ => rw [hed] at hemp; simp at hemp
  have hwirek : C.toMvPolyWire k =
      (C.nodes[k]).evalStep MvPolynomial.C MvPolynomial.X
        ((C.nodes.take k).foldl
          (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) :=
    uWirePoly_getD_eq_step C.nodes hk
  have htake_eq : ∀ u < k,
      ((C.nodes.take k).foldl
        (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0 =
        C.toMvPolyWire u := by
    intro u hu
    have hsplit : C.nodes = C.nodes.take k ++ C.nodes.drop k := (List.take_append_drop k C.nodes).symm
    have hlt_take : u < (C.nodes.take k).length := by
      rw [List.length_take_of_le (Nat.le_of_lt hk)]; exact hu
    change uWirePoly (C.nodes.take k) u = uWirePoly C.nodes u
    conv_rhs => rw [hsplit]
    exact (uWirePoly_append_left (C.nodes.take k) (C.nodes.drop k) hlt_take).symm
  have hbud_split := hinv.edge_budget
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hgetDk] at hbud_split
  have hzero_edge_empty : C.size = 0 → (C.nodes[k]).edges = [] := by
    intro h0
    have hle : (C.nodes[k]).edges.length ≤ C.size := by
      rw [uCirc_size_eq_uTotalEdges, ← sum_range_edges_eq_uTotalEdges]
      have hmem : k ∈ Finset.range C.nodes.length := Finset.mem_range.mpr hk
      have h1 := Finset.single_le_sum (f := fun u => (C.nodes.getD u ⟨.constOne, []⟩).edges.length)
        (fun _ _ => Nat.zero_le _) hmem
      rw [hgetDk] at h1
      exact h1
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hst_unchanged_inv : (C.nodes[k]).edges = [] →
      (∀ j : Fin N, accPoly st.nodes (st.wireAcc k) * MvPolynomial.pderiv j (C.toMvPolyWire k) = 0) →
      BSBinInv C k st := by
    intro hed0 hp0
    refine ⟨hinv.prefix_nodes, hinv.valid,
      fun u hu => hinv.wire_lt u (Nat.lt_succ_of_lt hu), hinv.var_lt,
      fun u hu => hinv.wire_var_empty u (Nat.lt_succ_of_lt hu),
      fun u hu => hinv.wire_const_empty u (Nat.lt_succ_of_lt hu),
      fun u hu => hinv.wire_dep u (Nat.lt_succ_of_lt hu), hinv.var_dep, hinv.all_dep,
      ?_, ?_, ?_⟩
    · simp only [hed0, List.length_nil] at hbud_split
      omega
    · intro h0
      obtain ⟨hn0, hw0, hv0⟩ := hinv.zero_edges h0
      exact ⟨hn0, fun u hu => hw0 u (Nat.lt_succ_of_lt hu), hv0⟩
    · intro j
      have hp := hinv.pderiv_inv j
      rw [Finset.sum_range_succ, hp0 j, add_zero] at hp
      exact hp
  obtain ⟨hone_lt, hzero_lt, hone_poly, hzero_poly, hone_dep, hzero_dep, hpref_poly, hpref_dep⟩ :=
    bs_prefix_one_zero C hinv.prefix_nodes
  unfold bsStepNode
  rw [hgetk]
  cases hnd : C.nodes[k] with
  | mk kind edges =>
      dsimp only
      cases kind with
      | constOne =>
          apply hst_unchanged_inv
          · exact hk_valid.1 (Or.inl (by rw [hnd]))
          · intro j; rw [hwirek, hnd]; simp [UCircNode.evalStep]
      | var i =>
          apply hst_unchanged_inv
          · exact hk_valid.1 (Or.inr ⟨i, by rw [hnd]⟩)
          · intro j
            have hwe := hinv.wire_var_empty k (Nat.lt_succ_self k) i (by rw [hgetk, hnd]; rfl)
            simp [hwe, accPoly]
      | sum =>
          cases edges with
          | nil =>
              apply hst_unchanged_inv (by rw [hnd])
              intro j; rw [hwirek, hnd]; simp [UCircNode.evalStep]
          | cons e0 es0 =>
              dsimp only
              have hne_size : C.size ≠ 0 := by
                intro h0; have := hzero_edge_empty h0; rw [hnd] at this; cases this
              let es := e0 :: es0
              have hes_lt : ∀ e ∈ es, e.1 < k := fun e he => hk_valid.2 e (by rw [hnd]; exact he)
              have hdep_child : ∀ e ∈ es, uWireDepth C.nodes e.1 + 1 ≤ uWireDepth C.nodes k := by
                intro e he
                have hchild := uGraphNodeDepths_child_lt_parent (u := e.1)
                  (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N))
                  hvalC (by simpa using hk) (by simp [List.getElem_map, hnd])
                  (by simp only [List.getElem_map, hnd]; exact List.mem_map_of_mem he)
                simpa [uWireDepth] using hchild
              set Dk := 3 * C.depth - 2 * uWireDepth C.nodes k
              obtain ⟨⟨ext1, hext1⟩, hadj_lt, hval1, hadj_poly, hadj_dep, hnew_dep1, htot1, _⟩ :=
                bsEmitAcc_spec C.nodes.length (C.nodes.length + 1) st.nodes (st.wireAcc k)
                  hone_lt hzero_lt hone_poly hzero_poly hone_dep hzero_dep hinv.valid
                  (hinv.wire_lt k (Nat.lt_succ_self k)) Dk (hinv.wire_dep k (Nat.lt_succ_self k))
              set res1 := bsEmitAcc C.nodes.length (C.nodes.length + 1) st.nodes (st.wireAcc k)
              set nodes1 := res1.1
              set adjW := res1.2
              have hlen_le1 : st.nodes.length ≤ nodes1.length := by rw [hext1]; simp
              have hpref1 : ∃ ext, nodes1 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext := by
                obtain ⟨ext0, hext0⟩ := hinv.prefix_nodes
                exact ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩
              have hadj_dep_child : ∀ e ∈ es,
                  uWireDepth nodes1 adjW + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes e.1 := by
                intro e he
                have hck := hdep_child e he
                have hdk_le : uWireDepth C.nodes k ≤ C.depth := uCirc_depth_ge_uWireDepth C k
                have : uWireDepth nodes1 adjW ≤ Dk := hadj_dep
                omega
              have hwl1 : ∀ u < k, ∀ e ∈ (st.wireAcc u).2, e.1 < nodes1.length :=
                fun u hu e he => lt_of_lt_of_le (hinv.wire_lt u (Nat.lt_succ_of_lt hu) e he) hlen_le1
              have hvl1 : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2, e.1 < nodes1.length :=
                fun i e he => lt_of_lt_of_le (hinv.var_lt i e he) hlen_le1
              have hwd1 : ∀ u < k, ∀ e ∈ (st.wireAcc u).2,
                  uWireDepth nodes1 e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u := by
                intro u hu e he
                rw [hext1, uWireDepth_append_left st.nodes ext1 (hinv.wire_lt u (Nat.lt_succ_of_lt hu) e he)]
                exact hinv.wire_dep u (Nat.lt_succ_of_lt hu) e he
              have hvd1 : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2,
                  uWireDepth nodes1 e.1 + 1 ≤ 3 * C.depth := by
                intro i e he
                rw [hext1, uWireDepth_append_left st.nodes ext1 (hinv.var_lt i e he)]
                exact hinv.var_dep i e he
              have hall_dep1 : ∀ v < nodes1.length, uWireDepth nodes1 v ≤ 3 * C.depth := by
                intro v hv
                by_cases hvs : v < st.nodes.length
                · rw [hext1, uWireDepth_append_left st.nodes ext1 hvs]
                  exact hinv.all_dep v hvs
                · exact le_trans (hnew_dep1 v hv (Nat.le_of_not_lt hvs)) (Nat.sub_le _ _)
              obtain ⟨hnd2, hwl2, hvl2, hve2, hce2, hwd2, hvd2, hbud2, hpd2⟩ :=
                bsPushSumEdges_preserves C k adjW es { st with nodes := nodes1 } hk hes_lt hadj_lt
                  hadj_dep_child hwl1 hvl1
                  (fun u hu => hinv.wire_var_empty u (Nat.lt_succ_of_lt hu))
                  (fun u hu => hinv.wire_const_empty u (Nat.lt_succ_of_lt hu))
                  hwd1 hvd1
              refine ⟨by rw [hnd2]; exact hpref1, by rw [hnd2]; exact hval1,
                hwl2, hvl2, hve2, hce2, hwd2, hvd2, by rw [hnd2]; exact hall_dep1,
                ?_, fun h0 => absurd h0 hne_size, ?_⟩
              · rw [show uTotalEdges (bsPushSumEdges C.nodes adjW { st with nodes := nodes1 } (e0 :: es0)).nodes =
                    uTotalEdges nodes1 from congrArg uTotalEdges hnd2]
                have hed_len : (C.nodes[k]).edges.length = es.length := by rw [hnd]
                rw [hed_len] at hbud_split
                have : uTotalEdges nodes1 ≤ uTotalEdges st.nodes + accEdges (st.wireAcc k) := htot1
                dsimp only [es] at hbud2 hed_len hbud_split ⊢
                omega
              · intro j
                rw [hpd2 j]
                dsimp only
                have hsum_eq :
                    (∑ u ∈ Finset.range k, accPoly nodes1 (st.wireAcc u) *
                      MvPolynomial.pderiv j (C.toMvPolyWire u)) =
                    (∑ u ∈ Finset.range k, accPoly st.nodes (st.wireAcc u) *
                      MvPolynomial.pderiv j (C.toMvPolyWire u)) := by
                  apply Finset.sum_congr rfl
                  intro u hu
                  rw [hext1, accPoly_append_left st.nodes ext1 (st.wireAcc u)
                    (hinv.wire_lt u (Nat.lt_succ_of_lt (Finset.mem_range.mp hu)))]
                have hvar_eq : accPoly nodes1 (st.varAcc j) = accPoly st.nodes (st.varAcc j) := by
                  rw [hext1, accPoly_append_left st.nodes ext1 (st.varAcc j) (hinv.var_lt j)]
                rw [hsum_eq, hvar_eq, hadj_poly]
                have hpk : MvPolynomial.pderiv j (C.toMvPolyWire k) =
                    (es.map fun (u, w) => MvPolynomial.C w * MvPolynomial.pderiv j (C.toMvPolyWire u)).sum := by
                  rw [hwirek, uCircEvalStep_sum _ _ _ _ (by rw [hnd]), hnd]
                  dsimp only [es]
                  rw [pderiv_list_sum, List.map_map]
                  congr 1
                  apply List.map_congr_left
                  intro e he
                  rcases e with ⟨u, w⟩
                  dsimp only [Function.comp_def]
                  rw [htake_eq u (hes_lt (u, w) he), MvPolynomial.pderiv_C_mul]
                have hp := hinv.pderiv_inv j
                rw [Finset.sum_range_succ, hpk] at hp
                rw [hp]; ring
      | prod =>
          have hlen_le2 : edges.length ≤ 2 := by
            have := (uCirc_maxProdFanin_le_iff C 2).mp hbin (C.nodes[k]) (List.getElem_mem hk)
              (by rw [hnd])
            simpa [hnd] using this
          cases edges with
          | nil =>
              apply hst_unchanged_inv (by rw [hnd])
              intro j; rw [hwirek, hnd]; simp [UCircNode.evalStep]
          | cons e1 es1 =>
              rcases e1 with ⟨u₁, w₁⟩
              have hne_size : C.size ≠ 0 := by
                intro h0; have := hzero_edge_empty h0; rw [hnd] at this; cases this
              cases es1 with
              | nil =>
                  dsimp only
                  have hu₁_lt : u₁ < k := hk_valid.2 (u₁, w₁) (by rw [hnd]; simp)
                  have hdep_u1 : uWireDepth C.nodes u₁ + 1 ≤ uWireDepth C.nodes k := by
                    have hchild := uGraphNodeDepths_child_lt_parent (u := u₁)
                      (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N))
                      hvalC (by simpa using hk) (by simp [List.getElem_map, hnd])
                      (by simp [List.getElem_map, hnd])
                    simpa [uWireDepth] using hchild
                  set Dk := 3 * C.depth - 2 * uWireDepth C.nodes k
                  obtain ⟨⟨ext1, hext1⟩, hadj_lt, hval1, hadj_poly, hadj_dep, hnew_dep1, htot1, _⟩ :=
                    bsEmitAcc_spec C.nodes.length (C.nodes.length + 1) st.nodes (st.wireAcc k)
                      hone_lt hzero_lt hone_poly hzero_poly hone_dep hzero_dep hinv.valid
                      (hinv.wire_lt k (Nat.lt_succ_self k)) Dk (hinv.wire_dep k (Nat.lt_succ_self k))
                  set res1 := bsEmitAcc C.nodes.length (C.nodes.length + 1) st.nodes (st.wireAcc k)
                  set nodes1 := res1.1
                  set adjW := res1.2
                  have hlen_le1 : st.nodes.length ≤ nodes1.length := by rw [hext1]; simp
                  have hpref1 : ∃ ext, nodes1 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext := by
                    obtain ⟨ext0, hext0⟩ := hinv.prefix_nodes
                    exact ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩
                  have hadj_dep_u1 : uWireDepth nodes1 adjW + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u₁ := by
                    have hdk_le : uWireDepth C.nodes k ≤ C.depth := uCirc_depth_ge_uWireDepth C k
                    have : uWireDepth nodes1 adjW ≤ Dk := hadj_dep
                    omega
                  have hwl1 : ∀ u < k, ∀ e ∈ (st.wireAcc u).2, e.1 < nodes1.length :=
                    fun u hu e he => lt_of_lt_of_le (hinv.wire_lt u (Nat.lt_succ_of_lt hu) e he) hlen_le1
                  have hvl1 : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2, e.1 < nodes1.length :=
                    fun i e he => lt_of_lt_of_le (hinv.var_lt i e he) hlen_le1
                  have hwd1 : ∀ u < k, ∀ e ∈ (st.wireAcc u).2,
                      uWireDepth nodes1 e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u := by
                    intro u hu e he
                    rw [hext1, uWireDepth_append_left st.nodes ext1 (hinv.wire_lt u (Nat.lt_succ_of_lt hu) e he)]
                    exact hinv.wire_dep u (Nat.lt_succ_of_lt hu) e he
                  have hvd1 : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2,
                      uWireDepth nodes1 e.1 + 1 ≤ 3 * C.depth := by
                    intro i e he
                    rw [hext1, uWireDepth_append_left st.nodes ext1 (hinv.var_lt i e he)]
                    exact hinv.var_dep i e he
                  have hall_dep1 : ∀ v < nodes1.length, uWireDepth nodes1 v ≤ 3 * C.depth := by
                    intro v hv
                    by_cases hvs : v < st.nodes.length
                    · rw [hext1, uWireDepth_append_left st.nodes ext1 hvs]
                      exact hinv.all_dep v hvs
                    · exact le_trans (hnew_dep1 v hv (Nat.le_of_not_lt hvs)) (Nat.sub_le _ _)
                  obtain ⟨hnd2, hwl2, hvl2, hve2, hce2, hwd2, hvd2, hbud2, hpd2⟩ :=
                    bsPushEdge_preserves C k u₁ adjW w₁ { st with nodes := nodes1 } hk hu₁_lt hadj_lt
                      hadj_dep_u1 hwl1 hvl1
                      (fun u hu => hinv.wire_var_empty u (Nat.lt_succ_of_lt hu))
                      (fun u hu => hinv.wire_const_empty u (Nat.lt_succ_of_lt hu))
                      hwd1 hvd1
                  refine ⟨by rw [hnd2]; exact hpref1, by rw [hnd2]; exact hval1,
                    hwl2, hvl2, hve2, hce2, hwd2, hvd2, by rw [hnd2]; exact hall_dep1,
                    ?_, fun h0 => absurd h0 hne_size, ?_⟩
                  · rw [show uTotalEdges (bsPushEdge C.nodes { st with nodes := nodes1 } u₁ adjW w₁).nodes =
                        uTotalEdges nodes1 from congrArg uTotalEdges hnd2]
                    have hed_len : (C.nodes[k]).edges.length = 1 := by rw [hnd]; rfl
                    rw [hed_len] at hbud_split
                    have : uTotalEdges nodes1 ≤ uTotalEdges st.nodes + accEdges (st.wireAcc k) := htot1
                    dsimp only at hbud2 ⊢
                    omega
                  · intro j
                    rw [hpd2 j]
                    dsimp only
                    have hsum_eq :
                        (∑ u ∈ Finset.range k, accPoly nodes1 (st.wireAcc u) *
                          MvPolynomial.pderiv j (C.toMvPolyWire u)) =
                        (∑ u ∈ Finset.range k, accPoly st.nodes (st.wireAcc u) *
                          MvPolynomial.pderiv j (C.toMvPolyWire u)) := by
                      apply Finset.sum_congr rfl
                      intro u hu
                      rw [hext1, accPoly_append_left st.nodes ext1 (st.wireAcc u)
                        (hinv.wire_lt u (Nat.lt_succ_of_lt (Finset.mem_range.mp hu)))]
                    have hvar_eq : accPoly nodes1 (st.varAcc j) = accPoly st.nodes (st.varAcc j) := by
                      rw [hext1, accPoly_append_left st.nodes ext1 (st.varAcc j) (hinv.var_lt j)]
                    rw [hsum_eq, hvar_eq, hadj_poly]
                    have hpk : MvPolynomial.pderiv j (C.toMvPolyWire k) =
                        MvPolynomial.C w₁ * MvPolynomial.pderiv j (C.toMvPolyWire u₁) := by
                      rw [hwirek, uCircEvalStep_prod _ _ _ _ (by rw [hnd]), hnd]
                      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                      rw [htake_eq u₁ hu₁_lt, MvPolynomial.pderiv_C_mul]
                    have hp := hinv.pderiv_inv j
                    rw [Finset.sum_range_succ, hpk] at hp
                    rw [hp]; ring
              | cons e2 es2 =>
                  dsimp only
                  have hes2_nil : es2 = [] := by
                    simp only [List.length_cons] at hlen_le2
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  subst hes2_nil
                  rcases e2 with ⟨u₂, w₂⟩
                  have hu₁_lt : u₁ < k := hk_valid.2 (u₁, w₁) (by rw [hnd]; simp)
                  have hu₂_lt : u₂ < k := hk_valid.2 (u₂, w₂) (by rw [hnd]; simp)
                  have hdep_u1 : uWireDepth C.nodes u₁ + 1 ≤ uWireDepth C.nodes k := by
                    have hchild := uGraphNodeDepths_child_lt_parent (u := u₁)
                      (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N))
                      hvalC (by simpa using hk) (by simp [List.getElem_map, hnd])
                      (by simp [List.getElem_map, hnd])
                    simpa [uWireDepth] using hchild
                  have hdep_u2 : uWireDepth C.nodes u₂ + 1 ≤ uWireDepth C.nodes k := by
                    have hchild := uGraphNodeDepths_child_lt_parent (u := u₂)
                      (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N))
                      hvalC (by simpa using hk) (by simp [List.getElem_map, hnd])
                      (by simp [List.getElem_map, hnd])
                    simpa [uWireDepth] using hchild
                  set Dk := 3 * C.depth - 2 * uWireDepth C.nodes k
                  obtain ⟨⟨ext1, hext1⟩, hadj_lt, hval1, hadj_poly, hadj_dep, hnew_dep1, htot1, _⟩ :=
                    bsEmitAcc_spec C.nodes.length (C.nodes.length + 1) st.nodes (st.wireAcc k)
                      hone_lt hzero_lt hone_poly hzero_poly hone_dep hzero_dep hinv.valid
                      (hinv.wire_lt k (Nat.lt_succ_self k)) Dk (hinv.wire_dep k (Nat.lt_succ_self k))
                  set res1 := bsEmitAcc C.nodes.length (C.nodes.length + 1) st.nodes (st.wireAcc k)
                  set nodes1 := res1.1
                  set adjW := res1.2
                  set p1Idx := nodes1.length
                  set p2Idx := nodes1.length + 1
                  let nd1 : UCircNode R N := ⟨.prod, [(u₂, w₁ * w₂), (adjW, 1)]⟩
                  let nd2 : UCircNode R N := ⟨.prod, [(u₁, w₁ * w₂), (adjW, 1)]⟩
                  set nodes2 := nodes1 ++ [nd1, nd2]
                  have hpref1 : ∃ ext, nodes1 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext := by
                    obtain ⟨ext0, hext0⟩ := hinv.prefix_nodes
                    exact ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩
                  have hpref2 : ∃ ext, nodes2 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext := by
                    obtain ⟨ext0, hext0⟩ := hpref1
                    exact ⟨ext0 ++ [nd1, nd2], by dsimp only [nodes2]; rw [hext0, List.append_assoc]⟩
                  have hC_le_n1 : C.nodes.length ≤ nodes1.length := by
                    obtain ⟨ext0, hext0⟩ := hpref1; rw [hext0]; simp
                  have hu₁_lt_n1 : u₁ < nodes1.length := lt_of_lt_of_le (lt_trans hu₁_lt hk) hC_le_n1
                  have hu₂_lt_n1 : u₂ < nodes1.length := lt_of_lt_of_le (lt_trans hu₂_lt hk) hC_le_n1
                  have hval2 : uGraphNodesValidFrom 0
                      (nodes2.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := by
                    have hsp : nodes2 = (nodes1 ++ [nd1]) ++ [nd2] := by simp [nodes2]
                    rw [hsp, List.map_append, List.map_singleton, uGraphNodesValidFrom_snoc,
                      List.map_append, List.map_singleton, uGraphNodesValidFrom_snoc]
                    refine ⟨⟨hval1, ?_⟩, ?_⟩
                    · simp only [nd1, UGraphNode.valid, List.length_map, List.map_cons, List.map_nil,
                        Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                        decide_eq_true_eq]
                      exact ⟨hu₂_lt_n1, hadj_lt⟩
                    · simp only [nd2, UGraphNode.valid, List.length_map, List.length_append,
                        List.length_singleton, List.map_cons, List.map_nil, Bool.true_and,
                        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                        decide_eq_true_eq]
                      exact ⟨Nat.lt_succ_of_lt hu₁_lt_n1, Nat.lt_succ_of_lt hadj_lt⟩
                  obtain ⟨_, _, _, _, _, _, hpref1_poly, hpref1_dep⟩ := bs_prefix_one_zero C hpref1
                  have hp1_poly : uWirePoly nodes2 p1Idx =
                      MvPolynomial.C (w₁ * w₂) * C.toMvPolyWire u₂ * uWirePoly nodes1 adjW := by
                    have hsp : nodes2 = (nodes1 ++ [nd1]) ++ [nd2] := by simp [nodes2]
                    rw [hsp, uWirePoly_append_left (nodes1 ++ [nd1]) [nd2] (by simp [p1Idx])]
                    rw [uWirePoly_snoc_last]
                    simp only [nd1, UCircNode.evalStep, List.map_cons, List.map_nil, List.prod_cons,
                      List.prod_nil, mul_one, map_one, one_mul]
                    change MvPolynomial.C (w₁ * w₂) * uWirePoly nodes1 u₂ * uWirePoly nodes1 adjW = _
                    rw [hpref1_poly u₂ (lt_trans hu₂_lt hk)]
                  have hp2_poly : uWirePoly nodes2 p2Idx =
                      MvPolynomial.C (w₁ * w₂) * C.toMvPolyWire u₁ * uWirePoly nodes1 adjW := by
                    have hsp : nodes2 = (nodes1 ++ [nd1]) ++ [nd2] := by simp [nodes2]
                    have hlen1 : (nodes1 ++ [nd1]).length = p2Idx := by simp [p2Idx]
                    rw [hsp, ← hlen1, uWirePoly_snoc_last]
                    simp only [nd2, UCircNode.evalStep, List.map_cons, List.map_nil, List.prod_cons,
                      List.prod_nil, mul_one, map_one, one_mul]
                    change MvPolynomial.C (w₁ * w₂) * uWirePoly (nodes1 ++ [nd1]) u₁ *
                      uWirePoly (nodes1 ++ [nd1]) adjW = _
                    rw [uWirePoly_append_left nodes1 [nd1] hu₁_lt_n1,
                      uWirePoly_append_left nodes1 [nd1] hadj_lt,
                      hpref1_poly u₁ (lt_trans hu₁_lt hk)]
                  have hdk_le : uWireDepth C.nodes k ≤ C.depth := uCirc_depth_ge_uWireDepth C k
                  have hp1_dep : uWireDepth nodes2 p1Idx ≤ Dk + 1 := by
                    have hsp : nodes2 = (nodes1 ++ [nd1]) ++ [nd2] := by simp [nodes2]
                    rw [hsp, uWireDepth_append_left (nodes1 ++ [nd1]) [nd2] (by simp [p1Idx])]
                    unfold uWireDepth
                    rw [List.map_append, List.map_singleton]
                    have hlen : (nodes1.map fun nd =>
                        (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = p1Idx :=
                      List.length_map _
                    rw [← hlen, uGraphNodeDepths_snoc_last]
                    apply uGraphNode_depthStep_le
                    intro _ _
                    have hmax : ([u₂, adjW]).foldl (fun acc u =>
                        max acc (((nodes1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
                          (fun ds gnd => ds ++ [gnd.depthStep ds]) []).getD u 0)) 0 ≤ Dk := by
                      apply list_foldl_max_getD_le
                      intro v hv
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                      rcases hv with hv | hv
                      · rw [hv]; change uWireDepth nodes1 u₂ ≤ Dk
                        rw [hpref1_dep u₂ (lt_trans hu₂_lt hk)]; omega
                      · rw [hv]; exact hadj_dep
                    simp only [nd1, List.map_cons, List.map_nil]
                    have := Nat.add_le_add_left hmax 1; omega
                  have hp2_dep : uWireDepth nodes2 p2Idx ≤ Dk + 1 := by
                    have hsp : nodes2 = (nodes1 ++ [nd1]) ++ [nd2] := by simp [nodes2]
                    rw [hsp]
                    unfold uWireDepth
                    rw [List.map_append, List.map_singleton]
                    have hlen : ((nodes1 ++ [nd1]).map fun nd =>
                        (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = p2Idx := by
                      simp [p2Idx]
                    rw [← hlen, uGraphNodeDepths_snoc_last]
                    apply uGraphNode_depthStep_le
                    intro _ _
                    have hmax : ([u₁, adjW]).foldl (fun acc u =>
                        max acc ((((nodes1 ++ [nd1]).map fun nd =>
                          (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
                          (fun ds gnd => ds ++ [gnd.depthStep ds]) []).getD u 0)) 0 ≤ Dk := by
                      apply list_foldl_max_getD_le
                      intro v hv
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                      rcases hv with hv | hv
                      · rw [hv]; change uWireDepth (nodes1 ++ [nd1]) u₁ ≤ Dk
                        rw [uWireDepth_append_left nodes1 [nd1] hu₁_lt_n1,
                          hpref1_dep u₁ (lt_trans hu₁_lt hk)]; omega
                      · rw [hv]; change uWireDepth (nodes1 ++ [nd1]) adjW ≤ Dk
                        rw [uWireDepth_append_left nodes1 [nd1] hadj_lt]; exact hadj_dep
                    simp only [nd2, List.map_cons, List.map_nil]
                    have := Nat.add_le_add_left hmax 1; omega
                  have hp1_dep_u1 : uWireDepth nodes2 p1Idx + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u₁ := by
                    omega
                  have hp2_dep_u2 : uWireDepth nodes2 p2Idx + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u₂ := by
                    omega
                  have hlen_le2 : st.nodes.length ≤ nodes2.length := by
                    dsimp only [nodes2]; rw [hext1]; simp
                  have hext2 : nodes2 = st.nodes ++ (ext1 ++ [nd1, nd2]) := by
                    dsimp only [nodes2]; rw [hext1, List.append_assoc]
                  have hwl2_pre : ∀ u < k, ∀ e ∈ (st.wireAcc u).2, e.1 < nodes2.length :=
                    fun u hu e he => lt_of_lt_of_le (hinv.wire_lt u (Nat.lt_succ_of_lt hu) e he) hlen_le2
                  have hvl2_pre : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2, e.1 < nodes2.length :=
                    fun i e he => lt_of_lt_of_le (hinv.var_lt i e he) hlen_le2
                  have hwd2_pre : ∀ u < k, ∀ e ∈ (st.wireAcc u).2,
                      uWireDepth nodes2 e.1 + 1 ≤ 3 * C.depth - 2 * uWireDepth C.nodes u := by
                    intro u hu e he
                    rw [hext2, uWireDepth_append_left st.nodes _ (hinv.wire_lt u (Nat.lt_succ_of_lt hu) e he)]
                    exact hinv.wire_dep u (Nat.lt_succ_of_lt hu) e he
                  have hvd2_pre : ∀ i : Fin N, ∀ e ∈ (st.varAcc i).2,
                      uWireDepth nodes2 e.1 + 1 ≤ 3 * C.depth := by
                    intro i e he
                    rw [hext2, uWireDepth_append_left st.nodes _ (hinv.var_lt i e he)]
                    exact hinv.var_dep i e he
                  have hall_dep2 : ∀ v < nodes2.length, uWireDepth nodes2 v ≤ 3 * C.depth := by
                    intro v hv
                    by_cases hvn1 : v < nodes1.length
                    · rw [uWireDepth_append_left nodes1 [nd1, nd2] hvn1]
                      by_cases hvs : v < st.nodes.length
                      · rw [hext1, uWireDepth_append_left st.nodes ext1 hvs]
                        exact hinv.all_dep v hvs
                      · exact le_trans (hnew_dep1 v hvn1 (Nat.le_of_not_lt hvs)) (Nat.sub_le _ _)
                    · by_cases hvp1 : v = p1Idx
                      · subst hvp1; omega
                      · have hvp2 : v = p2Idx := by simp [nodes2] at hv; omega
                        subst hvp2; omega
                  obtain ⟨hnd_a, hwl_a, hvl_a, hve_a, hce_a, hwd_a, hvd_a, hbud_a, hpd_a⟩ :=
                    bsPushEdge_preserves C k u₁ p1Idx 1 { st with nodes := nodes2 } hk hu₁_lt
                      (by simp [nodes2, p1Idx]) hp1_dep_u1 hwl2_pre hvl2_pre
                      (fun u hu => hinv.wire_var_empty u (Nat.lt_succ_of_lt hu))
                      (fun u hu => hinv.wire_const_empty u (Nat.lt_succ_of_lt hu))
                      hwd2_pre hvd2_pre
                  set st_a := bsPushEdge C.nodes { st with nodes := nodes2 } u₁ p1Idx 1
                  obtain ⟨hnd_b, hwl_b, hvl_b, hve_b, hce_b, hwd_b, hvd_b, hbud_b, hpd_b⟩ :=
                    bsPushEdge_preserves C k u₂ p2Idx 1 st_a hk hu₂_lt
                      (by rw [hnd_a]; simp [nodes2, p2Idx]) (by rw [hnd_a]; exact hp2_dep_u2)
                      hwl_a hvl_a hve_a hce_a hwd_a hvd_a
                  refine ⟨by rw [hnd_b, hnd_a]; exact hpref2, by rw [hnd_b, hnd_a]; exact hval2,
                    hwl_b, hvl_b, hve_b, hce_b, hwd_b, hvd_b, by rw [hnd_b, hnd_a]; exact hall_dep2,
                    ?_, fun h0 => absurd h0 hne_size, ?_⟩
                  · rw [show uTotalEdges (bsPushEdge C.nodes st_a u₂ p2Idx 1).nodes = uTotalEdges nodes2 from
                      congrArg uTotalEdges (hnd_b.trans hnd_a)]
                    have htot2 : uTotalEdges nodes2 = uTotalEdges nodes1 + 4 := by
                      simp [nodes2, nd1, nd2, uTotalEdges]
                    have hed_len : (C.nodes[k]).edges.length = 2 := by rw [hnd]; rfl
                    rw [hed_len] at hbud_split
                    have : uTotalEdges nodes1 ≤ uTotalEdges st.nodes + accEdges (st.wireAcc k) := htot1
                    dsimp only at hbud_a hbud_b ⊢
                    omega
                  · intro j
                    rw [hpd_b j, hpd_a j, hnd_a]
                    dsimp only
                    have hsum_eq :
                        (∑ u ∈ Finset.range k, accPoly nodes2 (st.wireAcc u) *
                          MvPolynomial.pderiv j (C.toMvPolyWire u)) =
                        (∑ u ∈ Finset.range k, accPoly st.nodes (st.wireAcc u) *
                          MvPolynomial.pderiv j (C.toMvPolyWire u)) := by
                      apply Finset.sum_congr rfl
                      intro u hu
                      rw [hext2, accPoly_append_left st.nodes _ (st.wireAcc u)
                        (hinv.wire_lt u (Nat.lt_succ_of_lt (Finset.mem_range.mp hu)))]
                    have hvar_eq : accPoly nodes2 (st.varAcc j) = accPoly st.nodes (st.varAcc j) := by
                      rw [hext2, accPoly_append_left st.nodes _ (st.varAcc j) (hinv.var_lt j)]
                    rw [hsum_eq, hvar_eq, hp1_poly, hp2_poly, hadj_poly]
                    have hpk : MvPolynomial.pderiv j (C.toMvPolyWire k) =
                        (MvPolynomial.C (w₁ * w₂) * C.toMvPolyWire u₂) *
                          MvPolynomial.pderiv j (C.toMvPolyWire u₁) +
                        (MvPolynomial.C (w₁ * w₂) * C.toMvPolyWire u₁) *
                          MvPolynomial.pderiv j (C.toMvPolyWire u₂) := by
                      rw [hwirek, uCircEvalStep_prod _ _ _ _ (by rw [hnd]), hnd]
                      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                      rw [htake_eq u₁ hu₁_lt, htake_eq u₂ hu₂_lt, MvPolynomial.pderiv_mul,
                        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul, map_mul]
                      ring
                    have hp := hinv.pderiv_inv j
                    rw [Finset.sum_range_succ, hpk] at hp
                    rw [hp]; simp only [map_one, one_mul]; ring

private theorem bsReverseSweep_inv {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (hwf : C.WellFormed = true) (hbin : C.maxProdFanin ≤ 2)
    (k : ℕ) (hk : k ≤ C.nodes.length) (st : BSBinState R N) (hinv : BSBinInv C k st) :
    BSBinInv C 0 (bsReverseSweep C.nodes C.nodes.length (C.nodes.length + 1) k st) := by
  induction k generalizing st with
  | zero => exact hinv
  | succ k ih =>
      exact ih (Nat.le_of_succ_le hk) _ (bsStepNode_inv C hwf hbin k hk st hinv)

private theorem bsEmitVarOuts_spec {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (varAcc : Fin N → Bool × List (ℕ × R))
    (t : ℕ) (ht : t ≤ N) (nodes0 : List (UCircNode R N)) (outs0 : Fin N → ℕ)
    (hpref0 : ∃ ext, nodes0 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext)
    (hval0 : uGraphNodesValidFrom 0
      (nodes0.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true)
    (hvar_lt : ∀ i : Fin N, ∀ e ∈ (varAcc i).2, e.1 < nodes0.length)
    (hvar_dep : ∀ i : Fin N, ∀ e ∈ (varAcc i).2, uWireDepth nodes0 e.1 + 1 ≤ 3 * C.depth)
    (hall_dep0 : ∀ v < nodes0.length, uWireDepth nodes0 v ≤ 3 * C.depth) :
    let res := bsEmitVarOuts C.nodes.length (C.nodes.length + 1) varAcc t ht (nodes0, outs0)
    (∃ ext, res.1 = nodes0 ++ ext) ∧
    uGraphNodesValidFrom 0
      (res.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true ∧
    (∀ i : Fin N, i.val < t → res.2 i < res.1.length ∧
      uWirePoly res.1 (res.2 i) = accPoly nodes0 (varAcc i)) ∧
    (∀ v < res.1.length, uWireDepth res.1 v ≤ 3 * C.depth) ∧
    uTotalEdges res.1 ≤ uTotalEdges nodes0 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t), accEdges (varAcc i)) ∧
    ((∀ i : Fin N, (varAcc i).2 = []) → res.1 = nodes0) := by
  induction t with
  | zero =>
      refine ⟨⟨[], by simp [bsEmitVarOuts]⟩, hval0, fun i hi => by omega, hall_dep0,
        by simp [bsEmitVarOuts], fun _ => rfl⟩
  | succ t ih =>
      obtain ⟨⟨ext1, hext1⟩, hval1, houts1, hdep1, htot1, hzero1⟩ := ih (Nat.le_of_succ_le ht)
      set res1 := bsEmitVarOuts C.nodes.length (C.nodes.length + 1) varAcc t (Nat.le_of_succ_le ht)
        (nodes0, outs0)
      set nodes1 := res1.1
      set outs1 := res1.2
      have hlen1 : nodes0.length ≤ nodes1.length := by rw [hext1]; simp
      have hpref1 : ∃ ext, nodes1 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext := by
        obtain ⟨ext0, hext0⟩ := hpref0
        exact ⟨ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc]⟩
      obtain ⟨hone_lt, hzero_lt, hone_poly, hzero_poly, hone_dep, hzero_dep, _, _⟩ :=
        bs_prefix_one_zero C hpref1
      let it : Fin N := ⟨t, ht⟩
      have hlt_it : ∀ e ∈ (varAcc it).2, e.1 < nodes1.length :=
        fun e he => lt_of_lt_of_le (hvar_lt it e he) hlen1
      have hdep_it : ∀ e ∈ (varAcc it).2, uWireDepth nodes1 e.1 + 1 ≤ 3 * C.depth := by
        intro e he
        rw [hext1, uWireDepth_append_left nodes0 ext1 (hvar_lt it e he)]
        exact hvar_dep it e he
      obtain ⟨⟨ext2, hext2⟩, hwi_lt, hval2, hwi_poly, hwi_dep, hnew_dep2, htot2, hzero2⟩ :=
        bsEmitAcc_spec C.nodes.length (C.nodes.length + 1) nodes1 (varAcc it)
          hone_lt hzero_lt hone_poly hzero_poly hone_dep hzero_dep hval1 hlt_it (3 * C.depth) hdep_it
      set res2 := bsEmitAcc C.nodes.length (C.nodes.length + 1) nodes1 (varAcc it)
      refine ⟨⟨ext1 ++ ext2, by change res2.1 = nodes0 ++ (ext1 ++ ext2); rw [hext2, hext1, List.append_assoc]⟩,
        hval2, ?_, ?_, ?_, ?_⟩
      · intro i hi
        change (if i = it then res2.2 else outs1 i) < res2.1.length ∧
          uWirePoly res2.1 (if i = it then res2.2 else outs1 i) = accPoly nodes0 (varAcc i)
        by_cases hit : i = it
        · subst hit
          refine ⟨by simpa using hwi_lt, ?_⟩
          simp only [↓reduceIte]
          rw [hwi_poly, hext1, accPoly_append_left nodes0 ext1 (varAcc it) (hvar_lt it)]
        · have hi' : i.val < t := by
            have : i.val ≠ t := fun h => hit (Fin.ext h)
            omega
          obtain ⟨ho_lt, ho_poly⟩ := houts1 i hi'
          refine ⟨by simp only [hit, ↓reduceIte]; rw [hext2]; exact lt_of_lt_of_le ho_lt (by simp), ?_⟩
          simp only [hit, ↓reduceIte]
          rw [hext2, uWirePoly_append_left nodes1 ext2 ho_lt, ho_poly]
      · intro v hv
        change uWireDepth res2.1 v ≤ 3 * C.depth
        by_cases hvn1 : v < nodes1.length
        · rw [hext2, uWireDepth_append_left nodes1 ext2 hvn1]; exact hdep1 v hvn1
        · exact hnew_dep2 v hv (Nat.le_of_not_lt hvn1)
      · have hfilt : Finset.univ.filter (fun i : Fin N => i.val < t + 1) =
            insert it (Finset.univ.filter (fun i : Fin N => i.val < t)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, it]
          omega
        have hnotmem : it ∉ Finset.univ.filter (fun i : Fin N => i.val < t) := by
          simp [it]
        rw [hfilt, Finset.sum_insert hnotmem]
        exact le_trans htot2 (by omega)
      · intro hall0
        simp only [bsEmitVarOuts]
        rw [hzero2 (hall0 it), hzero1 hall0]

/-- **Depth-Preserving Baur-Strassen Theorem on Binary-Product Circuits:**
Every well-formed single-output `UArithCircuit R N 1` with `maxProdFanin ≤ 2` admits a well-formed
`(N + 1)`-output gradient circuit `uCircGradBinary C` over the same commutative ring `R` computing
`C` at output `0` and every partial derivative `∂(C)/∂x_j` at output `j.succ`, with
`size ≤ 5 * C.size` and `depth ≤ 3 * C.depth`. -/
theorem uCircGradBinary_spec {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (hwf : C.WellFormed = true) (hbin : C.maxProdFanin ≤ 2) :
    (uCircGradBinary C).WellFormed = true ∧
    (uCircGradBinary C).size ≤ 5 * C.size ∧
    (uCircGradBinary C).depth ≤ 3 * C.depth ∧
    (uCircGradBinary C).toMvPolyVec 0 = C.toMvPolyVec 0 ∧
    ∀ j : Fin N, (uCircGradBinary C).toMvPolyVec j.succ = MvPolynomial.pderiv j (C.toMvPolyVec 0) := by
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true] at hwf'
  have hout_lt : C.outputs 0 < C.nodes.length := by
    simpa [decide_eq_true_eq] using hwf'.2 0 (List.mem_finRange 0)
  have hinv0 := bsInitState_inv C hwf
  have hinvEnd := bsReverseSweep_inv C hwf hbin C.nodes.length le_rfl _ hinv0
  set stEnd := bsReverseSweep C.nodes C.nodes.length (C.nodes.length + 1) C.nodes.length
    (bsInitState C.nodes (C.outputs 0))
  obtain ⟨⟨extV, hextV⟩, hvalF, houtsF, hdepF, htotF, hzeroF⟩ :=
    bsEmitVarOuts_spec C stEnd.varAcc N le_rfl stEnd.nodes (fun _ => C.nodes.length + 1)
      hinvEnd.prefix_nodes hinvEnd.valid hinvEnd.var_lt hinvEnd.var_dep hinvEnd.all_dep
  set resF := bsEmitVarOuts C.nodes.length (C.nodes.length + 1) stEnd.varAcc N le_rfl
    (stEnd.nodes, fun _ => C.nodes.length + 1)
  have hprefF : ∃ ext, resF.1 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ ext := by
    obtain ⟨ext0, hext0⟩ := hinvEnd.prefix_nodes
    exact ⟨ext0 ++ extV, by rw [hextV, hext0, List.append_assoc]⟩
  obtain ⟨_, _, _, _, _, _, hprefF_poly, _⟩ := bs_prefix_one_zero C hprefF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
      uCircGradBinary, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_map]
    refine ⟨hvalF, fun j _ => ?_⟩
    refine Fin.cases ?_ ?_ j
    · obtain ⟨ext, hext⟩ := hprefF
      change C.outputs 0 < resF.1.length
      rw [hext]; simp; omega
    · intro i; exact (houtsF i i.isLt).1
  · rw [uCirc_size_eq_uTotalEdges]
    change uTotalEdges resF.1 ≤ 5 * C.size
    by_cases hE0 : C.size = 0
    · obtain ⟨hn0, _, hv0⟩ := hinvEnd.zero_edges hE0
      have hres0 : resF.1 = C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩] := by
        rw [hzeroF hv0, hn0]
      rw [hres0]
      have htot0 : uTotalEdges (C.nodes ++ [⟨.constOne, []⟩, ⟨.sum, []⟩]) = C.size := by
        rw [uCirc_size_eq_uTotalEdges]; simp [uTotalEdges]
      rw [htot0, hE0]
    · have hfilt_univ : Finset.univ.filter (fun i : Fin N => i.val < N) = Finset.univ := by
        ext i; simp
      rw [hfilt_univ] at htotF
      have hbud := hinvEnd.edge_budget
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero] at hbud
      omega
  · unfold UArithCircuit.depth UArithGraph.depth UArithCircuit.toGraph
    dsimp only [uCircGradBinary]
    rw [foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
    rcases List.mem_iff_getElem.mp hd with ⟨v, hv, rfl⟩
    let dsF := (resF.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
      (fun ds gnd => ds ++ [gnd.depthStep ds]) []
    have hv' : v < dsF.length := by simpa [dsF, UArithGraph.nodeDepths] using hv
    have hv_len : v < resF.1.length := by
      have hlen : dsF.length = resF.1.length := by
        have h := uGraphNodeDepths_foldl_len
          (resF.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) []
        simpa [dsF] using h
      omega
    have hget : uWireDepth resF.1 v = dsF[v]'hv' := by
      change dsF.getD v 0 = dsF[v]'hv'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv']; rfl
    change dsF[v]'hv' ≤ 3 * C.depth
    rw [← hget]
    exact hdepF v hv_len
  · change uWirePoly resF.1 (C.outputs 0) = C.toMvPolyWire (C.outputs 0)
    exact hprefF_poly (C.outputs 0) hout_lt
  · intro j
    change uWirePoly resF.1 (resF.2 j) = MvPolynomial.pderiv j (C.toMvPolyVec 0)
    rw [(houtsF j j.isLt).2]
    have hp := hinvEnd.pderiv_inv j
    simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hp
    exact hp.symm

/-! ### Binarizing Arbitrary Product Fanin (`uCircBinarizeProd` & `uCircGradGeneral`) -/

/-- Ceiling base-2 logarithm: `0` for `k ≤ 1`, and `Nat.clog 2 k` for `k ≥ 1`. -/
def ceilLog2 (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1

private theorem ceilLog2_two : ceilLog2 2 = 1 := by
  simp [ceilLog2]

private theorem ceilLog2_mono {a b : ℕ} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

private theorem one_le_ceilLog2_of_two_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ ceilLog2 B := by
  calc 1 = ceilLog2 2 := ceilLog2_two.symm
    _ ≤ ceilLog2 B := ceilLog2_mono hB

private theorem ceilLog2_half_lt {k : ℕ} (hk : 3 ≤ k) :
    ceilLog2 ((k + 1) / 2) + 1 ≤ ceilLog2 k := by
  have h1 : ¬ k ≤ 1 := by omega
  have h2 : (k + 1) / 2 ≥ 2 := by omega
  have h3 : ¬ (k + 1) / 2 ≤ 1 := by omega
  unfold ceilLog2
  simp only [h3, h1, ↓reduceIte]
  have hdiv : (k + 1) / 2 - 1 ≤ (k - 1) / 2 := by omega
  have hpos : 2 ≤ k - 1 := by omega
  have hlog : Nat.log 2 ((k - 1) / 2) + 1 = Nat.log 2 (k - 1) :=
    (Nat.log_of_one_lt_of_le (by norm_num) hpos).symm
  have hmono := Nat.log_mono_right (b := 2) hdiv
  omega

/-- Balanced binary product tree reducing a non-empty list of weighted wire inputs `es` into a
single wire whose polynomial value is `(es.map fun (u, w) => C w * wire u).prod`, using only
fanin-`≤ 2` `.prod` gates, at most `2 * es.length` edges, and height at most `ceilLog2 es.length`. -/
private def buildProdTree {R : Type} [One R] {N : ℕ} :
    (fuel : ℕ) → List (UCircNode R N) → List (ℕ × R) → List (UCircNode R N) × (ℕ × R)
  | _, ns, [] => (ns ++ [⟨.prod, []⟩], (ns.length, 1))
  | _, ns, [e] => (ns, e)
  | 0, ns, e :: _ => (ns, e)
  | fuel + 1, ns, es =>
      let mid := es.length / 2
      let (ns1, eL) := buildProdTree fuel ns (es.take mid)
      let (ns2, eR) := buildProdTree fuel ns1 (es.drop mid)
      (ns2 ++ [⟨.prod, [eL, eR]⟩], (ns2.length, 1))

private theorem buildProdTree_spec {R : Type} [CommRing R] {N : ℕ} :
    ∀ (fuel : ℕ) (ns : List (UCircNode R N)) (es : List (ℕ × R)),
      es ≠ [] → es.length ≤ fuel →
      uGraphNodesValidFrom 0 (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true →
      (∀ nd ∈ ns, nd.kind = .prod → nd.edges.length ≤ 2) →
      (∀ e ∈ es, e.1 < ns.length) →
      ∀ (D : ℕ), (∀ e ∈ es, uWireDepth ns e.1 ≤ D) →
      let res := buildProdTree fuel ns es
      (∃ ext, res.1 = ns ++ ext) ∧
      res.2.1 < res.1.length ∧
      uGraphNodesValidFrom 0 (res.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true ∧
      (∀ nd ∈ res.1, nd.kind = .prod → nd.edges.length ≤ 2) ∧
      MvPolynomial.C res.2.2 * uWirePoly res.1 res.2.1 =
        (es.map fun (u, w) => MvPolynomial.C w * uWirePoly ns u).prod ∧
      uWireDepth res.1 res.2.1 ≤ D + ceilLog2 es.length ∧
      (∀ v < res.1.length, v ≥ ns.length → uWireDepth res.1 v ≤ D + ceilLog2 es.length) ∧
      uTotalEdges res.1 + 2 ≤ uTotalEdges ns + 2 * es.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro ns es hne hlen
      exfalso; cases es with | nil => exact hne rfl | cons _ _ => simp at hlen
  | succ fuel ih =>
      intro ns es hne hlen hval hbin hlt D hdep
      cases es with
      | nil => exact absurd rfl hne
      | cons e0 es0 =>
          cases es0 with
          | nil =>
              refine ⟨⟨[], by simp [buildProdTree]⟩, hlt e0 List.mem_cons_self, hval, hbin,
                by simp [buildProdTree], ?_, fun v hv hge => by simp [buildProdTree] at hv; omega,
                by simp [buildProdTree]⟩
              simpa [buildProdTree, ceilLog2] using hdep e0 List.mem_cons_self
          | cons e1 es1 =>
              let es := e0 :: e1 :: es1
              let mid := es.length / 2
              have hlen_fuel : es.length ≤ fuel + 1 := hlen
              have hlen_ge2 : 2 ≤ es.length := by simp [es]
              have hmid_pos : 0 < mid := Nat.div_pos hlen_ge2 (by norm_num)
              have hmid_lt : mid < es.length := Nat.div_lt_self (by omega) (by norm_num)
              have htake_ne : es.take mid ≠ [] := by
                intro h; have := congrArg List.length h
                rw [List.length_take_of_le (Nat.le_of_lt hmid_lt), List.length_nil] at this; omega
              have hdrop_ne : es.drop mid ≠ [] := by
                intro h; have := congrArg List.length h
                rw [List.length_drop, List.length_nil] at this; omega
              have htake_len : (es.take mid).length = mid := List.length_take_of_le (Nat.le_of_lt hmid_lt)
              have hdrop_len : (es.drop mid).length = es.length - mid := List.length_drop
              have htake_le_fuel : (es.take mid).length ≤ fuel := by omega
              have hdrop_le_fuel : (es.drop mid).length ≤ fuel := by omega
              have htake_mem : ∀ e ∈ es.take mid, e ∈ es := fun e he => List.mem_of_mem_take he
              have hdrop_mem : ∀ e ∈ es.drop mid, e ∈ es := fun e he => List.mem_of_mem_drop he
              obtain ⟨⟨ext1, hext1⟩, hL_lt, hval1, hbin1, hL_poly, hL_dep, hL_new, htot1⟩ :=
                ih ns (es.take mid) htake_ne htake_le_fuel hval hbin
                  (fun e he => hlt e (htake_mem e he)) D (fun e he => hdep e (htake_mem e he))
              set res1 := buildProdTree fuel ns (es.take mid)
              set ns1 := res1.1
              set eL := res1.2
              have hlen_ns1 : ns.length ≤ ns1.length := by rw [hext1]; simp
              obtain ⟨⟨ext2, hext2⟩, hR_lt, hval2, hbin2, hR_poly, hR_dep, hR_new, htot2⟩ :=
                ih ns1 (es.drop mid) hdrop_ne hdrop_le_fuel hval1 hbin1
                  (fun e he => lt_of_lt_of_le (hlt e (hdrop_mem e he)) hlen_ns1) D
                  (fun e he => by
                    rw [hext1, uWireDepth_append_left ns ext1 (hlt e (hdrop_mem e he))]
                    exact hdep e (hdrop_mem e he))
              set res2 := buildProdTree fuel ns1 (es.drop mid)
              set ns2 := res2.1
              set eR := res2.2
              have hL_lt2 : eL.1 < ns2.length := lt_of_lt_of_le hL_lt (by rw [hext2]; simp)
              let topNd : UCircNode R N := ⟨.prod, [eL, eR]⟩
              have hlog_L : ceilLog2 (es.take mid).length + 1 ≤ ceilLog2 es.length := by
                rw [htake_len]
                by_cases h2 : es.length = 2
                · simp [mid, h2, ceilLog2]
                · exact le_trans (Nat.add_le_add_right (ceilLog2_mono (by omega)) 1)
                    (ceilLog2_half_lt (by omega))
              have hlog_R : ceilLog2 (es.drop mid).length + 1 ≤ ceilLog2 es.length := by
                rw [hdrop_len]
                by_cases h2 : es.length = 2
                · simp [mid, h2, ceilLog2]
                · exact le_trans (Nat.add_le_add_right (ceilLog2_mono (by omega)) 1)
                    (ceilLog2_half_lt (by omega))
              have hval3 : uGraphNodesValidFrom 0
                  ((ns2 ++ [topNd]).map fun nd =>
                    (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := by
                rw [List.map_append, List.map_singleton, uGraphNodesValidFrom_snoc]
                refine ⟨hval2, ?_⟩
                simp [topNd, UGraphNode.valid, hL_lt2, hR_lt]
              have hbin3 : ∀ nd ∈ ns2 ++ [topNd], nd.kind = .prod → nd.edges.length ≤ 2 := by
                intro nd hnd hk
                rcases List.mem_append.mp hnd with h | h
                · exact hbin2 nd h hk
                · simp only [List.mem_singleton] at h; subst h; simp [topNd]
              have htop_poly : MvPolynomial.C (1 : R) * uWirePoly (ns2 ++ [topNd]) ns2.length =
                  (es.map fun (u, w) => MvPolynomial.C w * uWirePoly ns u).prod := by
                simp only [map_one, one_mul]
                rw [uWirePoly_snoc_last]
                simp only [topNd, UCircNode.evalStep, List.map_cons, List.map_nil, List.prod_cons,
                  List.prod_nil, mul_one]
                change (MvPolynomial.C eL.2 * uWirePoly ns2 eL.1) *
                  (MvPolynomial.C eR.2 * uWirePoly ns2 eR.1) = _
                rw [hext2, uWirePoly_append_left ns1 ext2 hL_lt, hL_poly, ← hext2, hR_poly]
                have hR_map : ((es.drop mid).map fun (u, w) => MvPolynomial.C w * uWirePoly ns1 u) =
                    ((es.drop mid).map fun (u, w) => MvPolynomial.C w * uWirePoly ns u) := by
                  apply List.map_congr_left
                  intro e he; rcases e with ⟨u, w⟩; simp only
                  rw [hext1, uWirePoly_append_left ns ext1 (hlt _ (hdrop_mem _ he))]
                rw [hR_map, ← List.prod_append, ← List.map_append, List.take_append_drop]
              have hL_dep' : uWireDepth ns1 eL.1 ≤ D + ceilLog2 (es.take mid).length := hL_dep
              have hR_dep' : uWireDepth ns2 eR.1 ≤ D + ceilLog2 (es.drop mid).length := hR_dep
              have htop_dep : uWireDepth (ns2 ++ [topNd]) ns2.length ≤ D + ceilLog2 es.length := by
                unfold uWireDepth
                rw [List.map_append, List.map_singleton]
                have hlen : (ns2.map fun nd =>
                    (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = ns2.length :=
                  List.length_map _
                rw [← hlen, uGraphNodeDepths_snoc_last]
                apply uGraphNode_depthStep_le
                intro _ _
                have hmax : ([eL.1, eR.1]).foldl (fun acc u =>
                    max acc (((ns2.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
                      (fun ds gnd => ds ++ [gnd.depthStep ds]) []).getD u 0)) 0 ≤
                    D + ceilLog2 es.length - 1 := by
                  apply list_foldl_max_getD_le
                  intro v hv
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with hv | hv
                  · rw [hv]; change uWireDepth ns2 eL.1 ≤ _
                    rw [hext2, uWireDepth_append_left ns1 ext2 hL_lt]
                    have := hlog_L; omega
                  · rw [hv]; change uWireDepth ns2 eR.1 ≤ _
                    have := hlog_R; omega
                have hlog_pos : 1 ≤ ceilLog2 es.length := one_le_ceilLog2_of_two_le hlen_ge2
                simp only [topNd, List.map_cons, List.map_nil]
                exact le_trans (Nat.add_le_add_left hmax 1) (by omega)
              refine ⟨⟨ext1 ++ ext2 ++ [topNd], by
                  change ns2 ++ [topNd] = ns ++ (ext1 ++ ext2 ++ [topNd])
                  rw [hext2, hext1]; simp [List.append_assoc]⟩,
                by change ns2.length < (ns2 ++ [topNd]).length; simp,
                hval3, hbin3, htop_poly, htop_dep, ?_, ?_⟩
              · intro v hv hge
                by_cases hvn2 : v < ns2.length
                · change uWireDepth (ns2 ++ [topNd]) v ≤ _
                  rw [uWireDepth_append_left ns2 [topNd] hvn2]
                  have h1 : D + ceilLog2 (es.take mid).length ≤ D + ceilLog2 es.length := by
                    have := hlog_L; omega
                  have h2 : D + ceilLog2 (es.drop mid).length ≤ D + ceilLog2 es.length := by
                    have := hlog_R; omega
                  by_cases hvn1 : v < ns1.length
                  · rw [hext2, uWireDepth_append_left ns1 ext2 hvn1]
                    exact le_trans (hL_new v hvn1 hge) h1
                  · exact le_trans (hR_new v hvn2 (Nat.le_of_not_lt hvn1)) h2
                · have hv_eq : v = ns2.length := by
                    change v < (ns2 ++ [topNd]).length at hv; simp at hv; omega
                  subst hv_eq; exact htop_dep
              · change uTotalEdges (ns2 ++ [topNd]) + 2 ≤ uTotalEdges ns + 2 * es.length
                have htot3 : uTotalEdges (ns2 ++ [topNd]) = uTotalEdges ns2 + 2 := by
                  simp [uTotalEdges, topNd]
                omega

/-- Binarize all `.prod` gates of a `UArithCircuit` into balanced fanin-2 trees. -/
private def binarizeNodes {R : Type} [One R] {N : ℕ} :
    List (UCircNode R N) → List (UCircNode R N) × List ℕ → List (UCircNode R N) × List ℕ
  | [], res => res
  | nd :: nds, (accNodes, wireMap) =>
      let remappedEdges := nd.edges.map fun (u, w) => (wireMap.getD u 0, w)
      match nd.kind with
      | .prod =>
          if remappedEdges.length ≤ 2 then
            binarizeNodes nds (accNodes ++ [⟨.prod, remappedEdges⟩], wireMap ++ [accNodes.length])
          else
            let (accNodes1, (wOut, cOut)) := buildProdTree remappedEdges.length accNodes remappedEdges
            -- Note `cOut = 1` whenever `remappedEdges.length ≥ 2`, so `wOut` directly holds the product.
            let _ := cOut
            binarizeNodes nds (accNodes1, wireMap ++ [wOut])
      | k =>
          binarizeNodes nds (accNodes ++ [⟨k, remappedEdges⟩], wireMap ++ [accNodes.length])

/-- Convert an arbitrary `UArithCircuit R N m` into an equivalent circuit with `maxProdFanin ≤ 2`,
`size ≤ 2 * C.size`, and `depth ≤ ceilLog2 (max 2 C.maxProdFanin) * C.depth`. -/
def uCircBinarizeProd {R : Type} [One R] {N m : ℕ} (C : UArithCircuit R N m) :
    UArithCircuit R N m :=
  let (newNodes, wireMap) := binarizeNodes C.nodes ([], [])
  { nodes := newNodes
    outputs := fun j => wireMap.getD (C.outputs j) 0 }

private theorem buildProdTree_coeff_eq_one {R : Type} [One R] {N : ℕ}
    (fuel : ℕ) (ns : List (UCircNode R N)) (es : List (ℕ × R))
    (hge2 : 2 ≤ es.length) (hlen : es.length ≤ fuel) :
    (buildProdTree fuel ns es).2.2 = 1 := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      cases es with
      | nil => simp at hge2
      | cons e0 es0 =>
          cases es0 with
          | nil => simp at hge2
          | cons e1 es1 => rfl

/-- **Product-Fanin Binarization Theorem:**
`uCircBinarizeProd C` preserves well-formedness and every output polynomial while enforcing
`maxProdFanin ≤ 2`, `size ≤ 2 * C.size`, and
`depth ≤ ceilLog2 (max 2 C.maxProdFanin) * C.depth`. -/
theorem uCircBinarizeProd_spec {R : Type} [CommRing R] {N m : ℕ}
    (C : UArithCircuit R N m) (hwf : C.WellFormed = true) :
    (uCircBinarizeProd C).WellFormed = true ∧
    (uCircBinarizeProd C).maxProdFanin ≤ 2 ∧
    (uCircBinarizeProd C).size ≤ 2 * C.size ∧
    (uCircBinarizeProd C).depth ≤ ceilLog2 (max 2 C.maxProdFanin) * C.depth ∧
    (uCircBinarizeProd C).toMvPolyVec = C.toMvPolyVec := by
  set B := max 2 C.maxProdFanin
  set L := ceilLog2 B
  have hL1 : 1 ≤ L := one_le_ceilLog2_of_two_le (le_max_left 2 _)
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true] at hwf'
  have hvalC : uGraphNodesValidFrom 0
      (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := hwf'.1
  have hinv : ∀ (k : ℕ) (hk : k ≤ C.nodes.length),
      let res := binarizeNodes (C.nodes.take k) ([], [])
      res.2.length = k ∧
      uGraphNodesValidFrom 0 (res.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true ∧
      (∀ nd ∈ res.1, nd.kind = .prod → nd.edges.length ≤ 2) ∧
      (∀ v < k, res.2.getD v 0 < res.1.length ∧
        uWirePoly res.1 (res.2.getD v 0) = C.toMvPolyWire v ∧
        uWireDepth res.1 (res.2.getD v 0) ≤ L * uWireDepth C.nodes v) ∧
      (∀ w < res.1.length, uWireDepth res.1 w ≤ L * C.depth) ∧
      uTotalEdges res.1 ≤ 2 * uTotalEdges (C.nodes.take k) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun v hv => absurd hv (Nat.not_lt_zero _),
          fun w hw => absurd hw (Nat.not_lt_zero _), by simp [binarizeNodes, uTotalEdges]⟩
    | succ k ih =>
        have hklt : k < C.nodes.length := hk
        obtain ⟨hlenM, hval1, hbin1, hmap1, hall1, htot1⟩ := ih (Nat.le_of_succ_le hk)
        have htake_succ : C.nodes.take (k + 1) = C.nodes.take k ++ [C.nodes[k]] :=
          List.take_succ_eq_append_getElem hklt
        have hbin_append : ∀ (l₁ l₂ : List (UCircNode R N)) (st : List (UCircNode R N) × List ℕ),
            binarizeNodes (l₁ ++ l₂) st = binarizeNodes l₂ (binarizeNodes l₁ st) := by
          intro l₁; induction l₁ with
          | nil => intro _ _; rfl
          | cons a l₁ ihl =>
              intro l₂ st
              cases st with | mk acc wm =>
              cases hkd : a.kind with
              | prod =>
                  dsimp only [List.cons_append, binarizeNodes]
                  rw [hkd]; dsimp only
                  split_ifs <;> exact ihl l₂ _
              | constOne =>
                  dsimp only [List.cons_append, binarizeNodes]
                  rw [hkd]; exact ihl l₂ _
              | var _ =>
                  dsimp only [List.cons_append, binarizeNodes]
                  rw [hkd]; exact ihl l₂ _
              | sum =>
                  dsimp only [List.cons_append, binarizeNodes]
                  rw [hkd]; exact ihl l₂ _
        set res1 := binarizeNodes (C.nodes.take k) ([], [])
        set acc1 := res1.1
        set wm1 := res1.2
        have hres_eq : binarizeNodes (C.nodes.take (k + 1)) ([], []) =
            binarizeNodes [C.nodes[k]] (acc1, wm1) := by
          rw [htake_succ, hbin_append]
        have hk_val := (uGraphNodesValidFrom_iff _ 0).mp hvalC k (by simpa using hklt)
        simp only [Nat.zero_add, List.getElem_map, UGraphNode.valid, Bool.and_eq_true,
          List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at hk_val
        have hed_lt : ∀ e ∈ (C.nodes[k]).edges, e.1 < k := hk_val.2
        have hwirek : C.toMvPolyWire k =
            (C.nodes[k]).evalStep MvPolynomial.C MvPolynomial.X
              ((C.nodes.take k).foldl
                (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) :=
          uWirePoly_getD_eq_step C.nodes hklt
        have htake_eq : ∀ u < k,
            ((C.nodes.take k).foldl
              (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0 =
              C.toMvPolyWire u := by
          intro u hu
          have hsplit : C.nodes = C.nodes.take k ++ C.nodes.drop k :=
            (List.take_append_drop k C.nodes).symm
          have hlt_take : u < (C.nodes.take k).length := by
            rw [List.length_take_of_le (Nat.le_of_lt hklt)]; exact hu
          change uWirePoly (C.nodes.take k) u = uWirePoly C.nodes u
          conv_rhs => rw [hsplit]
          exact (uWirePoly_append_left (C.nodes.take k) (C.nodes.drop k) hlt_take).symm
        let remapped := (C.nodes[k]).edges.map fun (u, w) => (wm1.getD u 0, w)
        have hrem_lt : ∀ e ∈ remapped, e.1 < acc1.length := by
          intro e he
          rcases List.mem_map.mp he with ⟨⟨u, w⟩, huw, rfl⟩
          exact (hmap1 u (hed_lt (u, w) huw)).1
        have htot_take : uTotalEdges (C.nodes.take (k + 1)) =
            uTotalEdges (C.nodes.take k) + (C.nodes[k]).edges.length := by
          unfold uTotalEdges
          rw [htake_succ, List.map_append, List.sum_append]
          simp
        -- Helper for the non-tree case (single appended node `⟨kind, remapped⟩`)
        have hsingle : ∀ (kd : UNodeKind N), (C.nodes[k]).kind = kd →
            (kd = .prod → remapped.length ≤ 2) →
            let acc2 := acc1 ++ [⟨kd, remapped⟩]
            let wm2 := wm1 ++ [acc1.length]
            wm2.length = k + 1 ∧
            uGraphNodesValidFrom 0 (acc2.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true ∧
            (∀ nd ∈ acc2, nd.kind = .prod → nd.edges.length ≤ 2) ∧
            (∀ v < k + 1, wm2.getD v 0 < acc2.length ∧
              uWirePoly acc2 (wm2.getD v 0) = C.toMvPolyWire v ∧
              uWireDepth acc2 (wm2.getD v 0) ≤ L * uWireDepth C.nodes v) ∧
            (∀ w < acc2.length, uWireDepth acc2 w ≤ L * C.depth) ∧
            uTotalEdges acc2 ≤ 2 * uTotalEdges (C.nodes.take (k + 1)) := by
          intro kd hkd_eq hfan
          let ndNew : UCircNode R N := ⟨kd, remapped⟩
          have hval2 : uGraphNodesValidFrom 0
              ((acc1 ++ [ndNew]).map fun nd =>
                (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := by
            rw [List.map_append, List.map_singleton, uGraphNodesValidFrom_snoc]
            refine ⟨hval1, ?_⟩
            simp only [ndNew, UGraphNode.valid, List.length_map, Bool.and_eq_true, List.all_eq_true,
              List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂]
            refine ⟨?_, fun e he => hrem_lt e he⟩
            rw [hkd_eq] at hk_val
            cases kd <;> simp only at hk_val ⊢
            · simp [remapped, List.isEmpty_iff] at hk_val ⊢; exact hk_val.1
            · simp [remapped, List.isEmpty_iff] at hk_val ⊢; exact hk_val.1
          have hbin2 : ∀ nd ∈ acc1 ++ [ndNew], nd.kind = .prod → nd.edges.length ≤ 2 := by
            intro nd hnd hk'
            rcases List.mem_append.mp hnd with h | h
            · exact hbin1 nd h hk'
            · simp only [List.mem_singleton] at h; subst h; exact hfan hk'
          have hpoly_k : uWirePoly (acc1 ++ [ndNew]) acc1.length = C.toMvPolyWire k := by
            rw [uWirePoly_snoc_last, hwirek]
            cases kd with
            | constOne => simp [ndNew, UCircNode.evalStep, hkd_eq]
            | var i => simp [ndNew, UCircNode.evalStep, hkd_eq]
            | sum =>
                rw [uCircEvalStep_sum _ _ _ ndNew rfl, uCircEvalStep_sum _ _ _ (C.nodes[k]) hkd_eq]
                simp only [ndNew, remapped, List.map_map]
                congr 1; apply List.map_congr_left
                intro e he; rcases e with ⟨u, w⟩; dsimp only [Function.comp_def]
                rw [htake_eq u (hed_lt (u, w) he)]
                exact congrArg (MvPolynomial.C w * ·) (hmap1 u (hed_lt (u, w) he)).2.1
            | prod =>
                rw [uCircEvalStep_prod _ _ _ ndNew rfl, uCircEvalStep_prod _ _ _ (C.nodes[k]) hkd_eq]
                simp only [ndNew, remapped, List.map_map]
                congr 1; apply List.map_congr_left
                intro e he; rcases e with ⟨u, w⟩; dsimp only [Function.comp_def]
                rw [htake_eq u (hed_lt (u, w) he)]
                exact congrArg (MvPolynomial.C w * ·) (hmap1 u (hed_lt (u, w) he)).2.1
          have hdep_k : uWireDepth (acc1 ++ [ndNew]) acc1.length ≤ L * uWireDepth C.nodes k := by
            unfold uWireDepth
            rw [List.map_append, List.map_singleton]
            have hlen : (acc1.map fun nd =>
                (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).length = acc1.length :=
              List.length_map _
            rw [← hlen, uGraphNodeDepths_snoc_last]
            apply uGraphNode_depthStep_le
            intro hne hk_sp
            have hne_orig : (C.nodes[k]).edges ≠ [] := by
              intro h; simp [ndNew, remapped, h] at hne
            have hdep_le_k : ∀ e ∈ (C.nodes[k]).edges, uWireDepth C.nodes e.1 + 1 ≤ uWireDepth C.nodes k := by
              intro e he
              have hch := uGraphNodeDepths_child_lt_parent (u := e.1)
                (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N))
                hvalC (by simpa using hklt) (by simp only [List.getElem_map, hkd_eq]; exact hk_sp)
                (by simp only [List.getElem_map]; exact List.mem_map_of_mem he)
              simpa [uWireDepth] using hch
            have hdk_pos : 1 ≤ uWireDepth C.nodes k := by
              cases hed : (C.nodes[k]).edges with
              | nil => exact absurd hed hne_orig
              | cons e0 _ => have := hdep_le_k e0 (by rw [hed]; simp); omega
            have hmax : (remapped.map Prod.fst).foldl (fun acc u =>
                max acc (((acc1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
                  (fun ds gnd => ds ++ [gnd.depthStep ds]) []).getD u 0)) 0 ≤
                L * (uWireDepth C.nodes k - 1) := by
              apply list_foldl_max_getD_le
              intro u hu
              rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
              rcases List.mem_map.mp he with ⟨⟨u0, w0⟩, hu0, rfl⟩
              change uWireDepth acc1 (wm1.getD u0 0) ≤ _
              have hd1 := (hmap1 u0 (hed_lt (u0, w0) hu0)).2.2
              have hd2 := hdep_le_k (u0, w0) hu0
              dsimp only at hd2
              exact le_trans hd1 (Nat.mul_le_mul_left L (by omega))
            have hmul : 1 + L * (uWireDepth C.nodes k - 1) ≤ L * uWireDepth C.nodes k := by
              have h1 : L * uWireDepth C.nodes k = L * (uWireDepth C.nodes k - 1) + L := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel hdk_pos]
              omega
            dsimp only [ndNew]
            exact le_trans (Nat.add_le_add_left hmax 1) hmul
          refine ⟨by simp [hlenM], hval2, hbin2, ?_, ?_, ?_⟩
          · intro v hv
            by_cases hvk : v < k
            · have hgetv : (wm1 ++ [acc1.length]).getD v 0 = wm1.getD v 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [hlenM]; exact hvk)]
              rw [hgetv]
              obtain ⟨hltv, hpv, hdv⟩ := hmap1 v hvk
              refine ⟨lt_of_lt_of_le hltv (by simp), ?_, ?_⟩
              · rw [uWirePoly_append_left acc1 [ndNew] hltv, hpv]
              · rw [uWireDepth_append_left acc1 [ndNew] hltv]; exact hdv
            · have hvk_eq : v = k := by omega
              subst v
              have hgetk : (wm1 ++ [acc1.length]).getD k 0 = acc1.length := by
                rw [List.getD_eq_getElem?_getD, ← hlenM, List.getElem?_append_right le_rfl]; simp
              rw [hgetk]
              exact ⟨by simp, hpoly_k, hdep_k⟩
          · intro w hw
            by_cases hwa : w < acc1.length
            · rw [uWireDepth_append_left acc1 [ndNew] hwa]; exact hall1 w hwa
            · have hweq : w = acc1.length := by simp at hw; omega
              subst hweq
              exact le_trans hdep_k (Nat.mul_le_mul_left L (uCirc_depth_ge_uWireDepth C k))
          · change uTotalEdges (acc1 ++ [ndNew]) ≤ 2 * uTotalEdges (C.nodes.take (k + 1))
            rw [htot_take]
            have htot_snoc : uTotalEdges (acc1 ++ [ndNew]) = uTotalEdges acc1 + (C.nodes[k]).edges.length := by
              simp [uTotalEdges, ndNew, remapped]
            have : uTotalEdges acc1 ≤ 2 * uTotalEdges (C.nodes.take k) := htot1
            omega
        rw [hres_eq]
        dsimp only [binarizeNodes]
        cases hkd : (C.nodes[k]).kind with
        | constOne => exact hsingle .constOne hkd (fun h => by cases h)
        | var i => exact hsingle (.var i) hkd (fun h => by cases h)
        | sum => exact hsingle .sum hkd (fun h => by cases h)
        | prod =>
            by_cases hle2 : remapped.length ≤ 2
            · have hle2' : (List.map (fun x => (wm1.getD x.1 0, x.2)) (C.nodes[k]).edges).length ≤ 2 := hle2
              simp only [hle2', ↓reduceIte]
              exact hsingle .prod hkd (fun _ => hle2)
            · have hle2' : ¬ (List.map (fun x => (wm1.getD x.1 0, x.2)) (C.nodes[k]).edges).length ≤ 2 := hle2
              simp only [hle2', ↓reduceIte]
              have hge3 : 3 ≤ remapped.length := by omega
              have hrem_ne : remapped ≠ [] := by
                intro h; rw [h] at hge3; simp at hge3
              have hdep_child : ∀ e ∈ (C.nodes[k]).edges, uWireDepth C.nodes e.1 + 1 ≤ uWireDepth C.nodes k := by
                intro e he
                have hch := uGraphNodeDepths_child_lt_parent (u := e.1)
                  (C.nodes.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N))
                  hvalC (by simpa using hklt) (by simp [List.getElem_map, hkd])
                  (by simp only [List.getElem_map]; exact List.mem_map_of_mem he)
                simpa [uWireDepth] using hch
              have hdk_pos : 1 ≤ uWireDepth C.nodes k := by
                cases hed : (C.nodes[k]).edges with
                | nil => simp [remapped, hed] at hge3
                | cons e0 _ => have := hdep_child e0 (by rw [hed]; simp); omega
              have hrem_dep : ∀ e ∈ remapped, uWireDepth acc1 e.1 ≤ L * (uWireDepth C.nodes k - 1) := by
                intro e he
                rcases List.mem_map.mp he with ⟨⟨u0, w0⟩, hu0, rfl⟩
                have hd1 := (hmap1 u0 (hed_lt (u0, w0) hu0)).2.2
                have hd2 := hdep_child (u0, w0) hu0
                dsimp only at hd2
                exact le_trans hd1 (Nat.mul_le_mul_left L (by omega))
              obtain ⟨⟨extT, hextT⟩, hwOut_lt, hval2, hbin2, hT_poly, hT_dep, hT_new, htot2⟩ :=
                buildProdTree_spec remapped.length acc1 remapped hrem_ne le_rfl hval1 hbin1
                  hrem_lt (L * (uWireDepth C.nodes k - 1)) hrem_dep
              set resT := buildProdTree remapped.length acc1 remapped
              set acc2 := resT.1
              set wOut := resT.2.1
              have hcOut1 : resT.2.2 = 1 :=
                buildProdTree_coeff_eq_one remapped.length acc1 remapped (by omega) le_rfl
              have hrem_le_B : remapped.length ≤ B := by
                have hleM : (C.nodes[k]).edges.length ≤ C.maxProdFanin :=
                  (uCirc_maxProdFanin_le_iff C C.maxProdFanin).mp le_rfl (C.nodes[k])
                    (List.getElem_mem hklt) hkd
                have : remapped.length = (C.nodes[k]).edges.length := List.length_map _
                exact le_trans (by omega) (le_max_right 2 _)
              have hlog_le_L : ceilLog2 remapped.length ≤ L := ceilLog2_mono hrem_le_B
              have hdep_bound : L * (uWireDepth C.nodes k - 1) + ceilLog2 remapped.length ≤
                  L * uWireDepth C.nodes k := by
                have h1 : L * uWireDepth C.nodes k = L * (uWireDepth C.nodes k - 1) + L := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hdk_pos]
                omega
              have hpoly_k : uWirePoly acc2 wOut = C.toMvPolyWire k := by
                rw [hcOut1, map_one, one_mul] at hT_poly
                rw [hT_poly, hwirek, uCircEvalStep_prod _ _ _ (C.nodes[k]) hkd]
                simp only [remapped, List.map_map]
                congr 1; apply List.map_congr_left
                intro e he; rcases e with ⟨u, w⟩; dsimp only [Function.comp_def]
                rw [htake_eq u (hed_lt (u, w) he)]
                exact congrArg (MvPolynomial.C w * ·) (hmap1 u (hed_lt (u, w) he)).2.1
              refine ⟨by simp [hlenM], hval2, hbin2, ?_, ?_, ?_⟩
              · intro v hv
                by_cases hvk : v < k
                · have hgetv : (wm1 ++ [wOut]).getD v 0 = wm1.getD v 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left (by rw [hlenM]; exact hvk)]
                  rw [hgetv]
                  obtain ⟨hltv, hpv, hdv⟩ := hmap1 v hvk
                  refine ⟨lt_of_lt_of_le hltv (by rw [hextT]; simp), ?_, ?_⟩
                  · rw [hextT, uWirePoly_append_left acc1 extT hltv, hpv]
                  · rw [hextT, uWireDepth_append_left acc1 extT hltv]; exact hdv
                · have hvk_eq : v = k := by omega
                  subst v
                  have hgetk : (wm1 ++ [wOut]).getD k 0 = wOut := by
                    rw [List.getD_eq_getElem?_getD, ← hlenM, List.getElem?_append_right le_rfl]; simp
                  rw [hgetk]
                  exact ⟨hwOut_lt, hpoly_k, le_trans hT_dep hdep_bound⟩
              · intro w hw
                by_cases hwa : w < acc1.length
                · rw [hextT, uWireDepth_append_left acc1 extT hwa]; exact hall1 w hwa
                · exact le_trans (hT_new w hw (Nat.le_of_not_lt hwa))
                    (le_trans hdep_bound (Nat.mul_le_mul_left L (uCirc_depth_ge_uWireDepth C k)))
              · rw [htot_take]
                have hrem_len : remapped.length = (C.nodes[k]).edges.length := List.length_map _
                have : uTotalEdges acc1 ≤ 2 * uTotalEdges (C.nodes.take k) := htot1
                omega
  obtain ⟨hlenM, hvalF, hbinF, hmapF, hallF, htotF⟩ := hinv C.nodes.length le_rfl
  rw [List.take_length] at hlenM hvalF hbinF hmapF hallF htotF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
      uCircBinarizeProd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_map]
    refine ⟨hvalF, fun j _ => ?_⟩
    have hj : C.outputs j < C.nodes.length := by simpa [decide_eq_true_eq] using hwf'.2 j (List.mem_finRange j)
    exact (hmapF (C.outputs j) hj).1
  · exact (uCirc_maxProdFanin_le_iff (uCircBinarizeProd C) 2).mpr hbinF
  · rw [uCirc_size_eq_uTotalEdges, uCirc_size_eq_uTotalEdges]
    exact htotF
  · unfold UArithCircuit.depth UArithGraph.depth UArithCircuit.toGraph
    dsimp only [uCircBinarizeProd]
    rw [foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
    rcases List.mem_iff_getElem.mp hd with ⟨v, hv, rfl⟩
    set resF := binarizeNodes C.nodes ([], [])
    let dsF := (resF.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
      (fun ds gnd => ds ++ [gnd.depthStep ds]) []
    have hv' : v < dsF.length := by simpa [dsF, UArithGraph.nodeDepths] using hv
    have hv_len : v < resF.1.length := by
      have hlen : dsF.length = resF.1.length := by
        have h := uGraphNodeDepths_foldl_len
          (resF.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) []
        simpa [dsF] using h
      omega
    have hget : uWireDepth resF.1 v = dsF[v]'hv' := by
      change dsF.getD v 0 = dsF[v]'hv'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv']; rfl
    change dsF[v]'hv' ≤ L * C.depth
    rw [← hget]
    exact hallF v hv_len
  · funext j
    have hj : C.outputs j < C.nodes.length := by simpa [decide_eq_true_eq] using hwf'.2 j (List.mem_finRange j)
    exact (hmapF (C.outputs j) hj).2.1

/-- General unbounded-product-fanin depth-preserving Baur-Strassen reverse-mode gradient:
binarizes `.prod` gates via `uCircBinarizeProd` and applies `uCircGradBinary`. -/
def uCircGradGeneral {R : Type} [CommRing R] {N : ℕ} (C : UArithCircuit R N 1) :
    UArithCircuit R N (N + 1) :=
  uCircGradBinary (uCircBinarizeProd C)

/-- **General Unbounded-Fanin Depth-Preserving Baur-Strassen Theorem:**
For any well-formed single-output `UArithCircuit R N 1` with `B = max 2 C.maxProdFanin`,
`uCircGradGeneral C` is well-formed, computes `C` at output `0` and `∂(C)/∂x_j` at output `j.succ`,
with `size ≤ 10 * C.size` and `depth ≤ 3 * ceilLog2 B * C.depth`. -/
theorem uCircGradGeneral_spec {R : Type} [CommRing R] {N : ℕ}
    (C : UArithCircuit R N 1) (hwf : C.WellFormed = true) :
    (uCircGradGeneral C).WellFormed = true ∧
    (uCircGradGeneral C).size ≤ 10 * C.size ∧
    (uCircGradGeneral C).depth ≤ 3 * ceilLog2 (max 2 C.maxProdFanin) * C.depth ∧
    (uCircGradGeneral C).toMvPolyVec 0 = C.toMvPolyVec 0 ∧
    ∀ j : Fin N, (uCircGradGeneral C).toMvPolyVec j.succ = MvPolynomial.pderiv j (C.toMvPolyVec 0) := by
  obtain ⟨hwfB, hbinB, hsizeB, hdepB, hpolyB⟩ := uCircBinarizeProd_spec C hwf
  obtain ⟨hwfG, hsizeG, hdepG, hpoly0, hpolyJ⟩ := uCircGradBinary_spec (uCircBinarizeProd C) hwfB hbinB
  unfold uCircGradGeneral
  refine ⟨hwfG, ?_, ?_, ?_, ?_⟩
  · omega
  · calc (uCircGradBinary (uCircBinarizeProd C)).depth ≤ 3 * (uCircBinarizeProd C).depth := hdepG
      _ ≤ 3 * (ceilLog2 (max 2 C.maxProdFanin) * C.depth) := Nat.mul_le_mul_left 3 hdepB
      _ = 3 * ceilLog2 (max 2 C.maxProdFanin) * C.depth := (Nat.mul_assoc _ _ _).symm
  · rw [hpoly0, hpolyB]
  · intro j; rw [hpolyJ j, hpolyB]

/-! ### Translation from `AlgCircuit` (`IdealProofSystemCore`) to `UArithCircuit` -/

/-- Translate a single `AlgGate R N` at gate index `idx` into a `UCircNode R N` over the prefix
`[constOne, zeroSum] ++ translatedGates` (shifting valid wire indices by `+2` and clamping
out-of-range indices to `zeroIdx = 1`). -/
private def algGateToUCircNode {R : Type} [One R] {N : ℕ} (idx : ℕ) :
    AlgGate R N → UCircNode R N
  | .const c => ⟨.sum, [(0, c)]⟩
  | .var v => ⟨.var v, []⟩
  | .add i j => ⟨.sum, [(if i < idx then i + 2 else 1, 1), (if j < idx then j + 2 else 1, 1)]⟩
  | .mul i j => ⟨.prod, [(if i < idx then i + 2 else 1, 1), (if j < idx then j + 2 else 1, 1)]⟩

private def algGatesToUCircNodes {R : Type} [One R] {N : ℕ} :
    ℕ → List (AlgGate R N) → List (UCircNode R N)
  | _, [] => []
  | idx, g :: gs => algGateToUCircNode idx g :: algGatesToUCircNodes (idx + 1) gs

/-- Convert an arbitrary `AlgCircuit R N` into a well-formed binary-product `UArithCircuit R N 1`
computing the exact same formal polynomial `C.toMvPoly` with `size ≤ 2 * C.size`. -/
def uCircOfAlgCircuit {R : Type} [One R] {N : ℕ} (C : AlgCircuit R N) : UArithCircuit R N 1 where
  nodes := [⟨.constOne, []⟩, ⟨.sum, []⟩] ++ algGatesToUCircNodes 0 C.gates
  outputs := fun _ => if C.out < C.gates.length then C.out + 2 else 1

private theorem algGatesToUCircNodes_length {R : Type} [One R] {N : ℕ}
    (idx : ℕ) (gs : List (AlgGate R N)) :
    (algGatesToUCircNodes idx gs).length = gs.length := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih => simp [algGatesToUCircNodes, ih]

private theorem algGatesToUCircNodes_valid {R : Type} [One R] {N : ℕ}
    (idx : ℕ) (gs : List (AlgGate R N)) :
    uGraphNodesValidFrom (idx + 2)
      ((algGatesToUCircNodes idx gs).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) = true := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
      simp only [algGatesToUCircNodes, List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases g with
        | const c => simp [algGateToUCircNode, UGraphNode.valid]
        | var v => simp [algGateToUCircNode, UGraphNode.valid]
        | add i j =>
            simp only [algGateToUCircNode, UGraphNode.valid, List.map_cons, List.map_nil,
              Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq]
            constructor <;> split_ifs <;> omega
        | mul i j =>
            simp only [algGateToUCircNode, UGraphNode.valid, List.map_cons, List.map_nil,
              Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq]
            constructor <;> split_ifs <;> omega
      · simpa [Nat.add_assoc, Nat.add_comm 1 2] using ih (idx + 1)

private theorem algGatesToUCircNodes_append {R : Type} [One R] {N : ℕ}
    (idx : ℕ) (gs₁ gs₂ : List (AlgGate R N)) :
    algGatesToUCircNodes idx (gs₁ ++ gs₂) =
      algGatesToUCircNodes idx gs₁ ++ algGatesToUCircNodes (idx + gs₁.length) gs₂ := by
  induction gs₁ generalizing idx with
  | nil => simp [algGatesToUCircNodes]
  | cons g gs₁ ih =>
      simp only [List.cons_append, algGatesToUCircNodes, ih (idx + 1), List.length_cons,
        Nat.add_assoc, Nat.add_comm 1]

/-- **Bridge from `AlgCircuit` (`InVP`/`InAlgPolySize`) to `UArithCircuit`:**
For every `C : AlgCircuit R N`, `uCircOfAlgCircuit C` is unconditionally well-formed, has
`maxProdFanin ≤ 2`, `size ≤ 2 * C.size`, and computes `C.toMvPoly` at output `0`. -/
theorem uCircOfAlgCircuit_spec {R : Type} [CommRing R] {N : ℕ} (C : AlgCircuit R N) :
    (uCircOfAlgCircuit C).WellFormed = true ∧
    (uCircOfAlgCircuit C).maxProdFanin ≤ 2 ∧
    (uCircOfAlgCircuit C).size ≤ 2 * C.size ∧
    (uCircOfAlgCircuit C).toMvPolyVec 0 = C.toMvPoly := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
      uCircOfAlgCircuit, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun j _ => ?_⟩
    · rw [List.map_append, uGraphNodesValidFrom_append]
      exact ⟨by simp [uGraphNodesValidFrom, UGraphNode.valid], by simpa using algGatesToUCircNodes_valid 0 C.gates⟩
    · simp only [decide_eq_true_eq, List.length_map, List.length_append, List.length_cons,
        List.length_nil, algGatesToUCircNodes_length]
      split_ifs <;> omega
  · rw [uCirc_maxProdFanin_le_iff]
    intro nd hnd hk
    simp only [uCircOfAlgCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with (rfl | rfl) | hmem
    · cases hk
    · cases hk
    · have hgen : ∀ idx gs, nd ∈ algGatesToUCircNodes idx gs → nd.edges.length ≤ 2 := by
        intro idx gs
        induction gs generalizing idx with
        | nil => intro h; cases h
        | cons g gs ih =>
            intro h; rcases List.mem_cons.mp h with rfl | h'
            · cases g <;> simp [algGateToUCircNode]
            · exact ih (idx + 1) h'
      exact hgen 0 C.gates hmem
  · rw [uCirc_size_eq_uTotalEdges]
    have hgen : ∀ idx (gs : List (AlgGate R N)),
        uTotalEdges (algGatesToUCircNodes idx gs) ≤ 2 * gs.length := by
      intro idx gs
      induction gs generalizing idx with
      | nil => simp [algGatesToUCircNodes, uTotalEdges]
      | cons g gs ih =>
          simp only [algGatesToUCircNodes, uTotalEdges, List.map_cons, List.sum_cons, List.length_cons]
          have h1 : (algGateToUCircNode idx g).edges.length ≤ 2 := by
            cases g <;> simp [algGateToUCircNode]
          have h2 := ih (idx + 1)
          unfold uTotalEdges at h2
          omega
    simp only [uCircOfAlgCircuit, uTotalEdges, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, List.length_nil, zero_add, AlgCircuit.size]
    have h2 := hgen 0 C.gates
    unfold uTotalEdges at h2
    omega
  · have heval : ∀ (gs : List (AlgGate R N)),
        let pref : List (UCircNode R N) := [⟨.constOne, []⟩, ⟨.sum, []⟩]
        let uVals := (pref ++ algGatesToUCircNodes 0 gs).foldl
          (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []
        let aVals := evalAlgGates (S := MvPolynomial (Fin N) R) MvPolynomial.C MvPolynomial.X [] gs
        uVals = [1, 0] ++ aVals := by
      intro gs
      induction gs using List.reverseRecOn with
      | nil => simp [algGatesToUCircNodes, evalAlgGates, UCircNode.evalStep]
      | append_singleton gs g ih =>
          have ha_len : (evalAlgGates (S := MvPolynomial (Fin N) R) MvPolynomial.C MvPolynomial.X [] gs).length =
              gs.length := by
            have hgen : ∀ (l : List (AlgGate R N)) (acc : List (MvPolynomial (Fin N) R)),
                (evalAlgGates MvPolynomial.C MvPolynomial.X acc l).length = acc.length + l.length := by
              intro l; induction l with
              | nil => intro acc; simp [evalAlgGates]
              | cons x xs ihx => intro acc; simp [evalAlgGates, ihx]; omega
            simpa using hgen gs []
          have ha_snoc : evalAlgGates (S := MvPolynomial (Fin N) R) MvPolynomial.C MvPolynomial.X [] (gs ++ [g]) =
              evalAlgGates MvPolynomial.C MvPolynomial.X [] gs ++
                [evalAlgGate MvPolynomial.C MvPolynomial.X
                  (evalAlgGates MvPolynomial.C MvPolynomial.X [] gs) g] := by
            have hgen : ∀ (l₁ l₂ : List (AlgGate R N)) (acc : List (MvPolynomial (Fin N) R)),
                evalAlgGates MvPolynomial.C MvPolynomial.X acc (l₁ ++ l₂) =
                  evalAlgGates MvPolynomial.C MvPolynomial.X
                    (evalAlgGates MvPolynomial.C MvPolynomial.X acc l₁) l₂ := by
              intro l₁; induction l₁ with
              | nil => intro _ _; rfl
              | cons x xs ihx => intro l₂ acc; exact ihx l₂ _
            rw [hgen gs [g] []]; rfl
          dsimp only at ih ⊢
          rw [algGatesToUCircNodes_append, Nat.zero_add, ← List.append_assoc, List.foldl_append]
          rw [ih, ha_snoc, ← List.append_assoc]
          simp only [algGatesToUCircNodes, List.foldl_cons, List.foldl_nil]
          congr 2
          set aVals := evalAlgGates (S := MvPolynomial (Fin N) R) MvPolynomial.C MvPolynomial.X [] gs
          have hget : ∀ i : ℕ,
              (([1, 0] ++ aVals).getD (if i < gs.length then i + 2 else 1) 0) = aVals.getD i 0 := by
            intro i
            by_cases hi : i < gs.length
            · simp only [hi, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
              let xs : List (MvPolynomial (Fin N) R) := [1, 0] ++ aVals
              have h2 : xs[i + 2]? = aVals[i]? := by
                simp [xs]
              exact congrArg (fun o => o.getD 0) h2
            · simp only [hi, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
              have hnone : aVals[i]? = none := List.getElem?_eq_none (by rw [ha_len]; omega)
              rw [hnone]; rfl
          cases g with
          | const c => simp [algGateToUCircNode, UCircNode.evalStep, evalAlgGate]
          | var v => simp [algGateToUCircNode, UCircNode.evalStep, evalAlgGate]
          | add i j =>
              simp only [algGateToUCircNode, UCircNode.evalStep, evalAlgGate, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, hget]
          | mul i j =>
              simp only [algGateToUCircNode, UCircNode.evalStep, evalAlgGate, List.map_cons,
                List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one, one_mul, hget]
    unfold UArithCircuit.toMvPolyVec UArithCircuit.evalRingVec UArithCircuit.evalWires
      AlgCircuit.toMvPoly AlgCircuit.evalHom
    dsimp only [uCircOfAlgCircuit]
    rw [heval C.gates]
    set aVals := evalAlgGates (S := MvPolynomial (Fin N) R) MvPolynomial.C MvPolynomial.X [] C.gates
    have ha_len : aVals.length = C.gates.length := by
      have hgen : ∀ (l : List (AlgGate R N)) (acc : List (MvPolynomial (Fin N) R)),
          (evalAlgGates MvPolynomial.C MvPolynomial.X acc l).length = acc.length + l.length := by
        intro l; induction l with
        | nil => intro acc; simp [evalAlgGates]
        | cons x xs ihx => intro acc; simp [evalAlgGates, ihx]; omega
      have h1 := hgen C.gates []
      simp [aVals] at h1 ⊢
      exact h1
    by_cases ho : C.out < C.gates.length
    · simp only [ho, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have h2 := List.getElem?_append_right (l₁ := ([1, 0] : List (MvPolynomial (Fin N) R)))
        (l₂ := aVals) (i := C.out + 2) (by simp)
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel] at h2
      exact congrArg (fun o => o.getD 0) h2
    · simp only [ho, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hnone : aVals[C.out]? = none := List.getElem?_eq_none (by rw [ha_len]; omega)
      rw [hnone]; rfl

end DepthPreservingBaurStrassen

end PNP.Raz10BaurStrassenUArith

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeaklySkewAndABPEquivCore
import PNP.GraphBranchWidthAndTreeWidthCore
import PNP.CanonicalGraphWidthFamilies
import PNP.ValiantPermanentAssembly
import PNP.BerkowitzNC2DeterminantCore

/-!
# Bounded-Treewidth Permanents (`VF ⊆ per(tw ≤ 2)`): Flarup–Koiran–Lyaudet Formula Lowering

This module formalizes the forward direction of the Flarup–Koiran–Lyaudet characterization of
algebraic formulas via bounded-treewidth permanents:

1. **Matrix Support Graphs & Tridiagonal Fibonacci Witness (`Section 1`):**
   - Defines `matSupportGraph A : TseitinGraph` on the off-diagonal nonzero pairs `{i, j}` of an
     `n × n` matrix `A`, `MatrixHasTreeWidth A k`, and computable sparse permanent `sparsePerm`.
   - Defines the `{0, 1}` tridiagonal matrix `tridiagOnes n`, proving its exact permanent equals
     the Fibonacci sequence `fibSeq (n + 1)` (`tridiagOnes_perm_eq_fib`), its support graph has
     exact treewidth `1` for `n ≥ 2` (`tridiagOnes_tw_exact`), and checking `(2, 3, 5, 8, 13)` via
     a choice-free `decide` witness.

2. **Flarup–Koiran–Lyaudet Formula Lowering `VF ⊆ per(tw ≤ 2)` (`Section 2`):**
   - Formalizes Flarup, Koiran, and Lyaudet (*WG '07*, `doi:10.1007/978-3-540-77120-3_13`,
     `arXiv:0705.3751`; *Theory Comput. Syst.* 2010, `doi:10.1007/s00224-009-9241-3`) by compiling
     every algebraic formula `C : ArithCirc F n` into a two-terminal series-parallel matrix
     `fklCircMatrix` whose support graph admits an explicit `TreeDecomp` of width `≤ 2` and whose
     permanent equals `C.evalRing` identically (`fklCircMatrix_spec`, `inVF_subset_boundedTwTwoPerm`).
   - Includes a concrete `7 × 7` explicit witness matrix for `(x₀ + x₁)(x₂ + x₃) + x₄` verified by
     `decide` at `(2, 3, 5, 7, 11) ↦ 71`, `(0, 1, 2, 3, 4) ↦ 9`, and `(1, 2, 3, 4, 11) ↦ 32`.

The converse (`per(tw ≤ k) ∈ VF`), `VF = per(tw ≤ 2)`, `DET ∈ VBP`, and Valiant–Kasteleyn planar
perfect matching duality (`VBP = SPM(planar)`) live in `PNP.PlanarMatchingsAndABPDualityCore`.

We credit the public Lean 4 algebraic and graph-width formalizations in
`https://github.com/cslib-community/cslib-frontier` (`Layouts/{Carving/*,Switched/Pathwidth.lean}`,
`Horn/BoundedTreewidth.lean`, `Noncommutative/Nisan.lean`),
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

namespace PNP.TreewidthPermanentAndPlanarMatchCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.ValiantPermanentSelfReduce
open PNP.ValiantPermanentAssembly
open PNP.BerkowitzNC2Determinant
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: Matrix Support Graphs & Tridiagonal Fibonacci Permanent Witness -/

/-- Strictly upper-triangular list of nonzero off-diagonal pairs `(i, j)` (`i < j`) of an
`n × n` matrix `A` (`A i j ≠ 0 ∨ A j i ≠ 0`). -/
def matSupportEdges {R : Type} [Zero R] [DecidableEq R] (n : Nat)
    (A : Fin n → Fin n → R) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).filter
    fun p => decide (p.1.val < p.2.val) && (decide (A p.1 p.2 ≠ 0) || decide (A p.2 p.1 ≠ 0))

/-- Membership characterization for `matSupportEdges n A`. -/
theorem mem_matSupportEdges_iff {R : Type} [Zero R] [DecidableEq R] (n : Nat)
    (A : Fin n → Fin n → R) (p : Fin n × Fin n) :
    p ∈ matSupportEdges n A ↔ p.1.val < p.2.val ∧ (A p.1 p.2 ≠ 0 ∨ A p.2 p.1 ≠ 0) := by
  simp only [matSupportEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hlt, hnz⟩; exact ⟨hlt, hnz⟩
  · rintro ⟨hlt, hnz⟩
    exact ⟨⟨p.1, List.mem_finRange _, p.2, List.mem_finRange _, rfl⟩, hlt, hnz⟩

/-- Undirected `TseitinGraph` capturing the off-diagonal nonzero entry support of `A`. -/
def matSupportGraph {R : Type} [Zero R] [DecidableEq R] {n : Nat}
    (A : Fin n → Fin n → R) : TseitinGraph where
  numV := n
  numE := (matSupportEdges n A).length
  endpoints e :=
    let es := matSupportEdges n A
    es[e.val]'e.isLt
  no_self_loop e := by
    let es := matSupportEdges n A
    have hmem := (mem_matSupportEdges_iff n A (es[e.val]'e.isLt)).mp (List.getElem_mem e.isLt)
    intro heq
    have hlt := hmem.1
    change (es[e.val]'e.isLt).1 = (es[e.val]'e.isLt).2 at heq
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Matrix `A` has treewidth at most `k` iff its undirected support graph `matSupportGraph A`
admits a tree decomposition of width at most `k`. -/
def MatrixHasTreeWidth {R : Type} [Zero R] [DecidableEq R] {n : Nat}
    (A : Fin n → Fin n → R) (k : Nat) : Prop :=
  HasTreeWidth (tseitinToHypergraph (matSupportGraph A)) k

/-- Fast computable sparse permanent backtracking across remaining column indices `cols`. -/
def sparsePermAux {R : Type} [CommRing R] [DecidableEq R] (n : Nat)
    (M : Fin n → Fin n → R) (cols : List (Fin n)) : Nat → R
  | 0 => 1
  | r + 1 =>
      if h : r < n then
        let row : Fin n := ⟨n - 1 - r, by omega⟩
        (cols.mapIdx fun idx c =>
          let v := M row c
          if v = 0 then 0 else v * sparsePermAux n M (cols.eraseIdx idx) r).sum
      else 0

/-- Computable sparse permanent `sparsePerm n M`, equal to `permMat n M` for every `M`. -/
def sparsePerm {R : Type} [CommRing R] [DecidableEq R] (n : Nat) (M : Fin n → Fin n → R) : R :=
  sparsePermAux n M (List.finRange n) n

private theorem mapIdx_eq_map_fin {α β : Type} (xs : List α) (f : Nat → α → β) :
    xs.mapIdx f = (List.finRange xs.length).map fun j => f j.val (xs[j.val]'j.isLt) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
      simp only [List.mapIdx_cons, List.length_cons, List.finRange_succ, List.map_cons, Fin.val_zero,
        List.getElem_cons_zero, List.map_map]
      congr 1
      rw [ih (fun k => f (k + 1))]
      apply List.map_congr_left; intro j _
      rfl

private theorem mapIdx_eq_map_fin_len {α β : Type} (xs : List α) {k : Nat} (hk : xs.length = k)
    (f : Nat → α → β) :
    xs.mapIdx f = (List.finRange k).map fun j => f j.val (xs[j.val]'(by rw [hk]; exact j.isLt)) := by
  subst hk
  exact mapIdx_eq_map_fin xs f

private theorem map_fin_eq_univ_sum {R : Type} [CommRing R] :
    ∀ (m : Nat) (g : Fin m → R), ((List.finRange m).map g).sum = ∑ j : Fin m, g j
  | 0, g => by simp
  | m + 1, g => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      have ih := map_fin_eq_univ_sum m (fun j => g j.succ)
      change g 0 + ((List.finRange m).map fun j => g j.succ).sum = g 0 + ∑ j : Fin m, g j.succ
      rw [ih]

private theorem getElem_eraseIdx_succAbove {α : Type} :
    ∀ (xs : List α) (k : Nat) (hlen : xs.length = k + 1) (j : Fin (k + 1)) (i : Fin k),
      (let ys := xs.eraseIdx j.val
       ys[i.val]'(by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega)) =
        xs[(j.succAbove i).val]'(by omega)
  | x :: xs, k, hlen, j, i => by
      cases j using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ j' =>
          cases k with
          | zero => exact Fin.elim0 i
          | succ k' =>
              cases i using Fin.cases with
              | zero => simp [Fin.succAbove]
              | succ i' =>
                  have hxs : xs.length = k' + 1 := by simp at hlen; omega
                  have ih := getElem_eraseIdx_succAbove xs k' hxs j' i'
                  have hsuc : (j'.succ.succAbove i'.succ).val = (j'.succAbove i').val + 1 := by
                    simp only [Fin.succAbove]
                    by_cases h : i'.castSucc < j'
                    · simp [h, Fin.succ_lt_succ_iff]
                    · simp [h, Fin.succ_lt_succ_iff]
                  have hlt_i : (j'.succAbove i').val < xs.length := by rw [hxs]; exact (j'.succAbove i').isLt
                  have hlt_s : (j'.succ.succAbove i'.succ).val < (x :: xs).length := by
                    rw [List.length_cons, hsuc]; omega
                  let full := x :: xs
                  have heq : full[(j'.succ.succAbove i'.succ).val]'hlt_s =
                      xs[(j'.succAbove i').val]'hlt_i := by
                    simp only [full, hsuc, List.getElem_cons_succ]
                  have heq_l : (let ys := (x :: xs).eraseIdx j'.succ.val; ys[i'.succ.val]'(by
                      rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega)) =
                      (let ys := xs.eraseIdx j'.val; ys[i'.val]'(by
                        rw [List.length_eraseIdx_of_lt (by omega), hxs]; omega)) := by
                    dsimp only
                    simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.getElem_cons_succ]
                  exact heq_l.trans (ih.trans heq.symm)

private theorem sparsePermAux_eq_perm {R : Type} [CommRing R] [DecidableEq R] (n : Nat)
    (M : Fin n → Fin n → R) :
    ∀ (k : Nat) (hk : k ≤ n) (cols : List (Fin n)) (hlen : cols.length = k),
      sparsePermAux n M cols k =
        ∑ σ : Equiv.Perm (Fin k),
          ∏ i : Fin k, M ⟨n - k + i.val, by omega⟩ (cols[(σ i).val]'(by rw [hlen]; exact (σ i).isLt))
  | 0, _, cols, hlen => by
      cases cols with
      | nil =>
          simp only [sparsePermAux, Fintype.sum_unique, Fin.prod_univ_zero]
      | cons _ _ => simp at hlen
  | r + 1, hk, cols, hlen => by
      dsimp only [sparsePermAux]
      simp only [show r < n by omega, ↓reduceDIte]
      rw [mapIdx_eq_map_fin_len _ hlen, map_fin_eq_univ_sum]
      have hterm : ∀ j : Fin (r + 1),
          (let v := M ⟨n - 1 - r, by omega⟩ (cols[j.val]'(by omega))
           if v = 0 then 0 else v * sparsePermAux n M (cols.eraseIdx j.val) r) =
          M ⟨n - 1 - r, by omega⟩ (cols[j.val]'(by omega)) *
            ∑ τ : Equiv.Perm (Fin r), ∏ i : Fin r,
              M ⟨n - r + i.val, by omega⟩ (cols[(j.succAbove (τ i)).val]'(by omega)) := by
        intro j
        have hlen_e : (cols.eraseIdx j.val).length = r := by
          rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega
        rw [sparsePermAux_eq_perm n M r (by omega) (cols.eraseIdx j.val) hlen_e]
        have heq : (∑ τ : Equiv.Perm (Fin r), ∏ i : Fin r,
              M ⟨n - r + i.val, by omega⟩ (let ys := cols.eraseIdx j.val; ys[(τ i).val]'(by
                rw [hlen_e]; exact (τ i).isLt))) =
            ∑ τ : Equiv.Perm (Fin r), ∏ i : Fin r,
              M ⟨n - r + i.val, by omega⟩ (cols[(j.succAbove (τ i)).val]'(by
                rw [hlen]; exact (j.succAbove (τ i)).isLt)) := by
          refine Finset.sum_congr rfl fun τ _ => Finset.prod_congr rfl fun i _ => ?_
          rw [getElem_eraseIdx_succAbove cols r hlen j (τ i)]
        rw [heq]
        dsimp only
        split_ifs with hv
        · rw [hv, zero_mul]
        · rfl
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      cases r with
      | zero =>
          have hu1 : ∀ x : Fin 1 × Equiv.Perm (Fin 0), x = (0, 1) :=
            fun ⟨a, b⟩ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          have hσ1 : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ => Subsingleton.elim _ _
          rw [Fintype.sum_eq_single (0, (1 : Equiv.Perm (Fin 0))) (fun x h => absurd (hu1 x) h),
            Fintype.sum_eq_single (1 : Equiv.Perm (Fin 1)) (fun σ h => absurd (hσ1 σ) h)]
          simp [Fin.succAbove]
      | succ r' =>
          refine Fintype.sum_equiv (Equiv.Perm.decomposeFin' (n := r')).symm
            (fun p : Fin (r' + 2) × Equiv.Perm (Fin (r' + 1)) =>
              M ⟨n - 1 - (r' + 1), by omega⟩ cols[p.1.val] *
                ∏ i : Fin (r' + 1),
                  M ⟨n - (r' + 1) + i.val, by omega⟩ cols[(p.1.succAbove (p.2 i)).val])
            (fun σ : Equiv.Perm (Fin (r' + 2)) =>
              ∏ i : Fin (r' + 2),
                M ⟨n - (r' + 2) + i.val, by omega⟩ cols[(σ i).val])
            fun p => by
              rcases p with ⟨j, τ⟩
              symm
              rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm]
              have hrow0 : (⟨n - (r' + 2) + (0 : Fin (r' + 2)).val, by omega⟩ : Fin n) =
                  ⟨n - 1 - (r' + 1), by omega⟩ := Fin.ext (by dsimp only [Fin.val_zero]; omega)
              rw [hrow0]
              refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
              have hrowi : (⟨n - (r' + 2) + i.succ.val, by omega⟩ : Fin n) =
                  ⟨n - (r' + 1) + i.val, by omega⟩ := Fin.ext (by dsimp only [Fin.val_succ]; omega)
              rw [hrowi]
              rfl

/-- Equivalence between `sparsePerm n M` and `permMat n M` for every `n × n` matrix `M`. -/
theorem sparsePerm_eq_permMat {R : Type} [CommRing R] [DecidableEq R] (n : Nat)
    (M : Fin n → Fin n → R) : sparsePerm n M = permMat n M := by
  rw [sparsePerm, sparsePermAux_eq_perm n M n (le_refl n) (List.finRange n) List.length_finRange,
    permMat_eq_sum_perm]
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
  simp

/-- `n × n` tridiagonal `{0, 1}` matrix with `1`s on the main, super-, and sub-diagonals
(`|i - j| ≤ 1`). -/
def tridiagOnes (n : Nat) : Fin n → Fin n → Int := fun i j =>
  if i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

private theorem bagTree_coversHyperedge_of_allBags {H : FiniteHypergraph} (e : Fin H.numE)
    (bag : List (Fin H.numV)) :
    ∀ (t : BagTree H.numV),
      bag ∈ t.allBags → (H.incVerts e).all (fun v => memBool v bag) = true →
      t.coversHyperedge H e = true
  | .node b cs, hb, hcov => by
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true]
      rw [BagTree.allBags_node] at hb
      rcases List.mem_cons.mp hb with rfl | hcs
      · exact Or.inl hcov
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hcs
        have _ : c.treeSize < (BagTree.node b cs).treeSize := BagTree.treeSize_lt_of_mem hc
        exact ⟨c, hc, bagTree_coversHyperedge_of_allBags e bag c hbc hcov⟩
termination_by t => t.treeSize

private theorem bagTree_allBags_of_coversHyperedge {H : FiniteHypergraph} (e : Fin H.numE) :
    ∀ t : BagTree H.numV, t.coversHyperedge H e = true →
      ∃ bag ∈ t.allBags, (H.incVerts e).all (fun v => memBool v bag) = true
  | .node bag cs => fun hcov => by
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov
      rcases hcov with hbag | hcs
      · exact ⟨bag, by rw [BagTree.allBags_node]; exact List.mem_cons_self, hbag⟩
      · rw [List.any_eq_true] at hcs
        obtain ⟨c, hc, hcc⟩ := hcs
        have _ : c.treeSize < (BagTree.node bag cs).treeSize := BagTree.treeSize_lt_of_mem hc
        obtain ⟨b', hb', hok⟩ := bagTree_allBags_of_coversHyperedge e c hcc
        exact ⟨b', by rw [BagTree.allBags_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hb'⟩), hok⟩
termination_by t => t.treeSize

/-- Off-diagonal support graph of `tridiagOnes n` is isomorphic to the path graph `P_n` and
therefore has treewidth at most `1`. -/
theorem tridiagOnes_tw_le_one (n : Nat) : MatrixHasTreeWidth (tridiagOnes n) 1 := by
  obtain ⟨td, htd_w⟩ := pathGraph_tw_le_one n
  let G := matSupportGraph (tridiagOnes n)
  let H := tseitinToHypergraph G
  refine ⟨⟨td.root, td.vert_covered, ?_, td.running_intersection⟩, htd_w⟩
  intro e
  let es := matSupportEdges n (tridiagOnes n)
  have hmem := (mem_matSupportEdges_iff n (tridiagOnes n) (es[e.val]'e.isLt)).mp
    (List.getElem_mem e.isLt)
  let u : Fin n := (G.endpoints e).1
  let v : Fin n := (G.endpoints e).2
  have huv_lt : u.val < v.val := hmem.1
  have huv_adj : tridiagOnes n u v ≠ 0 ∨ tridiagOnes n v u ≠ 0 := hmem.2
  have hdiff : u.val + 1 = v.val := by
    change (if u.val = v.val ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val then (1 : Int) else 0) ≠ 0 ∨
      (if v.val = u.val ∨ v.val + 1 = u.val ∨ u.val + 1 = v.val then (1 : Int) else 0) ≠ 0 at huv_adj
    rcases huv_adj with h_adj | h_adj <;> split_ifs at h_adj <;> omega
  let ep : Fin (n - 1) := ⟨u.val, by have hv_lt : v.val < n := v.isLt; omega⟩
  have hcov := td.edge_covered ep
  obtain ⟨bag, hbag, hok⟩ := bagTree_allBags_of_coversHyperedge ep td.root hcov
  have hend1 : (pathGraph n).endpoints ep = (u, v) := by
    ext <;> simp [pathGraph, pathEndpoints, ep, hdiff]
  refine bagTree_coversHyperedge_of_allBags e bag td.root hbag ?_
  rw [List.all_eq_true] at hok ⊢
  intro w hw
  dsimp only [FiniteHypergraph.incVerts] at hw
  rw [mem_canonSubset] at hw
  simp only [tseitinToHypergraph, Bool.or_eq_true, decide_eq_true_eq] at hw
  apply hok w
  exact (mem_canonSubset (n := (tseitinToHypergraph (pathGraph n)).numV)
    (p := (tseitinToHypergraph (pathGraph n)).inc ep) (v := w)).mpr (by
      simp only [tseitinToHypergraph, Bool.or_eq_true, decide_eq_true_eq, hend1]
      exact hw)

/-- For every `n ≥ 2`, `matSupportGraph (tridiagOnes n)` has exact treewidth `1`. -/
theorem tridiagOnes_tw_exact (n : Nat) (hn : 2 ≤ n) :
    treeWidth (tseitinToHypergraph (matSupportGraph (tridiagOnes n))) = 1 := by
  have hle : treeWidth (tseitinToHypergraph (matSupportGraph (tridiagOnes n))) ≤ 1 :=
    treeWidth_le_of_hasTreeWidth (tridiagOnes_tw_le_one n)
  let G := matSupportGraph (tridiagOnes n); let H := tseitinToHypergraph G
  have h01_mem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ matSupportEdges n (tridiagOnes n) := by
    rw [mem_matSupportEdges_iff]; refine ⟨by simp, Or.inl (by simp [tridiagOnes])⟩
  obtain ⟨e0_idx, he0_lt, he0_eq⟩ := List.mem_iff_getElem.mp h01_mem
  let e0 : Fin G.numE := ⟨e0_idx, he0_lt⟩
  let v0 : Fin G.numV := ⟨0, show 0 < G.numV by change 0 < n; omega⟩
  let v1 : Fin G.numV := ⟨1, show 1 < G.numV by change 1 < n; omega⟩
  have hend : G.endpoints e0 = (v0, v1) := he0_eq
  have he0_0 : H.inc e0 v0 = true := by
    change (decide ((G.endpoints e0).1 = v0) || decide ((G.endpoints e0).2 = v0)) = true
    rw [hend]; simp
  have he0_1 : H.inc e0 v1 = true := by
    change (decide ((G.endpoints e0).1 = v1) || decide ((G.endpoints e0).2 = v1)) = true
    rw [hend]; simp
  let B : Bramble H := {
    sets := [[(v0 : Fin H.numV)], [(v1 : Fin H.numV)]]
    connected := fun S hS => by
      rcases List.mem_cons.mp hS with rfl | hrest
      · refine ⟨by simp, fun a ha b hb => ?_⟩
        obtain rfl := List.mem_singleton.mp ha; obtain rfl := List.mem_singleton.mp hb
        exact HyperWalk.refl (H := H) v0 List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hrest
        refine ⟨by simp, fun a ha b hb => ?_⟩
        obtain rfl := List.mem_singleton.mp ha; obtain rfl := List.mem_singleton.mp hb
        exact HyperWalk.refl (H := H) v1 List.mem_cons_self
    touches := fun S₁ hS₁ S₂ hS₂ => by
      rcases List.mem_cons.mp hS₁ with rfl | h1 <;> rcases List.mem_cons.mp hS₂ with rfl | h2
      · exact Or.inl ⟨v0, List.mem_cons_self, List.mem_cons_self⟩
      · obtain rfl := List.mem_singleton.mp h2
        exact Or.inr ⟨e0, v0, v1, List.mem_cons_self, List.mem_cons_self, he0_0, he0_1⟩
      · obtain rfl := List.mem_singleton.mp h1
        exact Or.inr ⟨e0, v1, v0, List.mem_cons_self, List.mem_cons_self, he0_1, he0_0⟩
      · obtain rfl := List.mem_singleton.mp h1; obtain rfl := List.mem_singleton.mp h2
        exact Or.inl ⟨v1, List.mem_cons_self, List.mem_cons_self⟩
  }
  have hord : B.HasOrderAtLeast 2 := by
    intro X hhits
    obtain ⟨a, haS, haX⟩ := hhits [v0] List.mem_cons_self
    obtain ⟨b, hbS, hbX⟩ := hhits [v1] (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain rfl := List.mem_singleton.mp haS; obtain rfl := List.mem_singleton.mp hbS
    have hne : (v0 : Fin H.numV) ≠ (v1 : Fin H.numV) := fun h => by
      have := congrArg Fin.val h; simp [v0, v1] at this
    exact list_inj_length_le [v0, v1] (dedupLits X) (by simp [hne]) (fun x => x)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mem_dedupLits.mpr haX
        · obtain rfl := List.mem_singleton.mp hx; exact mem_dedupLits.mpr hbX)
      (fun _ _ _ _ h => h)
  have hge2 : 2 ≤ treeWidth H + 1 := bramble_hitting_le_tw_plus_one hord (hasTreeWidth_treeWidth H)
  change 2 ≤ treeWidth (tseitinToHypergraph (matSupportGraph (tridiagOnes n))) + 1 at hge2
  omega

/-- Standard Fibonacci recurrence (`fibSeq 0 = 0`, `fibSeq 1 = 1`, `fibSeq (n+2) = fibSeq n + fibSeq (n+1)`). -/
def fibSeq : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibSeq n + fibSeq (n + 1)

private def tridiagUnliftFun {k : Nat} (f : Fin (k + 1) → Fin (k + 1))
    (hf : f 0 = 0) (hinj : Function.Injective f) (i : Fin k) : Fin k :=
  ⟨(f i.succ).val - 1, by
    have hne : f i.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hinj (h.trans hf.symm))
    have hlt := (f i.succ).isLt
    have hv : (f i.succ).val ≠ 0 := fun h => hne (Fin.ext h)
    omega⟩

private def tridiagLift (k : Nat) :
    Equiv.Perm (Fin k) ≃ {σ : Equiv.Perm (Fin (k + 1)) // σ 0 = 0} where
  toFun := fun τ => ⟨{
    toFun := Fin.cases 0 (fun i => (τ i).succ)
    invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
    left_inv := fun i => by cases i using Fin.cases <;> simp
    right_inv := fun i => by cases i using Fin.cases <;> simp
  }, rfl⟩
  invFun := fun σ =>
    have h0' : σ.1.symm 0 = 0 := σ.1.symm_apply_eq.mpr σ.2.symm
    {
      toFun := tridiagUnliftFun σ.1 σ.2 σ.1.injective
      invFun := tridiagUnliftFun σ.1.symm h0' σ.1.symm.injective
      left_inv := fun i => by
        ext; dsimp only [tridiagUnliftFun]
        have hne : σ.1 i.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (σ.1.injective (h.trans σ.2.symm))
        have hv : 0 < (σ.1 i.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have heq : (⟨(σ.1 i.succ).val - 1, by omega⟩ : Fin k).succ = σ.1 i.succ := by
          ext; simp [Nat.sub_add_cancel hv]
        rw [heq, Equiv.symm_apply_apply]; rfl
      right_inv := fun i => by
        ext; dsimp only [tridiagUnliftFun]
        have hne : σ.1.symm i.succ ≠ 0 := fun h =>
          Fin.succ_ne_zero _ (σ.1.symm.injective (h.trans h0'.symm))
        have hv : 0 < (σ.1.symm i.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have heq : (⟨(σ.1.symm i.succ).val - 1, by omega⟩ : Fin k).succ = σ.1.symm i.succ := by
          ext; simp [Nat.sub_add_cancel hv]
        rw [heq, Equiv.apply_symm_apply]; rfl
    }
  left_inv := fun τ => by
    ext i; dsimp only [Equiv.coe_fn_mk, tridiagUnliftFun, Fin.cases_succ, Fin.val_succ]; omega
  right_inv := fun σ => by
    ext i
    cases i using Fin.cases with
    | zero => exact congrArg Fin.val σ.2.symm
    | succ j =>
        have hne : σ.1 j.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (σ.1.injective (h.trans σ.2.symm))
        have hv : 0 < (σ.1 j.succ).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        simp only [Equiv.coe_fn_mk, Fin.cases_succ, Fin.val_succ, tridiagUnliftFun]
        omega

/-- Exact Fibonacci recurrence for the permanent of `tridiagOnes n`:
`permMat n (tridiagOnes n) = (fibSeq (n + 1) : ℤ)` for every `n`. -/
theorem tridiagOnes_perm_eq_fib : ∀ n : Nat, permMat n (tridiagOnes n) = (fibSeq (n + 1) : Int) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | k
      · simp [permMat, permEval, fibSeq]
      · simp [permMat, permEval, tridiagOnes, ValiantPermanentSelfReduce.flatMat, fibSeq]
      · rw [permMat, permEval,
          permanentFamily_succ_laplace (RingHom.id Int) (k + 1)
            (ValiantPermanentSelfReduce.flatMat (tridiagOnes (k + 2)))]
        rw [List.finRange_succ, List.map_cons, List.sum_cons, ValiantPermanentSelfReduce.flatMat_matEntryIdx]
        have hm0 : tridiagOnes (k + 2) 0 0 = 1 := by simp [tridiagOnes]
        have hmin0 : minorMatrix (k + 1) 0 (ValiantPermanentSelfReduce.flatMat (tridiagOnes (k + 2))) =
            ValiantPermanentSelfReduce.flatMat (tridiagOnes (k + 1)) := by
          ext idx
          simp only [minorMatrix, minorEntryIdx, ValiantPermanentSelfReduce.flatMat,
            matRow_matEntryIdx, matCol_matEntryIdx, Fin.succAbove]
          simp [tridiagOnes]
        rw [hm0, one_mul, hmin0]
        change permMat (k + 1) (tridiagOnes (k + 1)) + _ = _
        rw [ih (k + 1) (Nat.lt_succ_self _)]
        rw [List.finRange_succ, List.map_map, List.map_cons, List.sum_cons, List.map_map]
        have htail_zero : ((List.finRange k).map fun j : Fin k =>
            ValiantPermanentSelfReduce.flatMat (tridiagOnes (k + 2))
                (PNP.IdealProofSystem.matEntryIdx (k + 2) 0 j.succ.succ) *
              (PNP.IdealProofSystem.permanentFamily Int).evalHom (RingHom.id Int) (k + 1)
                (minorMatrix (k + 1) j.succ.succ
                  (ValiantPermanentSelfReduce.flatMat (tridiagOnes (k + 2))))).sum = 0 := by
          trans ((List.finRange k).map fun _ : Fin k => (0 : Int)).sum
          · apply congrArg List.sum; apply List.map_congr_left; intro j _
            rw [ValiantPermanentSelfReduce.flatMat_matEntryIdx]
            have hz : tridiagOnes (k + 2) 0 j.succ.succ = 0 := by simp [tridiagOnes]
            rw [hz, zero_mul]
          · simp
        simp only [Function.comp_def]
        rw [htail_zero, add_zero, ValiantPermanentSelfReduce.flatMat_matEntryIdx]
        have hm1 : tridiagOnes (k + 2) 0 (Fin.succ 0) = 1 := by simp [tridiagOnes]
        rw [hm1, one_mul]
        let M1 : Fin (k + 1) → Fin (k + 1) → Int := fun i j =>
          tridiagOnes (k + 2) i.succ ((Fin.succ 0 : Fin (k + 2)).succAbove j)
        have hM1_eq : minorMatrix (k + 1) (Fin.succ 0)
            (ValiantPermanentSelfReduce.flatMat (tridiagOnes (k + 2))) =
            ValiantPermanentSelfReduce.flatMat M1 := by
          ext idx
          simp only [minorMatrix, minorEntryIdx, ValiantPermanentSelfReduce.flatMat,
            matRow_matEntryIdx, matCol_matEntryIdx, M1]
        rw [hM1_eq]
        change (fibSeq (k + 2) : Int) + permMat (k + 1) M1 = _
        have hperm_M1 : permMat (k + 1) M1 = permMat k (tridiagOnes k) := by
          rw [permMat_eq_sum_perm, permMat_eq_sum_perm]
          have hsa0 : (Fin.succ 0 : Fin (k + 2)).succAbove (0 : Fin (k + 1)) = 0 := by
            simp [Fin.succAbove]
          have hsa_succ : ∀ x : Fin k,
              (Fin.succ 0 : Fin (k + 2)).succAbove x.succ = x.succ.succ := fun x => by
            simp [Fin.succAbove, Fin.lt_def]
          have hzero : ∀ σ : Equiv.Perm (Fin (k + 1)), σ 0 ≠ 0 → ∏ i : Fin (k + 1), M1 i (σ i) = 0 := by
            intro σ hne
            have hi0 : σ.symm 0 ≠ 0 := fun h =>
              hne ((congrArg σ h.symm).trans (Equiv.apply_symm_apply σ 0))
            refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm 0)) ?_
            rw [Equiv.apply_symm_apply]
            have hval : 1 ≤ (σ.symm 0).val := Nat.pos_of_ne_zero (fun hv => hi0 (Fin.ext hv))
            dsimp only [M1]; rw [hsa0]; dsimp only [tridiagOnes]
            rw [ite_eq_right_iff.mpr (by intro h; simp [Fin.val_succ] at h; omega)]
          rw [← Finset.sum_subset (Finset.filter_subset (fun σ : Equiv.Perm (Fin (k + 1)) => σ 0 = 0) Finset.univ)
            fun σ _ hnot => hzero σ (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
          rw [← Finset.sum_coe_sort (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 1)) => σ 0 = 0)]
          let eFil : Equiv.Perm (Fin k) ≃ ↑(Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 1)) => σ 0 = 0) :=
            (tridiagLift k).trans (Equiv.subtypeEquivRight fun σ => by simp)
          symm
          refine Fintype.sum_equiv eFil _ _ fun τ => ?_
          rw [Fin.prod_univ_succ]
          have h00 : M1 0 ((eFil τ).1 0) = 1 := by
            have h0v : (eFil τ).1 0 = 0 := rfl
            dsimp only [M1]; rw [h0v, hsa0]; simp [tridiagOnes]
          rw [h00, one_mul]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hiv : (eFil τ).1 i.succ = (τ i).succ := rfl
          dsimp only [M1]; rw [hiv, hsa_succ]
          simp [tridiagOnes]
        rw [hperm_M1, ih k (by omega)]
        norm_cast
        rw [show fibSeq (k + 3) = fibSeq (k + 1) + fibSeq (k + 2) from rfl]
        omega

/-- Choice-free finite `decide` witness verifying the `tw = 1` tridiagonal Fibonacci
permanent sequence `[2, 3, 5, 8, 13]` (`n = 2, 3, 4, 5, 6`). -/
theorem tridiag_fib_decide_witness :
    sparsePerm 2 (tridiagOnes 2) = 2 ∧
    sparsePerm 3 (tridiagOnes 3) = 3 ∧
    sparsePerm 4 (tridiagOnes 4) = 5 ∧
    sparsePerm 5 (tridiagOnes 5) = 8 ∧
    sparsePerm 6 (tridiagOnes 6) = 13 := by
  decide

/-! ## Section 2: Flarup–Koiran–Lyaudet Formula Lowering `VF ⊆ per(tw ≤ 2)` -/

/-- Vertex count `N ≥ 3` of the two-terminal series-parallel permanent matrix `fklOpenMat C`
for `C : ArithCirc F n` (with designated source `0` and sink `1`). -/
def fklSize {F : Type} {n : Nat} : ArithCirc F n → Nat
  | .const _ => 3
  | .var _   => 3
  | .add a b => fklSize a + fklSize b - 2
  | .mul a b => fklSize a + fklSize b - 1

/-- Lower bound `3 ≤ fklSize C` and upper bound `fklSize C ≤ 3 * C.size` for every formula `C`. -/
theorem fklSize_bounds {F : Type} {n : Nat} :
    ∀ C : ArithCirc F n, 3 ≤ fklSize C ∧ fklSize C ≤ 3 * C.size
  | .const _ => ⟨le_refl 3, by simp [fklSize, ArithCirc.size]⟩
  | .var _   => ⟨le_refl 3, by simp [fklSize, ArithCirc.size]⟩
  | .add a b => by
      have ha := fklSize_bounds a; have hb := fklSize_bounds b
      simp only [fklSize, ArithCirc.size]; omega
  | .mul a b => by
      have ha := fklSize_bounds a; have hb := fklSize_bounds b
      simp only [fklSize, ArithCirc.size]; omega

/-- Evaluate an `Option (ABPLabel F n)` matrix entry template in any commutative ring `R`. -/
def evalOptLabel {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) : Option (ABPLabel F n) → R
  | none => 0
  | some lbl => lbl.eval φ x

/-- Pointwise evaluation of a template matrix `M : Fin N → Fin N → Option (ABPLabel F n)`. -/
def evalTemplateMat {F R : Type} [CommRing F] [CommRing R] {n N : Nat}
    (φ : F →+* R) (x : Fin n → R) (M : Fin N → Fin N → Option (ABPLabel F n)) :
    Fin N → Fin N → R :=
  fun i j => evalOptLabel φ x (M i j)

/-- Strictly upper-triangular list of nonzero off-diagonal support edges for a template matrix. -/
def templateSupportEdges {F : Type} {n N : Nat} (M : Fin N → Fin N → Option (ABPLabel F n)) :
    List (Fin N × Fin N) :=
  ((List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)).filter
    fun p => decide (p.1.val < p.2.val) && ((M p.1 p.2).isSome || (M p.2 p.1).isSome)

/-- Structural `TseitinGraph` on the off-diagonal nonzero template entries of `M`. -/
def templateSupportGraph {F : Type} {n N : Nat}
    (M : Fin N → Fin N → Option (ABPLabel F n)) : TseitinGraph where
  numV := N
  numE := (templateSupportEdges M).length
  endpoints e :=
    let es := templateSupportEdges M
    es[e.val]'e.isLt
  no_self_loop e := by
    let es := templateSupportEdges M
    have hmem := (List.mem_filter.mp (List.getElem_mem e.isLt)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    intro heq
    have hlt := hmem.1
    change (es[e.val]'e.isLt).1 = (es[e.val]'e.isLt).2 at heq
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Any tree decomposition of `templateSupportGraph M` covers `matSupportGraph (evalTemplateMat φ x M)`
under every specialization `(φ, x)`. -/
theorem matrixHasTreeWidth_of_template {F R : Type} [CommRing F] [CommRing R] {n N : Nat}
    [DecidableEq R] (φ : F →+* R) (x : Fin n → R)
    (M : Fin N → Fin N → Option (ABPLabel F n)) {k : Nat}
    (htw : HasTreeWidth (tseitinToHypergraph (templateSupportGraph M)) k) :
    MatrixHasTreeWidth (evalTemplateMat φ x M) k := by
  obtain ⟨td, htd_w⟩ := htw
  let G := matSupportGraph (evalTemplateMat φ x M)
  let H := tseitinToHypergraph G
  refine ⟨⟨td.root, td.vert_covered, ?_, td.running_intersection⟩, htd_w⟩
  intro e
  let es := matSupportEdges N (evalTemplateMat φ x M)
  have hmem := (mem_matSupportEdges_iff N (evalTemplateMat φ x M) (es[e.val]'e.isLt)).mp
    (List.getElem_mem e.isLt)
  let u : Fin N := (G.endpoints e).1
  let v : Fin N := (G.endpoints e).2
  have huv_lt : u.val < v.val := hmem.1
  have huv_nz : evalTemplateMat φ x M u v ≠ 0 ∨ evalTemplateMat φ x M v u ≠ 0 := hmem.2
  have hsome : (M u v).isSome = true ∨ (M v u).isSome = true := by
    rcases huv_nz with h1 | h2
    · left; cases hM : M u v with
      | none => simp [evalTemplateMat, evalOptLabel, hM] at h1
      | some _ => rfl
    · right; cases hM : M v u with
      | none => simp [evalTemplateMat, evalOptLabel, hM] at h2
      | some _ => rfl
  have hmem_t : (u, v) ∈ templateSupportEdges M := by
    rw [templateSupportEdges, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨u, List.mem_finRange _, ?_⟩, ?_⟩
    · rw [List.mem_map]; exact ⟨v, List.mem_finRange _, rfl⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨huv_lt, hsome⟩
  obtain ⟨et_idx, het_lt, het_eq⟩ := List.mem_iff_getElem.mp hmem_t
  let et : Fin (templateSupportGraph M).numE := ⟨et_idx, het_lt⟩
  have hcov := td.edge_covered et
  obtain ⟨bag, hbag, hok⟩ := bagTree_allBags_of_coversHyperedge et td.root hcov
  refine bagTree_coversHyperedge_of_allBags e bag td.root hbag ?_
  rw [List.all_eq_true] at hok ⊢
  intro w hw
  dsimp only [FiniteHypergraph.incVerts] at hw
  rw [mem_canonSubset] at hw
  simp only [tseitinToHypergraph, Bool.or_eq_true, decide_eq_true_eq] at hw
  apply hok w
  have het : (templateSupportGraph M).endpoints et = (u, v) := het_eq
  exact (mem_canonSubset (n := (tseitinToHypergraph (templateSupportGraph M)).numV)
    (p := (tseitinToHypergraph (templateSupportGraph M)).inc et) (v := w)).mpr (by
      simp only [tseitinToHypergraph, Bool.or_eq_true, decide_eq_true_eq, het]
      exact hw)

/-- Canonical `A`-branch projection for parallel series-parallel union (`add`) on `0..Na+Nb-3`. -/
def fklAddProjA (Na : Nat) (k : Nat) : Option (Fin Na) :=
  if hk : k < Na then some ⟨k, hk⟩ else none

/-- Canonical `B`-branch projection for parallel series-parallel union (`add`) on `0..Na+Nb-3`. -/
def fklAddProjB (Na Nb : Nat) (hNb : 3 ≤ Nb) (k : Nat) : Option (Fin Nb) :=
  if hk01 : k ≤ 1 then some ⟨k, by omega⟩
  else if hk : Na ≤ k ∧ k - Na + 2 < Nb then some ⟨k - Na + 2, hk.2⟩
  else none

/-- Canonical `A`-branch embedding for parallel union (`add`). -/
def fklAddToFullA (Na Nb : Nat) (hNb : 3 ≤ Nb) (u : Fin Na) : Fin (Na + Nb - 2) :=
  ⟨u.val, by have := u.isLt; omega⟩

/-- Canonical `B`-branch embedding for parallel union (`add`). -/
def fklAddToFullB (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) (v : Fin Nb) : Fin (Na + Nb - 2) :=
  if hv : v.val ≤ 1 then ⟨v.val, by omega⟩
  else ⟨v.val - 2 + Na, by have := v.isLt; omega⟩

/-- Canonical `A`-branch projection for series concatenation (`mul`) on `0..Na+Nb-2`. -/
def fklMulProjA (Na : Nat) (hNa : 3 ≤ Na) (k : Nat) : Option (Fin Na) :=
  if k = 0 then some ⟨0, by omega⟩
  else if k = 2 then some ⟨1, by omega⟩
  else if hk : 3 ≤ k ∧ k ≤ Na then some ⟨k - 1, by omega⟩
  else none

/-- Canonical `B`-branch projection for series concatenation (`mul`) on `0..Na+Nb-2`. -/
def fklMulProjB (Na Nb : Nat) (hNb : 3 ≤ Nb) (k : Nat) : Option (Fin Nb) :=
  if k = 2 then some ⟨0, by omega⟩
  else if k = 1 then some ⟨1, by omega⟩
  else if hk : Na + 1 ≤ k ∧ k < Na + Nb - 1 then some ⟨k - Na + 1, by omega⟩
  else none

/-- Canonical `A`-branch embedding for series concatenation (`mul`). -/
def fklMulToFullA (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) (u : Fin Na) : Fin (Na + Nb - 1) :=
  if u.val = 0 then ⟨0, by omega⟩
  else if u.val = 1 then ⟨2, by omega⟩
  else ⟨u.val + 1, by have := u.isLt; omega⟩

/-- Canonical `B`-branch embedding for series concatenation (`mul`). -/
def fklMulToFullB (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) (v : Fin Nb) : Fin (Na + Nb - 1) :=
  if v.val = 0 then ⟨2, by omega⟩
  else if v.val = 1 then ⟨1, by omega⟩
  else ⟨v.val + Na - 1, by have := v.isLt; omega⟩

private theorem fklAddToFullA_inj (Na Nb : Nat) (hNb : 3 ≤ Nb) :
    Function.Injective (fklAddToFullA Na Nb hNb) := by
  intro x y h; ext; exact congrArg (Fin.val : Fin (Na + Nb - 2) → Nat) h

private theorem fklAddToFullB_inj (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) :
    Function.Injective (fklAddToFullB Na Nb hNa hNb) := by
  intro x y h
  dsimp only [fklAddToFullB] at h
  by_cases hx : x.val ≤ 1 <;> by_cases hy : y.val ≤ 1
  · simp only [hx, hy, ↓reduceDIte] at h
    ext; exact congrArg (Fin.val : Fin (Na + Nb - 2) → Nat) h
  · simp only [hx, hy, ↓reduceDIte] at h
    have hv := congrArg (Fin.val : Fin (Na + Nb - 2) → Nat) h
    dsimp only at hv; omega
  · simp only [hx, hy, ↓reduceDIte] at h
    have hv := congrArg (Fin.val : Fin (Na + Nb - 2) → Nat) h
    dsimp only at hv; omega
  · simp only [hx, hy, ↓reduceDIte] at h
    have hv := congrArg (Fin.val : Fin (Na + Nb - 2) → Nat) h
    dsimp only at hv; ext; omega

private theorem fklMulToFullA_inj (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) :
    Function.Injective (fklMulToFullA Na Nb hNa hNb) := by
  intro x y h
  dsimp only [fklMulToFullA] at h
  split_ifs at h with hx0 hy0 hx1 hy1 <;> ext <;>
    have hval := congrArg (Fin.val : Fin (Na + Nb - 1) → Nat) h <;> dsimp only at hval <;> omega

private theorem fklMulToFullB_inj (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) :
    Function.Injective (fklMulToFullB Na Nb hNa hNb) := by
  intro x y h
  dsimp only [fklMulToFullB] at h
  split_ifs at h with hx0 hy0 hx1 hy1 <;> ext <;>
    have hval := congrArg (Fin.val : Fin (Na + Nb - 1) → Nat) h <;> dsimp only at hval <;> omega

private theorem fklAddProjA_toFullA (Na Nb : Nat) (hNb : 3 ≤ Nb) (u : Fin Na) :
    fklAddProjA Na (fklAddToFullA Na Nb hNb u).val = some u := by
  simp [fklAddProjA, fklAddToFullA, u.isLt]

private theorem fklAddProjB_toFullB (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) (v : Fin Nb) :
    fklAddProjB Na Nb hNb (fklAddToFullB Na Nb hNa hNb v).val = some v := by
  dsimp only [fklAddProjB, fklAddToFullB]
  by_cases hv : v.val ≤ 1
  · simp only [hv, ↓reduceDIte]
  · simp only [hv, ↓reduceDIte]
    have h1 : ¬ v.val - 2 + Na ≤ 1 := by omega
    have h2 : Na ≤ v.val - 2 + Na ∧ v.val - 2 + Na - Na + 2 < Nb := ⟨by omega, by have := v.isLt; omega⟩
    simp only [h1, h2, ↓reduceDIte]
    exact congrArg some (Fin.ext (by dsimp only; have := v.isLt; omega))

private theorem fklMulProjA_toFullA (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) (u : Fin Na) :
    fklMulProjA Na hNa (fklMulToFullA Na Nb hNa hNb u).val = some u := by
  dsimp only [fklMulProjA, fklMulToFullA]
  by_cases hu0 : u.val = 0
  · simp only [hu0, ↓reduceIte]; exact congrArg some (Fin.ext (by dsimp only; omega))
  · by_cases hu1 : u.val = 1
    · simp only [hu1, ↓reduceIte]; exact congrArg some (Fin.ext (by dsimp only; omega))
    · simp only [hu0, hu1, ↓reduceIte]
      have hne0 : ¬ u.val + 1 = 0 := by omega
      have hne2 : ¬ u.val + 1 = 2 := by omega
      have hrg : 3 ≤ u.val + 1 ∧ u.val + 1 ≤ Na := ⟨by omega, by have := u.isLt; omega⟩
      simp only [hne0, hne2, hrg, ↓reduceIte]
      exact congrArg some (Fin.ext (by dsimp only; have := u.isLt; omega))

private theorem fklMulProjB_toFullB (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb) (v : Fin Nb) :
    fklMulProjB Na Nb hNb (fklMulToFullB Na Nb hNa hNb v).val = some v := by
  dsimp only [fklMulProjB, fklMulToFullB]
  by_cases hv0 : v.val = 0
  · simp only [hv0, ↓reduceIte]; exact congrArg some (Fin.ext (by dsimp only; omega))
  · by_cases hv1 : v.val = 1
    · simp only [hv1, ↓reduceIte]; exact congrArg some (Fin.ext (by dsimp only; omega))
    · simp only [hv0, hv1, ↓reduceIte]
      have hne2 : ¬ v.val + Na - 1 = 2 := by omega
      have hne1 : ¬ v.val + Na - 1 = 1 := by omega
      have hrg : Na + 1 ≤ v.val + Na - 1 ∧ v.val + Na - 1 < Na + Nb - 1 :=
        ⟨by omega, by have := v.isLt; omega⟩
      simp only [hne2, hne1, hrg, ↓reduceIte]
      exact congrArg some (Fin.ext (by dsimp only; have := v.isLt; omega))

/-- Open two-terminal `(0 ⇝ 1)` series-parallel template matrix (`Fin (fklSize C)`) using
`Option (ABPLabel F n)`. -/
def fklTemplateOpenMat {F : Type} [One F] {n : Nat} :
    (C : ArithCirc F n) → Fin (fklSize C) → Fin (fklSize C) → Option (ABPLabel F n)
  | .const c => fun i j =>
      if i.val = 0 ∧ j.val = 2 then some (.const c)
      else if i.val = 2 ∧ j.val = 1 then some (.const (1 : F))
      else none
  | .var v => fun i j =>
      if i.val = 0 ∧ j.val = 2 then some (.var v)
      else if i.val = 2 ∧ j.val = 1 then some (.const (1 : F))
      else none
  | .add a b => fun i j =>
      let Na := fklSize a; let Nb := fklSize b
      have hb3 : 3 ≤ Nb := (fklSize_bounds b).1
      let ma := fklTemplateOpenMat a
      let mb := fklTemplateOpenMat b
      match fklAddProjA Na i.val, fklAddProjA Na j.val with
      | some ia, some ja => ma ia ja
      | _, _ =>
        match fklAddProjB Na Nb hb3 i.val, fklAddProjB Na Nb hb3 j.val with
        | some ib, some jb => mb ib jb
        | _, _ => none
  | .mul a b => fun i j =>
      let Na := fklSize a; let Nb := fklSize b
      have ha3 : 3 ≤ Na := (fklSize_bounds a).1
      have hb3 : 3 ≤ Nb := (fklSize_bounds b).1
      let ma := fklTemplateOpenMat a
      let mb := fklTemplateOpenMat b
      match fklMulProjA Na ha3 i.val, fklMulProjA Na ha3 j.val with
      | some ia, some ja =>
        if ia = ja then none else ma ia ja
      | _, _ =>
        match fklMulProjB Na Nb hb3 i.val, fklMulProjB Na Nb hb3 j.val with
        | some ib, some jb => mb ib jb
        | _, _ => none

/-- Closed template matrix closing `fklTemplateOpenMat C` with `(1, 0) ↦ 1` and self-loops `(v, v) ↦ 1`
for `v ≥ 2`. -/
def fklTemplateCloseLoop {F : Type} [One F] {n : Nat} (N : Nat)
    (M : Fin N → Fin N → Option (ABPLabel F n)) :
    Fin N → Fin N → Option (ABPLabel F n) := fun i j =>
  if i.val = 1 ∧ j.val = 0 then some (.const (1 : F))
  else if i.val = j.val then (if 2 ≤ i.val then some (.const (1 : F)) else none)
  else M i j

/-- Closed two-terminal FKL template matrix for `C : ArithCirc F n`. -/
def fklTemplateMatrix {F : Type} [One F] {n : Nat} (C : ArithCirc F n) :
    Fin (fklSize C) → Fin (fklSize C) → Option (ABPLabel F n) :=
  fklTemplateCloseLoop (fklSize C) (fklTemplateOpenMat C)

/-- Open two-terminal `(0 ⇝ 1)` series-parallel matrix over `[CommRing R]` along `φ : F →+* R`. -/
def fklOpenMat {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R) {n : Nat}
    (x : Fin n → R) (C : ArithCirc F n) : Fin (fklSize C) → Fin (fklSize C) → R :=
  evalTemplateMat φ x (fklTemplateOpenMat C)

/-- Close a two-terminal open matrix `M : Fin N → Fin N → R` (source `0`, sink `1`) by adding
feedback edge `(1, 0) = 1` and self-loops `(v, v) = 1` for all internal vertices `v ≥ 2`. -/
def fklCloseLoop {R : Type} [CommRing R] (N : Nat) (M : Fin N → Fin N → R) :
    Fin N → Fin N → R := fun i j =>
  if i.val = 1 ∧ j.val = 0 then 1
  else if i.val = j.val then (if 2 ≤ i.val then 1 else 0)
  else M i j

/-- Closed matrix `fklCircMatrix φ x C` for `C : ArithCirc F n`. -/
def fklCircMatrix {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R) {n : Nat}
    (x : Fin n → R) (C : ArithCirc F n) : Fin (fklSize C) → Fin (fklSize C) → R :=
  fklCloseLoop (fklSize C) (fklOpenMat φ x C)

/-- Evaluating `fklTemplateMatrix C` under `(φ, x)` equals `fklCircMatrix φ x C` pointwise. -/
theorem evalTemplateMat_fklTemplateMatrix {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R)
    {n : Nat} (x : Fin n → R) (C : ArithCirc F n) :
    evalTemplateMat φ x (fklTemplateMatrix C) = fklCircMatrix φ x C := by
  ext i j
  dsimp only [evalTemplateMat, fklTemplateMatrix, fklTemplateCloseLoop, fklCircMatrix,
    fklCloseLoop, fklOpenMat]
  split_ifs <;> simp [evalOptLabel, ABPLabel.eval]

/-- Topological rank function ordering vertices of `fklTemplateOpenMat C` strictly forward. -/
def fklRank {F : Type} {n : Nat} : (C : ArithCirc F n) → Fin (fklSize C) → Nat
  | .const _ => fun i => if i.val = 0 then 0 else if i.val = 2 then 1 else 2
  | .var _   => fun i => if i.val = 0 then 0 else if i.val = 2 then 1 else 2
  | .add a b => fun i =>
      let Na := fklSize a; let Nb := fklSize b
      have ha3 : 3 ≤ Na := (fklSize_bounds a).1
      have hb3 : 3 ≤ Nb := (fklSize_bounds b).1
      let ra1 := fklRank a ⟨1, by omega⟩
      let rb1 := fklRank b ⟨1, by omega⟩
      if i.val = 0 then 0
      else if i.val = 1 then max ra1 rb1
      else if h : i.val < Na then fklRank a ⟨i.val, h⟩
      else fklRank b ⟨i.val - Na + 2, by have := i.isLt; change i.val < Na + Nb - 2 at this; omega⟩
  | .mul a b => fun i =>
      let Na := fklSize a; let Nb := fklSize b
      have ha3 : 3 ≤ Na := (fklSize_bounds a).1
      have hb3 : 3 ≤ Nb := (fklSize_bounds b).1
      let ra1 := fklRank a ⟨1, by omega⟩
      let rb1 := fklRank b ⟨1, by omega⟩
      if i.val = 0 then 0
      else if i.val = 1 then ra1 + rb1
      else if i.val = 2 then ra1
      else if h : i.val ≤ Na then fklRank a ⟨i.val - 1, by omega⟩
      else ra1 + fklRank b ⟨i.val - Na + 1, by have := i.isLt; change i.val < Na + Nb - 1 at this; omega⟩

private theorem fklRank_zero {F : Type} {n : Nat} :
    ∀ (C : ArithCirc F n), fklRank C ⟨0, Nat.lt_of_lt_of_le (by omega) (fklSize_bounds C).1⟩ = 0
  | .const _ => rfl
  | .var _   => rfl
  | .add _ _ => rfl
  | .mul _ _ => rfl

private theorem fklAddProjA_eq_some {Na k : Nat} {u : Fin Na}
    (h : fklAddProjA Na k = some u) : ∃ hk : k < Na, u = ⟨k, hk⟩ := by
  dsimp only [fklAddProjA] at h
  by_cases hk : k < Na
  · simp only [hk, ↓reduceDIte] at h
    exact ⟨hk, (Option.some.inj h).symm⟩
  · simp only [hk, ↓reduceDIte] at h
    cases h

private theorem fklAddProjB_eq_some {Na Nb k : Nat} {hNb : 3 ≤ Nb} {v : Fin Nb}
    (h : fklAddProjB Na Nb hNb k = some v) :
    (k ≤ 1 ∧ v.val = k) ∨ (Na ≤ k ∧ k - Na + 2 < Nb ∧ v.val = k - Na + 2) := by
  dsimp only [fklAddProjB] at h
  split_ifs at h with h01 hlt
  · exact Or.inl ⟨h01, congrArg Fin.val (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hlt.1, hlt.2, congrArg Fin.val (Option.some.inj h).symm⟩

private theorem fklMulProjA_eq_some {Na k : Nat} {hNa : 3 ≤ Na} {u : Fin Na}
    (h : fklMulProjA Na hNa k = some u) :
    (k = 0 ∧ u.val = 0) ∨ (k = 2 ∧ u.val = 1) ∨ (3 ≤ k ∧ k ≤ Na ∧ u.val = k - 1) := by
  dsimp only [fklMulProjA] at h
  split_ifs at h with h0 h2 hrg
  · exact Or.inl ⟨h0, congrArg Fin.val (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h2, congrArg Fin.val (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr ⟨hrg.1, hrg.2, congrArg Fin.val (Option.some.inj h).symm⟩)

private theorem fklMulProjB_eq_some {Na Nb k : Nat} {hNb : 3 ≤ Nb} {v : Fin Nb}
    (h : fklMulProjB Na Nb hNb k = some v) :
    (k = 2 ∧ v.val = 0) ∨ (k = 1 ∧ v.val = 1) ∨
      (Na + 1 ≤ k ∧ k < Na + Nb - 1 ∧ v.val = k - Na + 1) := by
  dsimp only [fklMulProjB] at h
  split_ifs at h with h2 h1 hrg
  · exact Or.inl ⟨h2, congrArg Fin.val (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h1, congrArg Fin.val (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr ⟨hrg.1, hrg.2, congrArg Fin.val (Option.some.inj h).symm⟩)

private theorem fklRank_mul_of_projA {F : Type} {n : Nat} (a b : ArithCirc F n)
    (k : Fin (fklSize (.mul a b))) (u : Fin (fklSize a))
    (hp : fklMulProjA (fklSize a) (fklSize_bounds a).1 k.val = some u) :
    fklRank (.mul a b) k = fklRank a u := by
  have ha3 := (fklSize_bounds a).1
  dsimp only [fklRank]
  rcases fklMulProjA_eq_some hp with ⟨hk, hu⟩ | ⟨hk, hu⟩ | ⟨h3, hle, hu⟩
  · have hu0 : u = ⟨0, by omega⟩ := Fin.ext hu
    simp only [hk, ↓reduceIte, hu0]
    rw [fklRank_zero]
  · have hu1 : u = ⟨1, by omega⟩ := Fin.ext hu
    simp only [hk, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte, hu1]
  · have hu' : u = ⟨k.val - 1, by omega⟩ := Fin.ext hu
    simp only [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, show k.val ≠ 2 by omega,
      hle, ↓reduceIte, ↓reduceDIte, hu']

private theorem fklRank_mul_of_projB {F : Type} {n : Nat} (a b : ArithCirc F n)
    (k : Fin (fklSize (.mul a b))) (v : Fin (fklSize b))
    (hp : fklMulProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 k.val = some v) :
    fklRank (.mul a b) k = fklRank a ⟨1, by have := (fklSize_bounds a).1; omega⟩ + fklRank b v := by
  have ha3 := (fklSize_bounds a).1
  have hb3 := (fklSize_bounds b).1
  dsimp only [fklRank]
  rcases fklMulProjB_eq_some hp with ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hge, hlt, hv⟩
  · have hv0 : v = ⟨0, by omega⟩ := Fin.ext hv
    simp only [hk, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte, hv0,
      fklRank_zero, Nat.add_zero]
  · have hv1 : v = ⟨1, by omega⟩ := Fin.ext hv
    simp only [hk, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, hv1]
  · have hv' : v = ⟨k.val - fklSize a + 1, by omega⟩ := Fin.ext hv
    simp only [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, show k.val ≠ 2 by omega,
      show ¬ k.val ≤ fklSize a by omega, ↓reduceIte, ↓reduceDIte, hv']

private theorem fklTemplateOpenMat_add_cases {F : Type} [One F] {n : Nat}
    {a b : ArithCirc F n} {i j : Fin (fklSize (.add a b))}
    (h : (fklTemplateOpenMat (.add a b) i j).isSome = true) :
    (∃ ia ja, fklAddProjA (fklSize a) i.val = some ia ∧
      fklAddProjA (fklSize a) j.val = some ja ∧ (fklTemplateOpenMat a ia ja).isSome = true) ∨
    (∃ ib jb, fklAddProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 i.val = some ib ∧
      fklAddProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 j.val = some jb ∧
      (fklTemplateOpenMat b ib jb).isSome = true) := by
  dsimp only [fklTemplateOpenMat] at h
  cases hpa_i : fklAddProjA (fklSize a) i.val with
  | some ia =>
      cases hpa_j : fklAddProjA (fklSize a) j.val with
      | some ja =>
          rw [hpa_i, hpa_j] at h; exact Or.inl ⟨ia, ja, rfl, rfl, h⟩
      | none =>
          rw [hpa_i, hpa_j] at h
          cases hpb_i : fklAddProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 i.val with
          | none => simp [hpb_i] at h
          | some ib =>
              cases hpb_j : fklAddProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 j.val with
              | none => simp [hpb_i, hpb_j] at h
              | some jb => rw [hpb_i, hpb_j] at h; exact Or.inr ⟨ib, jb, rfl, rfl, h⟩
  | none =>
      rw [hpa_i] at h
      cases hpb_i : fklAddProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 i.val with
      | none => simp [hpb_i] at h
      | some ib =>
          cases hpb_j : fklAddProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 j.val with
          | none => simp [hpb_i, hpb_j] at h
          | some jb => rw [hpb_i, hpb_j] at h; exact Or.inr ⟨ib, jb, rfl, rfl, h⟩

private theorem fklTemplateOpenMat_mul_cases {F : Type} [One F] {n : Nat}
    {a b : ArithCirc F n} {i j : Fin (fklSize (.mul a b))}
    (h : (fklTemplateOpenMat (.mul a b) i j).isSome = true) :
    (∃ ia ja, fklMulProjA (fklSize a) (fklSize_bounds a).1 i.val = some ia ∧
      fklMulProjA (fklSize a) (fklSize_bounds a).1 j.val = some ja ∧
      ia ≠ ja ∧ (fklTemplateOpenMat a ia ja).isSome = true) ∨
    (∃ ib jb, fklMulProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 i.val = some ib ∧
      fklMulProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 j.val = some jb ∧
      (fklTemplateOpenMat b ib jb).isSome = true) := by
  dsimp only [fklTemplateOpenMat] at h
  cases hpa_i : fklMulProjA (fklSize a) (fklSize_bounds a).1 i.val with
  | some ia =>
      cases hpa_j : fklMulProjA (fklSize a) (fklSize_bounds a).1 j.val with
      | some ja =>
          rw [hpa_i, hpa_j] at h; dsimp only at h
          by_cases heq : ia = ja
          · simp [heq] at h
          · simp only [heq, ↓reduceIte] at h; exact Or.inl ⟨ia, ja, rfl, rfl, heq, h⟩
      | none =>
          rw [hpa_i, hpa_j] at h
          cases hpb_i : fklMulProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 i.val with
          | none => simp [hpb_i] at h
          | some ib =>
              cases hpb_j : fklMulProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 j.val with
              | none => simp [hpb_i, hpb_j] at h
              | some jb => rw [hpb_i, hpb_j] at h; exact Or.inr ⟨ib, jb, rfl, rfl, h⟩
  | none =>
      rw [hpa_i] at h
      cases hpb_i : fklMulProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 i.val with
      | none => simp [hpb_i] at h
      | some ib =>
          cases hpb_j : fklMulProjB (fklSize a) (fklSize b) (fklSize_bounds b).1 j.val with
          | none => simp [hpb_i, hpb_j] at h
          | some jb => rw [hpb_i, hpb_j] at h; exact Or.inr ⟨ib, jb, rfl, rfl, h⟩

private theorem fklTemplateOpenMat_leaf_props (i j : Fin 3)
    (h : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)) :
    j.val ≠ 0 ∧ i.val ≠ 1 ∧ ¬ (i.val ≤ 1 ∧ j.val ≤ 1) ∧ i ≠ j ∧
      (if i.val = 0 then 0 else if i.val = 2 then 1 else 2) <
        (if j.val = 0 then 0 else if j.val = 2 then 1 else 2) := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · refine ⟨by omega, by omega, by omega, fun h => by rw [h] at hi; omega, by simp [hi, hj]⟩
  · refine ⟨by omega, by omega, by omega, fun h => by rw [h] at hi; omega, by simp [hi, hj]⟩

private theorem fklTemplateOpenMat_props {F : Type} [One F] {n : Nat} :
    ∀ (C : ArithCirc F n) (i j : Fin (fklSize C)),
      (fklTemplateOpenMat C i j).isSome = true →
      j.val ≠ 0 ∧ i.val ≠ 1 ∧ ¬ (i.val ≤ 1 ∧ j.val ≤ 1) ∧ i ≠ j ∧ fklRank C i < fklRank C j
  | .const _, i, j, hij => by
      dsimp only [fklTemplateOpenMat] at hij
      split_ifs at hij with h1 h2
      · exact fklTemplateOpenMat_leaf_props i j (Or.inl h1)
      · exact fklTemplateOpenMat_leaf_props i j (Or.inr h2)
      · cases hij
  | .var _, i, j, hij => by
      dsimp only [fklTemplateOpenMat] at hij
      split_ifs at hij with h1 h2
      · exact fklTemplateOpenMat_leaf_props i j (Or.inl h1)
      · exact fklTemplateOpenMat_leaf_props i j (Or.inr h2)
      · cases hij
  | .add a b, i, j, hij => by
      have ha3 : 3 ≤ fklSize a := (fklSize_bounds a).1
      have hb3 : 3 ≤ fklSize b := (fklSize_bounds b).1
      rcases fklTemplateOpenMat_add_cases hij with ⟨ia, ja, hpa_i, hpa_j, hsub⟩ | ⟨ib, jb, hpb_i, hpb_j, hsub⟩
      · have iha := fklTemplateOpenMat_props a ia ja hsub
        obtain ⟨hiA, rfl⟩ := fklAddProjA_eq_some hpa_i
        obtain ⟨hjA, rfl⟩ := fklAddProjA_eq_some hpa_j
        have hj0 : j.val ≠ 0 := iha.1
        have hi1 : i.val ≠ 1 := iha.2.1
        have hnot01 : ¬ (i.val ≤ 1 ∧ j.val ≤ 1) := iha.2.2.1
        refine ⟨hj0, hi1, hnot01, fun h => iha.2.2.2.1 (by subst h; rfl), ?_⟩
        dsimp only [fklRank]
        by_cases hi0 : i.val = 0
        · have hj1 : j.val ≠ 1 := fun h => hnot01 ⟨by omega, by omega⟩
          simp only [hi0, ↓reduceIte, hj0, hj1, hjA, ↓reduceDIte]
          have hlt := iha.2.2.2.2
          rw [show (⟨i.val, hiA⟩ : Fin (fklSize a)) = ⟨0, by omega⟩ from Fin.ext hi0, fklRank_zero] at hlt
          exact hlt
        · by_cases hj1 : j.val = 1
          · simp only [hi0, hi1, hj1, hiA, ↓reduceIte, ↓reduceDIte]
            have hlt := iha.2.2.2.2
            rw [show (⟨j.val, hjA⟩ : Fin (fklSize a)) = ⟨1, by omega⟩ from Fin.ext hj1] at hlt
            exact lt_of_lt_of_le hlt (Nat.le_max_left _ _)
          · simp only [hi0, hi1, hj0, hj1, hiA, hjA, ↓reduceIte, ↓reduceDIte]
            exact iha.2.2.2.2
      · have ihb := fklTemplateOpenMat_props b ib jb hsub
        rcases fklAddProjB_eq_some hpb_i with ⟨hi01, hib_v⟩ | ⟨hi_ge, hi_b, hib_v⟩ <;>
        rcases fklAddProjB_eq_some hpb_j with ⟨hj01, hjb_v⟩ | ⟨hj_ge, hj_b, hjb_v⟩
        · exact absurd ⟨by omega, by omega⟩ ihb.2.2.1
        · have hi0 : i.val = 0 := by
            by_cases h1 : i.val = 1
            · exact absurd (hib_v.trans h1) ihb.2.1
            · omega
          refine ⟨by omega, by omega, fun h => by omega, fun h => by subst h; omega, ?_⟩
          dsimp only [fklRank]
          simp only [hi0, ↓reduceIte, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega,
            show ¬ j.val < fklSize a by omega, ↓reduceDIte]
          have hlt := ihb.2.2.2.2
          rw [show ib = ⟨0, by omega⟩ from Fin.ext (hib_v.trans hi0),
            show jb = ⟨j.val - fklSize a + 2, hj_b⟩ from Fin.ext hjb_v, fklRank_zero] at hlt
          exact hlt
        · have hj1 : j.val = 1 := by
            by_cases h0 : j.val = 0
            · exact absurd (hjb_v.trans h0) ihb.1
            · omega
          refine ⟨by omega, by omega, fun h => by omega, fun h => by subst h; omega, ?_⟩
          dsimp only [fklRank]
          simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
            show ¬ i.val < fklSize a by omega, hj1, show (1 : Nat) ≠ 0 by omega,
            ↓reduceIte, ↓reduceDIte]
          have hlt := ihb.2.2.2.2
          rw [show ib = ⟨i.val - fklSize a + 2, hi_b⟩ from Fin.ext hib_v,
            show jb = ⟨1, by omega⟩ from Fin.ext (hjb_v.trans hj1)] at hlt
          exact lt_of_lt_of_le hlt (Nat.le_max_right _ _)
        · refine ⟨by omega, by omega, fun h => by omega,
            fun h => ihb.2.2.2.1 (by subst h; exact Fin.ext (hib_v.trans hjb_v.symm)), ?_⟩
          dsimp only [fklRank]
          simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
            show ¬ i.val < fklSize a by omega, show j.val ≠ 0 by omega,
            show j.val ≠ 1 by omega, show ¬ j.val < fklSize a by omega, ↓reduceIte, ↓reduceDIte]
          have hlt := ihb.2.2.2.2
          rw [show ib = ⟨i.val - fklSize a + 2, hi_b⟩ from Fin.ext hib_v,
            show jb = ⟨j.val - fklSize a + 2, hj_b⟩ from Fin.ext hjb_v] at hlt
          exact hlt
  | .mul a b, i, j, hij => by
      have ha3 : 3 ≤ fklSize a := (fklSize_bounds a).1
      have hb3 : 3 ≤ fklSize b := (fklSize_bounds b).1
      rcases fklTemplateOpenMat_mul_cases hij with ⟨ia, ja, hpa_i, hpa_j, _, hsub⟩ | ⟨ib, jb, hpb_i, hpb_j, hsub⟩
      · have iha := fklTemplateOpenMat_props a ia ja hsub
        have hi_mem : i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ fklSize a) := by
          rcases fklMulProjA_eq_some hpa_i with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h3, hle, _⟩
          · exact Or.inl h0
          · exact absurd h1 iha.2.1
          · exact Or.inr ⟨h3, hle⟩
        have hj_mem : j.val = 2 ∨ (3 ≤ j.val ∧ j.val ≤ fklSize a) := by
          rcases fklMulProjA_eq_some hpa_j with ⟨_, h0⟩ | ⟨h2, _⟩ | ⟨h3, hle, _⟩
          · exact absurd h0 iha.1
          · exact Or.inl h2
          · exact Or.inr ⟨h3, hle⟩
        refine ⟨by rcases hj_mem with h | h <;> omega, by rcases hi_mem with h | h <;> omega,
          by rcases hi_mem with h | h <;> rcases hj_mem with h' | h' <;> omega,
          fun h => by apply iha.2.2.2.1; rw [h] at hpa_i; rw [hpa_i] at hpa_j; exact Option.some.inj hpa_j, ?_⟩
        rw [fklRank_mul_of_projA a b i ia hpa_i, fklRank_mul_of_projA a b j ja hpa_j]
        exact iha.2.2.2.2
      · have ihb := fklTemplateOpenMat_props b ib jb hsub
        have hi_mem : i.val = 2 ∨ (fklSize a + 1 ≤ i.val ∧ i.val < fklSize a + fklSize b - 1) := by
          rcases fklMulProjB_eq_some hpb_i with ⟨h2, _⟩ | ⟨_, h1⟩ | ⟨hge, hlt, _⟩
          · exact Or.inl h2
          · exact absurd h1 ihb.2.1
          · exact Or.inr ⟨hge, hlt⟩
        have hj_mem : j.val = 1 ∨ (fklSize a + 1 ≤ j.val ∧ j.val < fklSize a + fklSize b - 1) := by
          rcases fklMulProjB_eq_some hpb_j with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨hge, hlt, _⟩
          · exact absurd h0 ihb.1
          · exact Or.inl h1
          · exact Or.inr ⟨hge, hlt⟩
        refine ⟨by rcases hj_mem with h | h <;> omega,
          by rcases hi_mem with h | h <;> omega,
          by rcases hi_mem with h | h <;> rcases hj_mem with h' | h' <;> omega,
          fun h => by apply ihb.2.2.2.1; rw [h] at hpb_i; rw [hpb_i] at hpb_j; exact Option.some.inj hpb_j, ?_⟩
        rw [fklRank_mul_of_projB a b i ib hpb_i, fklRank_mul_of_projB a b j jb hpb_j]
        exact Nat.add_lt_add_left ihb.2.2.2.2 _

/-- Any permutation `σ` preserving a subset `S ⊆ Fin N` along strictly `r`-increasing edges
must fix every element of `S`. -/
private theorem perm_fixes_invariant_subset {N : Nat} (σ : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    (r : Fin N → Nat) (hclosed : ∀ u ∈ S, σ u ∈ S)
    (hinc : ∀ u ∈ S, σ u ≠ u → r u < r (σ u)) :
    ∀ u ∈ S, σ u = u := by
  classical
  let moved := S.filter fun u => σ u ≠ u
  by_cases hne : moved.Nonempty
  · obtain ⟨w, hw_mem, hw_min⟩ := moved.exists_min_image r hne
    have hwS : w ∈ S := (Finset.mem_filter.mp hw_mem).1
    have hw_ne : σ w ≠ w := (Finset.mem_filter.mp hw_mem).2
    have himg : S.image σ = S := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun u hu => hclosed u hu)
      (by rw [Finset.card_image_of_injective S σ.injective])
    obtain ⟨u, huS, huw⟩ := Finset.mem_image.mp (himg.symm ▸ hwS)
    have hu_ne : σ u ≠ u := by
      intro heq
      have hwu : u = w := heq.symm.trans huw
      rw [← hwu] at hw_ne
      exact hw_ne heq
    have hu_mem : u ∈ moved := Finset.mem_filter.mpr ⟨huS, hu_ne⟩
    have hmin_le : r w ≤ r u := hw_min u hu_mem
    have hlt := hinc u huS hu_ne
    rw [huw] at hlt
    omega
  · intro u huS
    by_contra hne_u
    exact hne ⟨u, Finset.mem_filter.mpr ⟨huS, hne_u⟩⟩

private theorem perm_fixes_invariant_compl {N : Nat} (σ : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    (hclosed : ∀ u, u ∉ S → σ u ∉ S) : ∀ u ∈ S, σ u ∈ S := by
  let T : Finset (Fin N) := Finset.univ \ S
  have himg : T.image σ = T := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun x hx => by
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact hclosed x hx)
    (by rw [Finset.card_image_of_injective T σ.injective])
  intro u huS
  by_contra hu_nin
  have hmem : σ u ∈ T := by
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hu_nin
  obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp (himg.symm ▸ hmem)
  have heq : v = u := σ.injective hvu
  subst heq
  exact (Finset.mem_sdiff.mp hv).2 huS

private theorem fklCloseLoop_prod_eq_zero_of_row1 {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (C : ArithCirc F n) (σ : Equiv.Perm (Fin (fklSize C)))
    (h1 : σ ⟨1, Nat.lt_of_lt_of_le (by omega) (fklSize_bounds C).1⟩ ≠
      ⟨0, Nat.lt_of_lt_of_le (by omega) (fklSize_bounds C).1⟩) :
    ∏ i : Fin (fklSize C), fklCircMatrix φ x C i (σ i) = 0 := by
  have h3 := (fklSize_bounds C).1
  let v1 : Fin (fklSize C) := ⟨1, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_univ v1) ?_
  dsimp only [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat, evalOptLabel]
  have hne0 : (σ v1).val ≠ 0 := fun h => h1 (Fin.ext h)
  have hnot : ¬ (v1.val = 1 ∧ (σ v1).val = 0) := fun h => hne0 h.2
  simp only [hnot, ↓reduceIte]
  split_ifs with heq h2
  · exfalso; dsimp only [v1] at h2; omega
  · rfl
  · cases hop : fklTemplateOpenMat C v1 (σ v1) with
    | none => rfl
    | some _ =>
        exfalso
        have hp := (fklTemplateOpenMat_props C v1 (σ v1) (by rw [hop]; rfl)).2.1
        exact hp rfl

private theorem fklCloseLoop_entry_nonzero {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (C : ArithCirc F n)
    (i j : Fin (fklSize C)) (h : fklCircMatrix φ x C i j ≠ 0) :
    (i.val = 1 ∧ j.val = 0) ∨ (i = j ∧ 2 ≤ i.val) ∨
      (fklTemplateOpenMat C i j).isSome = true := by
  dsimp only [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat, evalOptLabel] at h
  split_ifs at h with h10 hij h2
  · exact Or.inl h10
  · exact Or.inr (Or.inl ⟨Fin.ext hij, h2⟩)
  · simp at h
  · right; right
    cases hop : fklTemplateOpenMat C i j with
    | none => rw [hop] at h; exact absurd rfl h
    | some _ => rfl

private theorem fklCloseLoop_eval_addA {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (a b : ArithCirc F n)
    (u v : Fin (fklSize a)) :
    fklCircMatrix φ x (.add a b) (fklAddToFullA (fklSize a) (fklSize b) (fklSize_bounds b).1 u)
        (fklAddToFullA (fklSize a) (fklSize b) (fklSize_bounds b).1 v) =
      fklCircMatrix φ x a u v := by
  have hb3 := (fklSize_bounds b).1
  let fu : Fin (fklSize (.add a b)) := fklAddToFullA (fklSize a) (fklSize b) hb3 u
  let fv : Fin (fklSize (.add a b)) := fklAddToFullA (fklSize a) (fklSize b) hb3 v
  have hfuv : fu.val = u.val ∧ fv.val = v.val := ⟨rfl, rfl⟩
  dsimp only [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat]
  change (if fu.val = 1 ∧ fv.val = 0 then (1 : R)
    else if fu.val = fv.val then (if 2 ≤ fu.val then 1 else 0)
    else evalOptLabel φ x (fklTemplateOpenMat (.add a b) fu fv)) = _
  simp only [hfuv.1, hfuv.2]
  split_ifs with h10 hij h2
  · rfl
  · rfl
  · rfl
  · congr 1
    dsimp only [fklTemplateOpenMat]
    rw [fklAddProjA_toFullA (fklSize a) (fklSize b) hb3 u,
      fklAddProjA_toFullA (fklSize a) (fklSize b) hb3 v]

private theorem fklCloseLoop_eval_addB {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (a b : ArithCirc F n)
    (u v : Fin (fklSize b)) :
    fklCircMatrix φ x (.add a b)
        (fklAddToFullB (fklSize a) (fklSize b) (fklSize_bounds a).1 (fklSize_bounds b).1 u)
        (fklAddToFullB (fklSize a) (fklSize b) (fklSize_bounds a).1 (fklSize_bounds b).1 v) =
      fklCircMatrix φ x b u v := by
  have ha3 := (fklSize_bounds a).1
  have hb3 := (fklSize_bounds b).1
  let fu : Fin (fklSize (.add a b)) := fklAddToFullB (fklSize a) (fklSize b) ha3 hb3 u
  let fv : Fin (fklSize (.add a b)) := fklAddToFullB (fklSize a) (fklSize b) ha3 hb3 v
  have hfu1 : fu.val = 1 ↔ u.val = 1 := by
    dsimp only [fu, fklAddToFullB]; (by_cases hu : u.val ≤ 1 <;> simp [hu]); omega
  have hfv0 : fv.val = 0 ↔ v.val = 0 := by
    dsimp only [fv, fklAddToFullB]; (by_cases hv : v.val ≤ 1 <;> simp [hv]); omega
  have hfuv : fu.val = fv.val ↔ u.val = v.val := by
    have hinj := fklAddToFullB_inj (fklSize a) (fklSize b) ha3 hb3
    exact ⟨fun h => congrArg Fin.val (hinj (Fin.ext h)),
      fun h => congrArg (Fin.val : Fin (fklSize a + fklSize b - 2) → Nat)
        (congrArg (fklAddToFullB (fklSize a) (fklSize b) ha3 hb3) (Fin.ext h))⟩
  have hfu2 : 2 ≤ fu.val ↔ 2 ≤ u.val := by
    dsimp only [fu, fklAddToFullB]; (by_cases hu : u.val ≤ 1 <;> simp [hu]); omega
  dsimp only [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat]
  change (if fu.val = 1 ∧ fv.val = 0 then (1 : R)
    else if fu.val = fv.val then (if 2 ≤ fu.val then 1 else 0)
    else evalOptLabel φ x (fklTemplateOpenMat (.add a b) fu fv)) = _
  simp only [hfu1, hfv0, hfuv, hfu2]
  split_ifs with h10 hij h2
  · rfl
  · rfl
  · rfl
  · dsimp only [fklTemplateOpenMat]
    rw [fklAddProjB_toFullB (fklSize a) (fklSize b) ha3 hb3 u,
      fklAddProjB_toFullB (fklSize a) (fklSize b) ha3 hb3 v]
    cases hpa_u : fklAddProjA (fklSize a) fu.val with
    | none => rfl
    | some ia =>
        cases hpa_v : fklAddProjA (fklSize a) fv.val with
        | none => rfl
        | some ja =>
            have hu01 : u.val ≤ 1 := by
              obtain ⟨hlt, _⟩ := fklAddProjA_eq_some hpa_u
              change (fklAddToFullB (fklSize a) (fklSize b) ha3 hb3 u).val < fklSize a at hlt
              dsimp only [fklAddToFullB] at hlt
              by_cases hu : u.val ≤ 1
              · exact hu
              · simp only [hu, ↓reduceDIte] at hlt; omega
            have hv01 : v.val ≤ 1 := by
              obtain ⟨hlt, _⟩ := fklAddProjA_eq_some hpa_v
              change (fklAddToFullB (fklSize a) (fklSize b) ha3 hb3 v).val < fklSize a at hlt
              dsimp only [fklAddToFullB] at hlt
              by_cases hv : v.val ≤ 1
              · exact hv
              · simp only [hv, ↓reduceDIte] at hlt; omega
            have hza : fklTemplateOpenMat a ia ja = none := by
              cases hop : fklTemplateOpenMat a ia ja with
              | none => rfl
              | some _ =>
                  exfalso
                  have hp := (fklTemplateOpenMat_props a ia ja (by rw [hop]; rfl)).2.2.1
                  obtain ⟨_, hia⟩ := fklAddProjA_eq_some hpa_u
                  obtain ⟨_, hja⟩ := fklAddProjA_eq_some hpa_v
                  have hia_val : ia.val = (fklAddToFullB (fklSize a) (fklSize b) ha3 hb3 u).val :=
                    congrArg Fin.val hia
                  have hja_val : ja.val = (fklAddToFullB (fklSize a) (fklSize b) ha3 hb3 v).val :=
                    congrArg Fin.val hja
                  dsimp only [fklAddToFullB] at hia_val hja_val
                  simp only [hu01, hv01, ↓reduceDIte] at hia_val hja_val
                  exact hp ⟨by omega, by omega⟩
            have hzb : fklTemplateOpenMat b u v = none := by
              cases hop : fklTemplateOpenMat b u v with
              | none => rfl
              | some _ =>
                  exfalso
                  exact (fklTemplateOpenMat_props b u v (by rw [hop]; rfl)).2.2.1 ⟨hu01, hv01⟩
            dsimp only
            rw [hza, hzb]

private theorem fklCloseLoop_eval_mulA {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (a b : ArithCirc F n)
    (u v : Fin (fklSize a)) (hu1 : u.val ≠ 1) :
    fklCircMatrix φ x (.mul a b)
        (fklMulToFullA (fklSize a) (fklSize b) (fklSize_bounds a).1 (fklSize_bounds b).1 u)
        (fklMulToFullA (fklSize a) (fklSize b) (fklSize_bounds a).1 (fklSize_bounds b).1 v) =
      fklCircMatrix φ x a u v := by
  have ha3 := (fklSize_bounds a).1
  have hb3 := (fklSize_bounds b).1
  let fu : Fin (fklSize (.mul a b)) := fklMulToFullA (fklSize a) (fklSize b) ha3 hb3 u
  let fv : Fin (fklSize (.mul a b)) := fklMulToFullA (fklSize a) (fklSize b) ha3 hb3 v
  have hfu1 : fu.val ≠ 1 := by
    dsimp only [fu, fklMulToFullA]
    by_cases hu0 : u.val = 0
    · simp [hu0]
    · simp [hu0, hu1]
  have hfuv : fu.val = fv.val ↔ u.val = v.val := by
    have hinj := fklMulToFullA_inj (fklSize a) (fklSize b) ha3 hb3
    exact ⟨fun h => congrArg Fin.val (hinj (Fin.ext h)),
      fun h => congrArg (Fin.val : Fin (fklSize a + fklSize b - 1) → Nat)
        (congrArg (fklMulToFullA (fklSize a) (fklSize b) ha3 hb3) (Fin.ext h))⟩
  have hfu2 : 2 ≤ fu.val ↔ 2 ≤ u.val := by
    dsimp only [fu, fklMulToFullA]
    by_cases hu0 : u.val = 0
    · simp [hu0]
    · simp [hu0, hu1]; omega
  dsimp only [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat]
  change (if fu.val = 1 ∧ fv.val = 0 then (1 : R)
    else if fu.val = fv.val then (if 2 ≤ fu.val then 1 else 0)
    else evalOptLabel φ x (fklTemplateOpenMat (.mul a b) fu fv)) = _
  simp only [show ¬ (fu.val = 1 ∧ fv.val = 0) from fun h => hfu1 h.1,
    show ¬ (u.val = 1 ∧ v.val = 0) from fun h => hu1 h.1, ↓reduceIte, hfuv, hfu2]
  by_cases hij : u.val = v.val
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    congr 1
    dsimp only [fklTemplateOpenMat]
    rw [fklMulProjA_toFullA (fklSize a) (fklSize b) ha3 hb3 u,
      fklMulProjA_toFullA (fklSize a) (fklSize b) ha3 hb3 v]
    simp only [show ¬ u = v from fun h => hij (congrArg Fin.val h), ↓reduceIte]

private theorem fklCloseLoop_eval_mulB {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (a b : ArithCirc F n)
    (u v : Fin (fklSize b)) (hu1 : u.val ≠ 1) (huv0 : ¬ (u.val = 0 ∧ v.val = 0)) :
    fklCircMatrix φ x (.mul a b)
        (fklMulToFullB (fklSize a) (fklSize b) (fklSize_bounds a).1 (fklSize_bounds b).1 u)
        (fklMulToFullB (fklSize a) (fklSize b) (fklSize_bounds a).1 (fklSize_bounds b).1 v) =
      fklCircMatrix φ x b u v := by
  have ha3 := (fklSize_bounds a).1
  have hb3 := (fklSize_bounds b).1
  let fu : Fin (fklSize (.mul a b)) := fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 u
  let fv : Fin (fklSize (.mul a b)) := fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 v
  have hfu1 : fu.val ≠ 1 := by
    dsimp only [fu, fklMulToFullB]
    (by_cases hu0 : u.val = 0 <;> simp [hu0, hu1]); omega
  have hfuv : fu.val = fv.val ↔ u.val = v.val := by
    have hinj := fklMulToFullB_inj (fklSize a) (fklSize b) ha3 hb3
    exact ⟨fun h => congrArg Fin.val (hinj (Fin.ext h)),
      fun h => congrArg (Fin.val : Fin (fklSize a + fklSize b - 1) → Nat)
        (congrArg (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3) (Fin.ext h))⟩
  have hfu2 : u.val = v.val → (2 ≤ fu.val ↔ 2 ≤ u.val) := by
    intro heq
    have hu0 : u.val ≠ 0 := fun h0 => huv0 ⟨h0, heq.symm.trans h0⟩
    dsimp only [fu, fklMulToFullB]
    simp only [hu0, hu1, ↓reduceIte]
    omega
  dsimp only [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat]
  change (if fu.val = 1 ∧ fv.val = 0 then (1 : R)
    else if fu.val = fv.val then (if 2 ≤ fu.val then 1 else 0)
    else evalOptLabel φ x (fklTemplateOpenMat (.mul a b) fu fv)) = _
  simp only [show ¬ (fu.val = 1 ∧ fv.val = 0) from fun h => hfu1 h.1,
    show ¬ (u.val = 1 ∧ v.val = 0) from fun h => hu1 h.1, ↓reduceIte, hfuv]
  by_cases hij : u.val = v.val
  · simp [hij, hfu2 hij]
  · simp only [hij, ↓reduceIte]
    congr 1
    dsimp only [fklTemplateOpenMat]
    rw [fklMulProjB_toFullB (fklSize a) (fklSize b) ha3 hb3 u,
      fklMulProjB_toFullB (fklSize a) (fklSize b) ha3 hb3 v]
    cases hpa_u : fklMulProjA (fklSize a) ha3 fu.val with
    | none => rfl
    | some ia =>
        cases hpa_v : fklMulProjA (fklSize a) ha3 fv.val with
        | none => rfl
        | some ja =>
            have hfu_eq : fu.val = 2 := by
              rcases fklMulProjA_eq_some hpa_u with ⟨h0, _⟩ | ⟨h2, _⟩ | ⟨h3, hle, _⟩
              · change (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 u).val = 0 at h0
                dsimp only [fklMulToFullB] at h0
                (by_cases hu0 : u.val = 0 <;> simp [hu0, hu1] at h0); omega
              · exact h2
              · change 3 ≤ (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 u).val at h3
                change (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 u).val ≤ fklSize a at hle
                dsimp only [fklMulToFullB] at h3 hle
                (by_cases hu0 : u.val = 0 <;> simp [hu0, hu1] at h3 hle); omega
            have hfv_eq : fv.val = 2 := by
              rcases fklMulProjA_eq_some hpa_v with ⟨h0, _⟩ | ⟨h2, _⟩ | ⟨h3, hle, _⟩
              · change (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 v).val = 0 at h0
                dsimp only [fklMulToFullB] at h0
                by_cases hv0 : v.val = 0
                · simp [hv0] at h0
                · by_cases hv1' : v.val = 1
                  · simp [hv1'] at h0
                  · simp [hv0, hv1'] at h0; omega
              · exact h2
              · change 3 ≤ (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 v).val at h3
                change (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3 v).val ≤ fklSize a at hle
                dsimp only [fklMulToFullB] at h3 hle
                by_cases hv0 : v.val = 0
                · simp [hv0] at h3 hle
                · by_cases hv1' : v.val = 1
                  · simp [hv1'] at h3 hle
                  · simp [hv0, hv1'] at h3 hle; omega
            exfalso; exact hij (hfuv.mp (hfu_eq.trans hfv_eq.symm))

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem fklCloseLoop_mul_prod_eq_zero_of_row1 {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (a b : ArithCirc F n)
    (σ : Equiv.Perm (Fin (fklSize a + fklSize b - 1)))
    (h1 : σ ⟨1, by have := (fklSize_bounds a).1; have := (fklSize_bounds b).1; omega⟩ ≠
      ⟨0, by have := (fklSize_bounds a).1; have := (fklSize_bounds b).1; omega⟩) :
    ∏ i : Fin (fklSize a + fklSize b - 1), fklCircMatrix φ x (.mul a b) i (σ i) = 0 :=
  fklCloseLoop_prod_eq_zero_of_row1 φ x (.mul a b) σ h1

private theorem fklCirc_leaf_perm_eq {R : Type} [CommRing R] (M : Fin 3 → Fin 3 → R)
    (hm10 : M 1 0 = 1) (hm1_zero : ∀ j : Fin 3, j ≠ 0 → M 1 j = 0)
    (hm21 : M 2 1 = 1) (hm0_zero : ∀ j : Fin 3, j ≠ 2 → M 0 j = 0) :
    permMat 3 M = M 0 2 := by
  rw [permMat_eq_sum_perm]
  let p : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  have hsub : ∀ σ : Equiv.Perm (Fin 3), σ ≠ p → ∏ i : Fin 3, M i (σ i) = 0 := by
    intro σ hne; by_contra hnz
    have h1_ne : M 1 (σ 1) ≠ 0 := fun hz => hnz (Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) hz)
    have hrow1 : σ 1 = 0 := by by_contra h1; exact h1_ne (hm1_zero (σ 1) h1)
    have h0_ne : M 0 (σ 0) ≠ 0 := fun hz => hnz (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) hz)
    have h0 : σ 0 = 2 := by by_contra hne2; exact h0_ne (hm0_zero (σ 0) hne2)
    have h2 : σ 2 = 1 := by
      rcases fin3_cases (σ 2) with h | h | h
      · exact absurd (σ.injective (h.trans hrow1.symm)) (by decide)
      · exact h
      · exact absurd (σ.injective (h.trans h0.symm)) (by decide)
    apply hne; ext i; fin_cases i <;> simp [p, h0, hrow1, h2]
  rw [Finset.sum_eq_single p (fun σ _ h => hsub σ h) (fun hp => absurd (Finset.mem_univ p) hp)]
  have hp0 : p 0 = 2 := by decide
  have hp1 : p 1 = 0 := by decide
  have hp2 : p 2 = 1 := by decide
  rw [Fin.prod_univ_three, hp0, hp1, hp2, hm10, hm21, mul_one, mul_one]

private abbrev FklRow1Perm (N : Nat) (hN : 3 ≤ N) :=
  {σ : Equiv.Perm (Fin N) // σ ⟨1, by omega⟩ = ⟨0, by omega⟩}

private theorem fklRow1_ne1 {N : Nat} {hN : 3 ≤ N} (p : FklRow1Perm N hN)
    {u : Fin N} (hu : u.val ≠ 1) : (p.1 u).val ≠ 0 := fun h0 =>
  hu (congrArg Fin.val (p.1.injective ((Fin.ext h0).trans p.2.symm)))

private theorem fklRow1_symm_ne0 {N : Nat} {hN : 3 ≤ N} (p : FklRow1Perm N hN)
    {u : Fin N} (hu : u.val ≠ 0) : (p.1.symm u).val ≠ 1 := fun h1 =>
  hu (congrArg Fin.val ((p.1.apply_symm_apply u).symm.trans
    ((congrArg p.1 (Fin.ext h1)).trans p.2)))

private def fklMulFromA (Na : Nat) (hNa : 3 ≤ Na) {N : Nat} (i : Fin N) : Fin Na :=
  (fklMulProjA Na hNa i.val).getD ⟨0, by omega⟩

private def fklMulFromB (Na Nb : Nat) (hNb : 3 ≤ Nb) {N : Nat} (i : Fin N) : Fin Nb :=
  (fklMulProjB Na Nb hNb i.val).getD ⟨0, by omega⟩

private theorem fklMulFromA_toFullA (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb) (u : Fin Na) :
    fklMulFromA Na ha3 (fklMulToFullA Na Nb ha3 hb3 u) = u := by
  dsimp only [fklMulFromA]; rw [fklMulProjA_toFullA]; rfl

private theorem fklMulFromB_toFullB (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb) (v : Fin Nb) :
    fklMulFromB Na Nb hb3 (fklMulToFullB Na Nb ha3 hb3 v) = v := by
  dsimp only [fklMulFromB]; rw [fklMulProjB_toFullB]; rfl

private theorem fklMulToFullA_fromA (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (i : Fin (Na + Nb - 1)) (hi : i.val = 0 ∨ i.val = 2 ∨ (3 ≤ i.val ∧ i.val ≤ Na)) :
    fklMulToFullA Na Nb ha3 hb3 (fklMulFromA Na ha3 i) = i := by
  ext; dsimp only [fklMulFromA, fklMulProjA, fklMulToFullA]
  rcases hi with h | h | h
  · simp [h]
  · simp [h]
  · simp [show i.val ≠ 0 by omega, show i.val ≠ 2 by omega, h,
      show i.val - 1 ≠ 0 by omega, show i.val - 1 ≠ 1 by omega]; omega

private theorem fklMulToFullB_fromB (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (i : Fin (Na + Nb - 1)) (hi : i.val = 1 ∨ i.val = 2 ∨ Na + 1 ≤ i.val) :
    fklMulToFullB Na Nb ha3 hb3 (fklMulFromB Na Nb hb3 i) = i := by
  have hlt := i.isLt
  rcases hi with h | h | h
  · ext; dsimp only [fklMulFromB, fklMulProjB, fklMulToFullB]; simp [h]
  · ext; dsimp only [fklMulFromB, fklMulProjB, fklMulToFullB]; simp [h]
  · have hrg : Na + 1 ≤ i.val ∧ i.val < Na + Nb - 1 := ⟨h, hlt⟩
    have hfb : fklMulFromB Na Nb hb3 i = ⟨i.val - Na + 1, by omega⟩ := by
      dsimp only [fklMulFromB, fklMulProjB]
      split_ifs with h1 h2
      · exact absurd h1 (by omega)
      · exact absurd h2 (by omega)
      · rfl
    rw [hfb]; ext; dsimp only [fklMulToFullB]
    simp only [show i.val - Na + 1 ≠ 0 by omega, show i.val - Na + 1 ≠ 1 by omega, ↓reduceIte,
      Fin.val_mk]; omega

private theorem fklMulFromA_ne1_of_dom (Na : Nat) (ha3 : 3 ≤ Na) {N : Nat} (i : Fin N)
    (hi : i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ Na)) :
    (fklMulFromA Na ha3 i).val ≠ 1 := by
  dsimp only [fklMulFromA, fklMulProjA]
  rcases hi with h | h
  · simp [h]
  · simp [show i.val ≠ 0 by omega, show i.val ≠ 2 by omega, h]

private theorem fklMulFromA_ne0_of_cod (Na : Nat) (ha3 : 3 ≤ Na) {N : Nat} (i : Fin N)
    (hi : i.val = 2 ∨ (3 ≤ i.val ∧ i.val ≤ Na)) :
    (fklMulFromA Na ha3 i).val ≠ 0 := by
  dsimp only [fklMulFromA, fklMulProjA]
  rcases hi with h | h
  · simp [h]
  · simp [show i.val ≠ 0 by omega, show i.val ≠ 2 by omega, h]
    omega

private theorem fklMulFromB_ne1_of_dom (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (i : Fin (Na + Nb - 1)) (hi : i.val = 2 ∨ Na + 1 ≤ i.val) :
    (fklMulFromB Na Nb hb3 i).val ≠ 1 := by
  dsimp only [fklMulFromB, fklMulProjB]; have hlt := i.isLt
  rcases hi with h | h
  · simp [h]
  · simp [show i.val ≠ 2 by omega, show i.val ≠ 1 by omega,
      show Na + 1 ≤ i.val ∧ i.val < Na + Nb - 1 from ⟨h, hlt⟩]
    omega

private theorem fklMulFromB_ne0_of_cod (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (i : Fin (Na + Nb - 1)) (hi : i.val = 1 ∨ Na + 1 ≤ i.val) :
    (fklMulFromB Na Nb hb3 i).val ≠ 0 := by
  dsimp only [fklMulFromB, fklMulProjB]; have hlt := i.isLt
  rcases hi with h | h
  · simp [h]
  · simp [show i.val ≠ 2 by omega, show i.val ≠ 1 by omega,
      show Na + 1 ≤ i.val ∧ i.val < Na + Nb - 1 from ⟨h, hlt⟩]

private theorem fklMulToFullA_mem_dom (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (u : Fin Na) (hu1 : u.val ≠ 1) :
    let y := fklMulToFullA Na Nb ha3 hb3 u
    y.val = 0 ∨ (3 ≤ y.val ∧ y.val ≤ Na) := by
  dsimp only [fklMulToFullA]; have hlt := u.isLt
  by_cases hu0 : u.val = 0
  · left; simp [hu0]
  · right; simp [hu0, hu1]; omega

private theorem fklMulToFullA_mem_cod (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (u : Fin Na) (hu0 : u.val ≠ 0) :
    let y := fklMulToFullA Na Nb ha3 hb3 u
    y.val = 2 ∨ (3 ≤ y.val ∧ y.val ≤ Na) := by
  dsimp only [fklMulToFullA]; have hlt := u.isLt
  by_cases hu1 : u.val = 1
  · left; simp [hu1]
  · right; simp [hu0, hu1]; omega

private theorem fklMulToFullB_mem_dom (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (v : Fin Nb) (hv1 : v.val ≠ 1) :
    let y := fklMulToFullB Na Nb ha3 hb3 v
    y.val = 2 ∨ Na + 1 ≤ y.val := by
  dsimp only [fklMulToFullB]; have hlt := v.isLt
  by_cases hv0 : v.val = 0
  · left; simp [hv0]
  · right; simp [hv0, hv1]; omega

private theorem fklMulToFullB_mem_cod (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (v : Fin Nb) (hv0 : v.val ≠ 0) :
    let y := fklMulToFullB Na Nb ha3 hb3 v
    y.val = 1 ∨ Na + 1 ≤ y.val := by
  dsimp only [fklMulToFullB]; have hlt := v.isLt
  by_cases hv1 : v.val = 1
  · left; simp [hv1]
  · right; simp [hv0, hv1]; omega

private def fklMulLiftToFn (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σa : Equiv.Perm (Fin Na)) (σb : Equiv.Perm (Fin Nb)) :
    Fin (Na + Nb - 1) → Fin (Na + Nb - 1) := fun i =>
  if i.val = 1 then ⟨0, by omega⟩
  else if i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ Na) then
    fklMulToFullA Na Nb ha3 hb3 (σa (fklMulFromA Na ha3 i))
  else
    fklMulToFullB Na Nb ha3 hb3 (σb (fklMulFromB Na Nb hb3 i))

private def fklMulLiftInvFn (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σa : Equiv.Perm (Fin Na)) (σb : Equiv.Perm (Fin Nb)) :
    Fin (Na + Nb - 1) → Fin (Na + Nb - 1) := fun j =>
  if j.val = 0 then ⟨1, by omega⟩
  else if j.val = 2 ∨ (3 ≤ j.val ∧ j.val ≤ Na) then
    fklMulToFullA Na Nb ha3 hb3 (σa.symm (fklMulFromA Na ha3 j))
  else
    fklMulToFullB Na Nb ha3 hb3 (σb.symm (fklMulFromB Na Nb hb3 j))

private theorem fklMulLiftToFn_A (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σa : Equiv.Perm (Fin Na)) (σb : Equiv.Perm (Fin Nb)) (u : Fin Na) (hu1 : u.val ≠ 1) :
    fklMulLiftToFn Na Nb ha3 hb3 σa σb (fklMulToFullA Na Nb ha3 hb3 u) =
      fklMulToFullA Na Nb ha3 hb3 (σa u) := by
  have hm := fklMulToFullA_mem_dom Na Nb ha3 hb3 u hu1
  dsimp only [fklMulLiftToFn]
  simp only [show (fklMulToFullA Na Nb ha3 hb3 u).val ≠ 1 by omega, hm, ↓reduceIte,
    fklMulFromA_toFullA]

private theorem fklMulLiftToFn_B (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σa : Equiv.Perm (Fin Na)) (σb : Equiv.Perm (Fin Nb)) (v : Fin Nb) (hv1 : v.val ≠ 1) :
    fklMulLiftToFn Na Nb ha3 hb3 σa σb (fklMulToFullB Na Nb ha3 hb3 v) =
      fklMulToFullB Na Nb ha3 hb3 (σb v) := by
  have hm := fklMulToFullB_mem_dom Na Nb ha3 hb3 v hv1
  dsimp only [fklMulLiftToFn]
  simp only [show (fklMulToFullB Na Nb ha3 hb3 v).val ≠ 1 by omega,
    show ¬ ((fklMulToFullB Na Nb ha3 hb3 v).val = 0 ∨
      (3 ≤ (fklMulToFullB Na Nb ha3 hb3 v).val ∧
        (fklMulToFullB Na Nb ha3 hb3 v).val ≤ Na)) by omega,
    ↓reduceIte, fklMulFromB_toFullB]

private theorem fklMulLiftInvFn_A (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σa : Equiv.Perm (Fin Na)) (σb : Equiv.Perm (Fin Nb)) (u : Fin Na) (hu0 : u.val ≠ 0) :
    fklMulLiftInvFn Na Nb ha3 hb3 σa σb (fklMulToFullA Na Nb ha3 hb3 u) =
      fklMulToFullA Na Nb ha3 hb3 (σa.symm u) := by
  have hm := fklMulToFullA_mem_cod Na Nb ha3 hb3 u hu0
  dsimp only [fklMulLiftInvFn]
  simp only [show (fklMulToFullA Na Nb ha3 hb3 u).val ≠ 0 by omega, hm, ↓reduceIte,
    fklMulFromA_toFullA]

private theorem fklMulLiftInvFn_B (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σa : Equiv.Perm (Fin Na)) (σb : Equiv.Perm (Fin Nb)) (v : Fin Nb) (hv0 : v.val ≠ 0) :
    fklMulLiftInvFn Na Nb ha3 hb3 σa σb (fklMulToFullB Na Nb ha3 hb3 v) =
      fklMulToFullB Na Nb ha3 hb3 (σb.symm v) := by
  have hm := fklMulToFullB_mem_cod Na Nb ha3 hb3 v hv0
  dsimp only [fklMulLiftInvFn]
  simp only [show (fklMulToFullB Na Nb ha3 hb3 v).val ≠ 0 by omega,
    show ¬ ((fklMulToFullB Na Nb ha3 hb3 v).val = 2 ∨
      (3 ≤ (fklMulToFullB Na Nb ha3 hb3 v).val ∧
        (fklMulToFullB Na Nb ha3 hb3 v).val ≤ Na)) by omega,
    ↓reduceIte, fklMulFromB_toFullB]

private def fklMulLiftPerm (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (p : FklRow1Perm Na ha3) (q : FklRow1Perm Nb hb3) :
    FklRow1Perm (Na + Nb - 1) (by omega) :=
  ⟨{
    toFun := fklMulLiftToFn Na Nb ha3 hb3 p.1 q.1
    invFun := fklMulLiftInvFn Na Nb ha3 hb3 p.1 q.1
    left_inv := fun i => by
      by_cases h1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi]; dsimp only [fklMulLiftToFn, fklMulLiftInvFn]; simp
      · by_cases hA : i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ Na)
        · have hto := fklMulToFullA_fromA Na Nb ha3 hb3 i (Or.elim hA Or.inl (fun h => Or.inr (Or.inr h)))
          have hne1 := fklMulFromA_ne1_of_dom Na ha3 i hA
          rw [← hto, fklMulLiftToFn_A _ _ _ _ _ _ _ hne1,
            fklMulLiftInvFn_A _ _ _ _ _ _ _ (fklRow1_ne1 p hne1), Equiv.symm_apply_apply]
        · have hB : i.val = 2 ∨ Na + 1 ≤ i.val := by omega
          have hto := fklMulToFullB_fromB Na Nb ha3 hb3 i (Or.inr hB)
          have hne1 := fklMulFromB_ne1_of_dom Na Nb ha3 hb3 i hB
          rw [← hto, fklMulLiftToFn_B _ _ _ _ _ _ _ hne1,
            fklMulLiftInvFn_B _ _ _ _ _ _ _ (fklRow1_ne1 q hne1), Equiv.symm_apply_apply]
    right_inv := fun j => by
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj]; dsimp only [fklMulLiftInvFn, fklMulLiftToFn]; simp
      · by_cases hA : j.val = 2 ∨ (3 ≤ j.val ∧ j.val ≤ Na)
        · have hto := fklMulToFullA_fromA Na Nb ha3 hb3 j (Or.inr hA)
          have hne0 := fklMulFromA_ne0_of_cod Na ha3 j hA
          rw [← hto, fklMulLiftInvFn_A _ _ _ _ _ _ _ hne0,
            fklMulLiftToFn_A _ _ _ _ _ _ _ (fklRow1_symm_ne0 p hne0), Equiv.apply_symm_apply]
        · have hB : j.val = 1 ∨ Na + 1 ≤ j.val := by omega
          have hto := fklMulToFullB_fromB Na Nb ha3 hb3 j (Or.elim hB Or.inl (fun h => Or.inr (Or.inr h)))
          have hne0 := fklMulFromB_ne0_of_cod Na Nb ha3 hb3 j hB
          rw [← hto, fklMulLiftInvFn_B _ _ _ _ _ _ _ hne0,
            fklMulLiftToFn_B _ _ _ _ _ _ _ (fklRow1_symm_ne0 q hne0), Equiv.apply_symm_apply]
  }, rfl⟩

private theorem fklCloseLoop_prod_ne1 {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (C : ArithCirc F n)
    (σ : FklRow1Perm (fklSize C) (fklSize_bounds C).1) :
    (∏ u : Fin (fklSize C), fklCircMatrix φ x C u (σ.1 u)) =
      ∏ u : {u : Fin (fklSize C) // u.val ≠ 1}, fklCircMatrix φ x C u.1 (σ.1 u.1) := by
  have h3 := (fklSize_bounds C).1
  let v1 : Fin (fklSize C) := ⟨1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v1)]
  have hrow1 : fklCircMatrix φ x C v1 (σ.1 v1) = 1 := by
    rw [show σ.1 v1 = ⟨0, by omega⟩ from σ.2]; simp [fklCircMatrix, fklCloseLoop, v1]
  rw [hrow1, one_mul, ← Finset.prod_coe_sort (Finset.univ.erase v1)]
  symm
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun z => by
    simp [Finset.mem_erase, v1, Fin.ext_iff]) _ _ fun _ => rfl

private def fklMulProjPermA (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (r : FklRow1Perm (Na + Nb - 1) (by omega))
    (hmapA : ∀ i : Fin (Na + Nb - 1), (i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ Na)) →
      (r.1 i).val = 2 ∨ (3 ≤ (r.1 i).val ∧ (r.1 i).val ≤ Na))
    (hcodA : ∀ j : Fin (Na + Nb - 1), (j.val = 2 ∨ (3 ≤ j.val ∧ j.val ≤ Na)) →
      (r.1.symm j).val = 0 ∨ (3 ≤ (r.1.symm j).val ∧ (r.1.symm j).val ≤ Na)) :
    FklRow1Perm Na ha3 :=
  ⟨{
    toFun := fun u =>
      if u.val = 1 then ⟨0, by omega⟩
      else fklMulFromA Na ha3 (r.1 (fklMulToFullA Na Nb ha3 hb3 u))
    invFun := fun v =>
      if v.val = 0 then ⟨1, by omega⟩
      else fklMulFromA Na ha3 (r.1.symm (fklMulToFullA Na Nb ha3 hb3 v))
    left_inv := fun u => by
      by_cases hu1 : u.val = 1
      · ext; simp [hu1]
      · dsimp only; simp only [hu1, ↓reduceIte]
        have hm := hmapA _ (fklMulToFullA_mem_dom Na Nb ha3 hb3 u hu1)
        have hto := fklMulToFullA_fromA Na Nb ha3 hb3 _ (Or.inr hm)
        have hne0 := fklMulFromA_ne0_of_cod Na ha3 _ hm
        simp only [hne0, ↓reduceIte, hto, Equiv.symm_apply_apply, fklMulFromA_toFullA]
    right_inv := fun v => by
      by_cases hv0 : v.val = 0
      · ext; simp [hv0]
      · dsimp only; simp only [hv0, ↓reduceIte]
        have hc := hcodA _ (fklMulToFullA_mem_cod Na Nb ha3 hb3 v hv0)
        have hto := fklMulToFullA_fromA Na Nb ha3 hb3 _ (Or.elim hc Or.inl (fun h => Or.inr (Or.inr h)))
        have hne1 := fklMulFromA_ne1_of_dom Na ha3 _ hc
        simp only [hne1, ↓reduceIte, hto, Equiv.apply_symm_apply, fklMulFromA_toFullA]
  }, by simp⟩

private def fklMulProjPermB (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (r : FklRow1Perm (Na + Nb - 1) (by omega))
    (hmapB : ∀ i : Fin (Na + Nb - 1), (i.val = 2 ∨ Na + 1 ≤ i.val) →
      (r.1 i).val = 1 ∨ Na + 1 ≤ (r.1 i).val)
    (hcodB : ∀ j : Fin (Na + Nb - 1), (j.val = 1 ∨ Na + 1 ≤ j.val) →
      (r.1.symm j).val = 2 ∨ Na + 1 ≤ (r.1.symm j).val) :
    FklRow1Perm Nb hb3 :=
  ⟨{
    toFun := fun u =>
      if u.val = 1 then ⟨0, by omega⟩
      else fklMulFromB Na Nb hb3 (r.1 (fklMulToFullB Na Nb ha3 hb3 u))
    invFun := fun v =>
      if v.val = 0 then ⟨1, by omega⟩
      else fklMulFromB Na Nb hb3 (r.1.symm (fklMulToFullB Na Nb ha3 hb3 v))
    left_inv := fun u => by
      by_cases hu1 : u.val = 1
      · ext; simp [hu1]
      · dsimp only; simp only [hu1, ↓reduceIte]
        have hm := hmapB _ (fklMulToFullB_mem_dom Na Nb ha3 hb3 u hu1)
        have hto := fklMulToFullB_fromB Na Nb ha3 hb3 _ (Or.elim hm Or.inl (fun h => Or.inr (Or.inr h)))
        have hne0 := fklMulFromB_ne0_of_cod Na Nb ha3 hb3 _ hm
        simp only [hne0, ↓reduceIte, hto, Equiv.symm_apply_apply, fklMulFromB_toFullB]
    right_inv := fun v => by
      by_cases hv0 : v.val = 0
      · ext; simp [hv0]
      · dsimp only; simp only [hv0, ↓reduceIte]
        have hc := hcodB _ (fklMulToFullB_mem_cod Na Nb ha3 hb3 v hv0)
        have hto := fklMulToFullB_fromB Na Nb ha3 hb3 _ (Or.inr hc)
        have hne1 := fklMulFromB_ne1_of_dom Na Nb ha3 hb3 _ hc
        simp only [hne1, ↓reduceIte, hto, Equiv.apply_symm_apply, fklMulFromB_toFullB]
  }, by simp⟩

private theorem fklCircMatrix_mul_perm_eq {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R)
    {n : Nat} (x : Fin n → R) (a b : ArithCirc F n)
    (iha : permMat (fklSize a) (fklCircMatrix φ x a) = ArithCirc.evalRing φ x a)
    (ihb : permMat (fklSize b) (fklCircMatrix φ x b) = ArithCirc.evalRing φ x b) :
    permMat (fklSize (.mul a b)) (fklCircMatrix φ x (.mul a b)) =
      ArithCirc.evalRing φ x (.mul a b) := by
  let Na := fklSize a; let Nb := fklSize b
  have ha3 : 3 ≤ Na := (fklSize_bounds a).1
  have hb3 : 3 ≤ Nb := (fklSize_bounds b).1
  let N := Na + Nb - 1
  rw [permMat_eq_sum_perm, ArithCirc.evalRing, ← iha, ← ihb, permMat_eq_sum_perm, permMat_eq_sum_perm]
  change (∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, fklCircMatrix φ x (.mul a b) i (σ i)) =
    (∑ σa : Equiv.Perm (Fin Na), ∏ i : Fin Na, fklCircMatrix φ x a i (σa i)) *
    (∑ σb : Equiv.Perm (Fin Nb), ∏ i : Fin Nb, fklCircMatrix φ x b i (σb i))
  let SubA := FklRow1Perm Na ha3
  let SubB := FklRow1Perm Nb hb3
  let SubFull := FklRow1Perm N (by omega)
  have sub_sum : ∀ (C' : ArithCirc F n),
      (∑ σ : Equiv.Perm (Fin (fklSize C')), ∏ i : Fin (fklSize C'), fklCircMatrix φ x C' i (σ i)) =
        ∑ p : FklRow1Perm (fklSize C') (fklSize_bounds C').1,
          ∏ i : Fin (fklSize C'), fklCircMatrix φ x C' i (p.1 i) := fun C' => by
    have h3 := (fklSize_bounds C').1
    rw [← Finset.sum_subset (Finset.filter_subset
        (fun σ : Equiv.Perm (Fin (fklSize C')) => σ ⟨1, by omega⟩ = ⟨0, by omega⟩) Finset.univ)
      (fun σ _ hnot => fklCloseLoop_prod_eq_zero_of_row1 φ x C' σ (by simpa using hnot)),
      ← Finset.sum_coe_sort]
    symm; exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
  have hf_sub : (∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, fklCircMatrix φ x (.mul a b) i (σ i)) =
      ∑ r : SubFull, ∏ i : Fin N, fklCircMatrix φ x (.mul a b) i (r.1 i) := by
    rw [← Finset.sum_subset (Finset.filter_subset
        (fun σ : Equiv.Perm (Fin N) => σ ⟨1, by omega⟩ = ⟨0, by omega⟩) Finset.univ)
      (fun σ _ hnot => fklCloseLoop_mul_prod_eq_zero_of_row1 φ x a b σ (by simpa using hnot)),
      ← Finset.sum_coe_sort]
    symm; exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
  rw [hf_sub, sub_sum a, sub_sum b, Fintype.sum_mul_sum]
  let liftMul (pq : SubA × SubB) : SubFull := fklMulLiftPerm Na Nb ha3 hb3 pq.1 pq.2
  have hterm_mul : ∀ pq : SubA × SubB,
      ∏ i : Fin N, fklCircMatrix φ x (.mul a b) i ((liftMul pq).1 i) =
        (∏ i : Fin Na, fklCircMatrix φ x a i (pq.1.1 i)) *
          (∏ i : Fin Nb, fklCircMatrix φ x b i (pq.2.1 i)) := by
    intro pq
    let p := fun i : Fin N => i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ Na)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
    let fA : {u : Fin Na // u.val ≠ 1} → {i : Fin N // p i} := fun u =>
      ⟨fklMulToFullA Na Nb ha3 hb3 u.1, fklMulToFullA_mem_dom Na Nb ha3 hb3 u.1 u.2⟩
    let gA : {i : Fin N // p i} → {u : Fin Na // u.val ≠ 1} := fun i =>
      ⟨fklMulFromA Na ha3 i.1, fklMulFromA_ne1_of_dom Na ha3 i.1 i.2⟩
    let eA : {u : Fin Na // u.val ≠ 1} ≃ {i : Fin N // p i} := ⟨fA, gA,
      fun u => Subtype.ext (fklMulFromA_toFullA Na Nb ha3 hb3 u.1),
      fun i => Subtype.ext (fklMulToFullA_fromA Na Nb ha3 hb3 i.1
        (Or.elim i.2 Or.inl (fun h => Or.inr (Or.inr h))))⟩
    have hprodA : (∏ i ∈ Finset.univ.filter p,
          fklCircMatrix φ x (.mul a b) i ((liftMul pq).1 i)) =
        ∏ u : Fin Na, fklCircMatrix φ x a u (pq.1.1 u) := by
      rw [← Finset.prod_coe_sort (Finset.univ.filter p), fklCloseLoop_prod_ne1 φ x a pq.1]
      symm
      refine Fintype.prod_equiv (eA.trans (Equiv.subtypeEquivRight fun _ => by simp).symm) _ _ fun u => ?_
      change fklCircMatrix φ x a u.1 (pq.1.1 u.1) =
        fklCircMatrix φ x (.mul a b) (fklMulToFullA Na Nb ha3 hb3 u.1)
          (fklMulLiftToFn Na Nb ha3 hb3 pq.1.1 pq.2.1 (fklMulToFullA Na Nb ha3 hb3 u.1))
      rw [fklMulLiftToFn_A _ _ _ _ _ _ u.1 u.2]
      exact (fklCloseLoop_eval_mulA φ x a b u.1 (pq.1.1 u.1) u.2).symm
    let q_b := fun i : Fin N => i.val = 2 ∨ Na + 1 ≤ i.val
    have hnot_p : ∀ i : Fin N, (¬ p i) ↔ (i.val = 1 ∨ q_b i) := fun i => by dsimp only [p, q_b]; omega
    have hprodB : (∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ p i),
          fklCircMatrix φ x (.mul a b) i ((liftMul pq).1 i)) =
        ∏ v : Fin Nb, fklCircMatrix φ x b v (pq.2.1 v) := by
      have hmem1 : (⟨1, by omega⟩ : Fin N) ∈ Finset.univ.filter (fun i : Fin N => ¬ p i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
      rw [← Finset.mul_prod_erase _ _ hmem1]
      have h10 : fklCircMatrix φ x (.mul a b) (⟨1, by omega⟩ : Fin N)
          ((liftMul pq).1 ⟨1, by omega⟩) = 1 := by
        have : (liftMul pq).1 ⟨1, by omega⟩ = ⟨0, by omega⟩ := (liftMul pq).2
        rw [this]; simp [fklCircMatrix, fklCloseLoop]
      rw [h10, one_mul]
      have hfil : (Finset.univ.filter (fun i : Fin N => ¬ p i)).erase ⟨1, by omega⟩ =
          Finset.univ.filter q_b := by
        ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, hnot_p, Fin.ext_iff]
        dsimp only [q_b]; omega
      rw [hfil, ← Finset.prod_coe_sort (Finset.univ.filter q_b), fklCloseLoop_prod_ne1 φ x b pq.2]
      let fB : {v : Fin Nb // v.val ≠ 1} → {i : Fin N // q_b i} := fun v =>
        ⟨fklMulToFullB Na Nb ha3 hb3 v.1, fklMulToFullB_mem_dom Na Nb ha3 hb3 v.1 v.2⟩
      let gB : {i : Fin N // q_b i} → {v : Fin Nb // v.val ≠ 1} := fun i =>
        ⟨fklMulFromB Na Nb hb3 i.1, fklMulFromB_ne1_of_dom Na Nb ha3 hb3 i.1 i.2⟩
      let eB : {v : Fin Nb // v.val ≠ 1} ≃ {i : Fin N // q_b i} := ⟨fB, gB,
        fun v => Subtype.ext (fklMulFromB_toFullB Na Nb ha3 hb3 v.1),
        fun i => Subtype.ext (fklMulToFullB_fromB Na Nb ha3 hb3 i.1 (Or.inr i.2))⟩
      symm
      refine Fintype.prod_equiv (eB.trans (Equiv.subtypeEquivRight fun _ => by simp).symm) _ _ fun v => ?_
      change fklCircMatrix φ x b v.1 (pq.2.1 v.1) =
        fklCircMatrix φ x (.mul a b) (fklMulToFullB Na Nb ha3 hb3 v.1)
          (fklMulLiftToFn Na Nb ha3 hb3 pq.1.1 pq.2.1 (fklMulToFullB Na Nb ha3 hb3 v.1))
      rw [fklMulLiftToFn_B _ _ _ _ _ _ v.1 v.2]
      exact (fklCloseLoop_eval_mulB φ x a b v.1 (pq.2.1 v.1) v.2
        fun ⟨_, hp0⟩ => fklRow1_ne1 pq.2 v.2 hp0).symm
    rw [hprodA, hprodB]
  let SMul : Finset SubFull := Finset.univ.image liftMul
  have hinj_mul : Function.Injective liftMul := by
    intro ⟨σa1, σb1⟩ ⟨σa2, σb2⟩ heq
    have hp : σa1 = σa2 := by
      apply Subtype.ext; ext i
      by_cases hi1 : i.val = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, σa1.2, σa2.2]
      · have h1 := congrArg (fun r : SubFull => r.1 (fklMulToFullA Na Nb ha3 hb3 i)) heq
        change fklMulLiftToFn Na Nb ha3 hb3 σa1.1 σb1.1 (fklMulToFullA Na Nb ha3 hb3 i) =
          fklMulLiftToFn Na Nb ha3 hb3 σa2.1 σb2.1 (fklMulToFullA Na Nb ha3 hb3 i) at h1
        rw [fklMulLiftToFn_A _ _ _ _ _ _ i hi1, fklMulLiftToFn_A _ _ _ _ _ _ i hi1] at h1
        exact congrArg Fin.val (fklMulToFullA_inj Na Nb ha3 hb3 h1)
    have hq : σb1 = σb2 := by
      apply Subtype.ext; ext v
      by_cases hv1 : v.val = 1
      · rw [show v = ⟨1, by omega⟩ from Fin.ext hv1, σb1.2, σb2.2]
      · have h1 := congrArg (fun r : SubFull => r.1 (fklMulToFullB Na Nb ha3 hb3 v)) heq
        change fklMulLiftToFn Na Nb ha3 hb3 σa1.1 σb1.1 (fklMulToFullB Na Nb ha3 hb3 v) =
          fklMulLiftToFn Na Nb ha3 hb3 σa2.1 σb2.1 (fklMulToFullB Na Nb ha3 hb3 v) at h1
        rw [fklMulLiftToFn_B _ _ _ _ _ _ v hv1, fklMulLiftToFn_B _ _ _ _ _ _ v hv1] at h1
        exact congrArg Fin.val (fklMulToFullB_inj Na Nb ha3 hb3 h1)
    exact Prod.ext hp hq
  have hsurv_mul : ∀ r : SubFull, r ∉ SMul →
      ∏ i : Fin N, fklCircMatrix φ x (.mul a b) i (r.1 i) = 0 := by
    intro r hnot
    by_contra hnz
    have hnz_at : ∀ i : Fin N, fklCircMatrix φ x (.mul a b) i (r.1 i) ≠ 0 := fun i hi =>
      hnz (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let SA_dom : Finset (Fin N) :=
      Finset.univ.filter fun u : Fin N => u.val = 0 ∨ (3 ≤ u.val ∧ u.val ≤ Na)
    let SA_cod : Finset (Fin N) :=
      Finset.univ.filter fun v : Fin N => v.val = 2 ∨ (3 ≤ v.val ∧ v.val ≤ Na)
    have hmap_A : ∀ u ∈ SA_dom, r.1 u ∈ SA_cod := by
      intro u hu
      have hu_val := (Finset.mem_filter.mp hu).2
      have hne0 : (r.1 u).val ≠ 0 := fklRow1_ne1 r (by omega)
      simp only [SA_cod, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fklCloseLoop_entry_nonzero φ x (.mul a b) u (r.1 u) (hnz_at u) with h10 | hloop | hop
      · omega
      · rw [← hloop.1]; rcases hu_val with hu0 | hu3
        · exfalso; exact hne0 (by rw [← hloop.1, hu0])
        · right; exact hu3
      · dsimp only [fklTemplateOpenMat] at hop
        have hpb_u : fklMulProjB Na Nb hb3 u.val = none := by
          dsimp [fklMulProjB]; split_ifs <;> [omega; omega; omega; rfl]
        cases hpa_u : fklMulProjA Na ha3 u.val with
        | none => exfalso; dsimp [fklMulProjA] at hpa_u; split_ifs at hpa_u; omega
        | some ia =>
            cases hpa_v : fklMulProjA Na ha3 (r.1 u).val with
            | none => rw [hpa_u, hpa_v, hpb_u] at hop; simp at hop
            | some ja =>
                dsimp only [fklMulProjA] at hpa_v
                split_ifs at hpa_v with hv0 hv2 hvk
                · exfalso; exact hne0 hv0
                · left; exact hv2
                · right; exact hvk
    have hcard_eq : SA_dom.card = SA_cod.card := by
      let flip02 : Fin N → Fin N := fun u =>
        if u.val = 0 then ⟨2, by omega⟩ else if u.val = 2 then ⟨0, by omega⟩ else u
      have hinv : ∀ u : Fin N, flip02 (flip02 u) = u := fun u => by
        ext; dsimp only [flip02]
        by_cases h0 : u.val = 0
        · simp [h0]
        · by_cases h2 : u.val = 2 <;> simp [h0, h2]
      refine Finset.card_bij (fun u _ => flip02 u)
        (fun u hu => by
          simp only [SA_dom, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp only [SA_cod, Finset.mem_filter, Finset.mem_univ, true_and, flip02]
          by_cases h0 : u.val = 0
          · left; simp [h0]
          · have hu3 := hu.resolve_left h0; have h2 : ¬ u.val = 2 := by omega
            right; simp [h0, h2]; exact hu3)
        (fun u₁ _ u₂ _ h => by have hc := congrArg flip02 h; rwa [hinv, hinv] at hc)
        (fun v hv => by
          simp only [SA_cod, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨flip02 v, ?_, hinv v⟩
          simp only [SA_dom, Finset.mem_filter, Finset.mem_univ, true_and, flip02]
          by_cases h2 : v.val = 2
          · left; simp [h2]
          · have hv3 := hv.resolve_left h2; have h0 : ¬ v.val = 0 := by omega
            right; simp [h0, h2]; exact hv3)
    have himg : SA_dom.image r.1 = SA_cod :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap_A)
        (by rw [Finset.card_image_of_injective _ r.1.injective, hcard_eq])
    have hcod_sub : ∀ v ∈ SA_cod, r.1.symm v ∈ SA_dom := fun v hv => by
      rw [← himg, Finset.mem_image] at hv; obtain ⟨u, hu, huv⟩ := hv; rwa [← huv, Equiv.symm_apply_apply]
    have hmap_A' : ∀ i : Fin N, (i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ Na)) →
        (r.1 i).val = 2 ∨ (3 ≤ (r.1 i).val ∧ (r.1 i).val ≤ Na) := fun i hi =>
      (Finset.mem_filter.mp (hmap_A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))).2
    have hcod_A' : ∀ j : Fin N, (j.val = 2 ∨ (3 ≤ j.val ∧ j.val ≤ Na)) →
        (r.1.symm j).val = 0 ∨ (3 ≤ (r.1.symm j).val ∧ (r.1.symm j).val ≤ Na) := fun j hj =>
      (Finset.mem_filter.mp (hcod_sub j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))).2
    have hmap_B : ∀ u : Fin N, (u.val = 2 ∨ Na + 1 ≤ u.val) →
        (r.1 u).val = 1 ∨ Na + 1 ≤ (r.1 u).val := by
      intro u hu
      have hnin_dom : u ∉ SA_dom := by simp [SA_dom]; omega
      have hnin_cod : r.1 u ∉ SA_cod := fun hmem =>
        hnin_dom (by have := hcod_sub _ hmem; rwa [Equiv.symm_apply_apply] at this)
      have hne0 : (r.1 u).val ≠ 0 := fklRow1_ne1 r (by omega)
      simp only [SA_cod, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_le] at hnin_cod
      omega
    have hcod_B : ∀ v : Fin N, (v.val = 1 ∨ Na + 1 ≤ v.val) →
        (r.1.symm v).val = 2 ∨ Na + 1 ≤ (r.1.symm v).val := by
      intro v hv
      have hnin_cod : v ∉ SA_cod := by simp [SA_cod]; omega
      have hnin_dom : r.1.symm v ∉ SA_dom := fun hmem =>
        hnin_cod (by have := hmap_A _ hmem; rwa [Equiv.apply_symm_apply] at this)
      have hne1 : (r.1.symm v).val ≠ 1 := fklRow1_symm_ne0 r (by omega)
      simp only [SA_dom, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_le] at hnin_dom
      omega
    let σa := fklMulProjPermA Na Nb ha3 hb3 r hmap_A' hcod_A'
    let σb := fklMulProjPermB Na Nb ha3 hb3 r hmap_B hcod_B
    apply hnot; refine Finset.mem_image.mpr ⟨(σa, σb), Finset.mem_univ _, ?_⟩
    apply Subtype.ext; ext i
    change (fklMulLiftToFn Na Nb ha3 hb3 σa.1 σb.1 i).val = (r.1 i).val
    dsimp only [fklMulLiftToFn]
    by_cases h1 : i.val = 1
    · simp only [h1, ↓reduceIte, Fin.val_mk]; rw [show i = ⟨1, by omega⟩ from Fin.ext h1, r.2]
    · by_cases hA : i.val = 0 ∨ (3 ≤ i.val ∧ i.val ≤ Na)
      · have hu := fklMulToFullA_fromA Na Nb ha3 hb3 i (Or.elim hA Or.inl (fun h => Or.inr (Or.inr h)))
        have hne1 := fklMulFromA_ne1_of_dom Na ha3 i hA
        simp only [h1, hA, ↓reduceIte, σa, fklMulProjPermA, Equiv.coe_fn_mk, hne1, hu]
        exact congrArg Fin.val (fklMulToFullA_fromA Na Nb ha3 hb3 (r.1 i) (Or.inr (hmap_A' i hA)))
      · have hB : i.val = 2 ∨ Na + 1 ≤ i.val := by omega
        have hv := fklMulToFullB_fromB Na Nb ha3 hb3 i (Or.inr hB)
        have hne1 := fklMulFromB_ne1_of_dom Na Nb ha3 hb3 i hB
        simp only [h1, hA, ↓reduceIte, σb, fklMulProjPermB, Equiv.coe_fn_mk, hne1, hv]
        exact congrArg Fin.val (fklMulToFullB_fromB Na Nb ha3 hb3 (r.1 i)
          (Or.elim (hmap_B i hB) Or.inl (fun h => Or.inr (Or.inr h))))
  have htotal : (∑ r : SubFull, ∏ i : Fin N, fklCircMatrix φ x (.mul a b) i (r.1 i)) =
      ∑ r ∈ SMul, ∏ i : Fin N, fklCircMatrix φ x (.mul a b) i (r.1 i) := by
    symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => hsurv_mul r hnot
  rw [htotal, Finset.sum_image (fun p₁ _ p₂ _ h => hinj_mul h), ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun pq _ => hterm_mul pq

private theorem fklCirc_leaf_eval {R : Type} [CommRing R]
    (M : Fin 3 → Fin 3 → R)
    (h10 : M ⟨1, by decide⟩ ⟨0, by decide⟩ = 1)
    (h1z : ∀ j : Fin 3, j ≠ 0 → M ⟨1, by decide⟩ j = 0)
    (h21 : M ⟨2, by decide⟩ ⟨1, by decide⟩ = 1)
    (h0z : ∀ j : Fin 3, j ≠ 2 → M ⟨0, by decide⟩ j = 0) :
    permMat 3 M = M ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  fklCirc_leaf_perm_eq M h10 h1z h21 h0z

private def fklAddFromB (Na Nb : Nat) (hNb : 3 ≤ Nb) (s : Fin (Na + Nb - 2)) : Fin Nb :=
  if hs : s.val ≤ 1 then ⟨s.val, by omega⟩ else ⟨s.val - Na + 2, by have := s.isLt; omega⟩

private theorem fklAddFromB_toFullB (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb) (v : Fin Nb) :
    fklAddFromB Na Nb hb3 (fklAddToFullB Na Nb ha3 hb3 v) = v := by
  ext; dsimp only [fklAddFromB, fklAddToFullB]
  by_cases hv : v.val ≤ 1
  · simp only [hv, ↓reduceDIte]
  · simp only [hv, ↓reduceDIte, show ¬ v.val - 2 + Na ≤ 1 by omega]; omega

private theorem fklAddToFullB_fromB (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (s : Fin (Na + Nb - 2)) (hs : s.val ≤ 1 ∨ Na ≤ s.val) :
    fklAddToFullB Na Nb ha3 hb3 (fklAddFromB Na Nb hb3 s) = s := by
  ext; dsimp only [fklAddFromB, fklAddToFullB]
  by_cases hs1 : s.val ≤ 1
  · simp only [hs1, ↓reduceDIte]
  · have hs_ge : Na ≤ s.val := hs.resolve_left hs1
    simp only [hs1, ↓reduceDIte, show ¬ s.val - Na + 2 ≤ 1 by omega]; omega

private theorem fklAddToFullB_mem (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb) (v : Fin Nb) :
    let y := fklAddToFullB Na Nb ha3 hb3 v
    y.val ≤ 1 ∨ Na ≤ y.val := by
  dsimp only [fklAddToFullB]
  split_ifs with hv <;> [left; right] <;> dsimp only <;> omega

private def fklAddLiftAFun (Na Nb : Nat) (hb3 : 3 ≤ Nb) (σa : Equiv.Perm (Fin Na))
    (i : Fin (Na + Nb - 2)) : Fin (Na + Nb - 2) :=
  if hi : i.val < Na then ⟨(σa ⟨i.val, hi⟩).val, by have := (σa ⟨i.val, hi⟩).isLt; omega⟩
  else i

private theorem fklAddLiftAFun_inv (Na Nb : Nat) (hb3 : 3 ≤ Nb) (σa : Equiv.Perm (Fin Na))
    (i : Fin (Na + Nb - 2)) :
    fklAddLiftAFun Na Nb hb3 σa.symm (fklAddLiftAFun Na Nb hb3 σa i) = i := by
  ext; dsimp only [fklAddLiftAFun]
  by_cases hi : i.val < Na
  · have hlt := (σa ⟨i.val, hi⟩).isLt
    simp only [hi, hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  · simp only [hi, ↓reduceDIte]

private def fklAddLiftA (Na Nb : Nat) (hb3 : 3 ≤ Nb) (σa : Equiv.Perm (Fin Na)) :
    Equiv.Perm (Fin (Na + Nb - 2)) :=
  ⟨fklAddLiftAFun Na Nb hb3 σa, fklAddLiftAFun Na Nb hb3 σa.symm,
    fklAddLiftAFun_inv Na Nb hb3 σa, fklAddLiftAFun_inv Na Nb hb3 σa.symm⟩

private theorem fklAddLiftA_toFullA (Na Nb : Nat) (hb3 : 3 ≤ Nb)
    (σa : Equiv.Perm (Fin Na)) (u : Fin Na) :
    fklAddLiftA Na Nb hb3 σa (fklAddToFullA Na Nb hb3 u) = fklAddToFullA Na Nb hb3 (σa u) := by
  ext; dsimp only [fklAddLiftA, Equiv.coe_fn_mk, fklAddLiftAFun, fklAddToFullA]
  simp only [u.isLt, ↓reduceDIte, Fin.eta]

private theorem fklAddLiftA_inj (Na Nb : Nat) (hb3 : 3 ≤ Nb) :
    Function.Injective (fklAddLiftA Na Nb hb3) := by
  intro σ₁ σ₂ h; ext i
  have := congrArg (fun p : Equiv.Perm (Fin (Na + Nb - 2)) =>
    (p ⟨i.val, by have := i.isLt; omega⟩).val) h
  dsimp only [fklAddLiftA, Equiv.coe_fn_mk, fklAddLiftAFun] at this
  simpa [i.isLt] using this

private def fklAddLiftBFun (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σb : Equiv.Perm (Fin Nb)) (i : Fin (Na + Nb - 2)) : Fin (Na + Nb - 2) :=
  if i.val ≤ 1 ∨ Na ≤ i.val then
    fklAddToFullB Na Nb ha3 hb3 (σb (fklAddFromB Na Nb hb3 i))
  else i

private theorem fklAddLiftBFun_inv (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σb : Equiv.Perm (Fin Nb)) (i : Fin (Na + Nb - 2)) :
    fklAddLiftBFun Na Nb ha3 hb3 σb.symm (fklAddLiftBFun Na Nb ha3 hb3 σb i) = i := by
  dsimp only [fklAddLiftBFun]
  by_cases hi : i.val ≤ 1 ∨ Na ≤ i.val
  · have hm := fklAddToFullB_mem Na Nb ha3 hb3 (σb (fklAddFromB Na Nb hb3 i))
    simp only [hi, hm, ↓reduceIte, fklAddFromB_toFullB, Equiv.symm_apply_apply]
    exact fklAddToFullB_fromB Na Nb ha3 hb3 i hi
  · simp only [hi, ↓reduceIte]

private def fklAddLiftB (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σb : Equiv.Perm (Fin Nb)) : Equiv.Perm (Fin (Na + Nb - 2)) :=
  ⟨fklAddLiftBFun Na Nb ha3 hb3 σb, fklAddLiftBFun Na Nb ha3 hb3 σb.symm,
    fklAddLiftBFun_inv Na Nb ha3 hb3 σb, fklAddLiftBFun_inv Na Nb ha3 hb3 σb.symm⟩

private theorem fklAddLiftB_toFullB (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb)
    (σb : Equiv.Perm (Fin Nb)) (v : Fin Nb) :
    fklAddLiftB Na Nb ha3 hb3 σb (fklAddToFullB Na Nb ha3 hb3 v) =
      fklAddToFullB Na Nb ha3 hb3 (σb v) := by
  dsimp only [fklAddLiftB, Equiv.coe_fn_mk, fklAddLiftBFun]
  simp only [fklAddToFullB_mem Na Nb ha3 hb3 v, ↓reduceIte, fklAddFromB_toFullB]

private theorem fklAddLiftB_inj (Na Nb : Nat) (ha3 : 3 ≤ Na) (hb3 : 3 ≤ Nb) :
    Function.Injective (fklAddLiftB Na Nb ha3 hb3) := by
  intro σ₁ σ₂ h; ext v
  have h1 := congrArg (fun p : Equiv.Perm (Fin (Na + Nb - 2)) =>
    p (fklAddToFullB Na Nb ha3 hb3 v)) h
  rw [fklAddLiftB_toFullB, fklAddLiftB_toFullB] at h1
  exact congrArg Fin.val (fklAddToFullB_inj Na Nb ha3 hb3 h1)

private theorem fklCloseLoop_row0_zero {F R : Type} [CommRing F] [CommRing R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (C' : ArithCirc F n)
    (σ' : Equiv.Perm (Fin (fklSize C')))
    (h0le : (σ' ⟨0, Nat.lt_of_lt_of_le (by omega) (fklSize_bounds C').1⟩).val ≤ 1) :
    ∏ i : Fin (fklSize C'), fklCircMatrix φ x C' i (σ' i) = 0 := by
  have h3 := (fklSize_bounds C').1
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (fklSize C'))) ?_
  dsimp only [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat, evalOptLabel]
  simp only [show ¬ ((0 : Nat) = 1 ∧ (σ' ⟨0, by omega⟩).val = 0) by omega, ↓reduceIte]
  split_ifs with heq h2
  · exfalso; omega
  · rfl
  · cases hop : fklTemplateOpenMat C' ⟨0, by omega⟩ (σ' ⟨0, by omega⟩) with
    | none => rfl
    | some _ =>
        exfalso
        exact (fklTemplateOpenMat_props C' ⟨0, by omega⟩ (σ' ⟨0, by omega⟩)
          (by rw [hop]; rfl)).2.2.1 ⟨Nat.zero_le 1, h0le⟩

private theorem fklCircMatrix_add_perm_eq {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R)
    {n : Nat} (x : Fin n → R) (a b : ArithCirc F n)
    (iha : permMat (fklSize a) (fklCircMatrix φ x a) = ArithCirc.evalRing φ x a)
    (ihb : permMat (fklSize b) (fklCircMatrix φ x b) = ArithCirc.evalRing φ x b) :
    permMat (fklSize (.add a b)) (fklCircMatrix φ x (.add a b)) =
      ArithCirc.evalRing φ x (.add a b) := by
  let Na := fklSize a; let Nb := fklSize b
  have ha3 : 3 ≤ Na := (fklSize_bounds a).1
  have hb3 : 3 ≤ Nb := (fklSize_bounds b).1
  rw [permMat_eq_sum_perm, ArithCirc.evalRing, ← iha, ← ihb, permMat_eq_sum_perm, permMat_eq_sum_perm]
  change (∑ σ : Equiv.Perm (Fin (Na + Nb - 2)),
      ∏ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (σ i)) =
    (∑ σa : Equiv.Perm (Fin Na), ∏ i : Fin Na, fklCircMatrix φ x a i (σa i)) +
    (∑ σb : Equiv.Perm (Fin Nb), ∏ i : Fin Nb, fklCircMatrix φ x b i (σb i))
  let liftA := fklAddLiftA Na Nb hb3
  let liftB := fklAddLiftB Na Nb ha3 hb3
  have hterm_A : ∀ σa : Equiv.Perm (Fin Na),
      ∏ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (liftA σa i) =
        ∏ i : Fin Na, fklCircMatrix φ x a i (σa i) := by
    intro σa
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (Na + Nb - 2) => i.val < Na)]
    have hB1 : ∏ i ∈ Finset.univ.filter fun i : Fin (Na + Nb - 2) => ¬ i.val < Na,
        fklCircMatrix φ x (.add a b) i (liftA σa i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hge : ¬ i.val < Na := (Finset.mem_filter.mp hi).2
      have hfix : liftA σa i = i := by simp [liftA, fklAddLiftA, fklAddLiftAFun, hge]
      rw [hfix]; dsimp only [fklCircMatrix, fklCloseLoop]
      simp only [show ¬ (i.val = 1 ∧ i.val = 0) by omega, ↓reduceIte, show 2 ≤ i.val by omega]
    rw [hB1, mul_one]
    let SA_sub := Finset.univ.filter fun i : Fin (Na + Nb - 2) => i.val < Na
    let eA : Fin Na ≃ ↑SA_sub := {
      toFun := fun i => ⟨⟨i.val, by have := i.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
      invFun := fun i => ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [← Finset.prod_coe_sort SA_sub (fun i => fklCircMatrix φ x (.add a b) i (liftA σa i))]
    symm
    refine Fintype.prod_equiv eA _ _ fun u => ?_
    change fklCircMatrix φ x a u (σa u) =
      fklCircMatrix φ x (.add a b) (fklAddToFullA Na Nb hb3 u)
        (liftA σa (fklAddToFullA Na Nb hb3 u))
    rw [fklAddLiftA_toFullA, fklCloseLoop_eval_addA]
  have hterm_B : ∀ σb : Equiv.Perm (Fin Nb),
      ∏ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (liftB σb i) =
        ∏ i : Fin Nb, fklCircMatrix φ x b i (σb i) := by
    intro σb
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (Na + Nb - 2) => i.val ≤ 1 ∨ Na ≤ i.val)]
    have hA1 : ∏ i ∈ Finset.univ.filter fun i : Fin (Na + Nb - 2) => ¬ (i.val ≤ 1 ∨ Na ≤ i.val),
        fklCircMatrix φ x (.add a b) i (liftB σb i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hm := (Finset.mem_filter.mp hi).2
      have hfix : liftB σb i = i := by simp [liftB, fklAddLiftB, fklAddLiftBFun, hm]
      rw [hfix]; dsimp only [fklCircMatrix, fklCloseLoop]
      simp only [show ¬ (i.val = 1 ∧ i.val = 0) by omega, ↓reduceIte, show 2 ≤ i.val by omega]
    rw [hA1, mul_one]
    let SB_sub := Finset.univ.filter fun i : Fin (Na + Nb - 2) => i.val ≤ 1 ∨ Na ≤ i.val
    let eB : Fin Nb ≃ ↑SB_sub := {
      toFun := fun v => ⟨fklAddToFullB Na Nb ha3 hb3 v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fklAddToFullB_mem Na Nb ha3 hb3 v⟩⟩
      invFun := fun i => fklAddFromB Na Nb hb3 i.1
      left_inv := fun v => fklAddFromB_toFullB Na Nb ha3 hb3 v
      right_inv := fun i => Subtype.ext (fklAddToFullB_fromB Na Nb ha3 hb3 i.1 (Finset.mem_filter.mp i.2).2)
    }
    rw [← Finset.prod_coe_sort SB_sub (fun i => fklCircMatrix φ x (.add a b) i (liftB σb i))]
    symm
    refine Fintype.prod_equiv eB _ _ fun v => ?_
    change fklCircMatrix φ x b v (σb v) =
      fklCircMatrix φ x (.add a b) (fklAddToFullB Na Nb ha3 hb3 v)
        (liftB σb (fklAddToFullB Na Nb ha3 hb3 v))
    rw [fklAddLiftB_toFullB, fklCloseLoop_eval_addB]
  have hsurv : ∀ σ : Equiv.Perm (Fin (Na + Nb - 2)),
      ∏ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (σ i) ≠ 0 →
      (∃ σa, liftA σa = σ) ∨ (∃ σb, liftB σb = σ) := by
    intro σ hnz
    have hnz_at : ∀ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (σ i) ≠ 0 := fun i hi =>
      hnz (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hσ1 : σ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
      by_contra h1
      exact hnz (fklCloseLoop_prod_eq_zero_of_row1 φ x (.add a b) σ h1)
    rcases Nat.lt_or_ge (σ ⟨0, by omega⟩).val Na with h0A | h0B
    · left
      let SA_compl : Finset (Fin (Na + Nb - 2)) := Finset.univ.filter fun u : Fin (Na + Nb - 2) => Na ≤ u.val
      have hclosed_A : ∀ u : Fin (Na + Nb - 2), u ∉ SA_compl → σ u ∉ SA_compl := by
        intro u hu
        simp only [SA_compl, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_le] at hu ⊢
        by_cases hu0 : u.val = 0
        · rw [show u = ⟨0, by omega⟩ from Fin.ext hu0]; exact h0A
        · by_cases hu1 : u.val = 1
          · rw [show u = ⟨1, by omega⟩ from Fin.ext hu1, hσ1]; simp; omega
          · rcases fklCloseLoop_entry_nonzero φ x (.add a b) u (σ u) (hnz_at u) with h10 | hloop | hop
            · omega
            · rw [← hloop.1]; exact hu
            · dsimp only [fklTemplateOpenMat] at hop
              have hpa : (fklAddProjA Na u.val).isSome = true := by simp [fklAddProjA, hu]
              cases hpau : fklAddProjA Na u.val with
              | none => rw [hpau] at hpa; simp at hpa
              | some ia =>
                  cases hpav : fklAddProjA Na (σ u).val with
                  | some _ => dsimp only [fklAddProjA] at hpav; split_ifs at hpav with hv; exact hv
                  | none =>
                      exfalso
                      have hpbu : fklAddProjB Na Nb hb3 u.val = none := by
                        dsimp only [fklAddProjB]; split_ifs with h01 hrg <;> [omega; omega; rfl]
                      rw [hpau, hpav, hpbu] at hop; simp at hop
      have hfixB : ∀ u ∈ SA_compl, σ u = u :=
        perm_fixes_invariant_subset σ SA_compl (fklRank (.add a b))
          (perm_fixes_invariant_compl σ SA_compl hclosed_A) fun u hu hne => by
            rcases fklCloseLoop_entry_nonzero φ x (.add a b) u (σ u) (hnz_at u) with h10 | hloop | hop
            · exfalso; have := (Finset.mem_filter.mp hu).2; omega
            · exact absurd hloop.1.symm hne
            · exact (fklTemplateOpenMat_props (.add a b) u (σ u) hop).2.2.2.2
      let σa_cand : Equiv.Perm (Fin Na) := {
        toFun := fun i => ⟨(σ ⟨i.val, by omega⟩).val, by
          have hu : (⟨i.val, by omega⟩ : Fin (Na + Nb - 2)) ∉ SA_compl := by simp [SA_compl]
          have hsu := hclosed_A ⟨i.val, by omega⟩ hu
          simp [SA_compl] at hsu; exact hsu⟩
        invFun := fun i => ⟨(σ.symm ⟨i.val, by omega⟩).val, by
          by_contra hge
          have hmem : (⟨(σ.symm ⟨i.val, by omega⟩).val,
              (σ.symm ⟨i.val, by omega⟩).isLt⟩ : Fin (Na + Nb - 2)) ∈ SA_compl := by
            simp [SA_compl]; omega
          have heq := congrArg Fin.val (hfixB _ hmem)
          simp at heq; omega⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp
      }
      refine ⟨σa_cand, ?_⟩
      ext i
      by_cases hi : i.val < Na
      · simp only [liftA, fklAddLiftA, fklAddLiftAFun, σa_cand, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      · have hfix_i : (liftA σa_cand) i = i := by simp [liftA, fklAddLiftA, fklAddLiftAFun, hi]
        rw [hfix_i]
        exact congrArg Fin.val (hfixB i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)).symm
    · right
      let SB_compl : Finset (Fin (Na + Nb - 2)) :=
        Finset.univ.filter fun u : Fin (Na + Nb - 2) => 2 ≤ u.val ∧ u.val < Na
      have hclosed_B : ∀ u : Fin (Na + Nb - 2), u ∉ SB_compl → σ u ∉ SB_compl := by
        intro u hu
        simp only [SB_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hu ⊢
        by_cases hu0 : u.val = 0
        · rw [show u = ⟨0, by omega⟩ from Fin.ext hu0]; intro _; exact h0B
        · by_cases hu1 : u.val = 1
          · have hσ1_val : (σ ⟨1, by omega⟩).val = 0 := congrArg Fin.val hσ1
            rw [show u = ⟨1, by omega⟩ from Fin.ext hu1]; intro _; omega
          · have hu_ge : Na ≤ u.val := hu (by omega)
            rcases fklCloseLoop_entry_nonzero φ x (.add a b) u (σ u) (hnz_at u) with h10 | hloop | hop
            · omega
            · rw [← hloop.1]; intro _; exact hu_ge
            · dsimp only [fklTemplateOpenMat] at hop
              have hpau : fklAddProjA Na u.val = none := by simp [fklAddProjA]; omega
              rw [hpau] at hop
              cases hpbv : fklAddProjB Na Nb hb3 (σ u).val with
              | none =>
                  exfalso; rw [hpbv] at hop
                  cases hpbu : fklAddProjB Na Nb hb3 u.val <;> rw [hpbu] at hop <;> simp at hop
              | some jb =>
                  dsimp only [fklAddProjB] at hpbv
                  split_ifs at hpbv with h01 hlt
                  · intro _; omega
                  · intro _; exact hlt.1
      have hfixA : ∀ u ∈ SB_compl, σ u = u :=
        perm_fixes_invariant_subset σ SB_compl (fklRank (.add a b))
          (perm_fixes_invariant_compl σ SB_compl hclosed_B) fun u hu hne => by
            rcases fklCloseLoop_entry_nonzero φ x (.add a b) u (σ u) (hnz_at u) with h10 | hloop | hop
            · exfalso; have := (Finset.mem_filter.mp hu).2; omega
            · exact absurd hloop.1.symm hne
            · exact (fklTemplateOpenMat_props (.add a b) u (σ u) hop).2.2.2.2
      have himB : ∀ u : Fin (Na + Nb - 2), u.val ≤ 1 ∨ Na ≤ u.val → (σ u).val ≤ 1 ∨ Na ≤ (σ u).val := by
        intro u hu
        have hnin : u ∉ SB_compl := by simp [SB_compl]; omega
        have hsnin := hclosed_B u hnin
        simp only [SB_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hsnin; omega
      have himB_symm : ∀ u : Fin (Na + Nb - 2), u.val ≤ 1 ∨ Na ≤ u.val →
          (σ.symm u).val ≤ 1 ∨ Na ≤ (σ.symm u).val := by
        intro u hu; by_contra hbad
        have heq := congrArg Fin.val (hfixA _ (by simp [SB_compl]; omega : σ.symm u ∈ SB_compl))
        simp at heq; omega
      let σb_cand : Equiv.Perm (Fin Nb) := {
        toFun := fun v => fklAddFromB Na Nb hb3 (σ (fklAddToFullB Na Nb ha3 hb3 v))
        invFun := fun v => fklAddFromB Na Nb hb3 (σ.symm (fklAddToFullB Na Nb ha3 hb3 v))
        left_inv := fun v => by
          dsimp only
          rw [fklAddToFullB_fromB _ _ _ _ _ (himB _ (fklAddToFullB_mem Na Nb ha3 hb3 v)),
            Equiv.symm_apply_apply, fklAddFromB_toFullB]
        right_inv := fun v => by
          dsimp only
          rw [fklAddToFullB_fromB _ _ _ _ _ (himB_symm _ (fklAddToFullB_mem Na Nb ha3 hb3 v)),
            Equiv.apply_symm_apply, fklAddFromB_toFullB]
      }
      refine ⟨σb_cand, ?_⟩
      ext i
      by_cases hi : i.val ≤ 1 ∨ Na ≤ i.val
      · simp only [liftB, fklAddLiftB, Equiv.coe_fn_mk, fklAddLiftBFun, hi, ↓reduceIte, σb_cand]
        rw [fklAddToFullB_fromB _ _ _ _ i hi,
          fklAddToFullB_fromB _ _ _ _ (σ i) (himB i hi)]
      · simp only [liftB, fklAddLiftB, Equiv.coe_fn_mk, fklAddLiftBFun, hi, ↓reduceIte]
        exact congrArg Fin.val (hfixA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)).symm
  let GoodA : Finset (Equiv.Perm (Fin Na)) := Finset.univ.filter fun σa => 2 ≤ (σa ⟨0, by omega⟩).val
  let GoodB : Finset (Equiv.Perm (Fin Nb)) := Finset.univ.filter fun σb => 2 ≤ (σb ⟨0, by omega⟩).val
  have hsumA : ∑ σa : Equiv.Perm (Fin Na), ∏ i : Fin Na, fklCircMatrix φ x a i (σa i) =
      ∑ σa ∈ GoodA, ∏ i : Fin Na, fklCircMatrix φ x a i (σa i) := by
    symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun σa _ hnot =>
      fklCloseLoop_row0_zero φ x a σa (by
        simp only [GoodA, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact Nat.le_of_lt_succ hnot)
  have hsumB : ∑ σb : Equiv.Perm (Fin Nb), ∏ i : Fin Nb, fklCircMatrix φ x b i (σb i) =
      ∑ σb ∈ GoodB, ∏ i : Fin Nb, fklCircMatrix φ x b i (σb i) := by
    symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun σb _ hnot =>
      fklCloseLoop_row0_zero φ x b σb (by
        simp only [GoodB, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact Nat.le_of_lt_succ hnot)
  let SA : Finset (Equiv.Perm (Fin (Na + Nb - 2))) := GoodA.image liftA
  let SB : Finset (Equiv.Perm (Fin (Na + Nb - 2))) := GoodB.image liftB
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]; intro σ hA hB
    obtain ⟨σa, haG, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨σb, hbG, heq⟩ := Finset.mem_image.mp hB
    have hval0 := congrArg (fun p : Equiv.Perm (Fin (Na + Nb - 2)) => (p ⟨0, by omega⟩).val) heq
    have ha2 : 2 ≤ (σa ⟨0, by omega⟩).val := (Finset.mem_filter.mp haG).2
    have hb2 : 2 ≤ (σb ⟨0, by omega⟩).val := (Finset.mem_filter.mp hbG).2
    have hlt_a : (liftA σa ⟨0, by omega⟩).val < Na := by
      simp only [liftA, fklAddLiftA, Equiv.coe_fn_mk, fklAddLiftAFun, Fin.val_mk,
        show (0 : Nat) < Na by omega, ↓reduceDIte]
      exact (σa ⟨0, by omega⟩).isLt
    have hge_b : Na ≤ (liftB σb ⟨0, by omega⟩).val := by
      have hb0 : ¬ (σb ⟨0, by omega⟩).val ≤ 1 := by omega
      have h0eq : (⟨0, by omega⟩ : Fin (Na + Nb - 2)) = fklAddToFullB Na Nb ha3 hb3 ⟨0, by omega⟩ := by
        ext; simp [fklAddToFullB]
      rw [h0eq]; change Na ≤ (liftB σb (fklAddToFullB Na Nb ha3 hb3 ⟨0, by omega⟩)).val
      rw [fklAddLiftB_toFullB]; dsimp only [fklAddToFullB]; simp only [hb0, ↓reduceDIte, Fin.val_mk]; omega
    omega
  have hsub_all : ∀ σ : Equiv.Perm (Fin (Na + Nb - 2)), σ ∉ SA ∪ SB →
      ∏ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (σ i) = 0 := by
    intro σ hnot; by_contra hnz
    have h0_ge : 2 ≤ (σ ⟨0, by omega⟩).val := by
      by_contra hlt
      exact hnz (fklCloseLoop_row0_zero φ x (.add a b) σ (by change (σ ⟨0, by omega⟩).val ≤ 1; omega))
    rcases hsurv σ hnz with ⟨σa, rfl⟩ | ⟨σb, rfl⟩
    · apply hnot; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σa, ?_, rfl⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [liftA, fklAddLiftA, Equiv.coe_fn_mk, fklAddLiftAFun, Fin.val_mk,
        show (0 : Nat) < Na by omega, ↓reduceDIte] at h0_ge
      exact h0_ge
    · apply hnot; refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σb, ?_, rfl⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h0eq : (⟨0, by omega⟩ : Fin (Na + Nb - 2)) = fklAddToFullB Na Nb ha3 hb3 ⟨0, by omega⟩ := by
        ext; simp [fklAddToFullB]
      rw [h0eq] at h0_ge
      change 2 ≤ (liftB σb (fklAddToFullB Na Nb ha3 hb3 ⟨0, by omega⟩)).val at h0_ge
      rw [fklAddLiftB_toFullB] at h0_ge
      dsimp only [fklAddToFullB] at h0_ge
      split_ifs at h0_ge with hb1
      · dsimp only at h0_ge; omega
      · omega
  have htotal : (∑ σ : Equiv.Perm (Fin (Na + Nb - 2)),
        ∏ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (σ i)) =
      ∑ σ ∈ SA ∪ SB, ∏ i : Fin (Na + Nb - 2), fklCircMatrix φ x (.add a b) i (σ i) := by
    symm; exact Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => hsub_all σ hnot
  rw [htotal, Finset.sum_union hdisj, hsumA, hsumB]
  congr 1
  · rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => fklAddLiftA_inj Na Nb hb3 h)]
    exact Finset.sum_congr rfl fun σa _ => hterm_A σa
  · rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => fklAddLiftB_inj Na Nb ha3 hb3 h)]
    exact Finset.sum_congr rfl fun σb _ => hterm_B σb

/-- **Flarup–Koiran–Lyaudet Exact Permanent Theorem:** for every algebraic formula
`C : ArithCirc F n` and ring homomorphism `φ : F →+* R`, the permanent of the closed matrix
`fklCircMatrix φ x C` equals `C.evalRing φ x`. -/
theorem fklCircMatrix_perm_eq {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R) {n : Nat}
    (x : Fin n → R) :
    ∀ C : ArithCirc F n, permMat (fklSize C) (fklCircMatrix φ x C) = C.evalRing φ x
  | .const c => by
      change permMat 3 (fklCircMatrix φ x (.const c)) = φ c
      rw [fklCirc_leaf_eval (fklCircMatrix φ x (.const c))
        (by simp [fklCircMatrix, fklCloseLoop])
        (fun j hj => by
          fin_cases j <;> simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat,
            fklTemplateOpenMat, evalOptLabel] at hj ⊢)
        (by simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat, fklTemplateOpenMat,
          evalOptLabel, ABPLabel.eval])
        (fun j hj => by
          fin_cases j <;> simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat,
            fklTemplateOpenMat, evalOptLabel] at hj ⊢)]
      simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat, fklTemplateOpenMat,
        evalOptLabel, ABPLabel.eval]
  | .var v => by
      change permMat 3 (fklCircMatrix φ x (.var v)) = x v
      rw [fklCirc_leaf_eval (fklCircMatrix φ x (.var v))
        (by simp [fklCircMatrix, fklCloseLoop])
        (fun j hj => by
          fin_cases j <;> simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat,
            fklTemplateOpenMat, evalOptLabel] at hj ⊢)
        (by simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat, fklTemplateOpenMat,
          evalOptLabel, ABPLabel.eval])
        (fun j hj => by
          fin_cases j <;> simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat,
            fklTemplateOpenMat, evalOptLabel] at hj ⊢)]
      simp [fklCircMatrix, fklCloseLoop, fklOpenMat, evalTemplateMat, fklTemplateOpenMat,
        evalOptLabel, ABPLabel.eval]
  | .add a b => fklCircMatrix_add_perm_eq φ x a b (fklCircMatrix_perm_eq φ x a) (fklCircMatrix_perm_eq φ x b)
  | .mul a b => fklCircMatrix_mul_perm_eq φ x a b (fklCircMatrix_perm_eq φ x a) (fklCircMatrix_perm_eq φ x b)

mutual
  private def bagTreeMap {m n : Nat} (f : Fin m → Fin n) : BagTree m → BagTree n
    | .node bag children => .node (bag.map f) (bagTreeMapList f children)

  private def bagTreeMapList {m n : Nat} (f : Fin m → Fin n) : List (BagTree m) → List (BagTree n)
    | [] => []
    | c :: cs => bagTreeMap f c :: bagTreeMapList f cs
end

private theorem bagTreeMapList_eq {m n : Nat} (f : Fin m → Fin n) :
    ∀ cs : List (BagTree m), bagTreeMapList f cs = cs.map (bagTreeMap f)
  | [] => rfl
  | c :: cs => by simp [bagTreeMapList, bagTreeMapList_eq f cs]

private theorem bagTreeMap_bag {m n : Nat} (f : Fin m → Fin n) :
    ∀ t : BagTree m, (bagTreeMap f t).bag = t.bag.map f
  | .node _ _ => rfl

private theorem allBags_bagTreeMap {m n : Nat} (f : Fin m → Fin n) :
    ∀ t : BagTree m, (bagTreeMap f t).allBags = t.allBags.map (List.map f)
  | .node bag children => by
      rw [BagTree.allBags_node, bagTreeMap, bagTreeMapList_eq, BagTree.allBags_node]
      simp only [List.map_cons, List.flatMap_map]
      congr 1
      have hcs : ∀ c ∈ children, (bagTreeMap f c).allBags = c.allBags.map (List.map f) :=
        fun c hc =>
          have _ : c.treeSize < (BagTree.node bag children).treeSize := BagTree.treeSize_lt_of_mem hc
          allBags_bagTreeMap f c
      clear allBags_bagTreeMap
      induction children with
      | nil => rfl
      | cons c cs ih =>
          simp only [List.flatMap_cons, List.map_append]
          rw [hcs c List.mem_cons_self, ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
termination_by t => t.treeSize

private theorem hasVert_bagTreeMap_iff {m n : Nat} (f : Fin m → Fin n)
    (t : BagTree m) (w : Fin n) :
    (bagTreeMap f t).hasVert w = true ↔ ∃ v : Fin m, t.hasVert v = true ∧ f v = w := by
  rw [BagTree.hasVert_iff_mem_allBags, allBags_bagTreeMap]
  constructor
  · rintro ⟨b', hb', hw⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ⟨v, (BagTree.hasVert_iff_mem_allBags v t).mpr ⟨b, hb, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, hb, hvb⟩ := (BagTree.hasVert_iff_mem_allBags v t).mp hv
    exact ⟨b.map f, List.mem_map.mpr ⟨b, hb, rfl⟩, List.mem_map.mpr ⟨v, hvb, rfl⟩⟩

private theorem localRI_bagTreeMap_of_inj {m n : Nat} (f : Fin m → Fin n)
    (hinj : Function.Injective f) (t : BagTree m)
    (hri : ∀ v : Fin m, t.LocalRI v) (w : Fin n) : (bagTreeMap f t).LocalRI w := by
  cases t with
  | node bag children =>
      dsimp only [bagTreeMap]
      rw [bagTreeMapList_eq, BagTree.localRI_node]
      refine ⟨fun c' hc' => ?_, fun c' hc' hw_bag hc'_has => ?_, fun i j hi hj hne hi_v hj_v => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        exact localRI_bagTreeMap_of_inj f hinj c (fun v =>
          ((BagTree.localRI_node v bag children).mp (hri v)).1 c hc) w
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨v, hvb, rfl⟩ := List.mem_map.mp hw_bag
        obtain ⟨v', hv'_c, hfeq⟩ := (hasVert_bagTreeMap_iff f c (f v)).mp hc'_has
        have hv_eq : v' = v := hinj hfeq
        rw [hv_eq] at hv'_c
        rw [bagTreeMap_bag]
        exact List.mem_map.mpr ⟨v, ((BagTree.localRI_node v bag children).mp (hri v)).2.1 c hc hvb hv'_c, rfl⟩
      · rw [List.length_map] at hi hj
        rw [List.getElem_map] at hi_v hj_v
        obtain ⟨vi, hvi, rfl⟩ := (hasVert_bagTreeMap_iff f children[i] w).mp hi_v
        obtain ⟨vj, hvj, hfeq⟩ := (hasVert_bagTreeMap_iff f children[j] (f vi)).mp hj_v
        obtain rfl := hinj hfeq.symm
        exact List.mem_map.mpr ⟨vi, ((BagTree.localRI_node vi bag children).mp (hri vi)).2.2 i j hi hj hne hvi hvj, rfl⟩

private def bag3 : BagTree 3 :=
  .node [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] []

/-- Explicit series-parallel `BagTree` of width `≤ 2` for `fklTemplateMatrix C` (containing
`0` and `1` in its root bag). -/
def fklBagTree {F : Type} {n : Nat} : (C : ArithCirc F n) → BagTree (fklSize C)
  | .const _ => bag3
  | .var _   => bag3
  | .add a b =>
      have ha3 := (fklSize_bounds a).1
      have hb3 := (fklSize_bounds b).1
      .node [⟨0, show 0 < fklSize (.add a b) by rw [fklSize]; omega⟩,
             ⟨1, show 1 < fklSize (.add a b) by rw [fklSize]; omega⟩]
        [bagTreeMap (fklAddToFullA (fklSize a) (fklSize b) hb3) (fklBagTree a),
         bagTreeMap (fklAddToFullB (fklSize a) (fklSize b) ha3 hb3) (fklBagTree b)]
  | .mul a b =>
      have ha3 := (fklSize_bounds a).1
      have hb3 := (fklSize_bounds b).1
      .node [⟨0, show 0 < fklSize (.mul a b) by rw [fklSize]; omega⟩,
             ⟨2, show 2 < fklSize (.mul a b) by rw [fklSize]; omega⟩,
             ⟨1, show 1 < fklSize (.mul a b) by rw [fklSize]; omega⟩]
        [bagTreeMap (fklMulToFullA (fklSize a) (fklSize b) ha3 hb3) (fklBagTree a),
         bagTreeMap (fklMulToFullB (fklSize a) (fklSize b) ha3 hb3) (fklBagTree b)]

private theorem fklBagTree_root_endpoints {F : Type} {n : Nat} :
    ∀ C : ArithCirc F n,
      (⟨0, Nat.lt_of_lt_of_le (by omega) (fklSize_bounds C).1⟩ ∈ (fklBagTree C).bag ∧
       ⟨1, Nat.lt_of_lt_of_le (by omega) (fklSize_bounds C).1⟩ ∈ (fklBagTree C).bag)
  | .const _ => by rw [fklBagTree, bag3]; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | .var _   => by rw [fklBagTree, bag3]; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | .add _ _ => by rw [fklBagTree]; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | .mul _ _ => by
      rw [fklBagTree]
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem fklBagTree_maxBagCard_le_three {F : Type} {n : Nat} (C : ArithCirc F n) :
    (fklBagTree C).maxBagCard ≤ 3 := by
  have hleaf : ∀ b ∈ bag3.allBags, b.length ≤ 3 := fun b hb => by
    dsimp only [bag3] at hb; rw [BagTree.allBags_node] at hb; simp only [List.flatMap_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]; simp
  have hall : ∀ (C' : ArithCirc F n), ∀ b ∈ (fklBagTree C').allBags, b.length ≤ 3 := by
    intro C'
    induction C' with
    | const _ => exact hleaf
    | var _   => exact hleaf
    | add a b iha ihb =>
        intro bag hbag; revert bag; dsimp only [fklSize, fklBagTree]; intro bag hbag
        rw [BagTree.allBags_node] at hbag
        rcases List.mem_cons.mp hbag with rfl | hmem
        · simp
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
            allBags_bagTreeMap, List.mem_map] at hmem
          rcases hmem with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩ <;> [exact (List.length_map _).trans_le (iha b' hb');
            exact (List.length_map _).trans_le (ihb b' hb')]
    | mul a b iha ihb =>
        intro bag hbag; revert bag; dsimp only [fklSize, fklBagTree]; intro bag hbag
        rw [BagTree.allBags_node] at hbag
        rcases List.mem_cons.mp hbag with rfl | hmem
        · simp
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
            allBags_bagTreeMap, List.mem_map] at hmem
          rcases hmem with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩ <;> [exact (List.length_map _).trans_le (iha b' hb');
            exact (List.length_map _).trans_le (ihb b' hb')]
  exact BagTree.maxBagCard_le_of_allBags 3 (fklBagTree C) fun bag hbag =>
    (length_dedupLits_le bag).trans (hall C bag hbag)

private theorem bag3_hasVert : ∀ v : Fin 3, bag3.hasVert v = true := by decide
private theorem bag3_localRI (v : Fin 3) : bag3.LocalRI v := by
  rw [bag3, BagTree.localRI_node]
  refine ⟨?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ _ hi; cases hi

private theorem fklTemplateMatrix_of_open {F : Type} [One F] {n : Nat} (C : ArithCirc F n)
    {i j : Fin (fklSize C)} (h : (fklTemplateOpenMat C i j).isSome = true) :
    (fklTemplateMatrix C i j).isSome = true := by
  have hp := fklTemplateOpenMat_props C i j h
  dsimp only [fklTemplateMatrix, fklTemplateCloseLoop]
  simp only [show ¬ (i.val = 1 ∧ j.val = 0) from fun h10 => hp.2.1 h10.1,
    show ¬ i.val = j.val from fun heq => hp.2.2.2.1 (Fin.ext heq), ↓reduceIte]
  exact h

private theorem fklAddToFullB_of_projB (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb)
    (u : Fin (Na + Nb - 2)) (ib : Fin Nb) (h : fklAddProjB Na Nb hNb u.val = some ib) :
    fklAddToFullB Na Nb hNa hNb ib = u := by
  rcases fklAddProjB_eq_some h with ⟨h01, hval⟩ | ⟨hge, _, hval⟩
  · ext; dsimp only [fklAddToFullB]; simp only [hval, h01, ↓reduceDIte]
  · ext; dsimp only [fklAddToFullB]
    have hnot1 : ¬ ib.val ≤ 1 := by omega
    simp only [hnot1, ↓reduceDIte]; omega

private theorem fklMulToFullA_of_projA (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb)
    (u : Fin (Na + Nb - 1)) (ia : Fin Na) (h : fklMulProjA Na hNa u.val = some ia) :
    fklMulToFullA Na Nb hNa hNb ia = u := by
  rcases fklMulProjA_eq_some h with ⟨h0, hval⟩ | ⟨h2, hval⟩ | ⟨h3, _, hval⟩
  · ext; dsimp only [fklMulToFullA]; simp only [hval, ↓reduceIte]; omega
  · ext; dsimp only [fklMulToFullA]; simp only [hval, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]; omega
  · ext; dsimp only [fklMulToFullA]
    have hn0 : ¬ ia.val = 0 := by omega
    have hn1 : ¬ ia.val = 1 := by omega
    simp only [hn0, hn1, ↓reduceIte]; omega

private theorem fklMulToFullB_of_projB (Na Nb : Nat) (hNa : 3 ≤ Na) (hNb : 3 ≤ Nb)
    (u : Fin (Na + Nb - 1)) (ib : Fin Nb) (h : fklMulProjB Na Nb hNb u.val = some ib) :
    fklMulToFullB Na Nb hNa hNb ib = u := by
  rcases fklMulProjB_eq_some h with ⟨h2, hval⟩ | ⟨h1, hval⟩ | ⟨hge, _, hval⟩
  · ext; dsimp only [fklMulToFullB]; simp only [hval, ↓reduceIte]; omega
  · ext; dsimp only [fklMulToFullB]; simp only [hval, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]; omega
  · ext; dsimp only [fklMulToFullB]
    have hn0 : ¬ ib.val = 0 := by omega
    have hn1 : ¬ ib.val = 1 := by omega
    simp only [hn0, hn1, ↓reduceIte]; omega

private theorem fklBagTree_props {F : Type} [One F] {n : Nat} :
    ∀ C : ArithCirc F n,
      (∀ v : Fin (fklSize C), (fklBagTree C).hasVert v = true) ∧
      (∀ v : Fin (fklSize C), (fklBagTree C).LocalRI v) ∧
      (∀ i j : Fin (fklSize C), ((fklTemplateMatrix C i j).isSome = true ∨
        (fklTemplateMatrix C j i).isSome = true) →
        ∃ bag ∈ (fklBagTree C).allBags, i ∈ bag ∧ j ∈ bag)
  | .const _ => by
      dsimp only [fklSize, fklBagTree]
      refine ⟨fun v => bag3_hasVert v, fun v => bag3_localRI v,
        fun i j _ => ⟨[(0 : Fin 3), 1, 2],
          by dsimp only [bag3]; rw [BagTree.allBags_node]; exact List.mem_cons_self,
          (by decide : ∀ x : Fin 3, x ∈ [(0 : Fin 3), 1, 2]) i,
          (by decide : ∀ x : Fin 3, x ∈ [(0 : Fin 3), 1, 2]) j⟩⟩
  | .var _ => by
      dsimp only [fklSize, fklBagTree]
      refine ⟨fun w => bag3_hasVert w, fun w => bag3_localRI w,
        fun i j _ => ⟨[(0 : Fin 3), 1, 2],
          by dsimp only [bag3]; rw [BagTree.allBags_node]; exact List.mem_cons_self,
          (by decide : ∀ x : Fin 3, x ∈ [(0 : Fin 3), 1, 2]) i,
          (by decide : ∀ x : Fin 3, x ∈ [(0 : Fin 3), 1, 2]) j⟩⟩
  | .add a b => by
      have ha3 := (fklSize_bounds a).1
      have hb3 := (fklSize_bounds b).1
      obtain ⟨hva, hria, hea⟩ := fklBagTree_props a
      obtain ⟨hvb, hrib, heb⟩ := fklBagTree_props b
      have hepa := fklBagTree_root_endpoints a
      have hepb := fklBagTree_root_endpoints b
      dsimp only [fklSize]
      let fA : Fin (fklSize a) → Fin (fklSize a + fklSize b - 2) := fklAddToFullA (fklSize a) (fklSize b) hb3
      let fB : Fin (fklSize b) → Fin (fklSize a + fklSize b - 2) := fklAddToFullB (fklSize a) (fklSize b) ha3 hb3
      let tA : BagTree (fklSize a + fklSize b - 2) := bagTreeMap fA (fklBagTree a)
      let tB : BagTree (fklSize a + fklSize b - 2) := bagTreeMap fB (fklBagTree b)
      have hvert : ∀ v : Fin (fklSize a + fklSize b - 2), (fklBagTree (.add a b)).hasVert v = true := by
        intro v
        dsimp only [fklBagTree]; dsimp only [fklSize]; rw [BagTree.hasVert_node, Bool.or_eq_true]
        right; rw [List.any_eq_true]
        by_cases hv : v.val < fklSize a
        · refine ⟨tA, List.mem_cons_self, (hasVert_bagTreeMap_iff fA (fklBagTree a) v).mpr
            ⟨⟨v.val, hv⟩, hva _, rfl⟩⟩
        · have hv_lt : v.val < fklSize a + fklSize b - 2 := v.isLt
          refine ⟨tB, List.mem_cons_of_mem _ List.mem_cons_self,
            (hasVert_bagTreeMap_iff fB (fklBagTree b) v).mpr ⟨⟨v.val - fklSize a + 2, by omega⟩, hvb _, ?_⟩⟩
          exact Fin.ext (by
            dsimp only [fB, fklAddToFullB]
            simp only [show ¬ v.val - fklSize a + 2 ≤ 1 by omega, ↓reduceDIte]
            omega)
      refine ⟨hvert, fun v => ?_, fun i j hij => ?_⟩
      · dsimp only [fklBagTree]; dsimp only [fklSize]; rw [BagTree.localRI_node]
        refine ⟨fun c hc => ?_, fun c hc hv_bag hc_has => ?_, fun idx1 idx2 h1 h2 hne hv1 hv2 => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact localRI_bagTreeMap_of_inj fA (fklAddToFullA_inj _ _ hb3) (fklBagTree a) hria v
          · obtain rfl := List.mem_singleton.mp hc'
            exact localRI_bagTreeMap_of_inj fB (fklAddToFullB_inj _ _ ha3 hb3) (fklBagTree b) hrib v
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_bag
          rcases List.mem_cons.mp hc with rfl | hc'
          · change v ∈ tA.bag; rw [bagTreeMap_bag, List.mem_map]
            rcases hv_bag with rfl | rfl
            · exact ⟨⟨0, by omega⟩, hepa.1, rfl⟩
            · exact ⟨⟨1, by omega⟩, hepa.2, rfl⟩
          · obtain rfl := List.mem_singleton.mp hc'
            change v ∈ tB.bag; rw [bagTreeMap_bag, List.mem_map]
            rcases hv_bag with rfl | rfl
            · exact ⟨⟨0, by omega⟩, hepb.1, rfl⟩
            · exact ⟨⟨1, by omega⟩, hepb.2, rfl⟩
        · have hv_both : tA.hasVert v = true ∧ tB.hasVert v = true := by
            have h1' : idx1 < 2 := h1
            have h2' : idx2 < 2 := h2
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1' with h10 | h11
            · obtain rfl : idx1 = 0 := by omega
              obtain rfl : idx2 = 1 := by omega
              exact ⟨hv1, hv2⟩
            · obtain rfl : idx1 = 1 := by omega
              obtain rfl : idx2 = 0 := by omega
              exact ⟨hv2, hv1⟩
          obtain ⟨va, _, hva_eq⟩ := (hasVert_bagTreeMap_iff fA (fklBagTree a) v).mp hv_both.1
          obtain ⟨vb, _, hvb_eq⟩ := (hasVert_bagTreeMap_iff fB (fklBagTree b) v).mp hv_both.2
          have hv01 : v.val ≤ 1 := by
            have hva_lt := va.isLt; have hvb_lt := vb.isLt
            have hv_eq := congrArg Fin.val hvb_eq.symm
            have hval := congrArg Fin.val (hva_eq.trans hvb_eq.symm)
            dsimp only [fA, fB, fklAddToFullA, fklAddToFullB] at hv_eq hval
            split_ifs at hv_eq hval <;> dsimp only at hv_eq hval <;> omega
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv01 with hv0 | hv1'
          · left; exact Fin.ext hv0
          · right; exact Fin.ext hv1'
      · have step : ∀ u w : Fin (fklSize a + fklSize b - 2),
            (fklTemplateMatrix (.add a b) u w).isSome = true →
            ∃ bag ∈ (fklBagTree (.add a b)).allBags, u ∈ bag ∧ w ∈ bag := by
          intro u w huw
          dsimp only [fklBagTree]
          dsimp only [fklSize]
          rw [BagTree.allBags_node]
          dsimp only [fklTemplateMatrix, fklTemplateCloseLoop] at huw
          split_ifs at huw with h10 huw_eq h2
          · refine ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], List.mem_cons_self, ?_, ?_⟩
            · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (Fin.ext h10.1))
            · exact List.mem_cons.mpr (Or.inl (Fin.ext h10.2))
          · obtain rfl : u = w := Fin.ext huw_eq
            obtain ⟨bag, hbag, hub⟩ := (BagTree.hasVert_iff_mem_allBags u (fklBagTree (.add a b))).mp (hvert u)
            dsimp only [fklBagTree, fklSize] at hbag; rw [BagTree.allBags_node] at hbag
            exact ⟨bag, hbag, hub, hub⟩
          · simp at huw
          · rcases fklTemplateOpenMat_add_cases huw with ⟨ia, ja, hpa_u, hpa_w, hop⟩ | ⟨ib, jb, hpb_u, hpb_w, hop⟩
            · obtain ⟨bag, hbag, hu_b, hw_b⟩ := hea ia ja (Or.inl (fklTemplateMatrix_of_open a hop))
              obtain ⟨_, rfl⟩ := fklAddProjA_eq_some hpa_u
              obtain ⟨_, rfl⟩ := fklAddProjA_eq_some hpa_w
              refine ⟨bag.map fA, List.mem_cons_of_mem _ (by
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
                left; rw [allBags_bagTreeMap, List.mem_map]; exact ⟨bag, hbag, rfl⟩),
                List.mem_map.mpr ⟨_, hu_b, Fin.ext rfl⟩, List.mem_map.mpr ⟨_, hw_b, Fin.ext rfl⟩⟩
            · obtain ⟨bag, hbag, hu_b, hw_b⟩ := heb ib jb (Or.inl (fklTemplateMatrix_of_open b hop))
              refine ⟨bag.map fB, List.mem_cons_of_mem _ (by
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
                right; rw [allBags_bagTreeMap, List.mem_map]; exact ⟨bag, hbag, rfl⟩),
                List.mem_map.mpr ⟨ib, hu_b, fklAddToFullB_of_projB _ _ ha3 hb3 u ib hpb_u⟩,
                List.mem_map.mpr ⟨jb, hw_b, fklAddToFullB_of_projB _ _ ha3 hb3 w jb hpb_w⟩⟩
        rcases hij with h1 | h2
        · exact step i j h1
        · obtain ⟨bag, hbag, hj, hi⟩ := step j i h2; exact ⟨bag, hbag, hi, hj⟩
  | .mul a b => by
      have ha3 := (fklSize_bounds a).1
      have hb3 := (fklSize_bounds b).1
      obtain ⟨hva, hria, hea⟩ := fklBagTree_props a
      obtain ⟨hvb, hrib, heb⟩ := fklBagTree_props b
      have hepa := fklBagTree_root_endpoints a
      have hepb := fklBagTree_root_endpoints b
      dsimp only [fklSize]
      let fA : Fin (fklSize a) → Fin (fklSize a + fklSize b - 1) := fklMulToFullA (fklSize a) (fklSize b) ha3 hb3
      let fB : Fin (fklSize b) → Fin (fklSize a + fklSize b - 1) := fklMulToFullB (fklSize a) (fklSize b) ha3 hb3
      let tA : BagTree (fklSize a + fklSize b - 1) := bagTreeMap fA (fklBagTree a)
      let tB : BagTree (fklSize a + fklSize b - 1) := bagTreeMap fB (fklBagTree b)
      have hvert : ∀ v : Fin (fklSize a + fklSize b - 1), (fklBagTree (.mul a b)).hasVert v = true := by
        intro v
        dsimp only [fklBagTree]; dsimp only [fklSize]; rw [BagTree.hasVert_node, Bool.or_eq_true]
        by_cases hv : v.val ≤ 2
        · left; dsimp only [memBool]
          refine List.any_eq_true.mpr ⟨v, ?_, decide_eq_true rfl⟩
          rcases (show v.val = 0 ∨ v.val = 2 ∨ v.val = 1 by omega) with h | h | h
          · exact List.mem_cons.mpr (Or.inl (Fin.ext h))
          · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (Fin.ext h)))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr (Fin.ext h)))
        · right; rw [List.any_eq_true]
          have hv_lt : v.val < fklSize a + fklSize b - 1 := v.isLt
          by_cases hvA : v.val ≤ fklSize a
          · refine ⟨tA, List.mem_cons_self, (hasVert_bagTreeMap_iff fA (fklBagTree a) v).mpr
              ⟨⟨v.val - 1, by omega⟩, hva _, ?_⟩⟩
            ext; dsimp only [fA, fklMulToFullA]; split_ifs <;> dsimp only <;> omega
          · refine ⟨tB, List.mem_cons_of_mem _ List.mem_cons_self,
              (hasVert_bagTreeMap_iff fB (fklBagTree b) v).mpr ⟨⟨v.val - fklSize a + 1, by omega⟩, hvb _, ?_⟩⟩
            have hne0 : v.val - fklSize a + 1 ≠ 0 := by omega
            have hne1 : v.val - fklSize a + 1 ≠ 1 := by omega
            ext; dsimp only [fB, fklMulToFullB]
            simp only [hne0, hne1, ↓reduceIte, Fin.val_mk]; omega
      refine ⟨hvert, fun v => ?_, fun i j hij => ?_⟩
      · dsimp only [fklBagTree]; dsimp only [fklSize]; rw [BagTree.localRI_node]
        refine ⟨fun c hc => ?_, fun c hc hv_bag hc_has => ?_, fun idx1 idx2 h1 h2 hne hv1 hv2 => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact localRI_bagTreeMap_of_inj fA (fklMulToFullA_inj _ _ ha3 hb3) (fklBagTree a) hria v
          · obtain rfl := List.mem_singleton.mp hc'
            exact localRI_bagTreeMap_of_inj fB (fklMulToFullB_inj _ _ ha3 hb3) (fklBagTree b) hrib v
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_bag
          rcases List.mem_cons.mp hc with rfl | hc'
          · change v ∈ tA.bag; rw [bagTreeMap_bag, List.mem_map]
            rcases hv_bag with rfl | rfl | rfl
            · exact ⟨⟨0, by omega⟩, hepa.1, rfl⟩
            · exact ⟨⟨1, by omega⟩, hepa.2, rfl⟩
            · obtain ⟨va, _, hva_eq⟩ := (hasVert_bagTreeMap_iff fA (fklBagTree a) _).mp hc_has
              exfalso; dsimp only [fA, fklMulToFullA] at hva_eq
              have hval := congrArg Fin.val hva_eq
              split_ifs at hval <;> dsimp only at hval <;> omega
          · obtain rfl := List.mem_singleton.mp hc'
            change v ∈ tB.bag; rw [bagTreeMap_bag, List.mem_map]
            rcases hv_bag with rfl | rfl | rfl
            · obtain ⟨vb, _, hvb_eq⟩ := (hasVert_bagTreeMap_iff fB (fklBagTree b) _).mp hc_has
              exfalso; dsimp only [fB, fklMulToFullB] at hvb_eq
              have hval := congrArg Fin.val hvb_eq
              split_ifs at hval; dsimp only at hval; omega
            · exact ⟨⟨0, by omega⟩, hepb.1, rfl⟩
            · exact ⟨⟨1, by omega⟩, hepb.2, rfl⟩
        · have hv_both : tA.hasVert v = true ∧ tB.hasVert v = true := by
            have h1' : idx1 < 2 := h1
            have h2' : idx2 < 2 := h2
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1' with h10 | h11
            · obtain rfl : idx1 = 0 := by omega
              obtain rfl : idx2 = 1 := by omega
              exact ⟨hv1, hv2⟩
            · obtain rfl : idx1 = 1 := by omega
              obtain rfl : idx2 = 0 := by omega
              exact ⟨hv2, hv1⟩
          obtain ⟨va, _, hva_eq⟩ := (hasVert_bagTreeMap_iff fA (fklBagTree a) v).mp hv_both.1
          obtain ⟨vb, _, hvb_eq⟩ := (hasVert_bagTreeMap_iff fB (fklBagTree b) v).mp hv_both.2
          have hv2 : v.val = 2 := by
            have hva_lt := va.isLt; have hvb_lt := vb.isLt
            have hv_eq := congrArg Fin.val hvb_eq.symm
            have hval := congrArg Fin.val (hva_eq.trans hvb_eq.symm)
            dsimp only [fA, fB, fklMulToFullA, fklMulToFullB] at hv_eq hval
            split_ifs at hv_eq hval <;> dsimp only at hv_eq hval <;> omega
          exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (Fin.ext hv2)))
      · have step : ∀ u w : Fin (fklSize a + fklSize b - 1),
            (fklTemplateMatrix (.mul a b) u w).isSome = true →
            ∃ bag ∈ (fklBagTree (.mul a b)).allBags, u ∈ bag ∧ w ∈ bag := by
          intro u w huw
          dsimp only [fklBagTree]
          dsimp only [fklSize]
          rw [BagTree.allBags_node]
          dsimp only [fklTemplateMatrix, fklTemplateCloseLoop] at huw
          split_ifs at huw with h10 huw_eq h2
          · have h2lt : 2 < fklSize a + fklSize b - 1 := by omega
            refine ⟨[⟨0, by omega⟩, ⟨2, h2lt⟩, ⟨1, by omega⟩],
              List.mem_cons_self, ?_, ?_⟩
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr (Fin.ext h10.1)))
            · exact List.mem_cons.mpr (Or.inl (Fin.ext h10.2))
          · obtain rfl : u = w := Fin.ext huw_eq
            obtain ⟨bag, hbag, hub⟩ := (BagTree.hasVert_iff_mem_allBags u (fklBagTree (.mul a b))).mp (hvert u)
            dsimp only [fklBagTree, fklSize] at hbag; rw [BagTree.allBags_node] at hbag
            exact ⟨bag, hbag, hub, hub⟩
          · simp at huw
          · rcases fklTemplateOpenMat_mul_cases huw with ⟨ia, ja, hpa_u, hpa_w, _, hop⟩ | ⟨ib, jb, hpb_u, hpb_w, hop⟩
            · obtain ⟨bag, hbag, hu_b, hw_b⟩ := hea ia ja (Or.inl (fklTemplateMatrix_of_open a hop))
              refine ⟨bag.map fA, List.mem_cons_of_mem _ (by
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
                left; rw [allBags_bagTreeMap, List.mem_map]; exact ⟨bag, hbag, rfl⟩),
                List.mem_map.mpr ⟨ia, hu_b, fklMulToFullA_of_projA _ _ ha3 hb3 u ia hpa_u⟩,
                List.mem_map.mpr ⟨ja, hw_b, fklMulToFullA_of_projA _ _ ha3 hb3 w ja hpa_w⟩⟩
            · obtain ⟨bag, hbag, hu_b, hw_b⟩ := heb ib jb (Or.inl (fklTemplateMatrix_of_open b hop))
              refine ⟨bag.map fB, List.mem_cons_of_mem _ (by
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
                right; rw [allBags_bagTreeMap, List.mem_map]; exact ⟨bag, hbag, rfl⟩),
                List.mem_map.mpr ⟨ib, hu_b, fklMulToFullB_of_projB _ _ ha3 hb3 u ib hpb_u⟩,
                List.mem_map.mpr ⟨jb, hw_b, fklMulToFullB_of_projB _ _ ha3 hb3 w jb hpb_w⟩⟩
        rcases hij with h1 | h2
        · exact step i j h1
        · obtain ⟨bag, hbag, hj, hi⟩ := step j i h2; exact ⟨bag, hbag, hi, hj⟩

/-- Structural treewidth `≤ 2` for `templateSupportGraph (fklTemplateMatrix C)` and every
specialization `fklCircMatrix φ x C`. -/
theorem fklTemplateMatrix_tw_le_two {F : Type} [One F] {n : Nat} (C : ArithCirc F n) :
    HasTreeWidth (tseitinToHypergraph (templateSupportGraph (fklTemplateMatrix C))) 2 := by
  obtain ⟨hv, hri, he⟩ := fklBagTree_props C
  refine ⟨⟨fklBagTree C, hv, ?_, hri⟩, ?_⟩
  · intro e
    let G := templateSupportGraph (fklTemplateMatrix C)
    let H := tseitinToHypergraph G
    have hmem := (List.mem_filter.mp (List.getElem_mem e.isLt)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    let u := (G.endpoints e).1; let w := (G.endpoints e).2
    obtain ⟨bag, hbag, hu, hw⟩ := he u w ((Bool.or_eq_true _ _).mp hmem.2)
    have hcov_bag : (H.incVerts e).all (fun v => memBool v bag) = true := by
      rw [List.all_eq_true]
      intro v hv_inc
      rw [FiniteHypergraph.incVerts, mem_canonSubset] at hv_inc
      simp only [H, tseitinToHypergraph, Bool.or_eq_true, decide_eq_true_eq] at hv_inc
      dsimp only [memBool]
      rcases hv_inc with rfl | rfl
      · have hu' : (G.endpoints e).1 = u := rfl
        exact List.any_eq_true.mpr ⟨u, hu, by simp [hu']; rfl⟩
      · have hw' : (G.endpoints e).2 = w := rfl
        exact List.any_eq_true.mpr ⟨w, hw, by simp [hw']; rfl⟩
    exact bagTree_coversHyperedge_of_allBags e bag (fklBagTree C) hbag hcov_bag
  · dsimp only [TreeDecomp.width]
    have hm := fklBagTree_maxBagCard_le_three C
    change (fklBagTree C).maxBagCard - 1 ≤ 2
    omega

/-- Semantic matrix treewidth `≤ 2` for `fklCircMatrix φ x C` over every ring `R`. -/
theorem fklCircMatrix_tw_le_two {F R : Type} [CommRing F] [CommRing R] [DecidableEq R]
    (φ : F →+* R) {n : Nat} (x : Fin n → R) (C : ArithCirc F n) :
    MatrixHasTreeWidth (fklCircMatrix φ x C) 2 := by
  rw [← evalTemplateMat_fklTemplateMatrix φ x C]
  exact matrixHasTreeWidth_of_template φ x (fklTemplateMatrix C) (fklTemplateMatrix_tw_le_two C)

/-- **`per(tw ≤ k)` (`HasBoundedTwPermFamily R k P`):**
Polynomial families computed as the permanent of a polynomial-size family of `N_n × N_n`
template matrices (`Option (ABPLabel R (P.numVars n))`) whose off-diagonal support graph has
treewidth at most `k`. -/
def HasBoundedTwPermFamily (R : Type) [CommRing R] (k : Nat)
    (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (N : Nat → Nat)
    (M : (n : Nat) → Fin (N n) → Fin (N n) → Option (ABPLabel R (P.numVars n)))
    (cs ks : Nat),
    (∀ n : Nat, 1 ≤ N n ∧ N n ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, HasTreeWidth (tseitinToHypergraph (templateSupportGraph (M n))) k) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      permMat (N n) (evalTemplateMat ι x (M n)) = P.evalHom ι n x)

/-- **`VF ⊆ per(tw ≤ 2)`:** every algebraic formula family over `R` belongs to
`HasBoundedTwPermFamily R 2 P`. -/
theorem inVF_subset_boundedTwTwoPerm {R : Type} [CommRing R]
    {P : PNP.IdealProofSystem.PolyFamily R} (hvf : InVF R P) :
    HasBoundedTwPermFamily R 2 P := by
  obtain ⟨hv, F, cs, ks, hsz, hev⟩ := hvf
  refine ⟨hv, fun n => fklSize (F n), fun n => fklTemplateMatrix (F n), 3 * cs, ks, ?_, ?_, ?_⟩
  · intro n
    have hb := fklSize_bounds (F n)
    refine ⟨Nat.le_trans (by decide) hb.1, hb.2.trans ?_⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 (hsz n)
  · intro n
    exact fklTemplateMatrix_tw_le_two (F n)
  · intro S _ ι n x
    rw [evalTemplateMat_fklTemplateMatrix ι x (F n), fklCircMatrix_perm_eq ι x (F n), hev ι n x]

/-- Concrete `7 × 7` sparse matrix encoding `(x₀ + x₁)(x₂ + x₃) + x₄` (vertices `0 = s`, `3 = mid`,
`6 = t`, `1, 2` for `x₀, x₁`, `4, 5` for `x₂, x₃`, and direct edge `0 → 6` for `x₄`). -/
def fkl7WitnessMat {R : Type} [CommRing R] (x : Fin 5 → R) : Fin 7 → Fin 7 → R := fun i j =>
  match i.val, j.val with
  | 6, 0 => 1 | 0, 6 => x 4 | 0, 1 => x 0 | 1, 3 => 1 | 1, 1 => 1
  | 0, 2 => x 1 | 2, 3 => 1 | 2, 2 => 1 | 3, 4 => x 2 | 4, 6 => 1
  | 4, 4 => 1 | 3, 5 => x 3 | 5, 6 => 1 | 5, 5 => 1 | 3, 3 => 1
  | _, _ => 0

private def fkl7Supp (i j : Fin 7) : Bool :=
  match i.val, j.val with
  | 6, 0 | 0, 6 | 0, 1 | 1, 3 | 1, 1 | 0, 2 | 2, 3 | 2, 2
  | 3, 4 | 4, 6 | 4, 4 | 3, 5 | 5, 6 | 5, 5 | 3, 3 => true
  | _, _ => false

private def p06  : Equiv.Perm (Fin 7) := ⟨![6, 1, 2, 3, 4, 5, 0], ![6, 1, 2, 3, 4, 5, 0], by decide, by decide⟩
private def p014 : Equiv.Perm (Fin 7) := ⟨![1, 3, 2, 4, 6, 5, 0], ![6, 0, 2, 1, 3, 5, 4], by decide, by decide⟩
private def p015 : Equiv.Perm (Fin 7) := ⟨![1, 3, 2, 5, 4, 6, 0], ![6, 0, 2, 1, 4, 3, 5], by decide, by decide⟩
private def p024 : Equiv.Perm (Fin 7) := ⟨![2, 1, 3, 4, 6, 5, 0], ![6, 1, 0, 2, 3, 5, 4], by decide, by decide⟩
private def p025 : Equiv.Perm (Fin 7) := ⟨![2, 1, 3, 5, 4, 6, 0], ![6, 1, 0, 2, 4, 3, 5], by decide, by decide⟩

private theorem fkl7Supp_r6 : ∀ j : Fin 7, fkl7Supp 6 j = true → j = 0 := by decide
private theorem fkl7Supp_r0 : ∀ j : Fin 7, fkl7Supp 0 j = true → j = 1 ∨ j = 2 ∨ j = 6 := by decide
private theorem fkl7Supp_r1 : ∀ j : Fin 7, fkl7Supp 1 j = true → j = 1 ∨ j = 3 := by decide
private theorem fkl7Supp_r2 : ∀ j : Fin 7, fkl7Supp 2 j = true → j = 2 ∨ j = 3 := by decide
private theorem fkl7Supp_r3 : ∀ j : Fin 7, fkl7Supp 3 j = true → j = 3 ∨ j = 4 ∨ j = 5 := by decide
private theorem fkl7Supp_r4 : ∀ j : Fin 7, fkl7Supp 4 j = true → j = 4 ∨ j = 6 := by decide
private theorem fkl7Supp_r5 : ∀ j : Fin 7, fkl7Supp 5 j = true → j = 5 ∨ j = 6 := by decide

private theorem fin7_perm_eq_of_vals (σ p : Equiv.Perm (Fin 7))
    (h0 : σ 0 = p 0) (h1 : σ 1 = p 1) (h2 : σ 2 = p 2) (h3 : σ 3 = p 3)
    (h4 : σ 4 = p 4) (h5 : σ 5 = p 5) (h6 : σ 6 = p 6) : σ = p :=
  Equiv.ext fun i => by fin_cases i <;> assumption

private theorem fkl7_perm_supp (σ : Equiv.Perm (Fin 7)) (h : ∀ i : Fin 7, fkl7Supp i (σ i) = true) :
    σ = p06 ∨ σ = p014 ∨ σ = p015 ∨ σ = p024 ∨ σ = p025 := by
  have h6 : σ 6 = 0 := fkl7Supp_r6 (σ 6) (h 6)
  have ne_inj : ∀ {a b : Fin 7} {c d : Fin 7}, σ a = c → σ b = d → c = d → a = b :=
    fun h1 h2 hcd => σ.injective (h1.trans (hcd.trans h2.symm))
  have h45_of_34 : σ 3 = 4 → σ 4 = 6 ∧ σ 5 = 5 := fun h34 =>
    have h4 : σ 4 = 6 := (fkl7Supp_r4 (σ 4) (h 4)).resolve_left fun h44 => absurd (ne_inj h44 h34 rfl) (by decide)
    ⟨h4, (fkl7Supp_r5 (σ 5) (h 5)).resolve_right fun h56 => absurd (ne_inj h56 h4 rfl) (by decide)⟩
  have h45_of_35 : σ 3 = 5 → σ 4 = 4 ∧ σ 5 = 6 := fun h35 =>
    have h5 : σ 5 = 6 := (fkl7Supp_r5 (σ 5) (h 5)).resolve_left fun h55 => absurd (ne_inj h55 h35 rfl) (by decide)
    ⟨(fkl7Supp_r4 (σ 4) (h 4)).resolve_right fun h46 => absurd (ne_inj h46 h5 rfl) (by decide), h5⟩
  rcases fkl7Supp_r0 (σ 0) (h 0) with h01 | h02 | h06
  · have h1 : σ 1 = 3 := (fkl7Supp_r1 (σ 1) (h 1)).resolve_left fun h11 => absurd (ne_inj h11 h01 rfl) (by decide)
    have h2 : σ 2 = 2 := (fkl7Supp_r2 (σ 2) (h 2)).resolve_right fun h23 => absurd (ne_inj h23 h1 rfl) (by decide)
    rcases (fkl7Supp_r3 (σ 3) (h 3)).resolve_left (fun h33 => absurd (ne_inj h33 h1 rfl) (by decide)) with h34 | h35
    · obtain ⟨h4, h5⟩ := h45_of_34 h34
      exact Or.inr (Or.inl (fin7_perm_eq_of_vals σ p014 h01 h1 h2 h34 h4 h5 h6))
    · obtain ⟨h4, h5⟩ := h45_of_35 h35
      exact Or.inr (Or.inr (Or.inl (fin7_perm_eq_of_vals σ p015 h01 h1 h2 h35 h4 h5 h6)))
  · have h2 : σ 2 = 3 := (fkl7Supp_r2 (σ 2) (h 2)).resolve_left fun h22 => absurd (ne_inj h22 h02 rfl) (by decide)
    have h1 : σ 1 = 1 := (fkl7Supp_r1 (σ 1) (h 1)).resolve_right fun h13 => absurd (ne_inj h13 h2 rfl) (by decide)
    rcases (fkl7Supp_r3 (σ 3) (h 3)).resolve_left (fun h33 => absurd (ne_inj h33 h2 rfl) (by decide)) with h34 | h35
    · obtain ⟨h4, h5⟩ := h45_of_34 h34
      exact Or.inr (Or.inr (Or.inr (Or.inl (fin7_perm_eq_of_vals σ p024 h02 h1 h2 h34 h4 h5 h6))))
    · obtain ⟨h4, h5⟩ := h45_of_35 h35
      exact Or.inr (Or.inr (Or.inr (Or.inr (fin7_perm_eq_of_vals σ p025 h02 h1 h2 h35 h4 h5 h6))))
  · have h4 : σ 4 = 4 := (fkl7Supp_r4 (σ 4) (h 4)).resolve_right fun h46 => absurd (ne_inj h46 h06 rfl) (by decide)
    have h5 : σ 5 = 5 := (fkl7Supp_r5 (σ 5) (h 5)).resolve_right fun h56 => absurd (ne_inj h56 h06 rfl) (by decide)
    have h3 : σ 3 = 3 := by
      rcases fkl7Supp_r3 (σ 3) (h 3) with h33 | h34 | h35
      · exact h33
      · exact absurd (ne_inj h34 h4 rfl) (by decide)
      · exact absurd (ne_inj h35 h5 rfl) (by decide)
    have h1 : σ 1 = 1 := (fkl7Supp_r1 (σ 1) (h 1)).resolve_right fun h13 => absurd (ne_inj h13 h3 rfl) (by decide)
    have h2 : σ 2 = 2 := (fkl7Supp_r2 (σ 2) (h 2)).resolve_right fun h23 => absurd (ne_inj h23 h3 rfl) (by decide)
    exact Or.inl (fin7_perm_eq_of_vals σ p06 h06 h1 h2 h3 h4 h5 h6)

private theorem fkl7WitnessMat_supp_of_ne_zero {R : Type} [CommRing R] (x : Fin 5 → R)
    (i j : Fin 7) (hne : fkl7WitnessMat x i j ≠ 0) : fkl7Supp i j = true := by
  by_contra hf; apply hne
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hf rfl)

/-- Exact polynomial identity `permMat 7 (fkl7WitnessMat x) = (x₀ + x₁)(x₂ + x₃) + x₄` over
every commutative ring `[CommRing R]`. -/
theorem fkl7WitnessMat_perm_eq {R : Type} [CommRing R] (x : Fin 5 → R) :
    permMat 7 (fkl7WitnessMat x) = (x 0 + x 1) * (x 2 + x 3) + x 4 := by
  rw [permMat_eq_sum_perm]
  let S : Finset (Equiv.Perm (Fin 7)) := {p06, p014, p015, p024, p025}
  have hsub : (∑ σ : Equiv.Perm (Fin 7), ∏ i : Fin 7, fkl7WitnessMat x i (σ i)) =
      ∑ σ ∈ S, ∏ i : Fin 7, fkl7WitnessMat x i (σ i) := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun σ _ hnot => ?_
    by_contra hnz
    have hsupp : ∀ i : Fin 7, fkl7Supp i (σ i) = true := fun i =>
      fkl7WitnessMat_supp_of_ne_zero x i (σ i) fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    apply hnot; rcases fkl7_perm_supp σ hsupp with rfl | rfl | rfl | rfl | rfl <;>
      simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  rw [hsub]
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show p06 ≠ p014 by decide, show p06 ≠ p015 by decide, show p06 ≠ p024 by decide,
    show p06 ≠ p025 by decide, show p014 ≠ p015 by decide, show p014 ≠ p024 by decide,
    show p014 ≠ p025 by decide, show p015 ≠ p024 by decide, show p015 ≠ p025 by decide,
    show p024 ≠ p025 by decide, or_self, not_false_eq_true]
  have hp06 : (∏ i : Fin 7, fkl7WitnessMat x i (p06 i)) = x 4 * 1 * 1 * 1 * 1 * 1 * 1 := by
    rw [Fin.prod_univ_seven]; rfl
  have hp014 : (∏ i : Fin 7, fkl7WitnessMat x i (p014 i)) = x 0 * 1 * 1 * x 2 * 1 * 1 * 1 := by
    rw [Fin.prod_univ_seven]; rfl
  have hp015 : (∏ i : Fin 7, fkl7WitnessMat x i (p015 i)) = x 0 * 1 * 1 * x 3 * 1 * 1 * 1 := by
    rw [Fin.prod_univ_seven]; rfl
  have hp024 : (∏ i : Fin 7, fkl7WitnessMat x i (p024 i)) = x 1 * 1 * 1 * x 2 * 1 * 1 * 1 := by
    rw [Fin.prod_univ_seven]; rfl
  have hp025 : (∏ i : Fin 7, fkl7WitnessMat x i (p025 i)) = x 1 * 1 * 1 * x 3 * 1 * 1 * 1 := by
    rw [Fin.prod_univ_seven]; rfl
  rw [hp06, hp014, hp015, hp024, hp025]; ring

/-- Choice-free finite `decide` witness verifying the `7 × 7` explicit FKL matrix permanent
against `(x₀ + x₁)(x₂ + x₃) + x₄` on `(2, 3, 5, 7, 11) ↦ 71`, `(0, 1, 2, 3, 4) ↦ 9`, and
`(1, 2, 3, 4, 11) ↦ 32`. -/
theorem fkl7_decide_witness :
    sparsePerm 7 (fkl7WitnessMat ![2, 3, 5, 7, (11 : Int)]) = 71 ∧
    sparsePerm 7 (fkl7WitnessMat ![0, 1, 2, 3, (4 : Int)]) = 9 ∧
    sparsePerm 7 (fkl7WitnessMat ![1, 2, 3, 4, (11 : Int)]) = 32 := by
  decide

end PNP.TreewidthPermanentAndPlanarMatchCore

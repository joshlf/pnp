/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DalmauJonssonTreewidthDichotomyCore
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curticapean–Marx '14 `#Sub(ℋ)` Vertex-Cover Dichotomy & FMM Sharpness Guard

Companion to `PNP.DalmauJonssonTreewidthDichotomyCore`, formalizing the `#Sub(ℋ)` subgraph-counting
vertex-cover dichotomy of Curticapean and Marx (*FOCS '14*, `doi:10.1109/FOCS.2014.22`,
`arXiv:1407.2929`) via the homomorphism-basis quotient treewidth jump of Curticapean, Dell, and
Marx (*STOC '17*, `doi:10.1145/3055399.3055502`, `arXiv:1705.01595`), together with exact
universal `P_4` / `3K_2` Möbius expansions, choice-free finite host-graph witnesses, and the
Nešetřil–Poljak `O(n^{ω k / 3})` fast-matrix-multiplication sharpness guard:

1. **Curticapean–Marx '14 `#Sub(ℋ)` Vertex-Cover Dichotomy via `CDM '17` Quotient Jump
   (`Section 1`):**
   - **Easy side (Bounded Vertex Cover):** Every independent quotient `H / θ` of a graph `H` with
     a vertex cover of size `≤ τ` has treewidth `≤ τ` (`quotient_hasTreeWidth_of_vertexCover`), so
     `autCount_mul_subCount_eq_sum_mobius_quotHom` evaluates `sub(H, G)` via bounded-treewidth DP
     (instantiated for all stars `K_{1,k}` with `τ = 1`, `starGraph_quotient_tw_le_one`).
   - **Hard side (Unbounded Matching Number → Quotient Treewidth Jump):** Proves the general
     partition-lattice non-cancellation theorem (`grouped_mobius_ne_zero_of_exists_quotient`): all
     independent partitions yielding quotients isomorphic to `F` share the exact sign
     `(-1)^{|V(H)| - |V(F)|}`, so `sub_to_quotient_hom_countTuringRed` reduces `#Hom(F, ·)` to
     `#Sub(H, ·)` via `cdm17_complexity_monotonicity_countTuringRed`. Instantiating at
     `H = matchingGraph (r * (r - 1) + (r - 1) * r)` (`tw ≤ 1`) and `F = grid2Simple r` (`tw = r`)
     proves the end-to-end `CountTuringRed` from `#Sub(K_r, ·)` to `#Sub(M_r, ·)`
     (`cm14_matching_sub_clique_countTuringRed`).
   - **Universal `P_4` & `3K_2` Möbius Expansions & Choice-Free Finite Witnesses:** Proves
     `sub_P4_mobius_exact` and `sub_3K2_mobius_exact` universally over all host graphs `G` (both
     have `tw = 1` yet quotient onto `K_3` with nonzero coefficients `-1` and `-8`), together with
     choice-free `decide` host-graph witnesses including `sub(3K_2, Prism) = 4`.

2. **Fast-Matrix-Multiplication Sharpness Guard (`Section 2`):**
   - Proves `trace_adjMat_cube_eq_homCount_K3` and the Nešetřil–Poljak auxiliary-graph identity
     `homCount_completeGraph_3r_eq_trace_cube` (`hom(K_{3r}, G) = tr(A(cliqueTupleGraph r G)^3)`),
     recording the mandatory `O(n^{ω k / 3})` fast-matrix-multiplication sharpness guard against
     naive `O(n^{k+1})` DP and making zero unconditional `P ≠ NP` or non-monotone `B_2` claims.

## References

- Radu Curticapean and Dániel Marx (2014), *"Complexity of Counting Subgraphs: Only the Boundedness
  of the Vertex-Cover Number Counts"*, *Proc. 55th IEEE FOCS*, pp. 130–139
  (`doi:10.1109/FOCS.2014.22`, `arXiv:1407.2929`).
- Radu Curticapean, Holger Dell, and Dániel Marx (2017), *"Homomorphisms Are a Good Basis for
  Counting Small Subgraphs"*, *Proc. 49th ACM STOC*, pp. 210–223
  (`doi:10.1145/3055399.3055502`, `arXiv:1705.01595`).
- Víctor Dalmau and Peter Jonsson (2004), *"The Complexity of Counting Homomorphisms Seen from
  the Other Side"*, *Theor. Comput. Sci.* 329(1–3):315–323 (`doi:10.1016/j.tcs.2004.08.008`).
- Jörg Flum and Martin Grohe (2004), *"The Parameterized Complexity of Counting Problems"*,
  *SIAM J. Comput.* 33(4):892–922 (`doi:10.1137/S0097539703427203`).
-/

set_option autoImplicit false

namespace PNP.SharpW1MotifDichotomyCore

open scoped BigOperators
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.DAGResolutionWidthSize (dedupLits memBool mem_dedupLits length_dedupLits_le)
open PNP.GraphBranchWidthAndTreeWidthCore
  (FiniteHypergraph BagTree bagCard TreeDecomp HasTreeWidth
   treeWidth treeWidth_le_of_hasTreeWidth hasTreeWidth_treeWidth)
open PNP.CanonicalGraphWidthFamilies (rectGridVert rectGridEndpoints)
open PNP.LMSPathwidthSETHReductionCore
  (simpleGraphToHypergraph hasTreeWidth_of_hasPathWidth intervalPathDecomp
   intervalPathDecomp_width_le)
open PNP.Val79CountingReductionCore (CountTuringRed countTuringRed_trans)
open PNP.HomomorphismBasisMobiusCore
open PNP.DalmauJonssonTreewidthDichotomyCore


private theorem memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  unfold memBool; simp

private theorem mem_incVerts_iff {H : FiniteHypergraph} {e : Fin H.numE} {v : Fin H.numV} :
    v ∈ H.incVerts e ↔ H.inc e v = true := by
  dsimp only [FiniteHypergraph.incVerts, PNP.GraphBranchWidthAndTreeWidthCore.canonSubset]
  simp

/-! ## Section 1: Curticapean–Marx '14 `#Sub(ℋ)` Vertex-Cover Dichotomy via `CDM '17` -/

/-! ### 1A: Bounded Vertex Cover → Bounded Quotient Treewidth -/

/-- A vertex subset `C : Finset (Fin a)` is a vertex cover of `H` if every edge hits `C`. -/
def IsVertexCoverGraph {a : ℕ} (H : SimpleGraphSpec a) (C : Finset (Fin a)) : Prop :=
  ∀ u v : Fin a, H.adj u v = true → u ∈ C ∨ v ∈ C

/-- Star graph `K_{1, k}` on `k + 1` vertices (center `0` adjacent to all leaves `1 .. k`). -/
def starGraph (k : ℕ) : SimpleGraphSpec (k + 1) where
  adj u v := decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))
  symm u v := by simp [or_comm]
  irrefl u := by simp

/-- **Bounded-Vertex-Cover Quotient Treewidth Bound (`quotient_hasTreeWidth_of_vertexCover`):**
if `H` has a vertex cover `C` of cardinality `≤ τ`, then EVERY quotient graph `quotientGraph H θ`
has treewidth at most `τ`. -/
theorem quotient_hasTreeWidth_of_vertexCover {a : ℕ} (H : SimpleGraphSpec a)
    (C : Finset (Fin a)) (hvc : IsVertexCoverGraph H C) (τ : ℕ) (hC : C.card ≤ τ)
    (θ : SetPartition a) :
    HasTreeWidth (simpleGraphToHypergraph (quotientGraph H θ)) τ := by
  let Q := quotientGraph H θ
  let nQ := (rootsList θ).length
  let qVert : Fin a → Fin nQ := fun u =>
    ⟨(rootsList θ).idxOf (θ.1 u), by
      have hmem : θ.1 u ∈ rootsList θ := by
        unfold rootsList
        rw [List.mem_filter]
        exact ⟨List.mem_finRange _, decide_eq_true (θ.2 u).2⟩
      exact List.idxOf_lt_length_iff.mpr hmem⟩
  let rootBag : List (Fin nQ) := (C.toList.map qVert).dedup
  have hroot_len : rootBag.length ≤ τ := by
    calc rootBag.length
        ≤ (C.toList.map qVert).length := List.Sublist.length_le (List.dedup_sublist _)
      _ = C.toList.length := List.length_map _
      _ = C.card := Finset.length_toList C
      _ ≤ τ := hC
  let children : List (BagTree nQ) := (List.finRange nQ).map fun w => .node (w :: rootBag) []
  let root : BagTree nQ := .node rootBag children
  have hroot_mem : ∀ u ∈ C, qVert u ∈ rootBag := fun u hu =>
    List.mem_dedup.mpr (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
  have hvert : ∀ w : Fin nQ, root.hasVert w = true := by
    intro w
    dsimp only [root]
    rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨.node (w :: rootBag) [], List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩, ?_⟩
    rw [BagTree.hasVert_node, Bool.or_eq_true]
    exact Or.inl (memBool_iff.mpr List.mem_cons_self)
  have hri : ∀ w : Fin nQ, root.LocalRI w := by
    intro w
    dsimp only [root]
    rw [BagTree.localRI_node]
    refine ⟨fun c hc => ?_, fun c hc hwb _ => ?_, fun i j hi hj hne h1 h2 => ?_⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      rw [BagTree.localRI_node]
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ hi => nomatch hi)⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      exact List.mem_cons_of_mem v hwb
    · simp only [children, List.length_map, List.length_finRange] at hi hj
      simp only [children, List.getElem_map, List.getElem_finRange] at h1 h2
      rw [BagTree.hasVert_node, List.any_nil, Bool.or_false, memBool_iff,
        List.mem_cons] at h1 h2
      rcases h1 with hw1 | hwb
      · rcases h2 with hw2 | hwb
        · exfalso
          have hEq : (⟨i, hi⟩ : Fin nQ) = ⟨j, hj⟩ := by
            have := hw1.symm.trans hw2; simpa using this
          exact hne (congrArg Fin.val hEq)
        · exact hwb
      · exact hwb
  have hedge : ∀ e : Fin (simpleGraphToHypergraph Q).numE,
      root.coversHyperedge (simpleGraphToHypergraph Q) e = true := by
    intro e
    let edges := LMSPathwidthSETHReductionCore.simpleGraphEdges Q
    have hmem : edges[e.val]'e.isLt ∈ edges := List.getElem_mem e.isLt
    set p := edges[e.val]'e.isLt
    have hadjQ : Q.adj p.1 p.2 = true :=
      ((LMSPathwidthSETHReductionCore.mem_simpleGraphEdges_iff Q p).mp hmem).2
    -- Unpack an `H`-edge `(u, v)` witnessing `Q.adj p.1 p.2 = true`.
    dsimp only [Q, quotientGraph] at hadjQ
    rw [Bool.and_eq_true, List.any_eq_true] at hadjQ
    obtain ⟨_, u, _, hv_any⟩ := hadjQ
    rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hv_any
    obtain ⟨hu_root, v, _, hcond⟩ := hv_any
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hv_root, hadjH⟩ := hcond
    have hget_idx : ∀ (k : ℕ) (hk : k < (rootsList θ).length),
        let rL := rootsList θ
        rL.idxOf (rL[k]'hk) = k := fun k hk => by
      let rL := rootsList θ
      have hnd : rL.Nodup := nodup_rootsList θ
      have hlt : rL.idxOf (rL[k]'hk) < rL.length :=
        List.idxOf_lt_length_iff.mpr (List.getElem_mem hk)
      exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)
    have hp1_eq : qVert u = p.1 := by
      apply Fin.ext; dsimp [qVert]; rw [hu_root]
      exact hget_idx p.1.val p.1.isLt
    have hp2_eq : qVert v = p.2 := by
      apply Fin.ext; dsimp [qVert]; rw [hv_root]
      exact hget_idx p.2.val p.2.isLt
    have hcov_one : ∃ w : Fin nQ, p.1 ∈ (w :: rootBag) ∧ p.2 ∈ (w :: rootBag) := by
      rcases hvc u v hadjH with huC | hvC
      · exact ⟨p.2, List.mem_cons_of_mem _ (hp1_eq ▸ hroot_mem u huC), List.mem_cons_self⟩
      · exact ⟨p.1, List.mem_cons_self, List.mem_cons_of_mem _ (hp2_eq ▸ hroot_mem v hvC)⟩
    obtain ⟨w, hp1w, hp2w⟩ := hcov_one
    have hleaf_cov : (BagTree.node (w :: rootBag) []).coversHyperedge
        (simpleGraphToHypergraph Q) e = true := by
      refine (BagTree.coversHyperedge_node (simpleGraphToHypergraph Q) e (w :: rootBag) []).trans ?_
      refine Bool.or_eq_true _ _ |>.mpr (Or.inl (List.all_eq_true.mpr fun z hz => ?_))
      have hinc := (LMSPathwidthSETHReductionCore.simpleGraphToHypergraph_inc_iff Q e z).mp
        (mem_incVerts_iff.mp hz)
      rcases hinc with rfl | rfl
      · exact memBool_iff.mpr hp1w
      · exact memBool_iff.mpr hp2w
    refine (BagTree.coversHyperedge_node (simpleGraphToHypergraph Q) e rootBag children).trans ?_
    exact Bool.or_eq_true _ _ |>.mpr
      (Or.inr (List.any_eq_true.mpr
        ⟨.node (w :: rootBag) [], List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩, hleaf_cov⟩))
  refine ⟨⟨root, hvert, hedge, hri⟩, ?_⟩
  have hmax : root.maxBagCard ≤ τ + 1 := by
    apply BagTree.maxBagCard_le_of_allBags (τ + 1) root
    intro b hb
    dsimp only [root] at hb
    rw [BagTree.allBags_node] at hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact (length_dedupLits_le _).trans (by omega)
    · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
      rw [BagTree.allBags_node, List.flatMap_nil, List.mem_singleton] at hbc
      subst hbc
      calc bagCard (w :: rootBag)
          ≤ (w :: rootBag).length := length_dedupLits_le _
        _ = rootBag.length + 1 := rfl
        _ ≤ τ + 1 := by omega
  change root.maxBagCard - 1 ≤ τ
  omega

/-- **Star Corollary (`starGraph_quotient_tw_le_one`):**
every star `K_{1, k}` has vertex cover `{0}` of size `1`, so every quotient `K_{1, k} / θ` has
treewidth `≤ 1`. -/
theorem starGraph_quotient_tw_le_one (k : ℕ) (θ : SetPartition (k + 1)) :
    HasTreeWidth (simpleGraphToHypergraph (quotientGraph (starGraph k) θ)) 1 := by
  refine quotient_hasTreeWidth_of_vertexCover (starGraph k) {⟨0, Nat.succ_pos k⟩} ?_ 1 (by simp) θ
  intro u v hadj
  dsimp only [starGraph] at hadj; rw [decide_eq_true_eq] at hadj
  rcases hadj with ⟨hu0, _⟩ | ⟨hv0, _⟩
  · left; exact Finset.mem_singleton.mpr (Fin.ext hu0)
  · right; exact Finset.mem_singleton.mpr (Fin.ext hv0)

/-! ### 1B: Partition-Lattice Non-Cancellation & Matching Quotient Treewidth Jump -/

/-- Disjoint-edge `m`-matching graph `m K_2` on `2 * m` vertices. -/
def matchingGraph (m : ℕ) : SimpleGraphSpec (2 * m) where
  adj u v := decide (u.val / 2 = v.val / 2 ∧ u.val ≠ v.val)
  symm u v := by simp only [decide_eq_decide]; tauto
  irrefl u := by simp

/-- Every `m`-matching `m K_2` has treewidth at most `1` (even pathwidth `≤ 1`). -/
theorem matchingGraph_tw_le_one (m : ℕ) :
    HasTreeWidth (simpleGraphToHypergraph (matchingGraph m)) 1 := by
  apply hasTreeWidth_of_hasPathWidth
  let numBags := max 1 m
  refine ⟨intervalPathDecomp (matchingGraph m) numBags (by dsimp [numBags]; omega)
    (fun v => v.val / 2) (fun v => v.val / 2)
    (fun _ => le_refl _) (fun v => by dsimp [numBags]; omega)
    (fun u v hadj => by
      dsimp only [matchingGraph] at hadj; rw [decide_eq_true_eq] at hadj
      exact ⟨u.val / 2, by dsimp [numBags]; omega, le_refl _, le_refl _,
        by omega, by omega⟩), ?_⟩
  have hcard : ∀ b < numBags, ((List.finRange (2 * m)).filter fun v =>
      decide (v.val / 2 ≤ b ∧ b ≤ v.val / 2)).length ≤ 2 := by
    intro b _
    have hnd := (List.nodup_finRange (2 * m)).filter (fun v : Fin (2 * m) =>
      decide (v.val / 2 ≤ b ∧ b ≤ v.val / 2))
    rw [← List.toFinset_card_of_nodup hnd]
    by_cases hb : b < m
    · have hsub : ((List.finRange (2 * m)).filter fun v : Fin (2 * m) =>
          decide (v.val / 2 ≤ b ∧ b ≤ v.val / 2)).toFinset ⊆
          ({⟨2 * b, by omega⟩, ⟨2 * b + 1, by omega⟩} : Finset (Fin (2 * m))) := by
        intro v hv
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        have hdiv : v.val / 2 = b := by omega
        have hmod : v.val % 2 = 0 ∨ v.val % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · left; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
      exact (Finset.card_le_card hsub).trans (by
        exact (Finset.card_insert_le _ _).trans (by simp))
    · have hemp : ((List.finRange (2 * m)).filter fun v : Fin (2 * m) =>
          decide (v.val / 2 ≤ b ∧ b ≤ v.val / 2)).toFinset = ∅ := by
        ext v; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.notMem_empty, iff_false]
        omega
      rw [hemp]; simp
  exact (intervalPathDecomp_width_le _ _ _ _ _ _ _ _ 2 hcard).trans (by omega)

/-- **Uniform Sign Factorization of `mobiusPart`:**
`mobiusPart θ = (-1) ^ (a - (rootsFinset θ).card) * ∏ r ∈ rootsFinset θ, (blockCard θ r - 1)!`,
with strictly positive factorial magnitude. -/
theorem mobiusPart_sign_factor {a : ℕ} (θ : SetPartition a) :
    ∃ mag : ℕ, 0 < mag ∧
      mobiusPart θ = (-1 : ℤ) ^ (a - (rootsFinset θ).card) * (mag : ℤ) := by
  refine ⟨∏ r ∈ rootsFinset θ, Nat.factorial (blockCard θ r - 1),
    Finset.prod_pos fun r _ => Nat.factorial_pos _, ?_⟩
  unfold mobiusPart
  rw [Finset.prod_mul_distrib, Nat.cast_prod, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : ∑ r ∈ rootsFinset θ, (blockCard θ r - 1) = a - (rootsFinset θ).card := by
    have hadd : ∑ r ∈ rootsFinset θ, ((blockCard θ r - 1) + 1) =
        ∑ r ∈ rootsFinset θ, blockCard θ r :=
      Finset.sum_congr rfl fun r hr => by
        have hpos := blockCard_pos_of_mem_roots θ hr; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      sum_blockCard_roots θ] at hadd
    omega
  rw [hsum]

private theorem sum_mobius_quotHom_eq_filter_indep {a b : ℕ}
    (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    letI := fintypeSetPartition a
    (∑ θ : SetPartition a, mobiusPart θ * (quotHomCount H θ G : ℤ)) =
      ∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a => IsIndepPart H θ),
        mobiusPart θ * (quotHomCount H θ G : ℤ) := by
  let _ := fintypeSetPartition a
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun θ _ hnm => ?_
  have hni : ¬ IsIndepPart H θ := fun hi => hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  simp [quotHomCount, hni]

/-- **Partition-Lattice Non-Cancellation Theorem (`grouped_mobius_ne_zero_of_exists_quotient`):**
in the Möbius expansion of `sub(H, G)`, EVERY independent partition `θ` whose quotient `H / θ` is
isomorphic to `F` has the EXACT SAME sign `(-1)^{|V(H)| - |V(F)|}` and positive magnitude; hence
the grouped Möbius coefficient of `F` is strictly non-zero whenever ANY such quotient exists. -/
theorem grouped_mobius_ne_zero_of_exists_quotient {a nF : ℕ}
    (H : SimpleGraphSpec a) (F : SimpleGraphSpec nF)
    (hex : ∃ θ : SetPartition a, IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F) :
    letI := fintypeSetPartition a
    letI : DecidablePred (fun θ : SetPartition a => IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F) :=
      Classical.decPred _
    (∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a =>
        IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F), mobiusPart θ) ≠ 0 := by
  let _ := fintypeSetPartition a
  let _ : DecidablePred (fun θ : SetPartition a => IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F) :=
    Classical.decPred _
  let S := Finset.univ.filter (fun θ : SetPartition a =>
      IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F)
  have hS_ne : S.Nonempty := by
    obtain ⟨θ, h1, h2⟩ := hex
    exact ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have hroots_eq : ∀ θ ∈ S, (rootsFinset θ).card = nF := by
    intro θ hθ
    obtain ⟨_, ⟨e, _⟩⟩ := (Finset.mem_filter.mp hθ).2
    have hcard : (rootsList θ).length = nF := by
      have := Fintype.card_congr e; simpa [Fintype.card_fin] using this
    have hrf : rootsFinset θ = (rootsList θ).toFinset := by
      ext r; simp [rootsFinset, rootsList]
    rw [hrf, List.toFinset_card_of_nodup (nodup_rootsList θ), hcard]
  have hmag : ∀ θ ∈ S, ∃ m : ℕ, 0 < m ∧ mobiusPart θ = (-1 : ℤ) ^ (a - nF) * (m : ℤ) := by
    intro θ hθ
    obtain ⟨m, hm, hEq⟩ := mobiusPart_sign_factor θ
    rw [hroots_eq θ hθ] at hEq
    exact ⟨m, hm, hEq⟩
  let mFn : SetPartition a → ℕ := fun θ =>
    if h : θ ∈ S then Classical.choose (hmag θ h) else 0
  have hsum_eq : ∑ θ ∈ S, mobiusPart θ = (-1 : ℤ) ^ (a - nF) * (∑ θ ∈ S, (mFn θ : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    dsimp only [mFn]; simp only [hθ, ↓reduceDIte]
    exact (Classical.choose_spec (hmag θ hθ)).2
  have hS_goal : (∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a =>
      IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F), mobiusPart θ) =
      ∑ θ ∈ S, mobiusPart θ := Finset.sum_congr (by ext θ; simp [S]) fun _ _ => rfl
  rw [hS_goal, hsum_eq]
  have hpos_sum : (0 : ℤ) < ∑ θ ∈ S, (mFn θ : ℤ) := by
    obtain ⟨θ₀, hθ₀⟩ := hS_ne
    have h0 : (0 : ℤ) < (mFn θ₀ : ℤ) := by
      dsimp only [mFn]; simp only [hθ₀, ↓reduceDIte]
      exact Nat.cast_pos.mpr (Classical.choose_spec (hmag θ₀ hθ₀)).1
    have hrest : ∀ θ ∈ S, (0 : ℤ) ≤ (mFn θ : ℤ) := fun θ _ => Nat.cast_nonneg _
    exact lt_of_lt_of_le h0 (Finset.single_le_sum hrest hθ₀)
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (ne_of_gt hpos_sum)

-- Deduplicate a list of finite graphs up to `GraphIso`.
private noncomputable def dedupIso : List GraphObj → List GraphObj
  | [] => []
  | X :: Xs =>
      let rest := dedupIso Xs
      @ite _ (∃ Y ∈ rest, GraphIso X.2 Y.2) (Classical.propDecidable _) rest (X :: rest)

private theorem dedupIso_nodup : ∀ (xs ds : List GraphObj), ds = dedupIso xs →
    ∀ (i j : ℕ) (hi : i < ds.length) (hj : j < ds.length),
      i ≠ j → ¬ GraphIso (ds[i]'hi).2 (ds[j]'hj).2 := by
  intro xs
  induction xs with
  | nil => intro ds hds i _ hi; subst hds; simp [dedupIso] at hi
  | cons X Xs ih =>
      intro ds hds
      dsimp only [dedupIso] at hds
      split_ifs at hds with h
      · exact ih ds hds
      · subst hds
        intro i j hi hj hne
        let ds' := dedupIso Xs
        cases i with
        | zero =>
            cases j with
            | zero => exact absurd rfl hne
            | succ j =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                intro hiso
                exact h ⟨ds'[j]'(by simpa [ds'] using hj), List.getElem_mem _, hiso⟩
        | succ i =>
            cases j with
            | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                intro hiso
                exact h ⟨ds'[i]'(by simpa [ds'] using hi), List.getElem_mem _, hiso.symm⟩
            | succ j =>
                simp only [List.getElem_cons_succ]
                exact ih (dedupIso Xs) rfl i j (by simpa using hi) (by simpa using hj) (by omega)

private theorem dedupIso_cov : ∀ (xs : List GraphObj) (X : GraphObj), X ∈ xs →
    ∃ Y ∈ dedupIso xs, GraphIso X.2 Y.2 := by
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons A As ih =>
      intro X hX
      dsimp only [dedupIso]
      rcases List.mem_cons.mp hX with rfl | hAs
      · split_ifs with h
        · exact h
        · exact ⟨X, List.mem_cons_self, GraphIso.refl _⟩
      · obtain ⟨Y, hY, hYiso⟩ := ih X hAs
        split_ifs
        · exact ⟨Y, hY, hYiso⟩
        · exact ⟨Y, List.mem_cons_of_mem A hY, hYiso⟩

/-- **Curticapean–Dell–Marx '17 Subgraph-to-Quotient Reduction (`sub_to_quotient_hom_countTuringRed`):**
for EVERY graph `H` and EVERY graph `F` isomorphic to an independent quotient `H / θ` of `H`,
there is an explicit `Val79CountingReductionCore.CountTuringRed` reducing `#Hom(F, ·)` to `#Sub(H, ·)`. -/
noncomputable def sub_to_quotient_hom_countTuringRed {a nF : ℕ}
    (H : SimpleGraphSpec a) (F : SimpleGraphSpec nF)
    (hex : ∃ θ : SetPartition a, IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F) :
    CountTuringRed graphObjSize graphObjSize
      (fun G => homCount F G.2) (fun G => subCount H G.2) := by
  classical
  letI := fintypeSetPartition a
  let indepList : List (SetPartition a) :=
    (allPartitionsList a).filter fun θ => decide (IsIndepPart H θ)
  let rawQuots : List GraphObj :=
    indepList.map fun θ => ⟨(rootsList θ).length, quotientGraph H θ⟩
  let basis : List GraphObj := dedupIso rawQuots
  let m := basis.length
  let B : Fin m → GraphObj := fun i => basis[i.val]'i.isLt
  have hnoniso : ∀ i j : Fin m, i ≠ j → ¬ GraphIso (B i).2 (B j).2 := fun i j hne =>
    dedupIso_nodup rawQuots basis rfl i.val j.val i.isLt j.isLt (fun h => hne (Fin.ext h))
  -- Define grouped rational coefficient `α j = (∑_{θ | H/θ ≅ B j} μ(⊥, θ)) / |Aut(H)|`.
  let α : Fin m → ℚ := fun j =>
    ((∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a =>
        IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) (B j).2),
      mobiusPart θ : ℤ) : ℚ) / (autCount H : ℚ)
  -- Express `subCount H G` as `∑ j, α j * homCount (B j) G`!
  have hsub_lin : ∀ G : GraphObj,
      (subCount H G.2 : ℚ) = ∑ j : Fin m, α j * (homCount (B j).2 G.2 : ℚ) := by
    intro G
    have hmul := autCount_mul_subCount_eq_sum_mobius_quotHom H G.2
    have hpart_indep : (Finset.univ.filter (fun θ : SetPartition a => IsIndepPart H θ)) =
        (Finset.univ : Finset (Fin m)).biUnion fun j =>
          Finset.univ.filter (fun θ : SetPartition a =>
            IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) (B j).2) := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hind
        have hmem_raw : (⟨(rootsList θ).length, quotientGraph H θ⟩ : GraphObj) ∈ rawQuots :=
          List.mem_map.mpr ⟨θ, List.mem_filter.mpr ⟨mem_allPartitionsList θ, decide_eq_true hind⟩, rfl⟩
        obtain ⟨Y, hY, hiso⟩ := dedupIso_cov rawQuots _ hmem_raw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
        exact ⟨⟨j, hj⟩, hind, hiso⟩
      · rintro ⟨_, hind, _⟩; exact hind
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) fun j =>
        Finset.univ.filter (fun θ : SetPartition a =>
          IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) (B j).2) := by
      intro i _ j _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro θ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hnoniso i j hne (h1.2.symm.trans h2.2)
    have hmulQ : ((autCount H : ℚ) * (subCount H G.2 : ℚ)) =
        ∑ j : Fin m,
          ((∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a =>
              IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) (B j).2),
            mobiusPart θ : ℤ) : ℚ) * (homCount (B j).2 G.2 : ℚ) := by
      rw [sum_mobius_quotHom_eq_filter_indep] at hmul
      have hcast : ((autCount H : ℤ) * (subCount H G.2 : ℤ) : ℚ) =
          ((∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a => IsIndepPart H θ),
              mobiusPart θ * (quotHomCount H θ G.2 : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hmul
      rw [hpart_indep, Finset.sum_biUnion hdisj] at hcast
      push_cast at hcast
      rw [hcast]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
      have hqeq : quotHomCount H θ G.2 = homCount (B j).2 G.2 := by
        dsimp only [quotHomCount]
        simp only [hθ.1, ↓reduceIte]
        exact homCount_congr_left hθ.2 G.2
      rw [hqeq]
    have haut_ne : (autCount H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCount_pos H))
    have hdiv : (subCount H G.2 : ℚ) =
        ((autCount H : ℚ) * (subCount H G.2 : ℚ)) * (autCount H : ℚ)⁻¹ := by
      field_simp [haut_ne]
    rw [hdiv, hmulQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [α]; ring
  -- Locate `i₀ : Fin m` with `GraphIso (B i₀).2 F` and verify `α i₀ ≠ 0`!
  let θ₀ := Classical.choose hex
  have hθ₀_spec := Classical.choose_spec hex
  have hθ₀_ind : IsIndepPart H θ₀ := hθ₀_spec.1
  have hθ₀_iso : GraphIso (quotientGraph H θ₀) F := hθ₀_spec.2
  have hmem_raw : (⟨(rootsList θ₀).length, quotientGraph H θ₀⟩ : GraphObj) ∈ rawQuots :=
    List.mem_map.mpr ⟨θ₀, List.mem_filter.mpr ⟨mem_allPartitionsList θ₀, decide_eq_true hθ₀_ind⟩, rfl⟩
  have hexY := dedupIso_cov rawQuots _ hmem_raw
  let Y₀ := Classical.choose hexY
  have hY₀_spec := Classical.choose_spec hexY
  have hY₀ : Y₀ ∈ basis := hY₀_spec.1
  have hY₀_iso : GraphIso (quotientGraph H θ₀) Y₀.2 := hY₀_spec.2
  have hexIdx := List.mem_iff_getElem.mp hY₀
  let idx₀ := Classical.choose hexIdx
  have hidx₀_spec := Classical.choose_spec hexIdx
  let hidx₀ : idx₀ < m := Classical.choose hidx₀_spec
  have hBY₀ : B ⟨idx₀, hidx₀⟩ = Y₀ := Classical.choose_spec hidx₀_spec
  let i₀ : Fin m := ⟨idx₀, hidx₀⟩
  have hBi₀_iso_q : GraphIso (quotientGraph H θ₀) (B i₀).2 := hBY₀.symm ▸ hY₀_iso
  have hBi₀_iso : GraphIso (B i₀).2 F := hBi₀_iso_q.symm.trans hθ₀_iso
  have hα_ne : α i₀ ≠ 0 := by
    dsimp only [α]
    have hnum_ne : (∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a =>
        IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) (B i₀).2), mobiusPart θ) ≠ 0 := by
      have hbase := grouped_mobius_ne_zero_of_exists_quotient H (B i₀).2 ⟨θ₀, hθ₀_ind, hBi₀_iso_q⟩
      exact (Finset.sum_congr (by ext θ; simp) fun _ _ => rfl).trans_ne hbase
    exact div_ne_zero (Int.cast_ne_zero.mpr hnum_ne)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCount_pos H)))
  have hredB := cdm17_complexity_monotonicity_countTuringRed B hnoniso α
    (fun G => subCount H G.2) hsub_lin i₀ hα_ne
  exact
    { queries := hredB.queries
      eval := hredB.eval
      local_eval := hredB.local_eval
      correct := fun G => by
        rw [homCount_congr_left hBi₀_iso.symm G.2]
        exact hredB.correct G
      qC := hredB.qC
      qK := hredB.qK
      queries_len_le := hredB.queries_len_le
      sC := hredB.sC
      sK := hredB.sK
      query_size_le := hredB.query_size_le }

/-- Any isolate-free graph `F` with an explicit list of `m` undirected edges `E` covering every
edge of `F` is isomorphic to an independent quotient of `matchingGraph m`. -/
theorem exists_matching_quotient_iso {nF m : ℕ} (F : SimpleGraphSpec nF)
    (E : Fin m → Fin nF × Fin nF)
    (hE_adj : ∀ i : Fin m, F.adj (E i).1 (E i).2 = true)
    (hE_cov : ∀ u v : Fin nF, F.adj u v = true →
      ∃ i : Fin m, ((E i).1 = u ∧ (E i).2 = v) ∨ ((E i).1 = v ∧ (E i).2 = u))
    (hiso_free : ∀ w : Fin nF, ∃ w' : Fin nF, F.adj w w' = true) :
    ∃ θ : SetPartition (2 * m), IsIndepPart (matchingGraph m) θ ∧
      GraphIso (quotientGraph (matchingGraph m) θ) F := by
  let f : Fin (2 * m) → Fin nF := fun x =>
    if x.val % 2 = 0 then (E ⟨x.val / 2, by omega⟩).1 else (E ⟨x.val / 2, by omega⟩).2
  let θ : SetPartition (2 * m) := kernelPart f
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨w', hadj⟩ := hiso_free w
    obtain ⟨i, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := hE_cov w w' hadj
    · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
      dsimp only [f]
      have hm : (2 * i.val) % 2 = 0 := by omega
      have hd : (2 * i.val) / 2 = i.val := by omega
      simp [hm, hd, h1]
    · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
      dsimp only [f]
      have hm : (2 * i.val + 1) % 2 = 1 := by omega
      have hd : (2 * i.val + 1) / 2 = i.val := by omega
      simp [hm, hd, h2]
  have hind : IsIndepPart (matchingGraph m) θ := by
    intro x y hadj
    dsimp only [matchingGraph] at hadj; rw [decide_eq_true_eq] at hadj
    obtain ⟨hdiv, hne⟩ := hadj
    intro hker
    have hfeq : f x = f y := (kernelPart_eq_iff f x y).mp hker
    have hpar : (x.val % 2 = 0 ∧ y.val % 2 = 1) ∨ (x.val % 2 = 1 ∧ y.val % 2 = 0) := by omega
    have hidx : (⟨x.val / 2, by omega⟩ : Fin m) = ⟨y.val / 2, by omega⟩ := Fin.ext hdiv
    rcases hpar with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
    · dsimp only [f] at hfeq; simp only [hx0, hy1, ↓reduceIte, Nat.one_ne_zero, hidx] at hfeq
      have hbad := hE_adj ⟨y.val / 2, by omega⟩
      rw [hfeq, F.irrefl] at hbad; cases hbad
    · dsimp only [f] at hfeq; simp only [hx1, hy0, ↓reduceIte, Nat.one_ne_zero, hidx] at hfeq
      have hbad := hE_adj ⟨y.val / 2, by omega⟩
      rw [hfeq, F.irrefl] at hbad; cases hbad
  -- Map each root `r ∈ rootsList θ` to `f r : Fin nF`; this is a graph isomorphism `Q ≃ F`!
  let rL := rootsList θ
  let toF : Fin rL.length → Fin nF := fun idx => f (rL[idx.val]'idx.isLt)
  have hbij : Function.Bijective toF := by
    constructor
    · intro i j hEq
      have hker : θ.1 (rL[i.val]'i.isLt) = θ.1 (rL[j.val]'j.isLt) :=
        (kernelPart_eq_iff f _ _).mpr hEq
      have hri : θ.1 (rL[i.val]'i.isLt) = rL[i.val]'i.isLt := by
        have hmem : rL[i.val]'i.isLt ∈ rootsList θ := List.getElem_mem i.isLt
        unfold rootsList at hmem; rw [List.mem_filter] at hmem
        exact of_decide_eq_true hmem.2
      have hrj : θ.1 (rL[j.val]'j.isLt) = rL[j.val]'j.isLt := by
        have hmem : rL[j.val]'j.isLt ∈ rootsList θ := List.getElem_mem j.isLt
        unfold rootsList at hmem; rw [List.mem_filter] at hmem
        exact of_decide_eq_true hmem.2
      rw [hri, hrj] at hker
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_rootsList θ)).mp hker)
    · intro w
      obtain ⟨x, rfl⟩ := hsurj w
      have hmem : θ.1 x ∈ rL := by
        dsimp only [rL]; unfold rootsList; rw [List.mem_filter]
        exact ⟨List.mem_finRange _, decide_eq_true (θ.2 x).2⟩
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨idx, hidx⟩, ?_⟩
      dsimp only [toF]; rw [hEq]
      exact (kernelPart_eq_iff f (θ.1 x) x).mp (θ.2 x).2
  let e := Equiv.ofBijective toF hbij
  refine ⟨θ, hind, ⟨e, fun i j => ?_⟩⟩
  have hfe : ∀ idx : Fin rL.length, e idx = f (rL[idx.val]'idx.isLt) :=
    fun _ => rfl
  rw [hfe i, hfe j]
  set ri := rL[i.val]'i.isLt
  set rj := rL[j.val]'j.isLt
  have hri : θ.1 ri = ri := by
    have hm : ri ∈ rootsList θ := List.getElem_mem i.isLt
    unfold rootsList at hm; rw [List.mem_filter] at hm
    exact of_decide_eq_true hm.2
  have hrj : θ.1 rj = rj := by
    have hm : rj ∈ rootsList θ := List.getElem_mem j.isLt
    unfold rootsList at hm; rw [List.mem_filter] at hm
    exact of_decide_eq_true hm.2
  cases hq : (quotientGraph (matchingGraph m) θ).adj i j with
  | true =>
      symm
      dsimp only [quotientGraph] at hq
      rw [Bool.and_eq_true, List.any_eq_true] at hq
      obtain ⟨_, x, _, hy⟩ := hq
      rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hy
      obtain ⟨hx, y, _, hcond⟩ := hy
      rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hy, hadj⟩ := hcond
      have hfx : f x = f ri := (kernelPart_eq_iff f x ri).mp (hx.trans hri.symm)
      have hfy : f y = f rj := (kernelPart_eq_iff f y rj).mp (hy.trans hrj.symm)
      rw [← hfx, ← hfy]
      dsimp only [matchingGraph] at hadj; rw [decide_eq_true_eq] at hadj
      have hpar : (x.val % 2 = 0 ∧ y.val % 2 = 1) ∨ (x.val % 2 = 1 ∧ y.val % 2 = 0) := by omega
      have hidx : (⟨x.val / 2, by omega⟩ : Fin m) = ⟨y.val / 2, by omega⟩ := Fin.ext hadj.1
      rcases hpar with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
      · dsimp only [f]; simp only [hx0, hy1, ↓reduceIte, Nat.one_ne_zero, hidx]
        exact hE_adj ⟨y.val / 2, by omega⟩
      · dsimp only [f]; simp only [hx1, hy0, ↓reduceIte, Nat.one_ne_zero, hidx]
        rw [F.symm]; exact hE_adj ⟨y.val / 2, by omega⟩
  | false =>
      symm
      cases hf_adj : F.adj (f ri) (f rj) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨idxE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hE_cov (f ri) (f rj) hf_adj
          · let x : Fin (2 * m) := ⟨2 * idxE.val, by omega⟩
            let y : Fin (2 * m) := ⟨2 * idxE.val + 1, by omega⟩
            have hfx : f x = f ri := by
              show (if x.val % 2 = 0 then (E ⟨x.val / 2, by omega⟩).1 else (E ⟨x.val / 2, by omega⟩).2) = f ri
              have hm : x.val % 2 = 0 := by dsimp [x]; omega
              have hd : (⟨x.val / 2, by omega⟩ : Fin m) = idxE := Fin.ext (by dsimp [x]; omega)
              simp only [hm, ↓reduceIte, hd, h1]
            have hfy : f y = f rj := by
              show (if y.val % 2 = 0 then (E ⟨y.val / 2, by omega⟩).1 else (E ⟨y.val / 2, by omega⟩).2) = f rj
              have hm : y.val % 2 = 1 := by dsimp [y]; omega
              have hd : (⟨y.val / 2, by omega⟩ : Fin m) = idxE := Fin.ext (by dsimp [y]; omega)
              simp only [hm, Nat.one_ne_zero, ↓reduceIte, hd, h2]
            have hq_true : (quotientGraph (matchingGraph m) θ).adj i j = true := by
              dsimp only [quotientGraph]
              rw [Bool.and_eq_true]
              refine ⟨decide_eq_true (fun h => by
                have heq : f ri = f rj := by subst h; rfl
                rw [heq, F.irrefl] at hf_adj; cases hf_adj), ?_⟩
              rw [List.any_eq_true]
              refine ⟨x, List.mem_finRange x, ?_⟩
              rw [Bool.and_eq_true]
              refine ⟨decide_eq_true (((kernelPart_eq_iff f x ri).mpr hfx).trans hri), ?_⟩
              rw [List.any_eq_true]
              refine ⟨y, List.mem_finRange y, ?_⟩
              rw [Bool.and_eq_true]
              refine ⟨decide_eq_true (((kernelPart_eq_iff f y rj).mpr hfy).trans hrj), ?_⟩
              dsimp only [matchingGraph, x, y]; simp only [decide_eq_true_eq]; omega
            rw [hq_true] at hq; cases hq
          · let x : Fin (2 * m) := ⟨2 * idxE.val + 1, by omega⟩
            let y : Fin (2 * m) := ⟨2 * idxE.val, by omega⟩
            have hfx : f x = f ri := by
              show (if x.val % 2 = 0 then (E ⟨x.val / 2, by omega⟩).1 else (E ⟨x.val / 2, by omega⟩).2) = f ri
              have hm : x.val % 2 = 1 := by dsimp [x]; omega
              have hd : (⟨x.val / 2, by omega⟩ : Fin m) = idxE := Fin.ext (by dsimp [x]; omega)
              simp only [hm, Nat.one_ne_zero, ↓reduceIte, hd, h2]
            have hfy : f y = f rj := by
              show (if y.val % 2 = 0 then (E ⟨y.val / 2, by omega⟩).1 else (E ⟨y.val / 2, by omega⟩).2) = f rj
              have hm : y.val % 2 = 0 := by dsimp [y]; omega
              have hd : (⟨y.val / 2, by omega⟩ : Fin m) = idxE := Fin.ext (by dsimp [y]; omega)
              simp only [hm, ↓reduceIte, hd, h1]
            have hq_true : (quotientGraph (matchingGraph m) θ).adj i j = true := by
              dsimp only [quotientGraph]
              rw [Bool.and_eq_true]
              refine ⟨decide_eq_true (fun h => by
                have heq : f ri = f rj := by subst h; rfl
                rw [heq, F.irrefl] at hf_adj; cases hf_adj), ?_⟩
              rw [List.any_eq_true]
              refine ⟨x, List.mem_finRange x, ?_⟩
              rw [Bool.and_eq_true]
              refine ⟨decide_eq_true (((kernelPart_eq_iff f x ri).mpr hfx).trans hri), ?_⟩
              rw [List.any_eq_true]
              refine ⟨y, List.mem_finRange y, ?_⟩
              rw [Bool.and_eq_true]
              refine ⟨decide_eq_true (((kernelPart_eq_iff f y rj).mpr hfy).trans hrj), ?_⟩
              dsimp only [matchingGraph, x, y]; simp only [decide_eq_true_eq]; omega
            rw [hq_true] at hq; cases hq

/-- Every `r × r` grid (`r ≥ 2`) is an independent quotient of the `2 * r * (r - 1)`-matching! -/
theorem grid2Simple_is_matching_quotient (r : ℕ) (hr : 2 ≤ r) :
    ∃ θ : SetPartition (2 * (r * (r - 1) + (r - 1) * r)),
      IsIndepPart (matchingGraph (r * (r - 1) + (r - 1) * r)) θ ∧
      GraphIso (quotientGraph (matchingGraph (r * (r - 1) + (r - 1) * r)) θ) (grid2Simple r) := by
  have hrpos : 0 < r := by omega
  refine exists_matching_quotient_iso (grid2Simple r) (rectGridEndpoints r r) ?_ ?_ ?_
  · intro e
    dsimp only [rectGridEndpoints]
    split_ifs with h
    · let rr := e.val / (r - 1); let cc := e.val % (r - 1)
      have hc : cc < r - 1 := Nat.mod_lt _ (by omega)
      have hd1 : (rr * r + cc) / r = rr := by
        rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hm1 : (rr * r + cc) % r = cc := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hd2 : (rr * r + (cc + 1)) / r = rr := by
        rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hm2 : (rr * r + (cc + 1)) % r = cc + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only [grid2Simple, rectGridVert]; rw [hd1, hm1, hd2, hm2]; simp
    · let rr := (e.val - r * (r - 1)) / r; let cc := (e.val - r * (r - 1)) % r
      have hc : cc < r := Nat.mod_lt _ hrpos
      have hd1 : (rr * r + cc) / r = rr := by
        rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hc, Nat.add_zero]
      have hm1 : (rr * r + cc) % r = cc := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hd2 : ((rr + 1) * r + cc) / r = rr + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hc, Nat.add_zero]
      have hm2 : ((rr + 1) * r + cc) % r = cc := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      dsimp only [grid2Simple, rectGridVert]; rw [hd1, hm1, hd2, hm2]; simp
  · intro u v hadj
    dsimp only [grid2Simple] at hadj; rw [decide_eq_true_eq] at hadj
    have hmk : ∀ (rr cc : ℕ) (hrr : rr < r) (hcc : cc < r) (z : Fin (r * r)),
        z.val / r = rr → z.val % r = cc → z = rectGridVert r r rr cc hrr hcc := by
      intro rr cc hrr hcc z hzr hzc
      apply Fin.ext; dsimp [rectGridVert]
      have hdm := Nat.div_add_mod z.val r; rw [hzr, hzc, Nat.mul_comm] at hdm; omega
    rcases hadj with ⟨hreq, hc1 | hc2⟩ | ⟨hceq, hr1 | hr2⟩
    · let rr := u.val / r; let cc := u.val % r
      have hrr : rr < r := Nat.div_lt_of_lt_mul u.isLt
      have hcc : cc < r - 1 := by have := Nat.mod_lt v.val hrpos; omega
      have helt : rr * (r - 1) + cc < r * (r - 1) := by
        calc rr * (r - 1) + cc < rr * (r - 1) + (r - 1) := Nat.add_lt_add_left hcc _
          _ = (rr + 1) * (r - 1) := (Nat.succ_mul _ _).symm
          _ ≤ r * (r - 1) := Nat.mul_le_mul_right _ hrr
      refine ⟨⟨rr * (r - 1) + cc, by omega⟩, Or.inl ?_⟩
      unfold rectGridEndpoints; simp only [helt, ↓reduceDIte]
      have hd : (rr * (r - 1) + cc) / (r - 1) = rr := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hcc, Nat.add_zero]
      have hrm : (rr * (r - 1) + cc) % (r - 1) = cc := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcc]
      refine ⟨?_, ?_⟩
      · apply Fin.ext; dsimp [rectGridVert]; rw [hd, hrm]
        have := Nat.div_add_mod u.val r; rw [Nat.mul_comm] at this; omega
      · apply Fin.ext; dsimp [rectGridVert]; rw [hd, hrm]
        have := Nat.div_add_mod v.val r; rw [← hreq, ← hc1, Nat.mul_comm] at this; omega
    · let rr := v.val / r; let cc := v.val % r
      have hrr : rr < r := Nat.div_lt_of_lt_mul v.isLt
      have hcc : cc < r - 1 := by have := Nat.mod_lt u.val hrpos; omega
      have helt : rr * (r - 1) + cc < r * (r - 1) := by
        calc rr * (r - 1) + cc < rr * (r - 1) + (r - 1) := Nat.add_lt_add_left hcc _
          _ = (rr + 1) * (r - 1) := (Nat.succ_mul _ _).symm
          _ ≤ r * (r - 1) := Nat.mul_le_mul_right _ hrr
      refine ⟨⟨rr * (r - 1) + cc, by omega⟩, Or.inr ?_⟩
      unfold rectGridEndpoints; simp only [helt, ↓reduceDIte]
      have hd : (rr * (r - 1) + cc) / (r - 1) = rr := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hcc, Nat.add_zero]
      have hrm : (rr * (r - 1) + cc) % (r - 1) = cc := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcc]
      refine ⟨?_, ?_⟩
      · apply Fin.ext; dsimp [rectGridVert]; rw [hd, hrm]
        have := Nat.div_add_mod v.val r; rw [Nat.mul_comm] at this; omega
      · apply Fin.ext; dsimp [rectGridVert]; rw [hd, hrm]
        have := Nat.div_add_mod u.val r; rw [hreq, ← hc2, Nat.mul_comm] at this; omega
    · let rr := u.val / r; let cc := u.val % r
      have hrr : rr < r - 1 := by have := Nat.div_lt_of_lt_mul v.isLt; omega
      have hcc : cc < r := Nat.mod_lt _ hrpos
      have hoff : rr * r + cc < (r - 1) * r := by
        calc rr * r + cc < rr * r + r := Nat.add_lt_add_left hcc _
          _ = (rr + 1) * r := (Nat.succ_mul _ _).symm
          _ ≤ (r - 1) * r := Nat.mul_le_mul_right _ hrr
      refine ⟨⟨r * (r - 1) + (rr * r + cc), by omega⟩, Or.inl ?_⟩
      have hnot : ¬ (r * (r - 1) + (rr * r + cc) < r * (r - 1)) := by omega
      unfold rectGridEndpoints; simp only [hnot, ↓reduceDIte]
      have hsub : r * (r - 1) + (rr * r + cc) - r * (r - 1) = rr * r + cc := by omega
      have hd : (rr * r + cc) / r = rr := by
        rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hcc, Nat.add_zero]
      have hrm : (rr * r + cc) % r = cc := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcc]
      refine ⟨?_, ?_⟩
      · apply Fin.ext; dsimp [rectGridVert]; rw [hsub, hd, hrm]
        have := Nat.div_add_mod u.val r; rw [Nat.mul_comm] at this; omega
      · apply Fin.ext; dsimp [rectGridVert]; rw [hsub, hd, hrm]
        have := Nat.div_add_mod v.val r; rw [← hr1, ← hceq, Nat.mul_comm] at this; omega
    · let rr := v.val / r; let cc := v.val % r
      have hrr : rr < r - 1 := by have := Nat.div_lt_of_lt_mul u.isLt; omega
      have hcc : cc < r := Nat.mod_lt _ hrpos
      have hoff : rr * r + cc < (r - 1) * r := by
        calc rr * r + cc < rr * r + r := Nat.add_lt_add_left hcc _
          _ = (rr + 1) * r := (Nat.succ_mul _ _).symm
          _ ≤ (r - 1) * r := Nat.mul_le_mul_right _ hrr
      refine ⟨⟨r * (r - 1) + (rr * r + cc), by omega⟩, Or.inr ?_⟩
      have hnot : ¬ (r * (r - 1) + (rr * r + cc) < r * (r - 1)) := by omega
      unfold rectGridEndpoints; simp only [hnot, ↓reduceDIte]
      have hsub : r * (r - 1) + (rr * r + cc) - r * (r - 1) = rr * r + cc := by omega
      have hd : (rr * r + cc) / r = rr := by
        rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hcc, Nat.add_zero]
      have hrm : (rr * r + cc) % r = cc := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcc]
      refine ⟨?_, ?_⟩
      · apply Fin.ext; dsimp [rectGridVert]; rw [hsub, hd, hrm]
        have := Nat.div_add_mod v.val r; rw [Nat.mul_comm] at this; omega
      · apply Fin.ext; dsimp [rectGridVert]; rw [hsub, hd, hrm]
        have := Nat.div_add_mod u.val r; rw [← hr2, hceq, Nat.mul_comm] at this; omega
  · intro w
    let rr := w.val / r; let cc := w.val % r
    have hrr : rr < r := Nat.div_lt_of_lt_mul w.isLt
    have hcc : cc < r := Nat.mod_lt _ hrpos
    let cc' := if cc + 1 < r then cc + 1 else cc - 1
    have hcc' : cc' < r := by dsimp [cc']; split_ifs <;> omega
    refine ⟨rectGridVert r r rr cc' hrr hcc', ?_⟩
    have hd : (rectGridVert r r rr cc' hrr hcc').val / r = rr := by
      dsimp [rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hcc', Nat.add_zero]
    have hm : (rectGridVert r r rr cc' hrr hcc').val % r = cc' := by
      dsimp [rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcc']
    dsimp only [grid2Simple]; rw [hd, hm, decide_eq_true_eq]
    left; refine ⟨rfl, ?_⟩; dsimp [cc']; split_ifs <;> omega

/-- **Curticapean–Marx '14 Unbounded-Matching `#W[1]`-Hardness Reduction
(`cm14_matching_sub_clique_countTuringRed`):**
for every `r ≥ 2`, the matching `M_r := matchingGraph (r * (r - 1) + (r - 1) * r)` has treewidth
`≤ 1`, yet `#Sub(K_r, ·)` reduces via `Val79CountingReductionCore.CountTuringRed` to
`#Sub(M_r, ·)` through the quotient treewidth jump `M_r / θ ≅ grid2Simple r` (`tw = r`). -/
noncomputable def cm14_matching_sub_clique_countTuringRed (r : ℕ) (hr : 2 ≤ r) :
    CountTuringRed graphObjSize graphObjSize
      (fun G => subCount (completeGraph r) G.2)
      (fun G => subCount (matchingGraph (r * (r - 1) + (r - 1) * r)) G.2) :=
  countTuringRed_trans
    (dj04_grid_clique_countTuringRed r hr)
    (sub_to_quotient_hom_countTuringRed
      (matchingGraph (r * (r - 1) + (r - 1) * r)) (grid2Simple r)
      (grid2Simple_is_matching_quotient r hr))

/-! ### 1C: Universal `P_4` & `3K_2` Möbius Identities & Choice-Free Finite Host-Graph Witnesses -/

/-- Disjoint union `G₁ ⊔ G₂` of two simple graphs. -/
def disjUnionGraph {a b : ℕ} (G₁ : SimpleGraphSpec a) (G₂ : SimpleGraphSpec b) :
    SimpleGraphSpec (a + b) where
  adj u v :=
    if hu : u.val < a then
      if hv : v.val < a then G₁.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else
      if hv : v.val < a then false else G₂.adj ⟨u.val - a, by omega⟩ ⟨v.val - a, by omega⟩
  symm u v := by
    by_cases hu : u.val < a <;> by_cases hv : v.val < a
    · simp only [hu, hv, ↓reduceDIte]; exact G₁.symm _ _
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]; exact G₂.symm _ _
  irrefl u := by
    by_cases hu : u.val < a
    · simp only [hu, ↓reduceDIte]; exact G₁.irrefl _
    · simp only [hu, ↓reduceDIte]; exact G₂.irrefl _

/-- Multiplicative homomorphism identity on disjoint unions:
`homCount (disjUnionGraph H₁ H₂) G = homCount H₁ G * homCount H₂ G`. -/
theorem homCount_disjUnionGraph {a₁ a₂ b : ℕ} (H₁ : SimpleGraphSpec a₁) (H₂ : SimpleGraphSpec a₂)
    (G : SimpleGraphSpec b) :
    homCount (disjUnionGraph H₁ H₂) G = homCount H₁ G * homCount H₂ G := by
  unfold homCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => fun x : Fin (a₁ + a₂) =>
      if hx : x.val < a₁ then p.1 ⟨x.val, hx⟩ else p.2 ⟨x.val - a₁, by omega⟩)
    ?_ ?_ ?_
  · intro ⟨f₁, f₂⟩ hp
    obtain ⟨hf₁, hf₂⟩ := Finset.mem_product.mp hp
    have hf1 := (Finset.mem_filter.mp hf₁).2
    have hf2 := (Finset.mem_filter.mp hf₂).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v hadj => ?_⟩
    dsimp only [disjUnionGraph] at hadj
    by_cases hu : u.val < a₁ <;> by_cases hv : v.val < a₁
    · simp only [hu, hv, ↓reduceDIte] at hadj ⊢; exact hf1 _ _ hadj
    · simp [hu, hv] at hadj
    · simp [hu, hv] at hadj
    · simp only [hu, hv, ↓reduceDIte] at hadj ⊢; exact hf2 _ _ hadj
  · intro ⟨f₁, f₂⟩ _ ⟨g₁, g₂⟩ _ hEq
    apply Prod.ext
    · funext u
      have := congrFun hEq ⟨u.val, by omega⟩; simpa [u.isLt] using this
    · funext v
      have := congrFun hEq ⟨a₁ + v.val, by omega⟩
      have hn : ¬ (a₁ + v.val < a₁) := by omega
      have hs : a₁ + v.val - a₁ = v.val := by omega
      simpa [hn, hs] using this
  · intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    let f₁ : Fin a₁ → Fin b := fun u => f ⟨u.val, by omega⟩
    let f₂ : Fin a₂ → Fin b := fun v => f ⟨a₁ + v.val, by omega⟩
    refine ⟨(f₁, f₂), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v hadj =>
        hf' ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ (by dsimp [disjUnionGraph]; simp [u.isLt, v.isLt, hadj])⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v hadj =>
        hf' ⟨a₁ + u.val, by omega⟩ ⟨a₁ + v.val, by omega⟩ (by
          dsimp [disjUnionGraph]
          have h1 : ¬ (a₁ + u.val < a₁) := by omega
          have h2 : ¬ (a₁ + v.val < a₁) := by omega
          have s1 : a₁ + u.val - a₁ = u.val := by omega
          have s2 : a₁ + v.val - a₁ = v.val := by omega
          simp [h1, h2, s1, s2, hadj])⟩⟩, ?_⟩
    funext x
    by_cases hx : x.val < a₁
    · simp [f₁, hx]
    · simp only [hx, ↓reduceDIte, f₂]
      congr 1; apply Fin.ext; dsimp; omega

/-- `P_3 ⊔ K_2` on 5 vertices (disjoint union of a 3-vertex path and an isolated edge). -/
abbrev graphP3PlusK2 : SimpleGraphSpec 5 := disjUnionGraph graphP3 graphK2

/-- `2 K_2` matching on 4 vertices. -/
abbrev graph2K2 : SimpleGraphSpec 4 := matchingGraph 2

/-- `3 K_2` matching on 6 vertices. -/
abbrev graph3K2 : SimpleGraphSpec 6 := matchingGraph 3

/-- Star graph `K_{1, 3}` on 4 vertices. -/
abbrev graphK13 : SimpleGraphSpec 4 := starGraph 3

/-- Triangular prism graph `Prism = K_3 □ K_2` on 6 vertices (triangles `{0,1,2}` and `{3,4,5}`,
rungs `(0,3), (1,4), (2,5)`). -/
def prismGraph : SimpleGraphSpec 6 where
  adj u v :=
    decide ((u.val < 3 ∧ v.val < 3 ∧ u.val ≠ v.val) ∨
            (3 ≤ u.val ∧ 3 ≤ v.val ∧ u.val ≠ v.val) ∨
            (u.val + 3 = v.val) ∨ (v.val + 3 = u.val))
  symm u v := by simp only [decide_eq_decide]; tauto
  irrefl u := by simp

/-- Complete bipartite graph `K_{3, 3}` on 6 vertices (`{0, 1, 2}` fully joined to `{3, 4, 5}`). -/
def k33Graph : SimpleGraphSpec 6 where
  adj u v := decide ((u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3))
  symm u v := by simp only [decide_eq_decide]; tauto
  irrefl u := by simp

/-- Computable vertex degree in `Q : SimpleGraphSpec n`. -/
private def degOf {n : ℕ} (Q : SimpleGraphSpec n) (u : Fin n) : ℕ :=
  (List.finRange n).countP fun v => Q.adj u v

/-- Computable isomorphism verification: checks `n₁ = n₂` and that `ord : List (Fin n₁)` is a
nodup list of length `n₂` pulling `Q₂` back to `Q₁`. -/
private def checkOrderIsoExact {n₁ n₂ : ℕ} (Q₁ : SimpleGraphSpec n₁) (Q₂ : SimpleGraphSpec n₂)
    (ord : List (Fin n₁)) : Bool :=
  decide (n₁ = n₂) && decide (ord.length = n₂) && decide ord.Nodup &&
    (List.finRange n₂).all fun i =>
      (List.finRange n₂).all fun j =>
        match ord[i.val]?, ord[j.val]? with
        | some u, some v => decide (Q₁.adj u v = Q₂.adj i j)
        | _, _ => false

private theorem graphIso_of_checkOrderIsoExact {n₁ n₂ : ℕ}
    {Q₁ : SimpleGraphSpec n₁} {Q₂ : SimpleGraphSpec n₂} {ord : List (Fin n₁)}
    (h : checkOrderIsoExact Q₁ Q₂ ord = true) : GraphIso Q₁ Q₂ := by
  unfold checkOrderIsoExact at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, hlen⟩, hnd⟩, hadj⟩ := h
  subst hn
  let f : Fin n₁ → Fin n₁ := fun i => ord[i.val]'(by omega)
  have hinj : Function.Injective f := fun i j hEq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  let e : Fin n₁ ≃ Fin n₁ := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)).symm
  refine ⟨e, fun u v => ?_⟩
  have h1 := List.all_eq_true.mp (hadj (e u) (List.mem_finRange _)) (e v) (List.mem_finRange _)
  have hi : (e u).val < ord.length := by omega
  have hj : (e v).val < ord.length := by omega
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, decide_eq_true_eq] at h1
  have hfu : ord[(e u).val]'hi = u := (Equiv.ofBijective f _).apply_symm_apply u
  have hfv : ord[(e v).val]'hj = v := (Equiv.ofBijective f _).apply_symm_apply v
  rwa [hfu, hfv] at h1

/-- Basis of the 4 quotient isomorphism classes of `P_4`: `[K_2, P_3, K_3, P_4]`. -/
def basisP4 : Fin 4 → GraphObj
  | ⟨0, _⟩ => ⟨2, graphK2⟩
  | ⟨1, _⟩ => ⟨3, graphP3⟩
  | ⟨2, _⟩ => ⟨3, graphK3⟩
  | ⟨3, _⟩ => ⟨4, graphP4⟩

/-- Basis of the 8 quotient isomorphism classes of `3 K_2`:
`[K_2, P_3, K_3, 2K_2, K_{1,3}, P_4, P_3 + K_2, 3K_2]`. -/
def basis3K2 : Fin 8 → GraphObj
  | ⟨0, _⟩ => ⟨2, graphK2⟩
  | ⟨1, _⟩ => ⟨3, graphP3⟩
  | ⟨2, _⟩ => ⟨3, graphK3⟩
  | ⟨3, _⟩ => ⟨4, graph2K2⟩
  | ⟨4, _⟩ => ⟨4, graphK13⟩
  | ⟨5, _⟩ => ⟨4, graphP4⟩
  | ⟨6, _⟩ => ⟨5, graphP3PlusK2⟩
  | ⟨7, _⟩ => ⟨6, graph3K2⟩

/-- Computable classifier and canonical vertex order for independent quotients of `P_4`. -/
private def classifyAndOrderP4 (θ : SetPartition 4) : Fin 4 × List (Fin (rootsList θ).length) :=
  let Q := quotientGraph graphP4 θ
  let n := (rootsList θ).length
  let vs := List.finRange n
  let e2 := vs.foldl (fun acc u => acc + degOf Q u) 0
  if n = 2 then (⟨0, by omega⟩, vs)
  else if n = 3 then
    if e2 = 6 then (⟨2, by omega⟩, vs)
    else
      match vs.find? (fun u => decide (degOf Q u = 2)),
            vs.filter (fun u => decide (degOf Q u = 1)) with
      | some c, [a, b] => (⟨1, by omega⟩, [a, c, b])
      | _, _ => (⟨1, by omega⟩, vs)
  else
    match vs.filter (fun u => decide (degOf Q u = 1)) with
    | a :: _ =>
        match vs.find? (fun u => Q.adj a u) with
        | some b =>
            match vs.find? (fun u => Q.adj b u && decide (u ≠ a)) with
            | some c =>
                match vs.find? (fun u => Q.adj c u && decide (u ≠ b)) with
                | some d => (⟨3, by omega⟩, [a, b, c, d])
                | none => (⟨3, by omega⟩, vs)
            | none => (⟨3, by omega⟩, vs)
        | none => (⟨3, by omega⟩, vs)
    | [] => (⟨3, by omega⟩, vs)

/-- Computable classifier and canonical vertex order for independent quotients of `3 K_2`. -/
private def classifyAndOrder3K2 (θ : SetPartition 6) : Fin 8 × List (Fin (rootsList θ).length) :=
  let Q := quotientGraph graph3K2 θ
  let n := (rootsList θ).length
  let vs := List.finRange n
  let e2 := vs.foldl (fun acc u => acc + degOf Q u) 0
  let maxD := vs.foldl (fun acc u => max acc (degOf Q u)) 0
  if n = 2 then (⟨0, by omega⟩, vs)
  else if n = 3 then
    if e2 = 6 then (⟨2, by omega⟩, vs)
    else
      match vs.find? (fun u => decide (degOf Q u = 2)),
            vs.filter (fun u => decide (degOf Q u = 1)) with
      | some c, [a, b] => (⟨1, by omega⟩, [a, c, b])
      | _, _ => (⟨1, by omega⟩, vs)
  else if n = 4 then
    if e2 = 4 then
      match vs with
      | a :: rest =>
          match rest.find? (fun u => Q.adj a u) with
          | some b =>
              match rest.filter (fun u => decide (u ≠ b)) with
              | [c, d] => (⟨3, by omega⟩, [a, b, c, d])
              | _ => (⟨3, by omega⟩, vs)
          | none => (⟨3, by omega⟩, vs)
      | [] => (⟨3, by omega⟩, vs)
    else if maxD = 3 then
      match vs.find? (fun u => decide (degOf Q u = 3)),
            vs.filter (fun u => decide (degOf Q u = 1)) with
      | some c, [a, b, d] => (⟨4, by omega⟩, [c, a, b, d])
      | _, _ => (⟨4, by omega⟩, vs)
    else
      match vs.filter (fun u => decide (degOf Q u = 1)) with
      | a :: _ =>
          match vs.find? (fun u => Q.adj a u) with
          | some b =>
              match vs.find? (fun u => Q.adj b u && decide (u ≠ a)) with
              | some c =>
                  match vs.find? (fun u => Q.adj c u && decide (u ≠ b)) with
                  | some d => (⟨5, by omega⟩, [a, b, c, d])
                  | none => (⟨5, by omega⟩, vs)
              | none => (⟨5, by omega⟩, vs)
          | none => (⟨5, by omega⟩, vs)
      | [] => (⟨5, by omega⟩, vs)
  else if n = 5 then
    match vs.find? (fun u => decide (degOf Q u = 2)) with
    | some c =>
        match vs.filter (fun u => Q.adj c u),
              vs.filter (fun u => decide (u ≠ c) && !(Q.adj c u)) with
        | [a, b], [d, e] => (⟨6, by omega⟩, [a, c, b, d, e])
        | _, _ => (⟨6, by omega⟩, vs)
    | none => (⟨6, by omega⟩, vs)
  else
    -- `n = 6`: pair each vertex greedily with its unique matching partner!
    match vs with
    | a :: rest1 =>
        match rest1.find? (fun u => Q.adj a u) with
        | some b =>
            match rest1.filter (fun u => decide (u ≠ b)) with
            | c :: rest2 =>
                match rest2.find? (fun u => Q.adj c u) with
                | some d =>
                    match rest2.filter (fun u => decide (u ≠ d)) with
                    | [e, f] => (⟨7, by omega⟩, [a, b, c, d, e, f])
                    | _ => (⟨7, by omega⟩, vs)
                | none => (⟨7, by omega⟩, vs)
            | [] => (⟨7, by omega⟩, vs)
        | none => (⟨7, by omega⟩, vs)
    | [] => (⟨7, by omega⟩, vs)

/-- Choice-free `decide` verification: every independent partition of `P_4` maps isomorphically
onto its `basisP4` class. -/
private theorem classifyP4_all_valid :
    ((allPartitionsList 4).filter (fun θ => decide (IsIndepPart graphP4 θ))).all (fun θ =>
      let res := classifyAndOrderP4 θ
      checkOrderIsoExact (quotientGraph graphP4 θ) (basisP4 res.1).2 res.2) = true := by
  decide

/-- Choice-free `decide` verification: grouped Möbius sums of `P_4` across `[K_2, P_3, K_3, P_4]`
equal `[1, -2, -1, 1]`. -/
private theorem mobiusSumsP4_exact :
    let indep := (allPartitionsList 4).filter (fun θ => decide (IsIndepPart graphP4 θ))
    (indep.filter (fun θ => decide ((classifyAndOrderP4 θ).1 = 0))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = 1 ∧
    (indep.filter (fun θ => decide ((classifyAndOrderP4 θ).1 = 1))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = -2 ∧
    (indep.filter (fun θ => decide ((classifyAndOrderP4 θ).1 = 2))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = -1 ∧
    (indep.filter (fun θ => decide ((classifyAndOrderP4 θ).1 = 3))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = 1 := by
  decide

/-- Choice-free `decide` verification: every independent partition of `3 K_2` maps isomorphically
onto its `basis3K2` class. -/
private theorem classify3K2_all_valid :
    ((allPartitionsList 6).filter (fun θ => decide (IsIndepPart graph3K2 θ))).all (fun θ =>
      let res := classifyAndOrder3K2 θ
      checkOrderIsoExact (quotientGraph graph3K2 θ) (basis3K2 res.1).2 res.2) = true := by
  decide

/-- Choice-free `decide` verification: grouped Möbius sums of `3 K_2` across
`[K_2, P_3, K_3, 2K_2, K_{1,3}, P_4, P_3 + K_2, 3K_2]` equal `[16, -48, -8, 6, 16, 24, -12, 1]`. -/
private theorem mobiusSums3K2_exact :
    let indep := (allPartitionsList 6).filter (fun θ => decide (IsIndepPart graph3K2 θ))
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 0))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = 16 ∧
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 1))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = -48 ∧
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 2))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = -8 ∧
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 3))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = 6 ∧
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 4))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = 16 ∧
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 5))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = 24 ∧
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 6))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = -12 ∧
    (indep.filter (fun θ => decide ((classifyAndOrder3K2 θ).1 = 7))).foldl
        (fun acc θ => acc + mobiusPart θ) 0 = 1 := by
  decide

/-- Exact automorphism count `|Aut(P_4)| = 2`. -/
theorem autCount_graphP4 : autCount graphP4 = 2 := by
  unfold autCount
  have hcard : ∀ S : Finset (Equiv.Perm (Fin 4)),
      S = Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => IsAut graphP4 σ) → S.card = 2 := by
    intro S hS; subst hS; decide
  exact hcard _ rfl

/-- Exact automorphism count `|Aut(3 K_2)| = 48`. -/
theorem autCount_graph3K2 : autCount graph3K2 = 48 := by
  -- Every automorphism of `3K_2` permutes the 3 pairs (`3! = 6`) and flips each pair (`2^3 = 8`):
  -- direct cardinality via bijection `Equiv.Perm (Fin 3) × (Fin 3 → Bool) ≃ {σ | IsAut graph3K2 σ}`!
  unfold autCount
  have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => IsAut graph3K2 σ).card =
      (Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool))).card := by
    symm
    refine Finset.card_bij
      (fun (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) _ =>
        { toFun := fun x =>
            ⟨2 * (p.1 ⟨x.val / 2, by omega⟩).val +
              if p.2 ⟨x.val / 2, by omega⟩ then 1 - x.val % 2 else x.val % 2, by
              have := (p.1 ⟨x.val / 2, by omega⟩).isLt; split_ifs <;> omega⟩
          invFun := fun y =>
            let blk : Fin 3 := p.1.symm ⟨y.val / 2, by omega⟩
            ⟨2 * blk.val + if p.2 blk then 1 - y.val % 2 else y.val % 2, by
              have := blk.isLt; split_ifs <;> omega⟩
          left_inv := fun x => by
            apply Fin.ext; dsimp only
            have hd : (2 * (p.1 ⟨x.val / 2, by omega⟩).val +
                if p.2 ⟨x.val / 2, by omega⟩ then 1 - x.val % 2 else x.val % 2) / 2 =
                (p.1 ⟨x.val / 2, by omega⟩).val := by split_ifs <;> omega
            have hm : (2 * (p.1 ⟨x.val / 2, by omega⟩).val +
                if p.2 ⟨x.val / 2, by omega⟩ then 1 - x.val % 2 else x.val % 2) % 2 =
                if p.2 ⟨x.val / 2, by omega⟩ then 1 - x.val % 2 else x.val % 2 := by split_ifs <;> omega
            have hblk : p.1.symm ⟨(2 * (p.1 ⟨x.val / 2, by omega⟩).val +
                if p.2 ⟨x.val / 2, by omega⟩ then 1 - x.val % 2 else x.val % 2) / 2, by
                have := (p.1 ⟨x.val / 2, by omega⟩).isLt; split_ifs <;> omega⟩ =
                ⟨x.val / 2, by omega⟩ := by
              have hEq : (⟨(2 * (p.1 ⟨x.val / 2, by omega⟩).val +
                  if p.2 ⟨x.val / 2, by omega⟩ then 1 - x.val % 2 else x.val % 2) / 2, by
                  have := (p.1 ⟨x.val / 2, by omega⟩).isLt; split_ifs <;> omega⟩ : Fin 3) =
                  p.1 ⟨x.val / 2, by omega⟩ := Fin.ext hd
              rw [hEq, Equiv.symm_apply_apply]
            rw [hblk, hm]; cases p.2 ⟨x.val / 2, by omega⟩ <;> simp <;> omega
          right_inv := fun y => by
            apply Fin.ext; dsimp only
            set blk : Fin 3 := p.1.symm ⟨y.val / 2, by omega⟩
            have hd : (2 * blk.val + if p.2 blk then 1 - y.val % 2 else y.val % 2) / 2 = blk.val := by
              split_ifs <;> omega
            have hm : (2 * blk.val + if p.2 blk then 1 - y.val % 2 else y.val % 2) % 2 =
                if p.2 blk then 1 - y.val % 2 else y.val % 2 := by split_ifs <;> omega
            have hblk : (⟨(2 * blk.val + if p.2 blk then 1 - y.val % 2 else y.val % 2) / 2, by
                have := blk.isLt; split_ifs <;> omega⟩ : Fin 3) = blk := Fin.ext hd
            rw [hblk, hm]
            have hp : (p.1 blk).val = y.val / 2 := by
              dsimp only [blk]; rw [Equiv.apply_symm_apply]
            rw [hp]; cases p.2 blk <;> simp <;> omega })
      ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v
      dsimp only [graph3K2, matchingGraph]
      simp only [decide_eq_decide, Equiv.coe_fn_mk]
      have hdu : (2 * (p.1 ⟨u.val / 2, by omega⟩).val +
          if p.2 ⟨u.val / 2, by omega⟩ then 1 - u.val % 2 else u.val % 2) / 2 =
          (p.1 ⟨u.val / 2, by omega⟩).val := by split_ifs <;> omega
      have hdv : (2 * (p.1 ⟨v.val / 2, by omega⟩).val +
          if p.2 ⟨v.val / 2, by omega⟩ then 1 - v.val % 2 else v.val % 2) / 2 =
          (p.1 ⟨v.val / 2, by omega⟩).val := by split_ifs <;> omega
      rw [hdu, hdv]
      constructor
      · rintro ⟨hd, hne⟩
        have hblk : (⟨u.val / 2, by omega⟩ : Fin 3) = ⟨v.val / 2, by omega⟩ :=
          p.1.injective (Fin.ext hd)
        have hduv : u.val / 2 = v.val / 2 := congrArg Fin.val hblk
        refine ⟨hduv, fun heq => hne ?_⟩
        rw [hblk, heq]
      · rintro ⟨hduv, hne⟩
        have hblk : (⟨u.val / 2, by omega⟩ : Fin 3) = ⟨v.val / 2, by omega⟩ := Fin.ext hduv
        rw [hblk]
        refine ⟨rfl, ?_⟩
        split_ifs <;> omega
    · intro p₁ _ p₂ _ hEq
      have hπ : p₁.1 = p₂.1 := by
        ext i
        have h0 := congrArg (fun σ : Equiv.Perm (Fin 6) => (σ ⟨2 * i.val, by omega⟩).val / 2) hEq
        simp only [Equiv.coe_fn_mk] at h0
        have hd0 : (2 * i.val) / 2 = i.val := by omega
        have hi : (⟨(2 * i.val) / 2, by have := i.isLt; omega⟩ : Fin 3) = i := Fin.ext hd0
        rw [hi] at h0
        have hl : (2 * (p₁.1 i).val + if p₁.2 i then 1 - (2 * i.val) % 2 else (2 * i.val) % 2) / 2 =
            (p₁.1 i).val := by split_ifs <;> omega
        have hr : (2 * (p₂.1 i).val + if p₂.2 i then 1 - (2 * i.val) % 2 else (2 * i.val) % 2) / 2 =
            (p₂.1 i).val := by split_ifs <;> omega
        rw [hl, hr] at h0; exact h0
      apply Prod.ext hπ
      funext i
      have h0 := congrArg (fun σ : Equiv.Perm (Fin 6) => (σ ⟨2 * i.val, by omega⟩).val % 2) hEq
      simp only [Equiv.coe_fn_mk] at h0
      have hi : (⟨(2 * i.val) / 2, by have := i.isLt; omega⟩ : Fin 3) = i := Fin.ext (by dsimp; omega)
      have hm0 : (2 * i.val) % 2 = 0 := by omega
      rw [hi, hm0] at h0
      cases hb1 : p₁.2 i <;> cases hb2 : p₂.2 i <;> simp [hb1, hb2] at h0 ⊢
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hpair : ∀ i : Fin 3,
          (σ ⟨2 * i.val, by omega⟩).val / 2 = (σ ⟨2 * i.val + 1, by omega⟩).val / 2 := by
        intro i
        have hadj : graph3K2.adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = true := by
          dsimp [graph3K2, matchingGraph]; simp; omega
        rw [← hσ] at hadj
        dsimp [graph3K2, matchingGraph] at hadj
        exact (of_decide_eq_true hadj).1
      let πFun : Fin 3 → Fin 3 := fun i => ⟨(σ ⟨2 * i.val, by omega⟩).val / 2, by omega⟩
      have hπ_inj : Function.Injective πFun := by
        intro i j hEq
        by_contra hne
        have hdiv : (σ ⟨2 * i.val, by omega⟩).val / 2 = (σ ⟨2 * j.val, by omega⟩).val / 2 :=
          congrArg Fin.val hEq
        have hne_val : (σ ⟨2 * i.val, by omega⟩).val ≠ (σ ⟨2 * j.val, by omega⟩).val := fun h =>
          hne (Fin.ext (by have := congrArg Fin.val (σ.injective (Fin.ext h)); dsimp at this; omega))
        have hadj' : graph3K2.adj (σ ⟨2 * i.val, by omega⟩) (σ ⟨2 * j.val, by omega⟩) = true := by
          dsimp [graph3K2, matchingGraph]; exact decide_eq_true ⟨hdiv, hne_val⟩
        rw [hσ] at hadj'
        dsimp [graph3K2, matchingGraph] at hadj'
        have h0 := (of_decide_eq_true hadj').1
        exact hne (Fin.ext (by omega))
      let π : Equiv.Perm (Fin 3) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
      let fl : Fin 3 → Bool := fun i => decide ((σ ⟨2 * i.val, by omega⟩).val % 2 = 1)
      refine ⟨(π, fl), Finset.mem_univ _, ?_⟩
      ext x
      have hx : x.val % 2 = 0 ∨ x.val % 2 = 1 := by omega
      let i : Fin 3 := ⟨x.val / 2, by omega⟩
      have hπi : (π i).val = (σ ⟨2 * i.val, by omega⟩).val / 2 := rfl
      rcases hx with hx0 | hx1
      · have hxEq : x = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        simp only [Equiv.coe_fn_mk]
        change 2 * (π i).val + (if fl i = true then 1 - x.val % 2 else x.val % 2) = (σ x).val
        rw [hx0, hπi, congrArg (fun z => (σ z).val) hxEq]
        cases hfl : fl i
        · dsimp [fl] at hfl; simp at hfl
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · dsimp [fl] at hfl; simp at hfl
          simp only [↓reduceIte]; omega
      · have hxEq : x = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hne_im : (σ ⟨2 * i.val, by omega⟩).val ≠ (σ ⟨2 * i.val + 1, by omega⟩).val := fun h => by
          have := congrArg Fin.val (σ.injective (Fin.ext h)); dsimp at this; omega
        have hp := hpair i
        simp only [Equiv.coe_fn_mk]
        change 2 * (π i).val + (if fl i = true then 1 - x.val % 2 else x.val % 2) = (σ x).val
        rw [hx1, hπi, congrArg (fun z => (σ z).val) hxEq]
        cases hfl : fl i
        · dsimp [fl] at hfl; simp at hfl
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · dsimp [fl] at hfl; simp at hfl
          simp only [↓reduceIte]; omega
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  decide

private theorem foldl_add_eq_sum {α : Type} (f : α → ℤ) (xs : List α) (init : ℤ) :
    xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; ring

/-- Helper converting a `Finset` sum over independent partitions into a grouped sum over basis
classes using a verified computable classifier. -/
private theorem sum_indep_grouped {a m b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
    (basis : Fin m → GraphObj)
    (cls : SetPartition a → Fin m)
    (hiso : ∀ θ : SetPartition a, IsIndepPart H θ → GraphIso (quotientGraph H θ) (basis (cls θ)).2) :
    letI := fintypeSetPartition a
    (∑ θ ∈ Finset.univ.filter (fun θ : SetPartition a => IsIndepPart H θ),
        mobiusPart θ * (quotHomCount H θ G : ℤ)) =
      ∑ j : Fin m,
        (((allPartitionsList a).filter (fun θ => decide (IsIndepPart H θ))).filter
          (fun θ => decide (cls θ = j))).foldl (fun acc θ => acc + mobiusPart θ) 0 *
        (homCount (basis j).2 G : ℤ) := by
  let _ := fintypeSetPartition a
  let indepL := (allPartitionsList a).filter (fun θ => decide (IsIndepPart H θ))
  have hnd : indepL.Nodup := (nodup_allPartitionsList a).filter _
  have hset : Finset.univ.filter (fun θ : SetPartition a => IsIndepPart H θ) = indepL.toFinset := by
    ext θ; simp [indepL, mem_allPartitionsList]
  rw [hset]
  have hpart : indepL.toFinset = (Finset.univ : Finset (Fin m)).biUnion fun j =>
      (indepL.filter fun θ => decide (cls θ = j)).toFinset := by
    ext θ; simp [Finset.mem_biUnion, indepL]
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hndj : (indepL.filter fun θ => decide (cls θ = j)).Nodup := hnd.filter _
    rw [foldl_add_eq_sum mobiusPart _ 0, zero_add]
    have hsum_j : ∑ θ ∈ (indepL.filter fun θ => decide (cls θ = j)).toFinset,
        mobiusPart θ * (quotHomCount H θ G : ℤ) =
        ∑ θ ∈ (indepL.filter fun θ => decide (cls θ = j)).toFinset,
          mobiusPart θ * (homCount (basis j).2 G : ℤ) := by
      refine Finset.sum_congr rfl fun θ hθ => ?_
      rw [List.mem_toFinset, List.mem_filter, List.mem_filter] at hθ
      have hcl : cls θ = j := of_decide_eq_true hθ.2
      have hind : IsIndepPart H θ := of_decide_eq_true hθ.1.2
      have hq : quotHomCount H θ G = homCount (basis j).2 G := by
        dsimp only [quotHomCount]
        simp only [hind, ↓reduceIte]
        rw [← hcl]; exact homCount_congr_left (hiso θ hind) G
      rw [hq]
    rw [hsum_j, ← Finset.sum_mul, List.sum_toFinset _ hndj]
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro θ h1 h2
    rw [List.mem_toFinset, List.mem_filter] at h1 h2
    exact hne ((of_decide_eq_true h1.2).symm.trans (of_decide_eq_true h2.2))

/-- **Universal Exact Möbius Expansion for `P_4` (`sub_P4_mobius_exact`):**
for EVERY finite host graph `G`,
`2 * sub(P_4, G) = hom(P_4, G) - hom(K_3, G) - 2 * hom(P_3, G) + hom(K_2, G)`.
In particular `P_4` has treewidth `1` yet its triangle quotient `K_3` (`tw = 2`) has nonzero
coefficient `-1`. -/
theorem sub_P4_mobius_exact {b : ℕ} (G : SimpleGraphSpec b) :
    2 * (subCount graphP4 G : ℤ) =
      (homCount graphP4 G : ℤ) - (homCount graphK3 G : ℤ) -
        2 * (homCount graphP3 G : ℤ) + (homCount graphK2 G : ℤ) := by
  have hbase := autCount_mul_subCount_eq_sum_mobius_quotHom graphP4 G
  rw [autCount_graphP4, sum_mobius_quotHom_eq_filter_indep] at hbase
  have hiso : ∀ θ : SetPartition 4, IsIndepPart graphP4 θ →
      GraphIso (quotientGraph graphP4 θ) (basisP4 (classifyAndOrderP4 θ).1).2 := by
    intro θ hind
    have hall := List.all_eq_true.mp classifyP4_all_valid θ
      (List.mem_filter.mpr ⟨mem_allPartitionsList θ, decide_eq_true hind⟩)
    exact graphIso_of_checkOrderIsoExact hall
  rw [sum_indep_grouped graphP4 G basisP4 (fun θ => (classifyAndOrderP4 θ).1) hiso] at hbase
  rw [Fin.sum_univ_four] at hbase
  obtain ⟨h0, h1, h2, h3⟩ := mobiusSumsP4_exact
  dsimp only [basisP4] at hbase
  rw [h0, h1, h2, h3] at hbase
  push_cast at hbase
  linarith

/-- **Universal Exact Möbius Expansion for `3 K_2` (`sub_3K2_mobius_exact`):**
for EVERY finite host graph `G`,
`48 * sub(3K_2, G) = hom(3K_2, G) - 12 * hom(P_3 + K_2, G) + 6 * hom(2K_2, G) + 24 * hom(P_4, G)`
`+ 16 * hom(K_{1,3}, G) - 8 * hom(K_3, G) - 48 * hom(P_3, G) + 16 * hom(K_2, G)`.
In particular `3K_2` has treewidth `1` yet its triangle quotient `K_3` (`tw = 2`) carries nonzero
coefficient `-8`. -/
theorem sub_3K2_mobius_exact {b : ℕ} (G : SimpleGraphSpec b) :
    48 * (subCount graph3K2 G : ℤ) =
      (homCount graph3K2 G : ℤ) - 12 * (homCount graphP3PlusK2 G : ℤ) +
        6 * (homCount graph2K2 G : ℤ) + 24 * (homCount graphP4 G : ℤ) +
        16 * (homCount graphK13 G : ℤ) - 8 * (homCount graphK3 G : ℤ) -
        48 * (homCount graphP3 G : ℤ) + 16 * (homCount graphK2 G : ℤ) := by
  have hbase := autCount_mul_subCount_eq_sum_mobius_quotHom graph3K2 G
  rw [autCount_graph3K2, sum_mobius_quotHom_eq_filter_indep] at hbase
  have hiso : ∀ θ : SetPartition 6, IsIndepPart graph3K2 θ →
      GraphIso (quotientGraph graph3K2 θ) (basis3K2 (classifyAndOrder3K2 θ).1).2 := by
    intro θ hind
    have hall := List.all_eq_true.mp classify3K2_all_valid θ
      (List.mem_filter.mpr ⟨mem_allPartitionsList θ, decide_eq_true hind⟩)
    exact graphIso_of_checkOrderIsoExact hall
  rw [sum_indep_grouped graph3K2 G basis3K2 (fun θ => (classifyAndOrder3K2 θ).1) hiso] at hbase
  rw [Fin.sum_univ_eight] at hbase
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := mobiusSums3K2_exact
  dsimp only [basis3K2] at hbase
  rw [h0, h1, h2, h3, h4, h5, h6, h7] at hbase
  push_cast at hbase
  linarith

/-- Multiplicative factorization `hom(2K_2, G) = hom(K_2, G) ^ 2`. -/
theorem homCount_graph2K2 {b : ℕ} (G : SimpleGraphSpec b) :
    homCount graph2K2 G = homCount graphK2 G * homCount graphK2 G := by
  have hiso : GraphIso graph2K2 (disjUnionGraph graphK2 graphK2) := by
    refine ⟨Equiv.refl (Fin 4), fun u v => ?_⟩
    fin_cases u <;> fin_cases v <;> decide
  rw [homCount_congr_left hiso G, homCount_disjUnionGraph]

/-- Multiplicative factorization `hom(3K_2, G) = hom(K_2, G) ^ 3`. -/
theorem homCount_graph3K2 {b : ℕ} (G : SimpleGraphSpec b) :
    homCount graph3K2 G = homCount graphK2 G * homCount graphK2 G * homCount graphK2 G := by
  have hiso : GraphIso graph3K2 (disjUnionGraph graph2K2 graphK2) := by
    refine ⟨Equiv.refl (Fin 6), fun u v => ?_⟩
    fin_cases u <;> fin_cases v <;> decide
  rw [homCount_congr_left hiso G, homCount_disjUnionGraph, homCount_graph2K2]

/-- Choice-free `decide` executable homomorphism counts on `Prism`, `C_6`, `K_{3,3}`, `K_3`,
`C_4`, and `K_4` (all patterns have `≤ 4` vertices so `homCountExec` evaluates in milliseconds). -/
theorem witness_motif_homCountExec_values :
    homCountExec graphK2 prismGraph = 18 ∧
    homCountExec graphP3 prismGraph = 54 ∧
    homCountExec graphK3 prismGraph = 12 ∧
    homCountExec graphP4 prismGraph = 162 ∧
    homCountExec graphK13 prismGraph = 162 ∧
    homCountExec graphK2 (cycleGraph 6) = 12 ∧
    homCountExec graphP3 (cycleGraph 6) = 24 ∧
    homCountExec graphK3 (cycleGraph 6) = 0 ∧
    homCountExec graphP4 (cycleGraph 6) = 48 ∧
    homCountExec graphK13 (cycleGraph 6) = 48 ∧
    homCountExec graphK2 k33Graph = 18 ∧
    homCountExec graphP3 k33Graph = 54 ∧
    homCountExec graphK3 k33Graph = 0 ∧
    homCountExec graphP4 k33Graph = 162 ∧
    homCountExec graphK13 k33Graph = 162 ∧
    homCountExec graphK2 graphK3 = 6 ∧
    homCountExec graphP3 graphK3 = 12 ∧
    homCountExec graphK3 graphK3 = 6 ∧
    homCountExec graphP4 graphK3 = 24 ∧
    homCountExec graphK2 graphC4 = 8 ∧
    homCountExec graphP3 graphC4 = 16 ∧
    homCountExec graphK3 graphC4 = 0 ∧
    homCountExec graphP4 graphC4 = 32 ∧
    homCountExec graphK2 (completeGraph 4) = 12 ∧
    homCountExec graphP3 (completeGraph 4) = 36 ∧
    homCountExec graphK3 (completeGraph 4) = 24 ∧
    homCountExec graphP4 (completeGraph 4) = 108 := by
  decide

/-- **Exact Finite Host-Graph Witnesses for `sub(3K_2, ·)` and `sub(P_4, ·)`:**
proves choice-free exact subgraph counts across `Prism`, `C_6`, `K_{3,3}`, `K_3`, `C_4`, and `K_4`,
notably `sub(3K_2, Prism) = 4`, `sub(3K_2, C_6) = 2`, `sub(3K_2, K_{3,3}) = 6`, `sub(P_4, K_3) = 0`,
`sub(P_4, C_4) = 4`, `sub(P_4, K_4) = 12`, and `sub(P_4, Prism) = 30`. -/
theorem witness_sub_3K2_and_P4_host_graphs :
    subCount graph3K2 prismGraph = 4 ∧
    subCount graph3K2 (cycleGraph 6) = 2 ∧
    subCount graph3K2 k33Graph = 6 ∧
    subCount graphP4 graphK3 = 0 ∧
    subCount graphP4 graphC4 = 4 ∧
    subCount graphP4 (completeGraph 4) = 12 ∧
    subCount graphP4 prismGraph = 30 := by
  obtain ⟨hp_k2, hp_p3, hp_k3, hp_p4, hp_k13,
          hc6_k2, hc6_p3, hc6_k3, hc6_p4, hc6_k13,
          hk33_k2, hk33_p3, hk33_k3, hk33_p4, hk33_k13,
          hk3_k2, hk3_p3, hk3_k3, hk3_p4,
          hc4_k2, hc4_p3, hc4_k3, hc4_p4,
          hk4_k2, hk4_p3, hk4_k3, hk4_p4⟩ := witness_motif_homCountExec_values
  simp only [homCountExec_eq_homCount] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := sub_3K2_mobius_exact prismGraph
    rw [homCount_graph3K2, homCount_disjUnionGraph, homCount_graph2K2,
      hp_k2, hp_p3, hp_k3, hp_p4, hp_k13] at h
    omega
  · have h := sub_3K2_mobius_exact (cycleGraph 6)
    rw [homCount_graph3K2, homCount_disjUnionGraph, homCount_graph2K2,
      hc6_k2, hc6_p3, hc6_k3, hc6_p4, hc6_k13] at h
    omega
  · have h := sub_3K2_mobius_exact k33Graph
    rw [homCount_graph3K2, homCount_disjUnionGraph, homCount_graph2K2,
      hk33_k2, hk33_p3, hk33_k3, hk33_p4, hk33_k13] at h
    omega
  · have h := sub_P4_mobius_exact graphK3
    rw [hk3_k2, hk3_p3, hk3_k3, hk3_p4] at h; omega
  · have h := sub_P4_mobius_exact graphC4
    rw [hc4_k2, hc4_p3, hc4_k3, hc4_p4] at h; omega
  · have h := sub_P4_mobius_exact (completeGraph 4)
    rw [hk4_k2, hk4_p3, hk4_k3, hk4_p4] at h; omega
  · have h := sub_P4_mobius_exact prismGraph
    rw [hp_k2, hp_p3, hp_k3, hp_p4] at h; omega

/-! ## Section 2: Fast-Matrix-Multiplication Sharpness Guard (`O(n^{ω k / 3})`) -/

/-- `0/1` adjacency matrix `A(G) ∈ ℕ^{b × b}` of a simple graph `G : SimpleGraphSpec b`. -/
def adjMat {b : ℕ} (G : SimpleGraphSpec b) : Matrix (Fin b) (Fin b) ℕ :=
  Matrix.of fun u v => if G.adj u v then 1 else 0

/-- **Triangle-Trace Identity (`trace_adjMat_cube_eq_homCount_K3`):**
`Matrix.trace (adjMat G ^ 3) = homCount graphK3 G`. -/
theorem trace_adjMat_cube_eq_homCount_K3 {b : ℕ} (G : SimpleGraphSpec b) :
    Matrix.trace (adjMat G ^ 3) = homCount graphK3 G := by
  have hpow : adjMat G ^ 3 = adjMat G * adjMat G * adjMat G := by
    rw [pow_succ, pow_succ, pow_one]
  rw [hpow, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, adjMat, Matrix.of_apply]
  trans ∑ x : Fin b, ∑ y : Fin b, ∑ z : Fin b,
      if G.adj x y = true ∧ G.adj y z = true ∧ G.adj z x = true then (1 : ℕ) else 0
  · refine Finset.sum_congr rfl fun x _ => ?_
    trans ∑ z : Fin b, ∑ y : Fin b,
        ((if G.adj x y = true then 1 else 0) * (if G.adj y z = true then 1 else 0)) *
        (if G.adj z x = true then 1 else 0)
    · refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      cases G.adj x y <;> cases G.adj y z <;> cases G.adj z x <;> simp
  · -- Match the triple sum against `homCount graphK3 G`.
    unfold homCount
    rw [← Finset.sum_product', ← Finset.sum_product', Finset.sum_boole]
    norm_cast
    refine Finset.card_bij
      (fun p _ => fun i : Fin 3 =>
        if i.val = 0 then p.1.1 else if i.val = 1 then p.1.2 else p.2)
      ?_ ?_ ?_
    · intro ⟨⟨x, y⟩, z⟩ hp
      obtain ⟨_, hxy, hyz, hzx⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v hadj => ?_⟩
      fin_cases u <;> fin_cases v
      all_goals
        simp only [graphK3, completeGraph, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          ↓reduceIte, OfNat.ofNat_ne_zero, Nat.one_ne_zero, Nat.reduceEqDiff,
          decide_eq_true_eq] at hadj ⊢
      · exact absurd rfl hadj
      · exact hxy
      · rw [G.symm]; exact hzx
      · rw [G.symm]; exact hxy
      · exact absurd rfl hadj
      · exact hyz
      · exact hzx
      · rw [G.symm]; exact hyz
      · exact absurd rfl hadj
    · intro ⟨⟨x₁, y₁⟩, z₁⟩ _ ⟨⟨x₂, y₂⟩, z₂⟩ _ hEq
      have h0 := congrFun hEq ⟨0, by omega⟩
      have h1 := congrFun hEq ⟨1, by omega⟩
      have h2 := congrFun hEq ⟨2, by omega⟩
      simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h0 h1 h2
      exact Prod.ext (Prod.ext h0 h1) h2
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine ⟨((f ⟨0, by omega⟩, f ⟨1, by omega⟩), f ⟨2, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩,
          hf' ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide),
          hf' ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide),
          hf' ⟨2, by omega⟩ ⟨0, by omega⟩ (by decide)⟩, ?_⟩
      funext i; fin_cases i <;> rfl

/-- Decode an index `x : Fin (b ^ r)` into an `r`-tuple `Fin r → Fin b` (for `0 < b`). -/
def decodeTuple {b : ℕ} (hb : 0 < b) (r : ℕ) (x : Fin (b ^ r)) : Fin r → Fin b :=
  fun i => ⟨(x.val / b ^ i.val) % b, Nat.mod_lt _ hb⟩

/-- Encode an `r`-tuple `t : Fin r → Fin b` into `Fin (b ^ r)`. -/
def encodeTuple {b r : ℕ} (t : Fin r → Fin b) : Fin (b ^ r) :=
  ⟨∑ i : Fin r, (t i).val * b ^ i.val, by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Fin.sum_univ_castSucc, pow_succ']
        have h1 := ih (fun i : Fin r => t i.castSucc)
        have h2 : ((t (Fin.last r)).val + 1) * b ^ r ≤ b * b ^ r :=
          Nat.mul_le_mul_right _ (t (Fin.last r)).isLt
        have h3 : ((t (Fin.last r)).val + 1) * b ^ r =
            (t (Fin.last r)).val * b ^ r + b ^ r := by ring
        simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
        omega⟩

private theorem decodeTuple_encodeTuple {b : ℕ} (hb : 0 < b) :
    ∀ {r : ℕ} (t : Fin r → Fin b), decodeTuple hb r (encodeTuple t) = t
  | 0, t => funext fun i => i.elim0
  | r + 1, t => by
      have hdecomp : (encodeTuple t).val =
          (t 0).val + b * (encodeTuple (fun j : Fin r => t j.succ)).val := by
        dsimp only [encodeTuple]
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hmod0 : (encodeTuple t).val % b = (t 0).val := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (t 0).isLt]
      have hdiv0 : (encodeTuple t).val / b = (encodeTuple (fun j : Fin r => t j.succ)).val := by
        rw [hdecomp, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (t 0).isLt, Nat.zero_add]
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · apply Fin.ext; simp [decodeTuple, hmod0]
      · have ih := congrFun (decodeTuple_encodeTuple hb (fun k : Fin r => t k.succ)) i
        apply Fin.ext
        have hEq := congrArg Fin.val ih
        dsimp only [decodeTuple] at hEq ⊢
        rw [Fin.val_succ, pow_succ' b i.val, ← Nat.div_div_eq_div_mul, hdiv0]
        exact hEq

private theorem encodeTuple_decodeTuple {b : ℕ} (hb : 0 < b) :
    ∀ {r : ℕ} (x : Fin (b ^ r)), encodeTuple (decodeTuple hb r x) = x
  | 0, x => Fin.ext (by have := x.isLt; simp at this ⊢; omega)
  | r + 1, x => by
      apply Fin.ext
      dsimp only [encodeTuple]
      rw [Fin.sum_univ_succ]
      have hdiv_lt : x.val / b < b ^ r :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (by rw [pow_succ']))
      have ih := congrArg Fin.val (encodeTuple_decodeTuple hb (r := r) ⟨x.val / b, hdiv_lt⟩)
      dsimp only [encodeTuple] at ih
      have hshift : ∀ j : Fin r,
          (decodeTuple hb (r + 1) x j.succ).val * b ^ j.succ.val =
            b * ((decodeTuple hb r ⟨x.val / b, hdiv_lt⟩ j).val * b ^ j.val) := by
        intro j
        dsimp only [decodeTuple]
        rw [Fin.val_succ, pow_succ' b j.val, ← Nat.div_div_eq_div_mul]; ring
      have hsum : ∑ j : Fin r, (decodeTuple hb (r + 1) x j.succ).val * b ^ j.succ.val =
          b * (x.val / b) := by
        rw [← ih, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hshift j
      rw [hsum]
      simp only [decodeTuple, Fin.val_zero, pow_zero, Nat.div_one, mul_one]
      have := Nat.div_add_mod x.val b; omega

/-- Nešetřil–Poljak ordered `r`-clique auxiliary graph on `b ^ r` vertices (`r ≥ 1`):
two vertices `x, y : Fin (b ^ r)` are adjacent iff both decode to ordered `r`-cliques in `G` and
every vertex of `x` is adjacent in `G` to every vertex of `y`. -/
def cliqueTupleGraph (r : ℕ) {b : ℕ} (G : SimpleGraphSpec b) : SimpleGraphSpec (b ^ r) where
  adj x y :=
    if hb : 0 < b then
      if 0 < r then
        let tx := decodeTuple hb r x
        let ty := decodeTuple hb r y
        (List.finRange r).all (fun i => (List.finRange r).all fun j =>
          if i = j then true else G.adj (tx i) (tx j)) &&
        (List.finRange r).all (fun i => (List.finRange r).all fun j =>
          if i = j then true else G.adj (ty i) (ty j)) &&
        (List.finRange r).all (fun i => (List.finRange r).all fun j => G.adj (tx i) (ty j))
      else false
    else false
  symm x y := by
    by_cases hb : 0 < b
    · by_cases hr : 0 < r
      · simp only [hb, hr, ↓reduceDIte, ↓reduceIte]
        have hcross : ((List.finRange r).all fun i => (List.finRange r).all fun j =>
              G.adj (decodeTuple hb r x i) (decodeTuple hb r y j)) =
            ((List.finRange r).all fun i => (List.finRange r).all fun j =>
              G.adj (decodeTuple hb r y i) (decodeTuple hb r x j)) := by
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true, List.mem_finRange, true_implies]
          exact ⟨fun h i j => by rw [G.symm]; exact h j i,
            fun h i j => by rw [G.symm]; exact h j i⟩
        rw [hcross]
        cases ((List.finRange r).all fun i => (List.finRange r).all fun j =>
            if i = j then true else G.adj (decodeTuple hb r x i) (decodeTuple hb r x j)) <;>
          cases ((List.finRange r).all fun i => (List.finRange r).all fun j =>
            if i = j then true else G.adj (decodeTuple hb r y i) (decodeTuple hb r y j)) <;>
          simp
      · simp [hb, hr]
    · simp [hb]
  irrefl x := by
    by_cases hb : 0 < b
    · by_cases hr : 0 < r
      · simp only [hb, hr, ↓reduceDIte, ↓reduceIte, Bool.and_eq_false_iff]
        right
        rw [Bool.eq_false_iff]
        intro hall
        have h0 := List.all_eq_true.mp (List.all_eq_true.mp hall ⟨0, hr⟩ (List.mem_finRange _))
          ⟨0, hr⟩ (List.mem_finRange _)
        rw [G.irrefl] at h0; cases h0
      · simp [hb, hr]
    · simp [hb]

/-- **Nešetřil–Poljak Matrix-Multiplication Clique Reduction
(`homCount_completeGraph_3r_eq_trace_cube`):**
for every `r ≥ 1` and every host graph `G : SimpleGraphSpec b`,
`homCount (completeGraph (3 * r)) G = Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3)`,
reducing `#Hom(K_{3r}, G)` to cubing a `b^r × b^r` `0/1` adjacency matrix. -/
theorem homCount_completeGraph_3r_eq_trace_cube (r : ℕ) (hr : 1 ≤ r)
    {b : ℕ} (G : SimpleGraphSpec b) :
    homCount (completeGraph (3 * r)) G = Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3) := by
  rw [trace_adjMat_cube_eq_homCount_K3]
  by_cases hb : 0 < b
  · have hrpos : 0 < r := by omega
    unfold homCount
    refine Finset.card_bij
      (fun (f : Fin (3 * r) → Fin b) _ => fun blk : Fin 3 =>
        encodeTuple (fun i : Fin r => f ⟨blk.val * r + i.val, by
          have := blk.isLt; have := i.isLt
          calc blk.val * r + i.val < blk.val * r + r := Nat.add_lt_add_left i.isLt _
            _ = (blk.val + 1) * r := (Nat.succ_mul _ _).symm
            _ ≤ 3 * r := Nat.mul_le_mul_right r blk.isLt⟩))
      ?_ ?_ ?_
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v hadj => ?_⟩
      dsimp only [graphK3, completeGraph] at hadj; rw [decide_eq_true_eq] at hadj
      dsimp only [cliqueTupleGraph]
      simp only [hb, hrpos, ↓reduceDIte, ↓reduceIte, decodeTuple_encodeTuple hb, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          exact hf' _ _ (decide_eq_true (fun h => hij (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega))))
      · rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          exact hf' _ _ (decide_eq_true (fun h => hij (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega))))
      · rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
        exact hf' _ _ (decide_eq_true (fun h => hadj (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp at hv
          have hi := i.isLt; have hj := j.isLt
          have h1 : (u.val * r + i.val) / r = u.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hi, Nat.add_zero]
          have h2 : (v.val * r + j.val) / r = v.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hj, Nat.add_zero]
          rw [hv] at h1; omega))))
    · intro f₁ _ f₂ _ hEq
      funext idx
      let blk : Fin 3 := ⟨idx.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 3 r))⟩
      let i : Fin r := ⟨idx.val % r, Nat.mod_lt _ hrpos⟩
      have hdec := congrFun (congrArg (decodeTuple hb r) (congrFun hEq blk)) i
      rw [decodeTuple_encodeTuple hb, decodeTuple_encodeTuple hb] at hdec
      have hidx : (⟨blk.val * r + i.val, by
          calc blk.val * r + i.val < blk.val * r + r := Nat.add_lt_add_left i.isLt _
            _ = (blk.val + 1) * r := (Nat.succ_mul _ _).symm
            _ ≤ 3 * r := Nat.mul_le_mul_right r blk.isLt⟩ : Fin (3 * r)) = idx := by
        apply Fin.ext; dsimp only [blk, i]
        have := Nat.div_add_mod idx.val r; rw [Nat.mul_comm] at this; omega
      simpa [hidx] using hdec
    · intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      let f : Fin (3 * r) → Fin b := fun idx =>
        let blk : Fin 3 := ⟨idx.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 3 r))⟩
        let i : Fin r := ⟨idx.val % r, Nat.mod_lt _ hrpos⟩
        decodeTuple hb r (g blk) i
      have hf_hom : IsHom (completeGraph (3 * r)) G f := by
        intro x y hadj
        dsimp only [completeGraph] at hadj; rw [decide_eq_true_eq] at hadj
        let bx : Fin 3 := ⟨x.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.mul_comm 3 r))⟩
        let by_ : Fin 3 := ⟨y.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq y.isLt (Nat.mul_comm 3 r))⟩
        let ix : Fin r := ⟨x.val % r, Nat.mod_lt _ hrpos⟩
        let iy : Fin r := ⟨y.val % r, Nat.mod_lt _ hrpos⟩
        by_cases hblk : bx = by_
        · -- Same block: pick any distinct block `bz ≠ bx`, inspect `g bx ~ g bz`!
          let bz : Fin 3 := ⟨(bx.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
          have hne_z : bx ≠ bz := fun h => by
            have := congrArg Fin.val h; dsimp [bz] at this; have := bx.isLt; omega
          have hgh := hg' bx bz (decide_eq_true hne_z)
          dsimp only [cliqueTupleGraph] at hgh
          simp only [hb, hrpos, ↓reduceDIte, ↓reduceIte, Bool.and_eq_true] at hgh
          have hclq := List.all_eq_true.mp (List.all_eq_true.mp hgh.1.1 ix (List.mem_finRange _))
            iy (List.mem_finRange _)
          have hixy : ix ≠ iy := fun h => hadj (Fin.ext (by
            have h1 := congrArg Fin.val hblk; dsimp [bx, by_] at h1
            have h2 := congrArg Fin.val h; dsimp [ix, iy] at h2
            have d1 := Nat.div_add_mod x.val r
            have d2 := Nat.div_add_mod y.val r
            rw [h1] at d1; omega))
          simp only [hixy, ↓reduceIte] at hclq
          change G.adj (decodeTuple hb r (g bx) ix) (decodeTuple hb r (g by_) iy) = true
          rw [← hblk]; exact hclq
        · have hgh := hg' bx by_ (decide_eq_true hblk)
          dsimp only [cliqueTupleGraph] at hgh
          simp only [hb, hrpos, ↓reduceDIte, ↓reduceIte, Bool.and_eq_true] at hgh
          exact List.all_eq_true.mp (List.all_eq_true.mp hgh.2 ix (List.mem_finRange _))
            iy (List.mem_finRange _)
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_hom⟩, ?_⟩
      funext blk
      have hfun : (fun i : Fin r => f ⟨blk.val * r + i.val, by
          calc blk.val * r + i.val < blk.val * r + r := Nat.add_lt_add_left i.isLt _
            _ = (blk.val + 1) * r := (Nat.succ_mul _ _).symm
            _ ≤ 3 * r := Nat.mul_le_mul_right r blk.isLt⟩) = decodeTuple hb r (g blk) := by
        funext i
        dsimp only [f]
        have hd : (blk.val * r + i.val) / r = blk.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hm : (blk.val * r + i.val) % r = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have hblt : (blk.val * r + i.val) / r < 3 := by rw [hd]; exact blk.isLt
        have hilt : (blk.val * r + i.val) % r < r := by rw [hm]; exact i.isLt
        have hbEq : (⟨(blk.val * r + i.val) / r, hblt⟩ : Fin 3) = blk := Fin.ext hd
        have hiEq : (⟨(blk.val * r + i.val) % r, hilt⟩ : Fin r) = i := Fin.ext hm
        rw [hbEq, hiEq]
      rw [hfun, encodeTuple_decodeTuple hb]
  · have hb0 : b = 0 := by omega
    subst hb0
    have h1 : homCount (completeGraph (3 * r)) G = 0 := by
      unfold homCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _; exact (f ⟨0, by omega⟩).elim0
    have h2 : homCount graphK3 (cliqueTupleGraph r G) = 0 := by
      have hpow0 : (0 : ℕ) ^ r = 0 := zero_pow (by omega)
      unfold homCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      have hlt := (f ⟨0, by omega⟩).isLt
      omega
    rw [h1, h2]

/-- **Mandatory Fast-Matrix-Multiplication Sharpness Guard (`fmm_clique_sharpness_guard`):**
combines the Nešetřil–Poljak exact matrix-trace reduction `hom(K_{3r}, G) = tr(A(cliqueTupleGraph r G)^3)`
on `b^r` vertices with the strict exponent gap: whenever the matrix-multiplication exponent satisfies
`ω = ωNum / ωDen < 3` (witnessed concretely by Strassen `281 / 100 < 3` and modern `2372 / 1000 < 3`),
the `O(n^{ω k / 3})` exponent strictly beats both naive `O(n^k)` brute force and `O(n^{k + 1})`
bounded-treewidth DP (`ω · (3r)/3 = ω r < 3r < 3r + 1`). All `#W[1]`-hardness reductions remain
strictly conditional (zero unconditional `P ≠ NP` or non-monotone `B_2` claims). -/
theorem fmm_clique_sharpness_guard :
    (∀ (r : ℕ), 1 ≤ r → ∀ {b : ℕ} (G : SimpleGraphSpec b),
      homCount (completeGraph (3 * r)) G = Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3)) ∧
    (∀ (r ωNum ωDen : ℕ), 1 ≤ r → 1 ≤ ωDen → ωNum < 3 * ωDen →
      ωNum * r < (3 * r) * ωDen ∧ (3 * r) * ωDen < (3 * r + 1) * ωDen) ∧
    (281 < 3 * 100 ∧ 2372 < 3 * 1000) := by
  refine ⟨fun r hr {b} G => homCount_completeGraph_3r_eq_trace_cube r hr G,
    fun r ωNum ωDen hr hden hlt => ⟨by nlinarith, by nlinarith⟩,
    by decide⟩

end PNP.SharpW1MotifDichotomyCore


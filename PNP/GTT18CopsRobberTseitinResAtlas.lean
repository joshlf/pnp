/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GTT18VarSpaceAndDPSDGameCore
import PNP.GTT18EdgeCopsRobberTseitinCore
import PNP.GTT18MonotoneSearchAndMeasureCollapseTheorem
import PNP.Urquhart87TseitinExpResLBTheorem
import PNP.ACDM18UniformBMWordArithCore
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Cops-Robber Games, Tseitin Resolution Complexity, Measure Collapse, & Barrier Atlas (`GTT18/20`)

Master zero-black-box synthesis of Nicola Galesi, Navid Talebanfard, and Jacobo Torán,
*Cops-Robber games and the resolution of Tseitin formulas* (*ECCC TR18-170*,
`https://eccc.weizmann.ac.il/report/2018/170/` ; *SAT 2018*, `doi:10.1007/978-3-319-94144-8_19` ;
*ACM Trans. Comput. Theory* 12(2), Art. 9, 2020, `doi:10.1145/3378667`), built with `0` direct
`import Mathlib.*` dependencies and uniting:

1. **Section 1 — Inline Bellenbaum–Diestel (`tw + 1 = bramble = vc = vc_mon`, `[GTT18-0BB]`):**
   - Rooted tree-decomposition re-rooting (`reRootToBag`), subtree separation (`SepSubtree`),
     bramble-hitting bag existence (`exists_bag_hitting_bramble`), and the constructive
     Göring-Menger `W_t` bag transformation (`transformW`), proving
     `HasTreeWidth H (k - 1) ↔ ¬ HasBrambleGe H (k + 1) ↔ CopsWinVertexGame H k ↔ CopsWinMonVertexGame H k`
     for all finite hypergraphs `H` (`1 ≤ k`).

2. **Section 2 — Line-Graph Width & Ordered Collapse (`Cors 15–16`, `[GTT18-E4, E5]`):**
   - Pre-order variable ordering from `TreeDecomp (lineHypergraph G)` compiling into fixed-order
     `DPSDSpoilerWins (tseitinCNF G charge) (w + 1)` and collapsing `dpW = W` (`Cor 15`) alongside
     the full 8-way characterization `tw(L(G)) + 1 = bramble = vc = vc_mon = ec = ec_mon = sd = dpsd`
     (`Cor 16`) for connected odd-charged Tseitin formulas.

3. **Section 3 — Section 4 Measure Collapse & Repaired Sharp Bounds (`[GTT18-E2, P2-E7]`):**
   - `Vs ≤ D` (`searchDT_implies_resConfig_varSpace_le`), `W ≤ Cs + Δ - 1`
     (`absrwRes_clauseSpace_implies_width_le`), `Lemma 21` (`lemma21_balanced_edge_cut`), repaired
     `Theorem 22` (`D ≤ (W + 1) * Nat.clog 2 G.numV`, plus `K_3` `D = 3 > 2` refutation of
     `W * log₂ |V|`), `Corollaries 23–24` (`ABSRWResProof.clauseSpace ≤ D + 1`, weakening-free
     `ResConfigProof.clauseSpace ≤ D + 2`, `K_2` `3 = D + 2` sharpness, and `Vs ≤ (Cs + Δ) * clog₂ |V|`).

4. **Section 4 — Expander Bridge, `L(K_4)` Witness, Clocked `Type 0` Builders, & 4-Barrier Capstone:**
   - `L(K_4)` octahedron order-5 bramble (`bramble = tw + 1 = 5`), `UrqGraph ↔ TseitinGraph`
     weakening-eliminating bridge proving `Ω(n)` width, treewidth, variable space, clause space,
     depth, and `2^Ω(n)` DAG Resolution size on Urquhart `8`-regular expanders, clocked `Type 0`
     `BMPolyTimeFn` / `BMDecidableInP` witnesses, Peano-free 4-barrier fence, and isolated
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` capstone.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GTT18CopsRobberTseitinResAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore (bbGetD_eq_getElem clauseSet cfgResClauseSpace)
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.SubResolutionHierarchyCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.GTT18VarSpaceAndDPSDGameCore
open PNP.GTT18EdgeCopsRobberTseitinCore
open PNP.GTT18MonotoneSearchAndMeasureCollapseTheorem

/-! ## Section 1: Inline Bellenbaum–Diestel (`[GTT18-0BB]`) -/

private def bagFinset {numV : Nat} (xs : List (Fin numV)) : Finset (Fin numV) :=
  xs.toFinset

private theorem mem_bagFinset {numV : Nat} (xs : List (Fin numV)) (v : Fin numV) :
    v ∈ bagFinset xs ↔ v ∈ xs :=
  List.mem_toFinset

private theorem bagFinset_card_le_bagCard {numV : Nat} (xs : List (Fin numV)) :
    (bagFinset xs).card ≤ bagCard xs := by
  have heq : bagFinset xs = (dedupLits xs).toFinset := by
    ext v; simp [bagFinset, mem_dedupLits]
  rw [heq, List.toFinset_card_of_nodup (nodup_dedupLits xs)]
  exact Nat.le_refl _

private theorem memBool_fin_iff_at {n : Nat} (v : Fin n) (xs : List (Fin n)) :
    memBool v xs = true ↔ v ∈ xs := by
  have h := BagTree.hasVert_iff_mem_allBags v (.node xs [])
  simpa [BagTree.hasVert_node, BagTree.allBags_node, List.any_nil, Bool.or_false,
    List.flatMap_nil] using h

private theorem dedupVert_eq_finset {numV : Nat} (b : List (Fin numV)) :
    bagCard b = (bagFinset b).card := by
  have heq : bagFinset b = (dedupLits b).toFinset := by
    ext v; simp [bagFinset, mem_dedupLits]
  rw [heq, List.toFinset_card_of_nodup (nodup_dedupLits b)]
  rfl

private theorem foldl_max_le_at {α : Type} (f : α → Nat) (M init : Nat) (xs : List α)
    (hi : init ≤ M) (h : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun m x => max m (f x)) init ≤ M := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      exact ih (max init (f x)) (Nat.max_le.mpr ⟨hi, h x List.mem_cons_self⟩)
        (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem mem_le_foldl_max_dp {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) : f x ≤ xs.foldl (fun m y => max m (f y)) init := by
  have hmono : ∀ (ys : List α) (a : Nat), a ≤ ys.foldl (fun m y => max m (f y)) a := by
    intro ys
    induction ys with
    | nil => intro a; exact Nat.le_refl _
    | cons z zs ihz => intro a; exact Nat.le_trans (Nat.le_max_left a (f z)) (ihz _)
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right init (f x)) (hmono ys _)
      · exact ih hrest (max init (f y))

private theorem list_any_append {α : Type} (f : α → Bool) (xs ys : List α) :
    (xs ++ ys).any f = (xs.any f || ys.any f) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.any_cons, ih, Bool.or_assoc]

private def reRootOneStep {numV : Nat} (bag : List (Fin numV))
    (left : List (BagTree numV)) (right : List (BagTree numV)) :
    BagTree numV → BagTree numV
  | .node cBag cCs => .node cBag (cCs ++ [.node bag (left ++ right)])

private theorem reRootOneStep_allBags_iff {numV : Nat} (bag : List (Fin numV))
    (left right : List (BagTree numV)) (c : BagTree numV) (b : List (Fin numV)) :
    b ∈ (reRootOneStep bag left right c).allBags ↔
      b ∈ (BagTree.node bag (left ++ c :: right)).allBags := by
  cases c with
  | node cBag cCs =>
      dsimp only [reRootOneStep]
      simp only [BagTree.allBags_node, List.mem_cons, List.mem_flatMap, List.mem_append]
      constructor
      · rintro (rfl | ⟨x, hx | hx, hbx⟩)
        · exact Or.inr ⟨.node b cCs, Or.inr (Or.inl rfl),
            by simp only [BagTree.allBags_node, List.mem_cons, true_or]⟩
        · exact Or.inr ⟨.node cBag cCs, Or.inr (Or.inl rfl),
            by simp only [BagTree.allBags_node, List.mem_cons, List.mem_flatMap]
               exact Or.inr ⟨x, hx, hbx⟩⟩
        · have hxeq : x = .node bag (left ++ right) := by simpa using hx
          subst hxeq
          simp only [BagTree.allBags_node, List.mem_cons, List.mem_flatMap, List.mem_append] at hbx
          rcases hbx with hbag | ⟨y, hy | hy, hby⟩
          · exact Or.inl hbag
          · exact Or.inr ⟨y, Or.inl hy, hby⟩
          · exact Or.inr ⟨y, Or.inr (Or.inr hy), hby⟩
      · rintro (rfl | ⟨x, hx | hx, hbx⟩)
        · exact Or.inr ⟨.node b (left ++ right), Or.inr (Or.inl rfl),
            by simp only [BagTree.allBags_node, List.mem_cons, true_or]⟩
        · exact Or.inr ⟨.node bag (left ++ right), Or.inr (Or.inl rfl),
            by simp only [BagTree.allBags_node, List.mem_cons, List.mem_flatMap, List.mem_append]
               exact Or.inr ⟨x, Or.inl hx, hbx⟩⟩
        · rcases hx with rfl | hy
          · simp only [BagTree.allBags_node, List.mem_cons, List.mem_flatMap] at hbx
            rcases hbx with hcb | ⟨y, hy, hby⟩
            · exact Or.inl hcb
            · exact Or.inr ⟨y, Or.inl hy, hby⟩
          · exact Or.inr ⟨.node bag (left ++ right), Or.inr (Or.inl rfl),
              by simp only [BagTree.allBags_node, List.mem_cons, List.mem_flatMap, List.mem_append]
                 exact Or.inr ⟨x, Or.inr hy, hbx⟩⟩

private theorem reRootOneStep_hasVert {numV : Nat} (bag : List (Fin numV))
    (left right : List (BagTree numV)) (c : BagTree numV) (v : Fin numV) :
    (reRootOneStep bag left right c).hasVert v =
      (BagTree.node bag (left ++ c :: right)).hasVert v := by
  cases c with
  | node cBag cCs =>
      dsimp only [reRootOneStep]
      simp only [BagTree.hasVert_node, list_any_append, List.any_cons, List.any_nil, Bool.or_false]
      cases memBool v cBag <;> cases memBool v bag <;>
        cases cCs.any (BagTree.hasVert v) <;>
        cases left.any (BagTree.hasVert v) <;>
        cases right.any (BagTree.hasVert v) <;> rfl

private theorem reRootOneStep_coversHyperedge (H : FiniteHypergraph) (bag : List (Fin H.numV))
    (left right : List (BagTree H.numV)) (c : BagTree H.numV) (e : Fin H.numE) :
    (reRootOneStep bag left right c).coversHyperedge H e =
      (BagTree.node bag (left ++ c :: right)).coversHyperedge H e := by
  cases c with
  | node cBag cCs =>
      dsimp only [reRootOneStep]
      simp only [BagTree.coversHyperedge_node, list_any_append, List.any_cons, List.any_nil,
        Bool.or_false]
      cases (H.incVerts e).all (fun v => memBool v cBag) <;>
        cases (H.incVerts e).all (fun v => memBool v bag) <;>
        cases cCs.any (BagTree.coversHyperedge H e) <;>
        cases left.any (BagTree.coversHyperedge H e) <;>
        cases right.any (BagTree.coversHyperedge H e) <;> rfl

private def liftGapIdx (k i : Nat) : Nat :=
  if i < k then i else i + 1

private theorem reRootOneStep_localRI {numV : Nat} (bag : List (Fin numV))
    (left right : List (BagTree numV)) (c : BagTree numV) (v : Fin numV)
    (hri : (BagTree.node bag (left ++ c :: right)).LocalRI v) :
    (reRootOneStep bag left right c).LocalRI v := by
  cases c with
  | node cBag cCs =>
      dsimp only [reRootOneStep]
      have hn := (BagTree.localRI_node v bag (left ++ (.node cBag cCs) :: right)).mp hri
      have hc_mem : BagTree.node cBag cCs ∈ left ++ (.node cBag cCs) :: right :=
        List.mem_append_right _ List.mem_cons_self
      have hc_ri := (BagTree.localRI_node v cBag cCs).mp (hn.1 _ hc_mem)
      let rem : BagTree numV := .node bag (left ++ right)
      let full := left ++ BagTree.node cBag cCs :: right
      let trimmed := left ++ right
      have lift_idx : ∀ i (hi : i < trimmed.length),
          ∃ hi' : liftGapIdx left.length i < full.length,
            full[liftGapIdx left.length i]'hi' = trimmed[i]'hi := by
        intro i hi; by_cases hil : i < left.length
        · refine ⟨by dsimp only [full, trimmed] at hi ⊢; simp only [liftGapIdx, hil, ↓reduceIte,
            List.length_append, List.length_cons] at hi ⊢; omega, ?_⟩
          simp only [full, trimmed, liftGapIdx, hil, ↓reduceIte, List.getElem_append_left hil]
        · have hle : left.length ≤ i := Nat.le_of_not_lt hil
          refine ⟨by dsimp only [full, trimmed] at hi ⊢; simp only [liftGapIdx, hil, ↓reduceIte,
            List.length_append, List.length_cons] at hi ⊢; omega, ?_⟩
          simp only [full, trimmed, liftGapIdx, hil, ↓reduceIte, List.getElem_append_right hle,
            List.getElem_append_right (by omega : left.length ≤ i + 1)]
          have hsub : i + 1 - left.length = (i - left.length) + 1 := by omega
          simp [hsub]
      have hrem_ri : rem.LocalRI v := by
        rw [BagTree.localRI_node]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          exact hn.1 x ((List.mem_append.mp hx).elim (List.mem_append_left _)
            fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · intro x hx
          exact hn.2.1 x ((List.mem_append.mp hx).elim (List.mem_append_left _)
            fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · intro i j hi hj hne h1 h2
          obtain ⟨hi', heqi⟩ := lift_idx i hi; obtain ⟨hj', heqj⟩ := lift_idx j hj
          have hne' : liftGapIdx left.length i ≠ liftGapIdx left.length j := by
            dsimp only [liftGapIdx]; split_ifs <;> omega
          exact hn.2.2 _ _ hi' hj' hne' (heqi.symm ▸ h1) (heqj.symm ▸ h2)
      have hrem_join_c : rem.hasVert v = true →
          (BagTree.node cBag cCs).hasVert v = true → v ∈ bag := fun hremv hcv => by
        dsimp only [rem] at hremv
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff_at, List.any_eq_true] at hremv
        rcases hremv with hvb | ⟨y, hy, hyv⟩
        · exact hvb
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
          obtain ⟨hk', heqk⟩ := lift_idx k hk
          have hc_pos : left.length < full.length := by dsimp only [full]; simp
          have hne' : liftGapIdx left.length k ≠ left.length := by
            dsimp only [liftGapIdx]; split_ifs <;> omega
          have hcv' : (full[left.length]'hc_pos).hasVert v = true := by
            dsimp only [full]; simpa using hcv
          exact hn.2.2 _ left.length hk' hc_pos hne' (heqk.symm ▸ hyv) hcv'
      have hc_has : ∀ idx (hidx : idx < cCs.length),
          (cCs[idx]'hidx).hasVert v = true → (BagTree.node cBag cCs).hasVert v = true := fun idx hidx h => by
        rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨cCs[idx]'hidx, List.getElem_mem hidx, h⟩
      rw [BagTree.localRI_node]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx_c | hx_rem
        · exact hc_ri.1 x hx_c
        · obtain rfl := List.mem_singleton.mp hx_rem; exact hrem_ri
      · intro x hx hvc hxv
        rcases List.mem_append.mp hx with hx_c | hx_rem
        · exact hc_ri.2.1 x hx_c hvc hxv
        · obtain rfl := List.mem_singleton.mp hx_rem
          exact hrem_join_c hxv
            (by rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff_at]; exact Or.inl hvc)
      · intro i j hi hj hne h1 h2
        let newCs := cCs ++ [rem]
        rw [List.length_append, List.length_singleton] at hi hj
        by_cases hic : i < cCs.length <;> by_cases hjc : j < cCs.length
        · exact hc_ri.2.2 i j hic hjc hne
            (by simpa [List.getElem_append_left hic] using h1)
            (by simpa [List.getElem_append_left hjc] using h2)
        · have hj_eq : j = cCs.length := by omega
          subst hj_eq
          have h1' : (cCs[i]'hic).hasVert v = true := by simpa [newCs, List.getElem_append_left hic] using h1
          have h2' : rem.hasVert v = true := by simpa [newCs] using h2
          exact hn.2.1 (.node cBag cCs) hc_mem (hrem_join_c h2' (hc_has i hic h1')) (hc_has i hic h1')
        · have hi_eq : i = cCs.length := by omega
          subst hi_eq
          have h2' : (cCs[j]'hjc).hasVert v = true := by simpa [newCs, List.getElem_append_left hjc] using h2
          have h1' : rem.hasVert v = true := by simpa [newCs] using h1
          exact hn.2.1 (.node cBag cCs) hc_mem (hrem_join_c h1' (hc_has j hjc h2')) (hc_has j hjc h2')
        · omega

private def BagPath {numV : Nat} (b : List (Fin numV)) : List Nat → BagTree numV → Prop
  | [], t => t.bag = b
  | i :: ps, .node _ cs =>
      ∃ left c right, cs = left ++ c :: right ∧ left.length = i ∧ BagPath b ps c

private theorem exists_bagPath {numV : Nat} (b : List (Fin numV)) :
    ∀ t : BagTree numV, b ∈ t.allBags → ∃ ps, BagPath b ps t
  | .node bag cs, hb => by
      rw [BagTree.allBags_node, List.mem_cons, List.mem_flatMap] at hb
      rcases hb with rfl | ⟨c, hc, hbc⟩
      · exact ⟨[], rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨ps, hps⟩ := exists_bagPath b (cs[i]'hi) hbc
        refine ⟨i :: ps, cs.take i, cs[i]'hi, cs.drop (i + 1), ?_, ?_, hps⟩
        · have hd := List.drop_eq_getElem_cons hi
          calc cs = cs.take i ++ cs.drop i := (List.take_append_drop i cs).symm
            _ = cs.take i ++ ((cs[i]'hi) :: cs.drop (i + 1)) := by rw [hd]
        · rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hi)

private theorem reRootAlongPath {H : FiniteHypergraph} (b : List (Fin H.numV)) :
    ∀ (ps : List Nat) (td : TreeDecomp H), BagPath b ps td.root →
      ∃ td' : TreeDecomp H, td'.root.bag = b ∧ td'.root.maxBagCard = td.root.maxBagCard ∧
        ∀ x, x ∈ td'.root.allBags ↔ x ∈ td.root.allBags
  | [], td, hp => ⟨td, hp, rfl, fun _ => Iff.rfl⟩
  | _ :: ps, td, hp => by
      cases hroot : td.root with
      | node bag cs =>
          rw [hroot] at hp; obtain ⟨left, c, right, hcs, _, hps⟩ := hp; subst hcs
          have h1 : BagTree.node bag (left ++ c :: right) = td.root := hroot.symm
          let newRoot := reRootOneStep bag left right c
          have hall : ∀ x, x ∈ newRoot.allBags ↔ x ∈ td.root.allBags := fun x =>
            h1 ▸ reRootOneStep_allBags_iff bag left right c x
          have hmax : newRoot.maxBagCard = td.root.maxBagCard := Nat.le_antisymm
            (BagTree.maxBagCard_le_of_allBags _ _ fun _ hx => BagTree.bagCard_le_maxBagCard _ ((hall _).mp hx))
            (BagTree.maxBagCard_le_of_allBags _ _ fun _ hx => BagTree.bagCard_le_maxBagCard _ ((hall _).mpr hx))
          let td₁ : TreeDecomp H :=
            { root := newRoot
              vert_covered := fun v => by
                dsimp only [newRoot]; rw [reRootOneStep_hasVert, h1]; exact td.vert_covered v
              edge_covered := fun e => by
                dsimp only [newRoot]; rw [reRootOneStep_coversHyperedge, h1]; exact td.edge_covered e
              running_intersection := fun v =>
                reRootOneStep_localRI bag left right c v (h1 ▸ td.running_intersection v) }
          have hp' : BagPath b ps td₁.root := by
            cases hc : c with
            | node cBag cCs =>
                rw [hc] at hps; dsimp only [td₁, newRoot]; rw [hc]; dsimp only [reRootOneStep]
                cases ps with
                | nil => exact hps
                | cons j ps' =>
                    obtain ⟨l2, c2, r2, hcCs, hjlen, hps2⟩ := hps
                    exact ⟨l2, c2, r2 ++ [.node bag (left ++ right)], by rw [hcCs]; simp [List.append_assoc],
                      hjlen, hps2⟩
          obtain ⟨td', hbag', hmax', hall'⟩ := reRootAlongPath b ps td₁ hp'
          exact ⟨td', hbag', hmax'.trans (by dsimp only [td₁]; rw [h1]; exact hmax),
            fun x => (hall' x).trans (by dsimp only [td₁]; rw [h1]; exact hall x)⟩

private theorem reRootToBag {H : FiniteHypergraph} (td : TreeDecomp H)
    {b : List (Fin H.numV)} (hb : b ∈ td.root.allBags) :
    ∃ td' : TreeDecomp H,
      td'.root.bag = b ∧
      td'.root.maxBagCard = td.root.maxBagCard ∧
      (∀ x, x ∈ td'.root.allBags ↔ x ∈ td.root.allBags) :=
  let ⟨ps, hp⟩ := exists_bagPath b td.root hb
  reRootAlongPath b ps td hp

private def SepSubtree (H : FiniteHypergraph) (t : BagTree H.numV) : Prop :=
  ∀ u v : Fin H.numV, HyperAdj H u v → t.hasVert u = true → t.hasVert v = false → u ∈ t.bag

private theorem sepSubtree_root {H : FiniteHypergraph} (td : TreeDecomp H) :
    SepSubtree H td.root := fun _ v _ _ hv => by
  rw [td.vert_covered v] at hv; cases hv

private def EdgeInteriorCov (H : FiniteHypergraph) (t : BagTree H.numV) : Prop :=
  ∀ e (u : Fin H.numV), H.inc e u = true → t.hasVert u = true → u ∉ t.bag →
    t.coversHyperedge H e = true

private theorem edgeInteriorCov_root {H : FiniteHypergraph} (td : TreeDecomp H) :
    EdgeInteriorCov H td.root := fun e _ _ _ _ => td.edge_covered e

private theorem edgeInteriorCov_child {H : FiniteHypergraph} {bag : List (Fin H.numV)}
    {cs : List (BagTree H.numV)} (hcov : EdgeInteriorCov H (.node bag cs))
    (hri : ∀ v, (BagTree.node bag cs).LocalRI v)
    {c : BagTree H.numV} (hc : c ∈ cs) :
    EdgeInteriorCov H c := by
  intro e u heu hcu hu_nbag_c
  have hu_nbag : u ∉ bag := fun hub => hu_nbag_c ((hri u).down hc hub hcu)
  have hpu : (BagTree.node bag cs).hasVert u = true := by
    rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨c, hc, hcu⟩
  have hpe := hcov e u heu hpu hu_nbag
  rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hpe
  rcases hpe with hbag | ⟨c', hc', hc'e⟩
  · exact absurd ((memBool_fin_iff_at u bag).mp (hbag u (mem_canonSubset.mpr heu))) hu_nbag
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
    by_cases hij : i = j
    · subst hij; exact hc'e
    · exfalso
      have hcu' := BagTree.hasVert_of_coversHyperedge H e _ hc'e u heu
      exact hu_nbag ((hri u).join hi hj hij hcu hcu')

private theorem sepSubtree_child {H : FiniteHypergraph} {bag : List (Fin H.numV)}
    {cs : List (BagTree H.numV)} (hsep : SepSubtree H (.node bag cs))
    (hcov : EdgeInteriorCov H (.node bag cs))
    (hri : ∀ v, (BagTree.node bag cs).LocalRI v)
    {c : BagTree H.numV} (hc : c ∈ cs) :
    SepSubtree H c := by
  intro u v hadj hcu hcv
  have hpu : (BagTree.node bag cs).hasVert u = true := by
    rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨c, hc, hcu⟩
  by_cases hpv : (BagTree.node bag cs).hasVert v = true
  · by_cases hu_bag : u ∈ bag
    · exact (hri u).down hc hu_bag hcu
    · obtain ⟨_, e, heu, hev⟩ := hadj
      have hec := hcov e u heu hpu hu_bag
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hec
      rcases hec with hbag | ⟨c', hc', hc'e⟩
      · exact absurd ((memBool_fin_iff_at u bag).mp (hbag u (mem_canonSubset.mpr heu))) hu_bag
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
        by_cases hij : i = j
        · subst hij
          rw [BagTree.hasVert_of_coversHyperedge H e _ hc'e v hev] at hcv
          cases hcv
        · have hcu' := BagTree.hasVert_of_coversHyperedge H e _ hc'e u heu
          exact absurd ((hri u).join hi hj hij hcu hcu') hu_bag
  · have hpvf : (BagTree.node bag cs).hasVert v = false := Bool.eq_false_iff.mpr hpv
    have hubag : u ∈ bag := hsep u v hadj hpu hpvf
    exact (hri u).down hc hubag hcu

private theorem sepSubtree_walk_hits_bag {H : FiniteHypergraph} {t : BagTree H.numV}
    (hsep : SepSubtree H t) {S : Finset (Fin H.numV)}
    {a b : Fin H.numV} (hw : WalkAvoidsV H (Finset.univ \ S) a b)
    (ha : t.hasVert a = true) (hb : t.hasVert b = false) :
    ∃ v ∈ S, v ∈ t.bag := by
  induction hw with
  | nil u _ => rw [ha] at hb; cases hb
  | @step u huS m _ hadj rest ih =>
      have hu_in : u ∈ S := by
        by_contra hnu; exact huS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnu⟩)
      cases hm : t.hasVert m with
      | false => exact ⟨u, hu_in, hsep u m hadj ha hm⟩
      | true => exact ih hm hb

private theorem exists_bag_hitting_bramble_aux (H : FiniteHypergraph)
    (B : Finset (Finset (Fin H.numV))) (hB : IsBramble H B) :
    ∀ t : BagTree H.numV,
      SepSubtree H t →
      EdgeInteriorCov H t →
      (∀ v, t.LocalRI v) →
      (∀ S ∈ B, ∃ v ∈ S, t.hasVert v = true) →
      ∃ b ∈ t.allBags, BrambleHits B (bagFinset b)
  | .node bag cs, hsep, hcov, hri, htouch => by
      by_cases hhit : BrambleHits B (bagFinset bag)
      · exact ⟨bag, by rw [BagTree.allBags_node]; exact List.mem_cons_self, hhit⟩
      · have hexS : ∃ S₀ ∈ B, ¬ (S₀ ∩ bagFinset bag).Nonempty := by
          by_contra hn; apply hhit; intro S hS; by_contra he; exact hn ⟨S, hS, he⟩
        obtain ⟨S₀, hS0, hS0_miss⟩ := hexS
        obtain ⟨u₀, hu0S, hu0t⟩ := htouch S₀ hS0
        have hu0_nbag : u₀ ∉ bag := fun hm =>
          hS0_miss ⟨u₀, Finset.mem_inter.mpr ⟨hu0S, (mem_bagFinset bag u₀).mpr hm⟩⟩
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff_at, List.any_eq_true] at hu0t
        obtain ⟨c₀, hc0, hc0u⟩ := hu0t.resolve_left hu0_nbag
        have hc0_sep := sepSubtree_child hsep hcov hri hc0
        have hc0_cov := edgeInteriorCov_child hcov hri hc0
        have hc0_edge : ∀ p q e, c₀.hasVert p = true → p ∉ bag →
            H.inc e p = true → H.inc e q = true → c₀.hasVert q = true := by
          intro p q e hcp hp_nbag hep heq
          have hpu : (BagTree.node bag cs).hasVert p = true := by
            rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨c₀, hc0, hcp⟩
          have hecov := hcov e p hep hpu hp_nbag
          rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hecov
          rcases hecov with hbag | ⟨c', hc', hc'e⟩
          · exact absurd ((memBool_fin_iff_at p bag).mp (hbag p (mem_canonSubset.mpr hep))) hp_nbag
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc0
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
            by_cases hij : i = j
            · subst hij; exact BagTree.hasVert_of_coversHyperedge H e _ hc'e q heq
            · exact absurd ((hri p).join hi hj hij hcp
                (BagTree.hasVert_of_coversHyperedge H e _ hc'e p hep)) hp_nbag
        have hS0_all : ∀ w ∈ S₀, c₀.hasVert w = true := fun w hw => by
          obtain ⟨wk⟩ := (hB.1 S₀ hS0).2 u₀ hu0S w hw
          have hgen : ∀ x y, WalkAvoidsV H (Finset.univ \ S₀) x y →
              c₀.hasVert x = true → x ∈ S₀ → c₀.hasVert y = true := by
            intro x y hxy; induction hxy with
            | nil _ _ => exact fun h _ => h
            | @step p _ q _ hadj rest ih =>
                intro hcp hp_mem
                have hq_mem : q ∈ S₀ := by
                  have hnq := walkAvoidsV_fst_not_mem rest
                  by_contra hq; exact hnq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩)
                obtain ⟨_, e, hep, heq⟩ := hadj
                exact ih (hc0_edge p q e hcp (fun hm =>
                  hS0_miss ⟨p, Finset.mem_inter.mpr ⟨hp_mem, (mem_bagFinset bag p).mpr hm⟩⟩) hep heq) hq_mem
          exact hgen u₀ w wk hc0u hu0S
        have hc0_touch : ∀ S ∈ B, ∃ v ∈ S, c₀.hasVert v = true := fun S hS => by
          rcases hB.2 S₀ hS0 S hS with ⟨w, hw0, hwS⟩ | ⟨e, u, w, hu0, hwS, heu, hew⟩
          · exact ⟨w, hwS, hS0_all w hw0⟩
          · exact ⟨w, hwS, hc0_edge u w e (hS0_all u hu0) (fun hm =>
              hS0_miss ⟨u, Finset.mem_inter.mpr ⟨hu0, (mem_bagFinset bag u).mpr hm⟩⟩) heu hew⟩
        obtain ⟨b, hb_mem, hb_hit⟩ :=
          exists_bag_hitting_bramble_aux H B hB c₀ hc0_sep hc0_cov
            (fun x => ((BagTree.localRI_node x bag cs).mp (hri x)).1 c₀ hc0) hc0_touch
        exact ⟨b, by
          rw [BagTree.allBags_node]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c₀, hc0, hb_mem⟩), hb_hit⟩
termination_by t => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc0

private theorem exists_bag_hitting_bramble (H : FiniteHypergraph) (td : TreeDecomp H)
    (B : Finset (Finset (Fin H.numV))) (hB : IsBramble H B) (_hBne : B.Nonempty) :
    ∃ b ∈ td.root.allBags, BrambleHits B (bagFinset b) := by
  have htouch : ∀ S ∈ B, ∃ v ∈ S, td.root.hasVert v = true := fun S hS => by
    obtain ⟨v, hv⟩ := (hB.1 S hS).1
    exact ⟨v, hv, td.vert_covered v⟩
  exact exists_bag_hitting_bramble_aux H B hB td.root (sepSubtree_root td)
    (edgeInteriorCov_root td) td.running_intersection htouch

private def compVerts (H : FiniteHypergraph) (X : Finset (Fin H.numV)) (r : Fin H.numV) :
    Finset (Fin H.numV) :=
  Finset.univ.filter fun w => walkVBool H X r w

private theorem mem_compVerts_iff {H : FiniteHypergraph} {X : Finset (Fin H.numV)} {r w : Fin H.numV} :
    w ∈ compVerts H X r ↔ Nonempty (WalkAvoidsV H X r w) := by
  simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and, walkVBool_eq_true_iff]

private theorem compVerts_disjoint {H : FiniteHypergraph} {X : Finset (Fin H.numV)} {r : Fin H.numV} :
    Disjoint (compVerts H X r) X :=
  Finset.disjoint_left.mpr fun _ hw => walkAvoidsV_snd_not_mem (mem_compVerts_iff.mp hw).some

private def walkAvoidsV_to_inSet {H : FiniteHypergraph} {X : Finset (Fin H.numV)} {r : Fin H.numV} :
    ∀ {a b : Fin H.numV}, WalkAvoidsV H X r a → WalkAvoidsV H X a b →
      WalkAvoidsV H (Finset.univ \ compVerts H X r) a b
  | a, _, hra, .nil _ _ => .nil a fun hm =>
      (Finset.mem_sdiff.mp hm).2 (mem_compVerts_iff.mpr ⟨hra⟩)
  | a, _, hra, .step _ haX hadj rest =>
      .step a (fun hm => (Finset.mem_sdiff.mp hm).2 (mem_compVerts_iff.mpr ⟨hra⟩)) hadj
        (walkAvoidsV_to_inSet
          (walkAvoidsV_trans hra (.step a haX hadj (.nil _ (walkAvoidsV_fst_not_mem rest)))) rest)

private theorem isConnectedSet_compVerts {H : FiniteHypergraph} {X : Finset (Fin H.numV)}
    {r : Fin H.numV} (hr : r ∉ X) : IsConnectedSet H (compVerts H X r) := by
  refine ⟨⟨r, mem_compVerts_iff.mpr ⟨.nil r hr⟩⟩, fun u hu v hv => ?_⟩
  obtain ⟨hwu⟩ := mem_compVerts_iff.mp hu
  obtain ⟨hwv⟩ := mem_compVerts_iff.mp hv
  exact ⟨walkAvoidsV_to_inSet hwu (walkAvoidsV_trans (walkAvoidsV_symm hwu) hwv)⟩

private def compReps (H : FiniteHypergraph) (X : Finset (Fin H.numV)) :
    List (Fin H.numV) → List (Fin H.numV)
  | [] => []
  | r :: rs =>
      let rest := compReps H X rs
      if r ∈ X then rest
      else if rest.any (fun r' => walkVBool H X r r') then rest else r :: rest

private theorem compReps_nin {H : FiniteHypergraph} {X : Finset (Fin H.numV)} :
    ∀ {rs : List (Fin H.numV)} {r : Fin H.numV}, r ∈ compReps H X rs → r ∉ X
  | [], _, hr => nomatch hr
  | r :: rs, x, hx => by
      dsimp only [compReps] at hx
      split_ifs at hx with hrX
      · exact compReps_nin hx
      · exact compReps_nin hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrX
        · exact compReps_nin hx'

private theorem compReps_covers {H : FiniteHypergraph} {X : Finset (Fin H.numV)} :
    ∀ (rs : List (Fin H.numV)) (w : Fin H.numV), w ∈ rs → w ∉ X →
      ∃ r ∈ compReps H X rs, w ∈ compVerts H X r
  | [], _, hw, _ => nomatch hw
  | r :: rs, w, hw, hwX => by
      dsimp only [compReps]
      rcases List.mem_cons.mp hw with rfl | hrs
      · simp only [hwX, ↓reduceIte]
        by_cases hkeep : (compReps H X rs).any (fun r' => walkVBool H X w r') = true
        · simp only [hkeep, ↓reduceIte]
          obtain ⟨r', hr', hr'w⟩ := List.any_eq_true.mp hkeep
          exact ⟨r', hr', mem_compVerts_iff.mpr
            ⟨walkAvoidsV_symm ((walkVBool_eq_true_iff H X w r').mp hr'w).some⟩⟩
        · simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
          exact ⟨w, List.mem_cons_self, mem_compVerts_iff.mpr ⟨.nil w hwX⟩⟩
      · obtain ⟨r', hr', hr'w⟩ := compReps_covers rs w hrs hwX
        split_ifs
        · exact ⟨r', hr', hr'w⟩
        · exact ⟨r', hr', hr'w⟩
        · exact ⟨r', List.mem_cons_of_mem _ hr', hr'w⟩

private theorem compReps_disjoint {H : FiniteHypergraph} {X : Finset (Fin H.numV)} :
    ∀ (rs : List (Fin H.numV)) (i j : Nat) (hi : i < (compReps H X rs).length)
      (hj : j < (compReps H X rs).length), i ≠ j →
      Disjoint (compVerts H X (GetElem.getElem (compReps H X rs) i hi))
        (compVerts H X (GetElem.getElem (compReps H X rs) j hj))
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | r :: rs, i, j, hi, hj, hij => by
      dsimp only [compReps] at hi hj ⊢
      by_cases hrX : r ∈ X
      · simp only [hrX, ↓reduceIte] at hi hj ⊢
        exact compReps_disjoint rs i j hi hj hij
      · by_cases hkeep : (compReps H X rs).any (fun r' => walkVBool H X r r') = true
        · simp only [hrX, hkeep, ↓reduceIte, Bool.false_eq_true] at hi hj ⊢
          exact compReps_disjoint rs i j hi hj hij
        · have hk_false : ∀ r' ∈ compReps H X rs, walkVBool H X r r' = false := fun r' hr' => by
            cases hb : walkVBool H X r r' with
            | false => rfl
            | true => exact absurd (List.any_eq_true.mpr ⟨r', hr', hb⟩) hkeep
          simp only [hrX, hkeep, ↓reduceIte, Bool.false_eq_true] at hi hj ⊢
          let rest := compReps H X rs
          have hhead : ∀ idx (hidx : idx < rest.length),
              Disjoint (compVerts H X r) (compVerts H X (rest[idx]'hidx)) := fun idx hidx =>
            Finset.disjoint_left.mpr fun w hw1 hw2 => by
              obtain ⟨h1⟩ := mem_compVerts_iff.mp hw1; obtain ⟨h2⟩ := mem_compVerts_iff.mp hw2
              have hf := hk_false (rest[idx]'hidx) (List.getElem_mem hidx)
              have ht := (walkVBool_eq_true_iff H X r _).mpr ⟨walkAvoidsV_trans h1 (walkAvoidsV_symm h2)⟩
              rw [hf] at ht; cases ht
          cases i with
          | zero =>
              cases j with
              | zero => exact absurd rfl hij
              | succ j' => exact hhead j' (Nat.lt_of_succ_lt_succ hj)
          | succ i' =>
              cases j with
              | zero => exact (hhead i' (Nat.lt_of_succ_lt_succ hi)).symm
              | succ j' =>
                  exact compReps_disjoint rs i' j' (Nat.lt_of_succ_lt_succ hi)
                    (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h))


private theorem disjointABPaths_head_cover {n : Nat} {E : Fin n → Fin n → Bool}
    {A B : Finset (Fin n)} {Ps : List (List (Fin n))} (hP : DisjointABPaths E A B A.card Ps) :
    ∀ x ∈ A, ∃ i : Nat, ∃ (hi : i < Ps.length), (Ps[i]'hi).head? = some x := by
  classical
  have hi_lt : ∀ i : Fin Ps.length, i.1 < Ps.length := fun i => i.2
  have hne_i : ∀ i : Fin Ps.length, Ps[i.1]'(hi_lt i) ≠ [] := fun i hm => by
    obtain ⟨a, _, ha⟩ := (hP.2.1 _ (List.getElem_mem (hi_lt i))).2.1
    rw [hm] at ha; cases ha
  let f : Fin Ps.length → Fin n := fun i => (Ps[i.1]'(hi_lt i)).head (hne_i i)
  have hhead_i : ∀ i : Fin Ps.length, (Ps[i.1]'(hi_lt i)).head? = some (f i) := fun i =>
    List.head?_eq_some_iff.mpr ⟨(Ps[i.1]'(hi_lt i)).tail, (List.cons_head_tail (hne_i i)).symm⟩
  have hfA : ∀ i : Fin Ps.length, f i ∈ A := fun i => by
    obtain ⟨a, ha, hhd⟩ := (hP.2.1 _ (List.getElem_mem (hi_lt i))).2.1
    have hhead : some (f i) = some a := (hhead_i i).symm.trans hhd
    exact (Option.some.inj hhead) ▸ ha
  have hinj : Function.Injective f := fun i j heq => by
    by_contra hij
    have hm_i : f i ∈ Ps[i.1]'(hi_lt i) := List.head_mem _
    have hm_j : f j ∈ Ps[j.1]'(hi_lt j) := List.head_mem _
    exact hP.2.2 i.1 j.1 _ _ (List.getElem?_eq_getElem (hi_lt i))
      (List.getElem?_eq_getElem (hi_lt j)) (fun h => hij (Fin.ext h))
      (f i) hm_i (heq ▸ hm_j)
  have hcard : (Finset.univ.image f).card = A.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hP.1]
  have himg : Finset.univ.image f = A := Finset.eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hfA i) (by omega)
  intro x hx
  have hx' : x ∈ Finset.univ.image f := himg ▸ hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
  exact ⟨i.1, hi_lt i, hhead_i i⟩

private theorem isEPath_noC_verts {H : FiniteHypergraph} (C X : Finset (Fin H.numV)) :
    ∀ (p : List (Fin H.numV)),
      IsEPath (fun u v => decide (u ∉ C) && decide (v ∉ C) && hyperAdjBool H u v) p →
      (∃ a ∈ X, p.head? = some a) →
      Disjoint C X →
      ∀ w ∈ p, w ∉ C := by
  intro p hp ⟨a, haX, hhd⟩ hdisj w hw
  cases p with
  | nil => cases hw
  | cons u rest =>
      have hua : u = a := Option.some.inj hhd
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact Finset.disjoint_right.mp hdisj (hua ▸ haX)
      · have step : ∀ (x : Fin H.numV) (rs : List (Fin H.numV)),
            IsEPath (fun u v => decide (u ∉ C) && decide (v ∉ C) && hyperAdjBool H u v) (x :: rs) →
            x ∉ C → ∀ y ∈ rs, y ∉ C := by
          intro x rs
          induction rs generalizing x with
          | nil => intro _ _ _ hy; cases hy
          | cons z zs ih =>
              intro hep hxC y hy
              obtain ⟨hxz, hzs⟩ := hep
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hxz
              rcases List.mem_cons.mp hy with rfl | hzs_mem
              · exact hxz.1.2
              · exact ih z hzs hxz.1.2 y hzs_mem
        exact step u rest hp (Finset.disjoint_right.mp hdisj (hua ▸ haX)) w hrest

private theorem isEPath_hits_bag_of_hasVert {H : FiniteHypergraph} {C : Finset (Fin H.numV)}
    {t : BagTree H.numV} (hsep : SepSubtree H t) :
    ∀ p : List (Fin H.numV),
      IsEPath (fun u v => decide (u ∉ C) && decide (v ∉ C) && hyperAdjBool H u v) p →
      (∃ a, p.head? = some a ∧ t.hasVert a = true) →
      (∃ b, p.getLast? = some b ∧ t.hasVert b = false) →
      ∃ w ∈ p, w ∈ bagFinset t.bag := by
  intro p
  induction p with
  | nil => intro _ ⟨a, ha, _⟩ _; cases ha
  | cons u rest ih =>
      intro hep ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
      have hua : u = a := Option.some.inj ha
      subst hua
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hb
          subst hb; rw [hat] at hbt; cases hbt
      | cons v vs =>
          obtain ⟨huv, hvs⟩ := hep
          simp only [Bool.and_eq_true, decide_eq_true_eq, hyperAdjBool_eq_true_iff] at huv
          cases hv : t.hasVert v with
          | false =>
              exact ⟨u, List.mem_cons_self, (mem_bagFinset t.bag u).mpr (hsep u v huv.2 hat hv)⟩
          | true =>
              have hlast : (v :: vs).getLast? = some b := by
                simpa [List.getLast?_cons_cons] using hb
              obtain ⟨w, hw, hwb⟩ := ih hvs ⟨v, rfl, hv⟩ ⟨b, hlast, hbt⟩
              exact ⟨w, List.mem_cons_of_mem _ hw, hwb⟩

private def wBag {H : FiniteHypergraph} (C X : Finset (Fin H.numV)) (t : BagTree H.numV) :
    List (Fin H.numV) :=
  finsetToList H.numV
    ((bagFinset t.bag ∩ (C ∪ X)) ∪ Finset.univ.filter fun x => decide (x ∈ X ∧ t.hasVert x = true))

private def transformW {H : FiniteHypergraph} (C X : Finset (Fin H.numV)) :
    BagTree H.numV → BagTree H.numV
  | .node bag cs => .node (wBag C X (.node bag cs)) (cs.map (transformW C X))

private theorem bagFinset_wBag {H : FiniteHypergraph} (C X : Finset (Fin H.numV))
    (t : BagTree H.numV) :
    bagFinset (wBag C X t) = (bagFinset t.bag ∩ (C ∪ X)) ∪
      Finset.univ.filter fun x => decide (x ∈ X ∧ t.hasVert x = true) := by
  dsimp only [wBag]; ext v; simp [mem_bagFinset, mem_finsetToList]

private theorem transformW_bag {H : FiniteHypergraph} (C X : Finset (Fin H.numV))
    (t : BagTree H.numV) : (transformW C X t).bag = wBag C X t := by
  cases t; rw [transformW]; rfl

private theorem transformW_hasVert {H : FiniteHypergraph} (C X : Finset (Fin H.numV))
    (v : Fin H.numV) :
    ∀ t : BagTree H.numV, (transformW C X t).hasVert v = true ↔ (v ∈ C ∪ X ∧ t.hasVert v = true)
  | .node bag cs => by
      rw [transformW, BagTree.hasVert_node, BagTree.hasVert_node, Bool.or_eq_true, Bool.or_eq_true,
        memBool_fin_iff_at, memBool_fin_iff_at, List.any_eq_true, List.any_eq_true, ← mem_bagFinset,
        bagFinset_wBag, Finset.mem_union]
      simp only [Finset.mem_inter, mem_bagFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro (⟨⟨hvbag, hvCX⟩ | ⟨hvX, hvt⟩⟩ | ⟨c', hc', hc'v⟩)
        · exact ⟨hvCX, Or.inl hvbag⟩
        · refine ⟨Finset.mem_union_right _ hvX, ?_⟩
          simpa only [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff_at, List.any_eq_true] using hvt
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          have hrec := (transformW_hasVert C X v c).mp hc'v
          exact ⟨hrec.1, Or.inr ⟨c, hc, hrec.2⟩⟩
      · rintro ⟨hvCX, hvbag | ⟨c, hc, hcv⟩⟩
        · exact Or.inl (Or.inl ⟨hvbag, hvCX⟩)
        · exact Or.inr ⟨transformW C X c, List.mem_map.mpr ⟨c, hc, rfl⟩,
            (transformW_hasVert C X v c).mpr ⟨hvCX, hcv⟩⟩
termination_by t => t.treeSize
decreasing_by all_goals exact BagTree.treeSize_lt_of_mem (by assumption)

private theorem transformW_localRI {H : FiniteHypergraph} (C X : Finset (Fin H.numV)) :
    ∀ (t : BagTree H.numV) (v : Fin H.numV), t.LocalRI v → (transformW C X t).LocalRI v
  | .node bag cs, v, hri => by
      rw [transformW, BagTree.localRI_node]
      have hn := (BagTree.localRI_node v bag cs).mp hri
      refine ⟨fun c' hc' => ?_, fun c' hc' hv_w hc'v => ?_, fun i j hi hj hne h1 h2 => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'; exact transformW_localRI C X c v (hn.1 c hc)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        have hcv_orig := ((transformW_hasVert C X v c).mp hc'v).2
        cases c with | node cb ccs =>
          rw [transformW_bag]
          rw [← mem_bagFinset, bagFinset_wBag, Finset.mem_union] at hv_w ⊢
          simp only [Finset.mem_inter, mem_bagFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq] at hv_w ⊢
          exact hv_w.elim (fun ⟨h1, h2⟩ => Or.inl ⟨hn.2.1 _ hc h1 hcv_orig, h2⟩)
            fun ⟨hx, _⟩ => Or.inr ⟨hx, hcv_orig⟩
      · rw [List.length_map] at hi hj; rw [List.getElem_map, transformW_hasVert] at h1 h2
        rw [← mem_bagFinset, bagFinset_wBag, Finset.mem_union]
        simp only [Finset.mem_inter, mem_bagFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
        by_cases hvX : v ∈ X
        · right; refine ⟨hvX, ?_⟩
          rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨cs[i]'hi, List.getElem_mem hi, h1.2⟩
        · exact Or.inl ⟨hn.2.2 i j hi hj hne h1.2 h2.2, h1.1⟩
termination_by t _ => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc

private theorem transformW_coversHyperedge (H : FiniteHypergraph) (C X : Finset (Fin H.numV))
    (e : Fin H.numE) (he : ∀ v : Fin H.numV, H.inc e v = true → v ∈ C ∪ X) :
    ∀ t : BagTree H.numV,
      t.coversHyperedge H e = true → (transformW C X t).coversHyperedge H e = true
  | .node bag cs, hcov => by
      rw [transformW, BagTree.coversHyperedge_node, Bool.or_eq_true]
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov
      rcases hcov with hbag | hch
      · left; rw [List.all_eq_true] at hbag ⊢; intro v hv
        rw [memBool_fin_iff_at, ← mem_bagFinset, bagFinset_wBag, Finset.mem_union, Finset.mem_inter,
          mem_bagFinset]
        exact Or.inl ⟨(memBool_fin_iff_at v bag).mp (hbag v hv), he v (mem_canonSubset.mp hv)⟩
      · right; rw [List.any_eq_true] at hch ⊢; obtain ⟨c, hc, hce⟩ := hch
        exact ⟨transformW C X c, List.mem_map.mpr ⟨c, hc, rfl⟩,
          transformW_coversHyperedge H C X e he c hce⟩
termination_by t => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc

private theorem transformW_bag_le_and_admissible (H : FiniteHypergraph)
    (B : Finset (Finset (Fin H.numV))) (hB : IsBramble H B) (k : Nat)
    (C X V_bad : Finset (Fin H.numV))
    (hX : X.card ≤ k) (hdisj_CX : Disjoint C X) (hdisj_CV : Disjoint C V_bad)
    (hB_bad : BrambleHits B V_bad) (Ps : List (List (Fin H.numV)))
    (hP : DisjointABPaths (fun u v => decide (u ∉ C) && decide (v ∉ C) && hyperAdjBool H u v)
      X V_bad X.card Ps) :
    ∀ t : BagTree H.numV,
      SepSubtree H t → EdgeInteriorCov H t → (∀ v, t.LocalRI v) →
      (∀ u ∈ V_bad, t.hasVert u = true → u ∈ t.bag) →
      (∀ b ∈ t.allBags, k < bagCard b → ¬ BrambleHits (insert C B) (bagFinset b)) →
      ∀ b ∈ (transformW C X t).allBags,
        bagCard b ≤ t.maxBagCard ∧ (k < bagCard b → ¬ BrambleHits B (bagFinset b))
  | .node bag cs, hsep, hcov, hri, hVbad, hAdm, b, hb => by
      rw [transformW, BagTree.allBags_node] at hb
      rcases List.mem_cons.mp hb with rfl | hmem
      · have hcard : bagCard (wBag C X (.node bag cs)) ≤ bagCard bag := by
          rw [dedupVert_eq_finset, dedupVert_eq_finset, bagFinset_wBag]
          let X_in := X.filter fun x => (BagTree.node bag cs).hasVert x = true ∧ x ∉ bagFinset bag
          let V_out := bagFinset bag \ (C ∪ X)
          have hW_sub : (bagFinset bag ∩ (C ∪ X)) ∪ Finset.univ.filter (fun x =>
              decide (x ∈ X ∧ (BagTree.node bag cs).hasVert x = true)) ⊆
              (bagFinset bag ∩ (C ∪ X)) ∪ X_in := fun z hz => by
            rcases Finset.mem_union.mp hz with h1 | h2
            · exact Finset.mem_union_left _ h1
            · obtain ⟨hzX, hzt⟩ := by
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using h2
              by_cases hzbag : z ∈ bagFinset bag
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzbag, Finset.mem_union_right _ hzX⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzX, hzt, hzbag⟩)
          have hdisj_W : Disjoint (bagFinset bag ∩ (C ∪ X)) X_in := Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_filter.mp h2).2.2 (Finset.mem_inter.mp h1).1
          have hdisj_V : Disjoint (bagFinset bag ∩ (C ∪ X)) V_out := Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hunion_V : (bagFinset bag ∩ (C ∪ X)) ∪ V_out = bagFinset bag := by
            ext z; by_cases h1 : z ∈ bagFinset bag <;> by_cases h2 : z ∈ C ∪ X <;> simp [V_out, h1, h2]
          have hX_le : X_in.card ≤ V_out.card := by
            classical
            have hw_exists : ∀ x ∈ X_in,
                ∃ i : Fin Ps.length, ∃ w ∈ V_out, (Ps[i.1]'i.2).head? = some x ∧ w ∈ Ps[i.1]'i.2 := by
              intro x hx
              have hxX := (Finset.mem_filter.mp hx).1
              have hxt := (Finset.mem_filter.mp hx).2.1
              have hxnbag := (Finset.mem_filter.mp hx).2.2
              obtain ⟨i, hi, hhd⟩ := disjointABPaths_head_cover hP x hxX
              obtain ⟨hep, _, ⟨bx, hbxV, hbxlast⟩⟩ := hP.2.1 (Ps[i]'hi) (List.getElem_mem hi)
              have hnoC := isEPath_noC_verts C X (Ps[i]'hi) hep ⟨x, hxX, hhd⟩ hdisj_CX
              have hnoX : ∀ w ∈ Ps[i]'hi, w ∈ X → w = x := fun w hw hwX => by
                by_contra hne
                obtain ⟨j, hj, hhdj⟩ := disjointABPaths_head_cover hP w hwX
                have hij : i ≠ j := fun heq => by subst heq; rw [hhd] at hhdj; exact hne (Option.some.inj hhdj).symm
                exact hP.2.2 i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij w hw
                  (List.mem_of_head? hhdj)
              obtain ⟨w, hw_mem, hw_bag, hninC⟩ :
                  ∃ w ∈ Ps[i]'hi, w ∈ bagFinset bag ∧ w ∉ C := by
                cases hbv : (BagTree.node bag cs).hasVert bx with
                | true => exact ⟨bx, List.mem_of_getLast? hbxlast,
                    (mem_bagFinset bag bx).mpr (hVbad bx hbxV hbv), Finset.disjoint_right.mp hdisj_CV hbxV⟩
                | false =>
                    obtain ⟨w, hw_mem, hw_bag⟩ :=
                      isEPath_hits_bag_of_hasVert hsep (Ps[i]'hi) hep ⟨x, hhd, hxt⟩ ⟨bx, hbxlast, hbv⟩
                    exact ⟨w, hw_mem, hw_bag, hnoC w hw_mem⟩
              have hne_w : w ≠ x := fun h => hxnbag (h ▸ hw_bag)
              have hninX : w ∉ X := fun hx' => hne_w (hnoX w hw_mem hx')
              exact ⟨⟨i, hi⟩, w,
                Finset.mem_sdiff.mpr ⟨hw_bag, fun hc => (Finset.mem_union.mp hc).elim hninC hninX⟩, hhd, hw_mem⟩
            let pick : Fin H.numV → Fin H.numV := fun x =>
              if hx : x ∈ X_in then Classical.choose (Classical.choose_spec (hw_exists x hx)) else x
            refine Finset.card_le_card_of_injOn pick (fun x hx => by
              have hx' : x ∈ X_in := hx; dsimp only [pick]; simp only [hx', ↓reduceDIte]
              exact (Classical.choose_spec (Classical.choose_spec (hw_exists x hx'))).1) fun x hx y hy hxy => by
              have hx' : x ∈ X_in := hx; have hy' : y ∈ X_in := hy
              dsimp only [pick] at hxy; simp only [hx', hy', ↓reduceDIte] at hxy
              let ix := Classical.choose (hw_exists x hx'); let iy := Classical.choose (hw_exists y hy')
              have hsx := Classical.choose_spec (Classical.choose_spec (hw_exists x hx'))
              have hsy := Classical.choose_spec (Classical.choose_spec (hw_exists y hy'))
              have heq_idx : ix.1 = iy.1 := by
                by_contra hij
                exact hP.2.2 ix.1 iy.1 _ _ (List.getElem?_eq_getElem ix.2)
                  (List.getElem?_eq_getElem iy.2) hij _ hsx.2.2 (hxy ▸ hsy.2.2)
              have hhead_eq : (Ps[ix.1]'ix.2).head? = (Ps[iy.1]'iy.2).head? := by simp only [heq_idx]
              exact Option.some.inj (hsx.2.1.symm.trans (hhead_eq.trans hsy.2.1))
          calc _ ≤ ((bagFinset bag ∩ (C ∪ X)) ∪ X_in).card := Finset.card_le_card hW_sub
            _ = (bagFinset bag ∩ (C ∪ X)).card + X_in.card := Finset.card_union_of_disjoint hdisj_W
            _ ≤ (bagFinset bag ∩ (C ∪ X)).card + V_out.card := Nat.add_le_add_left hX_le _
            _ = (bagFinset bag).card := by rw [← Finset.card_union_of_disjoint hdisj_V, hunion_V]
        refine ⟨Nat.le_trans hcard (BagTree.bagCard_root_le_maxBagCard (.node bag cs)), fun hk hitW => ?_⟩
        have hmissB' := hAdm bag (by rw [BagTree.allBags_node]; exact List.mem_cons_self)
          (Nat.lt_of_lt_of_le hk hcard)
        have hexS : ∃ S₀ ∈ insert C B, ¬ (S₀ ∩ bagFinset bag).Nonempty := by
          by_contra hn; apply hmissB'; intro S hS; by_contra he; exact hn ⟨S, hS, he⟩
        obtain ⟨S₀, hS0_in, hS0_miss⟩ := hexS
        rcases Finset.mem_insert.mp hS0_in with hS0_eq | hS0B
        · have hsubX : bagFinset (wBag C X (.node bag cs)) ⊆ X := by
            intro z hz
            rw [bagFinset_wBag, Finset.mem_union] at hz
            rcases hz with hz1 | hz2
            · obtain ⟨hzbag, hzCX⟩ := Finset.mem_inter.mp hz1
              rcases Finset.mem_union.mp hzCX with hzC | hzX
              · exact absurd ⟨z, Finset.mem_inter.mpr ⟨hS0_eq ▸ hzC, hzbag⟩⟩ hS0_miss
              · exact hzX
            · exact (decide_eq_true_eq.mp (Finset.mem_filter.mp hz2).2).1
          rw [dedupVert_eq_finset] at hk
          have hcX := Nat.le_trans (Finset.card_le_card hsubX) hX
          omega
        · obtain ⟨w₀, hw0⟩ := hitW S₀ hS0B; obtain ⟨hw0S, hw0W⟩ := Finset.mem_inter.mp hw0
          rw [bagFinset_wBag, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hw0W
          have hw0_X : w₀ ∈ X ∧ (BagTree.node bag cs).hasVert w₀ = true := by
            rcases hw0W with ⟨hw0bag, _⟩ | ⟨_, h2⟩
            · exact absurd ⟨w₀, Finset.mem_inter.mpr ⟨hw0S, hw0bag⟩⟩ hS0_miss
            · exact decide_eq_true_eq.mp h2
          obtain ⟨v₀, hv0⟩ := hB_bad S₀ hS0B; obtain ⟨hv0S, hv0Vbad⟩ := Finset.mem_inter.mp hv0
          have hv0_false : (BagTree.node bag cs).hasVert v₀ = false := by
            cases htv : (BagTree.node bag cs).hasVert v₀ with
            | false => rfl
            | true => exact absurd ⟨v₀, Finset.mem_inter.mpr ⟨hv0S, (mem_bagFinset bag v₀).mpr
                (hVbad v₀ hv0Vbad htv)⟩⟩ hS0_miss
          obtain ⟨wk⟩ := (hB.1 S₀ hS0B).2 w₀ hw0S v₀ hv0S
          obtain ⟨m, hmS, hmbag⟩ := sepSubtree_walk_hits_bag hsep wk hw0_X.2 hv0_false
          exact hS0_miss ⟨m, Finset.mem_inter.mpr ⟨hmS, (mem_bagFinset bag m).mpr hmbag⟩⟩
      · obtain ⟨c', hc', hbc'⟩ := List.mem_flatMap.mp hmem; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        have hc_vbad : ∀ u ∈ V_bad, c.hasVert u = true → u ∈ c.bag := fun u hu hcu =>
          (hri u).down hc (hVbad u hu (by
            rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨c, hc, hcu⟩)) hcu
        have hc_adm : ∀ x ∈ c.allBags, k < bagCard x → ¬ BrambleHits (insert C B) (bagFinset x) :=
          fun x hx => hAdm x (by
            rw [BagTree.allBags_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hx⟩))
        have hrec := transformW_bag_le_and_admissible H B hB k C X V_bad hX hdisj_CX hdisj_CV hB_bad Ps hP c
          (sepSubtree_child hsep hcov hri hc) (edgeInteriorCov_child hcov hri hc)
          (fun v => ((BagTree.localRI_node v bag cs).mp (hri v)).1 c hc) hc_vbad hc_adm b hbc'
        exact ⟨Nat.le_trans hrec.1 (BagTree.child_maxBagCard_le (.node bag cs) hc), hrec.2⟩
termination_by t => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc


private theorem hyperedge_endpoints_in_comp_or_X {H : FiniteHypergraph}
    (X : Finset (Fin H.numV)) (r : Fin H.numV)
    (e : Fin H.numE) (c u : Fin H.numV)
    (hc : c ∈ compVerts H X r) (hec : H.inc e c = true) (heu : H.inc e u = true) :
    u ∈ compVerts H X r ∪ X := by
  by_cases huX : u ∈ X
  · exact Finset.mem_union_right _ huX
  · refine Finset.mem_union_left _ (mem_compVerts_iff.mpr ?_)
    obtain ⟨hwc⟩ := mem_compVerts_iff.mp hc
    have hcX : c ∉ X := Finset.disjoint_left.mp compVerts_disjoint hc
    by_cases hcu : c = u
    · subst hcu; exact ⟨hwc⟩
    · exact ⟨walkAvoidsV_trans hwc (.step c hcX ⟨hcu, e, hec, heu⟩ (.nil u huX))⟩

private def xAdjVerts (H : FiniteHypergraph) (C X : Finset (Fin H.numV)) : Finset (Fin H.numV) :=
  X.filter fun x => ∃ e : Fin H.numE, ∃ c ∈ C, H.inc e c = true ∧ H.inc e x = true

private theorem xAdj_no_touch_miss (H : FiniteHypergraph) (C X S₀ : Finset (Fin H.numV))
    (hmiss : ¬ HyperTouch H C S₀) :
    ¬ ((C ∪ xAdjVerts H C X) ∩ S₀).Nonempty := by
  rintro ⟨w, hw⟩
  obtain ⟨hwCX, hwS⟩ := Finset.mem_inter.mp hw
  rcases Finset.mem_union.mp hwCX with hwC | hwx
  · exact hmiss (Or.inl ⟨w, hwC, hwS⟩)
  · obtain ⟨_, e, c, hcC, hec, hew⟩ := Finset.mem_filter.mp hwx
    exact hmiss (Or.inr ⟨e, c, w, hcC, hwS, hec, hew⟩)

private def compAdjTree (H : FiniteHypergraph) (B : Finset (Finset (Fin H.numV))) (k : Nat)
    (X : Finset (Fin H.numV)) (t : BagTree H.numV) (C : Finset (Fin H.numV)) : Prop :=
  (∀ v, t.hasVert v = true → v ∈ C ∪ X) ∧
  (∀ v ∈ C, t.hasVert v = true) ∧
  (∀ e, (∃ c ∈ C, H.inc e c = true) → t.coversHyperedge H e = true) ∧
  (∀ v ∈ X, t.hasVert v = true → v ∈ t.bag) ∧
  (∀ v, t.LocalRI v) ∧
  (∀ b ∈ t.allBags, k < bagCard b → ¬ BrambleHits B (bagFinset b))

private theorem bellenbaum_walk_split {H : FiniteHypergraph}
    (S X Y : Finset (Fin H.numV)) (r b : Fin H.numV)
    (hbC : b ∉ compVerts H X r)
    (E_noC : Fin H.numV → Fin H.numV → Bool)
    (hE : ∀ u v, E_noC u v = (decide (u ∉ compVerts H X r) && decide (v ∉ compVerts H X r) &&
      hyperAdjBool H u v)) :
    ∀ {a : Fin H.numV}, WalkAvoidsV H (Finset.univ \ S) a b →
      (∃ y ∈ S, y ∈ Y) ∨
      (∃ x ∈ S ∩ X, EWalk E_noC Y x b) ∨
      (Nonempty (WalkAvoidsV H X a b) ∧ a ∉ compVerts H X r ∧ EWalk E_noC Y a b)
  | _, .nil u huS => by
      by_cases huY : u ∈ Y
      · exact Or.inl ⟨u, by
          by_contra hn; exact huS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hn⟩), huY⟩
      · have huS' : u ∈ S := by
          by_contra hn; exact huS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hn⟩)
        by_cases huX : u ∈ X
        · exact Or.inr (Or.inl ⟨u, Finset.mem_inter.mpr ⟨huS', huX⟩, .nil u huY⟩)
        · exact Or.inr (Or.inr ⟨⟨.nil u huX⟩, hbC, .nil u huY⟩)
  | _, @WalkAvoidsV.step _ _ u huS m _ hadj rest => by
      rcases bellenbaum_walk_split S X Y r b hbC E_noC hE rest with
        hY | hXew | ⟨⟨hwm⟩, hmC, hewk⟩
      · exact Or.inl hY
      · exact Or.inr (Or.inl hXew)
      · have huS' : u ∈ S := by
          by_contra hn; exact huS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hn⟩)
        by_cases huY : u ∈ Y
        · exact Or.inl ⟨u, huS', huY⟩
        · by_cases huX : u ∈ X
          · have huC : u ∉ compVerts H X r := Finset.disjoint_right.mp compVerts_disjoint huX
            have heno : E_noC u m = true := by
              rw [hE, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                hyperAdjBool_eq_true_iff]
              exact ⟨⟨huC, hmC⟩, hadj⟩
            exact Or.inr (Or.inl ⟨u, Finset.mem_inter.mpr ⟨huS', huX⟩, .step u m b huY heno hewk⟩)
          · have hwu : WalkAvoidsV H X u b := .step u huX hadj hwm
            have huC : u ∉ compVerts H X r := fun hu_in => by
              obtain ⟨hru⟩ := mem_compVerts_iff.mp hu_in
              exact hbC (mem_compVerts_iff.mpr ⟨walkAvoidsV_trans hru hwu⟩)
            have heno : E_noC u m = true := by
              rw [hE, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                hyperAdjBool_eq_true_iff]
              exact ⟨⟨huC, hmC⟩, hadj⟩
            exact Or.inr (Or.inr ⟨⟨hwu⟩, huC, .step u m b huY heno hewk⟩)

private theorem bellenbaum_diestel_aux (H : FiniteHypergraph) (k : Nat)
    (hno : ¬ HasBrambleGe H (k + 1)) :
    ∀ (m : Nat) (B : Finset (Finset (Fin H.numV))), (Finset.univ \ B).card ≤ m → IsBramble H B →
      ∃ td : TreeDecomp H, ∀ b ∈ td.root.allBags, k < bagCard b → ¬ BrambleHits B (bagFinset b) := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro B hm hB; classical
      have hex_hit : ∃ n : Nat, ∃ X : Finset (Fin H.numV), BrambleHits B X ∧ X.card = n :=
        ⟨(Finset.univ : Finset (Fin H.numV)).card, Finset.univ, fun S hS => by
          obtain ⟨v, hv⟩ := (hB.1 S hS).1; exact ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_univ v⟩⟩, rfl⟩
      have hXspec := Nat.find_spec hex_hit
      let X := Classical.choose hXspec
      have hBX : BrambleHits B X := (Classical.choose_spec hXspec).1
      have hXmin : ∀ Y : Finset (Fin H.numV), BrambleHits B Y → X.card ≤ Y.card := fun Y hY =>
        (Classical.choose_spec hXspec).2 ▸ Nat.find_min' hex_hit ⟨Y, hY, rfl⟩
      have hXk : X.card ≤ k := by
        by_contra hgt; exact hno ⟨B, hB, fun Y hY => Nat.le_trans (by omega) (hXmin Y hY)⟩
      let reps := compReps H X (List.finRange H.numV)
      have buildSubtree : ∀ r ∈ reps,
          (∃ td : TreeDecomp H, ∀ b ∈ td.root.allBags, k < bagCard b → ¬ BrambleHits B (bagFinset b)) ∨
          ∃ t : BagTree H.numV, compAdjTree H B k X t (compVerts H X r) := fun r hr => by
        let C := compVerts H X r; have hrX : r ∉ X := compReps_nin hr
        by_cases htouch : ∀ S ∈ B, HyperTouch H C S
        · have hC_nin : C ∉ B := fun hCB => by
            obtain ⟨x, hx⟩ := hBX C hCB
            exact Finset.disjoint_left.mp compVerts_disjoint (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
          let B' := insert C B
          have hB'_bramble : IsBramble H B' := by
            refine ⟨fun S hS => (Finset.mem_insert.mp hS).elim
              (fun h => h ▸ isConnectedSet_compVerts hrX) (hB.1 S), fun S₁ h1 S₂ h2 => ?_⟩
            rcases Finset.mem_insert.mp h1 with rfl | h1B <;> rcases Finset.mem_insert.mp h2 with rfl | h2B
            · exact Or.inl ⟨r, mem_compVerts_iff.mpr ⟨.nil r hrX⟩, mem_compVerts_iff.mpr ⟨.nil r hrX⟩⟩
            · exact htouch S₂ h2B
            · rcases htouch S₁ h1B with ⟨w, hw1, hw2⟩ | ⟨e, u, w, hu1, hw2, heu, hew⟩
              · exact Or.inl ⟨w, hw2, hw1⟩
              · exact Or.inr ⟨e, w, u, hw2, hu1, hew, heu⟩
            · exact hB.2 S₁ h1B S₂ h2B
          have hlt_m : (Finset.univ \ B').card < m := Nat.lt_of_lt_of_le (Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun S hS => Finset.mem_sdiff.mpr ⟨Finset.mem_univ S,
              fun h => (Finset.mem_sdiff.mp hS).2 (Finset.mem_insert_of_mem h)⟩, fun heq => by
                have hCm : C ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ C, hC_nin⟩
                rw [← heq] at hCm; exact (Finset.mem_sdiff.mp hCm).2 (Finset.mem_insert_self C B)⟩)) hm
          obtain ⟨td', htd'_adm⟩ := ih _ hlt_m B' (Nat.le_refl _) hB'_bramble
          by_cases hbad : ∃ b_bad ∈ td'.root.allBags, k < bagCard b_bad ∧ BrambleHits B (bagFinset b_bad)
          · obtain ⟨b_bad, hb_mem, hk_bad, hhit_bad⟩ := hbad
            have hdisj_CV : Disjoint C (bagFinset b_bad) := Finset.disjoint_left.mpr fun w hwC hwV =>
              htd'_adm b_bad hb_mem hk_bad fun S hS => (Finset.mem_insert.mp hS).elim
                (fun h => h ▸ ⟨w, Finset.mem_inter.mpr ⟨hwC, hwV⟩⟩) (hhit_bad S)
            obtain ⟨td_bad, hroot_bad, _, hall_bad⟩ := reRootToBag td' hb_mem
            let E_noC : Fin H.numV → Fin H.numV → Bool :=
              fun u v => decide (u ∉ C) && decide (v ∉ C) && hyperAdjBool H u v
            have hSym : ∀ x y, E_noC x y = E_noC y x := fun x y => by
              dsimp only [E_noC]; apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, decide_eq_true_eq, hyperAdjBool_eq_true_iff]
              exact ⟨fun ⟨⟨h1, h2⟩, hadj⟩ => ⟨⟨h2, h1⟩, hyperAdj_symm hadj⟩,
                fun ⟨⟨h1, h2⟩, hadj⟩ => ⟨⟨h2, h1⟩, hyperAdj_symm hadj⟩⟩
            have hIrr : ∀ x, E_noC x x = false := fun x => by
              dsimp only [E_noC]; cases decide (x ∉ C) <;> simp [hyperAdjBool]
            have hSep : ∀ Y : Finset (Fin H.numV), IsESep E_noC X (bagFinset b_bad) Y → X.card ≤ Y.card :=
              fun Y hsep => hXmin Y fun S hS => by
                obtain ⟨x₀, hx0⟩ := hBX S hS; obtain ⟨hx0S, hx0X⟩ := Finset.mem_inter.mp hx0
                obtain ⟨v₀, hv0⟩ := hhit_bad S hS; obtain ⟨hv0S, hv0V⟩ := Finset.mem_inter.mp hv0
                obtain ⟨wk⟩ := (hB.1 S hS).2 x₀ hx0S v₀ hv0S
                rcases bellenbaum_walk_split S X Y r v₀ (Finset.disjoint_right.mp hdisj_CV hv0V)
                  E_noC (fun _ _ => rfl) wk with ⟨y, hyS, hyY⟩ | ⟨x, hxSX, hew⟩ | ⟨⟨hwx⟩, _, _⟩
                · exact ⟨y, Finset.mem_inter.mpr ⟨hyS, hyY⟩⟩
                · exact absurd hew (hsep x (Finset.mem_inter.mp hxSX).2 v₀ hv0V)
                · exact absurd hx0X (walkAvoidsV_fst_not_mem hwx)
            obtain ⟨Ps, hP⟩ := goring_menger E_noC hSym hIrr X (bagFinset b_bad) X.card hSep
            have hW_adm := transformW_bag_le_and_admissible H B hB k C X (bagFinset b_bad) hXk
              compVerts_disjoint hdisj_CV hhit_bad Ps hP td_bad.root (sepSubtree_root td_bad)
              (edgeInteriorCov_root td_bad) td_bad.running_intersection
              (fun u hu _ => by rw [hroot_bad]; exact (mem_bagFinset b_bad u).mp hu)
              (fun b hb => htd'_adm b ((hall_bad b).mp hb))
            refine Or.inr ⟨transformW C X td_bad.root,
              fun v hv => ((transformW_hasVert C X v td_bad.root).mp hv).1,
              fun v hv => (transformW_hasVert C X v td_bad.root).mpr
                ⟨Finset.mem_union_left _ hv, td_bad.vert_covered v⟩,
              fun e ⟨c, hcC, hec⟩ => transformW_coversHyperedge H C X e
                (fun u heu => hyperedge_endpoints_in_comp_or_X X r e c u hcC hec heu)
                td_bad.root (td_bad.edge_covered e),
              fun v hvX _ => by
                rw [transformW_bag]; dsimp only [wBag]; rw [mem_finsetToList]
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ v, decide_eq_true ⟨hvX, td_bad.vert_covered v⟩⟩),
              fun v => transformW_localRI C X td_bad.root v (td_bad.running_intersection v),
              fun b hb hk hhit => (hW_adm b hb).2 hk hhit⟩
          · exact Or.inl ⟨td', fun b hb hk hhit => hbad ⟨b, hb, hk, hhit⟩⟩
        · refine Or.inr ⟨BagTree.node (finsetToList H.numV (C ∪ xAdjVerts H C X)) [],
            fun v hv => ?_, fun v hv => ?_, fun e ⟨c, hcC, hec⟩ => ?_, fun v _ hv => ?_, fun v => ?_,
            fun b hb _ hhit => ?_⟩
          · rw [BagTree.hasVert_node, List.any_nil, Bool.or_false, memBool_fin_iff_at,
              mem_finsetToList, Finset.mem_union] at hv
            exact hv.elim (fun h => Finset.mem_union_left _ h)
              fun hvx => Finset.mem_union_right _ (Finset.mem_filter.mp hvx).1
          · rw [BagTree.hasVert_node, List.any_nil, Bool.or_false, memBool_fin_iff_at, mem_finsetToList]
            exact Finset.mem_union_left _ hv
          · rw [BagTree.coversHyperedge_node, List.any_nil, Bool.or_false, List.all_eq_true]; intro v hv
            rw [memBool_fin_iff_at, mem_finsetToList]
            rcases Finset.mem_union.mp (hyperedge_endpoints_in_comp_or_X X r e c v hcC hec
              (mem_canonSubset.mp hv)) with hvC | hvX
            · exact Finset.mem_union_left _ hvC
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvX, e, c, hcC, hec, mem_canonSubset.mp hv⟩)
          · rwa [BagTree.hasVert_node, List.any_nil, Bool.or_false, memBool_fin_iff_at] at hv
          · rw [BagTree.localRI_node]
            exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
          · rw [BagTree.allBags_node, List.flatMap_nil, List.mem_singleton] at hb; subst hb
            obtain ⟨S₀, hS0, hS0_miss⟩ : ∃ S₀ ∈ B, ¬ HyperTouch H C S₀ := by
              by_contra hn; apply htouch; intro S hS; by_contra he; exact hn ⟨S, hS, he⟩
            have heq_f : bagFinset (finsetToList H.numV (C ∪ xAdjVerts H C X)) = C ∪ xAdjVerts H C X := by
              ext v; simp [mem_bagFinset, mem_finsetToList]
            rw [heq_f] at hhit; have hhit' := hhit S₀ hS0; rw [Finset.inter_comm] at hhit'
            exact xAdj_no_touch_miss H C X S₀ hS0_miss hhit'
      have glueLoop : ∀ (rs : List (Fin H.numV)),
          (∀ r ∈ rs, (∃ td : TreeDecomp H, ∀ b ∈ td.root.allBags, k < bagCard b → ¬ BrambleHits B (bagFinset b)) ∨
            ∃ t : BagTree H.numV, compAdjTree H B k X t (compVerts H X r)) →
          (∀ i j (hi : i < rs.length) (hj : j < rs.length), i ≠ j →
            Disjoint (compVerts H X (rs[i]'hi)) (compVerts H X (rs[j]'hj))) →
          (∃ td : TreeDecomp H, ∀ b ∈ td.root.allBags, k < bagCard b → ¬ BrambleHits B (bagFinset b)) ∨
          ∃ ts : List (BagTree H.numV), ∃ hlen : ts.length = rs.length,
            ∀ i (hi : i < rs.length), compAdjTree H B k X (ts[i]'(hlen ▸ hi)) (compVerts H X (rs[i]'hi)) := by
        intro rs; induction rs with
        | nil => intro _ _; exact Or.inr ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
        | cons r₀ rs' ih_rs =>
            intro hbuild hdisj_rs
            rcases hbuild r₀ List.mem_cons_self with htd | ⟨t₀, ht0⟩
            · exact Or.inl htd
            · rcases ih_rs (fun r hr => hbuild r (List.mem_cons_of_mem _ hr)) (fun i j hi hj hne =>
                hdisj_rs (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
                  (fun h => hne (Nat.succ.inj h))) with htd | ⟨ts', hlen', hts'⟩
              · exact Or.inl htd
              · refine Or.inr ⟨t₀ :: ts', congrArg Nat.succ hlen', fun i hi => ?_⟩
                cases i with | zero => exact ht0 | succ j => exact hts' j (Nat.lt_of_succ_lt_succ hi)
      rcases glueLoop reps buildSubtree (compReps_disjoint (List.finRange H.numV)) with htd | ⟨ts, hlen, hts⟩
      · exact htd
      · let root : BagTree H.numV := .node (finsetToList H.numV X) ts
        refine ⟨⟨root, fun v => ?_, fun e => ?_, fun v => ?_⟩, fun b hb hk => ?_⟩
        · rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff_at, mem_finsetToList, List.any_eq_true]
          by_cases hvX : v ∈ X
          · exact Or.inl hvX
          · right; obtain ⟨r, hr, hvr⟩ := compReps_covers (List.finRange H.numV) v (List.mem_finRange v) hvX
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
            exact ⟨ts[i]'(hlen ▸ hi), List.getElem_mem (hlen ▸ hi), (hts i hi).2.1 v hvr⟩
        · rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true, List.any_eq_true]
          by_cases hallX : ∀ v : Fin H.numV, H.inc e v = true → v ∈ X
          · exact Or.inl fun v hv => (memBool_fin_iff_at _ _).mpr
              ((mem_finsetToList _ _).mpr (hallX v (mem_canonSubset.mp hv)))
          · right; obtain ⟨v, hev, hvX⟩ : ∃ v : Fin H.numV, H.inc e v = true ∧ v ∉ X := by
              by_contra hn; apply hallX; intro x hx; by_contra hnx; exact hn ⟨x, hx, hnx⟩
            obtain ⟨r, hr, hvr⟩ := compReps_covers (List.finRange H.numV) v (List.mem_finRange v) hvX
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
            exact ⟨ts[i]'(hlen ▸ hi), List.getElem_mem (hlen ▸ hi), (hts i hi).2.2.1 e ⟨v, hvr, hev⟩⟩
        · rw [BagTree.localRI_node]
          refine ⟨fun c hc => ?_, fun c hc hv_bag hcv => ?_, fun i j hi hj hij h1 h2 => ?_⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc; exact (hts i (hlen ▸ hi)).2.2.2.2.1 v
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc; rw [mem_finsetToList] at hv_bag
            exact (hts i (hlen ▸ hi)).2.2.2.1 v hv_bag hcv
          · rw [mem_finsetToList]
            have hi' : i < reps.length := hlen ▸ hi; have hj' : j < reps.length := hlen ▸ hj
            rcases Finset.mem_union.mp ((hts i hi').1 v h1) with hv1 | hvX
            · exact (Finset.mem_union.mp ((hts j hj').1 v h2)).elim
                (fun hv2 => absurd hv2 (Finset.disjoint_left.mp
                  (compReps_disjoint (List.finRange H.numV) i j hi' hj' hij) hv1)) id
            · exact hvX
        · dsimp only [root] at hb; rw [BagTree.allBags_node] at hb
          rcases List.mem_cons.mp hb with rfl | hmem
          · rw [dedupVert_eq_finset] at hk
            have heq_f : bagFinset (finsetToList H.numV X) = X := by ext v; simp [mem_bagFinset, mem_finsetToList]
            rw [heq_f] at hk; omega
          · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
            exact (hts i (hlen ▸ hi)).2.2.2.2.2 b hbc hk

private theorem not_hasBrambleGe_implies_hasTreeWidth (H : FiniteHypergraph) (k : Nat)
    (hno : ¬ HasBrambleGe H (k + 1)) : HasTreeWidth H (k - 1) := by
  cases k with
  | zero =>
      by_cases hpos : 0 < H.numV
      · exfalso
        apply hno
        let v0 : Fin H.numV := ⟨0, hpos⟩
        refine ⟨{({v0} : Finset (Fin H.numV))}, ⟨?_, ?_⟩, fun X hhit => ?_⟩
        · intro S hS
          rw [Finset.mem_singleton] at hS
          subst hS
          exact ⟨⟨v0, Finset.mem_singleton_self v0⟩, fun u hu v hv => by
            rw [Finset.mem_singleton] at hu hv
            subst hu hv
            exact ⟨WalkAvoidsV.nil v0 fun hm =>
              (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self v0)⟩⟩
        · intro S₁ h1 S₂ h2
          rw [Finset.mem_singleton] at h1 h2
          subst h1 h2
          exact Or.inl ⟨v0, Finset.mem_singleton_self v0, Finset.mem_singleton_self v0⟩
        · obtain ⟨w, hw⟩ := hhit {v0} (Finset.mem_singleton_self _)
          obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
          exact Finset.card_pos.mpr ⟨w, hw2⟩
      · have hzero : H.numV = 0 := Nat.eq_zero_of_not_pos hpos
        let td0 : TreeDecomp H :=
          { root := .node [] []
            vert_covered := fun v => absurd (Nat.lt_of_lt_of_eq v.isLt hzero) (Nat.not_lt_zero _)
            edge_covered := fun e => by
              rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true]
              exact Or.inl fun v _ => absurd (Nat.lt_of_lt_of_eq v.isLt hzero) (Nat.not_lt_zero _)
            running_intersection := fun v =>
              absurd (Nat.lt_of_lt_of_eq v.isLt hzero) (Nat.not_lt_zero _) }
        exact ⟨td0, Nat.zero_le _⟩
  | succ k' =>
      obtain ⟨td, hAdm⟩ :=
        bellenbaum_diestel_aux H (k' + 1) hno (Finset.univ : Finset (Finset (Fin H.numV))).card
          ∅ (Finset.card_le_card Finset.sdiff_subset)
          ⟨fun _ h => (nomatch h), fun _ h _ _ => (nomatch h)⟩
      refine ⟨td, ?_⟩
      have hmax : td.root.maxBagCard ≤ k' + 1 := by
        apply BagTree.maxBagCard_le_of_allBags
        intro b hb
        by_contra hlt
        exact hAdm b hb (Nat.lt_of_not_ge hlt) fun _ h => (nomatch h)
      change td.root.maxBagCard - 1 ≤ k' + 1 - 1
      omega

/-- **Inline Bellenbaum–Diestel Theorem (`[GTT18-0BB]`):**
For every `FiniteHypergraph H` and cop count `1 ≤ k`, treewidth `≤ k - 1`, absence of a bramble
of hitting order `≥ k + 1`, visible vertex cops `≤ k`, and monotone visible vertex cops `≤ k`
are all constructively equivalent:
`HasTreeWidth H (k - 1) ↔ ¬ HasBrambleGe H (k + 1) ↔ CopsWinVertexGame H k ↔ CopsWinMonVertexGame H k`. -/
theorem gtt18_treewidth_copsRobber_bramble_collapse (H : FiniteHypergraph) (k : Nat) (hk : 1 ≤ k) :
    (HasTreeWidth H (k - 1) ↔ ¬ HasBrambleGe H (k + 1)) ∧
    (¬ HasBrambleGe H (k + 1) ↔ CopsWinVertexGame H k) ∧
    (CopsWinVertexGame H k ↔ CopsWinMonVertexGame H k) := by
  have h1 : HasTreeWidth H (k - 1) → CopsWinMonVertexGame H k := fun htw =>
    (copsWinMonVertexGame_iff_hasTreeWidth H k hk).mpr htw
  have h2 : CopsWinMonVertexGame H k → CopsWinVertexGame H k :=
    copsWinMonVertexGame_implies_vertexGame
  have h3 : CopsWinVertexGame H k → ¬ HasBrambleGe H (k + 1) := fun hc hbr =>
    hasBrambleGe_implies_not_copsWinVertexGame H k hbr hc
  have h4 : ¬ HasBrambleGe H (k + 1) → HasTreeWidth H (k - 1) :=
    not_hasBrambleGe_implies_hasTreeWidth H k
  refine ⟨⟨fun htw => h3 (h2 (h1 htw)), h4⟩, ⟨fun hno => h2 (h1 (h4 hno)), h3⟩,
    ⟨fun hvc => h1 (h4 (h3 hvc)), h2⟩⟩

/-! ## Section 2: Line-Graph Width, Pre-Order `DPSD`, & Collapses (`Cors 15–16`, `[GTT18-E4, E5]`) -/

private theorem hasTreeWidth_lineHypergraph_implies_maxDeg_add_one (G : TseitinGraph) {w : Nat}
    (htw : HasTreeWidth (lineHypergraph G) w) : TseitinHasMaxDeg G (w + 1) := by
  intro v
  by_contra hlt
  have hge : w + 2 ≤ (incEdges G v).length := by omega
  have hnd : (incEdges G v).Nodup := (List.nodup_finRange G.numE).filter _
  have hfin : incEdgesFinset G v = (incEdges G v).toFinset := by
    ext e
    rw [mem_incEdgesFinset_iff, List.mem_toFinset, mem_incEdges_iff]
  have hcard : (incEdgesFinset G v).card = (incEdges G v).length := by
    rw [hfin, List.toFinset_card_of_nodup hnd]
  let B : Finset (Finset (Fin (lineHypergraph G).numV)) :=
    (incEdgesFinset G v).image fun (e : Fin (lineHypergraph G).numV) => ({e} : Finset (Fin (lineHypergraph G).numV))
  have hB : IsBramble (lineHypergraph G) B := by
    refine ⟨?_, ?_⟩
    · intro S hS
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hS
      refine ⟨⟨e, Finset.mem_singleton_self e⟩, fun u hu x hx => ?_⟩
      simp only [Finset.mem_singleton] at hu hx
      rw [hu, hx]
      exact ⟨WalkAvoidsV.nil e fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self e)⟩
    · intro S₁ h1 S₂ h2
      obtain ⟨e₁, he1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, he2, rfl⟩ := Finset.mem_image.mp h2
      by_cases heq : e₁ = e₂
      · subst heq
        exact Or.inl ⟨e₁, Finset.mem_singleton_self e₁, Finset.mem_singleton_self e₁⟩
      · have hsh : sharesEndpoint G e₁ e₂ = true := by
          have hi1 := mem_incEdgesFinset_iff.mp he1
          have hi2 := mem_incEdgesFinset_iff.mp he2
          dsimp only [EdgeInc] at hi1 hi2
          dsimp only [sharesEndpoint]
          rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2 <;> simp [h1, h2]
        obtain ⟨_, p, hp1, hp2⟩ := (hyperAdj_line_iff G e₁ e₂).mpr ⟨heq, hsh⟩
        exact Or.inr ⟨p, e₁, e₂, Finset.mem_singleton_self e₁, Finset.mem_singleton_self e₂, hp1, hp2⟩
  have hbr : HasBrambleGe (lineHypergraph G) (w + 2) := by
    refine ⟨B, hB, fun X hhit => ?_⟩
    have hsub : incEdgesFinset G v ⊆ (X : Finset (Fin G.numE)) := fun e he => by
      obtain ⟨u, hu⟩ := hhit ({(e : Fin (lineHypergraph G).numV)}) (Finset.mem_image_of_mem _ he)
      obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      have hu1' : u = (e : Fin (lineHypergraph G).numV) := Finset.mem_singleton.mp hu1
      rw [← hu1']
      exact hu2
    exact Nat.le_trans hge (hcard ▸ Finset.card_le_card hsub)
  have hno := (gtt18_treewidth_copsRobber_bramble_collapse (lineHypergraph G) (w + 1)
    (Nat.succ_le_succ (Nat.zero_le _))).1.mp htw
  exact hno hbr

private def dedupFirst {α : Type} [DecidableEq α] : List α → List α → List α
  | _, [] => []
  | seen, x :: xs =>
      if x ∈ seen then dedupFirst seen xs else x :: dedupFirst (x :: seen) xs

private theorem mem_dedupFirst {α : Type} [DecidableEq α] :
    ∀ (seen xs : List α) {a : α}, a ∈ dedupFirst seen xs ↔ a ∈ xs ∧ a ∉ seen
  | _, [], _ => by simp [dedupFirst]
  | seen, x :: xs, a => by
      dsimp only [dedupFirst]
      by_cases hx : x ∈ seen
      · simp only [hx, ↓reduceIte, mem_dedupFirst seen xs, List.mem_cons]
        exact ⟨fun ⟨ha, hna⟩ => ⟨Or.inr ha, hna⟩,
          fun ⟨h, hna⟩ => ⟨h.resolve_left (fun r => by subst r; exact absurd hx hna), hna⟩⟩
      · simp only [hx, ↓reduceIte, List.mem_cons, mem_dedupFirst (x :: seen) xs]
        exact ⟨fun h => h.elim (fun r => by subst r; exact ⟨Or.inl rfl, hx⟩)
            fun ⟨ha, hna⟩ => ⟨Or.inr ha, fun h => hna (Or.inr h)⟩,
          fun ⟨h, hna⟩ => h.elim Or.inl fun ha => by
            by_cases hax : a = x; exact Or.inl hax; exact Or.inr ⟨ha, fun h => h.elim hax hna⟩⟩

private theorem dedupFirst_nodup {α : Type} [DecidableEq α] :
    ∀ (seen xs : List α), (dedupFirst seen xs).Nodup
  | _, [] => List.nodup_nil
  | seen, x :: xs => by
      dsimp only [dedupFirst]; split_ifs with hx
      · exact dedupFirst_nodup seen xs
      · exact List.nodup_cons.mpr ⟨fun h => ((mem_dedupFirst _ xs).mp h).2 List.mem_cons_self,
          dedupFirst_nodup (x :: seen) xs⟩

private theorem dedupFirst_congr {α : Type} [DecidableEq α] {s₁ s₂ : List α}
    (heq : ∀ a, a ∈ s₁ ↔ a ∈ s₂) : ∀ xs : List α, dedupFirst s₁ xs = dedupFirst s₂ xs
  | [] => rfl
  | x :: xs => by
      dsimp only [dedupFirst]
      by_cases h : x ∈ s₁
      · simp only [h, (heq x).mp h, ↓reduceIte]; exact dedupFirst_congr heq xs
      · have h2 : x ∉ s₂ := fun hm => h ((heq x).mpr hm)
        simp only [h, h2, ↓reduceIte]; congr 1
        exact dedupFirst_congr (fun a => by simp [List.mem_cons, heq a]) xs

private theorem dedupFirst_append {α : Type} [DecidableEq α] :
    ∀ (seen xs ys : List α), ∃ seen' : List α, (∀ a, a ∈ seen' ↔ a ∈ seen ∨ a ∈ xs) ∧
      dedupFirst seen (xs ++ ys) = dedupFirst seen xs ++ dedupFirst seen' ys
  | seen, [], ys => ⟨seen, fun _ => by simp, rfl⟩
  | seen, x :: xs, ys => by
      dsimp only [List.cons_append, dedupFirst]
      by_cases hx : x ∈ seen
      · obtain ⟨seen', hmem, heq⟩ := dedupFirst_append seen xs ys
        exact ⟨seen', fun a => by
          rw [hmem, List.mem_cons]
          exact ⟨fun h => h.elim Or.inl (fun ha => Or.inr (Or.inr ha)),
            fun h => h.elim Or.inl fun h2 => h2.elim (fun r => Or.inl (r ▸ hx)) Or.inr⟩,
          by simp only [hx, ↓reduceIte, heq]⟩
      · obtain ⟨seen', hmem, heq⟩ := dedupFirst_append (x :: seen) xs ys
        exact ⟨seen', fun a => by rw [hmem]; simp only [List.mem_cons]; tauto,
          by simp only [hx, ↓reduceIte, List.cons_append, heq]⟩

private theorem atlas_idxOf_getElem_of_nodup {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length), xs.idxOf (xs[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by simp [List.idxOf_cons]
  | x :: xs, hnd, i + 1, hi => by
      have hx_nin := (List.nodup_cons.mp hnd).1
      have hxs_nd := (List.nodup_cons.mp hnd).2
      have hne : x ≠ xs[i]'(Nat.lt_of_succ_lt_succ hi) := fun heq =>
        hx_nin (heq ▸ List.getElem_mem _)
      simp only [List.getElem_cons_succ, List.idxOf_cons, beq_iff_eq, hne, ↓reduceIte,
        atlas_idxOf_getElem_of_nodup xs hxs_nd i (Nat.lt_of_succ_lt_succ hi)]

private def atlasVarOrderOfList {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup)
    (hcov : ∀ v : Fin n, v ∈ xs) : VarOrder n :=
  have hlen : xs.length = n := by
    refine Nat.le_antisymm ?_ ?_
    · have h := nodup_length_le_of_subset xs (List.finRange n) hnd fun v _ => List.mem_finRange v
      rwa [List.length_finRange] at h
    · have h := nodup_length_le_of_subset (List.finRange n) xs (List.nodup_finRange n) fun v _ => hcov v
      rwa [List.length_finRange] at h
  { toFun := fun v => ⟨xs.idxOf v, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr (hcov v)) hlen⟩
    invFun := fun k => xs[k.val]'(by rw [hlen]; exact k.isLt)
    left_inv := fun v => by simp
    right_inv := fun k => Fin.ext (atlas_idxOf_getElem_of_nodup xs hnd k.val (by rw [hlen]; exact k.isLt)) }

private theorem atlas_idxOf_append_left {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (ha : a ∈ xs) : (xs ++ ys).idxOf a = xs.idxOf a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.cons_append, List.idxOf_cons]
      by_cases hxa : x = a
      · simp [hxa]
      · have ha' := (List.mem_cons.mp ha).resolve_left (fun h => hxa h.symm)
        simp [hxa, beq_iff_eq, ih ha']

private theorem atlas_idxOf_append_right {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (hna : a ∉ xs) : (xs ++ ys).idxOf a = xs.length + ys.idxOf a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, List.idxOf_cons, List.length_cons]
      have hne : x ≠ a := fun h => hna (h ▸ List.mem_cons_self)
      have hna' : a ∉ xs := fun h => hna (List.mem_cons_of_mem x h)
      simp [hne, beq_iff_eq, ih hna', Nat.add_assoc, Nat.add_comm 1]

private theorem pairwise_idxOf_append_mid {α : Type} [DecidableEq α] :
    ∀ (P M Q : List α), (P ++ M ++ Q).Nodup →
      List.Pairwise (fun a b => (P ++ M ++ Q).idxOf a < (P ++ M ++ Q).idxOf b) M
  | _, [], _, _ => List.Pairwise.nil
  | P, x :: xs, Q, hnd => by
      have hnd' : ((P ++ [x]) ++ xs ++ Q).Nodup := by simpa [List.append_assoc] using hnd
      have hm := List.nodup_append.mp (List.nodup_append.mp hnd).1
      have hhead : ∀ y ∈ xs, (P ++ x :: xs ++ Q).idxOf x < (P ++ x :: xs ++ Q).idxOf y := fun y hy => by
        have hsplit : P ++ x :: xs ++ Q = P ++ (x :: xs ++ Q) := by simp [List.append_assoc]
        have hxP : x ∉ P := fun hx => hm.2.2 x hx x List.mem_cons_self rfl
        have hyP : y ∉ P := fun hy' => hm.2.2 y hy' y (List.mem_cons_of_mem _ hy) rfl
        have hyx : x ≠ y := fun h => (List.nodup_cons.mp hm.2.1).1 (h ▸ hy)
        have hx_idx : (P ++ x :: xs ++ Q).idxOf x = P.length := by
          rw [hsplit, atlas_idxOf_append_right hxP]; simp [List.idxOf_cons]
        have hy_idx : (P ++ x :: xs ++ Q).idxOf y = P.length + 1 + (xs ++ Q).idxOf y := by
          rw [hsplit, atlas_idxOf_append_right hyP]
          simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hyx, ↓reduceIte]; omega
        omega
      exact List.pairwise_cons.mpr ⟨hhead, by
        simpa [List.append_assoc] using pairwise_idxOf_append_mid (P ++ [x]) xs Q hnd'⟩

private theorem dpsdQueryBlock {n : Nat} {F : CNF n} (m : Nat) (σ : VarOrder n)
    (S_comp : Finset (Fin n)) (hm : S_comp.card ≤ m) (limit : Nat) :
    ∀ (xs : List (Fin n)) (ρ : PartialAssign n) (nextRank : Nat),
      xs.Nodup → List.Pairwise (fun a b => (σ.toFun a).val < (σ.toFun b).val) xs →
      assignDomFinset ρ ⊆ S_comp → (∀ x ∈ xs, x ∈ S_comp ∧ x ∉ assignDomFinset ρ) →
      nextRank ≤ limit → (∀ x ∈ xs, nextRank ≤ (σ.toFun x).val ∧ (σ.toFun x).val < limit) →
      (∀ (ρ_end : PartialAssign n) (nr_end : Nat),
        assignDomFinset ρ_end = assignDomFinset ρ ∪ xs.toFinset →
        (∀ u, u ∉ xs → ρ_end u = ρ u) → nr_end ≤ limit → DPSDSpoilerWin F m σ ρ_end nr_end) →
      DPSDSpoilerWin F m σ ρ nextRank
  | [], ρ, nextRank, _, _, _, _, hnr, _, hcont => hcont ρ nextRank (by ext u; simp) (fun _ _ => rfl) hnr
  | x :: xs, ρ, nextRank, hnd, hpw, hsub, hmem, _, hbounds, hcont => by
      have hxS := (hmem x List.mem_cons_self).1; have hx_nin := (hmem x List.mem_cons_self).2
      have hlt_card : (assignDomFinset ρ).card < S_comp.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hx_nin (heq ▸ hxS)⟩)
      have hcard : assignCard ρ + 1 ≤ m := by rw [← assignDomFinset_card]; omega
      have hpw' := List.pairwise_cons.mp hpw
      have hne_xs : ∀ y ∈ xs, y ≠ x := fun y hy heq => (List.nodup_cons.mp hnd).1 (heq ▸ hy)
      have hbranch : ∀ b : Bool, DPSDSpoilerWin F m σ (assignSet ρ x b) ((σ.toFun x).val + 1) := fun b =>
        dpsdQueryBlock m σ S_comp hm limit xs (assignSet ρ x b) ((σ.toFun x).val + 1)
          (List.nodup_cons.mp hnd).2 hpw'.2
          (fun u hu => by
            rw [mem_assignDomFinset_iff] at hu; by_cases hux : u = x
            · exact hux ▸ hxS
            · rw [assignSet_ne ρ hux] at hu; exact hsub (mem_assignDomFinset_iff.mpr hu))
          (fun y hy => ⟨(hmem y (List.mem_cons_of_mem _ hy)).1, fun hdom => by
            rw [mem_assignDomFinset_iff, assignSet_ne ρ (hne_xs y hy)] at hdom
            exact (hmem y (List.mem_cons_of_mem _ hy)).2 (mem_assignDomFinset_iff.mpr hdom)⟩)
          (hbounds x List.mem_cons_self).2
          (fun y hy => ⟨hpw'.1 y hy, (hbounds y (List.mem_cons_of_mem _ hy)).2⟩)
          (fun ρ_end nr_end hdom_e hagree_e hnr_e => hcont ρ_end nr_end (Finset.ext fun u => by
            simp only [hdom_e, Finset.mem_union, List.mem_toFinset, List.mem_cons, mem_assignDomFinset_iff]
            by_cases hux : u = x
            · subst hux; try simp [assignSet_self]
            · simp [assignSet_ne ρ hux, hux])
            (fun u hun => (hagree_e u fun h => hun (List.mem_cons_of_mem _ h)).trans
              (assignSet_ne ρ (fun h => hun (by rw [h]; exact List.mem_cons_self)) b))
            hnr_e)
      exact DPSDSpoilerWin.win_query x (fun _ _ h => h) hcard (hbounds x List.mem_cons_self).1
        (hbranch false) (hbranch true)

private theorem lineTree_adj_step_child {G : TseitinGraph} {bag : List (Fin G.numE)}
    {cs : List (BagTree G.numE)}
    (hcov : EdgeInteriorCov (lineHypergraph G) (.node bag cs))
    (hri : ∀ e, (BagTree.node bag cs).LocalRI e)
    {c₀ : BagTree G.numE} (hc0 : c₀ ∈ cs) {f₁ f₂ : Fin G.numE}
    (hadj : HyperAdj (lineHypergraph G) f₁ f₂) (hf1_nbag : f₁ ∉ bag)
    (hc0f1 : c₀.hasVert f₁ = true) : c₀.hasVert f₂ = true := by
  obtain ⟨_, p, hp1, hp2⟩ := hadj
  have hpf1 : (BagTree.node bag cs).hasVert f₁ = true := by
    rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨c₀, hc0, hc0f1⟩
  have hecov := hcov p f₁ hp1 hpf1 hf1_nbag
  rw [BagTree.coversHyperedge_node (lineHypergraph G) p bag cs, Bool.or_eq_true] at hecov
  rcases hecov with hbag | hch
  · rw [List.all_eq_true] at hbag
    exact absurd ((memBool_fin_iff_at f₁ bag).mp (hbag f₁ (mem_canonSubset.mpr hp1))) hf1_nbag
  · obtain ⟨c', hc', hc'p⟩ := List.any_eq_true.mp hch
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc0
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
    by_cases hij : i = j
    · subst hij
      exact BagTree.hasVert_of_coversHyperedge (lineHypergraph G) p _ hc'p f₂ hp2
    · exact absurd ((hri f₁).join hi hj hij hc0f1
        (BagTree.hasVert_of_coversHyperedge (lineHypergraph G) p _ hc'p f₁ hp1)) hf1_nbag

private theorem lineTree_comp_contained_in_child {G : TseitinGraph} {bag : List (Fin G.numE)}
    {cs : List (BagTree G.numE)}
    (hcov : EdgeInteriorCov (lineHypergraph G) (.node bag cs))
    (hri : ∀ e, (BagTree.node bag cs).LocalRI e)
    {c₀ : BagTree G.numE} (hc0 : c₀ ∈ cs)
    {r : Fin G.numV} {e₀ : Fin G.numE}
    (he0_inc : e₀ ∈ incEdges G r) (he0_nbag : e₀ ∉ bagFinset bag)
    (hc0e0 : c₀.hasVert e₀ = true) :
    (∀ u ∈ compOf G (bagFinset bag) r, ∀ f ∈ incEdges G u, c₀.hasVert f = true) ∧
    (∀ u ∈ compOf G (bagFinset bag) r, ∀ f ∈ incEdges G u, f ∈ bagFinset bag → f ∈ bagFinset c₀.bag) := by
  have hstep_v : ∀ (w : Fin G.numV) (e_in : Fin G.numE),
      e_in ∈ incEdges G w → e_in ∉ bagFinset bag → c₀.hasVert e_in = true →
      ∀ f ∈ incEdges G w, c₀.hasVert f = true := fun w e_in hew hen hce f hfw => by
    by_cases hfe : f = e_in
    · exact hfe ▸ hce
    · have hsh : sharesEndpoint G e_in f = true := by
        have h1 := mem_incEdges_iff.mp hew
        have h2 := mem_incEdges_iff.mp hfw
        dsimp only [EdgeInc] at h1 h2; dsimp only [sharesEndpoint]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      have hadj : HyperAdj (lineHypergraph G) e_in f := (hyperAdj_line_iff G e_in f).mpr ⟨Ne.symm hfe, hsh⟩
      exact lineTree_adj_step_child hcov hri hc0 hadj (fun h => hen ((mem_bagFinset bag e_in).mpr h)) hce
  have hwalk : ∀ {a b : Fin G.numV}, WalkAvoids G (bagFinset bag) a b →
      (∃ e_in ∈ incEdges G a, e_in ∉ bagFinset bag ∧ c₀.hasVert e_in = true) →
      ∃ e_out ∈ incEdges G b, e_out ∉ bagFinset bag ∧ c₀.hasVert e_out = true := by
    intro a b hw
    induction hw with
    | nil _ => exact fun h => h
    | @step u m v e heC hpair rest ih =>
        intro ⟨e_in, hew, hen, hce⟩
        have he_u : e ∈ incEdges G u := mem_incEdges_iff.mpr (by
          rcases hpair with h | h <;> simp [EdgeInc, h])
        have he_m : e ∈ incEdges G m := mem_incEdges_iff.mpr (by
          rcases hpair with h | h <;> simp [EdgeInc, h])
        exact ih ⟨e, he_m, heC, hstep_v u e_in hew hen hce e he_u⟩
  have hbase : ∃ e_in ∈ incEdges G r, e_in ∉ bagFinset bag ∧ c₀.hasVert e_in = true :=
    ⟨e₀, he0_inc, he0_nbag, hc0e0⟩
  constructor
  · intro u hu f hf
    obtain ⟨hw⟩ := mem_compOf_iff.mp hu
    obtain ⟨e_in, hew, hen, hce⟩ := hwalk hw hbase
    exact hstep_v u e_in hew hen hce f hf
  · intro u hu f hf hfb
    obtain ⟨hw⟩ := mem_compOf_iff.mp hu
    obtain ⟨e_in, hew, hen, hce⟩ := hwalk hw hbase
    have hcf := hstep_v u e_in hew hen hce f hf
    exact (mem_bagFinset c₀.bag f).mpr ((hri f).down hc0 ((mem_bagFinset bag f).mp hfb) hcf)

private theorem dpsdSpoilerWin_lift {n m : Nat} {F : CNF n} {σ : VarOrder n}
    {ρ₁ ρ₂ : PartialAssign n} {nextRank : Nat} (hsub : SubAssign ρ₁ ρ₂)
    (hw : DPSDSpoilerWin F m σ ρ₁ nextRank) : DPSDSpoilerWin F m σ ρ₂ nextRank := by
  cases hw with
  | win_falsified hfal =>
      refine DPSDSpoilerWin.win_falsified (List.any_eq_true.mpr ?_)
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hfal
      exact ⟨c, hc_mem, (Clause.falsifiedBy_iff ρ₂ c).mpr fun lt hlt =>
        hsub lt.var (!lt.sign) ((Clause.falsifiedBy_iff ρ₁ c).mp hc_fal lt hlt)⟩
  | win_query v hsub_v hcard_v hrank_v hF hT =>
      exact DPSDSpoilerWin.win_query v (fun x b hx => hsub x b (hsub_v x b hx))
        hcard_v hrank_v hF hT

private theorem hasTreeWidth_lineHypergraph_implies_dpsdSpoilerWins (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {w : Nat} (htw : HasTreeWidth (lineHypergraph G) w) :
    DPSDSpoilerWins (tseitinCNF G charge) (w + 1) := by
  obtain ⟨td, htd⟩ := htw
  have hmax_le : ∀ b ∈ td.root.allBags, bagCard b ≤ w + 1 := fun b hb => by
    have h1 := BagTree.bagCard_le_maxBagCard td.root hb; dsimp only [TreeDecomp.width] at htd; omega
  let flatRoot : List (Fin G.numE) := td.root.allBags.flatten
  let full := dedupFirst [] flatRoot ++ (List.finRange G.numE).filter fun e => decide (e ∉ flatRoot)
  have hnd_full : full.Nodup := List.nodup_append.mpr ⟨dedupFirst_nodup [] flatRoot,
    (List.nodup_finRange _).filter _, fun a ha b hb heq =>
      of_decide_eq_true (List.mem_filter.mp hb).2 ((heq ▸ (mem_dedupFirst [] flatRoot).mp ha).1)⟩
  have hcov_full : ∀ e : Fin G.numE, e ∈ full := fun e => by
    by_cases he : e ∈ flatRoot
    · exact List.mem_append_left _ ((mem_dedupFirst [] flatRoot).mpr ⟨he, by simp⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩)
  let σ : VarOrder G.numE := atlasVarOrderOfList full hnd_full hcov_full
  have hσ_val : ∀ e : Fin G.numE, (σ.toFun e).val = full.idxOf e := fun _ => rfl
  have hmain : ∀ (sz : Nat) (t : BagTree G.numE), t.treeSize ≤ sz →
      ∀ (pref suf : List (Fin G.numE)), pref ++ t.allBags.flatten ++ suf = flatRoot →
        SepSubtree (lineHypergraph G) t → EdgeInteriorCov (lineHypergraph G) t → (∀ e, t.LocalRI e) →
        (∀ b ∈ t.allBags, bagCard b ≤ w + 1) → (∀ e, e ∈ pref → t.hasVert e = true → e ∈ t.bag) →
        ∀ (ρ : PartialAssign G.numE) (nextRank : Nat) (r : Fin G.numV),
          assignDomFinset ρ ⊆ bagFinset t.bag →
          (∀ e ∈ bagFinset t.bag, e ∈ pref → e ∈ assignDomFinset ρ) →
          (∀ e ∈ assignDomFinset ρ, e ∈ pref) →
          nextRank ≤ (dedupFirst [] pref).length →
          (∀ u ∈ compOf G (assignDomFinset ρ) r, ∀ f ∈ incEdges G u, t.hasVert f = true) →
          resParity G charge ρ (compOf G (assignDomFinset ρ) r) = true →
          DPSDSpoilerWin (tseitinCNF G charge) (w + 1) σ ρ nextRank := by
    intro sz; induction sz using Nat.strong_induction_on with
    | h sz ih_sz =>
        intro t hsz pref suf hflat hsep hcov hri hmax hpref_sep ρ nextRank r hdom_sub hpref_in hdom_pref
          hnr hcomp_cov hpar_K0
        cases t with
        | node bag cs =>
        obtain ⟨seen₁, hseen1, heq1⟩ :=
          dedupFirst_append [] pref (bag ++ ((cs.flatMap BagTree.allBags).flatten ++ suf))
        have hflat_node : (BagTree.node bag cs).allBags.flatten = bag ++ (cs.flatMap BagTree.allBags).flatten := by
          rw [BagTree.allBags_node, List.flatten_cons]
        have hflat' : pref ++ (bag ++ ((cs.flatMap BagTree.allBags).flatten ++ suf)) = flatRoot := by
          rw [← hflat, hflat_node]; simp only [List.append_assoc]
        obtain ⟨seen₂, _, heq2⟩ := dedupFirst_append seen₁ bag ((cs.flatMap BagTree.allBags).flatten ++ suf)
        let P := dedupFirst [] pref; let cur := dedupFirst seen₁ bag
        let Q := dedupFirst seen₂ ((cs.flatMap BagTree.allBags).flatten ++ suf) ++
          (List.finRange G.numE).filter fun e => decide (e ∉ flatRoot)
        have hfull_split : P ++ cur ++ Q = full := by
          dsimp only [full, P, cur, Q]; rw [← hflat', heq1, heq2]; simp only [List.append_assoc]
        have hpw_cur : List.Pairwise (fun a b => (σ.toFun a).val < (σ.toFun b).val) cur := by
          simpa only [hfull_split, hσ_val] using pairwise_idxOf_append_mid P cur Q (hfull_split ▸ hnd_full)
        have hS_le : (bagFinset bag).card ≤ w + 1 := by
          rw [← dedupVert_eq_finset]; exact hmax bag (by rw [BagTree.allBags_node]; exact List.mem_cons_self)
        have hcur_sub : ∀ x ∈ cur, x ∈ bagFinset bag ∧ x ∉ assignDomFinset ρ := fun x hx => by
          obtain ⟨hxbag, hx_nseen⟩ := (mem_dedupFirst seen₁ bag).mp hx
          exact ⟨(mem_bagFinset bag x).mpr hxbag,
            fun hxdom => hx_nseen ((hseen1 x).mpr (Or.inr (hdom_pref x hxdom)))⟩
        have hcur_bounds : ∀ x ∈ cur, nextRank ≤ (σ.toFun x).val ∧ (σ.toFun x).val < (P ++ cur).length :=
          fun x hx => by
            have hxP : x ∉ P := fun h =>
              ((mem_dedupFirst seen₁ bag).mp hx).2 ((hseen1 x).mpr (Or.inr ((mem_dedupFirst [] pref).mp h).1))
            rw [hσ_val, ← hfull_split, List.append_assoc, atlas_idxOf_append_right hxP, List.length_append]
            have hidx_cur : (cur ++ Q).idxOf x < cur.length := by
              rw [atlas_idxOf_append_left hx]; exact List.idxOf_lt_length_iff.mpr hx
            exact ⟨Nat.le_trans hnr (Nat.le_add_right _ _), Nat.add_lt_add_left hidx_cur P.length⟩
        refine dpsdQueryBlock (w + 1) σ (bagFinset bag) hS_le (P ++ cur).length cur ρ nextRank
          (dedupFirst_nodup seen₁ bag) hpw_cur hdom_sub hcur_sub (Nat.le_trans hnr (by simp [P])) hcur_bounds ?_
        intro ρ_end nr_end hdom_end hagree_end hnr_end
        have hdom_eq : assignDomFinset ρ_end = bagFinset bag := by
          ext e; rw [hdom_end, Finset.mem_union, List.mem_toFinset]
          refine ⟨fun h => h.elim (fun he => hdom_sub he)
            (fun he => (mem_bagFinset bag e).mpr ((mem_dedupFirst seen₁ bag).mp he).1),
            fun he => by
              by_cases hep : e ∈ pref
              · exact Or.inl (hpref_in e he hep)
              · exact Or.inr ((mem_dedupFirst seen₁ bag).mpr ⟨(mem_bagFinset bag e).mp he,
                  fun hs => ((hseen1 e).mp hs).elim List.not_mem_nil hep⟩)⟩
        have hpar_K0_end : resParity G charge ρ_end (compOf G (assignDomFinset ρ) r) = true := by
          have hcg : resParity G charge ρ_end (compOf G (assignDomFinset ρ) r) =
              resParity G charge ρ (compOf G (assignDomFinset ρ) r) :=
            resParity_congr_boundary G charge fun f hcross => hagree_end f fun hc => (hcur_sub f hc).2 (by
              by_contra hf_nin
              by_cases h1 : (G.endpoints f).1 ∈ compOf G (assignDomFinset ρ) r
              · exact hcross.mp h1 (mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp h1).some
                  (.step f hf_nin (Or.inl (Prod.ext rfl rfl)) (.nil _))⟩)
              · have h2 : (G.endpoints f).2 ∈ compOf G (assignDomFinset ρ) r := by_contra fun h2 => h1 (hcross.mpr h2)
                exact h1 (mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp h2).some
                  (.step f hf_nin (Or.inr (Prod.ext rfl rfl)) (.nil _))⟩))
          exact hcg.trans hpar_K0
        have hclosed_K0 : ∀ u ∈ compOf G (assignDomFinset ρ) r,
            compOf G (bagFinset bag) u ⊆ compOf G (assignDomFinset ρ) r := fun _ hu _ hz =>
          mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp hu).some
            (walkAvoids_mono hdom_sub (mem_compOf_iff.mp hz).some)⟩
        obtain ⟨r', hr'mem, hr'odd⟩ := exists_odd_compOf_subset hclosed_K0 hpar_K0_end
        by_cases hcov_r' : ∀ e ∈ incEdges G r', e ∈ bagFinset bag
        · have hsing : compOf G (bagFinset bag) r' = {r'} := Finset.ext fun z => by
            rw [mem_compOf_iff, Finset.mem_singleton]
            refine ⟨fun ⟨hw⟩ => ?_, fun h => h ▸ ⟨.nil _⟩⟩
            cases hw with
            | nil _ => rfl
            | step e he hpair _ => exact absurd (hcov_r' e (mem_incEdges_iff.mpr (by
                rcases hpair with h | h <;> simp [EdgeInc, h]))) he
          rw [hsing] at hr'odd
          exact DPSDSpoilerWin.win_falsified (falsified_clause_of_resParity_singleton hr'odd fun e he => by
            rw [← mem_assignDomFinset_iff, hdom_eq]; exact hcov_r' e he)
        · obtain ⟨e₀, he0_inc, he0_nbag⟩ : ∃ e₀ ∈ incEdges G r', e₀ ∉ bagFinset bag := by
            by_contra hn; apply hcov_r'; intro e he; by_contra hnb; exact hn ⟨e, he, hnb⟩
          have he0_in_t := hcomp_cov r' hr'mem e₀ he0_inc
          rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff_at, List.any_eq_true] at he0_in_t
          obtain ⟨c₀, hc0, hc0e0⟩ := he0_in_t.resolve_left fun h => he0_nbag ((mem_bagFinset bag e₀).mpr h)
          obtain ⟨i, hi, hceq⟩ := List.mem_iff_getElem.mp hc0
          let left := cs.take i; let right := cs.drop (i + 1)
          have hcs_split : cs = left ++ c₀ :: right := by
            calc cs = cs.take i ++ cs.drop i := (List.take_append_drop i cs).symm
              _ = left ++ c₀ :: right := by rw [List.drop_eq_getElem_cons hi, hceq]
          let pref_c := pref ++ bag ++ (left.flatMap BagTree.allBags).flatten
          let suf_c := (right.flatMap BagTree.allBags).flatten ++ suf
          have hflat_c : pref_c ++ c₀.allBags.flatten ++ suf_c = flatRoot := by
            dsimp only [pref_c, suf_c]
            have hfm : (cs.flatMap BagTree.allBags).flatten = (left.flatMap BagTree.allBags).flatten ++
                c₀.allBags.flatten ++ (right.flatMap BagTree.allBags).flatten := by
              rw [hcs_split]; simp [List.flatMap_append, List.flatten_append, List.append_assoc]
            rw [← hflat, hflat_node, hfm]; simp only [List.append_assoc]
          have hchild_prop := lineTree_comp_contained_in_child hcov hri hc0 he0_inc he0_nbag hc0e0
          have he_bag_of_pref_c : ∀ e, e ∈ pref_c → c₀.hasVert e = true → e ∈ bag := fun e he hce => by
            dsimp only [pref_c] at he
            have hpe : (BagTree.node bag cs).hasVert e = true := by
              rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨c₀, hc0, hce⟩
            rcases List.mem_append.mp he with hpb | hleft
            · exact (List.mem_append.mp hpb).elim (fun hp => hpref_sep e hp hpe) id
            · obtain ⟨b_l, hb_l, heb⟩ := List.mem_flatten.mp hleft
              obtain ⟨c_l, hcl_mem, hbl_mem⟩ := List.mem_flatMap.mp hb_l
              obtain ⟨j, hj, hcl_eq⟩ := List.mem_iff_getElem.mp hcl_mem
              have hj_lt : j < i := by have := List.length_take_le i cs; rw [List.length_take] at hj; omega
              have hcl_v : (cs[j]'(Nat.lt_trans hj_lt hi)).hasVert e = true := by
                rw [(List.getElem_take (xs := cs) (i := j)).symm.trans hcl_eq, BagTree.hasVert_iff_mem_allBags]
                exact ⟨b_l, hbl_mem, heb⟩
              exact (hri e).join (Nat.lt_trans hj_lt hi) hi (Nat.ne_of_lt hj_lt) hcl_v (by rw [hceq]; exact hce)
          let ρ' := subAssignFinset ρ_end (bagFinset bag ∩ bagFinset c₀.bag)
          have hdom_ρ' : assignDomFinset ρ' = bagFinset bag ∩ bagFinset c₀.bag :=
            assignDomFinset_subAssignFinset (by rw [hdom_eq]; exact Finset.inter_subset_left)
          have hnr_c : nr_end ≤ (dedupFirst [] pref_c).length := by
            obtain ⟨seen_mid, _, heq_pc⟩ := dedupFirst_append [] (pref ++ bag) (left.flatMap BagTree.allBags).flatten
            obtain ⟨seen_p, hsp, heq_pb⟩ := dedupFirst_append [] pref bag
            have hcur_eq : dedupFirst seen_p bag = cur := dedupFirst_congr (fun a => by rw [hsp, hseen1]) bag
            have hpref_len : (dedupFirst [] pref_c).length =
                (P ++ cur).length + (dedupFirst seen_mid (left.flatMap BagTree.allBags).flatten).length := by
              change (dedupFirst [] ((pref ++ bag) ++ (left.flatMap BagTree.allBags).flatten)).length = _
              rw [heq_pc, heq_pb, hcur_eq, List.length_append, List.length_append]
            omega
          have hK_eq : compOf G (assignDomFinset ρ') r' = compOf G (bagFinset bag) r' := Finset.ext fun z => by
            refine ⟨fun hz => ?_, fun hz => mem_compOf_iff.mpr
              ⟨walkAvoids_mono (hdom_ρ' ▸ Finset.inter_subset_left) (mem_compOf_iff.mp hz).some⟩⟩
            have hstep_stay : ∀ {a b : Fin G.numV}, WalkAvoids G (assignDomFinset ρ') a b →
                a ∈ compOf G (bagFinset bag) r' → b ∈ compOf G (bagFinset bag) r' := fun hwa => by
              induction hwa with
              | nil _ => exact id
              | @step u _ _ e he_nin hpair _ ih =>
                  intro hu_in
                  have he_inc : e ∈ incEdges G u :=
                    mem_incEdges_iff.mpr (by rcases hpair with h | h <;> simp [EdgeInc, h])
                  have he_nbag : e ∉ bagFinset bag := fun heb =>
                    he_nin (hdom_ρ' ▸ Finset.mem_inter.mpr ⟨heb, hchild_prop.2 u hu_in e he_inc heb⟩)
                  exact ih (mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp hu_in).some
                    (.step e he_nbag hpair (.nil _))⟩)
            exact hstep_stay (mem_compOf_iff.mp hz).some (mem_compOf_iff.mpr ⟨.nil _⟩)
          have hpar_ρ' : resParity G charge ρ' (compOf G (assignDomFinset ρ') r') = true := by
            rw [hK_eq]
            have hcg := resParity_congr_boundary G charge (ρ₁ := ρ') (ρ₂ := ρ_end)
              (S := compOf G (bagFinset bag) r') fun f hcross => by
                have hf_bag : f ∈ bagFinset bag := crossing_edge_mem_of_compOf fun heq => by
                  by_cases h1 : (G.endpoints f).1 ∈ compOf G (bagFinset bag) r'
                  · exact hcross.mp h1 (heq ▸ h1)
                  · exact h1 (hcross.mpr fun h2 => h1 (heq.symm ▸ h2))
                have hu_inc : ∃ u ∈ compOf G (bagFinset bag) r', f ∈ incEdges G u := by
                  by_cases h1 : (G.endpoints f).1 ∈ compOf G (bagFinset bag) r'
                  · exact ⟨_, h1, mem_incEdges_iff.mpr (Or.inl rfl)⟩
                  · exact ⟨_, by_contra fun h2 => h1 (hcross.mpr h2), mem_incEdges_iff.mpr (Or.inr rfl)⟩
                obtain ⟨u, huK, hfu⟩ := hu_inc
                dsimp only [ρ', subAssignFinset]
                simp [Finset.mem_inter.mpr ⟨hf_bag, hchild_prop.2 u huK f hfu hf_bag⟩]
            exact hcg.trans hr'odd
          exact dpsdSpoilerWin_lift (subAssignFinset_subAssign ρ_end _) (ih_sz c₀.treeSize
            (Nat.lt_of_lt_of_le (BagTree.treeSize_lt_of_mem hc0) hsz) c₀ (Nat.le_refl _) pref_c suf_c hflat_c
            (sepSubtree_child hsep hcov hri hc0) (edgeInteriorCov_child hcov hri hc0)
            (fun e => ((BagTree.localRI_node e bag cs).mp (hri e)).1 c₀ hc0)
            (fun b hb => hmax b (by
              rw [BagTree.allBags_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c₀, hc0, hb⟩)))
            (fun e he hce => (hri e).down hc0 (he_bag_of_pref_c e he hce) hce) ρ' nr_end r'
            (hdom_ρ' ▸ Finset.inter_subset_right)
            (fun e hec hep => by
              have hcv_e : c₀.hasVert e = true := by
                rw [BagTree.hasVert_iff_mem_allBags]
                exact ⟨c₀.bag, by cases c₀; rw [BagTree.allBags_node]; exact List.mem_cons_self,
                  (mem_bagFinset c₀.bag e).mp hec⟩
              exact hdom_ρ' ▸ Finset.mem_inter.mpr ⟨(mem_bagFinset bag e).mpr (he_bag_of_pref_c e hep hcv_e), hec⟩)
            (fun e he_dom => by
              rw [hdom_ρ', Finset.mem_inter] at he_dom
              exact List.mem_append_left _ (List.mem_append_right _ ((mem_bagFinset bag e).mp he_dom.1)))
            hnr_c (fun u hu f hf => hchild_prop.1 u (hK_eq ▸ hu) f hf) hpar_ρ')
  have hnumV_pos : 0 < G.numV := by
    by_contra hle
    have hnil : List.finRange G.numV = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, Nat.eq_zero_of_not_pos hle])
    dsimp only [totalCharge] at hodd; rw [hnil] at hodd; cases hodd
  let r₀ : Fin G.numV := ⟨0, hnumV_pos⟩
  have hdom0 : assignDomFinset (emptyAssign G.numE) = ∅ := by ext x; simp [emptyAssign]
  have huniv : compOf G (assignDomFinset (emptyAssign G.numE)) r₀ = Finset.univ := by
    rw [hdom0]; ext w; simp only [mem_compOf_iff, Finset.mem_univ, iff_true]
    exact ⟨walk_to_walkAvoids_empty (hconn r₀ w)⟩
  exact ⟨σ, hmain td.root.treeSize td.root (Nat.le_refl _) [] []
    (by simp only [List.nil_append, List.append_nil]; rfl)
    (sepSubtree_root td) (edgeInteriorCov_root td) td.running_intersection hmax_le (fun _ h => nomatch h)
    (emptyAssign G.numE) 0 r₀ (hdom0 ▸ Finset.empty_subset _) (fun _ _ h => nomatch h)
    (fun _ h => by rw [hdom0] at h; cases h) (Nat.zero_le _) (fun _ _ f _ => td.vert_covered f)
    (by rw [huniv, resParity_univ]; exact hodd)⟩

/-- **GTT18 Corollary 15 (`dpW = W`, `[GTT18-E4, E5]`):**
For every connected odd-charged `TseitinGraph G`:
1. Narrow refutation width equals narrow Davis–Putnam / Ordered Resolution width:
   `HasNarrowWidthRefutation (tseitinCNF G charge) w ↔ ∃ σ, HasNarrowOrderedWidth (tseitinCNF G charge) σ w`.
2. Total refutation width equals Ordered Resolution width and characterizes bounded maximum degree
   together with line-graph treewidth (`W = max(Δ, tw(L(G)))`). -/
theorem gtt18_cor15_dpWidth_eq_width (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (w : Nat) :
    (HasNarrowWidthRefutation (tseitinCNF G charge) w ↔
      ∃ σ : VarOrder G.numE, HasNarrowOrderedWidth (tseitinCNF G charge) σ w) ∧
    ((∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ w) ↔
      ∃ σ : VarOrder G.numE, ∃ p : OrderedResProof σ (tseitinCNF G charge), p.toDAGResProof.width ≤ w) ∧
    ((∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ w) ↔
      TseitinHasMaxDeg G w ∧ HasTreeWidth (lineHypergraph G) w) := by
  have hnar : HasNarrowWidthRefutation (tseitinCNF G charge) w ↔
      ∃ σ : VarOrder G.numE, HasNarrowOrderedWidth (tseitinCNF G charge) σ w := by
    constructor
    · intro hn
      have hpeb := (atserias_dalmau_width_duality (tseitinCNF G charge) w).1.mp hn
      have hedge := tseitin_pebbleGame_implies_copsWinEdgeGame G charge hconn hodd hpeb
      have hvc := (copsWinEdgeGame_iff_lineVertexGame G (w + 1)).mp hedge
      have htw : HasTreeWidth (lineHypergraph G) w :=
        (gtt18_treewidth_copsRobber_bramble_collapse (lineHypergraph G) (w + 1)
          (Nat.succ_le_succ (Nat.zero_le _))).1.mpr
          ((gtt18_treewidth_copsRobber_bramble_collapse (lineHypergraph G) (w + 1)
            (Nat.succ_le_succ (Nat.zero_le _))).2.1.mpr hvc)
      have hdpsd := hasTreeWidth_lineHypergraph_implies_dpsdSpoilerWins G charge hconn hodd htw
      exact (dpsdSpoilerWins_iff_exists_ordered (tseitinCNF G charge)).1.mp hdpsd
    · rintro ⟨σ, p, hn⟩
      exact (hasNarrowWidthRefutation_iff (tseitinCNF G charge) w).mpr ⟨p.toDAGResProof, hn⟩
  have htot1 : (∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ w) ↔
      ∃ σ : VarOrder G.numE, ∃ p : OrderedResProof σ (tseitinCNF G charge),
        p.toDAGResProof.width ≤ w := by
    constructor
    · rintro ⟨π, hw⟩
      have hdeg : TseitinHasMaxDeg G w := fun v => Nat.le_trans (tseitin_dagRes_maxDeg_le_width G charge hconn π v) hw
      have hcnf : cnfWidth (tseitinCNF G charge) ≤ w := tseitinCNF_width_le G charge w hdeg
      have hn : HasNarrowWidthRefutation (tseitinCNF G charge) w :=
        (hasNarrowWidthRefutation_iff _ _).mpr ⟨π, Nat.le_trans (narrowWidth_le_width π) hw⟩
      obtain ⟨σ, p, hnp⟩ := hnar.mp hn
      exact ⟨σ, p, Nat.le_trans (width_le_max_narrowWidth_cnfWidth p.toDAGResProof) (Nat.max_le.mpr ⟨hnp, hcnf⟩)⟩
    · rintro ⟨_, p, hw⟩
      exact ⟨p.toDAGResProof, hw⟩
  have htot2 : (∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ w) ↔
      TseitinHasMaxDeg G w ∧ HasTreeWidth (lineHypergraph G) w := by
    constructor
    · rintro ⟨π, hw⟩
      obtain ⟨hdeg, hedge⟩ := tseitin_width_le_implies_maxDeg_and_copsWinEdgeGame G charge hconn hodd π hw
      have hvc := (copsWinEdgeGame_iff_lineVertexGame G (w + 1)).mp hedge
      have htw : HasTreeWidth (lineHypergraph G) w :=
        (gtt18_treewidth_copsRobber_bramble_collapse (lineHypergraph G) (w + 1)
          (Nat.succ_le_succ (Nat.zero_le _))).1.mpr
          ((gtt18_treewidth_copsRobber_bramble_collapse (lineHypergraph G) (w + 1)
            (Nat.succ_le_succ (Nat.zero_le _))).2.1.mpr hvc)
      exact ⟨hdeg, htw⟩
    · rintro ⟨hdeg, htw⟩
      have hdpsd := hasTreeWidth_lineHypergraph_implies_dpsdSpoilerWins G charge hconn hodd htw
      have hcnf : cnfWidth (tseitinCNF G charge) ≤ w := tseitinCNF_width_le G charge w hdeg
      obtain ⟨_, p, hw⟩ := (dpsdSpoilerWins_iff_orderedWidth_of_cnfWidth_le hcnf).mp hdpsd
      exact ⟨p.toDAGResProof, hw⟩
  exact ⟨hnar, htot1, htot2⟩

/-- **GTT18 Corollary 16 (`[GTT18-E4, E5]`):**
For every connected odd-charged `TseitinGraph G` and narrow parameter `w : Nat`, all `10`
line-graph treewidth, bramble order, visible/monotone Cops-Robber, Atserias–Dalmau pebble,
narrow Resolution width, DPSD game, and narrow Ordered Resolution measures are pairwise equivalent. -/
theorem gtt18_cor16_treewidth_width_collapse (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (w : Nat) :
    let F := tseitinCNF G charge
    let L := lineHypergraph G
    (HasTreeWidth L w ↔ ¬ HasBrambleGe L (w + 2)) ∧
    (¬ HasBrambleGe L (w + 2) ↔ CopsWinVertexGame L (w + 1)) ∧
    (CopsWinVertexGame L (w + 1) ↔ CopsWinMonVertexGame L (w + 1)) ∧
    (CopsWinMonVertexGame L (w + 1) ↔ CopsWinEdgeGame G (w + 1)) ∧
    (CopsWinEdgeGame G (w + 1) ↔ CopsWinMonEdgeGame G (w + 1)) ∧
    (CopsWinMonEdgeGame G (w + 1) ↔ SpoilerWinsPebbleGame F (w + 1)) ∧
    (SpoilerWinsPebbleGame F (w + 1) ↔ HasNarrowWidthRefutation F w) ∧
    (HasNarrowWidthRefutation F w ↔ DPSDSpoilerWins F (w + 1)) ∧
    (DPSDSpoilerWins F (w + 1) ↔ ∃ σ : VarOrder G.numE, HasNarrowOrderedWidth F σ w) := by
  have hbd := gtt18_treewidth_copsRobber_bramble_collapse (lineHypergraph G) (w + 1)
    (Nat.succ_le_succ (Nat.zero_le _))
  have htw_eq : HasTreeWidth (lineHypergraph G) (w + 1 - 1) ↔ HasTreeWidth (lineHypergraph G) w := Iff.rfl
  have h4 : CopsWinMonVertexGame (lineHypergraph G) (w + 1) ↔ CopsWinEdgeGame G (w + 1) := by
    have hmon := (copsWinMonEdgeGame_iff_lineMonVertexGame G (w + 1)).symm
    have hedge := copsWinEdgeGame_iff_lineVertexGame G (w + 1)
    exact ⟨fun hmv => copsWinMonEdgeGame_implies_edgeGame (hmon.mp hmv),
      fun he => hbd.2.2.mp (hedge.mp he)⟩
  have h5 : CopsWinEdgeGame G (w + 1) ↔ CopsWinMonEdgeGame G (w + 1) :=
    (copsWinEdgeGame_iff_lineVertexGame G (w + 1)).trans
      (hbd.2.2.trans (copsWinMonEdgeGame_iff_lineMonVertexGame G (w + 1)).symm)
  have h7 : SpoilerWinsPebbleGame (tseitinCNF G charge) (w + 1) ↔
      HasNarrowWidthRefutation (tseitinCNF G charge) w :=
    (atserias_dalmau_width_duality (tseitinCNF G charge) w).1.symm
  have h6 : CopsWinMonEdgeGame G (w + 1) ↔ SpoilerWinsPebbleGame (tseitinCNF G charge) (w + 1) :=
    ⟨fun hme => (copsWinMonEdgeGame_implies_pebbleGame G charge hconn hodd hme).1,
      fun hsp => h5.mp (tseitin_pebbleGame_implies_copsWinEdgeGame G charge hconn hodd hsp)⟩
  have h9 : DPSDSpoilerWins (tseitinCNF G charge) (w + 1) ↔
      ∃ σ : VarOrder G.numE, HasNarrowOrderedWidth (tseitinCNF G charge) σ w :=
    (dpsdSpoilerWins_iff_exists_ordered (tseitinCNF G charge)).1
  have h8 : HasNarrowWidthRefutation (tseitinCNF G charge) w ↔
      DPSDSpoilerWins (tseitinCNF G charge) (w + 1) :=
    (gtt18_cor15_dpWidth_eq_width G charge hconn hodd w).1.trans h9.symm
  exact ⟨hbd.1, hbd.2.1, hbd.2.2, h4, h5, h6, h7, h8, h9⟩

/-! ## Section 3: Section 4 Measure Collapse & Repaired Sharp Bounds (`[GTT18-E2, P2-E7]`) -/

private def treeNISDSeq {n : Nat} : Finset (Fin n) → DPLLTree n → List (Finset (Fin n))
  | P, .falsified _ => [P]
  | P, .branch v l r =>
      let P' := insert v P
      P' :: (treeNISDSeq P' l ++ treeNISDSeq P' r)

private theorem treeNISDSeq_spec {n : Nat} :
    ∀ (P : Finset (Fin n)) (d : DPLLTree n),
      treeNISDSeq P d ≠ [] ∧ ∀ S ∈ treeNISDSeq P d, P ⊆ S ∧ S.card ≤ P.card + searchDTHeight d
  | P, .falsified _ =>
      ⟨List.cons_ne_nil _ _, fun _ hS => by
        rw [List.mem_singleton.mp hS]; exact ⟨Finset.Subset.refl P, by simp [searchDTHeight]⟩⟩
  | P, .branch v l r => by
      let P' := insert v P
      obtain ⟨_, hL⟩ := treeNISDSeq_spec P' l; obtain ⟨_, hR⟩ := treeNISDSeq_spec P' r
      refine ⟨List.cons_ne_nil _ _, fun S hS => ?_⟩
      dsimp only [treeNISDSeq] at hS; have hcardP' : P'.card ≤ P.card + 1 := Finset.card_insert_le v P
      rcases List.mem_cons.mp hS with rfl | hrest
      · exact ⟨Finset.subset_insert v P, Nat.le_trans hcardP' (by dsimp only [searchDTHeight]; omega)⟩
      · rcases List.mem_append.mp hrest with hl | hr
        · obtain ⟨hsub, hc⟩ := hL S hl
          exact ⟨Finset.Subset.trans (Finset.subset_insert v P) hsub,
            Nat.le_trans hc (by dsimp only [searchDTHeight]; omega)⟩
        · obtain ⟨hsub, hc⟩ := hR S hr
          exact ⟨Finset.Subset.trans (Finset.subset_insert v P) hsub,
            Nat.le_trans hc (by dsimp only [searchDTHeight]; omega)⟩

private theorem nisd_survivesFrom_take_left {n : Nat} (F : CNF n) :
    ∀ (s₁ s₂ : List (Finset (Fin n))) (S₀ : Finset (Fin n)) (ρ₀ : PartialAssign n),
      NISDDuplicatorSurvivesFrom F S₀ ρ₀ (s₁ ++ s₂) → NISDDuplicatorSurvivesFrom F S₀ ρ₀ s₁
  | [], _, _, _, _ => trivial
  | _ :: rest, s₂, _, _, ⟨ρ₁, hdom₁, hlc₁, hagr₁, hrest⟩ =>
      ⟨ρ₁, hdom₁, hlc₁, hagr₁, nisd_survivesFrom_take_left F rest s₂ _ ρ₁ hrest⟩

private theorem nisd_survivesFrom_append_nonempty {n : Nat} (F : CNF n) (P : Finset (Fin n))
    (s₁ s₂ : List (Finset (Fin n))) (hne : s₁ ≠ []) (S₀ : Finset (Fin n)) (ρ₀ : PartialAssign n)
    (hP0 : P ⊆ S₀) (hall : ∀ S ∈ s₁, P ⊆ S) (hsurv : NISDDuplicatorSurvivesFrom F S₀ ρ₀ (s₁ ++ s₂)) :
    ∃ (S_mid : Finset (Fin n)) (ρ_mid : PartialAssign n),
      P ⊆ S_mid ∧ HasExactDom ρ_mid S_mid ∧ (∀ u ∈ P, ρ_mid u = ρ₀ u) ∧
      NISDDuplicatorSurvivesFrom F S_mid ρ_mid s₂ := by
  induction s₁ generalizing S₀ ρ₀ with
  | nil => exact absurd rfl hne
  | cons S₁ rest ih =>
      obtain ⟨ρ₁, hdom₁, _, hagr₁, hrest⟩ := hsurv; have hPS1 : P ⊆ S₁ := hall S₁ List.mem_cons_self
      cases rest with
      | nil => exact ⟨S₁, ρ₁, hPS1, hdom₁, fun u hu => (hagr₁ u (hP0 hu) (hPS1 hu)).symm, hrest⟩
      | cons S₂ rest' =>
          obtain ⟨Sm, ρm, hPm, hdom_m, hagr_m, hrem⟩ :=
            ih (List.cons_ne_nil _ _) S₁ ρ₁ hPS1 (fun S hS => hall S (List.mem_cons_of_mem _ hS)) hrest
          exact ⟨Sm, ρm, hPm, hdom_m, fun u hu => (hagr_m u hu).trans (hagr₁ u (hP0 hu) (hPS1 hu)).symm, hrem⟩

private theorem nisd_blocks_treeNISDSeq {n : Nat} {F : CNF n} :
    ∀ (d : DPLLTree n) (P : Finset (Fin n)) (ρ_pin : PartialAssign n)
      (S_prev : Finset (Fin n)) (ρ_prev : PartialAssign n),
      d.isValid F ρ_pin = true → assignDomFinset ρ_pin = P → P ⊆ S_prev →
      (∀ u ∈ P, ρ_prev u = ρ_pin u) → ¬ NISDDuplicatorSurvivesFrom F S_prev ρ_prev (treeNISDSeq P d)
  | .falsified c, P, ρ_pin, S_prev, ρ_prev, hv, hdom_pin, hP_sub, hagr, hsurv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨ρ₁, _, hlc₁, hagr₁, _⟩ := hsurv
      have hfal₁ : c.falsifiedBy ρ₁ = true := (Clause.falsifiedBy_iff ρ₁ c).mpr fun lt hlt => by
        have hfl := (Clause.falsifiedBy_iff ρ_pin c).mp hv.2 lt hlt
        have hlt_P : lt.var ∈ P := by rw [← hdom_pin, mem_assignDomFinset_iff, hfl]; rfl
        rw [← hagr₁ lt.var (hP_sub hlt_P) hlt_P, hagr lt.var hlt_P, hfl]
      have hno := (locallyConsistent_iff F ρ₁).mp hlc₁ c hv.1; rw [hno] at hfal₁; cases hfal₁
  | .branch v l r, P, ρ_pin, S_prev, ρ_prev, hv, hdom_pin, hP_sub, hagr, hsurv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hvL⟩, hvR⟩ := hv; obtain ⟨ρ₁, hdom₁, _, hagr₁, hrest₁⟩ := hsurv
      have hvs : (ρ₁ v).isSome = true := (hdom₁ v).mpr (Finset.mem_insert_self v P)
      cases hrv : ρ₁ v with
      | none => rw [hrv] at hvs; cases hvs
      | some b =>
          let P' := insert v P; let ρ_pin' := assignSet ρ_pin v b
          have hdom_pin' : assignDomFinset ρ_pin' = P' := Finset.ext fun u => by
            rw [Finset.mem_insert, mem_assignDomFinset_iff]
            by_cases huv : u = v
            · subst huv; simp [ρ_pin', assignSet_self]
            · simp [ρ_pin', assignSet_ne ρ_pin huv, ← mem_assignDomFinset_iff, hdom_pin, huv]
          have hagr' : ∀ u ∈ P', ρ₁ u = ρ_pin' u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | huP
            · simp [ρ_pin', assignSet_self, hrv]
            · have huv : u ≠ v := fun h => by
                subst h; rw [← hdom_pin, mem_assignDomFinset_iff, hnone] at huP; cases huP
              dsimp only [ρ_pin']
              rw [assignSet_ne ρ_pin huv, ← hagr₁ u (hP_sub huP) (Finset.mem_insert_of_mem huP), hagr u huP]
          have hL_spec := treeNISDSeq_spec P' l
          cases b with
          | false =>
              exact nisd_blocks_treeNISDSeq l P' ρ_pin' P' ρ₁ hvL hdom_pin' (Finset.Subset.refl P')
                hagr' (nisd_survivesFrom_take_left F (treeNISDSeq P' l) (treeNISDSeq P' r) P' ρ₁ hrest₁)
          | true =>
              obtain ⟨Sm, ρm, hPm, _, hagr_m, hsurvR⟩ := nisd_survivesFrom_append_nonempty F P'
                (treeNISDSeq P' l) (treeNISDSeq P' r) hL_spec.1 P' ρ₁ (Finset.Subset.refl P')
                (fun S hS => (hL_spec.2 S hS).1) hrest₁
              exact nisd_blocks_treeNISDSeq r P' ρ_pin' Sm ρm hvR hdom_pin' hPm
                (fun u hu => (hagr_m u hu).trans (hagr' u hu)) hsurvR

/-- **GTT18 Theorem (`Vs(F) ≤ D(F)`):**
Every search decision tree `T : SearchDT F` compiles (via the non-interactive Spoiler–Duplicator
game) into a weakening-free `ResConfigProof F` of variable space at most `searchDTProofHeight T`. -/
theorem searchDT_implies_resConfig_varSpace_le {n : Nat} {F : CNF n} (T : SearchDT F) :
    ∃ π : ResConfigProof F, π.varSpace ≤ searchDTProofHeight T := by
  let seq := (∅ : Finset (Fin n)) :: treeNISDSeq ∅ T.tree
  have hspec := treeNISDSeq_spec (∅ : Finset (Fin n)) T.tree
  have hdom0 : assignDomFinset (emptyAssign n) = ∅ := by ext x; simp [emptyAssign]
  have hnisd : NISDSpoilerWins F (searchDTProofHeight T) := by
    refine ⟨seq, List.cons_ne_nil _ _, fun S hS => ?_, fun hsurv => ?_⟩
    · rcases List.mem_cons.mp hS with rfl | hrest
      · simp
      · have hc := (hspec.2 S hrest).2
        simp only [Finset.card_empty, Nat.zero_add] at hc
        exact hc
    · obtain ⟨ρ₀, _, _, hfrom⟩ := hsurv
      exact nisd_blocks_treeNISDSeq T.tree ∅ (emptyAssign n) ∅ ρ₀ T.valid hdom0
        (Finset.Subset.refl ∅) (fun _ h => (nomatch h)) hfrom
  exact (resConfig_varSpace_iff_nisdSpoilerWins F).mpr hnisd

private theorem clauseSatByPA_of_clauseSet_eq {n : Nat} {ρ : PartialAssign n}
    {c₁ c₂ : Clause n} (heq : clauseSet c₁ = clauseSet c₂) (hs : clauseSatByPA ρ c₁ = true) :
    clauseSatByPA ρ c₂ = true := by
  obtain ⟨lt, hlt, hv⟩ := (clauseSatByPA_eq_true_iff ρ c₁).mp hs
  have hlt2 : lt ∈ c₂ := by
    have hm : lt ∈ clauseSet c₁ := List.mem_toFinset.mpr hlt
    rw [heq] at hm; exact List.mem_toFinset.mp hm
  exact (clauseSatByPA_eq_true_iff ρ c₂).mpr ⟨lt, hlt2, hv⟩

private theorem shrinkSatisfying {n : Nat} (ρ : PartialAssign n) :
    ∀ cs : List (Clause n), (∀ c ∈ cs, clauseSatByPA ρ c = true) →
      ∃ S : Finset (Fin n), S.card ≤ cfgResClauseSpace cs ∧
        ∀ c ∈ cs, clauseSatByPA (subAssignFinset ρ S) c = true
  | [], _ => ⟨∅, by simp [cfgResClauseSpace], fun _ h => nomatch h⟩
  | c :: cs, hsat => by
      classical
      obtain ⟨S₀, hcard₀, hsat₀⟩ := shrinkSatisfying ρ cs fun d hd => hsat d (List.mem_cons_of_mem _ hd)
      by_cases hmem : clauseSet c ∈ (cs.map clauseSet).toFinset
      · refine ⟨S₀, ?_, fun d hd => (List.mem_cons.mp hd).elim (fun r => r ▸ by
            obtain ⟨c', hc', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
            exact clauseSatByPA_of_clauseSet_eq heq (hsat₀ c' hc')) (hsat₀ d)⟩
        dsimp only [cfgResClauseSpace] at hcard₀ ⊢
        rw [List.map_cons, List.toFinset_cons, Finset.insert_eq_of_mem hmem]; exact hcard₀
      · obtain ⟨lt, hlt_c, hlt_v⟩ := (clauseSatByPA_eq_true_iff ρ c).mp (hsat c List.mem_cons_self)
        let S := insert lt.var S₀
        refine ⟨S, ?_, fun d hd => (List.mem_cons.mp hd).elim
          (fun r => r ▸ (clauseSatByPA_eq_true_iff (subAssignFinset ρ S) c).mpr
            ⟨lt, hlt_c, by simp only [subAssignFinset, S, Finset.mem_insert_self, ↓reduceIte, hlt_v]⟩)
          fun hd' => by
            obtain ⟨lt', hlt', hv'⟩ := (clauseSatByPA_eq_true_iff _ d).mp (hsat₀ d hd')
            have hS' : lt'.var ∈ S₀ := by
              by_contra hnin; simp only [subAssignFinset, hnin, ↓reduceIte] at hv'; cases hv'
            have hv'_orig : ρ lt'.var = some lt'.sign := by
              simpa only [subAssignFinset, hS', ↓reduceIte] using hv'
            exact (clauseSatByPA_eq_true_iff _ d).mpr ⟨lt', hlt', by
              simp only [subAssignFinset, S, Finset.mem_insert_of_mem hS', ↓reduceIte, hv'_orig]⟩⟩
        dsimp only [cfgResClauseSpace] at hcard₀ ⊢
        rw [List.map_cons, List.toFinset_cons, Finset.card_insert_of_notMem hmem]
        exact Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hcard₀)

private theorem extendVarsWithForth {n m : Nat} {F : CNF n} (H : KConsistencyFamily F m) :
    ∀ (ls : List (Lit n)) (ρ : PartialAssign n), H.mem ρ → assignCard ρ + ls.length ≤ m →
      ∃ ρ' : PartialAssign n, H.mem ρ' ∧ SubAssign ρ ρ' ∧ ∀ lt ∈ ls, (ρ' lt.var).isSome = true
  | [], ρ, hρ, _ => ⟨ρ, hρ, fun _ _ h => h, fun _ h => nomatch h⟩
  | l :: ls, ρ, hρ, hcard => by
      cases hrl : ρ l.var with
      | some b =>
          obtain ⟨ρ', hρ', hsub', hall'⟩ := extendVarsWithForth H ls ρ hρ (by simp at hcard; omega)
          exact ⟨ρ', hρ', hsub', fun lt hlt => (List.mem_cons.mp hlt).elim
            (fun r => by subst r; rw [hsub' lt.var b hrl]; rfl) (hall' lt)⟩
      | none =>
          obtain ⟨b, hb⟩ := H.forth l.var hρ (by simp at hcard; omega)
          have hcard' : assignCard (assignSet ρ l.var b) + ls.length ≤ m := by
            have := assignCard_assignSet_le ρ l.var b; simp at hcard; omega
          obtain ⟨ρ', hρ', hsub', hall'⟩ := extendVarsWithForth H ls (assignSet ρ l.var b) hb hcard'
          exact ⟨ρ', hρ', fun v bv hv => hsub' v bv (subAssign_assignSet_of_none hrl b v bv hv),
            fun lt hlt => (List.mem_cons.mp hlt).elim
              (fun r => by subst r; rw [hsub' lt.var b (assignSet_self ρ lt.var b)]; rfl) (hall' lt)⟩

private theorem assignCard_subAssignFinset_le {n : Nat} (ρ : PartialAssign n) (S : Finset (Fin n)) :
    assignCard (subAssignFinset ρ S) ≤ S.card := by
  rw [← assignDomFinset_card]
  exact Finset.card_le_card fun v hv => by
    rw [mem_assignDomFinset_iff] at hv
    by_contra hvs
    simp only [subAssignFinset, hvs, ↓reduceIte] at hv
    cases hv

/-- **GTT18 Section 4 Bound (`W ≤ Cs + Δ - 1`):**
For any `F : CNF n` with `w₀ := cnfWidth F` and any weakening-free simultaneous-erasure
`ABSRWResProof F` `b`, `F` admits a narrow width-`≤ b.clauseSpace + w₀ - 1` refutation and a
`DAGResProof F` of standard width at most `b.clauseSpace + w₀ - 1`. The same holds for every
`ResConfigProof F`. -/
theorem absrwRes_clauseSpace_implies_width_le {n : Nat} {F : CNF n} (b : ABSRWResProof F) :
    HasNarrowWidthRefutation F (b.clauseSpace + cnfWidth F - 1) ∧
    ∃ δ : DAGResProof F, δ.width ≤ b.clauseSpace + cnfWidth F - 1 := by
  have h1_cs : 1 ≤ b.clauseSpace := by
    have hm_end := absrwResRun_mem_trace [] b.steps
    have hmem_s : (∅ : Finset (Lit n)) ∈ ((absrwResRun [] b.steps).map clauseSet).toFinset := by
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨[], b.derives_nil, rfl⟩
    have hcs_pos : 1 ≤ cfgResClauseSpace (absrwResRun [] b.steps) :=
      Finset.card_pos.mpr ⟨_, hmem_s⟩
    have hle : cfgResClauseSpace (absrwResRun [] b.steps) ≤ b.clauseSpace := by
      dsimp only [ABSRWResProof.clauseSpace, absrwTraceClauseSpace]
      exact mem_le_foldl_max_dp cfgResClauseSpace hm_end 0
    omega
  let k := b.clauseSpace + cnfWidth F - 1
  have hk_eq : k + 1 = b.clauseSpace + cnfWidth F := by omega
  have hemp : IsEmpty (KConsistencyFamily F (k + 1)) := ⟨fun H => by
    have hsim : ∀ (ss : List (ABSRWResStep n)) (cfg : List (Clause n)),
        absrwResValid F cfg ss →
        (∀ m ∈ absrwResTrace cfg ss, cfgResClauseSpace m ≤ b.clauseSpace) →
        (∃ ρ : PartialAssign n, H.mem ρ ∧ assignCard ρ ≤ cfgResClauseSpace cfg ∧
          ∀ c ∈ cfg, clauseSatByPA ρ c = true) →
        ∃ ρ_f : PartialAssign n, ∀ c ∈ absrwResRun cfg ss, clauseSatByPA ρ_f c = true := by
      let shrinkStep : ∀ {ρ₀ : PartialAssign n} {cs : List (Clause n)},
          H.mem ρ₀ → (∀ d ∈ cs, clauseSatByPA ρ₀ d = true) →
          ∃ ρ' : PartialAssign n,
            H.mem ρ' ∧ assignCard ρ' ≤ cfgResClauseSpace cs ∧ ∀ d ∈ cs, clauseSatByPA ρ' d = true :=
        fun hρ₀ hsat₀ =>
          let ⟨S', hScard, hSsat⟩ := shrinkSatisfying _ _ hsat₀
          ⟨subAssignFinset _ S', H.downward_closed hρ₀ (subAssignFinset_subAssign _ S'),
            Nat.le_trans (assignCard_subAssignFinset_le _ S') hScard, hSsat⟩
      intro ss; induction ss with
      | nil => intro _ _ _ ⟨ρ, _, _, hsat⟩; exact ⟨ρ, hsat⟩
      | cons s ss ih =>
          intro cfg hv htr ⟨ρ, hρ, hcard_ρ, hsat⟩
          rcases hv with ⟨hs, hss⟩
          have htr_next : ∀ m ∈ absrwResTrace (s.next cfg) ss, cfgResClauseSpace m ≤ b.clauseSpace :=
            fun m hm => htr m (List.mem_cons_of_mem _ hm)
          have hnext_le : cfgResClauseSpace (s.next cfg) ≤ b.clauseSpace :=
            htr_next (s.next cfg) (by cases ss <;> exact List.mem_cons_self)
          have hkeep_sat : ∀ (keep : List Nat) (hkl : ∀ j ∈ keep, j < cfg.length)
              (d : Clause n) (hd : d ∈ keep.map fun j => cfg.getD j []),
              clauseSatByPA ρ d = true := fun keep hkl d hd => by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
            rw [bbGetD_eq_getElem cfg (hkl j hj) []]; exact hsat _ (List.getElem_mem _)
          have hstep : ∃ ρ' : PartialAssign n,
              H.mem ρ' ∧ assignCard ρ' ≤ cfgResClauseSpace (s.next cfg) ∧
              ∀ c ∈ s.next cfg, clauseSatByPA ρ' c = true := by
            cases s with
            | download c keep =>
                rcases hs with ⟨hc, _, hkl⟩
                let kept := keep.map fun j => cfg.getD j []
                have hkept_sat := hkeep_sat keep hkl
                by_cases hdup : clauseSet c ∈ (kept.map clauseSet).toFinset
                · exact shrinkStep hρ fun d hd => (List.mem_append.mp hd).elim (hkept_sat d) fun h2 => by
                    rw [List.mem_singleton.mp h2]
                    obtain ⟨d', hd', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hdup)
                    exact clauseSatByPA_of_clauseSet_eq heq (hkept_sat d' hd')
                · have hkept_card : cfgResClauseSpace kept + 1 ≤ b.clauseSpace := by
                    have hkept_eq : ((kept ++ [c]).map clauseSet).toFinset =
                        insert (clauseSet c) (kept.map clauseSet).toFinset := Finset.ext fun s => by
                      simp only [List.mem_toFinset, List.mem_map, List.mem_append, List.mem_singleton,
                        Finset.mem_insert]
                      exact ⟨by rintro ⟨d, hd | rfl, rfl⟩; exacts [Or.inr ⟨d, hd, rfl⟩, Or.inl rfl],
                        by rintro (rfl | ⟨d, hd, rfl⟩); exacts [⟨c, Or.inr rfl, rfl⟩, ⟨d, Or.inl hd, rfl⟩]⟩
                    dsimp only [cfgResClauseSpace, ABSRWResStep.next] at hnext_le ⊢
                    change ((kept ++ [c]).map clauseSet).toFinset.card ≤ b.clauseSpace at hnext_le
                    rw [hkept_eq, Finset.card_insert_of_notMem hdup] at hnext_le; exact hnext_le
                  obtain ⟨S_k, hSk_card, hSk_sat⟩ := shrinkSatisfying ρ kept hkept_sat
                  let ρ_k := subAssignFinset ρ S_k
                  have hρk : H.mem ρ_k := H.downward_closed hρ (subAssignFinset_subAssign ρ S_k)
                  have hcard_k : assignCard ρ_k ≤ b.clauseSpace - 1 := by
                    have hle_S : assignCard ρ_k ≤ S_k.card := assignCard_subAssignFinset_le ρ S_k
                    omega
                  obtain ⟨ρ_ext, hρ_ext, hsub_ext, hcov_ext⟩ := extendVarsWithForth H (dedupLits c) ρ_k hρk
                    (by have hdl : (dedupLits c).length ≤ cnfWidth F := clauseWidth_le_cnfWidth hc
                        rw [hk_eq]; omega)
                  have hc_sat : clauseSatByPA ρ_ext c = true := by
                    have hnf := (locallyConsistent_iff F ρ_ext).mp (H.locally_consistent hρ_ext) c hc
                    by_contra hns
                    have hfa : c.falsifiedBy ρ_ext = true := (Clause.falsifiedBy_iff ρ_ext c).mpr fun lt hlt => by
                      have hs_lt := hcov_ext lt (mem_dedupLits.mpr hlt)
                      cases hrv : ρ_ext lt.var with
                      | none => rw [hrv] at hs_lt; cases hs_lt
                      | some bv =>
                          by_cases heqv : bv = lt.sign
                          · exact absurd ((clauseSatByPA_eq_true_iff ρ_ext c).mpr ⟨lt, hlt, heqv ▸ hrv⟩) hns
                          · exact congrArg some (by revert heqv; cases bv <;> cases lt.sign <;> decide)
                    rw [hfa] at hnf; cases hnf
                  exact shrinkStep hρ_ext fun d hd => (List.mem_append.mp hd).elim
                    (fun h1 => by
                      obtain ⟨lt, hlt, hv⟩ := (clauseSatByPA_eq_true_iff ρ_k d).mp (hSk_sat d h1)
                      exact (clauseSatByPA_eq_true_iff ρ_ext d).mpr ⟨lt, hlt, hsub_ext lt.var lt.sign hv⟩)
                    fun h2 => (List.mem_singleton.mp h2) ▸ hc_sat
            | resolve v iL iR keep =>
                rcases hs with ⟨hL, hR, _, _, _, hkl⟩
                let cL := cfg.getD iL []; let cR := cfg.getD iR []
                obtain ⟨ltL, hltL, hvL⟩ := (clauseSatByPA_eq_true_iff ρ cL).mp
                  (by dsimp only [cL]; rw [bbGetD_eq_getElem cfg hL []]; exact hsat _ (List.getElem_mem hL))
                obtain ⟨ltR, hltR, hvR⟩ := (clauseSatByPA_eq_true_iff ρ cR).mp
                  (by dsimp only [cR]; rw [bbGetD_eq_getElem cfg hR []]; exact hsat _ (List.getElem_mem hR))
                have hres_sat : clauseSatByPA ρ (ResolutionBlackboardSpaceCore.exactResolvent cL cR v) = true := by
                  by_cases h1 : ltL = ⟨v, true⟩
                  · have hneR : ltR ≠ ⟨v, false⟩ := fun h2 => by
                      have hv1 : ρ v = some true := by simpa [h1] using hvL
                      have hv2 : ρ v = some false := by simpa [h2] using hvR
                      have : (some true : Option Bool) = some false := hv1.symm.trans hv2
                      cases this
                    exact (clauseSatByPA_eq_true_iff ρ _).mpr
                      ⟨ltR, (ResolutionBlackboardSpaceCore.mem_exactResolvent cL cR v ltR).mpr
                        (Or.inr ⟨hltR, hneR⟩), hvR⟩
                  · exact (clauseSatByPA_eq_true_iff ρ _).mpr
                      ⟨ltL, (ResolutionBlackboardSpaceCore.mem_exactResolvent cL cR v ltL).mpr
                        (Or.inl ⟨hltL, h1⟩), hvL⟩
                exact shrinkStep hρ fun d hd => (List.mem_append.mp hd).elim (hkeep_sat keep hkl d)
                  fun h2 => (List.mem_singleton.mp h2) ▸ hres_sat
            | weaken i c keep =>
                rcases hs with ⟨hi, hsub_c, _, hkl⟩
                obtain ⟨lt, hlt, hv⟩ := (clauseSatByPA_eq_true_iff ρ _).mp (hsat _ (List.getElem_mem hi))
                have hc_sat : clauseSatByPA ρ c = true :=
                  (clauseSatByPA_eq_true_iff ρ c).mpr ⟨lt, hsub_c lt hlt, hv⟩
                exact shrinkStep hρ fun d hd => (List.mem_append.mp hd).elim (hkeep_sat keep hkl d)
                  fun h2 => (List.mem_singleton.mp h2) ▸ hc_sat
            | erase keep => exact shrinkStep hρ (hkeep_sat keep hs.2)
          exact ih (s.next cfg) hss htr_next hstep
    obtain ⟨ρ_f, hsat_f⟩ := hsim b.steps [] b.valid
      (fun m hm => mem_le_foldl_max_dp cfgResClauseSpace hm 0)
      ⟨emptyAssign n, H.emptyAssign_mem, by simp, fun _ h => (nomatch h)⟩
    have hnil := hsat_f [] b.derives_nil
    simp [clauseSatByPA] at hnil⟩
  have hnar : HasNarrowWidthRefutation F k := (atserias_dalmau_width_duality F k).2.1.mpr hemp
  have hcnf : cnfWidth F ≤ k := by omega
  exact ⟨hnar, (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hcnf).mp hnar⟩

private theorem lemma21_balanced_edge_cut (G : TseitinGraph)
    (td : TreeDecomp (lineHypergraph G)) (R : Finset (Fin G.numV)) (hR : 2 ≤ R.card) :
    ∃ b ∈ td.root.allBags, ∀ r : Fin G.numV, (compOf G (bagFinset b) r ∩ R).card ≤ R.card / 2 := by
  by_contra hno; push Not at hno
  have hwalk_sub : ∀ {K : Finset (Fin G.numV)} {C₁ C₂ : Finset (Fin G.numE)},
      (∀ u ∈ K, ∀ f ∈ incEdges G u, f ∈ C₁ → f ∈ C₂) → (∀ a ∈ K, compOf G C₁ a ⊆ K) →
      ∀ r₀ : Fin G.numV, (r₀ ∈ K → compOf G C₂ r₀ ⊆ K) ∧ (r₀ ∉ K → Disjoint (compOf G C₂ r₀) K) :=
    fun {K} {C₁} {C₂} hc_in hsub_K r₀ => by
      have hstep : ∀ {a b : Fin G.numV}, WalkAvoids G C₂ a b → (a ∈ K ↔ b ∈ K) := fun hw => by
        induction hw with
        | nil _ => exact Iff.rfl
        | @step u m _ e he2 hpair _ ih =>
            have he_u : e ∈ incEdges G u := mem_incEdges_iff.mpr (by rcases hpair with h | h <;> simp [EdgeInc, h])
            have he_m : e ∈ incEdges G m := mem_incEdges_iff.mpr (by rcases hpair with h | h <;> simp [EdgeInc, h])
            exact Iff.trans ⟨fun hu => hsub_K u hu (mem_compOf_iff.mpr ⟨.step e (fun h1 => he2 (hc_in u hu e he_u h1))
              hpair (.nil _)⟩), fun hm => hsub_K m hm (mem_compOf_iff.mpr ⟨.step e (fun h1 =>
                he2 (hc_in m hm e he_m h1)) hpair.symm (.nil _)⟩)⟩ ih
      exact ⟨fun hr0 _ hz => (hstep (mem_compOf_iff.mp hz).some).mp hr0, fun hr0 =>
        Finset.disjoint_left.mpr fun _ hz1 hz2 => hr0 ((hstep (mem_compOf_iff.mp hz1).some).mpr hz2)⟩
  have haux : ∀ (sz : Nat) (t : BagTree G.numE), t.treeSize ≤ sz →
      ∀ (K_prev : Finset (Fin G.numV)) (C_prev : Finset (Fin G.numE)),
        EdgeInteriorCov (lineHypergraph G) t → (∀ e, t.LocalRI e) →
        (∀ u ∈ K_prev, ∀ f ∈ incEdges G u, f ∈ C_prev → f ∈ bagFinset t.bag) →
        (∀ a ∈ K_prev, compOf G C_prev a ⊆ K_prev) →
        (∀ u ∈ K_prev, ∀ f ∈ incEdges G u, t.hasVert f = true) → R.card / 2 < (K_prev ∩ R).card →
        (∀ b ∈ t.allBags, ∃ r, R.card / 2 < (compOf G (bagFinset b) r ∩ R).card) → False := by
    intro sz; induction sz using Nat.strong_induction_on with
    | h sz ih_sz =>
        intro t hsz K_prev C_prev hcov hri hc_in hsub_K hcov_vert hheavy hbad
        cases t with
        | node bag cs =>
            obtain ⟨r_h, hr_h_heavy⟩ := hbad bag (by rw [BagTree.allBags_node]; exact List.mem_cons_self)
            have hr_h_in : r_h ∈ K_prev := by
              by_contra hnin
              have hdisjR : Disjoint (compOf G (bagFinset bag) r_h ∩ R) (K_prev ∩ R) :=
                Finset.disjoint_left.mpr fun _ h1 h2 =>
                  Finset.disjoint_left.mp ((hwalk_sub hc_in hsub_K r_h).2 hnin)
                    (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
              have hle_R : (compOf G (bagFinset bag) r_h ∩ R).card + (K_prev ∩ R).card ≤ R.card := by
                rw [← Finset.card_union_of_disjoint hdisjR]
                exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
              omega
            let K := compOf G (bagFinset bag) r_h
            have hdiv_pos : 1 ≤ R.card / 2 := by omega
            have hK_R_card : 2 ≤ (K ∩ R).card := by dsimp only [K]; omega
            obtain ⟨u_other, hu_other, hu_ne⟩ : ∃ u ∈ K, u ≠ r_h := by
              by_contra hnone
              have hsub_sing : K ∩ R ⊆ {r_h} := fun z hz => by
                rw [Finset.mem_singleton]; by_contra hne; exact hnone ⟨z, (Finset.mem_inter.mp hz).1, hne⟩
              have hle1 := Finset.card_le_card hsub_sing; rw [Finset.card_singleton] at hle1; omega
            have he0_exists : ∃ e₀ ∈ incEdges G r_h, e₀ ∉ bagFinset bag := by
              cases hw : (mem_compOf_iff.mp hu_other).some with
              | nil _ => exact absurd rfl hu_ne
              | @step _ _ _ e he_nin hpair _ =>
                  exact ⟨e, mem_incEdges_iff.mpr (by rcases hpair with h | h <;> simp [EdgeInc, h]), he_nin⟩
            obtain ⟨e₀, he0_inc, he0_nbag⟩ := he0_exists
            have he0_t := hcov_vert r_h hr_h_in e₀ he0_inc
            rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff_at, List.any_eq_true] at he0_t
            obtain ⟨c₀, hc0, hc0e0⟩ := he0_t.resolve_left fun h => he0_nbag ((mem_bagFinset bag e₀).mpr h)
            have hchild_prop := lineTree_comp_contained_in_child hcov hri hc0 he0_inc he0_nbag hc0e0
            exact ih_sz c₀.treeSize (Nat.lt_of_lt_of_le (BagTree.treeSize_lt_of_mem hc0) hsz) c₀ (Nat.le_refl _)
              K (bagFinset bag) (edgeInteriorCov_child hcov hri hc0)
              (fun e => ((BagTree.localRI_node e bag cs).mp (hri e)).1 c₀ hc0) hchild_prop.2
              (fun a ha z hz => mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp ha).some
                (mem_compOf_iff.mp hz).some⟩) hchild_prop.1 hr_h_heavy
              (fun b hb => hbad b (by
                rw [BagTree.allBags_node]
                exact List.mem_cons_of_mem bag (List.mem_flatMap.mpr ⟨c₀, hc0, hb⟩)))
  exact haux td.root.treeSize td.root (Nat.le_refl _) Finset.univ ∅
    (edgeInteriorCov_root td) td.running_intersection
    (fun _ _ _ _ h => (Finset.notMem_empty _ h).elim) (fun _ _ _ _ => Finset.mem_univ _)
    (fun _ _ f _ => td.vert_covered f) (by rw [Finset.univ_inter]; omega) hno

private theorem lazyAux_insert_list (G : TseitinGraph) :
    ∀ (xs : List (Fin G.numE)) (C : Finset (Fin G.numE)) (r : Fin G.numV) (rem : Nat),
      (∀ r' ∈ compOf G C r, CopsWinLazyEdgeGameAux G (C ∪ xs.toFinset) r' rem) →
      CopsWinLazyEdgeGameAux G C r (xs.length + rem)
  | [], C, r, rem, hk => by
      simp only [List.length_nil, Nat.zero_add, List.toFinset_nil, Finset.union_empty] at hk ⊢
      exact hk r (mem_compOf_iff.mpr ⟨.nil _⟩)
  | x :: xs, C, r, rem, hk => by
      dsimp only [List.length_cons]
      rw [Nat.succ_add]
      refine .step x fun r₁ hr1 => lazyAux_insert_list G xs (insert x C) r₁ rem fun r₂ hr2 => ?_
      have heq_set : insert x C ∪ xs.toFinset = C ∪ (x :: xs).toFinset := by
        ext e; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
      rw [heq_set]
      have hw12 : WalkAvoids G C r₁ r₂ :=
        walkAvoids_mono (Finset.subset_insert x C) (mem_compOf_iff.mp hr2).some
      exact hk r₂ (mem_compOf_iff.mpr ⟨walkAvoids_trans hr1.some hw12⟩)

private theorem compOf_card_ge_two_of_uncovered_edge (G : TseitinGraph)
    (C : Finset (Fin G.numE)) (r : Fin G.numV) {e : Fin G.numE}
    (he : e ∈ incEdges G r) (heC : e ∉ C) : 2 ≤ (compOf G C r).card := by
  have hinc := mem_incEdges_iff.mp he
  have hw_other : ∃ w : Fin G.numV, w ≠ r ∧ w ∈ compOf G C r := by
    rcases hinc with h1 | h2
    · refine ⟨(G.endpoints e).2, fun heq => G.no_self_loop e (h1.trans heq.symm),
        mem_compOf_iff.mpr ⟨.step e heC (Or.inl (Prod.ext h1 rfl)) (.nil _)⟩⟩
    · refine ⟨(G.endpoints e).1, fun heq => G.no_self_loop e (heq.trans h2.symm),
        mem_compOf_iff.mpr ⟨.step e heC (Or.inr (Prod.ext rfl h2)) (.nil _)⟩⟩
  obtain ⟨w, hne, hw⟩ := hw_other
  have hsub2 : ({r, w} : Finset (Fin G.numV)) ⊆ compOf G C r := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hzw
    · exact mem_compOf_iff.mpr ⟨.nil _⟩
    · rw [Finset.mem_singleton.mp hzw]; exact hw
  exact Nat.le_trans (by rw [Finset.card_pair hne.symm]) (Finset.card_le_card hsub2)

/-- **Repaired GTT18 Theorem 22 (`D ≤ (W + 1) · ⌈log₂ |V|⌉`, `[GTT18-E2]`):**
For any connected odd-charged `TseitinGraph G` (`1 ≤ G.numV`) admitting a `DAGResProof` of
width `W`, `tseitinCNF G charge` admits both a Search Decision Tree (`SearchDT`) and an
`OrderedResProof` of depth at most `(W + 1) * Nat.clog 2 G.numV`. -/
theorem gtt18_thm22_depth_le (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {W : Nat} (hπ : ∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ W) :
    HasSearchDTHeight (tseitinCNF G charge) ((W + 1) * Nat.clog 2 G.numV) ∧
    ∃ (σ : VarOrder G.numE) (p : OrderedResProof σ (tseitinCNF G charge)),
      dagResDepth p.toDAGResProof ≤ (W + 1) * Nat.clog 2 G.numV := by
  obtain ⟨td, htd⟩ := ((gtt18_cor15_dpWidth_eq_width G charge hconn hodd W).2.2.mp hπ).2
  have hmax_le : ∀ b ∈ td.root.allBags, bagCard b ≤ W + 1 := fun b hb => by
    have := BagTree.bagCard_le_maxBagCard td.root hb; dsimp only [TreeDecomp.width] at htd; omega
  have hgame_aux : ∀ (m : Nat) (C : Finset (Fin G.numE)) (r : Fin G.numV),
      (compOf G C r).card ≤ 2 ^ m → CopsWinLazyEdgeGameAux G C r ((W + 1) * m) := fun m => by
    induction m with
    | zero =>
        intro C r hcard; refine .caught ((W + 1) * 0) fun e he => ?_
        by_contra heC; have := compOf_card_ge_two_of_uncovered_edge G C r he heC; simp at hcard; omega
    | succ m ih =>
        intro C r hcard
        by_cases hsing : (compOf G C r).card ≤ 1
        · exact copsWinLazyEdgeGameAux_mono (Nat.zero_le _) (.caught 0 fun e he => by
            by_contra heC; have := compOf_card_ge_two_of_uncovered_edge G C r he heC; omega)
        · obtain ⟨b, hb_mem, hb_bal⟩ := lemma21_balanced_edge_cut G td (compOf G C r) (by omega)
          let xs := dedupLits b; have hxs_len : xs.length ≤ W + 1 := hmax_le b hb_mem
          have hxs_fin : xs.toFinset = bagFinset b := Finset.ext fun e => by simp [xs, bagFinset, mem_dedupLits]
          have hrec : ∀ r' ∈ compOf G C r, CopsWinLazyEdgeGameAux G (C ∪ xs.toFinset) r' ((W + 1) * m) :=
            fun r' hr' => ih (C ∪ xs.toFinset) r' (by
              have hsub_inter : compOf G (C ∪ xs.toFinset) r' ⊆ compOf G (bagFinset b) r' ∩ compOf G C r :=
                fun z hz => have hw := (mem_compOf_iff.mp hz).some; Finset.mem_inter.mpr
                  ⟨mem_compOf_iff.mpr ⟨walkAvoids_mono (hxs_fin ▸ Finset.subset_union_right) hw⟩,
                    mem_compOf_iff.mpr ⟨walkAvoids_trans (mem_compOf_iff.mp hr').some
                      (walkAvoids_mono Finset.subset_union_left hw)⟩⟩
              have := Nat.le_trans (Finset.card_le_card hsub_inter) (hb_bal r'); rw [Nat.pow_succ] at hcard; omega)
          have hbd_mul : xs.length + (W + 1) * m ≤ (W + 1) * (m + 1) :=
            calc xs.length + (W + 1) * m ≤ (W + 1) + (W + 1) * m := Nat.add_le_add_right hxs_len _
              _ = (W + 1) * (m + 1) := by rw [Nat.mul_succ, Nat.add_comm]
          exact copsWinLazyEdgeGameAux_mono hbd_mul
            (lazyAux_insert_list G xs C r ((W + 1) * m) hrec)
  have hlazy : CopsWinLazyEdgeGame G ((W + 1) * Nat.clog 2 G.numV) := fun _ => hgame_aux _ _ _
    (Nat.le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide : 1 < 2) G.numV))
  exact ⟨(lazyEdgeGame_iff_searchDTHeight G charge hconn hodd _).mp hlazy,
    lazyEdgeGame_implies_orderedRes_depth_le G charge hconn hodd hlazy⟩

/-- Canonical triangle graph `K_3` (`3` vertices, `3` edges, `2`-regular). -/
def k3Graph : TseitinGraph where
  numV := 3
  numE := 3
  endpoints
    | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
    | ⟨1, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
    | ⟨2, _⟩ => (⟨2, by decide⟩, ⟨0, by decide⟩)
  no_self_loop e := by fin_cases e <;> decide

/-- Odd vertex charge on `K_3` (`true` at all three vertices). -/
def k3OddCharge : Fin 3 → Bool := fun _ => true

/-- **`[GTT18-E2]` Explicit `K_3` Refutation of `D ≤ W · ⌊log₂ |V|⌋`:**
On odd-charged `K_3` (`|V| = 3`, `W = 2`), general width is `2` (`2 · ⌊log₂ 3⌋ = 2`), whereas
`SearchDT` depth is strictly `3 > 2` (`¬ HasSearchDTHeight ... 2`, `HasSearchDTHeight ... 3`),
satisfying `3 ≤ (W + 1) · ⌈log₂ 3⌉ = 6`. -/
theorem k3_depth_refutes_log2_floor :
    IsConnected k3Graph ∧
    totalCharge k3Graph k3OddCharge = true ∧
    (∃ π : DAGResProof (tseitinCNF k3Graph k3OddCharge), π.width ≤ 2) ∧
    ¬ HasSearchDTHeight (tseitinCNF k3Graph k3OddCharge) 2 ∧
    HasSearchDTHeight (tseitinCNF k3Graph k3OddCharge) 3 ∧
    2 * Nat.log2 k3Graph.numV < 3 ∧
    3 ≤ (2 + 1) * Nat.clog 2 k3Graph.numV := by
  have hconn : IsConnected k3Graph := fun u v => by
    fin_cases u <;> fin_cases v <;> first
      | exact .nil _
      | exact .step ⟨0, by decide⟩ (Or.inl rfl) (.nil _)
      | exact .step ⟨0, by decide⟩ (Or.inr rfl) (.nil _)
      | exact .step ⟨1, by decide⟩ (Or.inl rfl) (.nil _)
      | exact .step ⟨1, by decide⟩ (Or.inr rfl) (.nil _)
      | exact .step ⟨2, by decide⟩ (Or.inl rfl) (.nil _)
      | exact .step ⟨2, by decide⟩ (Or.inr rfl) (.nil _)
  have hodd : totalCharge k3Graph k3OddCharge = true := by decide
  have hdeg : TseitinHasMaxDeg k3Graph 2 := fun v => by fin_cases v <;> decide
  let td3 : TreeDecomp (lineHypergraph k3Graph) :=
    { root := .node [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] []
      vert_covered := fun e => by fin_cases e <;> decide
      edge_covered := fun p => by
        rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true]
        left; intro e _; fin_cases e <;> decide
      running_intersection := fun e => by
        rw [BagTree.localRI_node]
        exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩ }
  have hw2 : ∃ π : DAGResProof (tseitinCNF k3Graph k3OddCharge), π.width ≤ 2 :=
    (gtt18_cor15_dpWidth_eq_width k3Graph k3OddCharge hconn hodd 2).2.2.mpr ⟨hdeg, ⟨td3, by decide⟩⟩
  have hno_d2 : ¬ HasSearchDTHeight (tseitinCNF k3Graph k3OddCharge) 2 := fun hdt => by
    have hk3_avoid : ∀ (e₁ v : Fin 3), Nonempty (WalkAvoids k3Graph (insert e₁ ∅) ⟨0, by decide⟩ v) := by
      intro e₁ v; fin_cases e₁ <;> fin_cases v <;> first
        | exact ⟨.nil _⟩ | exact ⟨.step ⟨0, by decide⟩ (by decide) (Or.inl rfl) (.nil _)⟩
        | exact ⟨.step ⟨2, by decide⟩ (by decide) (Or.inr rfl) (.nil _)⟩
        | exact ⟨.step ⟨2, by decide⟩ (by decide) (Or.inr rfl) (.step ⟨1, by decide⟩ (by decide) (Or.inr rfl) (.nil _))⟩
        | exact ⟨.step ⟨0, by decide⟩ (by decide) (Or.inl rfl) (.step ⟨1, by decide⟩ (by decide) (Or.inl rfl) (.nil _))⟩
    cases (lazyEdgeGame_iff_searchDTHeight k3Graph k3OddCharge hconn hodd 2).mpr hdt ⟨0, by decide⟩ with
    | caught _ hcov => exact Finset.notMem_empty _ (hcov ⟨0, by decide⟩ (mem_incEdges_iff.mpr (Or.inl rfl)))
    | @step _ _ _ e₁ hnext1 =>
        cases hnext1 ⟨0, by decide⟩ ⟨.nil _⟩ with
        | caught _ hcov =>
            have hex : ∃ e : Fin 3, e ∈ incEdges k3Graph ⟨0, by decide⟩ ∧ e ≠ e₁ := by
              fin_cases e₁ <;> first
                | exact ⟨⟨2, by decide⟩, mem_incEdges_iff.mpr (Or.inr rfl), Fin.ne_of_val_ne (by decide)⟩
                | exact ⟨⟨0, by decide⟩, mem_incEdges_iff.mpr (Or.inl rfl), Fin.ne_of_val_ne (by decide)⟩
            obtain ⟨e, he, hne⟩ := hex; exact hne (Finset.mem_singleton.mp (hcov e he))
        | @step _ _ _ e₂ hnext2 =>
            have hex2 : ∃ v₂ e : Fin 3, e ∈ incEdges k3Graph v₂ ∧ e ≠ e₁ ∧ e ≠ e₂ := by
              fin_cases e₁ <;> fin_cases e₂ <;> first
                | exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, mem_incEdges_iff.mpr (Or.inl rfl),
                    Fin.ne_of_val_ne (by decide), Fin.ne_of_val_ne (by decide)⟩
                | exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩, mem_incEdges_iff.mpr (Or.inl rfl),
                    Fin.ne_of_val_ne (by decide), Fin.ne_of_val_ne (by decide)⟩
                | exact ⟨⟨2, by decide⟩, ⟨2, by decide⟩, mem_incEdges_iff.mpr (Or.inl rfl),
                    Fin.ne_of_val_ne (by decide), Fin.ne_of_val_ne (by decide)⟩
            obtain ⟨v₂, e, he, hne1, hne2⟩ := hex2
            cases hnext2 v₂ (hk3_avoid e₁ v₂) with
            | caught _ hcov =>
                exact (Finset.mem_insert.mp (hcov e he)).elim (hne2 ·) (fun hm => hne1 (Finset.mem_singleton.mp hm))
  have hd3 : HasSearchDTHeight (tseitinCNF k3Graph k3OddCharge) 3 :=
    (lazyEdgeGame_iff_searchDTHeight k3Graph k3OddCharge hconn hodd 3).mp fun _ =>
      .step ⟨0, by decide⟩ fun _ _ => .step ⟨1, by decide⟩ fun _ _ => .step ⟨2, by decide⟩ fun _ _ =>
        .caught 0 fun e _ => by fin_cases e <;> simp [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨hconn, hodd, hw2, hno_d2, hd3, by decide, by decide⟩

private theorem treeResDepth_eq_treeResHeight {n : Nat} :
    ∀ t : TreeResTree n, treeResDepth t = treeResHeight t
  | .leaf _ => rfl
  | .resolve _ _ l r => by
      simp only [treeResDepth, treeResHeight, treeResDepth_eq_treeResHeight l,
        treeResDepth_eq_treeResHeight r]

/-- **GTT18 Corollaries 23–24 (`[GTT18-P2-E7]`):**
1. Every `SearchDT F` of height `≤ D` compiles into an `ABSRWResProof F` with `clauseSpace ≤ D + 1`
   and a weakening-free `ResConfigProof F` with `clauseSpace ≤ D + 2`.
2. For every connected odd-charged `TseitinGraph G` with max degree `Δ`, every `ABSRWResProof` or
   `ResConfigProof` of clause space `Cs` yields width `≤ Cs + Δ - 1`, `SearchDT` depth
   `≤ (Cs + Δ) * Nat.clog 2 G.numV`, and variable space `≤ (Cs + Δ) * Nat.clog 2 G.numV`. -/
theorem gtt18_cor23_cor24_space_bounds :
    (∀ {n D : Nat} {F : CNF n}, HasSearchDTHeight F D →
      (∃ b : ABSRWResProof F, b.clauseSpace ≤ D + 1) ∧
      (∃ rc : ResConfigProof F, rc.clauseSpace ≤ D + 2) ∧
      (∃ rc : ResConfigProof F, rc.varSpace ≤ D)) ∧
    (∀ (G : TseitinGraph) (charge : Fin G.numV → Bool), IsConnected G →
      totalCharge G charge = true → ∀ {Δ : Nat}, TseitinHasMaxDeg G Δ →
      ∀ b : ABSRWResProof (tseitinCNF G charge),
        (∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ b.clauseSpace + Δ - 1) ∧
        HasSearchDTHeight (tseitinCNF G charge) ((b.clauseSpace + Δ) * Nat.clog 2 G.numV) ∧
        (∃ rc : ResConfigProof (tseitinCNF G charge),
          rc.varSpace ≤ (b.clauseSpace + Δ) * Nat.clog 2 G.numV)) := by
  refine ⟨fun {n D F} hdt => ?_, fun G charge hconn hodd {Δ} hdeg b => ?_⟩
  · obtain ⟨T, hT⟩ := hdt
    obtain ⟨b, _, hbd, _⟩ := treeRes_absrwSpace_le_strahler T.toTreeRes
    have hdp : treeResDepth T.toTreeRes.tree ≤ D := by
      rw [treeResDepth_eq_treeResHeight]; exact Nat.le_trans (searchDTToTreeRes_height_le T) hT
    obtain ⟨rc, hrc⟩ := absrwRes_to_resConfig b; obtain ⟨rc_vs, hvs⟩ := searchDT_implies_resConfig_varSpace_le T
    exact ⟨⟨b, Nat.le_trans hbd (Nat.add_le_add_right hdp 1)⟩,
      ⟨rc, Nat.le_trans hrc (Nat.add_le_add_right (Nat.le_trans hbd (Nat.add_le_add_right hdp 1)) 1)⟩,
      ⟨rc_vs, Nat.le_trans hvs hT⟩⟩
  · have hcnf : cnfWidth (tseitinCNF G charge) ≤ Δ := tseitinCNF_width_le G charge Δ hdeg
    have hwid : ∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ b.clauseSpace + Δ - 1 :=
      let ⟨π, hw⟩ := (absrwRes_clauseSpace_implies_width_le b).2; ⟨π, Nat.le_trans hw (by omega)⟩
    have h1cs : 1 ≤ b.clauseSpace := by
      have hm_end := absrwResRun_mem_trace [] b.steps
      have hcs_pos : 1 ≤ cfgResClauseSpace (absrwResRun [] b.steps) := Finset.card_pos.mpr ⟨_, by
        rw [List.mem_toFinset, List.mem_map]; exact ⟨[], b.derives_nil, rfl⟩⟩
      have hle : cfgResClauseSpace (absrwResRun [] b.steps) ≤ b.clauseSpace :=
        mem_le_foldl_max_dp cfgResClauseSpace hm_end 0
      omega
    have hmul : (b.clauseSpace + Δ - 1 + 1) * Nat.clog 2 G.numV ≤ (b.clauseSpace + Δ) * Nat.clog 2 G.numV := by
      apply Nat.mul_le_mul_right; omega
    obtain ⟨T, hT⟩ := (gtt18_thm22_depth_le G charge hconn hodd hwid).1
    obtain ⟨rc, hrc⟩ := searchDT_implies_resConfig_varSpace_le T
    exact ⟨hwid, ⟨T, Nat.le_trans hT hmul⟩, ⟨rc, Nat.le_trans hrc (Nat.le_trans hT hmul)⟩⟩

private theorem resConfigValid_first_nil_clauseSpace {n : Nat} {F : CNF n} (hnil : [] ∉ F) :
    ∀ (cfg : List (Clause n)) (ss : List (ResConfigStep n)),
      resConfigValid F cfg ss = true → [] ∉ cfg → [] ∈ resConfigRun cfg ss → 3 ≤ resConfigTraceClauseSpace cfg ss
  | cfg, [], _, hncfg, hrun => absurd hrun hncfg
  | cfg, s :: ss, hv, hncfg, hrun => by
      simp only [resConfigValid, Bool.and_eq_true] at hv; obtain ⟨hs, hss⟩ := hv
      by_cases hmem : [] ∈ s.next cfg
      · have hthree : 3 ≤ cfgResClauseSpace (s.next cfg) := by
          cases s with
          | download c =>
              exfalso; dsimp only [ResConfigStep.next] at hmem
              rcases List.mem_append.mp hmem with h1 | h2
              · exact hncfg h1
              · rw [← List.mem_singleton.mp h2] at hs; exact hnil (of_decide_eq_true hs)
          | erase keep =>
              exfalso; dsimp only [ResConfigStep.next] at hmem
              obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hmem
              simp only [ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
              rw [bbGetD_eq_getElem cfg (hs.2 j hj) []] at hjeq; exact hncfg (hjeq ▸ List.getElem_mem _)
          | resolve v iL iR =>
              dsimp only [ResConfigStep.isValid] at hs
              cases hL : cfg[iL]? with
              | none => rw [hL] at hs; cases hs
              | some cL =>
                  cases hR : cfg[iR]? with
                  | none => rw [hL, hR] at hs; cases hs
                  | some cR =>
                      rw [hL, hR] at hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                      have hne_nilL : clauseSet cL ≠ ∅ := fun h => by
                        have : (⟨v, true⟩ : Lit n) ∈ clauseSet cL := List.mem_toFinset.mpr hs.1
                        rw [h] at this; exact Finset.notMem_empty _ this
                      have hne_nilR : clauseSet cR ≠ ∅ := fun h => by
                        have : (⟨v, false⟩ : Lit n) ∈ clauseSet cR := List.mem_toFinset.mpr hs.2
                        rw [h] at this; exact Finset.notMem_empty _ this
                      have hcL_eq : cfg.getD iL [] = cL := by rw [List.getD_eq_getElem?_getD, hL]; rfl
                      have hcR_eq : cfg.getD iR [] = cR := by rw [List.getD_eq_getElem?_getD, hR]; rfl
                      dsimp only [ResConfigStep.next] at hmem
                      have hres_nil : ResolutionBlackboardSpaceCore.exactResolvent cL cR v = [] := by
                        rcases List.mem_append.mp hmem with h1 | h2
                        · exact absurd h1 hncfg
                        · have h2' := (List.mem_singleton.mp h2).symm
                          rw [hcL_eq, hcR_eq] at h2'; exact h2'
                      have hne_LR : clauseSet cL ≠ clauseSet cR := fun heq => by
                        have hmR : (⟨v, false⟩ : Lit n) ∈ cL := by
                          have hmem : (⟨v, false⟩ : Lit n) ∈ clauseSet cR := List.mem_toFinset.mpr hs.2
                          rw [← heq] at hmem; dsimp only [clauseSet] at hmem
                          exact List.mem_toFinset.mp hmem
                        have hm_res := (ResolutionBlackboardSpaceCore.mem_exactResolvent cL cR v _).mpr
                          (Or.inl ⟨hmR, fun h => by cases h⟩)
                        rw [hres_nil] at hm_res; cases hm_res
                      let S3 : Finset (Finset (Lit n)) := {∅, clauseSet cL, clauseSet cR}
                      have hS3_sub : S3 ⊆ ((ResConfigStep.resolve v iL iR).next cfg |>.map clauseSet).toFinset :=
                        fun x hx => by
                          rw [List.mem_toFinset, List.mem_map]; dsimp only [ResConfigStep.next]
                          rcases Finset.mem_insert.mp hx with rfl | hx2
                          · exact ⟨[], List.mem_append_right _ (by
                              rw [hcL_eq, hcR_eq, hres_nil]; exact List.mem_singleton_self _), rfl⟩
                          · exact (Finset.mem_insert.mp hx2).elim
                              (fun r => r ▸ ⟨cL, List.mem_append_left _ (List.mem_of_getElem? hL), rfl⟩)
                              (fun hx3 => (Finset.mem_singleton.mp hx3) ▸
                                ⟨cR, List.mem_append_left _ (List.mem_of_getElem? hR), rfl⟩)
                      have hS3_card : S3.card = 3 := by
                        dsimp only [S3]; rw [Finset.card_insert_of_notMem, Finset.card_pair hne_LR]
                        simp [hne_nilL.symm, hne_nilR.symm]
                      exact Nat.le_trans (by rw [hS3_card]) (Finset.card_le_card hS3_sub)
        exact Nat.le_trans hthree (mem_le_foldl_max_dp cfgResClauseSpace
          (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self)) 0)
      · exact Nat.le_trans (resConfigValid_first_nil_clauseSpace hnil (s.next cfg) ss hss hmem hrun)
          (resConfigTraceClauseSpace_le _ _ _ fun m hm =>
            mem_le_foldl_max_dp cfgResClauseSpace (List.mem_cons_of_mem _ hm) 0)

/-- **`[GTT18-P2-E7]` Sharpness of `ResConfigProof.clauseSpace ≤ D + 2` on `K_2`:**
On odd-charged `K_2`, `SearchDT` depth is `D = 1`, while EVERY weakening-free `ResConfigProof`
requires `clauseSpace ≥ 3` (`= D + 2`) and attains `3` constructively (`D + 1 = 2 < 3`). -/
theorem k2_resConfig_clauseSpace_eq_depth_add_two :
    HasSearchDTHeight (tseitinCNF k2Graph k2OddCharge) 1 ∧
    (∀ π : ResConfigProof (tseitinCNF k2Graph k2OddCharge), 3 ≤ π.clauseSpace) ∧
    (∃ π : ResConfigProof (tseitinCNF k2Graph k2OddCharge), π.clauseSpace = 3) := by
  have hconn : IsConnected k2Graph := fun u v => by
    fin_cases u <;> fin_cases v
    · exact .nil _
    · exact .step ⟨0, by decide⟩ (Or.inl rfl) (.nil _)
    · exact .step ⟨0, by decide⟩ (Or.inr rfl) (.nil _)
    · exact .nil _
  have hodd : totalCharge k2Graph k2OddCharge = true := by decide
  have hd1 : HasSearchDTHeight (tseitinCNF k2Graph k2OddCharge) 1 := by
    refine (lazyEdgeGame_iff_searchDTHeight k2Graph k2OddCharge hconn hodd 1).mp fun _ => ?_
    refine .step ⟨0, by decide⟩ fun r' _ => .caught 0 fun e _ => ?_
    have he : e = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp e.isLt)
    subst he; exact Finset.mem_singleton_self _
  have hnil : [] ∉ tseitinCNF k2Graph k2OddCharge := by decide
  have hlb : ∀ π : ResConfigProof (tseitinCNF k2Graph k2OddCharge), 3 ≤ π.clauseSpace := fun π =>
    resConfigValid_first_nil_clauseSpace hnil [] π.steps π.valid (fun h => nomatch h) π.derives_nil
  obtain ⟨rc, hrc⟩ := (gtt18_cor23_cor24_space_bounds.1 hd1).2.1
  have hrc_lb := hlb rc
  exact ⟨hd1, hlb, ⟨rc, Nat.le_antisymm hrc hrc_lb⟩⟩

/-! ## Section 4: `L(K_4)` Witness, Expander Bridge, Clocked `Type 0` Builders, & 4-Barrier Capstone -/

/-- Canonical complete graph `K_4` (`4` vertices, `6` edges, `3`-regular). -/
def k4TseitinGraph : TseitinGraph where
  numV := 4
  numE := 6
  endpoints
    | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
    | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
    | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
    | ⟨3, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
    | ⟨4, _⟩ => (⟨1, by decide⟩, ⟨3, by decide⟩)
    | ⟨5, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩)
  no_self_loop e := by fin_cases e <;> decide

/-- Odd vertex charge on `K_4` (`true` at vertex `0`, `false` elsewhere). -/
def k4OddCharge : Fin 4 → Bool := fun v => decide (v.val = 0)

/-- Octahedron order-`5` bramble in `L(K_4)`: spokes `{0}, {1}, {2}` and triangle pairs `{3, 4}, {3, 5}, {4, 5}`. -/
def k4OctahedronBramble : Finset (Finset (Fin 6)) :=
  {({0}), ({1}), ({2}), ({3, 4}), ({3, 5}), ({4, 5})}

private theorem k4_pair_conn {a b : Fin 6} (hne : a ≠ b)
    (hsh : sharesEndpoint k4TseitinGraph a b = true) : IsConnectedSet (lineHypergraph k4TseitinGraph) {a, b} := by
  have hadj := (hyperAdj_line_iff k4TseitinGraph a b).mpr ⟨hne, hsh⟩
  refine ⟨⟨a, Finset.mem_insert_self a {b}⟩, fun u hu v hv => ?_⟩
  have hnin : ∀ z ∈ ({a, b} : Finset (Fin 6)), z ∉ (Finset.univ : Finset (Fin 6)) \ {a, b} :=
    fun z hz hm => (Finset.mem_sdiff.mp hm).2 hz
  have ha_mem : a ∈ ({a, b} : Finset (Fin 6)) := Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({a, b} : Finset (Fin 6)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  rcases Finset.mem_insert.mp hu with hua | hu2 <;> rcases Finset.mem_insert.mp hv with hva | hv2
  · rw [hua, hva]; exact ⟨.nil _ (hnin a ha_mem)⟩
  · rw [hua, Finset.mem_singleton.mp hv2]
    exact ⟨.step _ (hnin a ha_mem) hadj (.nil _ (hnin b hb_mem))⟩
  · rw [Finset.mem_singleton.mp hu2, hva]
    exact ⟨.step _ (hnin b hb_mem) (hyperAdj_symm hadj) (.nil _ (hnin a ha_mem))⟩
  · rw [Finset.mem_singleton.mp hu2, Finset.mem_singleton.mp hv2]
    exact ⟨.nil _ (hnin b hb_mem)⟩

private theorem k4_sing_conn (a : Fin 6) : IsConnectedSet (lineHypergraph k4TseitinGraph) {a} := by
  refine ⟨⟨a, Finset.mem_singleton_self a⟩, fun u hu v hv => ?_⟩
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
  exact ⟨WalkAvoidsV.nil _ fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self a)⟩

private def k4TouchBool (S₁ S₂ : Finset (Fin 6)) : Bool :=
  (List.finRange 6).any fun a =>
    decide (a ∈ S₁) && (List.finRange 6).any fun b =>
      decide (b ∈ S₂) && (decide (a = b) || (decide (a ≠ b) && sharesEndpoint k4TseitinGraph a b))

private theorem k4_hyperTouch_of_bool {S₁ S₂ : Finset (Fin 6)} (ht : k4TouchBool S₁ S₂ = true) :
    HyperTouch (lineHypergraph k4TseitinGraph) S₁ S₂ := by
  simp only [k4TouchBool, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_finRange, true_and] at ht
  obtain ⟨a, ha1, b, hb2, rfl | ⟨hne, hsh⟩⟩ := ht
  · exact Or.inl ⟨a, ha1, hb2⟩
  · obtain ⟨_, p, hp1, hp2⟩ := (hyperAdj_line_iff k4TseitinGraph a b).mpr ⟨hne, hsh⟩
    exact Or.inr ⟨p, a, b, ha1, hb2, hp1, hp2⟩

private theorem walk_symm {G : TseitinGraph} {u v : Fin G.numV} (hw : Walk G u v) : Walk G v u := by
  induction hw with
  | nil x => exact .nil x
  | step e he _ ih => exact walk_trans ih (.step e he.symm (.nil _))

/-- **Explicit `L(K_4)` Octahedron Bramble Witness (`[GTT18-0BB]`):**
On connected odd-charged `K_4` (`Δ = 3`), `L(K_4)` has `k4OctahedronBramble` of order `5`
(`HasBrambleGe ... 5 ∧ ¬ HasBrambleGe ... 6`), `tw(L(K_4)) = 4` (`HasTreeWidth ... 4 ∧ ¬ HasTreeWidth ... 3`),
`vc = 5`, and Tseitin width `4`. -/
theorem k4_octahedron_bramble_witness :
    IsConnected k4TseitinGraph ∧
    totalCharge k4TseitinGraph k4OddCharge = true ∧
    TseitinHasMaxDeg k4TseitinGraph 3 ∧
    IsBramble (lineHypergraph k4TseitinGraph) k4OctahedronBramble ∧
    HasBrambleGe (lineHypergraph k4TseitinGraph) 5 ∧
    ¬ HasBrambleGe (lineHypergraph k4TseitinGraph) 6 ∧
    HasTreeWidth (lineHypergraph k4TseitinGraph) 4 ∧
    ¬ HasTreeWidth (lineHypergraph k4TseitinGraph) 3 ∧
    CopsWinVertexGame (lineHypergraph k4TseitinGraph) 5 ∧
    ¬ CopsWinVertexGame (lineHypergraph k4TseitinGraph) 4 ∧
    (∃ π : DAGResProof (tseitinCNF k4TseitinGraph k4OddCharge), π.width ≤ 4) ∧
    ¬ HasNarrowWidthRefutation (tseitinCNF k4TseitinGraph k4OddCharge) 3 := by
  have hconn : IsConnected k4TseitinGraph := fun u v => by
    have h0 : ∀ x : Fin k4TseitinGraph.numV, Walk k4TseitinGraph ⟨0, by decide⟩ x := fun x => by
      fin_cases x
      · exact .nil _
      · exact .step ⟨0, by decide⟩ (Or.inl rfl) (.nil _)
      · exact .step ⟨1, by decide⟩ (Or.inl rfl) (.nil _)
      · exact .step ⟨2, by decide⟩ (Or.inl rfl) (.nil _)
    exact walk_trans (walk_symm (h0 u)) (h0 v)
  have hodd : totalCharge k4TseitinGraph k4OddCharge = true := by decide
  have hdeg : TseitinHasMaxDeg k4TseitinGraph 3 := fun v => by fin_cases v <;> decide
  let k4List : List (Finset (Fin 6)) := [{0}, {1}, {2}, {3, 4}, {3, 5}, {4, 5}]
  have hlist_eq : ∀ S : Finset (Fin 6), S ∈ k4OctahedronBramble ↔ S ∈ k4List := fun S => by
    simp [k4OctahedronBramble, k4List]
  have htouch_all : k4List.all (fun S₁ => k4List.all fun S₂ => k4TouchBool S₁ S₂) = true := by decide
  have hB : IsBramble (lineHypergraph k4TseitinGraph) k4OctahedronBramble := by
    refine ⟨fun S hS => ?_, fun S₁ h1 S₂ h2 => ?_⟩
    · have hSm : (S : Finset (Fin 6)) ∈ k4List := (hlist_eq S).mp hS
      change IsConnectedSet (lineHypergraph k4TseitinGraph) (S : Finset (Fin 6))
      rcases List.mem_cons.mp hSm with rfl | hSm; · exact k4_sing_conn 0
      rcases List.mem_cons.mp hSm with rfl | hSm; · exact k4_sing_conn 1
      rcases List.mem_cons.mp hSm with rfl | hSm; · exact k4_sing_conn 2
      rcases List.mem_cons.mp hSm with rfl | hSm; · exact k4_pair_conn (by decide) (by decide)
      rcases List.mem_cons.mp hSm with rfl | hSm; · exact k4_pair_conn (by decide) (by decide)
      rw [List.mem_singleton.mp hSm]; exact k4_pair_conn (by decide) (by decide)
    · exact k4_hyperTouch_of_bool ((List.all_eq_true.mp (List.all_eq_true.mp htouch_all S₁
        ((hlist_eq S₁).mp h1))) S₂ ((hlist_eq S₂).mp h2))
  have hbr5 : HasBrambleGe (lineHypergraph k4TseitinGraph) 5 := by
    refine ⟨k4OctahedronBramble, hB, fun X hhit => ?_⟩
    change BrambleHits k4OctahedronBramble (X : Finset (Fin 6)) at hhit; let X6 : Finset (Fin 6) := X
    have hsing : ∀ a : Fin 6, ({a} : Finset (Fin 6)) ∈ k4OctahedronBramble → a ∈ X6 := fun a hm => by
      obtain ⟨u, hu⟩ := hhit {a} hm
      rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1] at hu; exact (Finset.mem_inter.mp hu).2
    have hpair : ∀ a b : Fin 6, ({a, b} : Finset (Fin 6)) ∈ k4OctahedronBramble → a ∈ X6 ∨ b ∈ X6 :=
      fun a b hm => by
        obtain ⟨u, hu⟩ := hhit {a, b} hm; obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
        exact (Finset.mem_insert.mp hu1).elim (fun r => Or.inl (r ▸ hu2))
          fun hu1' => Or.inr (Finset.mem_singleton.mp hu1' ▸ hu2)
    have hsub5 : ∀ p q : Fin 6, 2 < p.val → 2 < q.val → p ∈ X6 → q ∈ X6 → p ≠ q → 5 ≤ X6.card :=
      fun p q hp3 hq3 hp hq hne => by
        have hS5_sub : ({0, 1, 2, p, q} : Finset (Fin 6)) ⊆ X6 := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz; · exact hsing 0 (by simp [k4OctahedronBramble])
          rcases Finset.mem_insert.mp hz with rfl | hz; · exact hsing 1 (by simp [k4OctahedronBramble])
          rcases Finset.mem_insert.mp hz with rfl | hz; · exact hsing 2 (by simp [k4OctahedronBramble])
          rcases Finset.mem_insert.mp hz with rfl | hz; · exact hp
          exact (Finset.mem_singleton.mp hz) ▸ hq
        have h5card : ({0, 1, 2, p, q} : Finset (Fin 6)).card = 5 := by fin_cases p <;> fin_cases q <;> simp_all
        exact h5card ▸ Finset.card_le_card hS5_sub
    have h34 := hpair 3 4 (by simp [k4OctahedronBramble])
    have h35 := hpair 3 5 (by simp [k4OctahedronBramble])
    have h45 := hpair 4 5 (by simp [k4OctahedronBramble])
    rcases h34 with h3 | h4
    · exact h45.elim (fun h4 => hsub5 3 4 (by decide) (by decide) h3 h4 (by decide))
        (fun h5 => hsub5 3 5 (by decide) (by decide) h3 h5 (by decide))
    · exact h35.elim (fun h3 => hsub5 3 4 (by decide) (by decide) h3 h4 (by decide))
        (fun h5 => hsub5 4 5 (by decide) (by decide) h4 h5 (by decide))
  let child : BagTree 6 := .node ([1, 2, 3, 4, 5] : List (Fin 6)) []
  let root4 : BagTree 6 := .node ([0, 1, 2, 3, 4] : List (Fin 6)) [child]
  let td4 : TreeDecomp (lineHypergraph k4TseitinGraph) :=
    { root := root4
      vert_covered := fun e => by fin_cases e <;> decide
      edge_covered := by decide
      running_intersection := fun e => by
        have hri6 : ∀ e6 : Fin 6, BagTree.LocalRI e6 root4 := fun e6 => by
          dsimp only [root4]
          rw [BagTree.localRI_node]
          refine ⟨fun c hc => ?_, fun c hc h1 h2 => ?_, fun i j hi hj => by
            rw [List.length_singleton] at hi hj; omega⟩
          · rw [List.mem_singleton.mp hc, BagTree.localRI_node]
            exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
          · rw [List.mem_singleton.mp hc] at h2 ⊢
            revert h1 h2; fin_cases e6 <;> decide
        exact hri6 e }
  have htw4 : HasTreeWidth (lineHypergraph k4TseitinGraph) 4 := ⟨td4, by decide⟩
  obtain ⟨h4_tw_br, h4_br_vc, _⟩ := gtt18_cor16_treewidth_width_collapse k4TseitinGraph k4OddCharge hconn hodd 4
  obtain ⟨h3_tw_br, h3_br_vc, h3_vc_mvc, h3_mvc_ec, h3_ec_mec, h3_mec_sp, h3_sp_nar, _⟩ :=
    gtt18_cor16_treewidth_width_collapse k4TseitinGraph k4OddCharge hconn hodd 3
  have hw4 := (gtt18_cor15_dpWidth_eq_width k4TseitinGraph k4OddCharge hconn hodd 4).2.2.mpr
    ⟨fun v => Nat.le_trans (hdeg v) (by decide), htw4⟩
  have hno_vc4 : ¬ CopsWinVertexGame (lineHypergraph k4TseitinGraph) 4 := fun h => (h3_br_vc.mpr h) hbr5
  have hno_nar3 : ¬ HasNarrowWidthRefutation (tseitinCNF k4TseitinGraph k4OddCharge) 3 := fun h =>
    hno_vc4 (h3_vc_mvc.mpr (h3_mvc_ec.mpr (h3_ec_mec.mpr (h3_mec_sp.mpr (h3_sp_nar.mpr h)))))
  exact ⟨hconn, hodd, hdeg, hB, hbr5, h4_tw_br.mp htw4, htw4, fun h => (h3_tw_br.mp h) hbr5,
    h4_br_vc.mp (h4_tw_br.mp htw4), hno_vc4, hw4, hno_nar3⟩

private abbrev UrqGraph := PNP.Urquhart87ExpanderTseitinCore.UrqGraph
private abbrev UrqLit (m : Nat) := PNP.Urquhart87ExpanderTseitinCore.Lit m
private abbrev UrqClause (m : Nat) := PNP.Urquhart87ExpanderTseitinCore.Clause m
private abbrev UrqCNF (m : Nat) := PNP.Urquhart87ExpanderTseitinCore.CNF m
private abbrev UrqResStep (m : Nat) := PNP.Urquhart87ResolutionClauseWidthCore.ResStep m
private abbrev UrqResProof {m : Nat} (F : UrqCNF m) := PNP.Urquhart87ResolutionClauseWidthCore.ResProof F

/-- Convert `Urquhart87ExpanderTseitinCore.UrqGraph` directly into a `DAGResolutionWidthSize.TseitinGraph`. -/
def urqToTseitin (G : UrqGraph) : TseitinGraph where
  numV := G.numV
  numE := G.numE
  endpoints := G.endpoints
  no_self_loop := G.no_loop

/-- Convert `ZMod 2` vertex charge on `UrqGraph` into `Bool` vertex charge on `urqToTseitin G`. -/
def urqBoolCharge {n : Nat} (σ : PNP.Urquhart87ExpanderTseitinCore.VertexCharge n) : Fin n → Bool :=
  fun v => decide (σ v = 1)

private theorem edgeWalkToWalk (G : UrqGraph) {a b : Fin (urqToTseitin G).numV} :
    PNP.Urquhart87ExpanderTseitinCore.EdgeWalk G a b → Walk (urqToTseitin G) a b
  | .nil x => @Walk.nil (urqToTseitin G) x
  | .cons e he rest =>
      @Walk.step (urqToTseitin G) _ _ _ e
        (he.elim (fun h => Or.inl (Prod.ext h.1 h.2)) (fun h => Or.inr (Prod.ext h.1 h.2)))
        (edgeWalkToWalk G rest)

/-- Connectivity translates directly from `UrqGraph.IsConnected` to `IsConnected (urqToTseitin G)`. -/
theorem urqToTseitin_isConnected {G : UrqGraph} (hconn : G.IsConnected) :
    IsConnected (urqToTseitin G) := fun u v => edgeWalkToWalk G (hconn u v).some

private theorem xorList_unique {α : Type} [DecidableEq α] (a₀ : α) :
    ∀ (xs : List α), xs.Nodup → xorList (fun x => decide (x = a₀)) xs = decide (a₀ ∈ xs)
  | [], _ => rfl
  | x :: xs, hnd => by
      have hx_nin := (List.nodup_cons.mp hnd).1
      rw [xorList, xorList_unique a₀ xs (List.nodup_cons.mp hnd).2]
      by_cases hxa : x = a₀
      · subst hxa; simp [hx_nin]
      · simp [hxa, List.mem_cons, Ne.symm hxa]

private def toUrqLit {m : Nat} (lt : Lit m) : UrqLit m := ⟨lt.var, if lt.sign then 1 else 0⟩
private def toUrqClause {m : Nat} (c : Clause m) : UrqClause m := (c.map toUrqLit).toFinset

private theorem urqClause_card_le_clauseWidth {m : Nat} (c : Clause m) :
    (toUrqClause c).card ≤ clauseWidth c := by
  have heq : toUrqClause c = ((dedupLits c).map toUrqLit).toFinset := by
    ext l; simp only [toUrqClause, List.mem_toFinset, List.mem_map, mem_dedupLits]
  rw [heq]
  exact Nat.le_trans (List.toFinset_card_le _) (by simp [clauseWidth])

private theorem parityStep_extend {m : Nat} {e : Fin m} {rest : List (Fin m)} (he : e ∉ rest)
    {c₀ : Clause m} {α₀ : Fin m → ZMod 2} (b₀ target : Bool) (signBit : Bool) (bitVal : ZMod 2)
    (hsum₀ : ∑ x ∈ rest.toFinset, α₀ x ≠ if b₀ then (1 : ZMod 2) else 0)
    (himg₀ : toUrqClause c₀ = rest.toFinset.image fun x => ⟨x, α₀ x + 1⟩)
    (hbal : bitVal + (if b₀ then (1 : ZMod 2) else 0) = if target then (1 : ZMod 2) else 0)
    (hlit : toUrqLit ⟨e, signBit⟩ = ⟨e, bitVal + 1⟩) :
    ∃ α : Fin m → ZMod 2,
      (∑ x ∈ (e :: rest).toFinset, α x) ≠ (if target then (1 : ZMod 2) else 0) ∧
      toUrqClause (⟨e, signBit⟩ :: c₀) = (e :: rest).toFinset.image fun x => ⟨x, α x + 1⟩ := by
  have he_fin : e ∉ rest.toFinset := fun h => he (List.mem_toFinset.mp h)
  let α : Fin m → ZMod 2 := fun x => if x = e then bitVal else α₀ x
  have hsum_r : ∑ x ∈ rest.toFinset, α x = ∑ x ∈ rest.toFinset, α₀ x :=
    Finset.sum_congr rfl fun x hx => by
      have hne : x ≠ e := fun h => he_fin (h ▸ hx)
      simp [α, hne]
  have himg_r : rest.toFinset.image (fun x => (⟨x, α x + 1⟩ : UrqLit m)) =
      rest.toFinset.image (fun x => (⟨x, α₀ x + 1⟩ : UrqLit m)) :=
    Finset.image_congr fun x hx => by
      have hne : x ≠ e := fun h => he_fin (h ▸ hx)
      simp [α, hne]
  refine ⟨α, ?_, ?_⟩
  · rw [List.toFinset_cons, Finset.sum_insert he_fin, hsum_r]; simp only [α, ↓reduceIte]
    intro heq
    apply hsum₀
    exact add_left_cancel (heq.trans hbal.symm)
  · rw [List.toFinset_cons, Finset.image_insert, himg_r, ← himg₀]
    ext l
    simp only [toUrqClause, List.map_cons, List.toFinset_cons, Finset.mem_insert, α, ↓reduceIte, hlit]

private theorem parityClausesAux_exists_assign {m : Nat} :
    ∀ (vs : List (Fin m)), vs.Nodup →
      ∀ (target : Bool) (c : Clause m), c ∈ parityClausesAux vs target →
        ∃ α : Fin m → ZMod 2,
          (∑ e ∈ vs.toFinset, α e) ≠ (if target then (1 : ZMod 2) else 0) ∧
          toUrqClause c = vs.toFinset.image fun e => ⟨e, α e + 1⟩
  | [], _, target, c, hc => by
      cases target with
      | false => cases hc
      | true =>
          dsimp only [parityClausesAux, ite_true] at hc
          rw [List.mem_singleton.mp hc]
          refine ⟨fun _ => 0, by simp, by simp [toUrqClause]⟩
  | e :: rest, hnd, target, c, hc => by
      have he_nin := (List.nodup_cons.mp hnd).1
      have hnd_r := (List.nodup_cons.mp hnd).2
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · obtain ⟨α₀, hsum₀, himg₀⟩ := parityClausesAux_exists_assign rest hnd_r (!target) c₀ hc₀
        exact parityStep_extend he_nin (!target) target false 1 hsum₀ himg₀
          (by cases target <;> decide) (by simp [toUrqLit]; decide)
      · obtain ⟨α₀, hsum₀, himg₀⟩ := parityClausesAux_exists_assign rest hnd_r target c₀ hc₀
        exact parityStep_extend he_nin target target true 0 hsum₀ himg₀
          (by cases target <;> decide) (by simp [toUrqLit])

private theorem urqClause_mem_tseitin_of_mem (G : UrqGraph)
    (σ : PNP.Urquhart87ExpanderTseitinCore.VertexCharge G.numV) {c : Clause G.numE}
    (hc : c ∈ tseitinCNF (urqToTseitin G) (urqBoolCharge σ)) :
    toUrqClause c ∈ PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ := by
  have hc' : c ∈ (List.finRange G.numV).flatMap fun v : Fin G.numV =>
      parityClausesAux (incEdges (urqToTseitin G) v) (urqBoolCharge σ v) := hc
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc'
  have hnd : (incEdges (urqToTseitin G) v).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨α, hsum, himg⟩ := parityClausesAux_exists_assign (m := G.numE) _ hnd _ _ hcv
  have hfin_eq : (incEdges (urqToTseitin G) v).toFinset = G.incEdges v :=
    Finset.ext fun e => Iff.trans List.mem_toFinset (Iff.trans
      (mem_incEdges_iff (G := urqToTseitin G) (v := v) (e := e))
      (PNP.Urquhart87ExpanderTseitinCore.UrqGraph.mem_incEdges G v e).symm)
  have hsum' : (∑ e ∈ G.incEdges v, α e) ≠ if urqBoolCharge σ v = true then 1 else 0 :=
    hfin_eq ▸ hsum
  have himg' : toUrqClause c = (G.incEdges v).image fun e => ⟨e, α e + 1⟩ :=
    hfin_eq ▸ himg
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ?_⟩
  let β : G.incEdges v → ZMod 2 := fun e => α e.1
  have hβ_sum : ∑ e : G.incEdges v, β e ≠ σ v := by
    rw [Finset.sum_coe_sort (G.incEdges v) α]
    have hσ : (if urqBoolCharge σ v then (1 : ZMod 2) else 0) = σ v := by
      rcases PNP.Urquhart87ExpanderTseitinCore.zmod2_eq_zero_or_one (σ v) with h0 | h1
      · simp [urqBoolCharge, h0]
      · simp [urqBoolCharge, h1]
    exact hσ ▸ hsum'
  refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ_sum⟩, ?_⟩
  ext l
  rw [himg']
  simp only [PNP.Urquhart87ExpanderTseitinCore.localParityClause, Finset.mem_image, Finset.mem_univ,
    true_and, Subtype.exists]
  exact ⟨fun ⟨e, he, hle⟩ => ⟨e, he, hle⟩, fun ⟨e, he, hle⟩ => ⟨e, he, hle⟩⟩

private theorem urqStepValid_append {m : Nat} {F : UrqCNF m}
    (steps tail : List (UrqResStep m)) (k : Nat) (hk : k < steps.length)
    (hv : PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid F steps k hk) :
    PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid F (steps ++ tail) k
      (Nat.lt_of_lt_of_le hk (by rw [List.length_append]; exact Nat.le_add_right _ _)) := by
  dsimp only [PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid] at hv ⊢
  rw [List.getElem_append_left hk]
  cases hs : steps[k] with
  | axiom_ C => rw [hs] at hv; exact hv
  | resolve i j e C =>
      rw [hs] at hv; dsimp only at hv ⊢
      obtain ⟨hi, hj, h1, h2, hC⟩ := hv
      refine ⟨hi, hj, ?_⟩
      simp only [List.getElem_append_left (as := steps) (bs := tail) (Nat.lt_trans hi hk),
        List.getElem_append_left (as := steps) (bs := tail) (Nat.lt_trans hj hk)]
      exact ⟨h1, h2, hC⟩

private structure UrqCompileInv {m : Nat} (FU : UrqCNF m) (W : Nat)
    (prev : List (Clause m)) (urq : List (UrqResStep m)) (idxMap : List Nat) : Prop where
  len_eq : idxMap.length = prev.length
  urq_le : urq.length ≤ prev.length
  width_ok : ∀ s ∈ urq, s.clause.card ≤ W
  mapped : ∀ j (hj : j < idxMap.length),
    ∃ hU : idxMap[j]'hj < urq.length, (urq[idxMap[j]'hj]'hU).clause ⊆ toUrqClause (prev[j]'(len_eq ▸ hj))
  valid_urq : ∀ k (hk : k < urq.length), PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid FU urq k hk

private theorem urqPushIdx {m : Nat} {FU : UrqCNF m} {W : Nat}
    {prev : List (Clause m)} {urq : List (UrqResStep m)} {idxMap : List Nat}
    (inv : UrqCompileInv FU W prev urq idxMap) {kIdx : Nat} (hk : kIdx < urq.length)
    (cNew : Clause m) (hsub : (urq[kIdx]'hk).clause ⊆ toUrqClause cNew) :
    UrqCompileInv FU W (prev ++ [cNew]) urq (idxMap ++ [kIdx]) where
  len_eq := by simp [inv.len_eq]
  urq_le := by simp only [List.length_append, List.length_singleton]; exact Nat.le_trans inv.urq_le (Nat.le_succ _)
  width_ok := inv.width_ok
  mapped j hj := by
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hj0 : j < idxMap.length
    · obtain ⟨hUj, hsubj⟩ := inv.mapped j hj0
      exact ⟨by simpa [List.getElem_append_left hj0] using hUj,
        by simpa [List.getElem_append_left hj0, List.getElem_append_left (inv.len_eq ▸ hj0)] using hsubj⟩
    · have hje : j = idxMap.length := by omega
      subst hje; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hk, by simpa [inv.len_eq] using hsub⟩
  valid_urq := inv.valid_urq

private theorem urqPushStep {m : Nat} {FU : UrqCNF m} {W : Nat}
    {prev : List (Clause m)} {urq : List (UrqResStep m)} {idxMap : List Nat}
    (inv : UrqCompileInv FU W prev urq idxMap) (st : UrqResStep m) (cNew : Clause m)
    (hw : st.clause.card ≤ W) (hsub : st.clause ⊆ toUrqClause cNew)
    (hv : PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid FU (urq ++ [st]) urq.length (by simp)) :
    UrqCompileInv FU W (prev ++ [cNew]) (urq ++ [st]) (idxMap ++ [urq.length]) where
  len_eq := by simp [inv.len_eq]
  urq_le := by simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_succ inv.urq_le
  width_ok x hx := (List.mem_append.mp hx).elim (inv.width_ok x) fun h => List.mem_singleton.mp h ▸ hw
  mapped j hj := by
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hj0 : j < idxMap.length
    · obtain ⟨hUj, hsubj⟩ := inv.mapped j hj0
      refine ⟨by simp only [List.getElem_append_left hj0, List.length_append]; omega, ?_⟩
      simp only [List.getElem_append_left hj0, List.getElem_append_left hUj]
      rw [List.getElem_append_left (inv.len_eq ▸ hj0)]; exact hsubj
    · have hje : j = idxMap.length := by omega
      subst hje; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨by simp, by simpa [inv.len_eq] using hsub⟩
  valid_urq k hk := by
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hk0 : k < urq.length
    · exact urqStepValid_append urq [st] k hk0 (inv.valid_urq k hk0)
    · have hke : k = urq.length := by omega
      subst hke; exact hv

private theorem toUrqClause_mono_filtered {m : Nat} {U : UrqClause m} {c₀ c : Clause m}
    (hU : U ⊆ toUrqClause c₀) (hkeep : ∀ lt ∈ c₀, toUrqLit lt ∈ U → lt ∈ c) :
    U ⊆ toUrqClause c := fun l hl => by
  obtain ⟨lt, hlt, rfl⟩ := by simpa [toUrqClause, List.mem_toFinset, List.mem_map] using hU hl
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lt, hkeep lt hlt hl, rfl⟩)

/-- **Weakening-Eliminating Translation (`DAGResProof → UrqRes.ResProof`):**
Every `DAGResProof` of `tseitinCNF (urqToTseitin G) (urqBoolCharge σ)` compiles constructively into a
weakening-free `UrqRes.ResProof (Urq.tseitinCNF G σ)` with `u.size ≤ π.size` and `u.width ≤ π.width`. -/
theorem gtt18DAGRes_to_urqResProof (G : UrqGraph)
    (σ : PNP.Urquhart87ExpanderTseitinCore.VertexCharge G.numV)
    (π : DAGResProof (tseitinCNF (urqToTseitin G) (urqBoolCharge σ))) :
    ∃ u : UrqResProof (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ),
      u.size ≤ π.size ∧ u.width ≤ π.width := by
  let M := (urqToTseitin G).numE
  let FU : UrqCNF M := PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ
  let FD : CNF M := tseitinCNF (urqToTseitin G) (urqBoolCharge σ)
  have hcomp : ∀ (ss : List (DAGResStep M))
      (prev : List (Clause M))
      (urq : List (UrqResStep M)) (idxMap : List Nat),
      dagStepsValid FD prev ss = true →
      (∀ s ∈ ss, clauseWidth s.clause ≤ π.width) →
      UrqCompileInv FU π.width prev urq idxMap →
      ∃ (urq' : List (UrqResStep M)) (idxMap' : List Nat),
        UrqCompileInv FU π.width (prev ++ ss.map DAGResStep.clause) urq' idxMap' := by
    intro ss; induction ss with
    | nil => intro prev urq idxMap _ _ inv; simpa using ⟨urq, idxMap, inv⟩
    | cons s ss ih =>
        intro prev urq idxMap hv_ss hwd_ss inv
        simp only [dagStepsValid, Bool.and_eq_true] at hv_ss
        obtain ⟨hs, hrest⟩ := hv_ss
        have hstep : ∃ urq1 idx1, UrqCompileInv FU π.width (prev ++ [s.clause]) urq1 idx1 := by
          cases s with
          | axiomClause c =>
              dsimp only [DAGResStep.isValid] at hs
              dsimp only [DAGResStep.clause]
              have hcF : c ∈ FD := of_decide_eq_true hs
              refine ⟨urq ++ [.axiom_ (toUrqClause c)], idxMap ++ [urq.length],
                urqPushStep inv (.axiom_ (toUrqClause c)) c
                  (Nat.le_trans (urqClause_card_le_clauseWidth c) (hwd_ss _ List.mem_cons_self))
                  (Finset.Subset.refl _) ?_⟩
              dsimp only [PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid]
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
              exact urqClause_mem_tseitin_of_mem G σ hcF
          | weaken idx c =>
              dsimp only [DAGResStep.isValid] at hs
              dsimp only [DAGResStep.clause]
              cases hidx : prev[idx]? with
              | none => simp only [hidx, Bool.false_eq_true] at hs
              | some c₀ =>
                  simp only [hidx, List.all_eq_true, decide_eq_true_eq] at hs
                  have hidx_lt : idx < idxMap.length :=
                    inv.len_eq.symm ▸ (List.getElem?_eq_some_iff.mp hidx).1
                  obtain ⟨hU, hsub⟩ := inv.mapped idx hidx_lt
                  have hc₀_eq : prev[idx]'(inv.len_eq ▸ hidx_lt) = c₀ :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem (inv.len_eq ▸ hidx_lt), hidx])
                  exact ⟨urq, idxMap ++ [idxMap[idx]'hidx_lt], urqPushIdx inv hU c
                    (toUrqClause_mono_filtered hsub fun lt hlt _ => hs lt (hc₀_eq ▸ hlt))⟩
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hs
              dsimp only [DAGResStep.clause]
              cases hL : prev[iL]? with
              | none => simp only [hL, Bool.false_eq_true] at hs
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => simp only [hL, hR, Bool.false_eq_true] at hs
                  | some cR =>
                      simp only [hL, hR, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                        decide_eq_true_eq] at hs
                      have hiL_lt : iL < idxMap.length := inv.len_eq.symm ▸ (List.getElem?_eq_some_iff.mp hL).1
                      have hiR_lt : iR < idxMap.length := inv.len_eq.symm ▸ (List.getElem?_eq_some_iff.mp hR).1
                      obtain ⟨hUL, hsubL⟩ := inv.mapped iL hiL_lt
                      obtain ⟨hUR, hsubR⟩ := inv.mapped iR hiR_lt
                      have hcL_eq : prev[iL]'(inv.len_eq ▸ hiL_lt) = cL :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem (inv.len_eq ▸ hiL_lt), hL])
                      have hcR_eq : prev[iR]'(inv.len_eq ▸ hiR_lt) = cR :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem (inv.len_eq ▸ hiR_lt), hR])
                      let UL := (urq[idxMap[iL]'hiL_lt]'hUL).clause
                      let UR := (urq[idxMap[iR]'hiR_lt]'hUR).clause
                      by_cases hpL : (⟨v, 1⟩ : UrqLit M) ∈ UL
                      · by_cases hpR : (⟨v, 0⟩ : UrqLit M) ∈ UR
                        · let Cnew := (UL.erase ⟨v, 1⟩) ∪ (UR.erase ⟨v, 0⟩)
                          have hCnew_sub : Cnew ⊆ toUrqClause c := Finset.union_subset
                            (toUrqClause_mono_filtered (Finset.Subset.trans (Finset.erase_subset _ _) hsubL)
                              fun lt hlt hlU => (hs.1.2 lt (hcL_eq ▸ hlt)).resolve_left fun heq =>
                                (Finset.mem_erase.mp hlU).1 (by simp [toUrqLit, heq]))
                            (toUrqClause_mono_filtered (Finset.Subset.trans (Finset.erase_subset _ _) hsubR)
                              fun lt hlt hlU => (hs.2 lt (hcR_eq ▸ hlt)).resolve_left fun heq =>
                                (Finset.mem_erase.mp hlU).1 (by simp [toUrqLit, heq]))
                          let st : UrqResStep M := .resolve (idxMap[iL]'hiL_lt) (idxMap[iR]'hiR_lt) v Cnew
                          refine ⟨urq ++ [st], idxMap ++ [urq.length],
                            urqPushStep inv st c
                              (Nat.le_trans (Finset.card_le_card hCnew_sub)
                                (Nat.le_trans (urqClause_card_le_clauseWidth c) (hwd_ss _ List.mem_cons_self)))
                              hCnew_sub ?_⟩
                          dsimp only [PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid]
                          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                            List.getElem_cons_zero, st]
                          refine ⟨hUL, hUR, ?_, ?_, ?_⟩
                          · rw [List.getElem_append_left hUL]; exact hpL
                          · rw [List.getElem_append_left hUR]; exact hpR
                          · rw [List.getElem_append_left hUL, List.getElem_append_left hUR]
                        · exact ⟨urq, idxMap ++ [idxMap[iR]'hiR_lt], urqPushIdx inv hUR c
                            (toUrqClause_mono_filtered hsubR fun lt hlt hlU =>
                              (hs.2 lt (hcR_eq ▸ hlt)).resolve_left fun heq =>
                                hpR (by simpa [toUrqLit, heq] using hlU))⟩
                      · exact ⟨urq, idxMap ++ [idxMap[iL]'hiL_lt], urqPushIdx inv hUL c
                          (toUrqClause_mono_filtered hsubL fun lt hlt hlU =>
                            (hs.1.2 lt (hcL_eq ▸ hlt)).resolve_left fun heq =>
                              hpL (by simpa [toUrqLit, heq] using hlU))⟩
        obtain ⟨urq1, idx1, inv1⟩ := hstep
        obtain ⟨urq', idxMap', inv'⟩ := ih (prev ++ [s.clause]) urq1 idx1 hrest
          (fun x hx => hwd_ss x (List.mem_cons_of_mem _ hx)) inv1
        refine ⟨urq', idxMap', by simpa [List.append_assoc] using inv'⟩
  obtain ⟨urq, idxMap, inv⟩ := hcomp π.steps [] [] [] π.valid
    (fun s hs => clauseWidth_le_dagStepsWidth hs)
    ⟨rfl, Nat.le_refl 0, (fun _ h => nomatch h), (fun _ hj => absurd hj (Nat.not_lt_zero _)),
      (fun _ hk => absurd hk (Nat.not_lt_zero _))⟩
  have hlen : idxMap.length = π.steps.length := by
    have h := inv.len_eq; simp only [List.nil_append, List.length_map] at h; exact h
  have hul : urq.length ≤ π.steps.length := by
    have h := inv.urq_le; simp only [List.nil_append, List.length_map] at h; exact h
  have hpos : 0 < idxMap.length := by rw [hlen]; exact List.length_pos_of_ne_nil π.nonempty
  let jLast := idxMap.length - 1
  have hjLast : jLast < idxMap.length := Nat.sub_lt hpos (by omega)
  obtain ⟨hULast, hsubLast⟩ := inv.mapped jLast hjLast
  let finSteps := urq.take (idxMap[jLast]'hjLast + 1)
  have hfin_len : finSteps.length = idxMap[jLast]'hjLast + 1 :=
    List.length_take_of_le (Nat.succ_le_of_lt hULast)
  have hfin_ne : finSteps ≠ [] := by intro h; rw [h] at hfin_len; simp at hfin_len
  have hfin_valid : ∀ k (hk : k < finSteps.length),
      PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid FU finSteps k hk := fun k hk => by
    have hk_u : k < urq.length := by rw [hfin_len] at hk; exact Nat.lt_of_lt_of_le hk (Nat.succ_le_of_lt hULast)
    have hvk := inv.valid_urq k hk_u
    dsimp only [PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid, finSteps] at hvk ⊢
    rw [List.getElem_take]
    cases hs : urq[k]'hk_u with
    | axiom_ C => rw [hs] at hvk; exact hvk
    | resolve i j e C =>
        rw [hs] at hvk; dsimp only at hvk ⊢; obtain ⟨hi, hj, h1, h2, hC⟩ := hvk
        refine ⟨hi, hj, ?_, ?_, ?_⟩
        · rw [List.getElem_take]; exact h1
        · rw [List.getElem_take]; exact h2
        · rw [List.getElem_take, List.getElem_take]; exact hC
  have hfin_last : (finSteps.getLast hfin_ne).clause = ∅ := by
    simp only [List.getLast_eq_getElem, hfin_len, Nat.add_sub_cancel, finSteps, List.getElem_take]
    let mappedClauses : List (Clause M) := [] ++ π.steps.map DAGResStep.clause
    have hj_eq : jLast = π.steps.length - 1 := by simp [jLast, hlen]
    have hpi_last : mappedClauses[jLast]'(inv.len_eq ▸ hjLast) = [] := by
      simp only [mappedClauses, List.nil_append, List.getElem_map, hj_eq]
      rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
    have hsubLast' : (urq[idxMap[jLast]'hjLast]'hULast).clause ⊆
        toUrqClause (mappedClauses[jLast]'(inv.len_eq ▸ hjLast)) := hsubLast
    rw [hpi_last] at hsubLast'
    simp only [toUrqClause, List.map_nil, List.toFinset_nil] at hsubLast'
    exact Finset.subset_empty.mp hsubLast'
  let u : UrqResProof FU := ⟨⟨finSteps, hfin_ne, hfin_valid⟩, hfin_last⟩
  exact ⟨u,
    Nat.le_trans (show finSteps.length ≤ urq.length from hfin_len ▸ Nat.succ_le_of_lt hULast) hul,
    PNP.Urquhart87ResolutionClauseWidthCore.stepsWidth_le_of_all
      (show ∀ s ∈ finSteps, s.clause.card ≤ π.width from fun s hs => inv.width_ok s (List.mem_of_mem_take hs))⟩

/-- **Expander Bridge & Simultaneous `18`-Measure `Ω(n)` + `2^Ω(n)` Lower Bound (`GTT18` + `Urquhart 1987`):**
For every `m ≥ 7372800`, there exists a connected `8`-regular `TseitinGraph` `G` on `n = 2 * m` vertices
(`4 * n` edges) and odd `charge` where ALL `10` Corollary 16 width measures and ALL `7` Corollary 19–20
pathwidth/variable-space measures must exceed `n / 240`, `SearchDT` depth and `ABSRW` clause space
must exceed `n / 240 - 8`, and every `DAGResProof` requires `size ≥ 2 ^ (n / 14745600)`. -/
theorem gtt18_expander_simultaneous_collapse_and_lb (m : Nat) (hm : 7372800 ≤ m) :
    ∃ (G : TseitinGraph) (charge : Fin G.numV → Bool),
      G.numV = 2 * m ∧
      G.numE = 8 * m ∧
      IsConnected G ∧
      totalCharge G charge = true ∧
      TseitinHasMaxDeg G 8 ∧
      (∀ W : Nat, (W : ℝ) < (G.numV : ℝ) / 240 →
        ¬ HasTreeWidth (lineHypergraph G) W ∧
        ¬ CopsWinEdgeGame G (W + 1) ∧
        ¬ CopsWinMonEdgeGame G (W + 1) ∧
        ¬ HasNarrowWidthRefutation (tseitinCNF G charge) W ∧
        ¬ DPSDSpoilerWins (tseitinCNF G charge) (W + 1) ∧
        ¬ HasPathWidth (lineHypergraph G) W ∧
        ¬ KPNodeSearch (lineHypergraph G) (W + 1) ∧
        ¬ CopsWinInvisEdgeGame G (W + 1) ∧
        ¬ NISDSpoilerWins (tseitinCNF G charge) (W + 1) ∧
        ¬ (∃ rc : ResConfigProof (tseitinCNF G charge), rc.varSpace ≤ W + 1)) ∧
      (∀ D : Nat, HasSearchDTHeight (tseitinCNF G charge) D →
        (G.numV : ℝ) / 240 ≤ (D : ℝ) + 1) ∧
      (∀ b : ABSRWResProof (tseitinCNF G charge),
        (G.numV : ℝ) / 240 ≤ (b.clauseSpace : ℝ) + 7) ∧
      (∀ π : DAGResProof (tseitinCNF G charge),
        (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
        (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) := by
  obtain ⟨Gu, hV, hE, hreg, hconnU, hexp⟩ :=
    PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family m (by omega)
  have hnpos : 0 < Gu.numV := by omega
  let σ := PNP.Urquhart87TseitinExpResLBTheorem.canonicalOddCharge Gu.numV hnpos
  have hoddU := PNP.Urquhart87TseitinExpResLBTheorem.canonicalOddCharge_isOdd Gu hnpos
  let G := urqToTseitin Gu
  let charge := urqBoolCharge σ
  have hGV : G.numV = 2 * m := hV
  have hconn : IsConnected G := urqToTseitin_isConnected hconnU
  have hodd : totalCharge G charge = true := by
    dsimp only [totalCharge, G, urqToTseitin]
    have hcongr : xorList charge (List.finRange Gu.numV) =
        xorList (fun v : Fin Gu.numV => decide (v = ⟨0, hnpos⟩)) (List.finRange Gu.numV) := by
      congr 1; funext v
      dsimp only [charge, urqBoolCharge, σ, PNP.Urquhart87TseitinExpResLBTheorem.canonicalOddCharge]
      by_cases h0 : v = ⟨0, hnpos⟩ <;> simp [h0]
    rw [hcongr, xorList_unique ⟨0, hnpos⟩ (List.finRange Gu.numV) (List.nodup_finRange _)]
    simp [List.mem_finRange]
  have hdeg : TseitinHasMaxDeg G 8 := fun v => by
    let v' : Fin Gu.numV := v
    have hr := hreg v'
    dsimp only [PNP.Urquhart87ExpanderTseitinCore.UrqGraph.degree] at hr
    have hnd : (incEdges G v).Nodup := (List.nodup_finRange _).filter _
    have hfin : (incEdges G v).toFinset = Gu.incEdges v' :=
      Finset.ext fun e => Iff.trans List.mem_toFinset (Iff.trans
        (mem_incEdges_iff (G := G) (v := v) (e := e))
        (PNP.Urquhart87ExpanderTseitinCore.UrqGraph.mem_incEdges Gu v' e).symm)
    exact Nat.le_of_eq (((List.toFinset_card_of_nodup hnd).symm.trans (congrArg Finset.card hfin)).trans hr)
  have hlb_pi : ∀ π : DAGResProof (tseitinCNF G charge),
      (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
      (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ) := fun π => by
    obtain ⟨u, hus, huw⟩ := gtt18DAGRes_to_urqResProof Gu σ π
    have hmain := PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_expander_tseitin_exp_res_lb
      Gu hconnU (by omega) (d := 8) (by omega) hreg.isBoundedDeg (α := (1 / 80 : ℝ))
      (by norm_num) hexp σ hoddU u
    have huwR : (u.width : ℝ) ≤ (π.width : ℝ) := by exact_mod_cast huw
    have husR : (u.size : ℝ) ≤ (π.size : ℝ) := by exact_mod_cast hus
    have hVreal : (14745600 : ℝ) ≤ (Gu.numV : ℝ) := by exact_mod_cast (by omega : 14745600 ≤ Gu.numV)
    refine ⟨by change (Gu.numV : ℝ) / 240 ≤ (π.width : ℝ); linarith [hmain.1], le_trans ?_ husR⟩
    change (2 : ℝ) ^ ((Gu.numV : ℝ) / 14745600) ≤ (u.size : ℝ)
    have hs := hmain.2 (by push_cast; linarith) (by linarith)
    have hexp_eq : ((1 / 80 : ℝ) ^ 2 / (288 * (8 : ℕ))) * (Gu.numV : ℝ) = (Gu.numV : ℝ) / 14745600 := by
      push_cast; ring
    rwa [hexp_eq] at hs
  have hno_tw : ∀ W : Nat, (W : ℝ) < (G.numV : ℝ) / 240 → ¬ HasTreeWidth (lineHypergraph G) W :=
    fun W hW ⟨td, htd⟩ => by
      obtain ⟨p, hw⟩ := (gtt18_cor15_dpWidth_eq_width G charge hconn hodd (max W 8)).2.2.mpr
        ⟨fun v => Nat.le_trans (hdeg v) (le_max_right _ _), ⟨td, Nat.le_trans htd (le_max_left _ _)⟩⟩
      have hlb := (hlb_pi p).1
      have hGVreal : (8 : ℝ) < (G.numV : ℝ) / 240 := by
        have : (2 * 7372800 : ℝ) ≤ (G.numV : ℝ) := by exact_mod_cast (by rw [hGV]; omega : 2 * 7372800 ≤ G.numV)
        linarith
      have hmax_le : ((max W 8 : Nat) : ℝ) ≤ max (W : ℝ) 8 := by
        rcases le_total W 8 with h | h <;> simp [Nat.max_eq_right, Nat.max_eq_left, h, le_max_right, le_max_left]
      have hwR : (p.width : ℝ) ≤ ((max W 8 : Nat) : ℝ) := by exact_mod_cast hw
      linarith [max_lt hW hGVreal]
  refine ⟨G, charge, hGV, hE, hconn, hodd, hdeg, fun W hW => ?_, fun D hdt => ?_, fun b => ?_, hlb_pi⟩
  · have hntw := hno_tw W hW
    obtain ⟨h_tw_br, h_br_vc, h_vc_mvc, h_mvc_ec, h_ec_mec, h_mec_sp, h_sp_nar, h_nar_dpsd, _⟩ :=
      gtt18_cor16_treewidth_width_collapse G charge hconn hodd W
    have hnec : ¬ CopsWinEdgeGame G (W + 1) := fun h =>
      hntw (h_tw_br.mpr (h_br_vc.mpr (h_vc_mvc.mpr (h_mvc_ec.mpr h))))
    have hnmec : ¬ CopsWinMonEdgeGame G (W + 1) := fun h => hnec (h_ec_mec.mpr h)
    have hnnar : ¬ HasNarrowWidthRefutation (tseitinCNF G charge) W := fun h => hnmec (h_mec_sp.mpr (h_sp_nar.mpr h))
    have hnpw : ¬ HasPathWidth (lineHypergraph G) W := fun h => hntw (hasPathWidth_implies_hasTreeWidth h)
    obtain ⟨h_pw_kp, h_kp_ivc, h_ivc_iec, h_iec_nisd, h_nisd_rc, _, _⟩ :=
      gtt18_cor19_cor20_varSpace_collapse G charge (by omega) hconn hodd (Nat.succ_le_succ (Nat.zero_le _))
    have hnkp : ¬ KPNodeSearch (lineHypergraph G) (W + 1) := fun h => hnpw (h_pw_kp.mpr h)
    have hniec : ¬ CopsWinInvisEdgeGame G (W + 1) := fun h => hnkp (h_kp_ivc.mpr (h_ivc_iec.mpr h))
    have hnnisd : ¬ NISDSpoilerWins (tseitinCNF G charge) (W + 1) := fun h => hniec (h_iec_nisd.mpr h)
    exact ⟨hntw, hnec, hnmec, hnnar, fun h => hnnar (h_nar_dpsd.mpr h), hnpw, hnkp, hniec, hnnisd,
      fun h => hnnisd (h_nisd_rc.mpr h)⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨rc, hrc⟩ := (gtt18_cor23_cor24_space_bounds.1 hdt).2.2
    obtain ⟨h_pw_kp, h_kp_ivc, h_ivc_iec, h_iec_nisd, h_nisd_rc, _, _⟩ :=
      gtt18_cor19_cor20_varSpace_collapse G charge (by omega) hconn hodd (Nat.succ_le_succ (Nat.zero_le _))
    exact hno_tw D (by linarith) (hasPathWidth_implies_hasTreeWidth
      (h_pw_kp.mpr (h_kp_ivc.mpr (h_ivc_iec.mpr (h_iec_nisd.mpr
        (h_nisd_rc.mpr ⟨rc, Nat.le_trans hrc (Nat.le_succ _)⟩))))))
  · obtain ⟨π, hw⟩ := (gtt18_cor23_cor24_space_bounds.2 G charge hconn hodd hdeg b).1
    have hlb := (hlb_pi π).1
    have hwR : (π.width : ℝ) ≤ (b.clauseSpace : ℝ) + 7 := by exact_mod_cast (by omega : π.width ≤ b.clauseSpace + 7)
    linarith

/-! ## Section 4C: Clocked `Type 0` `BMPolyTimeFn` / `BMDecidableInP` GTT18 Builders -/

section Type0AndBarriers

open PNP.HeytingRefutationLattice (Word fstWord sndWord)
open PNP.HeytingFPBinaryBridge
open PNP.ACDM18UniformBMWordArithCore (bmDecidableInP_of_corePolyTimeFn)

/-- Clocked `Type 0` Tseitin vertex-parity XOR evaluator `[w.foldl xor false]`. -/
def gtt18TseitinXorW (w : Word) : Word :=
  [w.foldl xor false]

/-- Exact `CorePolyTimeFn`, `BMPolyTimeFn`, and `BMDecidableInP` witness for `gtt18TseitinXorW`. -/
theorem gtt18TseitinXorW_inBM :
    CorePolyTimeFn gtt18TseitinXorW ∧
    BMPolyTimeFn gtt18TseitinXorW ∧
    BMDecidableInP (fun w => w.foldl xor false) := by
  let stepFn : Bool → Word → Word → Word := fun bit acc _ =>
    if acc == [true] then [!bit] else [bit]
  have hbit : CorePolyTimeFn (fun p : Word => [((fstWord p).headD false)]) :=
    (core_eq (core_comp core_headBit core_fst) (core_const [true])).of_eq fun p => by
      cases fstWord p with | nil => rfl | cons b _ => cases b <;> rfl
  have hnotBit : CorePolyTimeFn (fun p : Word => [!((fstWord p).headD false)]) :=
    (core_iteBool hbit (core_const [false]) (core_const [true])).of_eq fun p => by
      cases (fstWord p).headD false <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq (core_fst_of core_snd) (core_const [true])) hnotBit hbit).of_eq fun _ => rfl
  have hcore : CorePolyTimeFn gtt18TseitinXorW := by
    refine (core_loopBits_bounded core_id (core_const [false]) hstep
      (fun _ acc => acc = [true] ∨ acc = [false]) 1 0 (fun _ => Or.inr rfl)
      (fun u bit acc h => ⟨by rcases h with rfl | rfl <;> simp,
        by rcases h with rfl | rfl <;> cases bit <;> simp [stepFn]⟩)).of_eq fun w => ?_
    dsimp only [gtt18TseitinXorW]
    have hgen : ∀ b : Bool, w.foldl (fun a c => stepFn c a w) [b] = [w.foldl xor b] := by
      intro b; induction w generalizing b with
      | nil => simp
      | cons c cs ih =>
          cases b <;> cases c <;> (simp only [List.foldl_cons, stepFn]; exact ih _)
    exact hgen false
  exact ⟨hcore, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore, bmDecidableInP_of_corePolyTimeFn hcore⟩

/-- Clocked `Type 0` bounded-degree (`≤ 8`) edge-incidence indicator checker for Tseitin expanders. -/
def gtt18DegBound8CheckW (w : Word) : Bool :=
  decide ((w.foldl (fun k b => if b then min (k + 1) 9 else k) 0) ≤ 8)

private theorem degFold_le_nine (w : Word) (k : Nat) (hk : k ≤ 9) :
    w.foldl (fun a b => if b then min (a + 1) 9 else a) k ≤ 9 := by
  induction w generalizing k with
  | nil => exact hk
  | cons b bs ih =>
      simp only [List.foldl_cons]
      refine ih _ (by cases b; exact hk; exact Nat.le_trans (Nat.min_le_right _ _) le_rfl)

/-- Exact `CorePolyTimeFn`, `BMPolyTimeFn`, and `BMDecidableInP` witness for `gtt18DegBound8CheckW`. -/
theorem gtt18DegBound8CheckW_inBM :
    CorePolyTimeFn (fun w => [gtt18DegBound8CheckW w]) ∧
    BMPolyTimeFn (fun w => [gtt18DegBound8CheckW w]) ∧
    BMDecidableInP gtt18DegBound8CheckW := by
  let cap9 := List.replicate 9 true
  let stepFn : Bool → Word → Word → Word := fun bit acc _ =>
    if bit then (if acc == cap9 then acc else true :: acc) else acc
  have hbit : CorePolyTimeFn (fun p : Word => [((fstWord p).headD false)]) :=
    (core_eq (core_comp core_headBit core_fst) (core_const [true])).of_eq fun p => by
      cases fstWord p with | nil => rfl | cons b _ => cases b <;> rfl
  have hacc := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hbit (core_iteBool (core_eq hacc (core_const cap9)) hacc
      (core_consBit_of hacc true)) hacc).of_eq fun _ => rfl
  have hfold := core_loopBits_bounded core_id (core_const []) hstep
    (fun _ acc => ∃ k ≤ 9, acc = List.replicate k true) 9 0 (fun _ => ⟨0, by decide, rfl⟩)
    (fun _ bit acc ⟨k, hk, heq⟩ => by
      subst heq; refine ⟨by simp [hk], ?_⟩
      cases bit with
      | false => exact ⟨k, hk, rfl⟩
      | true =>
          by_cases hk9 : k = 9
          · subst hk9; refine ⟨9, le_rfl, ?_⟩; simp [stepFn, cap9]
          · have hne : List.replicate k true ≠ cap9 := fun h =>
              hk9 (by simpa [cap9] using congrArg List.length h)
            refine ⟨k + 1, by omega, ?_⟩
            simp [stepFn, hne, List.replicate_succ])
  have heq_out : CorePolyTimeFn (fun w => [gtt18DegBound8CheckW w]) := by
    refine (core_iteBool (core_eq hfold (core_const cap9))
      (core_const [false]) (core_const [true])).of_eq fun w => ?_
    have hgen : ∀ (xs : Word) (k : Nat), k ≤ 9 →
        xs.foldl (fun a b => stepFn b a w) (List.replicate k true) =
          List.replicate (xs.foldl (fun a b => if b then min (a + 1) 9 else a) k) true := by
      intro xs; induction xs with
      | nil => intro k _; rfl
      | cons b bs ih =>
          intro k hk; simp only [List.foldl_cons]
          cases b with
          | false => exact ih k hk
          | true =>
              by_cases hk9 : k = 9
              · subst hk9; simp only [stepFn, ↓reduceIte, cap9, beq_self_eq_true]; exact ih 9 le_rfl
              · have hne : (List.replicate k true == cap9) = false := beq_false_of_ne fun h =>
                  hk9 (by simpa [cap9] using congrArg List.length h)
                simp only [stepFn, ↓reduceIte, hne, Bool.false_eq_true, ↓reduceIte, ← List.replicate_succ]
                rw [show min (k + 1) 9 = k + 1 by omega]; exact ih (k + 1) (by omega)
    rw [show ([] : Word) = List.replicate 0 true from rfl, hgen w 0 (Nat.zero_le 9)]
    dsimp only [gtt18DegBound8CheckW]
    have hle := degFold_le_nine w 0 (Nat.zero_le 9)
    by_cases h9 : w.foldl (fun a b => if b then min (a + 1) 9 else a) 0 = 9
    · simp [h9, cap9]
    · have hne : (List.replicate (w.foldl (fun a b => if b then min (a + 1) 9 else a) 0) true ==
          cap9) = false := beq_false_of_ne fun h => h9 (by simpa [cap9] using congrArg List.length h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have h8 : w.foldl (fun a b => if b then min (a + 1) 9 else a) 0 ≤ 8 := by omega
      simp [h8]
  exact ⟨heq_out, (corePolyTimeFn_iff_bmPolyTimeFn _).mp heq_out, bmDecidableInP_of_corePolyTimeFn heq_out⟩

/-! ## Section 4D: Peano-Free 4-Barrier Fence & Isolated `Peano` Grand Capstone -/

/-- **Peano-Free Four-Barrier & `Type 0` GTT18 Synthesis (`[propext, Classical.choice, Quot.sound]`):**
Unites unconditionally (without arithmetic consistency): constructive separations, Relativization,
Natural Proofs, Algebrization, Pich's bounded-arithmetic witnessing barriers (`V⁰ ⊊ VTC⁰`), clocked
`Type 0` GTT18 parity / bounded-degree builders, and the `Urquhart87` `2^Ω(n)` expander bridge. -/
theorem gtt18_four_barriers_and_type0_peano_free :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    (BMDecidableInP (fun w => w.foldl xor false) ∧ BMDecidableInP gtt18DegBound8CheckW) ∧
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
    (∃ (G : TseitinGraph) (charge : Fin G.numV → Bool),
      G.numV = 2 * 7372800 ∧ IsConnected G ∧ totalCharge G charge = true ∧
      ∀ π : DAGResProof (tseitinCNF G charge),
        (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
        (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) := by
  have h1 := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hhey := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  obtain ⟨G, charge, hV, _, hc, ho, _, _, _, _, hexp⟩ :=
    gtt18_expander_simultaneous_collapse_and_lb 7372800 (le_refl _)
  exact ⟨h1.2.1, h3.2.1.2.2, h3.2.2.2.2.2, ⟨hpich.1.2.2.2.1, hpich.1.2.2.2.2.2⟩,
    ⟨gtt18TseitinXorW_inBM.2.2, gtt18DegBound8CheckW_inBM.2.2⟩, hhey.1, ⟨G, charge, hV, hc, ho, hexp⟩⟩

/-- Bundled `GTT18/20` proof-complexity, graph-width, game-duality, `Type 0` builder, and
unconditional Peano-free barrier atlas (`Prop`-bundled so zero non-prop data escapes). -/
structure GTT18CopsRobberTseitinResPackage : Prop where
  -- Inline Bellenbaum–Diestel `tw + 1 = bramble = vc = vc_mon` (`[GTT18-0BB]`).
  bellenbaum_diestel : ∀ (H : FiniteHypergraph) (k : Nat), 1 ≤ k →
    (HasTreeWidth H (k - 1) ↔ ¬ HasBrambleGe H (k + 1)) ∧
    (¬ HasBrambleGe H (k + 1) ↔ CopsWinVertexGame H k) ∧
    (CopsWinVertexGame H k ↔ CopsWinMonVertexGame H k)
  -- Line-graph width & ordered DP collapse (`Cors 15–16`, `[GTT18-E4, E5]`).
  cor16_collapse : ∀ (G : TseitinGraph) (charge : Fin G.numV → Bool),
    IsConnected G → totalCharge G charge = true → ∀ w : Nat,
      (HasTreeWidth (lineHypergraph G) w ↔ ¬ HasBrambleGe (lineHypergraph G) (w + 2)) ∧
      (¬ HasBrambleGe (lineHypergraph G) (w + 2) ↔ CopsWinVertexGame (lineHypergraph G) (w + 1)) ∧
      (CopsWinVertexGame (lineHypergraph G) (w + 1) ↔ CopsWinMonVertexGame (lineHypergraph G) (w + 1)) ∧
      (CopsWinMonVertexGame (lineHypergraph G) (w + 1) ↔ CopsWinEdgeGame G (w + 1)) ∧
      (CopsWinEdgeGame G (w + 1) ↔ CopsWinMonEdgeGame G (w + 1)) ∧
      (CopsWinMonEdgeGame G (w + 1) ↔ SpoilerWinsPebbleGame (tseitinCNF G charge) (w + 1)) ∧
      (SpoilerWinsPebbleGame (tseitinCNF G charge) (w + 1) ↔ HasNarrowWidthRefutation (tseitinCNF G charge) w) ∧
      (HasNarrowWidthRefutation (tseitinCNF G charge) w ↔ DPSDSpoilerWins (tseitinCNF G charge) (w + 1)) ∧
      (DPSDSpoilerWins (tseitinCNF G charge) (w + 1) ↔
        ∃ σ : VarOrder G.numE, HasNarrowOrderedWidth (tseitinCNF G charge) σ w)
  -- Pathwidth, node-searching, NISD, and variable-space collapse (`Cors 19–20`, `[GTT18-E5]`).
  cor20_collapse : ∀ (G : TseitinGraph) (charge : Fin G.numV → Bool),
    2 ≤ G.numV → IsConnected G → totalCharge G charge = true → ∀ k : Nat, 1 ≤ k →
      (HasPathWidth (lineHypergraph G) (k - 1) ↔ KPNodeSearch (lineHypergraph G) k) ∧
      (KPNodeSearch (lineHypergraph G) k ↔ CopsWinInvisVertexGame (lineHypergraph G) k) ∧
      (CopsWinInvisVertexGame (lineHypergraph G) k ↔ CopsWinInvisEdgeGame G k) ∧
      (CopsWinInvisEdgeGame G k ↔ NISDSpoilerWins (tseitinCNF G charge) k) ∧
      (NISDSpoilerWins (tseitinCNF G charge) k ↔ ∃ π : ResConfigProof (tseitinCNF G charge), π.varSpace ≤ k)
  -- Repaired `Theorem 22` depth bound `D ≤ (W + 1) * ⌈log₂ |V|⌉` (`[GTT18-E2]`).
  thm22_depth : ∀ (G : TseitinGraph) (charge : Fin G.numV → Bool),
    IsConnected G → totalCharge G charge = true →
      ∀ {W : Nat}, (∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ W) →
        HasSearchDTHeight (tseitinCNF G charge) ((W + 1) * Nat.clog 2 G.numV)
  -- Boundary witnesses: `K_3` refuting `W * ⌊log₂ |V|⌋`, `K_2` `3 = D + 2`, and `L(K_4)` octahedron.
  sharpness_witnesses :
    (¬ HasSearchDTHeight (tseitinCNF k3Graph k3OddCharge) 2 ∧
      HasSearchDTHeight (tseitinCNF k3Graph k3OddCharge) 3) ∧
    ((∀ π : ResConfigProof (tseitinCNF k2Graph k2OddCharge), 3 ≤ π.clauseSpace) ∧
      (∃ π : ResConfigProof (tseitinCNF k2Graph k2OddCharge), π.clauseSpace = 3)) ∧
    (HasBrambleGe (lineHypergraph k4TseitinGraph) 5 ∧ HasTreeWidth (lineHypergraph k4TseitinGraph) 4)
  -- Expander family with simultaneous `Ω(n)` width/treewidth/space/depth & `2^Ω(n)` size bounds.
  expander_lb : ∀ m : Nat, 7372800 ≤ m →
    ∃ (G : TseitinGraph) (charge : Fin G.numV → Bool),
      G.numV = 2 * m ∧ IsConnected G ∧ totalCharge G charge = true ∧
      ∀ π : DAGResProof (tseitinCNF G charge),
        (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
        (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)
  -- Clocked `Type 0` GTT18 builders and unconditional Peano-free 4-barrier fence.
  type0_and_barriers :
    BMDecidableInP (fun w => w.foldl xor false) ∧
    BMDecidableInP gtt18DegBound8CheckW ∧
    Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])

/-- **Peano-Free Master Theorem (`gtt18_cops_robber_tseitin_res_peano_free_atlas`):**
Full `GTT18/20` Cops–Robber, Tseitin Resolution, expander lower-bound, clocked `Type 0`, and
unconditional 4-barrier package verified without `FFL.Entailment.Consistent Peano`. -/
theorem gtt18_cops_robber_tseitin_res_peano_free_atlas : GTT18CopsRobberTseitinResPackage where
  bellenbaum_diestel H k hk := gtt18_treewidth_copsRobber_bramble_collapse H k hk
  cor16_collapse G ch hc ho w := gtt18_cor16_treewidth_width_collapse G ch hc ho w
  cor20_collapse G ch h2 hc ho _ hk :=
    let ⟨h1, h2', h3, h4, h5, _⟩ := gtt18_cor19_cor20_varSpace_collapse G ch h2 hc ho hk
    ⟨h1, h2', h3, h4, h5⟩
  thm22_depth G ch hc ho {_} hπ := (gtt18_thm22_depth_le G ch hc ho hπ).1
  sharpness_witnesses :=
    ⟨⟨k3_depth_refutes_log2_floor.2.2.2.1, k3_depth_refutes_log2_floor.2.2.2.2.1⟩,
     ⟨k2_resConfig_clauseSpace_eq_depth_add_two.2.1, k2_resConfig_clauseSpace_eq_depth_add_two.2.2⟩,
     ⟨k4_octahedron_bramble_witness.2.2.2.2.1, k4_octahedron_bramble_witness.2.2.2.2.2.2.1⟩⟩
  expander_lb m hm :=
    let ⟨G, ch, hV, _, hc, ho, _, _, _, _, hexp⟩ := gtt18_expander_simultaneous_collapse_and_lb m hm
    ⟨G, ch, hV, hc, ho, hexp⟩
  type0_and_barriers :=
    ⟨gtt18TseitinXorW_inBM.2.2, gtt18DegBound8CheckW_inBM.2.2,
     gtt18_four_barriers_and_type0_peano_free.2.2.2.1.1,
     gtt18_four_barriers_and_type0_peano_free.2.2.2.1.2⟩

/-- **Isolated `Peano`-Consistent Grand Capstone (`gtt18_cops_robber_tseitin_res_grand_capstone`):**
Combines `gtt18_cops_robber_tseitin_res_peano_free_atlas` with the repository-wide
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` 4-barrier synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`) and non-extensional natural-proofs
counterexamples. -/
theorem gtt18_cops_robber_tseitin_res_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GTT18CopsRobberTseitinResPackage ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (PNP.SATCertificate.compileTableauFormula p x m T)).card) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  obtain ⟨⟨⟨_, _, _, _, _, _, hpeano⟩, _⟩, ⟨hnat, _⟩, ⟨hquart, _, _⟩, ⟨hwill, _⟩⟩ :=
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨gtt18_cops_robber_tseitin_res_peano_free_atlas, hpeano, hnat,
    fun p x m T => (hquart p x m T).1, hwill⟩

end Type0AndBarriers

end PNP.GTT18CopsRobberTseitinResAtlas

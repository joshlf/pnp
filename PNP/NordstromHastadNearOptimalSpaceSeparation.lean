/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NordstromHastadLConfigPebblingCore
import PNP.NordstromHastadOR2SpaceProjection
import PNP.NordstromSpaceVsWidthSeparation
import PNP.BSIWGraphPebblingHardDAGCore
import PNP.ResolutionBlackboardSpaceCore

/-!
# Nordström–Håstad Near-Optimal Space-vs-Length Separation in Resolution

This module combines the choice-free `L`-configuration / generalized blob-pebbling core
(`NordstromHastadLConfigPebblingCore`) and the semantic `OR₂`/`XOR₂` projection layer
(`NordstromHastadOR2SpaceProjection`) with hard black–white pebbling DAG families, Valiant
depth reduction (`BSIWGraphPebblingHardDAGCore`), and the universal linear clause-space ceiling
(`ResolutionBlackboardSpaceCore`):

1. **Unconditional `Ω(√N)` Pyramid & `Ω(log N)` Binary-Tree Space-vs-Length Separations:**
   - `unconditional_pyramid_space_vs_length_via_lConfig`: on `Π_h = pyrPebDAG h hh`
     (`N = tri h = Θ(h²)` vertices), `pebXorCNF Π_h` is an unsatisfiable `6`-CNF with linear
     length (`≤ 26 * N + 5`) and constant width (`≤ 6`), yet every blackboard Resolution
     refutation (`ResConfigProof` or `ResSpaceProof`) projects to an `LConfigDeriv Π_h` of peak
     `≤ clauseSpace + 3`, forcing `h ≤ 6 * clauseSpace + 25` and `N ≤ (6 * clauseSpace + 25) ^ 2`
     (`Ω(√N)`). Side-by-side we bundle the `pebOR2CNF Π_h` `4`-CNF upper bound (`size ≤ 10 * N + 5`,
     `width ≤ 4`), unconditional `OR₂` Hall white-locality and disjoint-subgraph capacity, the
     support-bounded `pebOR2CNF` lower bound, and the `clauseSpace ≤ 3` collapse of unsubstituted
     `pebCNF Π_h`.
   - `unconditional_tree_space_vs_length_via_lConfig`: matching unconditional `Ω(log N)`
     (`h / 2 ≤ clauseSpace + 1`) separation on `T_h = treePebDAG h hh` (`N = 2^h - 1`).
2. **Black-Pebbling-to-BW-Pebbling Comparison (`bwPebCost_le_of_blackPebblable`):**
   Every `BlackPebTrace G s` (`GalesiThapenGameUpperBoundsAndSearch`) compiles choice-freely into
   a complete `BWPebTrace G` of peak `≤ s + 1`, giving `bwPebCost G ≤ s + 1`.
3. **Parametric Near-Optimal `Ω(N / log N)` Space-vs-Length Separation (`HardBWPebFamily`):**
   - `HardBWPebFamily`: explicit hypothesis structure recording the Gilbert–Tarjan (1978) /
     Paul–Tarjan–Celoni (1977) family of linear-size fan-in-`2` DAGs with black–white pebbling
     price `Ω(N / log N)` (`m ≤ pebConst * (bwPebCost (G m) + 1) * (Nat.log 2 m + 1)`).
   - `HardBWPebFamily.toHardBlackPebblingFamily`: every `HardBWPebFamily` automatically induces a
     `HardBlackPebblingFamily` (`BSIWGraphPebblingHardDAGCore`) via `bwPebCost_le_of_blackPebblable`.
   - `near_optimal_space_vs_length_separation_of_hardBWPebFamily`: given any `H : HardBWPebFamily`,
     `pebXorCNF (H.G m)` exhibits a near-optimal `Ω(N / log N)` clause-space lower bound
     (`m ≤ H.pebConst * (clauseSpace + 4) * (Nat.log 2 m + 1)`) alongside linear `O(N)` proof
     length (`≤ 26 * N + 5`), constant width (`≤ 6`), and the universal linear clause-space upper
     bound (`≤ 2 * N + 2` via `every_unsat_cnf_refutable_in_linear_clause_space`), together with
     `LConfigDeriv`, `BlobDeriv`, and support-bounded `pebOR2CNF` lower bounds and Valiant depth
     reduction (`pebDAG_valiant_depth_reduction`).

## Honest Scope Note

- The pyramid `Ω(√N)` and binary-tree `Ω(log N)` separations on `pebXorCNF` (and on
  `LConfigDeriv`, `BlobDeriv`, and support-bounded `pebOR2CNF`) are **unconditional** in this
  development.
- The `Ω(N / log N)` space-vs-length separation is **parametric** in `HardBWPebFamily`
  (explicit superconcentrator / Paul–Tarjan–Celoni / Gilbert–Tarjan DAG existence is recorded as
  an explicit hypothesis interface, matching `BSIWGraphPebblingHardDAGCore.HardBlackPebblingFamily`).

## References

- Wolfgang J. Paul, Robert E. Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10, 239–251.
- John R. Gilbert and Robert E. Tarjan (1978), *Variations of a pebble game on graphs*,
  Stanford CS Tech Report STAN-CS-78-661.
- Maria M. Klawe (1985), *A Tight Bound for Black and White Pebbles on the Pyramid*,
  J. ACM 32(1):218–228 (`doi:10.1145/2455.214115`).
- Jakob Nordström and Johan Håstad (2013), *Towards an Optimal Separation of Space and Length
  in Resolution*, Theory of Computing 9(14):471–557 (`doi:10.4086/toc.2013.v009a014`; STOC 2008).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NordstromHastadNearOptimalSpaceSeparation

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.TreeCPDensityCore (tri)
open PNP.NordstromHastadLConfigPebblingCore
open PNP.NordstromHastadOR2SpaceProjection
open PNP.NarrowSpaciousPebblingCore
open PNP.NordstromClauseSpaceProjectionEngine
open PNP.NordstromSpaceVsWidthSeparation

/-! ## Section 1: Unconditional `Ω(√N)` Pyramid & `Ω(log N)` Tree Separations via `LConfigDeriv` -/

/-- **Unconditional Pyramid `Ω(√N)` Space-vs-Length Separation via `LConfigDeriv`
(`unconditional_pyramid_space_vs_length_via_lConfig`):**
on `Π_h = pyrPebDAG h hh` (`N = tri h = Θ(h²)` vertices):
1. `h ^ 2 ≤ 2 * N` and `N ≤ h ^ 2`;
2. Every `LConfigDeriv Π_h` satisfies `h ≤ 6 * D.peak + 7` and every `BlobDeriv Π_h` satisfies
   `h ≤ 6 * D.combinedPeak + 7`;
3. Unsubstituted `pebCNF Π_h` collapses to clause space `≤ 3` and length `≤ 3 * N + 1`;
4. `pebOR2CNF Π_h` is an unsatisfiable `4`-CNF (`size ≤ 10 * N + 5`, `width ≤ 4`) with
   unconditional Hall white-locality (`|S_B| ≤ cfgResClauseSpace M`) and `h ≤ 6 * s + 25` for
   every `OR2SupportWitness π s`;
5. `pebXorCNF Π_h` is an unsatisfiable `6`-CNF with linear length (`≤ 26 * N + 5`), constant
   width (`≤ 6`), and linear universal clause-space ceiling (`≤ 2 * N + 2`), yet EVERY
   `ResConfigProof` and `ResSpaceProof` requires `Ω(√N)` clause space
   (`h ≤ 6 * clauseSpace + 25` and `N ≤ (6 * clauseSpace + 25) ^ 2`). -/
theorem unconditional_pyramid_space_vs_length_via_lConfig (h : Nat) (hh : 1 ≤ h) :
    let G := pyrPebDAG h hh
    (h ^ 2 ≤ 2 * G.numVerts ∧ G.numVerts ≤ h ^ 2) ∧
    (∀ D : LConfigDeriv G, h ≤ 6 * D.peak + 7 ∧ tri h ≤ (6 * D.peak + 7) ^ 2) ∧
    (∀ D : BlobDeriv G, h ≤ 6 * D.combinedPeak + 7 ∧ tri h ≤ (6 * D.combinedPeak + 7) ^ 2) ∧
    (∃ π_plain : ResConfigProof (pebCNF G),
      π_plain.clauseSpace ≤ 3 ∧ π_plain.length ≤ 3 * tri h + 1) ∧
    (CNF.Unsatisfiable (pebOR2CNF G) ∧ cnfWidth (pebOR2CNF G) ≤ 4 ∧
      (∃ π_or : DAGResProof (pebOR2CNF G), π_or.size ≤ 10 * tri h + 5 ∧ π_or.width ≤ 4) ∧
      (∀ (π : ResConfigProof (pebOR2CNF G)) (s : Nat), OR2SupportWitness π s →
        h ≤ 6 * s + 25 ∧ tri h ≤ (6 * s + 25) ^ 2)) ∧
    (CNF.Unsatisfiable (pebXorCNF G) ∧ cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ π_lin : ResConfigProof (pebXorCNF G),
        π_lin.length ≤ 26 * tri h + 5 ∧ π_lin.maxWidth ≤ 6) ∧
      (∃ π_ceil : ResConfigProof (pebXorCNF G), π_ceil.clauseSpace ≤ 2 * tri h + 2) ∧
      (∀ π : ResConfigProof (pebXorCNF G),
        h ≤ 6 * π.clauseSpace + 25 ∧ tri h ≤ (6 * π.clauseSpace + 25) ^ 2) ∧
      (∀ π : ResSpaceProof (pebXorCNF G),
        h ≤ 6 * resClauseSpace π + 25 ∧ tri h ≤ (6 * resClauseSpace π + 25) ^ 2)) := by
  intro G
  obtain ⟨htri, hlcfg, hblob⟩ := lConfig_pyramid_lower_bound h hh
  have hceil := every_unsat_cnf_refutable_in_linear_clause_space (pebXorCNF_unsat G)
  refine ⟨htri, hlcfg, hblob, (pebCNF_const_clauseSpace G).1,
    ⟨pebOR2CNF_unsat G, cnfWidth_pebOR2CNF_le_4 G, pebOR2CNF_dagRes_linear_const_width G,
      fun π s W => by
        obtain ⟨⟨D, hD⟩, _⟩ := pebOR2CNF_to_lConfigDeriv_of_support W
        have h1 : h ≤ 6 * s + 25 := by have := (hlcfg D).1; omega
        exact ⟨h1, le_trans htri.2 (Nat.pow_le_pow_left h1 2)⟩⟩,
    ⟨pebXorCNF_unsat G, cnfWidth_pebXorCNF_le_6 G, pebXorCNF_linear_length_const_width G,
      ⟨hceil.1, hceil.2⟩,
      fun π => by
        obtain ⟨⟨D, hD⟩, _⟩ := pebXorCNF_resConfig_to_lConfigDeriv π
        have h1 : h ≤ 6 * π.clauseSpace + 25 := by have := (hlcfg D).1; omega
        exact ⟨h1, le_trans htri.2 (Nat.pow_le_pow_left h1 2)⟩,
      fun π => by
        obtain ⟨⟨D, hD⟩, _⟩ := pebXorCNF_resSpace_to_lConfigDeriv π
        have h1 : h ≤ 6 * resClauseSpace π + 25 := by have := (hlcfg D).1; omega
        exact ⟨h1, le_trans htri.2 (Nat.pow_le_pow_left h1 2)⟩⟩⟩

/-- **Unconditional Complete Binary-Tree `Ω(log N)` Separation via `LConfigDeriv`
(`unconditional_tree_space_vs_length_via_lConfig`):**
on `T_h = treePebDAG h hh` (`h ≥ 2`, `N = 2 ^ h - 1` vertices):
1. Every `LConfigDeriv T_h` satisfies `h / 2 + 2 ≤ D.peak` and every `BlobDeriv T_h` satisfies
   `h / 2 + 2 ≤ D.combinedPeak`;
2. Unsubstituted `pebCNF T_h` collapses to clause space `≤ 3`;
3. Every `OR2SupportWitness π s` refutation of `pebOR2CNF T_h` satisfies `h / 2 ≤ s + 1`;
4. `pebXorCNF T_h` has linear length (`≤ 26 * N + 5`) and width `≤ 6`, yet every `ResConfigProof`
   and `ResSpaceProof` requires `h / 2 ≤ clauseSpace + 1` (`Ω(log N)`). -/
theorem unconditional_tree_space_vs_length_via_lConfig (h : Nat) (hh : 1 ≤ h) (hh2 : 2 ≤ h) :
    let G := treePebDAG h hh
    (∀ D : LConfigDeriv G, h / 2 + 2 ≤ D.peak) ∧
    (∀ D : BlobDeriv G, h / 2 + 2 ≤ D.combinedPeak) ∧
    (∃ π_plain : ResConfigProof (pebCNF G),
      π_plain.clauseSpace ≤ 3 ∧ π_plain.length ≤ 3 * (2 ^ h - 1) + 1) ∧
    (CNF.Unsatisfiable (pebOR2CNF G) ∧ cnfWidth (pebOR2CNF G) ≤ 4 ∧
      (∃ π_or : DAGResProof (pebOR2CNF G),
        π_or.size ≤ 10 * (2 ^ h - 1) + 5 ∧ π_or.width ≤ 4) ∧
      (∀ (π : ResConfigProof (pebOR2CNF G)) (s : Nat), OR2SupportWitness π s →
        h / 2 ≤ s + 1)) ∧
    (CNF.Unsatisfiable (pebXorCNF G) ∧ cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ π_lin : ResConfigProof (pebXorCNF G),
        π_lin.length ≤ 26 * (2 ^ h - 1) + 5 ∧ π_lin.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G), h / 2 ≤ π.clauseSpace + 1) ∧
      (∀ π : ResSpaceProof (pebXorCNF G), h / 2 ≤ resClauseSpace π + 1)) := by
  intro G
  have hbw : h / 2 + 2 ≤ bwPebCost G := bwPeb_tree_lower_bound h hh hh2
  refine ⟨fun D => le_trans hbw (lConfig_cost_ge_bwPeb D),
    fun D => le_trans hbw (blobDeriv_cost_ge_bwPeb D).1,
    (pebCNF_const_clauseSpace G).1,
    ⟨pebOR2CNF_unsat G, cnfWidth_pebOR2CNF_le_4 G, pebOR2CNF_dagRes_linear_const_width G,
      fun π s W => by
        obtain ⟨_, hcost⟩ := pebOR2CNF_to_lConfigDeriv_of_support W
        omega⟩,
    ⟨pebXorCNF_unsat G, cnfWidth_pebXorCNF_le_6 G, pebXorCNF_linear_length_const_width G,
      fun π => by
        obtain ⟨_, hcost⟩ := pebXorCNF_resConfig_to_lConfigDeriv π
        omega,
      fun π => by
        obtain ⟨_, hcost⟩ := pebXorCNF_resSpace_to_lConfigDeriv π
        omega⟩⟩

/-! ## Section 2: Black Pebbling Implies Black–White Pebbling (`bwPebCost_le_of_blackPebblable`) -/

private def removeBlackList {G : PebDAG} :
    Finset (Fin G.numVerts) → List (Fin G.numVerts) → List (BWPebConfig G)
  | _, [] => []
  | B, v :: vs =>
      let B' := B.erase v
      ⟨B', ∅⟩ :: removeBlackList B' vs

private theorem removeBlackList_spec {G : PebDAG} :
    ∀ (vs : List (Fin G.numVerts)) (B : Finset (Fin G.numVerts)),
      BWPebValidSeq G (⟨B, ∅⟩ :: removeBlackList B vs) ∧
      (⟨B, ∅⟩ :: removeBlackList B vs).getLast (by simp) = ⟨B \ vs.toFinset, ∅⟩ ∧
      ∀ c ∈ ⟨B, ∅⟩ :: removeBlackList B vs, c.card ≤ B.card := by
  intro vs
  induction vs with
  | nil =>
    intro B
    refine ⟨fun _ hi => by simp [removeBlackList] at hi, by simp [removeBlackList], fun c hc => ?_⟩
    simp only [removeBlackList, List.mem_singleton] at hc
    rw [hc]; simp [BWPebConfig.card, BWPebConfig.pebbles]
  | cons v vs ih =>
    intro B
    obtain ⟨hv_r, hlast_r, hcard_r⟩ := ih (B.erase v)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact BWPebStep.removeBlack v
      | succ j => exact hv_r j (by simpa [removeBlackList] using hi)
    · have hne : removeBlackList B (v :: vs) ≠ [] := by simp [removeBlackList]
      rw [List.getLast_cons hne]
      have hgl := hlast_r
      simp only [removeBlackList] at hgl ⊢
      rw [hgl]
      congr 1
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]; tauto
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp [BWPebConfig.card, BWPebConfig.pebbles]
      · change c ∈ ⟨B.erase v, ∅⟩ :: removeBlackList (B.erase v) vs at hc'
        exact le_trans (hcard_r c hc') (Finset.card_le_card (Finset.erase_subset v B))

private theorem bwValidSeq_append_concat {G : PebDAG} {c0 c1 : BWPebConfig G}
    {xs ys : List (BWPebConfig G)} (hv1 : BWPebValidSeq G (c0 :: xs))
    (hlast1 : (c0 :: xs).getLast (by simp) = c1) (hv2 : BWPebValidSeq G (c1 :: ys)) :
    BWPebValidSeq G (c0 :: (xs ++ ys)) ∧
    (c0 :: (xs ++ ys)).getLast (by simp) = (c1 :: ys).getLast (by simp) ∧
    ∀ c ∈ c0 :: (xs ++ ys), c ∈ c0 :: xs ∨ c ∈ c1 :: ys := by
  have hval : BWPebValidSeq G (c0 :: (xs ++ ys)) := by
    let zs := c0 :: (xs ++ ys)
    let l1 := c0 :: xs
    let l2 := c1 :: ys
    change BWPebValidSeq G zs
    intro i hi
    have hlen : zs.length = l1.length + ys.length := by simp [zs, l1]; omega
    by_cases hlt : i + 1 < l1.length
    · have h1 : zs[i]'(Nat.lt_of_succ_lt hi) = l1[i]'(Nat.lt_of_succ_lt hlt) := by
        cases i with
        | zero => rfl
        | succ k => simp [zs, l1, List.getElem_append_left (by simp [l1] at hlt; omega : k < xs.length)]
      have h2 : zs[i + 1]'hi = l1[i + 1]'hlt := by
        simp [zs, l1, List.getElem_append_left (by simp [l1] at hlt; omega : i < xs.length)]
      rw [h1, h2]; exact hv1 i hlt
    · by_cases heq : i + 1 = l1.length
      · have h1 : zs[i]'(Nat.lt_of_succ_lt hi) = c1 := by
          have hgl : l1[l1.length - 1]'(by simp [l1]) = c1 := by
            rw [← List.getLast_eq_getElem]; exact hlast1
          have hi_eq : i = l1.length - 1 := by omega
          cases i with
          | zero =>
            simp only [l1, List.length_cons] at heq
            have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil; simpa [zs] using hlast1
          | succ k =>
            have hk_lt : k < xs.length := by simp [l1] at heq; omega
            have hlhs : zs[k + 1]'(Nat.lt_of_succ_lt hi) = xs[k]'hk_lt := by
              simp [zs, List.getElem_append_left hk_lt]
            rw [hlhs]
            have hkx : k + 1 = l1.length - 1 := by simp [l1] at heq ⊢; omega
            have hgl' : l1[k + 1]'(by simp [l1]; omega) = c1 := by simpa [hkx] using hgl
            simpa [l1] using hgl'
        have h2 : zs[i + 1]'hi = l2[1]'(by simp [zs, l1, l2] at hi heq ⊢; omega) := by
          have hidx : i = xs.length := by simp [l1] at heq; omega
          simp [zs, l2, List.getElem_append_right (by omega : xs.length ≤ i), hidx]
        rw [h1, h2]
        exact hv2 0 (by simp [zs, l1] at hi heq ⊢; omega)
      · have hge : l1.length ≤ i := by omega
        let j := i - xs.length
        have hj1 : j + 1 < l2.length := by
          simp only [zs, l1, l2, List.length_cons, List.length_append] at hi hge ⊢
          dsimp [j]; omega
        have h1 : zs[i]'(Nat.lt_of_succ_lt hi) = l2[j]'(Nat.lt_of_succ_lt hj1) := by
          cases i with
          | zero => simp [l1] at hge
          | succ k =>
            have hk : xs.length ≤ k := by simp [l1] at hge; omega
            have hjk : j = (k - xs.length) + 1 := by dsimp [j]; omega
            simp only [zs, l2, List.getElem_cons_succ, List.getElem_append_right hk, hjk]
        have h2 : zs[i + 1]'hi = l2[j + 1]'hj1 := by
          have hi_ge : xs.length ≤ i := by simp [l1] at hge; omega
          have hsub : i - xs.length = j := rfl
          simp only [zs, l2, List.getElem_cons_succ, List.getElem_append_right hi_ge, hsub]
        rw [h1, h2]; exact hv2 j hj1
  refine ⟨hval, ?_, ?_⟩
  · cases ys with
    | nil => simpa using hlast1
    | cons y ys' =>
      have hne1 : xs ++ y :: ys' ≠ [] := by simp
      have hne2 : y :: ys' ≠ [] := by simp
      rw [List.getLast_cons hne1, List.getLast_append_of_ne_nil hne1, List.getLast_cons hne2]
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hxy
    · exact Or.inl List.mem_cons_self
    · rcases List.mem_append.mp hxy with hx | hy
      · exact Or.inl (List.mem_cons_of_mem _ hx)
      · exact Or.inr (List.mem_cons_of_mem _ hy)

private theorem foldl_max_le_bw {G : PebDAG} (cfgs : List (BWPebConfig G)) (M : Nat)
    (h : ∀ c ∈ cfgs, c.card ≤ M) :
    cfgs.foldl (fun acc c => max acc c.card) 0 ≤ M := by
  have hgen : ∀ (xs : List (BWPebConfig G)) (a : Nat), a ≤ M → (∀ c ∈ xs, c.card ≤ M) →
      xs.foldl (fun acc c => max acc c.card) a ≤ M := by
    intro xs; induction xs with
    | nil => intro a ha _; exact ha
    | cons x xs ih =>
      intro a ha hall
      exact ih (max a x.card) (max_le ha (hall x List.mem_cons_self))
        (fun c hc => hall c (List.mem_cons_of_mem _ hc))
  exact hgen cfgs 0 (Nat.zero_le M) h

/-- **Black Pebbling Compiles to Black–White Pebbling (`blackPebTrace_to_bwPebTrace`):**
every black pebbling trace `tr : BlackPebTrace G s` compiles choice-freely into a complete
black–white pebbling trace of `G` with peak pebble count at most `s + 1`. -/
def blackPebTrace_to_bwPebTrace {G : PebDAG} {s : Nat} (tr : BlackPebTrace G s) :
    { bw : BWPebTrace G // bw.peak ≤ s + 1 } := by
  have hcfg_le : ∀ (i : Nat) (hi : i < tr.configs.length),
      (tr.configs[i]'hi).toFinset.card ≤ s + 1 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : tr.configs[0]'hi = [] := by
        rw [← List.head_eq_getElem_zero]; exact tr.init_nil
      rw [h0]; simp
    | succ k ih =>
      intro hi
      have hprev := ih (Nat.lt_of_succ_lt hi)
      match tr.steps_valid k hi with
      | .del hsub =>
        have hfs : (tr.configs[k + 1]'hi).toFinset ⊆ (tr.configs[k]'(Nat.lt_of_succ_lt hi)).toFinset :=
          fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
        exact le_trans (Finset.card_le_card hfs) hprev
      | .place v hlen hsub _ =>
        have hfs : (tr.configs[k + 1]'hi).toFinset ⊆
            insert v (tr.configs[k]'(Nat.lt_of_succ_lt hi)).toFinset := fun x hx => by
          rcases hsub x (List.mem_toFinset.mp hx) with rfl | hm
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm)
        have hc1 : (tr.configs[k]'(Nat.lt_of_succ_lt hi)).toFinset.card ≤ s :=
          le_trans (List.toFinset_card_le _) hlen
        exact le_trans (Finset.card_le_card hfs) (le_trans (Finset.card_insert_le _ _) (by omega))
  have hstep_sim : ∀ (i : Nat) (hi : i + 1 < tr.configs.length),
      let B0 := (tr.configs[i]'(Nat.lt_of_succ_lt hi)).toFinset
      let B1 := (tr.configs[i + 1]'hi).toFinset
      { tail : List (BWPebConfig G) //
        BWPebValidSeq G (⟨B0, ∅⟩ :: tail) ∧
        (⟨B0, ∅⟩ :: tail).getLast (by simp) = ⟨B1, ∅⟩ ∧
        ∀ c ∈ ⟨B0, ∅⟩ :: tail, c.card ≤ s + 1 } := by
    intro i hi
    let B0 := (tr.configs[i]'(Nat.lt_of_succ_lt hi)).toFinset
    let B1 := (tr.configs[i + 1]'hi).toFinset
    have hB0_le : B0.card ≤ s + 1 := hcfg_le i (Nat.lt_of_succ_lt hi)
    match tr.steps_valid i hi with
    | .del hsub =>
      have hB1_sub : B1 ⊆ B0 := fun x hx =>
        List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
      let delList := (List.finRange G.numVerts).filter (fun x => decide (x ∈ B0 \ B1))
      have hdel_fs : delList.toFinset = B0 \ B1 := by
        ext x; simp [delList, List.mem_toFinset, List.mem_filter, List.mem_finRange]
      obtain ⟨hv, hlast, hcard⟩ := removeBlackList_spec delList B0
      have hdiff : B0 \ delList.toFinset = B1 := by
        rw [hdel_fs]; ext x; simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨hx0, hnot⟩ => by by_contra hx1; exact hnot ⟨hx0, hx1⟩,
          fun hx1 => ⟨hB1_sub hx1, fun h => h.2 hx1⟩⟩
      exact ⟨removeBlackList B0 delList, hv, by rw [hlast, hdiff],
        fun c hc => le_trans (hcard c hc) hB0_le⟩
    | .place v hlen hsub hpars =>
      let Bmid := insert v B0
      have hB1_sub : B1 ⊆ Bmid := fun x hx => by
        rcases hsub x (List.mem_toFinset.mp hx) with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm)
      have hBmid_le : Bmid.card ≤ s + 1 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (List.toFinset_card_le _) hlen) 1)
      have hp_bw : (⟨B0, ∅⟩ : BWPebConfig G).ParentsPebbled v := fun u w hp => by
        obtain ⟨hu, hw⟩ := hpars u w hp
        exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr hu),
               Finset.mem_union_left _ (List.mem_toFinset.mpr hw)⟩
      let delList := (List.finRange G.numVerts).filter (fun x => decide (x ∈ Bmid \ B1))
      have hdel_fs : delList.toFinset = Bmid \ B1 := by
        ext x; simp [delList, List.mem_toFinset, List.mem_filter, List.mem_finRange]
      obtain ⟨hv2, hlast2, hcard2⟩ := removeBlackList_spec delList Bmid
      have hdiff : Bmid \ delList.toFinset = B1 := by
        rw [hdel_fs]; ext x; simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨hxm, hnot⟩ => by by_contra hx1; exact hnot ⟨hxm, hx1⟩,
          fun hx1 => ⟨hB1_sub hx1, fun h => h.2 hx1⟩⟩
      have hv1 : BWPebValidSeq G [⟨B0, ∅⟩, ⟨Bmid, ∅⟩] := fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact BWPebStep.placeBlack v hp_bw
      obtain ⟨hvc, hlc, hmc⟩ := bwValidSeq_append_concat (c1 := ⟨Bmid, ∅⟩) hv1 rfl hv2
      refine ⟨[⟨Bmid, ∅⟩] ++ removeBlackList Bmid delList, hvc, by rw [hlc, hlast2, hdiff],
        fun c hc => ?_⟩
      rcases hmc c hc with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · simpa [BWPebConfig.card, BWPebConfig.pebbles] using hB0_le
        · simpa [BWPebConfig.card, BWPebConfig.pebbles] using hBmid_le
      · exact le_trans (hcard2 c h2) hBmid_le
  have hpos : 0 < tr.configs.length := List.length_pos_of_ne_nil tr.nonempty
  have h0_eq : (tr.configs[0]'hpos).toFinset = ∅ := by
    have h0 : tr.configs[0]'hpos = [] := by rw [← List.head_eq_getElem_zero]; exact tr.init_nil
    rw [h0]; simp
  let rec buildPrefix : (n : Nat) → (hn : n < tr.configs.length) →
      { tail : List (BWPebConfig G) //
        BWPebValidSeq G (⟨∅, ∅⟩ :: tail) ∧
        (⟨∅, ∅⟩ :: tail).getLast (by simp) = ⟨(tr.configs[n]'hn).toFinset, ∅⟩ ∧
        ∀ c ∈ ⟨∅, ∅⟩ :: tail, c.card ≤ s + 1 }
    | 0, hn =>
      ⟨[], fun _ hi => by simp at hi, by simp [h0_eq], fun c hc => by
        simp only [List.mem_singleton] at hc; rw [hc]; simp [BWPebConfig.card, BWPebConfig.pebbles]⟩
    | n + 1, hn =>
      let prev := buildPrefix n (Nat.lt_of_succ_lt hn)
      let step := hstep_sim n hn
      have hc := bwValidSeq_append_concat prev.2.1 prev.2.2.1 step.2.1
      ⟨prev.1 ++ step.1, hc.1, hc.2.1.trans step.2.2.1,
        fun c hmem => (hc.2.2 c hmem).elim (prev.2.2.2 c) (step.2.2.2 c)⟩
  let lastIdx := tr.configs.length - 1
  have hlast_lt : lastIdx < tr.configs.length := Nat.sub_lt hpos Nat.zero_lt_one
  let pref := buildPrefix lastIdx hlast_lt
  let Blast := (tr.configs[lastIdx]'hlast_lt).toFinset
  have hsink_last : G.sink ∈ Blast := by
    have hgl : tr.configs[lastIdx]'hlast_lt = tr.configs.getLast tr.nonempty :=
      (List.getLast_eq_getElem tr.nonempty).symm
    exact List.mem_toFinset.mpr (hgl.symm ▸ tr.sink_final)
  let clearList := (List.finRange G.numVerts).filter (fun x => decide (x ∈ Blast))
  have hclear_fs : clearList.toFinset = Blast := by
    ext x; simp [clearList, List.mem_toFinset, List.mem_filter, List.mem_finRange]
  obtain ⟨hv_cl, hlast_cl, hcard_cl⟩ := removeBlackList_spec clearList Blast
  obtain ⟨hv_all, hlast_all, hmem_all⟩ := bwValidSeq_append_concat pref.2.1 pref.2.2.1 hv_cl
  let cfgs : List (BWPebConfig G) := ⟨∅, ∅⟩ :: (pref.1 ++ removeBlackList Blast clearList)
  have hsink_mem : ⟨Blast, ∅⟩ ∈ cfgs := by
    have hgl : (⟨Blast, ∅⟩ : BWPebConfig G) ∈ ⟨∅, ∅⟩ :: pref.1 := by
      have hm := List.getLast_mem (l := (⟨∅, ∅⟩ : BWPebConfig G) :: pref.1) (by simp)
      rw [pref.2.2.1] at hm; exact hm
    rcases List.mem_cons.mp hgl with h0 | h1
    · rw [List.mem_cons]; exact Or.inl h0
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
  have htr_sink : ∃ (i : Nat) (hi : i < cfgs.length), G.sink ∈ (cfgs[i]'hi).pebbles := by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hsink_mem
    exact ⟨i, hi, by rw [heq]; exact Finset.mem_union_left _ hsink_last⟩
  have hpeak_all : ∀ c ∈ cfgs, c.card ≤ s + 1 := fun c hc =>
    (hmem_all c hc).elim (pref.2.2.2 c) (fun h => le_trans (hcard_cl c h) (hcfg_le lastIdx hlast_lt))
  let bw : BWPebTrace G := {
    cfgs := cfgs
    hnonempty := by simp [cfgs]
    hstart := rfl
    hend := by
      have hne : cfgs ≠ [] := by simp [cfgs]
      have hgl : cfgs[cfgs.length - 1]'(Nat.sub_lt (by simp [cfgs]) Nat.zero_lt_one) =
          cfgs.getLast hne := (List.getLast_eq_getElem hne).symm
      rw [hgl, hlast_all, hlast_cl, hclear_fs, Finset.sdiff_self]
    hsteps := hv_all
    hsink := htr_sink
  }
  exact ⟨bw, foldl_max_le_bw cfgs (s + 1) hpeak_all⟩

/-- **Black–White vs. Black Pebbling Price (`bwPebCost_le_of_blackPebblable`):**
every black-pebblable DAG with `s` pebbles satisfies `bwPebCost G ≤ s + 1`. -/
theorem bwPebCost_le_of_blackPebblable {G : PebDAG} {s : Nat} (h : BlackPebblable G s) :
    bwPebCost G ≤ s + 1 := by
  obtain ⟨tr⟩ := h
  let r := blackPebTrace_to_bwPebTrace tr
  exact Nat.sInf_le ⟨r.1, r.2⟩

/-! ## Section 3: Parametric Near-Optimal `Ω(N / log N)` Separation (`HardBWPebFamily`) -/

/-- **Gilbert–Tarjan / Paul–Tarjan–Celoni Black–White Pebbling Hardness Interface
(`HardBWPebFamily`):**
a family `G m` of fan-in-`2` pebbling DAGs of linear size (`m ≤ (G m).numVerts ≤ sizeConst * (m + 1)`)
whose black–white pebbling price is `Ω(m / log m)`:
`m ≤ pebConst * (bwPebCost (G m) + 1) * (Nat.log 2 m + 1)`.

This structure records the Gilbert–Tarjan (1978) / Paul–Tarjan–Celoni (1977) hard-to-pebble DAG
family as an explicit hypothesis interface (no superconcentrator DAG is constructed in this
development). -/
structure HardBWPebFamily where
  -- DAG of index `m`.
  G : Nat → PebDAG
  -- Linear-size constant.
  sizeConst : Nat
  -- Black–white pebbling lower-bound constant.
  pebConst : Nat
  -- Linear size upper bound.
  size_le : ∀ m, (G m).numVerts ≤ sizeConst * (m + 1)
  -- Size lower bound.
  size_ge : ∀ m, m ≤ (G m).numVerts
  -- Black–white pebbling price `Ω(m / log m)`.
  bwPeb_lb : ∀ m, m ≤ pebConst * (bwPebCost (G m) + 1) * (Nat.log 2 m + 1)

/-- Every `HardBWPebFamily` automatically induces a `HardBlackPebblingFamily`
(`BSIWGraphPebblingHardDAGCore`) with constant `2 * H.pebConst`, since black–white pebbling cost
never exceeds black pebbling cost `+ 1`. -/
def HardBWPebFamily.toHardBlackPebblingFamily (H : HardBWPebFamily) :
    HardBlackPebblingFamily where
  G := H.G
  sizeConst := H.sizeConst
  pebConst := 2 * H.pebConst
  size_le := H.size_le
  size_ge := H.size_ge
  peb_lb := fun m s hs => by
    have hbw : bwPebCost (H.G m) ≤ s + 1 := bwPebCost_le_of_blackPebblable hs
    have hlb := H.bwPeb_lb m
    have h1 : H.pebConst * (bwPebCost (H.G m) + 1) ≤ (2 * H.pebConst) * (s + 1) := by
      have h2 : bwPebCost (H.G m) + 1 ≤ 2 * (s + 1) := by omega
      calc H.pebConst * (bwPebCost (H.G m) + 1)
          ≤ H.pebConst * (2 * (s + 1)) := Nat.mul_le_mul_left H.pebConst h2
        _ = (2 * H.pebConst) * (s + 1) := by ring
    exact le_trans hlb (Nat.mul_le_mul_right (Nat.log 2 m + 1) h1)

/-- **Near-Optimal `Ω(N / log N)` Clause-Space vs. Linear-Length Separation
(`near_optimal_space_vs_length_separation_of_hardBWPebFamily`):**
given ANY `HardBWPebFamily` `H` and any `m : Nat`, letting `G := H.G m`
(`m ≤ G.numVerts ≤ H.sizeConst * (m + 1)`):
1. `pebXorCNF G` is an unsatisfiable `6`-CNF on `2 * G.numVerts` variables with linear-length,
   constant-width refutations (`length ≤ 26 * G.numVerts + 5`, `width ≤ 6`) and universal linear
   clause-space upper bound (`≤ 2 * G.numVerts + 2`);
2. Every `ResConfigProof (pebXorCNF G)` and `ResSpaceProof (pebXorCNF G)` requires near-optimal
   `Ω(m / log m) = Ω(N / log N)` clause space:
   `m ≤ H.pebConst * (clauseSpace + 4) * (Nat.log 2 m + 1)`;
3. Every `LConfigDeriv G`, `BlobDeriv G`, and `OR2SupportWitness π s` refutation of `pebOR2CNF G`
   obeys the same `Ω(m / log m)` lower bound;
4. Alongside, `pebOR2CNF G` is an unsatisfiable `4`-CNF with linear size `≤ 10 * G.numVerts + 5`
   and width `≤ 4`, while unsubstituted `pebCNF G` collapses to constant clause space `≤ 3`. -/
theorem near_optimal_space_vs_length_separation_of_hardBWPebFamily
    (H : HardBWPebFamily) (m : Nat) :
    let G := H.G m
    (m ≤ G.numVerts ∧ G.numVerts ≤ H.sizeConst * (m + 1)) ∧
    (CNF.Unsatisfiable (pebXorCNF G) ∧ cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ π_lin : ResConfigProof (pebXorCNF G),
        π_lin.length ≤ 26 * G.numVerts + 5 ∧ π_lin.maxWidth ≤ 6) ∧
      (∃ π_ceil : ResConfigProof (pebXorCNF G), π_ceil.clauseSpace ≤ 2 * G.numVerts + 2) ∧
      (∀ π : ResConfigProof (pebXorCNF G),
        m ≤ H.pebConst * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
      (∀ π : ResSpaceProof (pebXorCNF G),
        m ≤ H.pebConst * (resClauseSpace π + 4) * (Nat.log 2 m + 1))) ∧
    ((∀ D : LConfigDeriv G, m ≤ H.pebConst * (D.peak + 1) * (Nat.log 2 m + 1)) ∧
      (∀ D : BlobDeriv G, m ≤ H.pebConst * (D.combinedPeak + 1) * (Nat.log 2 m + 1))) ∧
    (CNF.Unsatisfiable (pebOR2CNF G) ∧ cnfWidth (pebOR2CNF G) ≤ 4 ∧
      (∃ π_or : DAGResProof (pebOR2CNF G),
        π_or.size ≤ 10 * G.numVerts + 5 ∧ π_or.width ≤ 4) ∧
      (∀ (π : ResConfigProof (pebOR2CNF G)) (s : Nat), OR2SupportWitness π s →
        m ≤ H.pebConst * (s + 4) * (Nat.log 2 m + 1))) ∧
    (∃ π_plain : ResConfigProof (pebCNF G),
      π_plain.clauseSpace ≤ 3 ∧ π_plain.length ≤ 3 * G.numVerts + 1) := by
  intro G
  have hlb : m ≤ H.pebConst * (bwPebCost G + 1) * (Nat.log 2 m + 1) := H.bwPeb_lb m
  have hceil := every_unsat_cnf_refutable_in_linear_clause_space (pebXorCNF_unsat G)
  have hmono : ∀ {a b : Nat}, bwPebCost G ≤ a → a + 1 ≤ b →
      m ≤ H.pebConst * b * (Nat.log 2 m + 1) := fun h1 h2 =>
    le_trans hlb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  refine ⟨⟨H.size_ge m, H.size_le m⟩,
    ⟨pebXorCNF_unsat G, cnfWidth_pebXorCNF_le_6 G, pebXorCNF_linear_length_const_width G,
      ⟨hceil.1, hceil.2⟩,
      fun π => hmono (pebXorCNF_resConfig_to_lConfigDeriv π).2 le_rfl,
      fun π => hmono (pebXorCNF_resSpace_to_lConfigDeriv π).2 le_rfl⟩,
    ⟨fun D => hmono (lConfig_cost_ge_bwPeb D) le_rfl,
      fun D => hmono (blobDeriv_cost_ge_bwPeb D).1 le_rfl⟩,
    ⟨pebOR2CNF_unsat G, cnfWidth_pebOR2CNF_le_4 G, pebOR2CNF_dagRes_linear_const_width G,
      fun _ _ W => hmono (pebOR2CNF_to_lConfigDeriv_of_support W).2 le_rfl⟩,
    (pebCNF_const_clauseSpace G).1⟩

/-- **Nordström–Håstad Space-vs-Length Separation Landscape
(`nordstrom_hastad_separation_landscape`):**
bundles side by side:
1. Unconditional `Ω(√N)` pyramid and `Ω(log N)` binary-tree separations via `LConfigDeriv`;
2. Parametric near-optimal `Ω(N / log N)` separation from any `HardBWPebFamily`;
3. Universal `≤ n + 2` linear clause-space upper bound for every unsatisfiable `CNF n`;
4. Valiant depth reduction (`pebDAG_valiant_depth_reduction`) and black-to-BW pebbling bridge. -/
theorem nordstrom_hastad_separation_landscape :
    (∀ (h : Nat) (hh : 1 ≤ h),
      (∀ π : ResConfigProof (pebXorCNF (pyrPebDAG h hh)),
        h ≤ 6 * π.clauseSpace + 25 ∧ tri h ≤ (6 * π.clauseSpace + 25) ^ 2) ∧
      (∃ π_lin : ResConfigProof (pebXorCNF (pyrPebDAG h hh)),
        π_lin.length ≤ 26 * tri h + 5 ∧ π_lin.maxWidth ≤ 6)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h), 2 ≤ h →
      (∀ π : ResConfigProof (pebXorCNF (treePebDAG h hh)), h / 2 ≤ π.clauseSpace + 1) ∧
      (∃ π_lin : ResConfigProof (pebXorCNF (treePebDAG h hh)),
        π_lin.length ≤ 26 * (2 ^ h - 1) + 5 ∧ π_lin.maxWidth ≤ 6)) ∧
    (∀ (H : HardBWPebFamily) (m : Nat),
      let G := H.G m
      (∃ π_lin : ResConfigProof (pebXorCNF G),
        π_lin.length ≤ 26 * G.numVerts + 5 ∧ π_lin.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G),
        m ≤ H.pebConst * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
      (∀ π : ResSpaceProof (pebXorCNF G),
        m ≤ H.pebConst * (resClauseSpace π + 4) * (Nat.log 2 m + 1))) ∧
    (∀ {n : Nat} {cnf : CNF n}, CNF.Unsatisfiable cnf →
      ∃ π : ResConfigProof cnf, π.clauseSpace ≤ n + 2) ∧
    (∀ (G : PebDAG) (r : Nat), G.numVerts ≤ 2 ^ r → ∀ s ≤ r,
      ∃ (K : Finset Nat) (ht : Nat → Nat),
        K.card * (r - s + 1) ≤ 2 * s * G.numVerts ∧
          IsCutHeight (pebToIdxDAG G) K (2 ^ (r - s)) ht) := by
  refine ⟨fun h hh => ?_, fun h hh hh2 => ?_, fun H m => ?_, fun hunsat => ?_,
    fun G r hN s hs => pebDAG_valiant_depth_reduction G r hN s hs⟩
  · have hp := unconditional_pyramid_space_vs_length_via_lConfig h hh
    exact ⟨hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩
  · have ht := unconditional_tree_space_vs_length_via_lConfig h hh hh2
    exact ⟨ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.1⟩
  · have hn := near_optimal_space_vs_length_separation_of_hardBWPebFamily H m
    exact ⟨hn.2.1.2.2.1, hn.2.1.2.2.2.2.1, hn.2.1.2.2.2.2.2⟩
  · let r := every_unsat_cnf_refutable_in_linear_clause_space hunsat
    exact ⟨r.1, r.2⟩

end PNP.NordstromHastadNearOptimalSpaceSeparation

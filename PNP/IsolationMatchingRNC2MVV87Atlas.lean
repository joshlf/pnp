/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MVV87IsolationLemmaCore
import PNP.MVV87EdmondsTutteAdjugateCore
import PNP.MVV87RNC2SearchAndSharpnessTheorem
import PNP.Cook85DETInNC2AndTaxonomyTheorem
import PNP.BerkowitzNC2DeterminantCore
import PNP.PerfectMatchingPrincipleCore
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Unified Atlas & Complexity Bridges: Mulmuley–Vazirani–Vazirani (1987) Isolation Lemma & `RNC²` Matching

Assembles the full formalization of Ketan Mulmuley, Umesh V. Vazirani, and Vijay V. Vazirani,
*"Matching is as easy as matrix inversion"*, *Combinatorica* **7**(1):105–113 (1987),
`doi:10.1007/bf02579206` (conference version: *19th ACM STOC '87*, `doi:10.1145/28395.383347`),
and connects it via five live structural bridges to the broader parallel-complexity, algebraic-circuit,
proof-complexity, finite-automata, and complexity-barrier libraries:

1. **Bridge 1 — Cook (1985) `DET ⊆ NC²` Parallel Taxonomy (`PNP.Cook85DETInNC2AndTaxonomyTheorem`):**
   Places MVV's single-call matrix-inversion matching recovery squarely inside `R·DET ⊆ RNC²` via
   `matInv_nc1Equiv_intDet`, `cook85_det_in_nc2`, and `cook85_parallel_taxonomy_chain`.
2. **Bridge 2 — Berkowitz `O(log² n)`-Depth Determinant & Adjugate Circuits (`PNP.BerkowitzNC2DeterminantCore`):**
   Instantiates division-free `O(log² n)`-depth, `O(n^5)`-size Samuelson–Berkowitz algebraic
   circuits (`berkowitzDetCirc ℤ n`, `berkowitzAdjCirc ℤ n j i`) directly on weighted Edmonds and
   Tutte matrices, alongside `det_in_log2_depth_vp` and `detF2_in_NC2`.
3. **Bridge 3 — Perfect Matching Principle & Odd-Parity Unsatisfiability (`PNP.PerfectMatchingPrincipleCore`):**
   Constructs `simpleGraphToTseitin G` for any simple undirected graph `G : Fin n → Fin n → Bool`,
   proves exact satisfiability equivalence `(∃ a, (pmCNF (simpleGraphToTseitin G)).eval a = true) ↔
   (genPerfMatchings G).Nonempty`, and contrasts even-`n` MVV `RNC²` search tractability with
   odd-`n` `pmCNF_unsat`, `pm_f2_linear_ns_refutation`, and `tutteMat_det_eq_zero_of_odd`.
4. **Bridge 4 — Finite-State Fixed-Width Recognition Contrast (`PNP.FiniteAutomata`):**
   Shows that for every fixed graph size `n`, the finite language of bit-encoded bipartite graphs
   having a perfect matching is decided by `PNP.FiniteAutomata.decideWord` and is regular
   (`list_language_regular`), contrasting non-uniform fixed-width finite automata with uniform
   `RNC²` parallel search across all `n`.
5. **Bridge 5 — Grand Barrier & Unconditional Separation Synthesis (`PNP.GrandBarrierSynthesis`):**
   Synthesizes the full MVV (1987) Isolation Lemma + `Matching ∈ RNC²` flagship suite with
   strictly non-legacy unconditional separations and complexity-barrier theorems from
   `PNP.GrandBarrierSynthesis`.
-/

namespace PNP.IsolationMatchingRNC2MVV87Atlas

open scoped BigOperators Matrix
open PNP.MVV87IsolationLemma
open PNP.MVV87EdmondsTutteAdjugate
open PNP.MVV87RNC2SearchAndSharpness
open PNP.Cook85NC1Reducibility
open PNP.Cook85DETEquivalenceWeb
open PNP.Cook85DETInNC2AndTaxonomy
open PNP.BerkowitzNC2Determinant
open PNP.PerfectMatchingPrincipleCore
open PNP.DAGResolutionWidthSize
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — Cook (1985) `DET ⊆ NC²` Parallel Taxonomy -/

/-- **Bridge 1 (`mvv87_cook85_det_nc2_bridge`):**
Places MVV (1987) parallel matching search squarely inside Cook's `R·DET ⊆ RNC²` parallel
hierarchy: `matInvProblem` is `NC¹`-equivalent to `intDetProblem` (`InDET` and `InNC2`), a single
call to `matInvProblem` at polynomial padded dimension `mvvPadDim n = 2 n² + n + 2` recovers the
exact `(adjugate, det)` of both `edmondsMat` and `tutteMat`, and Cook's full taxonomy chain
`NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly` holds unconditionally. -/
theorem mvv87_cook85_det_nc2_bridge :
    NC1Equiv matInvProblem intDetProblem ∧
    InDET matInvProblem ∧
    InNC2 matInvProblem ∧
    (∀ {n : ℕ} (G : Fin n → Fin n → Bool) (wf : Fin (n * n) → Fin (2 * (n * n))),
      let N := mvvPadDim n
      let B := edmondsMat G (unflatWeight (valWeight wf))
      let resB := decodeMatInvOutput N (matInvProblem.eval N
        (encodeIntMat N N (padBlockDiagId (N := N) B)))
      resB.2 = B.det ∧
      ∀ i j : Fin n,
        resB.1 ⟨j.val, lt_of_lt_of_le j.isLt (le_mvvPadDim n)⟩
              ⟨i.val, lt_of_lt_of_le i.isLt (le_mvvPadDim n)⟩ = B.adjugate j i) ∧
    (∀ f, InDET f → InNC2 f) ∧
    (∀ f, InNC2 f → InNC f) ∧
    (∀ f, InNC f → InPPoly f) := by
  have htax := cook85_parallel_taxonomy_chain
  have hm := mvv87_bipartite_and_general_matching_rnc2
  refine ⟨matInv_nc1Equiv_intDet, hm.1.1, hm.1.2, ?_, htax.2.2.2.1, htax.2.2.2.2.1,
    htax.2.2.2.2.2.1⟩
  intro n G wf
  have h := hm.2.1 G wf
  exact ⟨h.1, h.2.1⟩

/-! ## Section 2: Bridge 2 — Berkowitz `O(log² n)`-Depth Algebraic Circuits -/

/-- **Bridge 2 (`mvv87_berkowitz_nc2_circuit_bridge`):**
Connects MVV's weighted Edmonds and Tutte matrices directly to division-free Samuelson–Berkowitz
algebraic circuits (`O(log² n)` depth, `O(n^5)` size) computing both `det` and every `adjugate`
entry over `ℤ`, together with Valiant's `DET ∈ VNC² ⊆ VP` (`det_in_log2_depth_vp`) and Boolean
`DET_{𝔽₂} ∈ NC²` (`detF2_in_NC2`). -/
theorem mvv87_berkowitz_nc2_circuit_bridge :
    (∀ (n : ℕ) (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ),
      (berkowitzDetCirc ℤ n).size ≤ 18 * (n + 2) ^ 5 ∧
      (berkowitzDetCirc ℤ n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      (berkowitzDetCirc ℤ n).evalHom (RingHom.id ℤ) (flattenMat (edmondsMat G w)) =
        (edmondsMat G w).det ∧
      (berkowitzDetCirc ℤ n).evalHom (RingHom.id ℤ) (flattenMat (tutteMat G w)) =
        (tutteMat G w).det ∧
      ∀ i j : Fin n,
        (berkowitzAdjCirc ℤ n j i).size ≤ 29 * (n + 2) ^ 5 ∧
        (berkowitzAdjCirc ℤ n j i).depth ≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
        (berkowitzAdjCirc ℤ n j i).evalHom (RingHom.id ℤ) (flattenMat (edmondsMat G w)) =
          (edmondsMat G w).adjugate j i ∧
        (berkowitzAdjCirc ℤ n j i).evalHom (RingHom.id ℤ) (flattenMat (tutteMat G w)) =
          (tutteMat G w).adjugate j i) ∧
    InVNC2 ℤ (PNP.MultilinearCircuitVsFormulaAtlas.detFamily ℤ) ∧
    InBoolNC2 (fun n => n * n) detF2Bool := by
  refine ⟨fun n G w => ?_, (det_in_log2_depth_vp ℤ).1, detF2_in_NC2⟩
  have hb := mvv87_berkowitz_det_and_adjugate_circuits n
  exact ⟨hb.1, hb.2.1, hb.2.2.1 (edmondsMat G w), hb.2.2.1 (tutteMat G w),
    fun i j => ⟨(hb.2.2.2 i j).1, (hb.2.2.2 i j).2.1,
      (hb.2.2.2 i j).2.2 (edmondsMat G w), (hb.2.2.2 i j).2.2 (tutteMat G w)⟩⟩

/-! ## Section 3: Bridge 3 — Perfect Matching Principle & Odd-Parity Unsatisfiability -/

/-- Canonical list of unordered edges `(u, v)` (`u < v`, `G u v = true`) of a simple graph
`G : Fin n → Fin n → Bool`. -/
def simpleEdgeList {n : ℕ} (G : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if u < v ∧ G u v = true then some (u, v) else none

/-- Membership in `simpleEdgeList G` holds iff `u < v` and `G u v = true`. -/
theorem mem_simpleEdgeList_iff {n : ℕ} (G : Fin n → Fin n → Bool) (p : Fin n × Fin n) :
    p ∈ simpleEdgeList G ↔ p.1 < p.2 ∧ G p.1 p.2 = true := by
  unfold simpleEdgeList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, _, hp⟩
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨v, _, hEq⟩
    by_cases h : u < v ∧ G u v = true
    · simp only [h, and_self, ↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      exact h
    · simp only [h, ↓reduceIte, reduceCtorEq] at hEq
  · rintro ⟨hlt, hG⟩
    refine ⟨p.1, List.mem_finRange p.1, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨p.2, List.mem_finRange p.2, ?_⟩
    simp [hlt, hG]

/-- `simpleEdgeList G` is duplicate-free. -/
theorem simpleEdgeList_nodup {n : ℕ} (G : Fin n → Fin n → Bool) :
    (simpleEdgeList G).Nodup := by
  unfold simpleEdgeList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · refine List.Nodup.filterMap (fun a b c ha hb => ?_) (List.nodup_finRange n)
    by_cases h1 : u < a ∧ G u a = true <;> by_cases h2 : u < b ∧ G u b = true
    · simp only [h1, and_self, ↓reduceIte] at ha
      simp only [h2, and_self, ↓reduceIte] at hb
      have hpair := Option.some.inj (ha.trans hb.symm)
      exact congrArg Prod.snd hpair
    · simp [h2] at hb
    · simp [h1] at ha
    · simp [h1] at ha
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
    intro u₁ u₂ _ _ hne p hp₁ hp₂
    rw [List.mem_filterMap] at hp₁ hp₂
    rcases hp₁ with ⟨v₁, _, h₁⟩
    rcases hp₂ with ⟨v₂, _, h₂⟩
    by_cases hc₁ : u₁ < v₁ ∧ G u₁ v₁ = true
    · simp only [hc₁, and_self, ↓reduceIte, Option.some.injEq] at h₁
      by_cases hc₂ : u₂ < v₂ ∧ G u₂ v₂ = true
      · simp only [hc₂, and_self, ↓reduceIte, Option.some.injEq] at h₂
        have hpair := h₁.trans h₂.symm
        exact hne (congrArg Prod.fst hpair)
      · simp [hc₂] at h₂
    · simp [hc₁] at h₁

/-- Convert any simple graph `G : Fin n → Fin n → Bool` into a `TseitinGraph` on `n` vertices
with one edge variable per canonical unordered edge `(u, v)` (`u < v`, `G u v = true`). -/
def simpleGraphToTseitin {n : ℕ} (G : Fin n → Fin n → Bool) : TseitinGraph where
  numV := n
  numE := (simpleEdgeList G).length
  endpoints := fun e => (simpleEdgeList G).get e
  no_self_loop := fun e => by
    have hmem : (simpleEdgeList G).get e ∈ simpleEdgeList G := List.get_mem _ _
    have hlt := ((mem_simpleEdgeList_iff G _).mp hmem).1
    exact ne_of_lt hlt

/-- **Exact Satisfiability Equivalence (`simpleGraphToTseitin_pmCNF_sat_iff`):**
For any simple undirected graph `G : Fin n → Fin n → Bool`, the proof-complexity Perfect Matching
Principle formula `pmCNF (simpleGraphToTseitin G)` is satisfiable if and only if `G` has a
general-graph perfect matching in `genPerfMatchings G`. -/
theorem simpleGraphToTseitin_pmCNF_sat_iff {n : ℕ} {G : Fin n → Fin n → Bool}
    (hG : IsSimpleGraph G) :
    (∃ a, (pmCNF (simpleGraphToTseitin G)).eval a = true) ↔ (genPerfMatchings G).Nonempty := by
  rw [pmCNF_sat_iff]
  constructor
  · rintro ⟨a, ha⟩
    have hex : ∀ v : Fin n, ∃ e : Fin (simpleGraphToTseitin G).numE,
        e ∈ incEdges (simpleGraphToTseitin G) v ∧ a e = true ∧
        ∀ e' ∈ incEdges (simpleGraphToTseitin G) v, a e' = true → e' = e := ha
    let edgeOf : Fin n → Fin (simpleGraphToTseitin G).numE := fun v => Classical.choose (hex v)
    have hedge_inc : ∀ v, edgeOf v ∈ incEdges (simpleGraphToTseitin G) v :=
      fun v => (Classical.choose_spec (hex v)).1
    have hedge_true : ∀ v, a (edgeOf v) = true := fun v => (Classical.choose_spec (hex v)).2.1
    have hedge_uniq : ∀ v e', e' ∈ incEdges (simpleGraphToTseitin G) v → a e' = true → e' = edgeOf v :=
      fun v => (Classical.choose_spec (hex v)).2.2
    let ep : Fin (simpleGraphToTseitin G).numE → Fin n × Fin n :=
      fun e => (simpleEdgeList G).get e
    have hep_eq : ∀ e, (simpleGraphToTseitin G).endpoints e = ep e := fun _ => rfl
    have hmem_inc : ∀ (v : Fin n) (e : Fin (simpleGraphToTseitin G).numE),
        e ∈ incEdges (simpleGraphToTseitin G) v ↔ (ep e).1 = v ∨ (ep e).2 = v :=
      fun v e => mem_incEdges_iff (G := simpleGraphToTseitin G) (v := v) (e := e)
    have hnl : ∀ e, (ep e).1 ≠ (ep e).2 := fun e => (simpleGraphToTseitin G).no_self_loop e
    let partner : Fin n → Fin n := fun v =>
      let p := ep (edgeOf v)
      if p.1 = v then p.2 else p.1
    have hpartner_ne : ∀ v, partner v ≠ v := by
      intro v
      have hinc := (hmem_inc v (edgeOf v)).mp (hedge_inc v)
      dsimp only [partner]
      rcases hinc with h1 | h2
      · simp only [h1, ↓reduceIte]
        simpa [h1] using (hnl (edgeOf v)).symm
      · by_cases h1 : (ep (edgeOf v)).1 = v
        · exact (hnl (edgeOf v) (h1.trans h2.symm)).elim
        · simp only [h1, ↓reduceIte]; exact h1
    have hedge_partner : ∀ v, edgeOf (partner v) = edgeOf v := by
      intro v
      have hinc_v := (hmem_inc v (edgeOf v)).mp (hedge_inc v)
      have hinc_pv : edgeOf v ∈ incEdges (simpleGraphToTseitin G) (partner v) := by
        rw [hmem_inc]
        dsimp only [partner]
        rcases hinc_v with h1 | h2
        · simp [h1]
        · by_cases h1 : (ep (edgeOf v)).1 = v
          · simp [h1]
          · simp [h1]
      exact (hedge_uniq (partner v) (edgeOf v) hinc_pv (hedge_true v)).symm
    have hpartner_inv : ∀ v, partner (partner v) = v := by
      intro v
      have hinc_v := (hmem_inc v (edgeOf v)).mp (hedge_inc v)
      dsimp only [partner]
      rw [hedge_partner v]
      rcases hinc_v with h1 | h2
      · have hne : (ep (edgeOf v)).1 ≠ (ep (edgeOf v)).2 := hnl (edgeOf v)
        simp only [h1, ↓reduceIte]
        have hne' : ¬ (v = (ep (edgeOf v)).2) := by simpa [h1] using hne
        simp only [hne', ↓reduceIte]
      · by_cases h1 : (ep (edgeOf v)).1 = v
        · exact (hnl (edgeOf v) (h1.trans h2.symm)).elim
        · simp only [h1, ↓reduceIte, h2]
    have hpartner_edge : ∀ v, G v (partner v) = true := by
      intro v
      have hmem : ep (edgeOf v) ∈ simpleEdgeList G := List.get_mem _ _
      have hGe := ((mem_simpleEdgeList_iff G _).mp hmem).2
      have hinc_v := (hmem_inc v (edgeOf v)).mp (hedge_inc v)
      dsimp only [partner]
      rcases hinc_v with h1 | h2
      · simp only [h1, ↓reduceIte]
        simpa [h1] using hGe
      · by_cases h1 : (ep (edgeOf v)).1 = v
        · simp only [h1, ↓reduceIte]
          simpa [h1] using hGe
        · simp only [h1, ↓reduceIte]
          rw [hG.1]
          simpa [h2] using hGe
    let M : Equiv.Perm (Fin n) := ⟨partner, partner, hpartner_inv, hpartner_inv⟩
    exact ⟨M, (mem_genPerfMatchings_iff G M).mpr ⟨hpartner_inv, hpartner_ne, hpartner_edge⟩⟩
  · rintro ⟨M, hM⟩
    have hpm := (mem_genPerfMatchings_iff G M).mp hM
    let ep : Fin (simpleGraphToTseitin G).numE → Fin n × Fin n :=
      fun e => (simpleEdgeList G).get e
    have hmem_inc : ∀ (v : Fin n) (e : Fin (simpleGraphToTseitin G).numE),
        e ∈ incEdges (simpleGraphToTseitin G) v ↔ (ep e).1 = v ∨ (ep e).2 = v :=
      fun v e => mem_incEdges_iff (G := simpleGraphToTseitin G) (v := v) (e := e)
    let a : PNP.FiniteSearch.Assignment (simpleGraphToTseitin G).numE := fun e =>
      decide (M (ep e).1 = (ep e).2)
    refine ⟨a, fun v => ?_⟩
    let v' : Fin n := v
    have hmem_pair : (if v' < M v' then (v', M v') else (M v', v')) ∈ simpleEdgeList G := by
      rw [mem_simpleEdgeList_iff]
      rcases lt_or_gt_of_ne (Ne.symm (hpm.2.1 v')) with hlt | hgt
      · simp [hlt, hpm.2.2 v']
      · have hnot : ¬ (v' < M v') := lt_asymm hgt
        simp [hnot, hgt, hG.1 (M v') v', hpm.2.2 v']
    rcases List.mem_iff_get.mp hmem_pair with ⟨e₀_raw, he₀⟩
    let e₀ : Fin (simpleGraphToTseitin G).numE := e₀_raw
    have he₀_ep : ep e₀ = if v' < M v' then (v', M v') else (M v', v') := he₀
    have he₀_inc : e₀ ∈ incEdges (simpleGraphToTseitin G) v' := by
      rw [hmem_inc, he₀_ep]
      split_ifs <;> simp
    have he₀_true : a e₀ = true := by
      dsimp only [a]
      rw [he₀_ep]
      split_ifs
      · simp
      · simp [hpm.1 v']
    refine ⟨e₀, he₀_inc, he₀_true, fun e' he'_inc he'_true => ?_⟩
    have hMe' : M (ep e').1 = (ep e').2 := by
      simpa [a] using he'_true
    have he'_mem : ep e' ∈ simpleEdgeList G := List.get_mem _ _
    have hlt' : (ep e').1 < (ep e').2 := ((mem_simpleEdgeList_iff G _).mp he'_mem).1
    have hpair_eq : ep e' = ep e₀ := by
      rw [he₀_ep]
      rcases (hmem_inc v' e').mp he'_inc with h1 | h2
      · have h2' : (ep e').2 = M v' := by rw [← hMe', h1]
        have hltv : v' < M v' := by rwa [h1, h2'] at hlt'
        simp only [hltv, ↓reduceIte]
        exact Prod.ext h1 h2'
      · have h1' : (ep e').1 = M v' := by
          have := congrArg M hMe'
          rw [hpm.1, h2] at this
          exact this
        have hgtv : M v' < v' := by rwa [h1', h2] at hlt'
        have hnot : ¬ (v' < M v') := lt_asymm hgtv
        simp only [hnot, ↓reduceIte]
        exact Prod.ext h1' h2
    exact (List.Nodup.get_inj_iff (simpleEdgeList_nodup G)).mp hpair_eq

/-- **Bridge 3 (`mvv87_perfect_matching_principle_bridge`):**
Unites MVV (1987) with `PNP.PerfectMatchingPrincipleCore`:
1. Exact satisfiability equivalence between `pmCNF (simpleGraphToTseitin G)` and
   `(genPerfMatchings G).Nonempty` for every simple undirected graph `G`;
2. On odd-vertex simple graphs (`Odd n`), `pmCNF` is unsatisfiable (`pmCNF_unsat`), has an `𝔽₂`
   linear Nullstellensatz refutation (`pm_f2_linear_ns_refutation`), AND `(tutteMat G w).det = 0`
   for every symmetric weight assignment `w` (`tutteMat_det_eq_zero_of_odd`);
3. On even-vertex simple graphs (`Even n`) whose `pmCNF` is satisfiable, MVV's randomized
   parallel Tutte adjugate algorithm recovers a perfect matching on `≥ 1/2` of all random weight
   assignments in a single `DET` / `NC²` matrix inversion call. -/
theorem mvv87_perfect_matching_principle_bridge :
    (∀ {n : ℕ} {G : Fin n → Fin n → Bool}, IsSimpleGraph G →
      ((∃ a, (pmCNF (simpleGraphToTseitin G)).eval a = true) ↔ (genPerfMatchings G).Nonempty)) ∧
    (∀ {n : ℕ} {G : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℕ},
      IsSimpleGraph G → IsSymWeight w → Odd n →
      (pmCNF (simpleGraphToTseitin G)).Unsatisfiable ∧
      (∑ v : Fin (simpleGraphToTseitin G).numV,
        pmLinearVertexPoly (simpleGraphToTseitin G) v = 1) ∧
      (tutteMat G w).det = 0) ∧
    (∀ {n : ℕ} {G : Fin n → Fin n → Bool},
      IsSimpleGraph G → Even n →
      (∃ a, (pmCNF (simpleGraphToTseitin G)).eval a = true) →
      (2 * (n * n)) ^ (n * n) ≤
        2 * (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
          ∃ Mstar : Equiv.Perm (Fin n), IsGenPerfectMatching G Mstar ∧
            ∀ u v : Fin n, generalRecoverEdge G (symUnflatWeight (valWeight wf)) u v =
              decide (Mstar u = v))).card) := by
  refine ⟨fun hG => simpleGraphToTseitin_pmCNF_sat_iff hG, ?_, ?_⟩
  · intro n G w hG hw hodd
    have hmod : (simpleGraphToTseitin G).numV % 2 = 1 := by
      rcases hodd with ⟨k, rfl⟩
      change (2 * k + 1) % 2 = 1
      omega
    exact ⟨pmCNF_unsat _ hmod, pm_f2_linear_ns_refutation _ hmod,
      tutteMat_det_eq_zero_of_odd hG hw hodd⟩
  · intro n G hG heven hsat
    have hne := (simpleGraphToTseitin_pmCNF_sat_iff hG).mp hsat
    exact (mvv87_bipartite_and_general_matching_rnc2.2.2.2.1 G hG heven).1 hne

/-! ## Section 4: Bridge 4 — Finite-Automata Fixed-Width Matching Recognition Contrast -/

/-- Encode an `n × n` bipartite graph `G : Fin n → Fin n → Bool` as a length-`n^2` bitstring. -/
def encodeBipGraph {n : ℕ} (G : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange (n * n)).map fun idx =>
    if hn : n = 0 then false
    else G ⟨idx.val / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).mpr idx.isLt⟩
           ⟨idx.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩

/-- `encodeBipGraph` is injective on `n × n` bipartite graphs. -/
theorem encodeBipGraph_injective {n : ℕ} : Function.Injective (@encodeBipGraph n) := by
  intro G₁ G₂ hEq
  funext i j
  have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  let idx := bipEdgeIdx i j
  have hget := congrArg (fun l : List Bool => l.getD idx.val false) hEq
  have hlen : (encodeBipGraph G₁).length = n * n := by simp [encodeBipGraph]
  have hval : ∀ G : Fin n → Fin n → Bool,
      (encodeBipGraph G).getD idx.val false = G i j := by
    intro G
    have hlt : idx.val < (encodeBipGraph G).length := by simp [encodeBipGraph, idx.isLt]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [encodeBipGraph, List.getElem_map, List.getElem_finRange, hn, ↓reduceDIte]
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1
    · exact Fin.ext (by simpa [idx, bipEdgeIdx] using hdiv)
    · exact Fin.ext (by simpa [idx, bipEdgeIdx] using hmod)
  rw [hval G₁, hval G₂] at hget
  exact hget

/-- The finite list of bitstring encodings of all `n × n` bipartite graphs that possess a perfect
matching (enumerated via `Finset.univ.toList` for fixed `n`). -/
noncomputable def matchableBipGraphWords (n : ℕ) : List (List Bool) :=
  ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun G => (bipPerfMatchings G).Nonempty)).toList.map encodeBipGraph

/-- **Bridge 4 (`mvv87_finite_automata_fixed_width_bridge`):**
For every fixed `n : ℕ`, the finite language of bit-encoded `n × n` bipartite graphs having a
perfect matching is recognized by the compiled DFA `PNP.FiniteAutomata.compile` (`decideWord`)
and is therefore regular (`Language.IsRegular`), contrasting fixed-size finite-state lookup with
MVV's uniform `RNC²` parallel matching search across all `n`. -/
theorem mvv87_finite_automata_fixed_width_bridge (n : ℕ) :
    (∀ G : Fin n → Fin n → Bool,
      decideWord (matchableBipGraphWords n) (encodeBipGraph G) = true ↔
        (bipPerfMatchings G).Nonempty) ∧
    Language.IsRegular ({w | w ∈ matchableBipGraphWords n} : Language Bool) := by
  refine ⟨fun G => ?_, list_language_regular (matchableBipGraphWords n)⟩
  rw [decideWord_iff]
  unfold matchableBipGraphWords
  rw [List.mem_map]
  constructor
  · rintro ⟨G', hG', hEq⟩
    have hGG' : G' = G := encodeBipGraph_injective hEq
    subst hGG'
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hG')).2
  · intro hne
    exact ⟨G, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hne⟩), rfl⟩

/-! ## Section 5: Bridge 5 — Grand Barrier & Unconditional Separation Atlas Synthesis -/

/-- **Bridge 5 (`mvv87_grand_barrier_atlas_synthesis`):**
Unified atlas capstone combining the complete Mulmuley–Vazirani–Vazirani (1987) formalization
(Isolation Lemma, bipartite Edmonds & general-graph Tutte parallel adjugate recovery, `RNC²` /
`R·DET` search with `≥ 1/2` success and `2 ^ (-t)` amplification, min-weight isolation, sharpness,
and kernel-checked `decide` witnesses) with unconditional separations and complexity-barrier
theorems from `PNP.GrandBarrierSynthesis` (strictly non-legacy conjuncts). -/
theorem mvv87_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) MVV (1987) Isolation Lemma (exact finite counting + half-probability at `W = 2 m`):
    (∀ {m : ℕ} (ℱ : Finset (Finset (Fin m))), ℱ.Nonempty → ∀ W : ℕ,
      W * (nonIsolatedSet ℱ W).card ≤ m * W ^ m) ∧
    -- (2) MVV (1987) Bipartite Edmonds & General-Graph Tutte Parallel Adjugate Recovery + `RNC²`:
    (InDET matInvProblem ∧ InNC2 matInvProblem ∧
      (∀ {n : ℕ} (G : Fin n → Fin n → Bool), (bipPerfMatchings G).Nonempty →
        (2 * (n * n)) ^ (n * n) ≤
          2 * (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
            ∃ πstar : Equiv.Perm (Fin n), IsBipPerfectMatching G πstar ∧
              ∀ i j : Fin n, bipartiteRecoverEdge G (unflatWeight (valWeight wf)) i j =
                decide (πstar i = j))).card) ∧
      (∀ {n : ℕ} (G : Fin n → Fin n → Bool), IsSimpleGraph G → Even n →
        (genPerfMatchings G).Nonempty →
        (2 * (n * n)) ^ (n * n) ≤
          2 * (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
            ∃ Mstar : Equiv.Perm (Fin n), IsGenPerfectMatching G Mstar ∧
              ∀ u v : Fin n, generalRecoverEdge G (symUnflatWeight (valWeight wf)) u v =
                decide (Mstar u = v))).card)) ∧
    -- (3) Sharpness & kernel-checked `decide` witnesses (tightness, cancellation trap, 3x3 & K4):
    ((∀ W : ℕ, 1 ≤ W → W * (nonIsolatedSet ({∅, {0}} : Finset (Finset (Fin 1))) W).card = 1 * W ^ 1) ∧
      ((bipPerfMatchings k22Graph).card = 2 ∧ (edmondsMat k22Graph (fun _ _ => 0)).det = 0) ∧
      ((edmondsMat bipWitness3G bipWitness3W).det = -30 ∧
        (tutteMat k4Graph k4WitnessW).det = 676)) ∧
    -- (4) Unconditional choice-free separations & barriers from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hm := mvv87_bipartite_and_general_matching_rnc2
  have hsep := unconditional_constructive_separations_choice_free
  have hbar := four_barrier_and_escape_route_synthesis
  refine ⟨fun ℱ hℱ W => mvv87_isolation_lemma ℱ hℱ W,
    ⟨hm.1.1, hm.1.2, fun G hG => (hm.2.2.1 G).1 hG, fun G hG heven hne => (hm.2.2.2.1 G hG heven).1 hne⟩,
    ⟨fun W hW => (mvv87_isolation_bound_tight W hW).2.2,
      unweighted_edmonds_det_zero_with_matchings,
      ⟨mvv87_bipartite_3x3_decide_witness.2.2.2.1, mvv87_tutte_k4_decide_witness.2.2.2.1⟩⟩,
    ⟨hsep.1, hsep.2.1, hbar.2.1.1⟩⟩

end PNP.IsolationMatchingRNC2MVV87Atlas

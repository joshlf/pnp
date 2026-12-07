/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovCompletePMResLB
import PNP.PigeonholeVariantsAndTFNPAtlas
import PNP.ExpanderCNFProofComplexityAtlas
import PNP.ModularCountingPrinciplesCore
import PNP.ModularCountingProofComplexityAtlas

/-!
# Perfect Matching Proof Complexity Atlas

This capstone module collects the perfect matching results of `PNP.PerfectMatchingPrincipleCore`,
`PNP.ExpanderOddMatchingResLB`, and `PNP.RazborovCompletePMResLB`, and connects them to the
pigeonhole, expander, and modular counting atlases.

1. **`PM` is `Count_2` (`Section 1`):** every graph `G` gives a `2`-uniform counting instance
   `pmCountSpec G : UniformCountSpec 2` on the same edge variables, and `countCNF (pmCountSpec G)`
   and `pmCNF G` have identical truth tables (`countCNF_pmCountSpec_eval`). Through
   `countCNF_algNS_poly_over_char_div_m`, odd bounded-degree perfect matching instances have
   polynomial-size constant-degree `AlgNS` refutations over `𝔽₂` in the counting encoding
   (`pm_count2_algNS_f2`).
2. **`PCR_{𝔽₂}` contrast with the universal expander (`Section 2`):** the odd expander family
   `expanderOddPM n` has polynomial-size `PCR_{𝔽₂}` refutations, while `universalExpanderKCNF n`
   from `PNP.ExpanderCNFProofComplexityAtlas` requires `PCR_{𝔽₂}` size `2^{Ω(n)}`
   (`pcr_f2_pm_vs_universal_expander`): both are hard for `DAGRes`, but only the latter is hard for
   the algebraic systems.
3. **Grand atlas (`Section 3`, `perfect_matching_proof_complexity_atlas`):** unsatisfiability and
   the degree-`1` `𝔽₂` certificate for every odd graph; the identification of odd bipartite `PM`
   with the bijective graph pigeonhole principle; the `PM`/`Count_2` truth-table equivalence; the
   `Ω(n)` width and `2^{Ω(n)}` `DAGRes` bounds for `expanderOddPM n`; the exact initial width `2n`
   and the `2^{Ω(n)}` `DAGRes` bound for `PM_{2n+1}` on `K_{2n+1}`; the `𝔽₂` algebraic
   separations; and the `TFNP` picture (`Lonely` totality from `PM_{2n+1}`, with
   `BijectivePigeon ∈ PPA ∩ PPP` from `PNP.PigeonholeVariantsAndTFNPAtlas`).

Scope note: `Res(⊕)` and Cutting Planes refutations of perfect matching formulas are recorded only
as the underlying `𝔽₂` and integer identities (`pm_f2_linear_ns_refutation`,
`pm_sum_of_degrees_int`), not as proofs in those systems.
-/

set_option maxHeartbeats 800000

namespace PNP.PerfectMatchingProofComplexityAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.PerfectMatchingPrincipleCore
open PNP.ExpanderOddMatchingResLB
open PNP.RazborovCompletePMResLB
open PNP.ModularCountingPrinciplesCore (UniformCountSpec countCNF countCNF_eval_iff
  countCNF_algNS_poly_over_char_div_m)
open PNP.AlgebraicProofCore (AlgNSRefutation clausePoly PCRProof pcCNFSystem pcrCNFSystem
  algNSCNFSystem)
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.BussFregePHP (PSimulates)
open PNP.IdealProofSystem (nsCNFSystem)
open PNP.QueryTFNP (lonelyPaired InPPA InPPP)
open PNP.PigeonholeVariantsAndTFNPAtlas (bijectivePigeonProblem bijectivePigeon_in_ppa
  bijectivePigeon_in_ppp)
open PNP.BoundaryExpanderKCNFCore (universalExpanderKCNF)
open PNP.ExpanderCNFProofComplexityAtlas (universalExpanderKCNF_all_systems_exp_lb)

/-! ## Section 1: The Perfect Matching Principle as `Count_2` -/

/-- Each edge occurs in exactly two vertex incidence lists. -/
theorem incEdges_flatMap_perm (G : TseitinGraph) :
    ((List.finRange G.numV).flatMap (incEdges G)).Perm
      ((List.finRange G.numE).flatMap (List.replicate 2)) := by
  classical
  refine List.perm_iff_count.mpr fun e => ?_
  rw [List.count_flatMap, List.count_flatMap]
  have hL : ((List.finRange G.numV).map fun v => (incEdges G v).count e).sum = 2 := by
    have h1 : ∀ v, (incEdges G v).count e = if e ∈ incEdges G v then 1 else 0 := fun v => by
      by_cases h : e ∈ incEdges G v
      · simp only [h, ite_true]
        exact List.count_eq_one_of_mem (incEdges_nodup G v) h
      · simp only [h, ite_false]
        exact List.count_eq_zero.mpr h
    simp only [h1]
    rw [← Fin.sum_univ_def, ← Finset.sum_filter, Finset.sum_const, incidence_card, smul_eq_mul,
      Nat.mul_one]
  have hR : ((List.finRange G.numE).map fun e' => (List.replicate 2 e').count e).sum = 2 := by
    simp only [List.count_replicate, beq_iff_eq]
    rw [← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ e (fun _ => 2)]
    simp only [Finset.mem_univ, ite_true]
  simp only [Function.comp_def]
  rw [hL, hR]

/-- **`Count_2` instance of a graph:** vertices of `G`, edge variables of `G`, incidences
`incEdges G`. -/
def pmCountSpec (G : TseitinGraph) : UniformCountSpec 2 where
  numV := G.numV
  numE := G.numE
  inc := incEdges G
  inc_nodup := incEdges_nodup G
  uniform := incEdges_flatMap_perm G

/-- In a duplicate-free list, `countP a l = 1` iff exactly one member is true under `a`. -/
theorem countP_eq_one_iff {α : Type} (a : α → Bool) {l : List α} (hnd : l.Nodup) :
    l.countP a = 1 ↔ ∃ e ∈ l, a e = true ∧ ∀ e' ∈ l, a e' = true → e' = e := by
  rw [List.countP_eq_length_filter, List.length_eq_one_iff]
  constructor
  · rintro ⟨e, he⟩
    have hmem : e ∈ l.filter a := by rw [he]; exact List.mem_singleton_self e
    obtain ⟨hel, hae⟩ := List.mem_filter.mp hmem
    refine ⟨e, hel, hae, fun e' he' hae' => ?_⟩
    have : e' ∈ l.filter a := List.mem_filter.mpr ⟨he', hae'⟩
    rw [he] at this
    exact List.mem_singleton.mp this
  · rintro ⟨e, hel, hae, huniq⟩
    refine ⟨e, ?_⟩
    have hsub : ∀ x ∈ l.filter a, x ∈ [e] := fun x hx => by
      obtain ⟨hxl, hax⟩ := List.mem_filter.mp hx
      exact List.mem_singleton.mpr (huniq x hxl hax)
    have hnd' : (l.filter a).Nodup := hnd.filter _
    have hle : (l.filter a).length ≤ 1 := (hnd'.subperm hsub).length_le
    have hmem : e ∈ l.filter a := List.mem_filter.mpr ⟨hel, hae⟩
    obtain ⟨x, rest, hxr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
    rw [hxr] at hle hsub
    have hrest : rest = [] := by
      rcases rest with _ | ⟨y, ys⟩
      · rfl
      · simp only [List.length_cons] at hle
        omega
    subst hrest
    rw [hxr, List.mem_singleton.mp (hsub x List.mem_cons_self)]

/-- **`PM` and `Count_2` have identical truth tables (`countCNF_pmCountSpec_eval`).** -/
theorem countCNF_pmCountSpec_eval (G : TseitinGraph) (a : Assignment G.numE) :
    (countCNF (pmCountSpec G)).eval a = (pmCNF G).eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (countCNF_eval_iff (pmCountSpec G) a).trans
    ((forall_congr' fun v => countP_eq_one_iff a (incEdges_nodup G v)).trans (pmCNF_eval_iff G a).symm)

/-- **Constant-degree `AlgNS_{𝔽₂}` refutations of odd bounded-degree `PM` in the `Count_2`
encoding:** degree `≤ max 2 Δ` and monomial size `≤ |V| (Δ ^ 2 + 2) 2 ^ Δ + 1`. -/
theorem pm_count2_algNS_f2 (G : TseitinGraph) (hodd : G.numV % 2 = 1) {Δ : Nat}
    (hΔ : ∀ v, (incEdges G v).length ≤ Δ) :
    ∃ π : AlgNSRefutation (ZMod 2) ((countCNF (pmCountSpec G)).map (clausePoly (ZMod 2))),
      π.deg ≤ max 2 Δ ∧ π.size ≤ G.numV * (Δ ^ 2 + 2) * 2 ^ Δ + 1 := by
  have h2 : ((2 : Nat) : ZMod 2) = 0 := rfl
  have hN : ((G.numV : Nat) : ZMod 2) ≠ 0 := by
    rw [← ZMod.natCast_mod, hodd]
    decide
  exact countCNF_algNS_poly_over_char_div_m (pmCountSpec G) hΔ h2 hN

/-! ## Section 2: `PCR_{𝔽₂}`: Odd Expander `PM` versus the Universal Expander `k`-CNF -/

/-- **`PCR_{𝔽₂}` contrast:** `expanderOddPM n` has polynomial-size `PCR_{𝔽₂}` refutations, while
`universalExpanderKCNF n` needs `PCR_{𝔽₂}` size `2^{Ω(n)}`; both families need `DAGRes` size
`2^{Ω(n)}`. -/
theorem pcr_f2_pm_vs_universal_expander :
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n, ∃ π : (pcrCNFSystem (ZMod 2)).Proof (expanderOddPM n),
      (pcrCNFSystem (ZMod 2)).size π ≤ C * (n + 2) ^ d) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n, C ≤ n →
      ∀ π : PCRProof (ZMod 2) (universalExpanderKCNF n), 2 ^ (n / C) ≤ π.size) := by
  refine ⟨(expanderOddPM_algebraic_poly (ZMod 2)).2.2.2, ?_⟩
  obtain ⟨C, hC, h⟩ := universalExpanderKCNF_all_systems_exp_lb.1
  exact ⟨C, hC, fun n hn π => ((h n hn).2.2.2.2.2.2.2 (ZMod 2) π).2⟩

/-! ## Section 3: Grand Atlas -/

/-- **Perfect Matching Proof Complexity Atlas (`perfect_matching_proof_complexity_atlas`):**
1. every odd-order graph `G`: `pmCNF G` is unsatisfiable and the degree-`1` `𝔽₂` vertex polynomials
   sum to `1`;
2. odd bipartite `PM` is a clause permutation of the bijective graph pigeonhole formula;
3. `pmCNF G` and `Count_2` on `G` have identical truth tables;
4. `expanderOddPM n`: `2n + 1` vertices, initial width `≤ 10`, and for `n ≥ 6400000` every `DAGRes`
   refutation has width `≥ 2 * ((n / 160000) / 2 + 1)` and size `≥ 2 ^ (n / 150000000000000)`;
5. `PM_{2n+1}` on `K_{2n+1}`: initial width exactly `2n`, and for `n ≥ 6400000` every `DAGRes`
   refutation `π` has `2 ^ (n / 150000000000000) ≤ 2 * π.size`;
6. `DAGRes` does not `p`-simulate `NS`, `AlgNS`, `PC`, or `PCR` over `𝔽₂`, via perfect matching;
7. `Lonely` is total by `PM_{2n+1}`, and `BijectivePigeon ∈ PPA ∩ PPP`. -/
theorem perfect_matching_proof_complexity_atlas :
    (∀ G : TseitinGraph, G.numV % 2 = 1 →
      (pmCNF G).Unsatisfiable ∧ ∑ v : Fin G.numV, pmLinearVertexPoly G v = 1) ∧
    (∀ {L R : Nat} (H : BipartitePHPGraph L R),
      (pmCNF (bipartiteOddGraph H)).Perm (graphBijectivePHPCNF H)) ∧
    (∀ (G : TseitinGraph) (a : Assignment G.numE),
      (countCNF (pmCountSpec G)).eval a = (pmCNF G).eval a) ∧
    ((∀ n, (expanderOddGraph n).numV = 2 * n + 1 ∧ cnfWidth (expanderOddPM n) ≤ 10) ∧
      ∀ n, 6400000 ≤ n →
        (∀ π : DAGResProof (expanderOddPM n), 2 * ((n / 160000) / 2 + 1) ≤ π.width) ∧
        (∀ π : DAGResProof (expanderOddPM n), 2 ^ (n / expGraphResConst) ≤ π.size)) ∧
    ((∀ n, cnfWidth (completeOddPM n) = 2 * n) ∧
      ∀ n, 6400000 ≤ n → ∀ π : DAGResProof (completeOddPM n),
        2 ^ (n / expGraphResConst) ≤ 2 * π.size) ∧
    (¬ PSimulates dagResSystem (nsCNFSystem (ZMod 2)) ∧
      ¬ PSimulates dagResSystem (algNSCNFSystem (ZMod 2)) ∧
      ¬ PSimulates dagResSystem (pcCNFSystem (ZMod 2)) ∧
      ¬ PSimulates dagResSystem (pcrCNFSystem (ZMod 2))) ∧
    ((∀ {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1)), ∃ v, lonelyPaired x v = false) ∧
      InPPA bijectivePigeonProblem ∧ InPPP bijectivePigeonProblem) :=
  ⟨fun G hodd => ⟨pmCNF_unsat G hodd, pm_f2_linear_ns_refutation G hodd⟩,
    fun H => pmCNF_bipartiteOddGraph_perm H,
    countCNF_pmCountSpec_eval,
    ⟨fun n => ⟨expanderOddGraph_numV n, expanderOddPM_cnfWidth_le n⟩,
      fun _ hn => expanderOddPM_dagRes_exp_lb hn⟩,
    ⟨completeOddPM_cnfWidth, fun _ hn π => completeOddPM_dagRes_exp_lb hn π⟩,
    dagRes_cannot_p_simulate_f2_algebraic_via_pm,
    ⟨fun x => lonely_total_via_pm x, bijectivePigeon_in_ppa, bijectivePigeon_in_ppp⟩⟩

end PNP.PerfectMatchingProofComplexityAtlas

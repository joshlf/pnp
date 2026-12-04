/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val79EnumerationReliabilityTheorem
import PNP.IdealProofSystemAndValiant
import PNP.ValiantPermanentAssembly
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.ProbabilisticBoundedArithmeticAPX1
import PNP.GrandBarrierSynthesis

/-!
# Unified Valiant (1979b) Enumeration, Reliability, Proof-Complexity, & `APX_1` Atlas

This module bridges the mechanization of Leslie G. Valiant's
(*SIAM J. Comput.* 8(3):410–421, 1979, `doi:10.1137/0208032`) `#P`-completeness reductions for
enumeration and network reliability with five live modules across the repository:

1. **`PNP.IdealProofSystemAndValiant` & `PNP.ValiantPermanentAssembly` (`Section 1`):**
   - Connects `#01-PERMANENT ≤_T^p #ALL-MATCHINGS` (`val79_perm01_to_allMatchings`) and
     `perm01_eq_permMat` to `ValiantPermanentAssembly`'s `#3SAT → Permanent` and `#SAT → Permanent`
     reductions (`valiant_threeCNF_perm_eq`, `valiant_threeCNF_permanentFamily_eq`,
     `valiant_formula_perm_eq`), alongside `ips_hierarchy_synthesis` (`permanentFamily R ∈ VNP`,
     Grochow–Pitassi superpolynomial `IPS` lower-bound implications `VP ≠ VNP`).

2. **`PNP.IndependentSetAndVertexCoverCNFCore` & `PNP.GraphIndependentSetProofComplexityAtlas`
   (`Section 2`):**
   - Unifies the shared `SimpleGraphSpec` model across Gallai complement duality
     (`indNumber G + vertexCoverNumber G = n`, `countVertexCover G = countIndSet G`), propositional
     CNF encodings (`indSetCNF`, `vertexCoverCNF`), polynomial `O(n^2)` clique-cover `DAGRes` upper
     bounds vs. exponential `2^Ω(n)` `DAGRes`/`TreeRes`/`CDCL` lower bounds on sparse and random
     graphs (`graph_independent_set_proof_complexity_grand_atlas`), and Valiant (1979b)'s
     `#P`-hardness of total `#INDEPENDENT-SET` / `#VERTEX-COVER` counting (where unconstrained
     decision `∅` / `univ` is `O(1)` trivial).

3. **`PNP.ProbabilisticBoundedArithmeticAPX1` (`Section 3`):**
   - Constructs an explicit index alignment between `Assignment n` and `Fin (2 ^ n)` so every
     combinatorial counting problem over `{0, 1}^n` (`countMon2SAT`, `countIndSet`,
     `countVertexCover`, `satCountFormula`) equals `APX_1`'s `countPred`, yielding constructive
     `1 / m`-tight `SurjLower` / `SurjUpper` approximate counting bounds via
     `finite_surj_approx_exists` and `DWPHPCoveringPrinciple` (`dwphpCoveringPrinciple_holds`) in
     sharp contrast to exact `#P`-hardness and the relativized `APX_1 ⊬ rwPHP` separation.

4. **`PNP.GrandBarrierSynthesis` & Atlas Synthesis (`Section 4`):**
   - Packages the unconditional choice-aware atlas (`EnumerationReliabilityValiant79AtlasPackage`,
     `valiant79_enumeration_reliability_atlas`) and the full Peano-grounded grand atlas
     (`valiant79_enumeration_reliability_grand_atlas`) integrating `GrandBarrierSynthesis`
     (`unconditional_constructive_separations_choice_free`, `seven_way_not_inP_satWord_equivalence`,
     `unconditional_proved_separations_and_conservativity_panorama`,
     `four_barrier_and_escape_route_synthesis`).

## Scope & Prior-Work Attribution

General Turing-machine `#P` complexity-class foundations and `#SAT` / `0/1-Permanent`
`#P`-completeness are explicitly credited to `mcmorrod-web`'s `ValiantSharpP.lean` and
`cslib-frontier`'s `Permanent/*` (`Classes/SharpP.lean`). Sharply distinct from those
`0/1-Permanent` foundations, the present four-module chain formalizes Leslie G. Valiant's
companion 1979 *SICOMP* reductions proving `#P`-hardness for easy-decision combinatorial problems
— specifically `#MONOTONE-2SAT`, `#INDEPENDENT-SET` / `#VERTEX-COVER`, `#ALL-MATCHINGS`, and
`#ST-CONNECTEDNESS` / two-terminal network reliability — via explicit polynomial-time counting
Turing reductions (`CountTuringRed`) and parsimonious reductions (`ParsimoniousRed`) across
`#3SAT`, `#SAT`, `#2SAT`, `#MONOTONE-2SAT`, `#VERTEX-COVER`, `#INDEPENDENT-SET`, `#01-PERMANENT`,
`#PERFECT-MATCHINGS`, `#ALL-MATCHINGS`, `#BIPARTITE-VERTEX-COVER`, and `#ST-CONNECTEDNESS`.
Unrelativized `P ≠ NP`, `P ≠ #P`, and `VP ≠ VNP` remain open.
-/

set_option autoImplicit false

namespace PNP.EnumerationReliabilityValiant79Atlas

open scoped BigOperators
open PNP.FiniteSearch (Formula Assignment)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore
  (IsIndSet IsVertexCover HasIndSet HasVertexCover indNumber vertexCoverNumber
   indNumber_add_vertexCoverNumber hasVertexCover_iff_hasIndSet_sub
   indSetCNF vertexCoverCNF indSetCNF_sat_iff_exists_indSet vertexCoverCNF_sat_iff_hasVertexCover)
open PNP.ValiantPermanentSelfReduce (ThreeCNF satCount3 mem_and_nodup_allAssignments)
open PNP.Val79CountingReductionCore
open PNP.Val79Monotone2SATAndMatchingsCore
open PNP.Val79EnumerationReliabilityTheorem

/-! ## Section 1: Algebraic `VP` / `VNP` & Permanent Landscape Bridge -/

section AlgebraicVNPBridge

/-- **Bridge 1 (`valiant79_algebraic_vnp_permanent_bridge`):**
Unites the combinatorial `#01-PERMANENT ≤_T^p #ALL-MATCHINGS` reduction (`val79_perm01_to_allMatchings`)
and `perm01_eq_permMat` with `ValiantPermanentAssembly`'s exact `#3SAT` / `#SAT` permanent identities
(`valiant_threeCNF_permanentFamily_eq`, `valiant_formula_perm_eq`) and `IdealProofSystem`'s `VNP`
completeness and Grochow–Pitassi lower-bound bridge (`ips_hierarchy_synthesis`). -/
theorem valiant79_algebraic_vnp_permanent_bridge :
    (∀ {n : ℕ} (A : Matrix01 n),
      (probPerm01 ⟨n, A⟩ : ℤ) = PNP.ValiantPermanentSelfReduce.permMat n (matrix01ToInt A)) ∧
    (∀ {n : ℕ} (Φ : ThreeCNF n),
      (PNP.IdealProofSystem.permanentFamily ℤ).evalHom (RingHom.id ℤ)
        (PNP.ValiantPermanentAssembly.valiantDim n Φ.length)
        (PNP.ValiantPermanentSelfReduce.flatMat
          (PNP.ValiantPermanentAssembly.valiantMatrix Φ)) =
        4 ^ (3 * Φ.length) * (probThreeSAT ⟨n, Φ⟩ : ℤ)) ∧
    (∀ {n : ℕ} (f : Formula n),
      PNP.ValiantPermanentSelfReduce.permMat
        (PNP.ValiantPermanentAssembly.valiantDim
          (PNP.ValiantPermanentSelfReduce.formula3CNFVars f)
          (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length)
        (PNP.ValiantPermanentAssembly.valiantMatrix
          (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)) =
        4 ^ (3 * (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length) *
          (probSAT ⟨n, f⟩ : ℤ)) ∧
    Nonempty (CountTuringRed matrix01Size graphSize probPerm01 probAllMatchings) ∧
    (∀ (R : Type) [CommRing R],
      PNP.IdealProofSystem.InVNP R (PNP.IdealProofSystem.permanentFamily R)) ∧
    (∀ (R : Type) [CommRing R] (F : PNP.IdealProofSystem.ExplicitUnsatCNFFamily),
      (PNP.IdealProofSystem.RequiresSuperpolyIPS R F →
        PNP.IdealProofSystem.VNPNotInAlgPolySize R ∧ PNP.IdealProofSystem.VPNeVNP R) ∧
      (PNP.IdealProofSystem.RequiresSuperpolyPolyDegIPS R F →
        PNP.IdealProofSystem.VPNeVNP R)) :=
  ⟨fun A => perm01_eq_permMat A,
   fun Φ => PNP.ValiantPermanentAssembly.valiant_threeCNF_permanentFamily_eq Φ,
   fun f => PNP.ValiantPermanentAssembly.valiant_formula_perm_eq f,
   ⟨val79_perm01_to_allMatchings⟩,
   PNP.IdealProofSystem.ips_hierarchy_synthesis.2.2.2.2.2.1,
   PNP.IdealProofSystem.ips_hierarchy_synthesis.2.2.2.2.2.2.1⟩

end AlgebraicVNPBridge

/-! ## Section 2: Propositional `#IS` / `#VC` & Proof-Complexity Atlas Bridge -/

section ProofComplexityBridge

/-- **Bridge 2 (`valiant79_proof_complexity_contrast_bridge`):**
Connects `IndependentSetAndVertexCoverCNFCore` (Gallai identity, complement size duality, and CNF
satisfiability equivalences) and `GraphIndependentSetProofComplexityAtlas` (exact `2^Ω(n)`
`DAGRes`/`TreeRes`/`CDCL` lower bounds on sparse/random graphs vs. `O(n^2)` clique-cover `DAGRes`
and Turán `k`-clique separations) with Valiant (1979b)'s total counting `#P`-hardness for `#IS`
and `#VC` (`val79_3sat_to_indSet`, `val79_3sat_to_vertexCover`, `countVertexCover_eq_countIndSet`). -/
theorem valiant79_proof_complexity_contrast_bridge :
    (∀ {n : ℕ} (G : SimpleGraphSpec n),
      countVertexCover G = countIndSet G ∧
      indNumber G + vertexCoverNumber G = n ∧
      (∀ s : ℕ, HasVertexCover G s ↔ HasIndSet G (n - s)) ∧
      (∀ k : ℕ, ((∃ a, (indSetCNF G k).eval a = true) ↔ HasIndSet G k) ∧
        ((∃ a, (vertexCoverCNF G k).eval a = true) ↔ HasVertexCover G k))) ∧
    Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probIndSet) ∧
    Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probVertexCover) ∧
    Nonempty PNP.GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage :=
  ⟨fun G =>
    ⟨countVertexCover_eq_countIndSet G,
     indNumber_add_vertexCoverNumber G,
     fun _ => hasVertexCover_iff_hasIndSet_sub G,
     fun _ => ⟨indSetCNF_sat_iff_exists_indSet G, vertexCoverCNF_sat_iff_hasVertexCover G⟩⟩,
   ⟨val79_3sat_to_indSet⟩,
   ⟨val79_3sat_to_vertexCover⟩,
   ⟨PNP.GraphIndependentSetProofComplexityAtlas.graph_independent_set_proof_complexity_grand_atlas⟩⟩

end ProofComplexityBridge

/-! ## Section 3: Approximate Counting `APX_1` / `dWPHP` vs. Exact `#P`-Hardness -/

section APX1ApproximateCountingBridge

/-- Exact list-length cardinality of `allAssignments n` (`(allAssignments n).length = 2 ^ n`). -/
theorem allAssignments_length_eq (n : ℕ) :
    (PNP.IdealProofSystem.allAssignments n).length = 2 ^ n := by
  have hmem := (PNP.ValiantPermanentSelfReduce.mem_and_nodup_allAssignments n).1
  have hnd := (PNP.ValiantPermanentSelfReduce.mem_and_nodup_allAssignments n).2
  have huniv : (PNP.IdealProofSystem.allAssignments n).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun a => List.mem_toFinset.mpr (hmem a)
  calc (PNP.IdealProofSystem.allAssignments n).length
      = (PNP.IdealProofSystem.allAssignments n).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = (Finset.univ : Finset (Assignment n)).card := by rw [huniv]
    _ = 2 ^ n := by simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

/-- Indexed `Fin (2 ^ n)` enumeration of `Assignment n` backed by `allAssignments n`. -/
def assignAt (n : ℕ) (idx : Fin (2 ^ n)) : Assignment n :=
  let L := PNP.IdealProofSystem.allAssignments n
  L[idx.val]'(by rw [allAssignments_length_eq]; exact idx.isLt)

/-- `assignAt n : Fin (2 ^ n) → Assignment n` is a bijection. -/
theorem assignAt_bijective (n : ℕ) : Function.Bijective (assignAt n) := by
  have hmem := (PNP.ValiantPermanentSelfReduce.mem_and_nodup_allAssignments n).1
  have hnd := (PNP.ValiantPermanentSelfReduce.mem_and_nodup_allAssignments n).2
  refine ⟨fun i j hij => ?_, fun a => ?_⟩
  · dsimp only [assignAt] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hmem a)
    have hk' : k < 2 ^ n := by rw [← allAssignments_length_eq n]; exact hk
    exact ⟨⟨k, hk'⟩, hget⟩

/-- Exact alignment between `allAssignments n` filtering and `ProbabilisticBoundedArithmeticAPX1.countPred`. -/
theorem filter_allAssignments_eq_countPred {n : ℕ} (P : Assignment n → Bool) :
    ((PNP.IdealProofSystem.allAssignments n).filter P).length =
      PNP.ProbabilisticBoundedArithmeticAPX1.countPred (fun idx : Fin (2 ^ n) => P (assignAt n idx)) := by
  unfold PNP.ProbabilisticBoundedArithmeticAPX1.countPred
  have hmem := (PNP.ValiantPermanentSelfReduce.mem_and_nodup_allAssignments n).1
  have hnd := (PNP.ValiantPermanentSelfReduce.mem_and_nodup_allAssignments n).2
  have hbi := assignAt_bijective n
  have hperm : List.Perm
      ((List.finRange (2 ^ n)).filter fun idx => P (assignAt n idx))
      (Finset.univ.filter fun idx : Fin (2 ^ n) => P (assignAt n idx) = true).toList := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (Finset.nodup_toList _)]
    intro idx; simp [List.mem_finRange]
  rw [filter_allAssignments_eq_card, hperm.length_eq, Finset.length_toList]
  refine Finset.card_bij (fun idx _ => assignAt n idx) ?_ ?_ ?_ |>.symm
  · intro idx hidx
    rw [Finset.mem_filter] at hidx ⊢
    exact ⟨Finset.mem_univ _, hidx.2⟩
  · intro i _ j _ hij; exact hbi.1 hij
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨idx, hidx⟩ := hbi.2 a
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hidx] using ha.2⟩, hidx⟩

/-- Exact `countPred` alignment for `#MONOTONE-2SAT` (`countMon2SAT F`). -/
theorem countMon2SAT_eq_countPred {n : ℕ} (F : Mon2SATFormula n) :
    countMon2SAT F =
      PNP.ProbabilisticBoundedArithmeticAPX1.countPred
        (fun idx : Fin (2 ^ n) => evalMon2SAT F (assignAt n idx)) :=
  filter_allAssignments_eq_countPred (fun a => evalMon2SAT F a)

/-- Exact `countPred` alignment for `#INDEPENDENT-SET` (`countIndSet G`) and `#VERTEX-COVER`. -/
theorem countIndSet_eq_countPred {n : ℕ} (G : SimpleGraphSpec n) :
    countIndSet G =
      PNP.ProbabilisticBoundedArithmeticAPX1.countPred
        (fun idx : Fin (2 ^ n) => decide (IsIndSet G (assignToFinset (assignAt n idx)))) := by
  have hvc := countVertexCover_eq_countIndSet G
  have heq_vc : countVertexCover G =
      ((PNP.IdealProofSystem.allAssignments n).filter fun a =>
        decide (IsIndSet G (assignToFinset a))).length := by
    rw [hvc]
    unfold countIndSet PNP.IndependentSetAndVertexCoverCNFCore.allIndSets
    have hbi := assignToFinset_bijective n
    have hcard :
        (Finset.univ.filter fun S : Finset (Fin n) => IsIndSet G S).card =
        (Finset.univ.filter fun a : Assignment n => IsIndSet G (assignToFinset a)).card := by
      refine Finset.card_bij (fun a _ => assignToFinset a) ?_ ?_ ?_ |>.symm
      · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
      · intro a₁ _ a₂ _ h; exact hbi.1 h
      · intro S hS
        rw [Finset.mem_filter] at hS
        obtain ⟨a, ha⟩ := hbi.2 S
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ha] using hS.2⟩, ha⟩
    rw [hcard, filter_allAssignments_eq_card]
    congr 1; ext a; simp
  rw [← hvc, heq_vc]
  exact filter_allAssignments_eq_countPred (fun a => decide (IsIndSet G (assignToFinset a)))

/-- **Bridge 3 (`valiant79_apx1_approximate_vs_exact_bridge`):**
Demonstrates that every combinatorial predicate over `Assignment n` (`#SAT`, `#MONOTONE-2SAT`,
`#INDEPENDENT-SET`, `#VERTEX-COVER`) unconditionally admits `1 / m`-tight `SurjLower`/`SurjUpper`
approximate-counting witnesses in `APX_1` via `dWPHP` (`finite_surj_approx_exists`,
`dwphpCoveringPrinciple_holds`), sharply juxtaposed against exact `#P`-hardness
(`val79_sat_to_monotone2sat`, `val79_sat_to_indSet`) and the choice-free `APC_1 ⊈ APX_1`
(`rwPHP`) separation (`i13_choice_free_synthesis`). -/
theorem valiant79_apx1_approximate_vs_exact_bridge :
    (∀ {n m : ℕ} (_ : 0 < m) (F : Mon2SATFormula n),
      let P : Fin (2 ^ n) → Bool := fun idx => evalMon2SAT F (assignAt n idx)
      countMon2SAT F = PNP.ProbabilisticBoundedArithmeticAPX1.countPred P ∧
      ∃ k : ℕ, k ≤ m ∧
        PNP.ProbabilisticBoundedArithmeticAPX1.SurjLower P m k ∧
        PNP.ProbabilisticBoundedArithmeticAPX1.SurjUpper P m (k + 1)) ∧
    (∀ {n m : ℕ} (_ : 0 < m) (G : SimpleGraphSpec n),
      let P : Fin (2 ^ n) → Bool := fun idx => decide (IsIndSet G (assignToFinset (assignAt n idx)))
      countIndSet G = PNP.ProbabilisticBoundedArithmeticAPX1.countPred P ∧
      countVertexCover G = PNP.ProbabilisticBoundedArithmeticAPX1.countPred P ∧
      ∃ k : ℕ, k ≤ m ∧
        PNP.ProbabilisticBoundedArithmeticAPX1.SurjLower P m k ∧
        PNP.ProbabilisticBoundedArithmeticAPX1.SurjUpper P m (k + 1)) ∧
    PNP.ProbabilisticBoundedArithmeticAPX1.DWPHPCoveringPrinciple ∧
    (¬ PNP.ProbabilisticBoundedArithmeticAPX1.APX1Proof []
        PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence ∧
      PNP.ProbabilisticBoundedArithmeticAPX1.APC1Proof []
        PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence) ∧
    (Nonempty (CountTuringRed satSize mon2SATSize probSAT probMon2SAT) ∧
      Nonempty (CountTuringRed satSize graphSize probSAT probIndSet)) := by
  refine ⟨fun {n _} hm F => ?_, fun {n _} hm G => ?_,
    PNP.ProbabilisticBoundedArithmeticAPX1.dwphpCoveringPrinciple_holds,
    ⟨PNP.ProbabilisticBoundedArithmeticAPX1.i13_choice_free_synthesis.2.1.2.2.1,
     PNP.ProbabilisticBoundedArithmeticAPX1.i13_choice_free_synthesis.2.1.2.1⟩,
    ⟨⟨val79_sat_to_monotone2sat⟩, ⟨val79_sat_to_indSet⟩⟩⟩
  · exact ⟨countMon2SAT_eq_countPred F,
      PNP.ProbabilisticBoundedArithmeticAPX1.finite_surj_approx_exists (Nat.two_pow_pos n) hm _⟩
  · refine ⟨countIndSet_eq_countPred G, ?_, ?_⟩
    · rw [countVertexCover_eq_countIndSet]; exact countIndSet_eq_countPred G
    · exact PNP.ProbabilisticBoundedArithmeticAPX1.finite_surj_approx_exists (Nat.two_pow_pos n) hm _

end APX1ApproximateCountingBridge

/-! ## Section 4: Master Atlas Packages (`valiant79_enumeration_reliability_atlas`) -/

section GrandAtlas

/-- **Unified Valiant (1979b) Enumeration & Reliability Atlas Package
(`EnumerationReliabilityValiant79AtlasPackage`):**
Bundles all unconditional Valiant (1979b) `#P`-hardness reductions, decision-vs.-counting separations,
concrete kernel witnesses, algebraic `VNP`/permanent identities, proof-complexity `#IS`/`#VC`
atlases, `APX_1`/`dWPHP` approximate-counting vs. exact-counting bridges, and choice-free /
`seven_way_not_inP_satWord_equivalence` barrier results from `GrandBarrierSynthesis`. -/
structure EnumerationReliabilityValiant79AtlasPackage : Prop where
  -- Constructive `#3SAT ≤_T^p #MONOTONE-2SAT` and `#SAT ≤_T^p #MONOTONE-2SAT` reductions.
  monotone2sat_sharpP_hard :
    Nonempty (CountTuringRed threeSATSize mon2SATSize probThreeSAT probMon2SAT) ∧
    Nonempty (CountTuringRed satSize mon2SATSize probSAT probMon2SAT) ∧
    (∀ {n : ℕ} (F : Mon2SATFormula n), evalMon2SAT F (fun _ => true) = true ∧ 1 ≤ countMon2SAT F)
  -- Constructive `#3SAT`/`#SAT ≤_T^p #INDEPENDENT-SET` / `#VERTEX-COVER` and parsimonious equivalences.
  indset_and_vc_sharpP_hard :
    Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probIndSet) ∧
    Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probVertexCover) ∧
    Nonempty (CountTuringRed satSize graphSize probSAT probIndSet) ∧
    Nonempty (CountTuringRed satSize graphSize probSAT probVertexCover) ∧
    Nonempty (ParsimoniousEquiv mon2SATSize graphSize probMon2SAT probVertexCover) ∧
    Nonempty (ParsimoniousEquiv graphSize graphSize probVertexCover probIndSet)
  -- Constructive `#01-PERMANENT ≤_T^p #ALL-MATCHINGS` and `#PERFECT-MATCHINGS ≤_T^p #ALL-MATCHINGS`.
  all_matchings_sharpP_hard :
    Nonempty (CountTuringRed matrix01Size graphSize probPerm01 probAllMatchings) ∧
    Nonempty (CountTuringRed evenGraphSize graphSize probPerfMatch probAllMatchings) ∧
    Nonempty (ParsimoniousRed matrix01Size evenGraphSize probPerm01 probPerfMatch) ∧
    (∀ {n : ℕ} (G : SimpleGraphSpec n), isMatching G ∅ ∧ 1 ≤ countMatchings G)
  -- Constructive `#ST-CONNECTEDNESS` two-terminal network reliability `#P`-hardness.
  st_reliability_sharpP_hard :
    Nonempty (CountTuringRed threeSATSize stGraphSize probThreeSAT probSTConn) ∧
    Nonempty (CountTuringRed satSize stGraphSize probSAT probSTConn) ∧
    Nonempty (CountTuringRed bipGraphSize stGraphSize probBipVC probSTConn) ∧
    Nonempty (CountTuringRed mon2SATSize stGraphSize probMon2SAT probSTConn) ∧
    Nonempty (CountTuringRed graphSize stGraphSize probVertexCover probSTConn) ∧
    Nonempty (CountTuringRed graphSize stGraphSize probIndSet probSTConn) ∧
    (∀ {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n),
      (2 : ℚ) ^ (activeEdges G).card * stReliabilityHalf G s t = (countSTConn G s t : ℚ) ∧
      (decideSTReachable G s t = true ↔
        Relation.ReflTransGen (fun u v : Fin n => G.adj u v = true) s t))
  -- Concrete kernel-checked witnesses on `C_4`, `P_3`, `K_3`, and `tinyThreeCNF`.
  concrete_witnesses :
    (countIndSet c4Graph = 7 ∧ countPerfMatch c4Graph = 2 ∧ countMatchings c4Graph = 7 ∧
      countMatchings (attachLeaves c4Graph 0) = 7 ∧
      countMatchings (attachLeaves c4Graph 4) = 727) ∧
    (countMon2SAT p3Mon2SAT = 5 ∧ countIndSet p3Graph = 5 ∧ countVertexCover p3Graph = 5) ∧
    ((activeEdges k3Graph).card = 3 ∧
      countSTConn k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 5 ∧
      stReliabilityHalf k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 5 / 8) ∧
    (satCount3 tinyThreeCNF = 2)
  -- Algebraic `VNP` & permanent bridge (`IdealProofSystem` + `ValiantPermanentAssembly`).
  algebraic_vnp_bridge :
    (∀ {n : ℕ} (A : Matrix01 n),
      (probPerm01 ⟨n, A⟩ : ℤ) = PNP.ValiantPermanentSelfReduce.permMat n (matrix01ToInt A)) ∧
    (∀ {n : ℕ} (Φ : ThreeCNF n),
      (PNP.IdealProofSystem.permanentFamily ℤ).evalHom (RingHom.id ℤ)
        (PNP.ValiantPermanentAssembly.valiantDim n Φ.length)
        (PNP.ValiantPermanentSelfReduce.flatMat
          (PNP.ValiantPermanentAssembly.valiantMatrix Φ)) =
        4 ^ (3 * Φ.length) * (probThreeSAT ⟨n, Φ⟩ : ℤ)) ∧
    (∀ (R : Type) [CommRing R],
      PNP.IdealProofSystem.InVNP R (PNP.IdealProofSystem.permanentFamily R))
  -- Propositional `#IS` / `#VC` proof-complexity atlas (`GraphIndependentSetProofComplexityAtlas`).
  proof_complexity_atlas :
    PNP.GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage
  -- Approximate counting `APX_1` / `dWPHP` vs. exact `#P`-hardness bridge.
  apx1_approx_vs_exact :
    (∀ {n m : ℕ} (_ : 0 < m) (F : Mon2SATFormula n),
      let P : Fin (2 ^ n) → Bool := fun idx => evalMon2SAT F (assignAt n idx)
      countMon2SAT F = PNP.ProbabilisticBoundedArithmeticAPX1.countPred P ∧
      ∃ k : ℕ, k ≤ m ∧
        PNP.ProbabilisticBoundedArithmeticAPX1.SurjLower P m k ∧
        PNP.ProbabilisticBoundedArithmeticAPX1.SurjUpper P m (k + 1)) ∧
    PNP.ProbabilisticBoundedArithmeticAPX1.DWPHPCoveringPrinciple ∧
    ¬ PNP.ProbabilisticBoundedArithmeticAPX1.APX1Proof []
      PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence
  -- Constructive choice-free separations & 7-way `¬InP satWord` equivalence (`GrandBarrierSynthesis`).
  grand_barrier_choice_free :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (∀ w N₀ : ℕ, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true))

/-- **Unconditional Valiant (1979b) Atlas (`valiant79_enumeration_reliability_atlas`):**
Constructively inhabits `EnumerationReliabilityValiant79AtlasPackage` without assuming
`Consistent Peano` or any custom axioms. -/
theorem valiant79_enumeration_reliability_atlas :
    EnumerationReliabilityValiant79AtlasPackage where
  monotone2sat_sharpP_hard := val79_monotone2sat_sharpP_hard
  indset_and_vc_sharpP_hard := val79_indset_and_vc_sharpP_hard
  all_matchings_sharpP_hard := val79_all_matchings_sharpP_hard
  st_reliability_sharpP_hard := val79_st_reliability_sharpP_hard
  concrete_witnesses :=
    ⟨⟨c4Graph_indSet_and_vc_count.1, c4Graph_matching_counts.2.2.2.1,
      c4Graph_matching_counts.2.2.2.2, c4Graph_interpolation_witness.1,
      c4Graph_interpolation_witness.2.2.2.2.1⟩,
     ⟨p3Graph_mon2sat_indSet_witness.1, p3Graph_mon2sat_indSet_witness.2.1,
      p3Graph_mon2sat_indSet_witness.2.2.1⟩,
     ⟨k3Graph_st_reliability_witness.1, k3Graph_st_reliability_witness.2.1,
      k3Graph_st_reliability_witness.2.2.2.1⟩,
     tinyThreeCNF_counting_recovery_witness.1⟩
  algebraic_vnp_bridge :=
    ⟨valiant79_algebraic_vnp_permanent_bridge.1,
     valiant79_algebraic_vnp_permanent_bridge.2.1,
     valiant79_algebraic_vnp_permanent_bridge.2.2.2.2.1⟩
  proof_complexity_atlas :=
    PNP.GraphIndependentSetProofComplexityAtlas.graph_independent_set_proof_complexity_grand_atlas
  apx1_approx_vs_exact :=
    ⟨valiant79_apx1_approximate_vs_exact_bridge.1,
     valiant79_apx1_approximate_vs_exact_bridge.2.2.1,
     valiant79_apx1_approximate_vs_exact_bridge.2.2.2.1.1⟩
  grand_barrier_choice_free :=
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     by
       have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
       exact h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans
         (h7.2.2.2.2.1.trans h7.2.2.2.2.2))))⟩

/-- **Grand Peano-Grounded Enumeration, Reliability, Proof-Complexity, & Barrier Atlas
(`valiant79_enumeration_reliability_grand_atlas`):**
Unites `valiant79_enumeration_reliability_atlas` with `val79_easy_decision_hard_counting_contrast`,
`i13_apx1_vs_apc1_rwphp_synthesis`, `unconditional_proved_separations_and_conservativity_panorama`,
and `four_barrier_and_escape_route_synthesis` under `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem valiant79_enumeration_reliability_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    EnumerationReliabilityValiant79AtlasPackage ∧
    (Nonempty (CountTuringRed threeSATSize mon2SATSize probThreeSAT probMon2SAT) ∧
      Nonempty (CountTuringRed matrix01Size graphSize probPerm01 probAllMatchings) ∧
      Nonempty (CountTuringRed threeSATSize stGraphSize probThreeSAT probSTConn)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : ℕ) (w : PNP.GrandBarrierSynthesis.Word),
        w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : ℕ),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) :=
  ⟨valiant79_enumeration_reliability_atlas,
   ⟨⟨val79_3sat_to_monotone2sat⟩, ⟨val79_perm01_to_allMatchings⟩, ⟨val79_3sat_to_stReliability⟩⟩,
   PNP.ProbabilisticBoundedArithmeticAPX1.i13_apx1_vs_apc1_rwphp_synthesis.2.2.2.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.2⟩

end GrandAtlas

end PNP.EnumerationReliabilityValiant79Atlas

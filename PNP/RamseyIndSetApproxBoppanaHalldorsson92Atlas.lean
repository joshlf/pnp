/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH92IndSetApproximationTheorem
import PNP.RamseyProofComplexityAtlas
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.AC0KCliqueLowerBoundAtlas
import PNP.GraphColoringAndHajosEFAtlas
import PNP.GrandBarrierSynthesis

/-!
# Boppana–Halldórsson (1992) Ramsey-Exclusion Independent-Set & Clique Approximation Atlas

Master Lean 4 unification bridging the constructive Boppana–Halldórsson (1992) graph approximation
suite (`BH92RamseySubgraphCore`, `BH92CliqueRemovalApproxCore`, `BH92IndSetApproximationTheorem`)
with five proof-complexity, circuit-complexity, and barrier synthesis modules:

1. **`PNP.RamseyProofComplexityAtlas`:**
   - Exact graph/assignment translation (`bhGraphOfAssignment`), proving that on every `N`-vertex
     Ramsey instance with `Nat.choose (s + t - 2) (s - 1) ≤ N` (`1 ≤ s, 1 ≤ t`), deterministic
     `O(N²)` `ramseySplit` explicitly returns either an `s`-clique or a `t`-independent set,
     witnessing `(ramseyCNF s t N).Unsatisfiable` directly alongside
     `ramsey_proof_complexity_and_tfnp_atlas`, `ramsey_tfnp_and_bounded_arith_atlas`, and the
     Erdős (1947) `2 · log₂ N` algorithmic Ramsey ceiling (`erdos_ramsey_algorithmic_ceiling`).
2. **`PNP.GraphIndependentSetProofComplexityAtlas`:**
   - Bidirectional isomorphism `bhGraphToSimpleGraphSpec` / `simpleGraphSpecToBHGraph` preserving
     `IsIndepSet ↔ IndependentSetAndVertexCoverCNFCore.IsIndSet` and `indepNumber = indNumber`.
   - Juxtaposes Beame–Impagliazzo–Sabharwal (2007) `2^{Ω(n / Δ²)}` `DAGRes` / `TreeRes` / `CDCL`
     refutation lower bounds on sparse random graphs (`goodBISRandomGraphs`) and polynomial `O(n²)`
     `DAGRes` collapse under `HasCliqueCover` against `O(n³)` `cliqueRemoval`'s unconditional
     `80 · n / (log₂ n)²` ratio and exact `α = |cliqueRemoval| = m` recovery on `m · K_r`.
3. **`PNP.AC0KCliqueLowerBoundAtlas`:**
   - Contrasts Rossman's `AC⁰` planted-clique `ω(n^{k/4})` lower bound (`RossmanInvisibility`,
     non-vacuous at `C(n, k) + 1`) and unconditional `4`-clique non-monotone wire threshold
     (`6 · wires ≥ (11 / 24) · C(n, 2)`) against `bh92_clique_approx_via_complement`'s
     `80 · n / (log₂ n)²` clique approximation and `K_t`-free `Ω(n^{1/(t-1)})` bounds.
4. **`PNP.GraphColoringAndHajosEFAtlas`:**
   - Equivalence `IsKColorable G χ ↔ IsColorable (simpleGraphSpecToBHGraph G) χ`, pairing
     iterated `bh92Coloring` (`≤ (320 · χ + 16) · n / (log₂ n)²` colors, e.g. `≤ 976 · n / (log₂ n)²`
     for `3`-colorable graphs, and `≤ 4 · n^{1 - 1/(t-1)}` when `K_t`-free) and Turán greedy
     contrast (`greedyMinDeg_fooled_by_clique_plus_sparse`) with Hajós `≡_p EF`, BCMM `2^{Ω(n)}`
     random `3`-coloring lower bounds, and Diffie–Hellman non-interpolation.
5. **`PNP.GrandBarrierSynthesis`:**
   - Unites the four Boppana–Halldórsson theorems with choice-free constructive separations,
     `7`-way `¬InP satWord` equivalence, and four-barrier synthesis (`[Entailment.Consistent Peano]`).

## Scope, Exact Indexing, and Prior-Work Credit

- **Exact Erdős–Szekeres Indexing for `ramseySplit`:** For every nonempty `S`, `ramseySplit`
  unconditionally proves `S.card + 1 ≤ Nat.choose (C.card + I.card) C.card`, equivalently
  `S.card < Nat.choose ((C.card + 1) + (I.card + 1) - 2) ((C.card + 1) - 1)` (necessary at boundary
  cases such as `K_2`, where `|S| = 2`, `|C| = 2`, `|I| = 1`, and `choose 3 2 = 3 > 2`).
- **Complementary `n^{1 - ε}` PCP / Håstad Inapproximability Ceiling:** The `O(n / (log₂ n)²)`
  approximation ratio proved here is an unconditional worst-case polynomial-time upper bound.
  Complementary conditional hardness results ruling out `n^{1 - ε}` polynomial-time approximation
  for Maximum Independent Set / Maximum Clique (Håstad *Acta Math.* 1999; Zuckerman 2007 via the
  PCP theorem under `NP ≠ P` / `ZPP ≠ NP`) are outside the scope of this formalization, and
  unrelativized `P vs NP` remains neutral in `PNP.GrandBarrierSynthesis`.
- **Credit to `cslib-frontier`:** Foundational Ramsey-number existence and bounds over Mathlib
  `SimpleGraph` are mechanized independently in `cslib-frontier` (`SimpleGraph/Ramsey/Erdos.lean`
  and `ExplicitRamsey`). This chain complements that work by formalizing constructive
  polynomial-time Ramsey-exclusion approximation algorithms (`ramseySplit`, `cliqueRemoval`,
  `bh92Coloring`), their exact `80 · n / (log₂ n)²` and `K_t`-free guarantees, concrete small and
  fooling witnesses, and cross-domain bridges into proof and circuit complexity.

## References

- Ravi Boppana and Magnús M. Halldórsson (1992), *"Approximating maximum independent sets by
  excluding subgraphs"*, *BIT Numerical Mathematics* 32(2):180–196 (`doi:10.1007/bf01994876`;
  *SWAT 1990*, LNCS, pp. 13–25, `doi:10.1007/3-540-52846-6_74`).
-/

set_option autoImplicit false

namespace PNP.RamseyIndSetApproxBoppanaHalldorsson92Atlas

open PNP.BH92RamseySubgraphCore
open PNP.BH92CliqueRemovalApproxCore
open PNP.BH92IndSetApproximationTheorem
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore
  (IsIndSet HasIndSet indNumber HasCliqueCover cliqueUnionGraph cliqueCover_no_indSet
   card_le_indNumber exists_indSet_card_eq_indNumber indSetCNF indSetCNF_unsat_iff_alpha_lt_k)
open PNP.GraphKColoringCNFCore (IsProperKColoring IsKColorable)
open PNP.PropositionalRamseyCore
  (ramseyNumVars graphEdge ramseyCNF diagRamseyCNF IsMonochromaticFinset
   eval_ramseyCNF_eq_true_finset_iff erdos_ramsey_sat_two_pow_half ramsey_three_three_exact)

/-! ## Section 1: Graph Isomorphisms & Constructive Ramsey Threshold Extraction -/

/-- Convert a `BHGraph n` into a `PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n`. -/
def bhGraphToSimpleGraphSpec {n : Nat} (G : BHGraph n) : SimpleGraphSpec n where
  adj := G.adj
  symm := G.symm
  irrefl := G.irrefl

/-- Convert a `PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n` into a `BHGraph n`. -/
def simpleGraphSpecToBHGraph {n : Nat} (G : SimpleGraphSpec n) : BHGraph n where
  adj := G.adj
  symm := G.symm
  irrefl := G.irrefl

/-- Converting `BHGraph n → SimpleGraphSpec n → BHGraph n` is definitionally the identity. -/
theorem bhGraph_simpleGraphSpec_roundtrip {n : Nat} (G : BHGraph n) :
    simpleGraphSpecToBHGraph (bhGraphToSimpleGraphSpec G) = G := by
  cases G
  rfl

/-- Converting `SimpleGraphSpec n → BHGraph n → SimpleGraphSpec n` is definitionally the identity. -/
theorem simpleGraphSpec_bhGraph_roundtrip {n : Nat} (G : SimpleGraphSpec n) :
    bhGraphToSimpleGraphSpec (simpleGraphSpecToBHGraph G) = G := by
  cases G
  rfl

/-- Exact equivalence of `IsIndepSet` on `BHGraph n` and `IsIndSet` on `SimpleGraphSpec n`. -/
theorem isIndepSet_iff_simpleGraphSpec_isIndSet {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    IsIndepSet G S ↔ IsIndSet (bhGraphToSimpleGraphSpec G) S :=
  Iff.rfl

/-- Exact equivalence of `IsIndepSet` on `simpleGraphSpecToBHGraph G` and `IsIndSet G`. -/
theorem simpleGraphSpec_isIndepSet_iff {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    IsIndepSet (simpleGraphSpecToBHGraph G) S ↔ IsIndSet G S :=
  Iff.rfl

/-- Independence number is preserved identically under `BHGraph ↔ SimpleGraphSpec`. -/
theorem indepNumber_eq_simpleGraphSpec_indNumber {n : Nat} (G : BHGraph n) :
    indepNumber G = indNumber (bhGraphToSimpleGraphSpec G) := by
  apply Nat.le_antisymm
  · obtain ⟨I, hcard, hI⟩ := exists_indepSet_card_eq_indepNumber G
    rw [← hcard]
    exact card_le_indNumber ((isIndepSet_iff_simpleGraphSpec_isIndSet G I).mp hI)
  · obtain ⟨I, hcard, hI⟩ := exists_indSet_card_eq_indNumber (bhGraphToSimpleGraphSpec G)
    rw [← hcard]
    exact card_le_indepNumber ((isIndepSet_iff_simpleGraphSpec_isIndSet G I).mpr hI)

/-- Dual form of independence-number equality starting from `SimpleGraphSpec n`. -/
theorem simpleGraphSpec_indNumber_eq_indepNumber {n : Nat} (G : SimpleGraphSpec n) :
    indepNumber (simpleGraphSpecToBHGraph G) = indNumber G := by
  have h := indepNumber_eq_simpleGraphSpec_indNumber (simpleGraphSpecToBHGraph G)
  simpa [simpleGraphSpec_bhGraph_roundtrip G] using h

/-- An `m`-clique cover on `G : SimpleGraphSpec n` bounds both `indepNumber` and the size of
`(cliqueRemoval (simpleGraphSpecToBHGraph G))` by `m`. -/
theorem hasCliqueCover_bounds_cliqueRemoval {n m : Nat} (G : SimpleGraphSpec n)
    (hcov : HasCliqueCover G m) :
    indepNumber (simpleGraphSpecToBHGraph G) ≤ m ∧
    (cliqueRemoval (simpleGraphSpecToBHGraph G)).card ≤ m := by
  have hno : ¬ HasIndSet G (m + 1) := by
    have hk : 2 ≤ m + 1 → HasCliqueCover G ((m + 1) - 1) → ¬ HasIndSet G (m + 1) :=
      cliqueCover_no_indSet
    by_cases hm0 : m = 0
    · subst hm0
      rintro ⟨S, hcard, _⟩
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      rcases hcov with ⟨κ, _⟩
      exact Fin.elim0 (κ v)
    · exact hk (by omega) hcov
  have hlt : indNumber G < m + 1 :=
    (PNP.IndependentSetAndVertexCoverCNFCore.indNumber_lt_iff_not_hasIndSet G).mpr hno
  have hα_le : indepNumber (simpleGraphSpecToBHGraph G) ≤ m := by
    rw [simpleGraphSpec_indNumber_eq_indepNumber G]
    omega
  exact ⟨hα_le, (cliqueRemoval_valid (simpleGraphSpecToBHGraph G)).2.1.trans hα_le⟩

/-- Exact equivalence between `PNP.GraphKColoringCNFCore.IsKColorable G χ` and
`BH92IndSetApproximationTheorem.IsColorable (simpleGraphSpecToBHGraph G) χ`. -/
theorem isKColorable_iff_bh92IsColorable {n χ : Nat} (G : SimpleGraphSpec n) :
    IsKColorable G χ ↔ IsColorable (simpleGraphSpecToBHGraph G) χ := by
  constructor
  · rintro ⟨col, hcol⟩
    exact ⟨fun v => (col v).val, fun v => (col v).isLt, fun u v hadj heq =>
      hcol u v hadj (Fin.ext heq)⟩
  · rintro ⟨col, hlt, hprop⟩
    exact ⟨fun v => ⟨col v, hlt v⟩, fun u v hadj heq =>
      hprop u v hadj (congrArg Fin.val heq)⟩

/-- **Constructive Algorithmic Ramsey Threshold (`ramseySplit_erdos_szekeres_witness`):**
for all `1 ≤ s, t` and `Nat.choose (s + t - 2) (s - 1) ≤ N`, running `ramseySplit G Finset.univ`
for `≤ N ^ 2` steps produces `(C, I)` such that either `C` is a clique with `s ≤ C.card` or `I` is
an independent set with `t ≤ I.card`. -/
theorem ramseySplit_erdos_szekeres_witness {s t N : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : Nat.choose (s + t - 2) (s - 1) ≤ N) (G : BHGraph N) :
    let res := ramseySplit G Finset.univ
    ramseySplitWork G Finset.univ ≤ N ^ 2 ∧
    ((IsClique G res.1 ∧ s ≤ res.1.card) ∨ (IsIndepSet G res.2 ∧ t ≤ res.2.card)) := by
  refine ⟨?_, ?_⟩
  · simpa [Finset.card_univ, Fintype.card_fin] using ramseySplitWork_le_sq G Finset.univ
  · have hbin := ramseySplit_choose_bound G Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hbin
    by_contra hneither
    rw [not_or] at hneither
    have hC_lt : (ramseySplit G Finset.univ).1.card < s := by
      by_contra hge
      exact hneither.1 ⟨ramseySplit_isClique G Finset.univ, Nat.le_of_not_lt hge⟩
    have hI_lt : (ramseySplit G Finset.univ).2.card < t := by
      by_contra hge
      exact hneither.2 ⟨ramseySplit_isIndepSet G Finset.univ, Nat.le_of_not_lt hge⟩
    have hC_le : (ramseySplit G Finset.univ).1.card ≤ s - 1 := Nat.le_pred_of_lt hC_lt
    have hI_le : (ramseySplit G Finset.univ).2.card ≤ t - 1 := Nat.le_pred_of_lt hI_lt
    have hmono := choose_add_mono hC_le hI_le
    have hadd : (s - 1) + (t - 1) = s + t - 2 := by omega
    rw [hadd] at hmono
    omega

/-- Algorithmic witness refutation of `ramseyCNF s t N`: for every assignment `σ`,
`ramseySplit (bhGraphOfAssignment σ) Finset.univ` produces an explicit subset witnessing
`(ramseyCNF s t N).eval σ = false` whenever `Nat.choose (s + t - 2) (s - 1) ≤ N` (`1 ≤ s, t`). -/
theorem ramseySplit_refutes_ramseyCNF {s t N : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : Nat.choose (s + t - 2) (s - 1) ≤ N)
    (σ : PNP.FiniteSearch.Assignment (ramseyNumVars N)) :
    (ramseyCNF s t N).eval σ = false := by
  have hw := (ramseySplit_erdos_szekeres_witness hs ht hN (bhGraphOfAssignment σ)).2
  cases hev : (ramseyCNF s t N).eval σ with
  | false => rfl
  | true =>
      exfalso
      have hsem := (eval_ramseyCNF_eq_true_finset_iff σ).mp hev
      rcases hw with ⟨hC, hC_ge⟩ | ⟨hI, hI_ge⟩
      · obtain ⟨C', hsub, hC'card⟩ := Finset.exists_subset_card_eq hC_ge
        have hC' := isClique_subset hsub hC
        exact hsem.1 ⟨C', hC'card, fun u hu v hv hne => hC' u hu v hv hne⟩
      · obtain ⟨I', hsub, hI'card⟩ := Finset.exists_subset_card_eq hI_ge
        have hI' := isIndepSet_subset hsub hI
        exact hsem.2 ⟨I', hI'card, fun u hu v hv _ => hI' u hu v hv⟩

/-! ## Section 2: Bridge 1 — `PNP.RamseyProofComplexityAtlas` vs. Boppana–Halldórsson (1992) -/

section RamseyProofComplexityBridge

open PNP.FiniteSearch (Assignment)
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation)
open PNP.TC0Frege (PKTRefutation)
open PNP.BussFregePHP (FregeRefutation)
open PNP.WeakPigeonholeTFNPSubclasses (PV1RamseyInstance RamseyAvoidanceBridge)
open PNP.APC1WitnessingAndPPLS (T12PlusWPHPProof)
open PNP.APC2HigherApproxCounting (APC2Proof dwphp2Form)
open PNP.BussS12Witnessing (succFunc)
open PNP.RelativizedAPC2Core (RelAPC2Proof)
open PNP.RelativizedAPC1VsAPC2 (RelAPC1Proof)
open PNP.RelativizedBoundedArithmetic (wphpForm)
open PNP.PropositionalRamseyCore
open PNP.RamseyFregeUpperBounds
open PNP.RamseyResolutionAndFregeBounds
open PNP.RamseyBoundedArithAndTFNP
open PNP.RamseyProofComplexityAtlas

/-- Cross-domain bridge package linking `PNP.RamseyProofComplexityAtlas` with constructive
Boppana–Halldórsson Ramsey splitting, `CliqueRemoval`, and the Erdős `2 · log₂ N` ceiling. -/
structure BH92RamseyProofComplexityBridgePackage : Prop where
  -- Constructive `O(N²)` `ramseySplit` explicitly refutes `ramseyCNF s t N` at the E-S threshold.
  constructive_ramseySplit_witness :
    ∀ {s t N : Nat}, 1 ≤ s → 1 ≤ t → Nat.choose (s + t - 2) (s - 1) ≤ N →
      (∀ G : BHGraph N, ramseySplitWork G Finset.univ ≤ N ^ 2 ∧
        ((IsClique G (ramseySplit G Finset.univ).1 ∧
          s ≤ (ramseySplit G Finset.univ).1.card) ∨
         (IsIndepSet G (ramseySplit G Finset.univ).2 ∧
          t ≤ (ramseySplit G Finset.univ).2.card))) ∧
      (∀ σ : Assignment (ramseyNumVars N), (ramseyCNF s t N).eval σ = false)
  -- Unconditional `O(n³)` `CliqueRemoval` `80 · n / (log₂ n)²` ratio and Erdős (1947) ceiling.
  bh92_vs_erdos_ceiling :
    (∀ {n : Nat}, 2 ≤ n → ∀ G : BHGraph n,
      IsIndepSet G (cliqueRemoval G) ∧
      ((indepNumber G : ℝ) / ((cliqueRemoval G).card : ℝ)) ≤
        80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
    (∀ {m : Nat}, 2 ≤ m →
      let N := 2 ^ m
      ∃ G : BHGraph N,
        cliqueNumber G < 2 * m ∧ indepNumber G < 2 * m ∧
        ∀ C I : Finset (Fin N), IsClique G C → IsIndepSet G I →
          (max C.card I.card : ℝ) < 2 * Real.logb 2 (N : ℝ) ∧
          (C.card : ℝ) + (I.card : ℝ) < 4 * Real.logb 2 (N : ℝ)) ∧
    ((cliqueNumber cycle5Graph + indepNumber cycle5Graph = 4 ∧
        ((cliqueNumber cycle5Graph : ℝ) + (indepNumber cycle5Graph : ℝ) < 2 * Real.logb 2 5)) ∧
      ((diagRamseyCNF 3 5).eval pentagonAssign = true ∧
        (diagRamseyCNF 3 6).Unsatisfiable))
  -- Pillar I–III of `PNP.RamseyProofComplexityAtlas` (E-S/Erdős, Frege UBs, Pudlák `DAGRes`/`AC⁰`).
  propositional_ramsey_phase_and_proof_bounds :
    ((∀ {s t N : Nat}, 2 ≤ s → 2 ≤ t → Nat.choose (s + t - 2) (s - 1) ≤ N →
        (ramseyCNF s t N).Unsatisfiable) ∧
      (∀ {k N : Nat}, 3 ≤ k → N ≤ 2 ^ ((k - 1) / 2) →
        2 * Nat.choose N k < 2 ^ (Nat.choose k 2) ∧
        ∃ σ : Assignment (ramseyNumVars N), (diagRamseyCNF k N).eval σ = true) ∧
      (∀ {k : Nat}, 4 ≤ k →
        2 ^ (k / 2) < diagRamseyNumber k ∧
        diagRamseyNumber k ≤ 4 ^ (k - 1) ∧
        (diagRamseyCNF k (diagRamseyNumber k)).Unsatisfiable ∧
        ∃ σ : Assignment (ramseyNumVars (diagRamseyNumber k - 1)),
          (diagRamseyCNF k (diagRamseyNumber k - 1)).eval σ = true)) ∧
    ((∀ k N : Nat, 4 ^ k ≤ N →
        ∃ π : PKTRefutation (diagRamseyCNF k N) 2,
          π.symbolSize ≤ 5000000 * ((diagRamseyCNF k N).length + 2) ^ 18) ∧
      (∀ k N : Nat, 4 ^ k ≤ N →
        ∃ π : FregeRefutation (diagRamseyCNF k N),
          π.symbolSize ≤
            2 ^ 77 * (2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34)) ∧
    ((let E := 5 ^ 6
      ∀ K : Nat, 8 * E ≤ K →
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
          2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * π.size) ∧
      (∀ d C D : Nat, ∃ K : Nat, 4 ≤ K ∧
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
          C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize))
  -- Pillar IV of `PNP.RamseyProofComplexityAtlas` (`TFNP`, bounded arithmetic, `RAMSEY ⊈ PLS`).
  ramsey_tfnp_and_bounded_arith :
    (∀ {k : Nat}, 2 ≤ k → ∀ inst : SuccinctRamseyInstance k,
      ∃ w : SuccinctRamseyWitness k, inst.checkWitness w = true) ∧
    (∀ {k N M : Nat}, 4 ≤ k → 4 ^ k ≤ N → M ≤ 2 ^ (k / 2) →
      ∃ H : Assignment (ramseyNumVars M),
        (diagRamseyCNF k M).eval H = true ∧
        ∀ f : Fin N → Fin M,
          (∃ w : QueryRamseyWitness N,
            checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true) ∧
          ∀ w : QueryRamseyWitness N,
            checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true →
            ∃ p : Fin N × Fin N,
              findCollisionInList f w.verts = some p ∧
              p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2) ∧
    ((∀ {ctx : Nat} (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
      (∀ {ctx : Nat} (B : RamseyAvoidanceBridge ctx) (I : PV1RamseyInstance ctx),
        (∃ π : T12PlusWPHPProof true [] [B.toLossyCode.toSearchProblem.toSigma1b],
          π.maxAxDepth ≤ 2) ∧
        APC2Proof [] [dwphp2Form (.app (.ofPV1 1 succFunc) (fun _ => .ofPV1 B.toDWPHP.domBound))
          (.ofPV1 B.toDWPHP.fRaw)] ∧
        (∀ ρ : Fin ctx → Nat, ∃ w, I.IsSolution ρ w)) ∧
      (Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) ∧
        ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] []))) ∧
    (∀ {k N d : Nat} {State : Type}, 4 ≤ k → 4 ^ k ≤ N →
      ∀ R : BlackBoxPLSReduction N State, R.MaxDepth d → 8 * d + k ≤ 2 ^ (k / 2) →
      (∀ σ : Assignment (ramseyNumVars N),
        ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness k k σ w = true) ∧
      (∃ (σ : Assignment (ramseyNumVars N)) (sStar : State),
        R.IsLocalOpt σ sStar ∧
        checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false))

/-- **Bridge 1 (`bridge_ramsey_proof_complexity_vs_bh92`):** constructive realization of
`BH92RamseyProofComplexityBridgePackage`. -/
theorem bridge_ramsey_proof_complexity_vs_bh92 :
    BH92RamseyProofComplexityBridgePackage where
  constructive_ramseySplit_witness := fun hs ht hN =>
    ⟨fun G => ramseySplit_erdos_szekeres_witness hs ht hN G,
     fun σ => ramseySplit_refutes_ramseyCNF hs ht hN σ⟩
  bh92_vs_erdos_ceiling :=
    let hc5 := erdos_ramsey_upper_ceiling_c5
    ⟨fun {_n} hn G =>
       let h := bh92_clique_removal_indset_approx hn G
       ⟨h.1, h.2.2.2.2.2⟩,
     fun {_m} hm => erdos_ramsey_algorithmic_ceiling hm,
     ⟨⟨hc5.1, hc5.2.1⟩, hc5.2.2⟩⟩
  propositional_ramsey_phase_and_proof_bounds :=
    let ha := ramsey_proof_complexity_and_tfnp_atlas
    ⟨ha.1, ⟨ha.2.1.2.1, ha.2.1.2.2⟩, ⟨ha.2.2.1.1, ha.2.2.1.2.2⟩⟩
  ramsey_tfnp_and_bounded_arith :=
    let ht := ramsey_tfnp_and_bounded_arith_atlas
    ⟨ht.1, ht.2.1, ⟨ht.2.2.1.1, ht.2.2.1.2.1, ht.2.2.1.2.2.2⟩, ht.2.2.2.2⟩

end RamseyProofComplexityBridge

/-! ## Section 3: Bridge 2 — `PNP.GraphIndependentSetProofComplexityAtlas` vs. `CliqueRemoval` -/

section GraphIndependentSetBridge

open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.PigeonholeTreeResolution (TreeResProof)
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.BISRandomGraphIndSetConcentration
  (bisAlphaK goodBISRandomGraphs)
open PNP.GraphIndependentSetProofComplexityAtlas

/-- Cross-domain bridge uniting `GraphIndependentSetProofComplexityAtlasPackage` with deterministic
`O(n³)` `cliqueRemoval` on `SimpleGraphSpec n`, clique-cover exactness (`m · K_r`), and BIS
random sparse graph refutation hardness (`2^{Ω(n / Δ²)}`). -/
theorem bridge_indset_proof_complexity_vs_bh92 :
    -- 1. Full BIS independent-set & vertex-cover proof-complexity grand atlas package.
    GraphIndependentSetProofComplexityAtlasPackage ∧
    -- 2. On every `G : SimpleGraphSpec n` (`n ≥ 2`), `cliqueRemoval` finds a valid independent set
    --    within factor `80 · n / (log₂ n)²` of `indNumber G` in `≤ n³` queries.
    (∀ {n : Nat}, 2 ≤ n → ∀ G : SimpleGraphSpec n,
      let I := cliqueRemoval (simpleGraphSpecToBHGraph G)
      IsIndSet G I ∧ 1 ≤ I.card ∧ I.card ≤ indNumber G ∧
      cliqueRemovalWork (simpleGraphSpecToBHGraph G) ≤ n ^ 3 ∧
      ((indNumber G : ℝ) / (I.card : ℝ)) ≤ 80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
    -- 3. Clique-cover exactness vs. `O(n²)` `DAGRes`: `(k - 1)`-clique cover caps `cliqueRemoval`
    --    at `k - 1` and yields polynomial `DAGRes` refutations, while `m · K_r` matches identically.
    ((∀ {n m : Nat} (G : SimpleGraphSpec n), HasCliqueCover G m →
        indNumber G ≤ m ∧ (cliqueRemoval (simpleGraphSpecToBHGraph G)).card ≤ m) ∧
      (∀ {m r : Nat}, 1 ≤ m → 1 ≤ r →
        indepNumber (disjointCliqueUnion m r) = m ∧
        (cliqueRemoval (disjointCliqueUnion m r)).card = m)) ∧
    -- 4. Simultaneous hardness & approximation on BIS good random sparse graphs:
    --    `indSetCNF E.toGraph k` requires `2^{Ω(n / Δ²)}` `DAGRes` / `TreeRes` proofs while
    --    `cliqueRemoval` outputs an `80 · n / (log₂ n)²`-approximate independent set in `O(n³)`.
    (∀ {n Δ : Nat}, 64 ≤ Δ → 8192 * Δ ≤ n →
      let k := bisAlphaK n Δ
      (goodBISRandomGraphs n k Δ).Nonempty ∧
      ∀ E ∈ goodBISRandomGraphs n k Δ,
        indNumber E.toGraph < k ∧
        (indSetCNF E.toGraph k).Unsatisfiable ∧
        (∀ π : DAGResProof (indSetCNF E.toGraph k),
          2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        IsIndSet E.toGraph (cliqueRemoval (simpleGraphSpecToBHGraph E.toGraph)) ∧
        ((indNumber E.toGraph : ℝ) /
          ((cliqueRemoval (simpleGraphSpecToBHGraph E.toGraph)).card : ℝ)) ≤
          80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
  have hatlas := graph_independent_set_proof_complexity_grand_atlas
  refine ⟨hatlas, ?_, ⟨fun G hcov => ?_, fun hm hr => ?_⟩, ?_⟩
  · intro n hn G
    have hbh := bh92_clique_removal_indset_approx hn (simpleGraphSpecToBHGraph G)
    have hind := simpleGraphSpec_indNumber_eq_indepNumber G
    refine ⟨(simpleGraphSpec_isIndepSet_iff G _).mp hbh.1, hbh.2.1, ?_, hbh.2.2.2.2.1, ?_⟩
    · rw [← hind]; exact hbh.2.2.1
    · rw [← hind]; exact hbh.2.2.2.2.2
  · have h := hasCliqueCover_bounds_cliqueRemoval G hcov
    rw [simpleGraphSpec_indNumber_eq_indepNumber G] at h
    exact h
  · have h := disjointCliqueUnion_cliqueRemoval_exact hm hr
    exact ⟨h.1, h.2.2⟩
  · intro n Δ hΔ hn
    have hn2 : 2 ≤ n := by omega
    have hconc := hatlas.randomConcentration.random_vs_cliqueCover_and_turan.2.2.2 hΔ hn
    dsimp only at hconc ⊢
    refine ⟨hconc.2.2.1, fun E hE => ?_⟩
    have hE' := hconc.2.2.2 E hE
    have hbh := bh92_clique_removal_indset_approx hn2 (simpleGraphSpecToBHGraph E.toGraph)
    have hind := simpleGraphSpec_indNumber_eq_indepNumber E.toGraph
    refine ⟨hE'.1, hE'.2.1, hE'.2.2.2.1,
      (simpleGraphSpec_isIndepSet_iff E.toGraph _).mp hbh.1, ?_⟩
    rw [← hind]
    exact hbh.2.2.2.2.2

end GraphIndependentSetBridge

/-! ## Section 4: Bridge 3 — `PNP.AC0KCliqueLowerBoundAtlas` vs. Complement Clique & `K_t`-Free Bounds -/

section AC0KCliqueBridge

open PNP.RossmanAC0

/-- **Bridge 3 (`bridge_ac0_kclique_vs_bh92_complement`):**
Unites Rossman's `AC⁰` & non-monotone wire `k`-clique lower-bound atlas (`rossman_ac0_kclique_atlas`,
`four_clique_potential`, `four_clique_wire_bound`) with Boppana–Halldórsson's dual
`80 · n / (log₂ n)²` clique approximation via `Gᶜ` (`bh92_clique_approx_via_complement`) and the
`K_t`-free (`Ω(n^{1/(t-1)})`) / triangle-free (`Ω(√n)`) subgraph-exclusion theorems
(`bh92_kt_free_indset_bound`). -/
theorem bridge_ac0_kclique_vs_bh92_complement :
    RossmanAC0KCliqueAtlas ∧
    (potential 4 4 6 = 0 ∧ potential 4 4 5 = 2 / 3) ∧
    (∀ {n : Nat}, 4 ≤ n → ∀ {p δ : ℝ},
      p = (n : ℝ) ^ (-(2 : ℝ) / 3) → δ ≤ 1 / 4 → ∀ C : Circuit n,
      SolvesKCliqueOnAverage 4 p δ C.eval →
      11 / 24 * (n.choose 2 : ℝ) ≤ 6 * (C.wires : ℝ)) ∧
    (∀ {n : Nat}, 2 ≤ n → ∀ G : BHGraph n,
      IsClique G (cliqueApprox G) ∧
      1 ≤ (cliqueApprox G).card ∧
      (cliqueApprox G).card ≤ cliqueNumber G ∧
      cliqueApproxWork G ≤ n ^ 3 ∧
      ((cliqueNumber G : ℝ) / ((cliqueApprox G).card : ℝ)) ≤
        80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
    (∀ {n t : Nat}, 1 ≤ n → 2 ≤ t → ∀ {G : BHGraph n}, IsKtFree G t →
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 / ((t : ℝ) - 1)) ≤ ((cliqueRemoval G).card : ℝ) ∧
      (t = 3 → n ≤ 2 * (cliqueRemoval G).card ^ 2 ∧
        (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ ((cliqueRemoval G).card : ℝ))) :=
  ⟨rossman_ac0_kclique_atlas,
   four_clique_potential,
   fun {_n} hn {_p _δ} hp hδ C h => four_clique_wire_bound hn hp hδ C h,
   fun {_n} hn G => bh92_clique_approx_via_complement hn G,
   fun {_n _t} hn ht {_G} hfree =>
     let h := bh92_kt_free_indset_bound hn ht hfree
     ⟨h.2.1, h.2.2⟩⟩

end AC0KCliqueBridge

/-! ## Section 5: Bridge 4 — `PNP.GraphColoringAndHajosEFAtlas` vs. Ramsey Coloring & Turán Greedy -/

section GraphColoringBridge

open PNP.GraphColoringAndHajosEFAtlas

/-- **Bridge 4 (`bridge_graph_coloring_hajos_ef_vs_bh92`):**
Unites:
1. `GraphColoringAndHajosEFAtlasPackage` (Hajós completeness, Pitassi–Urquhart `≡_p EF`, BCMM
   `2^{Ω(n)}` random `3`-coloring lower bounds, Diffie–Hellman non-interpolation),
2. Constructive `bh92Coloring` via `simpleGraphSpecToBHGraph` for `IsKColorable G χ` (`4 ≤ n`,
   `1 ≤ χ`, yielding `≤ (320 · χ + 16) · n / (log₂ n)²` colors — `≤ 976 · n / (log₂ n)²` when
   `χ = 3` — and `≤ 4 · n^{1 - 1/(t-1)}` when `K_t`-free), and
3. The Turán minimum-degree greedy bound (`n ≤ |I| · (Δ + 1)`) contrasted against the `(2k + 3)`-vertex
   `greedyFoolGraph k` separation (`|turanGreedy| = 2` vs. `α = |cliqueRemoval| = k`). -/
theorem bridge_graph_coloring_hajos_ef_vs_bh92 :
    GraphColoringAndHajosEFAtlasPackage ∧
    (∀ {n χ : Nat}, 4 ≤ n → 1 ≤ χ → ∀ {G : SimpleGraphSpec n}, IsKColorable G χ →
      let GB := simpleGraphSpecToBHGraph G
      IsProperKColoring G (bh92ColorCount GB) (fun v => ⟨bh92Coloring GB v,
        (bh92Coloring_isProper GB).1 v⟩) ∧
      ((bh92ColorCount GB : ℝ)) ≤
        (320 * (χ : ℝ) + 16) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
    (∀ {n t : Nat}, 3 ≤ t → ∀ {G : BHGraph n}, IsKtFree G t →
      ((bh92ColorCount G : ℝ)) ≤ 4 * (n : ℝ) ^ (1 - 1 / ((t : ℝ) - 1))) ∧
    (∀ {n Δ : Nat} {G : BHGraph n}, HasMaxDeg G Δ →
      IsIndepSet G (turanGreedyIndepSet G) ∧
      n ≤ (turanGreedyIndepSet G).card * (Δ + 1)) ∧
    (∀ {k : Nat}, 2 ≤ k →
      indepNumber (greedyFoolGraph k) = k ∧
      (turanGreedyIndepSet (greedyFoolGraph k)).card = 2 ∧
      (cliqueRemoval (greedyFoolGraph k)).card = k) := by
  refine ⟨graph_coloring_and_hajos_ef_grand_atlas, ?_, ?_, ?_, ?_⟩
  · intro n χ hn hχ G hcol
    set GB := simpleGraphSpecToBHGraph G
    have hprop := bh92Coloring_isProper GB
    have hcol' : IsColorable GB χ := (isKColorable_iff_bh92IsColorable G).mp hcol
    have hbd := bh92Coloring_bound_of_colorable hn hχ hcol'
    refine ⟨fun u v hadj heq => ?_, hbd⟩
    exact hprop.2 u v hadj (congrArg Fin.val heq)
  · intro n t ht G hfree
    exact bh92Coloring_kt_free_bound ht hfree
  · intro n Δ G hΔ
    exact bh92_ramsey_coloring_corollary.2.2.2 hΔ
  · intro k hk
    exact greedyMinDeg_fooled_by_clique_plus_sparse hk

end GraphColoringBridge

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` & Unified Atlas Capstone -/

section GrandBarrierSection

open PNP.FiniteSearch (Formula)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.GrandBarrierSynthesis

/-- Unified Boppana–Halldórsson core theorems (`bh92_clique_removal_indset_approx`,
`bh92_clique_approx_via_complement`, `bh92_kt_free_indset_bound`, `bh92_ramsey_coloring_corollary`,
`concrete_small_graphs_verified`, `disjointCliqueUnion_cliqueRemoval_exact`,
`greedyMinDeg_fooled_by_clique_plus_sparse`, `erdos_ramsey_upper_ceiling_c5`,
`erdos_ramsey_algorithmic_ceiling`). -/
structure BH92CoreTheoremsPackage : Prop where
  indset_approx :
    ∀ {n : Nat}, 2 ≤ n → ∀ G : BHGraph n,
      IsIndepSet G (cliqueRemoval G) ∧
      1 ≤ (cliqueRemoval G).card ∧
      (cliqueRemoval G).card ≤ indepNumber G ∧
      (cliqueRemovalTrace G).length ≤ n ∧
      cliqueRemovalWork G ≤ n ^ 3 ∧
      ((indepNumber G : ℝ) / ((cliqueRemoval G).card : ℝ)) ≤
        80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2
  clique_approx :
    ∀ {n : Nat}, 2 ≤ n → ∀ G : BHGraph n,
      IsClique G (cliqueApprox G) ∧
      1 ≤ (cliqueApprox G).card ∧
      (cliqueApprox G).card ≤ cliqueNumber G ∧
      cliqueApproxWork G ≤ n ^ 3 ∧
      ((cliqueNumber G : ℝ) / ((cliqueApprox G).card : ℝ)) ≤
        80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2
  kt_free_bound :
    ∀ {n t : Nat}, 1 ≤ n → 2 ≤ t → ∀ {G : BHGraph n}, IsKtFree G t →
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 / ((t : ℝ) - 1)) ≤ ((ramseySplit G Finset.univ).2.card : ℝ) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 / ((t : ℝ) - 1)) ≤ ((cliqueRemoval G).card : ℝ) ∧
      (t = 3 → n ≤ 2 * (cliqueRemoval G).card ^ 2 ∧
        (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ ((cliqueRemoval G).card : ℝ))
  ramsey_coloring :
    (∀ {n : Nat} (G : BHGraph n), IsProperColoring G (bh92ColorCount G) (bh92Coloring G)) ∧
    (∀ {n χ : Nat}, 4 ≤ n → 1 ≤ χ → ∀ {G : BHGraph n}, IsColorable G χ →
      ((bh92ColorCount G : ℝ)) ≤
        (320 * (χ : ℝ) + 16) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
    (∀ {n t : Nat}, 3 ≤ t → ∀ {G : BHGraph n}, IsKtFree G t →
      ((bh92ColorCount G : ℝ)) ≤ 4 * (n : ℝ) ^ (1 - 1 / ((t : ℝ) - 1))) ∧
    (∀ {n Δ : Nat} {G : BHGraph n}, HasMaxDeg G Δ →
      IsIndepSet G (turanGreedyIndepSet G) ∧
      n ≤ (turanGreedyIndepSet G).card * (Δ + 1))
  witnesses_and_sharpness :
    ((indepNumber (completeGraph 5) = 1 ∧ (cliqueRemoval (completeGraph 5)).card = 1) ∧
      (indepNumber cycle5Graph = 2 ∧ cliqueNumber cycle5Graph = 2 ∧
        (cliqueRemoval cycle5Graph).card = 2) ∧
      (IsKtFree k33Graph 3 ∧ indepNumber k33Graph = 3 ∧
        (cliqueRemoval k33Graph).card = 3) ∧
      (IsKtFree petersenGraph 3 ∧ indepNumber petersenGraph = 4 ∧
        IsIndepSet petersenGraph (cliqueRemoval petersenGraph) ∧
        3 ≤ (cliqueRemoval petersenGraph).card ∧
        (cliqueRemoval petersenGraph).card ≤ 4)) ∧
    (∀ {m r : Nat}, 1 ≤ m → 1 ≤ r →
      indepNumber (disjointCliqueUnion m r) = m ∧
      (cliqueRemovalTrace (disjointCliqueUnion m r)).length = m ∧
      (cliqueRemoval (disjointCliqueUnion m r)).card = m) ∧
    (∀ {k : Nat}, 2 ≤ k →
      indepNumber (greedyFoolGraph k) = k ∧
      (turanGreedyIndepSet (greedyFoolGraph k)).card = 2 ∧
      (cliqueRemoval (greedyFoolGraph k)).card = k) ∧
    (∀ {m : Nat}, 2 ≤ m →
      let N := 2 ^ m
      ∃ G : BHGraph N,
        cliqueNumber G < 2 * m ∧ indepNumber G < 2 * m ∧
        ∀ C I : Finset (Fin N), IsClique G C → IsIndepSet G I →
          (max C.card I.card : ℝ) < 2 * Real.logb 2 (N : ℝ) ∧
          (C.card : ℝ) + (I.card : ℝ) < 4 * Real.logb 2 (N : ℝ))

/-- Constructive instantiation of `BH92CoreTheoremsPackage`. -/
theorem bh92_core_theorems_package : BH92CoreTheoremsPackage where
  indset_approx := fun hn G => bh92_clique_removal_indset_approx hn G
  clique_approx := fun hn G => bh92_clique_approx_via_complement hn G
  kt_free_bound := fun {_n _t} hn ht {_G} hfree => bh92_kt_free_indset_bound hn ht hfree
  ramsey_coloring := bh92_ramsey_coloring_corollary
  witnesses_and_sharpness :=
    ⟨concrete_small_graphs_verified,
     fun hm hr => disjointCliqueUnion_cliqueRemoval_exact hm hr,
     fun hk => greedyMinDeg_fooled_by_clique_plus_sparse hk,
     fun hm => erdos_ramsey_algorithmic_ceiling hm⟩

/-- **Grand Master Atlas Package (`RamseyIndSetApproxBoppanaHalldorsson92AtlasPackage`):**
Bundles the complete Boppana–Halldórsson (1992) algorithmic & subgraph-exclusion theorem suite
together with all four proof-complexity / circuit atlases and `PNP.GrandBarrierSynthesis`. -/
structure RamseyIndSetApproxBoppanaHalldorsson92AtlasPackage
    [Entailment.Consistent Peano] : Prop where
  bh92Core : BH92CoreTheoremsPackage
  ramseyBridge : BH92RamseyProofComplexityBridgePackage
  indsetBridge : PNP.GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage
  ac0KCliqueBridge : PNP.RossmanAC0.RossmanAC0KCliqueAtlas
  coloringHajosBridge : PNP.GraphColoringAndHajosEFAtlas.GraphColoringAndHajosEFAtlasPackage
  choiceFreeSeparations :
    (∀ {n : Nat} (f : Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
      ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
      ∀ N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))
  sevenWayNotInPEquiv :
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((¬SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
      PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
    (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
    (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
      ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
    ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
    ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true))
  fourBarriersAndConservativity :
    -- Uniform Friedman `Π₂⁰` conservativity & `ClassLevelPolyAdvice` unextractability.
    ((∀ (R : ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢
            ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
      (Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
      (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
      (PNP.StandardRoot.Heyting ⊬ ∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
    -- Razborov–Rudich Natural Proofs vs. `firstHardTable` anti-largeness.
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S)) ∧
    -- Williams `n + G` Tseitin frontier & `Kt` `NP`/`coNP` polarity.
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))

/-- **Bridge 5 (`bridge_grand_barrier_synthesis`):**
Joins Boppana–Halldórsson (1992) with all three capstones of `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free`,
`unconditional_proved_separations_and_conservativity_panorama`,
`seven_way_not_inP_satWord_equivalence`, and `four_barrier_and_escape_route_synthesis`). -/
theorem bridge_grand_barrier_synthesis [Entailment.Consistent Peano] :
    RamseyIndSetApproxBoppanaHalldorsson92AtlasPackage where
  bh92Core := bh92_core_theorems_package
  ramseyBridge := bridge_ramsey_proof_complexity_vs_bh92
  indsetBridge := bridge_indset_proof_complexity_vs_bh92.1
  ac0KCliqueBridge := bridge_ac0_kclique_vs_bh92_complement.1
  coloringHajosBridge := bridge_graph_coloring_hajos_ef_vs_bh92.1
  choiceFreeSeparations := unconditional_constructive_separations_choice_free
  sevenWayNotInPEquiv := seven_way_not_inP_satWord_equivalence
  fourBarriersAndConservativity :=
    let hp := unconditional_proved_separations_and_conservativity_panorama
    let hb := four_barrier_and_escape_route_synthesis
    ⟨hp.2.2.1, ⟨hb.2.1.1, fun S hS => (hb.2.1.2 S hS).1⟩, ⟨hb.2.2.2.1, hb.2.2.2.2.2.2⟩⟩

/-- **Master Atlas Theorem (`ramsey_indset_approx_boppana_halldorsson92_atlas`):**
Top-level entry point uniting Boppana–Halldórsson (1992) (`BH92RamseySubgraphCore`,
`BH92CliqueRemovalApproxCore`, `BH92IndSetApproximationTheorem`) with all five live
proof-complexity, circuit-complexity, and barrier synthesis modules:
1. `PNP.RamseyProofComplexityAtlas` (constructive `O(N²)` `ramseySplit` refutation of `ramseyCNF`,
   Krishnamurthy–Pudlák `TC⁰`/Frege UBs, Pudlák `DAGRes`/`AC⁰`-Frege LBs, `TFNP`, `RAMSEY ⊈ PLS`),
2. `PNP.GraphIndependentSetProofComplexityAtlas` (BIS `2^{Ω(n / Δ²)}` `DAGRes`/`TreeRes`/`CDCL`
   LBs vs. `CliqueRemoval` `80 · n / (log₂ n)²` and clique-cover `m · K_r` exactness),
3. `PNP.AC0KCliqueLowerBoundAtlas` (Rossman `AC⁰` & `4`-clique wire LBs vs. `Gᶜ` clique approx
   and `K_t`-free `Ω(n^{1/(t-1)})`),
4. `PNP.GraphColoringAndHajosEFAtlas` (Hajós `≡_p EF` & BCMM `2^{Ω(n)}` random `3`-coloring vs.
   `bh92Coloring` & `greedyFoolGraph k`), and
5. `PNP.GrandBarrierSynthesis` (choice-free separations, `7`-way `¬InP satWord`, four barriers).

See the module header for explicit scope bounds (complementing the unformalized PCP/Håstad
`n^{1 - ε}` conditional inapproximability ceiling and crediting `cslib-frontier`'s Ramsey modules). -/
theorem ramsey_indset_approx_boppana_halldorsson92_atlas [Entailment.Consistent Peano] :
    RamseyIndSetApproxBoppanaHalldorsson92AtlasPackage :=
  bridge_grand_barrier_synthesis

/-- **Unconditional (Peano-Free) Boppana–Halldórsson Cross-Atlas Package:**
Combines all four Boppana–Halldórsson theorems, `bridge_ramsey_proof_complexity_vs_bh92`,
`bridge_indset_proof_complexity_vs_bh92`, `bridge_ac0_kclique_vs_bh92_complement`, and
`bridge_graph_coloring_hajos_ef_vs_bh92` without requiring `[Entailment.Consistent Peano]`. -/
theorem ramsey_indset_approx_boppana_halldorsson92_core_unconditional :
    BH92CoreTheoremsPackage ∧
    BH92RamseyProofComplexityBridgePackage ∧
    PNP.GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage ∧
    PNP.RossmanAC0.RossmanAC0KCliqueAtlas ∧
    PNP.GraphColoringAndHajosEFAtlas.GraphColoringAndHajosEFAtlasPackage :=
  ⟨bh92_core_theorems_package,
   bridge_ramsey_proof_complexity_vs_bh92,
   bridge_indset_proof_complexity_vs_bh92.1,
   bridge_ac0_kclique_vs_bh92_complement.1,
   bridge_graph_coloring_hajos_ef_vs_bh92.1⟩

end GrandBarrierSection

end PNP.RamseyIndSetApproxBoppanaHalldorsson92Atlas

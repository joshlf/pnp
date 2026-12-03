/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBPCombinatorialTautologiesCore
import PNP.BBPBondyAndKruskalKatonaFregeUB
import PNP.BBPOddtownMatrixAndFranklBarrier
import PNP.BussFregePHPPolyProof
import PNP.FregeRobustnessAndInvarianceAtlas
import PNP.MatrixProofComplexityAtlas
import PNP.TreeContractionAndBFVPAtlas

/-!
# Hard Examples for Frege Systems — Bonet–Buss–Pitassi (1995) Capstone Atlas

This module is the capstone synthesis for our four-module mechanization of
Maria Luisa Bonet, Samuel R. Buss, and Toniann Pitassi, *"Are There Hard Examples for Frege
Systems?"*, in *Feasible Mathematics II*, Birkhäuser, 1995, pp. 30–56
(`doi:10.1007/978-1-4612-2566-9_3`).

## Four Pillars Unified Here

1. **Pillar 1 (`bbp95_combinatorial_tautologies_pillar`, from `BBPCombinatorialTautologiesCore`):**
   Combinatorial proofs and exact propositional CNF encodings (with semantic faithfulness and
   unsatisfiability theorems) for the BBP (1995) candidate families:
   - **Bondy's Theorem (`bondy_theorem`, `bondyCNF_sat_iff`, `bondyCNF_unsat`):** every family of
     `m` distinct subsets of `[n]` (`1 ≤ m ≤ n`) has a distinguishing coordinate subset of size
     `≤ m - 1`.
   - **Oddtown Theorem (`oddtown_theorem`, `oddtownCNF_sat_iff`, `oddtownCNF_unsat`):** at most `n`
     odd-sized subsets of `[n]` can have pairwise even intersections.
   - **Local LYM, Sperner, and Kruskal–Katona (`local_lym_shadow_le`, `bbp_sperner_theorem`,
     `bbp_kruskal_katona`, `localLymShadowCNF_unsat`, `spernerAntichainCNF_unsat`):** exact lower
     shadow bounds, maximum antichain bound `C(n, ⌊n/2⌋)`, and colexicographic shadow minimization.
   - **Sauer–Shelah–Frankl VC-Dimension Theorem (`sauer_shelah_frankl_theorem`,
     `frankl_vc2_lex_witness`, `franklVC_CNF_unsat`):** every family of `> ∑_{i<k} C(n, i)` subsets
     of `[n]` shatters a `k`-subset, with an explicit lexicographic witness for `k = 2`.

2. **Pillar 2 (`bbp95_bondy_localLym_sperner_frege_ub_pillar`, from
   `BBPBondyAndKruskalKatonaFregeUB`):**
   Constructive polynomial-size constant-depth `TC⁰`-Frege (`PKTRefutation`) and unrestricted
   `FregeRefutation` upper bounds for the combinatorial families that BBP (1995) eliminate as
   candidate hard examples for Frege:
   - **Bondy's Theorem:** depth-`10` `PKTRefutation` of size `≤ 2^42 · (m + n + 2)^24`, compiled
     both to unrestricted `FregeRefutation` and to Hilbert-style `FregeProof`.
   - **Local LYM Shadow Inequality:** depth-`2` `PKTRefutation` and unrestricted `FregeRefutation`
     polynomial in `C(n, r) + C(n, r - 1) + M + S + 2`.
   - **Sperner's Theorem:** depth-`3` `PKTRefutation` and unrestricted `FregeRefutation` polynomial
     in `2^n + M + 2` (the ambient powerset formula size).

3. **Pillar 3 (`bbp95_oddtown_matrix_frankl_barrier_pillar`, from
   `BBPOddtownMatrixAndFranklBarrier`):**
   The Oddtown hard-example profile, the `NC²` determinant and extension-unwinding barrier,
   cryptographic non-interpolation barriers, and the constructive Frankl `k = 1` upper bound:
   - **Oddtown Hard-Example Profile (`oddtown_hard_example_profile`):** unconditional exponential
     `AC⁰`-Frege (every constant depth `d`) and `DAGRes` lower bounds contrasted with polynomial
     `ER`, `EF`, and `O(log² n)`-depth `IPS_{𝔽₂}` refutations.
   - **Matrix / `NC²` Extension-Unwinding Barrier (`detF2_quasipoly_pform`,
     `nc2_pef_no_exp_ef_frege_separation`, `bbp_matrix_barrier_synthesis`):** explicit
     `2^{O(log² n)}` propositional `det_{𝔽₂}` formulas from Berkowitz's `NC²` algorithm;
     constructive unwinding of every `O(log² n)`-depth Extended Frege proof family to
     `2^{O(log² n)}`-size extension-free DAG and tree-like Hilbert Frege proofs (ruling out
     exponential `EF` vs. `Frege` separation via `NC²`-provable identities); `Frege → NC¹`-Frege
     compilation for `AB = I → BA = I`; and Bonet–Pitassi–Raz Diffie–Hellman non-interpolation
     barriers for `DAGFrege`, `TreeFrege`, and `NC¹`-Frege.
   - **Frankl `k = 1` Upper Bound (`tc0Frege_proves_frankl_vc1_poly`,
     `frege_proves_frankl_vc1_poly`):** depth-`1` `TC⁰`-Frege and unrestricted `Frege`
     polynomial-size refutations of `franklVC_CNF n 1`.

4. **Pillar 4 (`bbp95_published_proof_complexity_context_pillar`):**
   Direct bridges to the surrounding proof-complexity literature already formalized in this
   repository: Buss's polynomial-size Frege proof of `PHP_n^{n+1}` and strict separations
   (`BussFregePHPPolyProof`), Reckhow's universal basis/rule-set/geometry invariance of Frege
   (`FregeRobustnessAndInvarianceAtlas`), the matrix proof-complexity atlas
   (`MatrixProofComplexityAtlas`), and Buss (1993) parallel tree contraction / `BFVP ∈ NC¹` /
   formula balancing (`TreeContractionAndBFVPAtlas`).

## Transparent Scope Notes

- **Kruskal–Katona vs. Local LYM / Sperner:** the full colexicographic Kruskal–Katona shadow
  theorem `bbp_kruskal_katona` is proved combinatorially in `BBPCombinatorialTautologiesCore`; the
  constructive `TC⁰`-Frege and unrestricted `Frege` polynomial upper bounds in
  `BBPBondyAndKruskalKatonaFregeUB` cover `localLymShadowCNF` and `spernerAntichainCNF`
  (not a propositional encoding of the full Kruskal–Katona shadow cascade).
- **Frankl / Sauer–Shelah VC-Dimension:** `sauer_shelah_frankl_theorem` and `franklVC_CNF_unsat`
  are proved for all `k : Nat`, and `frankl_vc2_lex_witness` proves the `k = 2` lexicographic
  witness combinatorially; the constructive `TC⁰`-Frege and unrestricted `Frege` polynomial upper
  bounds in `BBPOddtownMatrixAndFranklBarrier` cover `k = 1` (`franklVC_CNF n 1`), while general
  `k` remains explicitly recorded in `FranklFregeOpenFrontier`.
- **Open Frontiers:** whether Oddtown (`OddtownFregeOpenFrontier`), matrix invertibility
  `AB = I → BA = I` (`MatrixInverseFregeOpenFrontier`), or general-`k` Frankl tautologies
  (`FranklFregeOpenFrontier`) admit polynomial-size unrestricted Frege proofs remains open in proof
  complexity and is explicitly stated as propositions without claiming resolution.
-/

namespace PNP.HardExamplesForFregeAtlas

open scoped FinsetFamily
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word RawLit
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP hiding BForm
open PNP.TC0Frege
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause liftFormula
open PNP.ExtendedResAndPR
open PNP.ExtendedAndSubstitutionFrege
open PNP.IdealProofSystem
open PNP.LinearAlgebraProofSystem
open PNP.BerkowitzNC2Determinant
open PNP.HardMatrixIdentitiesER
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS
open PNP.HardMatrixIdentitiesIPSAndLA
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.GeneralFregeRobustness (ConnectiveSig FregeRule FregeSystem BasisOps)
open PNP.ReckhowBasisIndependence (CNFPEquiv fregeCNFSystem)
open PNP.BonetBussTreeFregeAndDeduction (treeFregeCNFSystem deductionFregeCNFSystem)
open PNP.FregeRobustnessAtlas
open PNP.MatrixProofComplexityAtlas
open PNP.BonetPitassiRazFregeBarrier
open PNP.BussBalancedFormulaAndFrege
open PNP.TreeContractionAndBFVPAtlas
open PNP.RenamingAndTreeSubstitutionFregeCore
open PNP.BBPCombinatorialTautologies
open PNP.BBPBondyAndKruskalKatonaFregeUB
open PNP.BBPOddtownMatrixAndFranklBarrier

/-! ## Section 1: Four Pillar Synthesis Theorems -/

/-- **Pillar 1 — Combinatorial Candidate Theorems & Faithful CNF Encodings
(`bbp95_combinatorial_tautologies_pillar`):**
Bundles the combinatorial theorems (Bondy, Oddtown, Local LYM, Sperner, Kruskal–Katona,
Sauer–Shelah–Frankl, and the `k = 2` lexicographic witness) together with the exact semantic
faithfulness equivalences (`bondyCNF_sat_iff`, `oddtownCNF_sat_iff`) and unsatisfiability proofs
for all five propositional CNF tautology families in `BBPCombinatorialTautologiesCore`. -/
theorem bbp95_combinatorial_tautologies_pillar :
    -- (1) Bondy's theorem + faithful CNF encoding & unsatisfiability
    ((∀ {m n : Nat} (F : Fin m → Finset (Fin n)), Function.Injective F →
        ∃ X : Finset (Fin n), X.card ≤ m - 1 ∧ Function.Injective (fun i => F i ∩ X)) ∧
     (∀ m n : Nat,
        (∃ ρ : Assignment (bondyNumVars m n), (bondyCNF m n).eval ρ = true) ↔
        (∃ F : Fin m → Finset (Fin n), Function.Injective F ∧
          ∀ c : Fin n, ¬ Function.Injective (fun i => (F i).erase c))) ∧
     (∀ {m n : Nat}, 1 ≤ m → m ≤ n → (bondyCNF m n).Unsatisfiable)) ∧
    -- (2) Oddtown theorem + faithful CNF encoding & unsatisfiability
    ((∀ {m n : Nat} (F : Fin m → Finset (Fin n)),
        (∀ i : Fin m, (F i).card % 2 = 1) →
        (∀ i j : Fin m, i ≠ j → (F i ∩ F j).card % 2 = 0) → m ≤ n) ∧
     (∀ n : Nat,
        (∃ ρ : Assignment (oddtownNumVars n), (oddtownCNF n).eval ρ = true) ↔
        (∃ F : Fin (n + 1) → Finset (Fin n),
          (∀ i : Fin (n + 1), (F i).card % 2 = 1) ∧
          (∀ i j : Fin (n + 1), i ≠ j → (F i ∩ F j).card % 2 = 0))) ∧
     (∀ n : Nat, (oddtownCNF n).Unsatisfiable)) ∧
    -- (3) Local LYM, Sperner, & Kruskal–Katona + CNF unsatisfiability
    ((∀ {n r : Nat} (𝒜 : Finset (Finset (Fin n))),
        (𝒜 : Set (Finset (Fin n))).Sized r → r * 𝒜.card ≤ (n - r + 1) * (∂ 𝒜).card) ∧
     (∀ {n : Nat} (𝒜 : Finset (Finset (Fin n))),
        IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.card ≤ Nat.choose n (n / 2)) ∧
     (∀ {n r : Nat} (𝒜 𝒞 : Finset (Finset (Fin n))),
        (𝒜 : Set (Finset (Fin n))).Sized r → 𝒞.card ≤ 𝒜.card →
        Finset.Colex.IsInitSeg 𝒞 r → (∂ 𝒞).card ≤ (∂ 𝒜).card) ∧
     (∀ {n r M S : Nat}, (n - r + 1) * S < r * M → (localLymShadowCNF n r M S).Unsatisfiable) ∧
     (∀ {n M : Nat}, Nat.choose n (n / 2) < M → (spernerAntichainCNF n M).Unsatisfiable)) ∧
    -- (4) Sauer–Shelah–Frankl VC-dimension theorem, k = 2 lex witness, & CNF unsatisfiability
    ((∀ {n k : Nat} (𝒜 : Finset (Finset (Fin n))), vcBound n k < 𝒜.card →
        ∃ S : Finset (Fin n), S.card = k ∧ 𝒜.Shatters S) ∧
     (∀ {n : Nat} {A : Fin (n + 2) → (Fin n → Bool)}, Function.Injective A →
        ∃ c₁ c₂ : Fin n, c₁.val < c₂.val ∧
          ∀ b₁ b₂ : Bool, ∃ i : Fin (n + 2), A i c₁ = b₁ ∧ A i c₂ = b₂) ∧
     (∀ n k : Nat, (franklVC_CNF n k).Unsatisfiable)) :=
  ⟨⟨fun F h => bondy_theorem F h, bondyCNF_sat_iff, fun hm hmn => bondyCNF_unsat hm hmn⟩,
   ⟨fun F h1 h2 => oddtown_theorem F h1 h2, oddtownCNF_sat_iff, oddtownCNF_unsat⟩,
   ⟨fun 𝒜 h => local_lym_shadow_le 𝒜 h, fun 𝒜 h => bbp_sperner_theorem 𝒜 h,
    fun 𝒜 𝒞 h1 h2 h3 => bbp_kruskal_katona 𝒜 𝒞 h1 h2 h3,
    fun hv => localLymShadowCNF_unsat hv, fun hM => spernerAntichainCNF_unsat hM⟩,
   ⟨fun 𝒜 hc => sauer_shelah_frankl_theorem 𝒜 hc, fun h => frankl_vc2_lex_witness h,
    franklVC_CNF_unsat⟩⟩

/-- **Pillar 2 — Polynomial `TC⁰`-Frege & Unrestricted `Frege` Upper Bounds for Bondy, Local LYM,
and Sperner (`bbp95_bondy_localLym_sperner_frege_ub_pillar`):**
Consolidates all constructive polynomial-size constant-depth `PKTRefutation`, unrestricted
`FregeRefutation`, and Hilbert-style `FregeProof` upper bounds from
`BBPBondyAndKruskalKatonaFregeUB`. -/
theorem bbp95_bondy_localLym_sperner_frege_ub_pillar :
    -- (1) Bondy's theorem: depth-10 TC⁰-Frege, unrestricted Frege, & Hilbert FregeProof
    ((∀ {m n : Nat}, 1 ≤ m → m ≤ n →
        ∃ π : PKTRefutation (bondyCNF m n) 10, π.symbolSize ≤ 2 ^ 42 * (m + n + 2) ^ 24) ∧
     (∀ {m n : Nat}, 1 ≤ m → m ≤ n →
        ∃ π : FregeRefutation (bondyCNF m n),
          π.symbolSize ≤ 2 ^ 51 * 8192 ^ 10 * (2 ^ 42 * (m + n + 2) ^ 24 + 2) ^ 98) ∧
     (∃ C k : Nat, ∀ {m n : Nat}, 1 ≤ m → m ≤ n →
        ∃ π : FregeProof (bondyCNF m n), π.size ≤ C * (m + n + 2) ^ k)) ∧
    -- (2) Local LYM shadow inequality: depth-2 TC⁰-Frege & unrestricted Frege
    ((∀ {n r M S : Nat}, (n - r + 1) * S < r * M →
        ∃ π : PKTRefutation (localLymShadowCNF n r M S) 2,
          π.symbolSize ≤ 2 ^ 30 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 17) ∧
     (∀ {n r M S : Nat}, (n - r + 1) * S < r * M →
        ∃ π : FregeRefutation (localLymShadowCNF n r M S),
          π.symbolSize ≤ 2 ^ 51 * 8192 ^ 2 *
            (2 ^ 30 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 17 + 2) ^ 34)) ∧
    -- (3) Sperner's theorem: depth-3 TC⁰-Frege & unrestricted Frege
    ((∀ {n M : Nat}, Nat.choose n (n / 2) < M →
        ∃ π : PKTRefutation (spernerAntichainCNF n M) 3,
          π.symbolSize ≤ 2 ^ 32 * (2 ^ n + M + 2) ^ 19) ∧
     (∀ {n M : Nat}, Nat.choose n (n / 2) < M →
        ∃ π : FregeRefutation (spernerAntichainCNF n M),
          π.symbolSize ≤ 2 ^ 51 * 8192 ^ 3 * (2 ^ 32 * (2 ^ n + M + 2) ^ 19 + 2) ^ 42)) :=
  ⟨⟨fun hm hmn => tc0Frege_proves_bondy_poly hm hmn,
    fun hm hmn => frege_proves_bondy_poly hm hmn,
    hilbertFrege_proves_bondy_poly⟩,
   ⟨fun hv => tc0Frege_proves_localLym_poly hv,
    fun hv => frege_proves_localLym_poly hv⟩,
   ⟨fun hM => tc0Frege_proves_sperner_poly hM,
    fun hM => frege_proves_sperner_poly hM⟩⟩

/-- **Pillar 3 — Oddtown Hard-Example Profile, `NC²` Extension-Unwinding & Non-Interpolation
Barriers, and Frankl `k = 1` Upper Bound (`bbp95_oddtown_matrix_frankl_barrier_pillar`):**
Bundles the Oddtown separation profile (`AC⁰`-Frege and `DAGRes` exponential lower bounds vs.
polynomial `ER`, `EF`, and `IPS_{𝔽₂}` upper bounds), the `2^{O(log² n)}` Berkowitz `det_{𝔽₂}`
propositional formula, the `NC²`-depth `PEF` unwinding barrier against exponential `EF` vs. `Frege`
separation, the `Frege → NC¹`-Frege compilation and Diffie–Hellman non-interpolation barriers, and
the depth-`1` `TC⁰`-Frege / unrestricted `Frege` polynomial refutations of `franklVC_CNF n 1`. -/
theorem bbp95_oddtown_matrix_frankl_barrier_pillar :
    -- (1) Oddtown hard-example profile: exp AC⁰-Frege & DAGRes LBs vs. poly ER, EF, & IPS_{𝔽₂}
    ((∀ d m n : Nat, 4 ≤ m → m ^ (5 ^ (d + 4)) ≤ n →
        ∀ π : AC0FregeRefutation (oddtownCNF n) d, 2 ^ m ≤ π.symbolSize * (1024 * (n + 2) ^ 2)) ∧
     (∀ m n : Nat, 4 ≤ m → m ^ (5 ^ 5) ≤ n → ∀ π : DAGResProof (oddtownCNF n),
        2 ^ m ≤ ((π.size * (3 * 4 + 4) + 1) * (2 * oddtownNumVars n + 2 * 4 + 5) + 1) *
          (1024 * (n + 2) ^ 2)) ∧
     (∀ n : Nat, ∃ π : ERProof (oddtownCNF n),
        π.size ≤ ((n + 1) * (n + 1)) * (8 * n + 2) + rectERConst * (n + 2) ^ 4) ∧
     (∃ C k : Nat, ∀ n : Nat, ∃ π : EFProof (oddtownCNF n),
        π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k) ∧
     (∀ n : Nat, ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (oddtownCNF n)),
        π.size ≤ 36 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
        π.formalDegree ≤ 8 * (n + 3) ^ 2)) ∧
    -- (2) Quasipolynomial det_{𝔽₂} PForm & NC²-depth PEF unwinding barrier
    ((∃ φ : Nat → PForm,
        (∀ (n : Nat) (ρ : Nat → Bool), (φ n).eval ρ = detF2Bool n (fun v => ρ v.val)) ∧
        (∀ n : Nat, (φ n).formSize ≤ 8 * 2 ^ (30 * (Nat.log2 (n + 2) + 1) ^ 2))) ∧
     (∀ (φ : Nat → PForm) (c_s c_d C_p k_p : Nat), 1 ≤ c_s →
        (∀ n : Nat, ∃ π : PEFDeriv [] (φ n),
          π.proof.proofSize ≤ C_p * (n + 2) ^ k_p ∧
          (∀ D ∈ π.defs, D.formSize ≤ c_s) ∧
          pefMaxExtDepth π.base π.defs ≤ c_d * (Nat.log2 (n + 2) + 1) ^ 2) →
        ∀ n : Nat,
          (∃ π' : GenFregeDeriv stdPFormRules [] (φ n),
            π'.proofSize ≤ bbpIffReflSchema.treeSize * (C_p * (n + 2) ^ k_p) *
              2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2))) ∧
          (∃ τ : FDeriv [] (φ n),
            τ.treeSize ≤ dagToTreePFormConst *
              (bbpIffReflSchema.treeSize * (C_p * (n + 2) ^ k_p) *
                2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2)) + 1) ^ 3))) ∧
    -- (3) Matrix AB = I → BA = I NC¹-Frege compilation & Diffie–Hellman non-interpolation barriers
    ((∀ (n : Nat) (i₀ j₀ : Fin n) (π : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀)))),
        (∃ π' : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
          π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
          π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + n + 2) + 195) ∧
        (∃ τ' : TreeFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
          τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
          τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + n + 2) + 310)) ∧
     ((AdmitsPolyFeasibleInterpolation dagFregeCNFSystem → DiffieHellmanBitComputableInPPoly) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem)) ∧
     ((AdmitsPolyFeasibleInterpolation treeFregeCNFSystem → DiffieHellmanBitComputableInPPoly) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem))) ∧
    -- (4) Frankl k = 1 depth-1 TC⁰-Frege & unrestricted Frege polynomial upper bounds
    ((∀ n : Nat, ∃ π : PKTRefutation (franklVC_CNF n 1) 1,
        π.symbolSize ≤ (120 * n + 9) * (n + 24) + 1) ∧
     (∀ n : Nat, ∃ π : FregeRefutation (franklVC_CNF n 1),
        π.symbolSize ≤ 2 ^ 51 * 8192 * ((120 * n + 9) * (n + 24) + 3) ^ 26)) :=
  ⟨⟨oddtown_hard_example_profile.1, oddtown_hard_example_profile.2.1,
    er_refutes_oddtown_poly, oddtown_hard_example_profile.2.2.1,
    oddtown_hard_example_profile.2.2.2⟩,
   ⟨detF2_quasipoly_pform, nc2_pef_no_exp_ef_frege_separation⟩,
   ⟨bbp_matrix_barrier_synthesis.2.1, bbp_matrix_barrier_synthesis.2.2.1,
    bbp_matrix_barrier_synthesis.2.2.2.1⟩,
   ⟨tc0Frege_proves_frankl_vc1_poly, frege_proves_frankl_vc1_poly⟩⟩

/-- **Pillar 4 — Published Proof-Complexity Context Bridges
(`bbp95_published_proof_complexity_context_pillar`):**
Connects the BBP (1995) mechanization to the repository's published Frege, matrix, and parallel
tree-contraction infrastructure:
1. Buss's polynomial-size Frege proof of `PHP_n^{n+1}` and strict separations from `AC⁰`-Frege and
   tree-like resolution (`buss_frege_php_unconditional_separation_synthesis`);
2. Reckhow's universal basis, rule-set, and proof-geometry invariance of polynomial boundedness
   (`frege_polyBounded_universal_invariance`);
3. Matrix proof complexity: `BerkowitzLAPProof` of `AB = I → BA = I`, `DET_{𝔽₂} ∈ NC²`, and
   polynomial-size `O(log² n)`-depth `IPS_{𝔽₂}` and `EF` refutations of `matInvF2CNF`
   (`matrix_proof_complexity_grand_atlas`);
4. Buss (1993) parallel tree contraction, formula balancing, and `Tree-Frege ≡_p DAG-Frege`
   (`buss93_tree_contraction_bfvp_grand_atlas`). -/
theorem bbp95_published_proof_complexity_context_pillar :
    -- (1) Buss PHP polynomial Frege proof & strict separations
    ((∀ n : Nat, ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
     (∀ d : Nat, PSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
       ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem) ∧
     (PSimulates pkFregeSystem treeResSystem ∧ ¬ PSimulates treeResSystem pkFregeSystem) ∧
     PSimulates pkFregeSystem dagResSystem) ∧
    -- (2) Reckhow universal Frege basis & geometry invariance
    (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
       (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
       (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
       (CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
         CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
       (CNFPolyBounded (treeFregeCNFSystem sys₁ ops₁) ↔
         CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
       (CNFPolyBounded (deductionFregeCNFSystem sys₁ ops₁) ↔
         CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
       (¬ CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
         ¬ CNFPolyBounded (fregeCNFSystem sys₂ ops₂))) ∧
    -- (3) Matrix proof-complexity context: Berkowitz-LAP, DET_{𝔽₂} ∈ NC², IPS_{𝔽₂}, & EF
    ((∀ (A B : MatTerm) (n : Nat),
        ∃ πI : BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n) ++
            [.meq (.mmul A B) (.mid (.iconst n))],
            [.meq (.mmul B A) (.mid (.iconst n))]⟩,
          πI.proofSize ≤ 4100 * (n + 2) ^ 3) ∧
     InBoolNC2 (fun n => n * n) detF2Bool ∧
     (∀ (n : Nat) (i₀ j₀ : Fin n),
        ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)),
          π.size ≤ 90 * (n + 2) ^ 5 ∧
          π.cert.depth ≤ 25 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
          π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
     (∃ C k : Nat, ∀ (n : Nat) (i₀ j₀ : Fin n),
        ∃ π : EFProof (matInvF2CNF n i₀ j₀),
          π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k)) ∧
    -- (4) Buss (1993) parallel tree contraction & balanced formula Frege equivalence
    ((∀ φ : BForm,
        (∀ ρ : Nat → Bool, (balanceFormula φ).bEval ρ = φ.bEval ρ) ∧
        (balanceFormula φ).bDepth ≤ 18 * Nat.log2 φ.bSize + 18 ∧
        (balanceFormula φ).bSize ≤ 12288 * φ.bSize ^ 12 ∧
        (frege_proves_balanceFormula_iff φ).dagSize ≤ 2 * 10 ^ 16 * φ.bSize ^ 24) ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ π' : TreeFregeProof φ,
          π'.treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
          π'.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) :=
  ⟨buss_frege_php_unconditional_separation_synthesis,
   fun sys₁ ops₁ sys₂ ops₂ =>
     let h := frege_polyBounded_universal_invariance sys₁ ops₁ sys₂ ops₂
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
   ⟨matrix_proof_complexity_grand_atlas.1.2.2.2,
    matrix_proof_complexity_grand_atlas.2.1.2.1,
    matrix_proof_complexity_grand_atlas.2.2.1.2.2.2.1,
    matrix_proof_complexity_grand_atlas.2.2.1.2.2.2.2⟩,
   ⟨buss93_tree_contraction_bfvp_grand_atlas.2.2.1.1,
    buss93_tree_contraction_bfvp_grand_atlas.2.2.2.2.1.2⟩⟩

/-! ## Section 2: Open Frontier Registry & Grand Capstone Atlas -/

/-- **BBP (1995) Open Frontier Registry (`bbp95_open_frontiers`):**
Packages the three principal unrestricted-Frege open problems highlighted by Bonet–Buss–Pitassi
(1995)—Oddtown (`OddtownFregeOpenFrontier`), matrix invertibility `AB = I → BA = I`
(`MatrixInverseFregeOpenFrontier`), and general-`k` Frankl / Sauer–Shelah VC-dimension tautologies
(`FranklFregeOpenFrontier`)—as an explicit triple of propositions without claiming resolution. -/
def bbp95_open_frontiers : Prop × Prop × Prop :=
  (OddtownFregeOpenFrontier, MatrixInverseFregeOpenFrontier, FranklFregeOpenFrontier)

/-- **Grand Capstone Atlas — Bonet–Buss–Pitassi (1995), *Are There Hard Examples for Frege Systems?*
(`hard_examples_for_frege_grand_atlas`):**
Unifies all four verified pillars of this mechanization in one self-contained theorem:
1. Combinatorial proofs and faithful propositional CNF encodings for Bondy, Oddtown, Local LYM,
   Sperner, Kruskal–Katona, and Sauer–Shelah–Frankl (`bbp95_combinatorial_tautologies_pillar`);
2. Constructive polynomial-size constant-depth `TC⁰`-Frege and unrestricted `Frege` (plus Hilbert
   `FregeProof` for Bondy) upper bounds for Bondy, Local LYM, and Sperner
   (`bbp95_bondy_localLym_sperner_frege_ub_pillar`);
3. The Oddtown hard-example separation profile (`AC⁰`-Frege/`DAGRes` exponential lower bounds vs.
   `ER`/`EF`/`IPS_{𝔽₂}` polynomial upper bounds), `2^{O(log² n)}` Berkowitz `det_{𝔽₂}` formulas,
   the `NC²`-depth `PEF` unwinding barrier against exponential `EF` vs. `Frege` separation,
   `Frege → NC¹`-Frege compilation and Diffie–Hellman non-interpolation barriers, and the Frankl
   `k = 1` polynomial `TC⁰`-Frege / `Frege` upper bound
   (`bbp95_oddtown_matrix_frankl_barrier_pillar`);
4. Published proof-complexity context bridges to Buss's PHP Frege proof, Reckhow's universal Frege
   invariance, the matrix proof-complexity atlas, and Buss (1993) parallel tree contraction
   (`bbp95_published_proof_complexity_context_pillar`). -/
theorem hard_examples_for_frege_grand_atlas :
    -- Pillar 1: Combinatorial candidate theorems & faithful CNF encodings
    (((∀ {m n : Nat} (F : Fin m → Finset (Fin n)), Function.Injective F →
         ∃ X : Finset (Fin n), X.card ≤ m - 1 ∧ Function.Injective (fun i => F i ∩ X)) ∧
      (∀ {m n : Nat}, 1 ≤ m → m ≤ n → (bondyCNF m n).Unsatisfiable)) ∧
     ((∀ {m n : Nat} (F : Fin m → Finset (Fin n)),
         (∀ i : Fin m, (F i).card % 2 = 1) →
         (∀ i j : Fin m, i ≠ j → (F i ∩ F j).card % 2 = 0) → m ≤ n) ∧
      (∀ n : Nat, (oddtownCNF n).Unsatisfiable)) ∧
     ((∀ {n r : Nat} (𝒜 : Finset (Finset (Fin n))),
         (𝒜 : Set (Finset (Fin n))).Sized r → r * 𝒜.card ≤ (n - r + 1) * (∂ 𝒜).card) ∧
      (∀ {n : Nat} (𝒜 : Finset (Finset (Fin n))),
         IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.card ≤ Nat.choose n (n / 2)) ∧
      (∀ {n r : Nat} (𝒜 𝒞 : Finset (Finset (Fin n))),
         (𝒜 : Set (Finset (Fin n))).Sized r → 𝒞.card ≤ 𝒜.card →
         Finset.Colex.IsInitSeg 𝒞 r → (∂ 𝒞).card ≤ (∂ 𝒜).card) ∧
      (∀ {n r M S : Nat}, (n - r + 1) * S < r * M → (localLymShadowCNF n r M S).Unsatisfiable) ∧
      (∀ {n M : Nat}, Nat.choose n (n / 2) < M → (spernerAntichainCNF n M).Unsatisfiable)) ∧
     ((∀ {n k : Nat} (𝒜 : Finset (Finset (Fin n))), vcBound n k < 𝒜.card →
         ∃ S : Finset (Fin n), S.card = k ∧ 𝒜.Shatters S) ∧
      (∀ n k : Nat, (franklVC_CNF n k).Unsatisfiable))) ∧
    -- Pillar 2: Polynomial TC⁰-Frege & unrestricted Frege UBs (Bondy, Local LYM, Sperner)
    ((∀ {m n : Nat}, 1 ≤ m → m ≤ n →
        (∃ π : PKTRefutation (bondyCNF m n) 10, π.symbolSize ≤ 2 ^ 42 * (m + n + 2) ^ 24) ∧
        (∃ π : FregeRefutation (bondyCNF m n),
          π.symbolSize ≤ 2 ^ 51 * 8192 ^ 10 * (2 ^ 42 * (m + n + 2) ^ 24 + 2) ^ 98)) ∧
     (∃ C k : Nat, ∀ {m n : Nat}, 1 ≤ m → m ≤ n →
        ∃ π : FregeProof (bondyCNF m n), π.size ≤ C * (m + n + 2) ^ k) ∧
     (∀ {n r M S : Nat}, (n - r + 1) * S < r * M →
        (∃ π : PKTRefutation (localLymShadowCNF n r M S) 2,
          π.symbolSize ≤ 2 ^ 30 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 17) ∧
        (∃ π : FregeRefutation (localLymShadowCNF n r M S),
          π.symbolSize ≤ 2 ^ 51 * 8192 ^ 2 *
            (2 ^ 30 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 17 + 2) ^ 34)) ∧
     (∀ {n M : Nat}, Nat.choose n (n / 2) < M →
        (∃ π : PKTRefutation (spernerAntichainCNF n M) 3,
          π.symbolSize ≤ 2 ^ 32 * (2 ^ n + M + 2) ^ 19) ∧
        (∃ π : FregeRefutation (spernerAntichainCNF n M),
          π.symbolSize ≤ 2 ^ 51 * 8192 ^ 3 * (2 ^ 32 * (2 ^ n + M + 2) ^ 19 + 2) ^ 42))) ∧
    -- Pillar 3: Oddtown profile, NC² determinant & PEF unwinding barrier, & Frankl k = 1 UB
    ((∀ d m n : Nat, 4 ≤ m → m ^ (5 ^ (d + 4)) ≤ n →
        ∀ π : AC0FregeRefutation (oddtownCNF n) d, 2 ^ m ≤ π.symbolSize * (1024 * (n + 2) ^ 2)) ∧
     (∃ C k : Nat, ∀ n : Nat, ∃ π : EFProof (oddtownCNF n),
        π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k) ∧
     (∀ n : Nat, ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (oddtownCNF n)),
        π.size ≤ 36 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
        π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
     (∃ φ : Nat → PForm,
        (∀ (n : Nat) (ρ : Nat → Bool), (φ n).eval ρ = detF2Bool n (fun v => ρ v.val)) ∧
        (∀ n : Nat, (φ n).formSize ≤ 8 * 2 ^ (30 * (Nat.log2 (n + 2) + 1) ^ 2))) ∧
     (∀ (φ : Nat → PForm) (c_s c_d C_p k_p : Nat), 1 ≤ c_s →
        (∀ n : Nat, ∃ π : PEFDeriv [] (φ n),
          π.proof.proofSize ≤ C_p * (n + 2) ^ k_p ∧
          (∀ D ∈ π.defs, D.formSize ≤ c_s) ∧
          pefMaxExtDepth π.base π.defs ≤ c_d * (Nat.log2 (n + 2) + 1) ^ 2) →
        ∀ n : Nat,
          (∃ π' : GenFregeDeriv stdPFormRules [] (φ n),
            π'.proofSize ≤ bbpIffReflSchema.treeSize * (C_p * (n + 2) ^ k_p) *
              2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2))) ∧
          (∃ τ : FDeriv [] (φ n),
            τ.treeSize ≤ dagToTreePFormConst *
              (bbpIffReflSchema.treeSize * (C_p * (n + 2) ^ k_p) *
                2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2)) + 1) ^ 3)) ∧
     (∀ n : Nat, ∃ π : FregeRefutation (franklVC_CNF n 1),
        π.symbolSize ≤ 2 ^ 51 * 8192 * ((120 * n + 9) * (n + 24) + 3) ^ 26)) ∧
    -- Pillar 4: Published proof-complexity context bridges
    ((∀ n : Nat, ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
     (∀ {B₁ B₂ : ConnectiveSig} {R₁ : List (FregeRule B₁)} {R₂ : List (FregeRule B₂)}
        (sys₁ : FregeSystem B₁ R₁) (ops₁ : BasisOps B₁)
        (sys₂ : FregeSystem B₂ R₂) (ops₂ : BasisOps B₂),
        CNFPolyBounded (fregeCNFSystem sys₁ ops₁) ↔
          CNFPolyBounded (fregeCNFSystem sys₂ ops₂)) ∧
     InBoolNC2 (fun n => n * n) detF2Bool ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ π' : TreeFregeProof φ,
          π'.treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
          π'.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) :=
  let p1 := bbp95_combinatorial_tautologies_pillar
  let p2 := bbp95_bondy_localLym_sperner_frege_ub_pillar
  let p3 := bbp95_oddtown_matrix_frankl_barrier_pillar
  let p4 := bbp95_published_proof_complexity_context_pillar
  ⟨⟨⟨p1.1.1, p1.1.2.2⟩, ⟨p1.2.1.1, p1.2.1.2.2⟩, p1.2.2.1, ⟨p1.2.2.2.1, p1.2.2.2.2.2⟩⟩,
   ⟨fun hm hmn => ⟨p2.1.1 hm hmn, p2.1.2.1 hm hmn⟩, p2.1.2.2,
    fun hv => ⟨p2.2.1.1 hv, p2.2.1.2 hv⟩,
    fun hM => ⟨p2.2.2.1 hM, p2.2.2.2 hM⟩⟩,
   ⟨p3.1.1, p3.1.2.2.2.1, p3.1.2.2.2.2, p3.2.1.1, p3.2.1.2, p3.2.2.2.2⟩,
   ⟨p4.1.1, fun s1 o1 s2 o2 => (p4.2.1 s1 o1 s2 o2).1, p4.2.2.1.2.1, p4.2.2.2.2⟩⟩

end PNP.HardExamplesForFregeAtlas

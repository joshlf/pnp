/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomResolutionCore
import PNP.PudlakThapenRandResUpperBounds
import PNP.PudlakThapenRandResLowerBounds
import PNP.InteractiveAndProbabilisticProofAtlas
import PNP.WeakPigeonholeResolutionAtlas
import PNP.RandomSATProofComplexityAtlas

/-!
# Random Resolution Proof-Complexity Atlas

This capstone synthesizes the Pudlák–Thapen Random Resolution (`RandRes`) theory across
foundations, polynomial weak pigeonhole speedups, Yao-minimax exponential lower bounds, and
two-sided strict separations, and places it alongside the interactive/probabilistic proof
complexity atlas, the weak pigeonhole resolution atlas, and the random `3`-SAT collapse atlas.

## Synthesized Pillars

1. **Foundations, Amplification, and Merlin–Arthur Context (`Section 1`):**
   - Exact soundness (`randRes_sound`, `randRes_sound_unSatWord`), `t`-fold probability
     amplification (`randRes_amplify`, `randRes_amplify_singleClause`), and zero-error embeddings
     of deterministic `DAGRes` and `TreeRes` (`dagRes_le_randRes`, `treeRes_le_randRes`).
   - Exact bridges to `MAProofSystem` and `AMProofSystem` (`dagRes_to_maProofSystem`,
     `randRes_to_maProof`, `polySampledRandRes_to_amProofSystem`) paired with the
     Boppana–Håstad–Zachos Polynomial Hierarchy collapse barrier
     (`no_pBounded_maProofSystem_of_ph_uncollapsed`).

2. **Weak Pigeonhole `RandRes` Speedups and `DAGRes ⊊_p RandRes` (`Section 2`):**
   - Explicit `O(m · n)` `RandRes` upper bounds on `wphpCNF m n` and `fwphpCNF m n` at error
     `n / m` (`randRes_wphp_arbitrary_m_ub`, `randRes_fwphp_arbitrary_m_ub`), yielding quadratic
     size `4 * n ^ 2 + n + 2` and error `1 / 2` on `WPHP^{2n}_n` (`randRes_wphp_poly_ub`),
     exponentially amplified `1 / 2 ^ t` error (`randRes_wphp2n_amplified`), and cubic size
     `2 * n ^ 3 + n + 2` at error `1 / n` on `WPHP^{n²}_n` (`randRes_wphp_nSq_ub`).
   - Exact width floor `n ≤ w` on verbatim `wphpCNF m n` (`randRes_wphp_width_floor`), showing
     that the `2 * n` width bound on `WPHP^{2n}_n` is tight up to a factor of `2`.
   - Unconditional exponential separation `DAGRes ⊊_p RandRes`
     (`dagRes_strictly_below_randRes_via_wphp`), contrasted with the deterministic weak pigeonhole
     resolution and bounded-depth Frege landscape (`weak_pigeonhole_resolution_and_frege_atlas`).

3. **Yao-Minimax Lower Bounds, Strong-System Separations, and Random `3`-SAT (`Section 3`):**
   - Finite Yao minimax (`randRes_yao_minimax`) and width–size tradeoff
     (`randRes_width_size_tradeoff`).
   - Exponential `RandRes` lower bounds on explicit MGT-expander Tseitin (`2 ^ Ω(n)`,
     `randRes_explicit_mgt_tseitin_exp_lb`), 4D-grid Tseitin (`2 ^ Ω(√N)`,
     `randRes_grid4_tseitin_exp_lb`), and the Pigeonhole Principle `phpCNF n`
     (`2 ^ Ω(n ^ (1 / 125))` size and linear pigeon-width, `randRes_php_exp_lb`,
     `randRes_php_pigeonWidth_lb`).
   - Two-sided strict proof-complexity hierarchy
     `DAGRes ⊊_p RandRes ⊊_p {Res(⊕), AC⁰[2]-Frege, Frege}`
     (`randRes_strictly_between_dagRes_and_strong_systems`), alongside the simultaneous `2 ^ Ω(n)`
     random `3`-SAT collapse (`random_3cnf_proof_complexity_grand_atlas`).

4. **Grand Synthesis (`Section 4`):**
   - `random_resolution_grand_atlas`: packages all pillars into a single top-level theorem.

## References

- P. Pudlák and N. Thapen (2019), *"Random Resolution Refutations"*, *Computational Complexity*
  28(2):185–239 (`doi:10.1007/s00037-019-00182-7`).
- P. Pudlák and S. R. Buss (2001), *"Interactive Proof Systems and Propositional Proof Complexity"*,
  *Annals of Pure and Applied Logic*.
- E. Ben-Sasson and A. Wigderson (2001), *"Short Proofs Are Narrow — Resolution Made Simple"*,
  *J. ACM* 48(2):149–169.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomResolutionAtlas

open PNP
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.GraphOrderingPrincipleCore (explicitMGTGraph)
open PNP.WeakPigeonholeResArbitraryM (wphpCNF fwphpCNF bpPigeons)
open PNP.RazborovPseudoWidthWPHP (pigeonWidth)
open PNP.WeakPigeonholeComposition (wphpSurplusCNF)
open PNP.BussFregePHP (FregeRefutation)
open PNP.AC02FregeWRPBarrier (AC02BoundedProof)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation)
open PNP.ResKCoreAndHierarchy (ResKProof)
open PNP.BussPudlakLiarGame (ceilLog2)
open PNP.DAGResolutionVerifier
open PNP.SATCertificate (satWord encodeFormula)
open PNP.OptimalProofSystems (unSatWord coSatWord CookReckhowSystem CookReckhowVerifier
  PolyBoundedFor PolyBoundedProofs)
open PNP.MerlinArthurProofSystems (MAProofSystem AMProofSystem PolyBoundedMAProofs
  PolyBoundedAMProofs PerfectCompletenessMA InBM_MA InBM_AM)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP InBM_PH)
open PNP.HrubesPudlakRandomCNFCPLB (KCNF satKCNFs)
open PNP.RandomKCNFExpansionConcentrationCore (unsatDecayBase goodRandomKCNFBadConst)
open PNP.ChvatalSzemerediRandomResLB (randomKCNFDAGThreshold randomKCNFWidthConst
  randomKCNFDAGSizeConst)
open PNP.BenSassonImpagliazzoRandomPCRLB (goodRandomPCKCNFs)
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.SheraliAdamsCore (SAProof)
open PNP.RandomResolutionCore
open PNP.PudlakThapenRandResUpperBounds
open PNP.PudlakThapenRandResLowerBounds
open PNP.InteractiveProofAtlas
open PNP.WeakPigeonholeResolutionAtlas
open PNP.RandomSATProofComplexityAtlas

/-! ## Section 1: Foundations, Amplification, and Merlin–Arthur Barrier Atlas -/

open Classical in
/-- **`RandRes` Foundations, Probability Amplification, and Merlin–Arthur Barrier Atlas
(`randRes_foundations_and_ma_atlas`):**
Collects:
1. Exact soundness (`randRes_sound`, `randRes_sound_unSatWord`) whenever `errNum < errDen`.
2. Zero-error embeddings of deterministic `DAGRes` and `TreeRes` into `RandRes`.
3. General `t`-fold error amplification (`p^t / q^t`) and linear-size single-clause amplification.
4. Coin-indexed `RandRes` completeness/soundness (`randRes_to_maProof`) and `CorePolyTimeFn`-sampled
   compilation into `AMProofSystem unSatWord` (`polySampledRandRes_to_amProofSystem`).
5. The Boppana–Håstad–Zachos Polynomial Hierarchy non-collapse barrier
   (`no_pBounded_maProofSystem_of_ph_uncollapsed`) ruling out polynomially bounded `MA`, `AM`, and
   Cook–Reckhow refutation systems under `PH ≠ Σ₂ᵖ` (or `Σ₂ᵖ ≠ Π₂ᵖ` or `coNP ⊈ NP/poly`). -/
theorem randRes_foundations_and_ma_atlas :
    (∀ {n : Nat} {F : CNF n} {S w errNum errDen : Nat},
      RandResProof F S w errNum errDen →
      errNum < errDen →
      F.Unsatisfiable ∧ unSatWord (encodeFormula F.toFormula) = true) ∧
    (∀ {n : Nat} {F : CNF n},
      (∀ δ : DAGResProof F, ∃ π : RandResProof F δ.size δ.width 0 1, π.numOutcomes = 1) ∧
      (∀ t : TreeResProof F, ∃ π : RandResProof F t.tree.size (treeResWidth t.tree) 0 1,
        π.numOutcomes = 1)) ∧
    (∀ {n : Nat} {F : CNF n} {S w p q : Nat} (π : RandResProof F S w p q) (t : Nat), 1 ≤ t →
      (∃ π' : RandResProof F ((2 * S + 1) ^ t) (t * w) (p ^ t) (q ^ t),
        π'.numOutcomes = π.numOutcomes ^ t ∧
        (∀ wA, π.AuxWidthLe wA → π'.AuxWidthLe (t * wA))) ∧
      (π.AuxLenLe 1 →
        ∃ π' : RandResProof F (2 * t * S) (t * w) (p ^ t) (q ^ t),
          π'.numOutcomes = π.numOutcomes ^ t ∧
          π'.AuxLenLe 1 ∧
          (∀ wA, π.AuxWidthLe wA → π'.AuxWidthLe (t * wA)))) ∧
    (∃ (M : MAProofSystem coSatWord) (A : AMProofSystem coSatWord),
      M.cr = 0 ∧ M.kr = 0 ∧
      (PolyBoundedFor dagResVerifier →
        PolyBoundedMAProofs M ∧ PerfectCompletenessMA M ∧ PolyBoundedAMProofs A)) ∧
    (∀ {n rLen errNum errDen : Nat}, 0 < n → ∀ (F : CNF n)
      (auxWord : BinaryMachine.Word → CNF n),
      (∀ a : Assignment n,
        ((wordsOfLen rLen).filter fun r => !CNF.eval (auxWord r) a).length * errDen ≤
          errNum * 2 ^ rLen) →
      ((∀ r ∈ wordsOfLen rLen, Nonempty (DAGResProof (F ++ auxWord r))) →
        ((wordsOfLen rLen).filter fun r =>
          decide (∃ pf : List Bool,
            checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true)).length =
          2 ^ rLen) ∧
      (¬F.Unsatisfiable →
        ((wordsOfLen rLen).filter fun r =>
          decide (∃ pf : List Bool,
            checkDAGResProof (encodeFormula (F ++ auxWord r).toFormula) pf = true)).length *
            errDen ≤ errNum * 2 ^ rLen)) ∧
    (((∃ L : BinaryMachine.Word → Bool, InBM_PH L ∧ ¬InBM_SigmaP 2 L) ∨
        (∃ L : BinaryMachine.Word → Bool, ¬(InBM_SigmaP 2 L ↔ InBM_PiP 2 L)) ∨
        (∃ L : BinaryMachine.Word → Bool, InCoNP L ∧ ¬InNPPoly L) ∨
        ¬InCoNPPoly satWord) →
      ¬InBM_MA unSatWord ∧
      ¬InBM_AM unSatWord ∧
      ¬(∃ S : CookReckhowSystem, PolyBoundedFor S) ∧
      ¬(∃ V : CookReckhowVerifier, PolyBoundedProofs V)) := by
  refine ⟨fun π herr => ⟨randRes_sound π herr, randRes_sound_unSatWord π herr⟩,
    fun {_ _} => ⟨fun δ => ⟨dagRes_le_randRes δ, rfl⟩, fun t => treeRes_le_randRes t⟩,
    fun π t ht => ⟨randRes_amplify π t ht, fun h1 => randRes_amplify_singleClause π h1 t ht⟩,
    dagRes_to_maProofSystem,
    fun hn F auxWord herr => randRes_to_maProof hn F auxWord herr,
    fun hNC => ?_⟩
  obtain ⟨hMA, hAM, _, _, hCR, hV⟩ := no_pBounded_maProofSystem_of_ph_uncollapsed hNC
  exact ⟨hMA, hAM, hCR, hV⟩

/-! ## Section 2: Weak Pigeonhole Speedups and `DAGRes ⊊_p RandRes` Atlas -/

/-- **Weak Pigeonhole `RandRes` Upper Bounds, Tight Width Floor, and Deterministic Contrast Atlas
(`randRes_wphp_and_separation_atlas`):**
Synthesizes:
1. General `O(m · n)` error-`n / m` `RandRes` refutations of `wphpCNF m n` and `fwphpCNF m n`.
2. Explicit quadratic-size (`4 * n ^ 2 + n + 2`), linear-width (`2 * n`), error-`1 / 2` `RandRes`
   refutations of `WPHP^{2n}_n`, their `1 / 2 ^ t` amplifications, and cubic-size (`2 * n ^ 3 + n + 2`)
   error-`1 / n` refutations of `WPHP^{n²}_n`.
3. Exact width floor `n ≤ w` for every sound `RandResProof` of verbatim `wphpCNF m n`.
4. Unconditional super-polynomial and super-quasi-polynomial separation `DAGRes ⊊_p RandRes` on
   `wphpCNF (2 * n) n`.
5. Contrast with the deterministic weak pigeonhole atlas (`TreeRes` `2 ^ n` lower bound,
   Buss–Pitassi `DAGRes` subexponential upper bound for `m ≥ bpPigeons n`, `DAGRes` `2 ^ ⌊√n⌋`
   lower bound for `m ≤ 2 * n`, quasi-polynomial `AC⁰`-Frege and `Res(⌈log₂ n⌉ + 2)` refutations
   of `WPHP(n², n)`, and Krajíček's `2 ^ ⌊√n⌋` lower bound for constant-width `Res(k)` on
   `WPHP(2n, n)`). -/
theorem randRes_wphp_and_separation_atlas :
    (∀ (m n : Nat), 0 < m →
      (∃ π : RandResProof (wphpCNF m n) (2 * m * n + n + 2) (max m (max n 2)) n m,
        π.numOutcomes = m ∧ π.AuxWidthLe m ∧ π.AuxLenLe n) ∧
      (∃ π : RandResProof (fwphpCNF m n) (2 * m * n + n + 2) (max m (max n 2)) n m,
        π.numOutcomes = m ∧ π.AuxWidthLe m ∧ π.AuxLenLe n)) ∧
    (∀ n : Nat, 1 ≤ n →
      (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
        π.numOutcomes = 2 * n ∧ π.AuxWidthLe (2 * n) ∧ π.AuxLenLe n) ∧
      (∀ t : Nat, 1 ≤ t →
        ∃ π : RandResProof (wphpCNF (2 * n) n) ((2 * (4 * n ^ 2 + n + 2) + 1) ^ t)
          (t * (2 * n)) 1 (2 ^ t),
          π.numOutcomes = (2 * n) ^ t ∧ π.AuxWidthLe (t * (2 * n)))) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : RandResProof (wphpCNF (n * n) n) (2 * n ^ 3 + n + 2) (n * n) 1 n,
        π.numOutcomes = n * n ∧ π.AuxWidthLe (n * n) ∧ π.AuxLenLe n) ∧
    (∀ {m n S w errNum errDen : Nat},
      RandResProof (wphpCNF m n) S w errNum errDen → errNum < errDen → n ≤ w) ∧
    ((∀ (C A deg : Nat), 1 ≤ deg → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 1 ≤ n →
        (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
          π.numOutcomes = 2 * n) ∧
        (∀ δ : DAGResProof (wphpCNF (2 * n) n),
          C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < δ.size)) ∧
      (∀ (C K : Nat), ∃ n : Nat, 1 ≤ n ∧
        (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
          π.numOutcomes = 2 * n) ∧
        (∀ δ : DAGResProof (wphpCNF (2 * n) n),
          C * (4 * n ^ 2 + n + 2) ^ K < δ.size))) ∧
    ((∀ (m n : Nat), ∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size) ∧
      (∀ (m n : Nat), 2 ^ 16 ≤ n → bpPigeons n ≤ m →
        ∃ π : DAGResProof (wphpCNF m n), π.size < 2 ^ n) ∧
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
        ∀ π : DAGResProof (wphpCNF m n), 2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size) ∧
      (∀ n : Nat, 2 ≤ n →
        ∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
          π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2)) ∧
      (∀ n : Nat, 2 ≤ n →
        ∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
          π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
      (∀ k : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
        ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)), 2 ^ (natRoot 2 n) < π.symbolSize)) :=
  ⟨fun m n hm => ⟨randRes_wphp_arbitrary_m_ub m n hm, randRes_fwphp_arbitrary_m_ub m n hm⟩,
   fun n hn => ⟨randRes_wphp_poly_ub n hn, fun t ht => randRes_wphp2n_amplified n t hn ht⟩,
   randRes_wphp_nSq_ub,
   fun π herr => randRes_wphp_width_floor π herr,
   ⟨dagRes_strictly_below_randRes_via_wphp.2.2.1, dagRes_strictly_below_randRes_via_wphp.2.2.2⟩,
   weak_pigeonhole_resolution_and_frege_atlas⟩

/-! ## Section 3: Yao-Minimax Lower Bounds, Strong-System Separations, and Random `3`-SAT -/

open Classical in
/-- **Yao-Minimax `RandRes` Lower Bounds, Two-Sided Hierarchy, and Random `3`-SAT Context Atlas
(`randRes_lower_bounds_and_hierarchy_atlas`):**
Synthesizes:
1. Finite Yao minimax (`randRes_yao_minimax`) and the abstract width–size tradeoff
   (`randRes_width_size_tradeoff`).
2. Strict proof-complexity positioning `DAGRes ⊊_p RandRes ⊊_p {Res(⊕), AC⁰[2]-Frege, Frege}`
   via `WPHP^{2n}_n`, explicit MGT-expander Tseitin (`2 ^ Ω(n)`), 4D-grid Tseitin (`2 ^ Ω(√N)`),
   and `phpCNF n` (`2 ^ Ω(n ^ (1 / 125))`).
3. Linear pigeon-width lower bound (`≥ (n' + 2) / 3`) on `phpCNF n` for narrow-auxiliary `RandRes`.
4. Contrast with the simultaneous `2 ^ Ω(n)` random `3`-SAT proof-complexity collapse for `DAGRes`,
   `TreeRes`, `CDCL`, `PC_F` / `PCR_F`, `SoS`, and `SA` above density `Δ ≥ 6`. -/
theorem randRes_lower_bounds_and_hierarchy_atlas :
    (∀ {n S w errNum errDen : Nat} {F : CNF n}
      (π : RandResProof F S w errNum errDen) (μ : List (Assignment n)),
      ∃ ωStar : Fin π.numOutcomes,
        (π.proof ωStar).size ≤ S ∧
        (π.proof ωStar).width ≤ w ∧
        (μ.filter fun a => !CNF.eval (π.aux ωStar) a).length * errDen ≤ errNum * μ.length) ∧
    (∀ {n S w wAux wLB errNum errDen : Nat} {F : CNF n} (μ : List (Assignment n)),
      (∀ B : CNF n, cnfWidth B ≤ wAux →
        (μ.filter fun a => !CNF.eval B a).length * errDen ≤ errNum * μ.length →
        ∀ δ : DAGResProof (F ++ B), wLB ≤ δ.width) →
      ∀ (π : RandResProof F S w errNum errDen), π.AuxWidthLe wAux →
        wLB ≤ w ∧ 2 ^ ((wLB - max (cnfWidth F) wAux) ^ 2 / (8 * n)) ≤ S) ∧
    (∀ {n S w wAux errNum errDen : Nat},
      6 ≤ n → wAux < n - n / 3 → 3 * errNum * n ^ wAux < errDen →
      ∀ (π : RandResProof (phpCNF n) S w errNum errDen), π.AuxWidthLe wAux →
        ∃ n' : Nat, n - n / 3 ≤ n' ∧
          ∃ δ : DAGResProof (fwphpCNF (n' + 1) n'),
            δ.size ≤ 2 * S ∧
            ∃ C ∈ δ.steps.map DAGResStep.clause, (n' + 2) / 3 ≤ pigeonWidth C) ∧
    ((∀ {n : Nat} {F : CNF n} (δ : DAGResProof F),
        ∃ π : RandResProof F δ.size δ.width 0 1, π.numOutcomes = 1) ∧
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 1 ≤ n →
        (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
          π.numOutcomes = 2 * n) ∧
        (∀ δ : DAGResProof (wphpCNF (2 * n) n),
          2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * δ.size)) ∧
      (∀ (n : Nat), 64 ≤ n →
        ∀ (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool),
        totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
        (∃ ρ : ParityExtendedResProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge),
          ρ.size ≤ 2 * n + 1) ∧
        (∀ {S w wAux errNum errDen : Nat}
          (π : RandResProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge)
            S w errNum errDen),
          π.AuxWidthLe wAux → wAux < n / 93 → 3 * errNum * 2 ^ wAux < errDen →
          n / 93 ≤ w ∧ 2 ^ ((n / 93 - max 22 wAux) ^ 2 / (176 * n)) ≤ S)) ∧
      (∀ (m : Nat) (hm : 2 ≤ m),
        (∃ ρ : AC02BoundedProof (gridTseitinCNF m hm) 6,
          ρ.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
        (∀ {S w wAux errNum errDen : Nat}
          (π : RandResProof (gridTseitinCNF m hm) S w errNum errDen),
          π.AuxWidthLe wAux → wAux < m ^ 3 / 9 → 3 * errNum * 2 ^ wAux < errDen →
          m ^ 3 / 9 ≤ w ∧ 2 ^ ((m ^ 3 / 9 - max 8 wAux) ^ 2 / (32 * m ^ 4)) ≤ S)) ∧
      (∀ (n m : Nat), 4 ≤ m → m ^ 125 ≤ n - n / 3 →
        (∃ ρ : FregeRefutation (phpCNF n), ρ.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
        (∀ {S w wAux errNum errDen : Nat}
          (π : RandResProof (phpCNF n) S w errNum errDen),
          π.AuxWidthLe wAux → wAux < n - n / 3 → 3 * errNum * n ^ wAux < errDen →
          2 ^ m ≤ (2 * S * (3 * (n + 1) + 4) + 1) * (2 * ((n + 1) * n) + 2 * (n + 1) + 5) + 1))) ∧
    (∀ {n Δ : Nat}, 6 ≤ Δ →
      max (randomKCNFDAGThreshold 3 Δ) (randomKCNFSOSThreshold 3 Δ) ≤ n →
      (satKCNFs n 3 (Δ * n)).card * 2 ^ (n / unsatDecayBase 3 Δ) ≤
        Fintype.card (KCNF n 3 (Δ * n)) ∧
      (Finset.univ \ goodRandomPCKCNFs n 3 Δ).card * n ≤
        goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
      (∀ F_cnf ∈ goodRandomPCKCNFs n 3 Δ,
        F_cnf.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F_cnf.toCNF,
          n / randomKCNFWidthConst 3 Δ ≤ π.width ∧
          2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
        (∀ t : TreeResProof F_cnf.toCNF,
          n / randomKCNFWidthConst 3 Δ ≤ treeResWidth t.tree ∧
          2 ^ (n / randomKCNFWidthConst 3 Δ) ≤ t.tree.size) ∧
        (∀ π : SoSProof F_cnf.toCNF,
          n / sosDegConst 3 Δ < π.degree ∧
          2 ^ (n / sosSAExpConst 3 Δ) ≤ π.monomialSize) ∧
        (∀ π : SAProof F_cnf.toCNF,
          n / sosDegConst 3 Δ < π.degree ∧
          2 ^ (n / sosSAExpConst 3 Δ) ≤ π.size))) := by
  refine ⟨fun π μ => randRes_yao_minimax π μ,
    fun μ hadv π hwAux => randRes_width_size_tradeoff μ hadv π hwAux,
    fun hn hwLt herr π hwAux => randRes_php_pigeonWidth_lb hn hwLt herr π hwAux,
    randRes_strictly_between_dagRes_and_strong_systems,
    fun hΔ hn => ?_⟩
  obtain ⟨h1, h2, h3, _⟩ := random_3cnf_proof_complexity_grand_atlas hΔ hn
  refine ⟨h1, by convert h2, fun F_cnf hF => ?_⟩
  obtain ⟨hunsat, _, hdag, htree, _, hsos, hsa⟩ := h3 F_cnf hF
  exact ⟨hunsat, hdag, htree, hsos, fun π => ⟨(hsa π).1, (hsa π).2.2⟩⟩

/-! ## Section 4: Grand Synthesis -/

open Classical in
/-- **Random Resolution Grand Atlas (`random_resolution_grand_atlas`):**
Single top-level synthesis uniting:
1. `RandRes` exact soundness, `t`-fold error amplification, deterministic `DAGRes` / `TreeRes`
   embeddings, `MA` / `AM` bridges, and the BHZ Polynomial Hierarchy collapse barrier.
2. Quadratic `O(n²)` error-`1 / 2` `RandRes` refutations of `WPHP^{2n}_n`, cubic `O(n³)`
   error-`1 / n` refutations of `WPHP^{n²}_n`, exact verbatim width floor `n ≤ w`, and
   unconditional super-polynomial separation `DAGRes ⊊_p RandRes`.
3. Finite Yao-minimax exponential `RandRes` lower bounds on explicit MGT-expander Tseitin
   (`2 ^ Ω(n)`), 4D-grid Tseitin (`2 ^ Ω(√N)`), and `phpCNF n` (`2 ^ Ω(n ^ (1 / 125))`), placing
   `RandRes` strictly between `DAGRes` and `{Res(⊕), AC⁰[2]-Frege, Frege}` alongside the
   deterministic weak pigeonhole and random `3`-SAT proof-complexity landscapes. -/
theorem random_resolution_grand_atlas :
    (∀ {n : Nat} {F : CNF n} {S w errNum errDen : Nat},
      RandResProof F S w errNum errDen → errNum < errDen → F.Unsatisfiable) ∧
    (∀ {n : Nat} {F : CNF n} {S w p q : Nat} (π : RandResProof F S w p q) (t : Nat), 1 ≤ t →
      ∃ π' : RandResProof F ((2 * S + 1) ^ t) (t * w) (p ^ t) (q ^ t),
        π'.numOutcomes = π.numOutcomes ^ t ∧
        (∀ wA, π.AuxWidthLe wA → π'.AuxWidthLe (t * wA))) ∧
    (∀ {m n S w errNum errDen : Nat},
      RandResProof (wphpCNF m n) S w errNum errDen → errNum < errDen → n ≤ w) ∧
    (∀ (C K : Nat), ∃ n : Nat, 1 ≤ n ∧
      (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
        π.numOutcomes = 2 * n) ∧
      (∀ δ : DAGResProof (wphpCNF (2 * n) n), C * (4 * n ^ 2 + n + 2) ^ K < δ.size)) ∧
    (∀ (n : Nat), 64 ≤ n →
      ∀ (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool),
      totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
      (∃ ρ : ParityExtendedResProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge),
        ρ.size ≤ 2 * n + 1) ∧
      (∀ {S w wAux errNum errDen : Nat}
        (π : RandResProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge)
          S w errNum errDen),
        π.AuxWidthLe wAux → wAux < n / 93 → 3 * errNum * 2 ^ wAux < errDen →
        n / 93 ≤ w ∧ 2 ^ ((n / 93 - max 22 wAux) ^ 2 / (176 * n)) ≤ S)) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      (∃ ρ : AC02BoundedProof (gridTseitinCNF m hm) 6,
        ρ.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
      (∀ {S w wAux errNum errDen : Nat}
        (π : RandResProof (gridTseitinCNF m hm) S w errNum errDen),
        π.AuxWidthLe wAux → wAux < m ^ 3 / 9 → 3 * errNum * 2 ^ wAux < errDen →
        m ^ 3 / 9 ≤ w ∧ 2 ^ ((m ^ 3 / 9 - max 8 wAux) ^ 2 / (32 * m ^ 4)) ≤ S)) ∧
    (∀ (n m : Nat), 4 ≤ m → m ^ 125 ≤ n - n / 3 →
      (∃ ρ : FregeRefutation (phpCNF n), ρ.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
      (∀ {S w wAux errNum errDen : Nat}
        (π : RandResProof (phpCNF n) S w errNum errDen),
        π.AuxWidthLe wAux → wAux < n - n / 3 → 3 * errNum * n ^ wAux < errDen →
        2 ^ m ≤ (2 * S * (3 * (n + 1) + 4) + 1) * (2 * ((n + 1) * n) + 2 * (n + 1) + 5) + 1)) ∧
    (((∃ L : BinaryMachine.Word → Bool, InBM_PH L ∧ ¬InBM_SigmaP 2 L) ∨
        (∃ L : BinaryMachine.Word → Bool, ¬(InBM_SigmaP 2 L ↔ InBM_PiP 2 L)) ∨
        (∃ L : BinaryMachine.Word → Bool, InCoNP L ∧ ¬InNPPoly L) ∨
        ¬InCoNPPoly satWord) →
      ¬InBM_MA unSatWord ∧ ¬InBM_AM unSatWord ∧
        ¬(∃ S : CookReckhowSystem, PolyBoundedFor S)) :=
  ⟨fun π herr => (randRes_foundations_and_ma_atlas.1 π herr).1,
   fun π t ht => (randRes_foundations_and_ma_atlas.2.2.1 π t ht).1,
   fun π herr => randRes_wphp_and_separation_atlas.2.2.2.1 π herr,
   randRes_wphp_and_separation_atlas.2.2.2.2.1.2,
   randRes_lower_bounds_and_hierarchy_atlas.2.2.2.1.2.2.1,
   randRes_lower_bounds_and_hierarchy_atlas.2.2.2.1.2.2.2.1,
   randRes_lower_bounds_and_hierarchy_atlas.2.2.2.1.2.2.2.2,
   fun hNC =>
     let ⟨hMA, hAM, hCR, _⟩ := randRes_foundations_and_ma_atlas.2.2.2.2.2 hNC
     ⟨hMA, hAM, hCR⟩⟩

end PNP.RandomResolutionAtlas

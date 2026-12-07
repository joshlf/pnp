/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DiscretelyOrderedModulesCore
import PNP.KrajicekDOMToCPTranslation
import PNP.KrajicekDOMInterpolationAndIndependence
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.KrajicekCommInterpolationAtlas
import PNP.DisjunctiveCuttingPlanesAtlas

/-!
# Capstone Atlas: Discretely Ordered Modules (`DOM`) & Cutting Planes First-Order Extension

This capstone atlas unites our formalization of Jan Krajíček's first-order theory of Discretely
Ordered Modules (`DOM`, *J. Symbolic Logic* 63(4):1582–1596, 1998) across four packages together
with the three adjacent Cutting Planes / communication-interpolation / Disjunctive Cutting Planes
atlases in the repository:

1. **First-Order Model Theory & Semantic Soundness (`DOMModelTheoryPackage`):**
   - `DiscretelyOrderedRing`, `DOMModule`, Boolean interval discreteness (`dom_zero_or_one`),
     general & integer Chvátal–Gomory rounding (`dom_general_cg_rounding`, `dom_ceilDiv_sound`),
   - Standard model `int_isDOM` (`ℤ`) and explicit non-standard Shepherdson polynomial model
     `ShepherdsonPoly.shepherdsonPoly_isDOM` (`ℤ + t · ℚ[t]`) witnessing an infinite element `t`,
     universal positive-integer and `2 ^ k` divisibility, a proper inductive cut, and failure of
     the `∀∃` integer square-root sentence,
   - Exact semantic soundness of Cutting Planes in every `DOMModule` (`cp_sound_in_every_dom`).

2. **Propositional Translation & Linear Equivalence (`DOMToCPTranslationPackage`):**
   - First-order module terms (`DOMTerm`), atomic inequalities (`DOMAtom`), bounded-quantifier
     sentences (`DOMBoundedForm`, `cnfUnsatDOMSentence`), and the `DOM-Seq` calculus (`DOMProof`),
   - Constructive linear-size translation `dom_to_cp_translation` (`≤ 5 * π.size`),
     bounded-coefficient translation `domStar_to_cpStar_translation`, 1-to-1 embedding
     `cp_to_dom_embedding`, exact equivalence `PEquiv domProofSystem cuttingPlanesSystem`,
     completeness `dom_complete_for_unsat_cnf`, and `dom_propositional_translation`.

3. **Feasible Interpolation, Exponential Lower Bounds, & Independence
   (`DOMInterpolationAndIndependencePackage`):**
   - Monotone real feasible interpolation for `DOM` (`dom_feasible_real_interpolation`) and Boolean
     communication feasible interpolation for `DOM*` (`domStar_feasible_bool_interpolation`),
   - Unconditional exponential `DOM` lower bounds on `Clique–Coloring`
     (`2 ^ Ω((n / log^2 n) ^ (1 / 6))`, `dom_clique_coloring_exp_lb`), Broken Mosquito Screen `BMS_m`
     (`2 ^ Ω(m ^ (1 / 6))`, `dom_bms_exp_lb`), and high-probability random `Θ(log n)`-CNFs
     (`dom_random_kcnf_exp_lb`),
   - Polynomial `PHP` upper bound (`≤ 3 * (n + 1) ^ 3`), `DAGRes ≤_p DOM =_p CP`,
     `Unary-DOM ≤_p TC⁰-Frege ≤_p Frege`, and `Clique–Coloring` independence for `DOM`- and
     `DOM*`-translatable theories (`dom_cannot_prove_clique_coloring_poly`,
     `dom_theory_clique_coloring_independence`,
     `domStar_quasipoly_clique_coloring_independence`).

4. **Embedded Neighbour Atlases:**
   - `PNP.CuttingPlanesRealInterpolationAtlas.CuttingPlanesRealInterpolationAtlasPackage`
   - `PNP.KrajicekCommInterpolationAtlas.KrajicekCommAtlasPackage`
   - `PNP.DisjunctiveCuttingPlanesAtlas.DisjunctiveCuttingPlanesAtlasPackage`

## References

- Jan Krajíček, *Discretely Ordered Modules as a First-Order Extension of the Cutting Planes Proof
  System*, J. Symbolic Logic 63(4):1582–1596, 1998 (`doi:10.2307/2586668`).
- Pavel Pudlák, *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone Computations*,
  J. Symbolic Logic 62(3):981–998, 1997.
- John C. Shepherdson, *A Non-Standard Model for a Free Variable Fragment of Number Theory*,
  Bull. Acad. Polon. Sci. 12:79–86, 1964.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CuttingPlanesFirstOrderDOMAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.CuttingPlanesRealInterpolationCore
open PNP.BrokenMosquitoScreenRealLB
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.CuttingPlanesRealInterpolationAtlas
open PNP.KrajicekCommInterpolationCore
open PNP.KrajicekResAndCPCommInterp
open PNP.KrajicekS22IndependenceBridge
open PNP.KrajicekCommInterpolationAtlas
open PNP.TC0Frege
open PNP.DisjunctiveCuttingPlanesAtlas
open PNP.DiscretelyOrderedModulesCore
open PNP.KrajicekDOMToCPTranslation
open PNP.KrajicekDOMInterpolationAndIndependence

/-- Bundled model-theory package for Krajíček's `DOM` axioms, standard `ℤ` and non-standard
Shepherdson `ℤ + t · ℚ[t]` models, Chvátal–Gomory rounding, and Cutting Planes soundness across
every `DOMModule`. -/
structure DOMModelTheoryPackage : Prop where
  -- Boolean interval discreteness in every `DOMModule`: `0 ≤ x ≤ 1_M ↔ x = 0 ∨ x = 1_M`.
  boolean_discreteness :
    ∀ {α M : Type} (R : DiscretelyOrderedRing α) (D : DOMModule R M) (x : M),
      (D.le D.zero x ∧ D.le x D.one) ↔ (x = D.zero ∨ x = D.one)
  -- Integer ceiling-division (Chvátal–Gomory) soundness in every `DOMModule`.
  cg_rounding :
    ∀ {α M : Type} (R : DiscretelyOrderedRing α) (D : DOMModule R M)
      {d : Nat}, 0 < d → ∀ (rhs : Int) {s : M},
        D.le (D.ofInt rhs) (D.smul (R.ofInt (d : Int)) s) →
        D.le (D.ofInt (ceilDiv rhs d)) s
  -- Exact semantic soundness of Cutting Planes in every `DOMModule`.
  cp_sound_every_dom :
    ∀ {α M : Type} (R : DiscretelyOrderedRing α) (D : DOMModule R M)
      {n : Nat} {cnf : CNF n}, CPProof cnf → ∀ {ρ : Fin n → M},
        IsBooleanDOMAssign D ρ → ¬ (∀ c ∈ cnf, cpLineqEvalDOM D (clauseToCPLineq c) ρ)
  -- Standard `ℤ` model satisfies integer square root and finite `2`-adic descent.
  standard_int_props :
    (∀ x : Int, 0 ≤ x → ∃ y : Int, 0 ≤ y ∧ y * y ≤ x ∧ x < (y + 1) * (y + 1)) ∧
    (∀ x : Int, 0 < x → ¬ ∀ k : Nat, ∃ q : Int, ((2 ^ k : Nat) : Int) * q = x)
  -- Non-standard Shepherdson model `ℤ + t · ℚ[t]` has infinite, universally divisible `t`
  -- with no integer square root and a proper inductive cut.
  shepherdson_nonstandard_props :
    (∀ z : Int, ShepherdsonPoly.shepherdsonPoly_isDOM.lt
      (ShepherdsonPoly.shepherdsonPoly_isDOM.ofInt z) ShepherdsonPoly.indet) ∧
    (∀ d : Nat, 0 < d → ∃ q : ShepherdsonPoly,
      ShepherdsonPoly.shepherdsonPoly_isDOM.smul (d : Int) q = ShepherdsonPoly.indet) ∧
    (¬ ∃ y : ShepherdsonPoly,
      ShepherdsonPoly.shepherdsonPoly_isDOM.le (ShepherdsonPoly.mul y y) ShepherdsonPoly.indet ∧
      ShepherdsonPoly.shepherdsonPoly_isDOM.lt ShepherdsonPoly.indet
        (ShepherdsonPoly.mul (ShepherdsonPoly.add y ShepherdsonPoly.one)
          (ShepherdsonPoly.add y ShepherdsonPoly.one))) ∧
    (ShepherdsonStdCut ShepherdsonPoly.zero ∧
      (∀ x, ShepherdsonStdCut x → ShepherdsonStdCut (ShepherdsonPoly.add x ShepherdsonPoly.one)) ∧
      ¬ ShepherdsonStdCut ShepherdsonPoly.indet)

/-- Bundled propositional-translation and completeness package linking `DOM` (`DOM-Seq`,
`DOMBoundedForm`) with `CP` and `CP*`. -/
structure DOMToCPTranslationPackage : Prop where
  -- Linear-size `DOM → CP` translation (`≤ 5 * π.size`).
  dom_to_cp_linear :
    ∀ {n : Nat} {cnf : CNF n} (π : DOMProof cnf), (domToCPProof π).size ≤ 5 * π.size
  -- Bounded-coefficient `DOM* → CP*` translation (`max M 1`, size `≤ 5 * π.size`).
  domStar_to_cpStar :
    ∀ {n : Nat} {cnf : CNF n} (π : DOMProof cnf) (M : Nat),
      DOMStarBound π M →
      CPStarBound (domToCPProof π) (max M 1) ∧ (domToCPProof π).size ≤ 5 * π.size
  -- Exact 1-to-1 size- and coefficient-preserving `CP → DOM` embedding.
  cp_to_dom_exact :
    ∀ {n : Nat} {cnf : CNF n} (π : CPProof cnf),
      (cpToDOMProof π).size = π.size ∧
      (∀ M : Nat, CPStarBound π M → DOMStarBound (cpToDOMProof π) M)
  -- Full model-theoretic & syntactic equivalence across `DOM`, `CP`, `ℤ`, and `ℤ + t · ℚ[t]`.
  propositional_translation :
    ∀ {n : Nat} (cnf : CNF n),
      (Nonempty (DOMProof cnf) ↔ Nonempty (CPProof cnf)) ∧
      (Nonempty (DOMProof cnf) ↔ cnf.Unsatisfiable) ∧
      (Nonempty (DOMProof cnf) ↔ (cnfUnsatDOMSentence cnf).holds int_isDOM Fin.elim0) ∧
      (Nonempty (DOMProof cnf) ↔
        (cnfUnsatDOMSentence cnf).holds ShepherdsonPoly.shepherdsonPoly_isDOM Fin.elim0)
  -- Exact polynomial equivalence `DOM =_p CP`.
  dom_equiv_cp : PEquiv domProofSystem cuttingPlanesSystem

/-- Bundled feasible-interpolation, exponential lower-bound, and independence package for `DOM`
and `DOM*`. -/
structure DOMInterpolationAndIndependencePackage : Prop where
  -- Pudlák monotone real-circuit feasible interpolation for `DOM`.
  real_interpolation :
    ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
      (S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) →
      ∀ π : DOMProof S.toCNF,
        ∃ I : MonotoneRealCircuit nZ,
          I.WellFormed ∧ AllBinaryMRC I ∧
          I.size ≤ max 1 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) *
            (5 * π.size) + 1 ∧
          SeparatesMRC I
            (fun z => ∃ x : Assignment nA, S.evalA x z = true)
            (fun z => ∃ y : Assignment nB, S.evalB y z = true)
  -- Krajíček Boolean monotone feasible interpolation for bounded-coefficient `DOM*`.
  bool_interpolation_domStar :
    ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
      S.zPosOnlyInA →
      ∀ (π : DOMProof S.toCNF) (M : Nat), DOMStarBound π M →
        ∃ I : MonotoneCircuit nZ,
          I.WellFormed ∧
          I.size ≤ (5 * π.size) *
            (nZ * ((nA + nB + nZ) * max M 1) + (2 * ((nA + nB + nZ) * max M 1) + 1)) *
            (4 * (2 * ((nA + nB + nZ) * max M 1) + 1)) ∧
          (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
          (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false)
  -- Unconditional `2 ^ Ω((n / log^2 n) ^ (1 / 6))` `DOM` lower bound on `Clique–Coloring`.
  clique_coloring_exp_lb :
    ∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : DOMProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ 5 * π.size + 1
  -- Super-polynomial `DOM` lower bound on `Clique–Coloring`.
  clique_coloring_superpoly_lb :
    ∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : DOMProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size
  -- Unconditional `2 ^ Ω(m ^ (1 / 6))` `DOM` lower bound on Broken Mosquito Screen `BMS_m`.
  bms_exp_lb :
    ∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : DOMProof (bmsSplitCNF m).toCNF, 2 ^ r ≤ 5 * π.size + 1
  -- High-probability `2 ^ Ω(n ^ (1 / 8))` `DOM` lower bound on random `Θ(log n)`-CNFs.
  random_kcnf_exp_lb :
    ∀ {n₀ : Nat}, 112 ≤ Nat.log2 n₀ →
      let badAndSat := @Finset.filter _
        (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
          ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
        (Classical.decPred _) Finset.univ
      2 ^ hpParamL n₀ * badAndSat.card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
      ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
        F ∉ badAndSat →
        F.toCNF.Unsatisfiable ∧
        ∀ π : DOMProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ 5 * π.size
  -- Polynomial `PHP` refutations in `DOM` vs. exponential `TreeRes` lower bound, plus `DAGRes` sim.
  php_and_dagRes :
    (∀ n : Nat,
      (∃ π : DOMProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
      (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size)) ∧
    PSimulates domProofSystem dagResSystem
  -- Unprovability of `Clique–Coloring` in polynomial `DOM` & theory independence.
  independence :
    (¬ ∃ A d : Nat, ∀ n k : Nat, k ≤ n →
      ∃ π : DOMProof (cliqueColoringSplitCNF n k).toCNF, π.size ≤ A * n ^ d) ∧
    (∀ T : DOMTheoryTranslation, ¬ T.ProvesCC) ∧
    (∀ T : QuasiPolyCommTranslation domStarCommSystem, ¬ T.ProvesCC)
  -- Verified simulation boundary: `Unary-DOM ≤_p TC⁰-Frege ≤_p Frege`.
  tc0_and_frege_simulations :
    (∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unaryDOMProofSystem) ∧
    PSimulates pkFregeSystem unaryDOMProofSystem

/-- **Grand First-Order `DOM` & Cutting Planes Capstone Atlas Package** uniting `DOM` model theory,
`DOM ↔ CP` propositional translation, `DOM`/`DOM*` feasible interpolation & exponential lower
bounds, and the three adjacent Cutting Planes / communication-interpolation / `R(CP)` atlases. -/
structure CuttingPlanesFirstOrderDOMAtlasPackage : Prop where
  -- Model theory of `DOM`, `ℤ` and Shepherdson `ℤ + t · ℚ[t]`, and `CP` soundness in every `DOM`.
  modelTheory : DOMModelTheoryPackage
  -- Linear-size `DOM ↔ CP` / `DOM* → CP*` propositional translation and completeness.
  translation : DOMToCPTranslationPackage
  -- Feasible interpolation, exponential lower bounds (`Clique–Coloring`, `BMS`, random), & indep.
  interpolationAndLB : DOMInterpolationAndIndependencePackage
  -- Neighbour atlas: Cutting Planes monotone real interpolation & random-SAT lower bounds.
  cpRealInterpolation : CuttingPlanesRealInterpolationAtlasPackage
  -- Neighbour atlas: Krajíček Boolean communication interpolation.
  commInterpolation : KrajicekCommAtlasPackage
  -- Neighbour atlas: Disjunctive Cutting Planes (`R(CP)`) simulation lattice & frontier.
  disjunctiveCP : DisjunctiveCuttingPlanesAtlasPackage

/-- Constructive instantiation of `DOMModelTheoryPackage`. -/
theorem dom_model_theory_package : DOMModelTheoryPackage where
  boolean_discreteness := fun _ D x => D.dom_zero_or_one x
  cg_rounding := fun {_ _} _ D {_} hd rhs {_} h => D.dom_ceilDiv_sound hd rhs h
  cp_sound_every_dom := fun {_ _} _ D {_ _} π {_} hbool => cp_sound_in_every_dom D π hbool
  standard_int_props := ⟨int_has_sqrt, int_no_all_two_pow_divisible⟩
  shepherdson_nonstandard_props :=
    ⟨ShepherdsonPoly.shepherdson_t_infinite,
     fun _ hd => ShepherdsonPoly.shepherdson_t_all_divisible hd,
     ShepherdsonPoly.shepherdson_no_sqrt_t,
     ⟨standard_cut_proper_in_shepherdson.1, standard_cut_proper_in_shepherdson.2.1,
      standard_cut_proper_in_shepherdson.2.2.2⟩⟩

/-- Constructive instantiation of `DOMToCPTranslationPackage`. -/
theorem dom_to_cp_translation_package : DOMToCPTranslationPackage where
  dom_to_cp_linear := fun π => dom_to_cp_translation π
  domStar_to_cpStar := fun π M hM => domStar_to_cpStar_translation π M hM
  cp_to_dom_exact := fun π => cp_to_dom_embedding π
  propositional_translation := fun cnf => dom_propositional_translation cnf
  dom_equiv_cp := dom_p_equiv_cp

/-- Constructive instantiation of `DOMInterpolationAndIndependencePackage`. -/
theorem dom_interpolation_and_independence_package : DOMInterpolationAndIndependencePackage where
  real_interpolation := fun S hmono π => dom_feasible_real_interpolation S hmono π
  bool_interpolation_domStar := fun S hpos π M hM =>
    domStar_feasible_bool_interpolation S hpos π M hM
  clique_coloring_exp_lb := fun ht hn π => dom_clique_coloring_exp_lb ht hn π
  clique_coloring_superpoly_lb := dom_clique_coloring_superpoly_lb
  bms_exp_lb := fun hr hm π => dom_bms_exp_lb hr hm π
  random_kcnf_exp_lb := fun hln => dom_random_kcnf_exp_lb hln
  php_and_dagRes := ⟨dom_exponentially_separates_from_treeRes, dom_p_simulates_dagRes⟩
  independence :=
    ⟨dom_cannot_prove_clique_coloring_poly,
     dom_theory_clique_coloring_independence,
     domStar_quasipoly_clique_coloring_independence⟩
  tc0_and_frege_simulations :=
    ⟨fun _ hd => tc0_frege_p_simulates_unaryDOM hd, frege_p_simulates_unaryDOM⟩

/-- **Capstone Theorem: First-Order Discretely Ordered Modules & Cutting Planes Atlas
(`cutting_planes_first_order_dom_atlas`):**
Master Lean 4 instantiation unifying `DOM` model theory, Shepherdson non-standard separation,
`DOM ↔ CP` propositional translation, `DOM` & `DOM*` feasible interpolation, unconditional
exponential lower bounds on `Clique–Coloring`, `BMS_m`, and random `Θ(log n)`-CNFs, and the
Cutting Planes / communication-interpolation / `R(CP)` proof-complexity atlases. -/
theorem cutting_planes_first_order_dom_atlas : CuttingPlanesFirstOrderDOMAtlasPackage where
  modelTheory := dom_model_theory_package
  translation := dom_to_cp_translation_package
  interpolationAndLB := dom_interpolation_and_independence_package
  cpRealInterpolation := cutting_planes_real_interpolation_and_random_sat_atlas
  commInterpolation := krajicek_comm_interpolation_atlas
  disjunctiveCP := disjunctive_cutting_planes_atlas

/-- **Headline Projection (`cutting_planes_first_order_dom_headline`):**
Flat conjunction of the main Krajíček (1998) `DOM` results:
1. Cutting Planes soundness in every `DOMModule`,
2. Exact `DOM =_p CP` linear equivalence (`dom_p_equiv_cp`),
3. Shepherdson non-standard `ℤ + t · ℚ[t]` separation (`dom_nonstandard_model_shepherdson`),
4. Unconditional `2 ^ Ω((n / log^2 n) ^ (1 / 6))` `DOM` lower bound on `Clique–Coloring`,
5. Unconditional `2 ^ Ω(m ^ (1 / 6))` `DOM` lower bound on `BMS_m`,
6. Polynomial `PHP` upper bound vs. `Clique–Coloring` unprovability & `Unary-DOM ≤_p TC⁰-Frege ≤_p Frege`. -/
theorem cutting_planes_first_order_dom_headline :
    (∀ {α M : Type} (R : DiscretelyOrderedRing α) (D : DOMModule R M)
      {n : Nat} {cnf : CNF n}, CPProof cnf → ∀ {ρ : Fin n → M},
        IsBooleanDOMAssign D ρ → ¬ (∀ c ∈ cnf, cpLineqEvalDOM D (clauseToCPLineq c) ρ)) ∧
    PEquiv domProofSystem cuttingPlanesSystem ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : DOMProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ 5 * π.size + 1) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : DOMProof (bmsSplitCNF m).toCNF, 2 ^ r ≤ 5 * π.size + 1) ∧
    (∀ n : Nat, ∃ π : DOMProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
    (¬ ∃ A d : Nat, ∀ n k : Nat, k ≤ n →
      ∃ π : DOMProof (cliqueColoringSplitCNF n k).toCNF, π.size ≤ A * n ^ d) ∧
    ((∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unaryDOMProofSystem) ∧
      PSimulates pkFregeSystem unaryDOMProofSystem) :=
  let A := cutting_planes_first_order_dom_atlas
  ⟨A.modelTheory.cp_sound_every_dom,
   A.translation.dom_equiv_cp,
   A.interpolationAndLB.clique_coloring_exp_lb,
   A.interpolationAndLB.bms_exp_lb,
   fun n => (A.interpolationAndLB.php_and_dagRes.1 n).1,
   A.interpolationAndLB.independence.1,
   A.interpolationAndLB.tc0_and_frege_simulations⟩

end PNP.CuttingPlanesFirstOrderDOMAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConstantVariateHittingSetCore
import PNP.AGS19VariableBootstrappingCore
import PNP.KST23NearOptimalHSGBootstrapping
import PNP.AlgebraicNisanWigdersonHSG
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.BMS13JacobianFaithfulMapCore
import PNP.StructuredPITJacobianAndDiagonalAtlas
import PNP.CEIDegreeBoundedGroebnerAlg
import PNP.AlgebraicNaturalProofsBarrier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# PIT Bootstrapping, Approximative Complexity (`APS ∈ PSPACE`), and Algebraic Hardness Atlas

This unified atlas bridges constant-variate hitting-set bootstrapping (`AGS '18/'19`, `KST '19/'23`),
characteristic-agnostic Zariski-closure / approximative-complexity algorithms (`GSS '18/'19`),
and border hardness (`GKSS '19/'22`) directly into the live `pnp` PIT, algebraic-hardness,
Gröbner-automation, and multi-barrier architecture with **zero** direct `import Mathlib.*`:

1. **Constant-Variate Bootstrapping & Complexity-Rate Guard (`AGS '18/'19`, `KST '19/'23`):**
   - Agrawal–Ghosh–Saxena (*PNAS* 116(17):8107–8118, 2019, `doi:10.1073/pnas.1901272116`;
     *STOC* 2018, `doi:10.1145/3188745.3188762`): constant-variate `s^{n₀^{0.5 - δ}}` black-box
     HSG bootstraps via algebraic-dependence annihilators and `AlgebraicNisanWigdersonHSG` into
     `s^{\exp(\exp(O(\log^* s)))}` general black-box PIT, explicitly enforcing the field-size guard
     (`|F| > poly(s)` or extension queries) and the complexity-rate guard (slightly super-polynomial
     `agsTowerExp`, not literal `P`).
   - Kumar–Saptharishi–Tengse (*ToC* 19(12):1–30, 2023, `doi:10.4086/toc.2023.v019a012`;
     *SODA* 2019, `doi:10.1137/1.9781611975482.40`): barely non-trivial `(s + 1)^{n₀ - ε}`
     constant-variate HSG bootstrapping simultaneously across `AlgCircuit`, `AlgFormula`, and
     `LayeredABP`.

2. **Arbitrary-Field `ZC ⇔ AnnAtZero ⇔ APS ∈ PSPACE` & `AM ∩ coAM` (`GSS '18/'19`):**
   - Guo–Saxena–Sinhababu (*ToC* 15(16):1–30, 2019, `doi:10.4086/toc.2019.v015a016`;
     *CCC* 2018, `doi:10.4230/LIPIcs.CCC.2018.10`): proves `ZC ⇔ AnnAtZero` over **every** field
     (including inseparable maps in `ZMod 2` where `jacobianMatrix = 0`), collapsing `APS` from
     `EXPSPACE` Gröbner elimination (`CEIDegreeBoundedGroebnerAlg`) to `PSPACE` (`InBM_PSPACE`)
     and placing finite-field algebraic dependence in `AM ∩ coAM`.

3. **Border Hardness (`\overline{VP}`) → HSG (`GKSS '19/'22`) & Five-Pillar Bridges:**
   - Guo–Kumar–Saptharishi–Solomon (*SICOMP* 51(2):315–335, 2022, `doi:10.1137/20M1347395`;
     *FOCS* 2019, `doi:10.1109/FOCS.2019.00018`): explicit border-circuit hardness yields hitting
     sets for exact and border circuits (`InBorderCircuit`, `\overline{VP}`).
   - Bridges directly with `KabanetsImpagliazzoPITLowerBound`, `BMS13JacobianFaithfulMapCore`,
     `StructuredPITJacobianAndDiagonalAtlas`, `CEIDegreeBoundedGroebnerAlg`,
     `AlgebraicNaturalProofsBarrier`, `NaturalProofsBarrier`, and `GrandBarrierSynthesis`.

## Attribution and Modular Boundaries

* Related formalizations are constructively credited in
  `https://github.com/cslib-community/cslib-frontier` (`HittingSet/HardnessToHittingSet.lean`
  for `CharZero` depth-`Δ` only, and `HittingSet/{ClosedWronskian,AlgebraicIndependent,DerivativeClosed,LogCurve}.lean`)
  and `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Computability/Circuit/BorderAlgebra.lean`).
* **Peano Consistency Isolation:** All bridges, witnesses, and `pit_bootstrapping_unconditional_atlas`
  are strictly Peano-free; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated
  exclusively to the single final theorem `pit_bootstrapping_grand_capstone`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PITBootstrappingAndAlgebraicHardnessAtlas

open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.HardnessVsRandomnessNW
open PNP.ClockedAlternationCore
open PNP.WilliamsBinaryInstantiation
open PNP.ConstructiveKarpLipton
open PNP.AlgebraicProofCore
open PNP.GroebnerMonomialOrderCore
open PNP.PigeonholeTreeResolution (CNF)
open PNP.AlgebraicNaturalProofsCore
open PNP.SaxenaDiagonalDualityPITCore
open PNP.BMS13JacobianFaithfulMapCore
open PNP.AlgebraicNisanWigdersonHSG
open PNP.ValiantPermanentSelfReduce
open PNP.KabanetsImpagliazzoPITLowerBound
open PNP.StructuredPITJacobianAndDiagonalAtlas
open PNP.CEIDegreeBoundedGroebnerAlg
open PNP.AlgebraicNaturalProofs
open PNP.ConstantVariateHittingSetCore
open PNP.AGS19VariableBootstrappingCore
open PNP.KST23NearOptimalHSGBootstrapping

/-! ## Section 1: Five Cross-Repository Bridges (`BMS13`, `KI04`, `CEI`, `ANP`, `GKSS`) -/

section Bridges

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Bridge 1 — Constant-Variate Bootstrapping & `AlgNW` / `BMS13` Jacobian Faithful Maps:**
Unites:
1. `ags19_constant_var_bootstrapping_pit` (`AGS '18/'19` variable bootstrapping to
   `s^{\exp(\exp(O(\log^* s)))}` with complexity-rate guard `∀ B, ∃ s₀, B < agsTowerExp c s₀`),
2. `algNW_abstract_factoring_hsg` (`AlgebraicNisanWigdersonHSG` Kaltofen-style factoring bridge),
3. `kst23_barely_nontrivial_bootstrapping_unified` (barely non-trivial `(s+1)^{n₀ - ε}` across
   `AlgCircuit`, `AlgFormula`, and `LayeredABP`),
4. `BMS13JacobianFaithfulMapCore` (`bms_jacobian_criterion_of_bounded_degree` under
   `ringChar F = 0 ∨ ringChar F > δ ^ r`, `bms13_blackbox_pit_hitting_set`, and the `ZMod 3`
   vs. `ZMod 7` dichotomy from `StructuredPITJacobianAndDiagonalAtlas`). -/
theorem bridge1_bootstrapping_algnw_and_bms13 :
    (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n₀ : Nat}
      (H : AGSBootstrapHyp F n₀) (W : AGSStageTowerWitness F n₀ H),
      (∀ s : Nat, HasSufficientFieldSize F (H.fieldSizeFn s)) ∧
      (∀ s : Nat, W.hsg.card s ≤ (s + 2) ^ agsTowerExp W.c_tower s) ∧
      (∀ B : Nat, ∃ s₀ : Nat, B < agsTowerExp W.c_tower s₀)) ∧
    (∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]
      (FB : AlgebraicFactoringBound R) {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)}
      (hS : IsNWDesign m d ℓ a S) (p : MvPolynomial (Fin ℓ) R),
      (∀ ℓ' dp s₁ s₂ d₁ d₂, s₁ ≤ s₂ → d₁ ≤ d₂ →
        FB.factorSizeBound ℓ' dp s₁ d₁ ≤ FB.factorSizeBound ℓ' dp s₂ d₂) →
      (∀ C_p : AlgCircuit R ℓ,
        C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
        FB.factorSizeBound ℓ p.totalDegree
          (s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 5)
          (D_C * max 1 p.totalDegree) < C_p.size) →
      ∀ {T : Finset R}, D_C * p.totalDegree < T.card →
        (algNWHittingSet hS p T).card ≤ T.card ^ d ∧
        IsHittingSetFor R (algNWHittingSet hS p T)
          (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C)) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] (kind : AlgModelKind) {n₀ : Nat}
      (G : ConstVarModelHSG F kind n₀) (W : KSTBootstrappedPIT F kind n₀ G),
      (∀ s : Nat, 1 ≤ s → (G.card s) ^ G.epsDen < (s + 1) ^ (n₀ * G.epsDen)) ∧
      (∀ s : Nat, W.genCard s ≤ (s + 2) ^ agsTowerExp W.c_tower s)) ∧
    ((∀ {F : Type} [Field F] [PerfectField F] {r n δ : Nat}
      (g : Fin r → MvPolynomial (Fin n) F),
      (∀ i : Fin r, (g i).totalDegree ≤ δ) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      (AlgebraicIndependent F g ↔ jacobianRank g = r)) ∧
     ((let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) := fun i => MvPolynomial.X i ^ 3
       AlgebraicIndependent (ZMod 3) f ∧
       jacobianMatrix f = 0 ∧
       jacobianRank f = 0 ∧
       ringChar (ZMod 3) ≤ 3 ^ 2 ∧
       ∀ (y : Fin 2 → ZMod 3) (α : Fin 2 → ZMod 3),
         jacobianEval (fun i => bmsVandermondeShift y α (f i)) 0 = 0) ∧
      (let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 7) := fun i => MvPolynomial.X i ^ 3
       (jacobianMatrix f).det ≠ 0 ∧ jacobianRank f = 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ _ n₀ H W
    have h := ags19_constant_var_bootstrapping_pit H W
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro R _ _ _ _ FB m d ℓ a s_C D_C S hS p hmono hhard T hT
    exact algNW_abstract_factoring_hsg FB hS p hmono hhard hT
  · intro F _ _ kind n₀ G W
    have h := kst23_barely_nontrivial_bootstrapping_unified kind G W
    exact ⟨h.2.1, h.2.2.2.1⟩
  · exact ⟨bms_jacobian_characteristic_threshold_atlas.1,
      bms_jacobian_characteristic_threshold_atlas.2.2.2⟩

/-- **Bridge 2 — `KI04` Hardness-vs-Derandomization & `GKSS '22` Border-Hardness HSGs:**
Connects `KabanetsImpagliazzoPITLowerBound` (`whiteBoxPIT_verifies_permanent_circuit`,
`kabanets_impagliazzo_pit_in_p_dichotomy`, `pit_and_nexp_in_ppoly_separates_permanent_from_vp`)
with `GKSS '19/'22` border hardness (`gkss22_border_hardness_to_hsg`), showing how border-circuit
hardness `\overline{VP}` yields hitting sets for both exact and border circuits while `PIT ∈ P`
forces `NEXP ⊄ P/poly ∨ Perm ∉ VP`. -/
theorem bridge2_ki04_and_gkss22_border_hardness :
    (∀ {F : Type} [Field F] (W : GKSSBorderHardnessToHSG F),
      (∀ n : Nat, ¬ InBorderCircuit F (W.ℓ n) (W.borderSizeB n) (W.borderDegB n) (W.hardPoly n)) ∧
      (∀ n : Nat, IsBorderHittingSet F (W.m n) (W.targetSize n) (W.targetDeg n) (W.hsgSet n)) ∧
      (∀ n : Nat, IsHittingSetFor F (W.hsgSet n)
        (fun C => C.size ≤ W.targetSize n ∧ C.formalDegree ≤ W.targetDeg n))) ∧
    (∀ {R : Type} [CommRing R] (W_pit : WhiteBoxPIT R)
      (C : (k : Nat) → AlgCircuit R (k * k)) {N : Nat}, 1 ≤ N →
      (checkPermCircuitsWithPIT W_pit C N = true ↔
        ∀ k : Nat, 1 ≤ k → k ≤ N → (C k).ComputesAt (permanentFamily R) k)) ∧
    (InBM_P circuitPITLang →
      ((∃ L : List Bool → Bool, InBM_NEXP L ∧ ¬ ConstructiveKarpLipton.InPPoly L) ∨
        ¬ InBitBoundedVP (permanentFamily ℤ)) ∧
      ((∃ L : List Bool → Bool, InBM_NEXP L ∧ ¬ ConstructiveKarpLipton.InPPoly L) ∨
        ¬ InUnitConstVP (permanentFamily ℤ))) ∧
    (InBM_P circuitPITLang → NEXPSubsetPPoly →
      InVNP ℤ (permanentFamily ℤ) ∧
      ¬ InBitBoundedVP (permanentFamily ℤ) ∧
      ¬ InUnitConstVP (permanentFamily ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ W
    have h := gkss22_border_hardness_to_hsg W
    exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  · intro R _ W_pit C N hN
    exact whiteBoxPIT_verifies_permanent_circuit W_pit C hN
  · exact kabanets_impagliazzo_pit_in_p_dichotomy
  · exact pit_and_nexp_in_ppoly_separates_permanent_from_vp

/-- **Bridge 3 — `GSS '18/'19` `APS ∈ PSPACE` vs. `CEIDegreeBoundedGroebnerAlg`:**
Contrasts `CEIDegreeBoundedGroebnerAlg`'s `(n + 1) ^ d` (`n^{O(d)}`, worst-case `EXPSPACE`
when Hilbert Nullstellensatz degree is exponential) Gröbner proof-search bounds and
`PC`/`PCR` automation (`ceiGroebnerSearch_complexity_bounds`,
`cei_degree_bounded_automates_pc_and_pcr`) with `GSS '18/'19` `ZC ⇔ AnnAtZero ⇔ APS ∈ PSPACE`
and `AM ∩ coAM` algebraic dependence over **every** field (preserving arbitrary characteristic,
witnessed by `ZMod 2`'s zero-Jacobian map!). -/
theorem bridge3_gss19_pspace_vs_cei_groebner :
    (∀ (W : GSSPSPACEAndAMWitness),
      (∀ {F : Type} [Field F] {m n : Nat}
        (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F),
        (InZariskiClosure f a ↔ AnnAtZero (fun i => f i - MvPolynomial.C (a i))) ∧
        (ApproxInLaurent f a → InZariskiClosure f a)) ∧
      PNP.LeivantMarionTieredPSpace.InBM_PSPACE W.apsLang ∧
      (PNP.MerlinArthurProofSystems.InBM_AM W.algDepLang ∧
        PNP.MerlinArthurProofSystems.InBM_AM (fun x => !W.algDepLang x))) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
      (axioms : List (MvPolynomial (Fin n) F)) (d : Nat),
      let stFinal := ceiFinalState axioms d
      stFinal.mlEntries.length ≤ mlMonoCount n d ∧
      mlMonoCount n d ≤ (n + 1) ^ d) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) (d : Nat),
      (∀ π : PCProof F (cnf.map (clausePoly F)),
        ceiGroebnerSearchCNF F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
      (∀ π₀ : PCProof F (cnf.map (clausePoly F)), π₀.deg ≤ d →
        ∃ π : PCProof F (cnf.map (clausePoly F)),
          ceiGroebnerSearchCNF F cnf d = some π ∧ π.deg ≤ d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W
    have h := gss19_aps_pspace_and_am_coam_any_field W
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro F _ _ n axioms d
    have h := ceiGroebnerSearch_complexity_bounds axioms d
    exact ⟨h.1, h.2.1⟩
  · intro F _ _ n cnf d
    have h := cei_degree_bounded_automates_pc_and_pcr F cnf d
    exact ⟨h.1, h.2.1⟩

/-- **Bridge 4 — Algebraic & Boolean Natural Proofs Barriers (`ANP` / `RR97`):**
Connects hitting-set existence (`SuccinctHittingSet`, `UniversalHittingSet`) with the
`AlgebraicNaturalProofsBarrier` Win–Win Dichotomy (`alg_natural_proof_iff_no_universal_hitting_set`),
singleton diagonal-product evasion (`singleton_diagProd_useful_yet_evades_alg_natural_proof`), and
Boolean Razborov–Rudich natural proofs (`razborov_rudich_natural_proofs_barrier`,
`firstHardTable_useful_yet_anti_large`), explaining why constructive hitting-set bootstrapping
bypasses `ANP` (`coeff-dense`) distinguishers. -/
theorem bridge4_algebraic_and_boolean_natural_proofs :
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
      (C : PolyClass F n) (D_class : DistinguisherClass F n d),
      Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class) ∧
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
      {C : PolyClass F n} {D_class : DistinguisherClass F n d},
      SuccinctHittingSet F n d C D_class → IsEmpty (AlgNaturalProof F n d C D_class)) ∧
    (∀ {k d p r : Nat} [Fact p.Prime],
      1 ≤ k → 2 * k ≤ d → r < 2 ^ k → 3 ≤ p →
      ∀ {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
        D ≠ 0 → D.totalDegree ≤ p - 2 →
        (∀ P ∈ SetMultilinearSizeClass (ZMod p) k r, P ≠ diagProdPoly k (ZMod p)) ∧
        ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
            MvPolynomial.eval c D ≠ 0 → polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))) ∧
    (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
      ∀ (P_b : PNP.NaturalProofsBarrier.TruthTableProperty),
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
            PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
    (∀ (S : Nat → Nat),
      (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
          ¬ PNP.NaturalProofsBarrier.LargeDensity
              (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ n d C D_class
    exact alg_natural_proof_iff_no_universal_hitting_set C D_class
  · intro F _ n d C D_class H
    exact algebraic_natural_proofs_barrier H
  · intro k d p r _ hk hd hr hp D hD hdeg
    exact singleton_diagProd_useful_yet_evades_alg_natural_proof hk hd hr hp hD hdeg
  · intro S invDenom F_prf hSec P_b
    exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F_prf hSec P_b
  · intro S hS
    exact PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS

end Bridges

/-! ## Section 2: Unconditional Peano-Free Atlas & Peano-Isolated Grand Capstone -/

section AtlasAndCapstone

/-- **Peano-Free Unconditional Atlas (`pit_bootstrapping_unconditional_atlas`):**
Synthesizes the full `PIT` Bootstrapping, `GSS '19` `APS ∈ PSPACE`, and `GKSS '22`
border-hardness framework together with all live Peano-free anchors and kernel-checked `decide`
witnesses (`witness_gss_annihilator_finite_fields_decide`, `witness_jacobian_and_field_size_guard_decide`,
`witness_ags_kst_sz_rates_decide`, and `structured_pit_gf3_vs_gf7_jacobian_decide`), completely
free of Peano consistency assumptions. -/
theorem pit_bootstrapping_unconditional_atlas :
    (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n₀ : Nat}
      (H : AGSBootstrapHyp F n₀) (W : AGSStageTowerWitness F n₀ H),
      (∀ s : Nat, HasSufficientFieldSize F (H.fieldSizeFn s)) ∧
      (∀ s : Nat, W.hsg.card s ≤ (s + 2) ^ agsTowerExp W.c_tower s) ∧
      (∀ B : Nat, ∃ s₀ : Nat, B < agsTowerExp W.c_tower s₀)) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] (kind : AlgModelKind) {n₀ : Nat}
      (G : ConstVarModelHSG F kind n₀) (W : KSTBootstrappedPIT F kind n₀ G),
      (∀ s : Nat, 1 ≤ s → (G.card s) ^ G.epsDen < (s + 1) ^ (n₀ * G.epsDen)) ∧
      (∀ s : Nat, W.genCard s ≤ (s + 2) ^ agsTowerExp W.c_tower s)) ∧
    (∀ (W : GSSPSPACEAndAMWitness),
      (∀ {F : Type} [Field F] {m n : Nat}
        (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F),
        (InZariskiClosure f a ↔ AnnAtZero (fun i => f i - MvPolynomial.C (a i))) ∧
        (ApproxInLaurent f a → InZariskiClosure f a)) ∧
      PNP.LeivantMarionTieredPSpace.InBM_PSPACE W.apsLang ∧
      (PNP.MerlinArthurProofSystems.InBM_AM W.algDepLang ∧
        PNP.MerlinArthurProofSystems.InBM_AM (fun x => !W.algDepLang x))) ∧
    (∀ {F : Type} [Field F] (W : GKSSBorderHardnessToHSG F),
      (∀ n : Nat, ¬ InBorderCircuit F (W.ℓ n) (W.borderSizeB n) (W.borderDegB n) (W.hardPoly n)) ∧
      (∀ n : Nat, IsBorderHittingSet F (W.m n) (W.targetSize n) (W.targetDeg n) (W.hsgSet n)) ∧
      (∀ n : Nat, IsHittingSetFor F (W.hsgSet n)
        (fun C => C.size ≤ W.targetSize n ∧ C.formalDegree ≤ W.targetDeg n))) ∧
    (InBM_P circuitPITLang → NEXPSubsetPPoly →
      InVNP ℤ (permanentFamily ℤ) ∧
      ¬ InBitBoundedVP (permanentFamily ℤ) ∧
      ¬ InUnitConstVP (permanentFamily ℤ)) ∧
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
      (C : PolyClass F n) (D_class : DistinguisherClass F n d),
      Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class) ∧
    (checkGSSWitnessZMod 2 = true ∧ checkGSSWitnessZMod 3 = true ∧
     checkGSSWitnessZMod 5 = true ∧ checkGSSWitnessZMod 7 = true ∧
     logStarNat (10 ^ 6) = 4 ∧
     vandermonde3DetZMod5 2 3 ≠ 0 ∧
     ((cubicPairJacobianCoeff 3 = (0, 0) ∧ 3 ≤ 3 ^ 2) ∧ linearVandermondeDetGF5 ≠ 0)) :=
  ⟨bridge1_bootstrapping_algnw_and_bms13.1,
   bridge1_bootstrapping_algnw_and_bms13.2.2.1,
   bridge3_gss19_pspace_vs_cei_groebner.1,
   bridge2_ki04_and_gkss22_border_hardness.1,
   bridge2_ki04_and_gkss22_border_hardness.2.2.2,
   bridge4_algebraic_and_boolean_natural_proofs.1,
   ⟨witness_gss_annihilator_finite_fields_decide.1,
    witness_gss_annihilator_finite_fields_decide.2.1,
    witness_gss_annihilator_finite_fields_decide.2.2.1,
    witness_gss_annihilator_finite_fields_decide.2.2.2,
    witness_ags_kst_sz_rates_decide.1,
    witness_jacobian_and_field_size_guard_decide.1,
    ⟨structured_pit_gf3_vs_gf7_jacobian_decide.1,
     structured_pit_gf3_vs_gf7_jacobian_decide.2.2⟩⟩⟩

/-- **Grand Capstone (`pit_bootstrapping_grand_capstone`):**
Unites the Peano-free `pit_bootstrapping_unconditional_atlas` with the live Peano-isolated
grand syntheses (`StructuredPITJacobianAndDiagonalAtlas.structured_pit_jacobian_diagonal_grand_capstone`,
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`), strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single final capstone. -/
theorem pit_bootstrapping_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n₀ : Nat}
      (H : AGSBootstrapHyp F n₀) (W : AGSStageTowerWitness F n₀ H),
      (∀ s : Nat, HasSufficientFieldSize F (H.fieldSizeFn s)) ∧
      (∀ s : Nat, W.hsg.card s ≤ (s + 2) ^ agsTowerExp W.c_tower s) ∧
      (∀ B : Nat, ∃ s₀ : Nat, B < agsTowerExp W.c_tower s₀)) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] (kind : AlgModelKind) {n₀ : Nat}
      (G : ConstVarModelHSG F kind n₀) (W : KSTBootstrappedPIT F kind n₀ G),
      (∀ s : Nat, 1 ≤ s → (G.card s) ^ G.epsDen < (s + 1) ^ (n₀ * G.epsDen)) ∧
      (∀ s : Nat, W.genCard s ≤ (s + 2) ^ agsTowerExp W.c_tower s)) ∧
    (∀ (W : GSSPSPACEAndAMWitness),
      (∀ {F : Type} [Field F] {m n : Nat}
        (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F),
        (InZariskiClosure f a ↔ AnnAtZero (fun i => f i - MvPolynomial.C (a i))) ∧
        (ApproxInLaurent f a → InZariskiClosure f a)) ∧
      PNP.LeivantMarionTieredPSpace.InBM_PSPACE W.apsLang ∧
      (PNP.MerlinArthurProofSystems.InBM_AM W.algDepLang ∧
        PNP.MerlinArthurProofSystems.InBM_AM (fun x => !W.algDepLang x))) ∧
    (∀ {F : Type} [Field F] (W : GKSSBorderHardnessToHSG F),
      (∀ n : Nat, ¬ InBorderCircuit F (W.ℓ n) (W.borderSizeB n) (W.borderDegB n) (W.hardPoly n)) ∧
      (∀ n : Nat, IsBorderHittingSet F (W.m n) (W.targetSize n) (W.targetDeg n) (W.hsgSet n)) ∧
      (∀ n : Nat, IsHittingSetFor F (W.hsgSet n)
        (fun C => C.size ≤ W.targetSize n ∧ C.formalDegree ≤ W.targetDeg n))) ∧
    (InBM_P circuitPITLang → NEXPSubsetPPoly →
      InVNP ℤ (permanentFamily ℤ) ∧
      ¬ InBitBoundedVP (permanentFamily ℤ) ∧
      ¬ InUnitConstVP (permanentFamily ℤ)) ∧
    (∀ {n : Nat} (C : PureDiagCircuit ℚ n),
      let S := C.toSumOfUnivProds
      let gs := S.gates.map (UnivProdGate.toTensorGate n C.maxExp)
      gs.length ≤ C.terms.length * ((n + 1) * C.maxExp + 1) ∧
      (whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨pit_bootstrapping_unconditional_atlas.1,
   pit_bootstrapping_unconditional_atlas.2.1,
   pit_bootstrapping_unconditional_atlas.2.2.1,
   pit_bootstrapping_unconditional_atlas.2.2.2.1,
   pit_bootstrapping_unconditional_atlas.2.2.2.2.1,
   structured_pit_jacobian_diagonal_grand_capstone.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩

end AtlasAndCapstone

end PNP.PITBootstrappingAndAlgebraicHardnessAtlas

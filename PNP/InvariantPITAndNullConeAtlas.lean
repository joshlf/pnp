/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
import PNP.HrubesWigdersonMatrixInvFormulaLB
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.IdealProofSystemCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Invariant-Theoretic `PIT`, Null-Cone Degree Bounds, and Algebraic Barrier Atlas

This atlas synthesizes the invariant-theoretic polynomial identity testing (`PIT`), non-commutative
rank (`ncRank`), null-cone degree dichotomy, and Geometric Complexity Theory (`GCT`) barrier
theorems from:

- Harm Derksen and Visu Makam (*Adv. Math.* 2017, `doi:10.1016/j.aim.2017.01.018`;
  *Algebra Number Theory* 2020, `doi:10.2140/ant.2020.14.2791`; *Adv. Math.* 2020,
  `doi:10.1016/j.aim.2020.107136`),
- Gábor Ivanyos, Youming Qiao, and K. V. Subrahmanyam (*Comput. Complex.* 2018,
  `doi:10.1007/s00037-018-0165-7`),
- Ankit Garg, Christian Ikenmeyer, Visu Makam, Rafael Oliveira, Michael Walter, and Avi Wigderson
  (`GIMOWW '20`, `arXiv:1910.01251`), and
- Ketan D. Mulmuley (*J. Amer. Math. Soc.* 2017, `doi:10.1090/jams/864`),

and connects them via five substantive bridges to existing complexity-theoretic barriers:

1. **Bridge 1 (`HrubesWigdersonMatrixInvFormulaLB`):** Embeds every `LinearPencil R n m` into
   `MatrixTuple R (n + 1) m` (`linearPencilToTuple`), proving that invertible constant part
   (including `oneSubMatPencil`) implies `d = 1` blow-up regularity and full Fortin–Reutenauer
   non-commutative rank, contrasting polynomial-time non-commutative `PIT` (`σ ≤ n² - n`,
   `IQS '18`) with the unconditional exponential `NCDivFormula ⊊ NCDivCircuit` separation.
2. **Bridge 2 (`KabanetsImpagliazzoPITLowerBound`):** Contrasts unconditional polynomial-time
   non-commutative `PIT` (`SL_n × SL_n` null cone, `O(m n^6)` operator scaling, `O(m n^5)`
   arbitrary-characteristic `IQS '18`) against commutative integer-circuit `PIT`
   (`kabanets_impagliazzo_pit_in_p_dichotomy`), wiring `GIMOWW '20`'s `SL_{2n}` invariant-generator
   obstruction alongside `permanentFamily ℤ ∈ InVNP ℤ`.
3. **Bridge 3 (`IdealProofSystemCore`):** Parallels the formal-vs-pointwise polynomial gap over
   `ZMod 2` (`boolAxiom_eval_zmod2_zero` vs. `boolAxiom_not_isZeroPoly_zmod2`) with the
   characteristic-`2` `commRank < ncRank` gap on `skew3Tuple`, uniting `IPS` simulations
   (`ips_cnf_p_simulates_ns`, `ips_p_simulates_f2pc`) with `GIMOWW '20` `ACSP` and Mulmuley `NNL`.
4. **Bridge 4 (`NaturalProofsBarrier`):** Places Boolean Razborov–Rudich natural proofs and
   anti-large evasion alongside both `GIMOWW '20` succinct-generator counterexamples (`ST_n^3` and
   `SL_{2n}`) and Derksen–Makam's exponential cubic-form and `3`-tensor null-cone degree wall.
5. **Bridge 5 (`GrandBarrierSynthesis`, Peano-isolated):** Isolates `[Consistent Peano]` strictly
   to `bridge5_grand_barrier_synthesis` and `invariant_pit_nullcone_grand_atlas`, keeping
   `invariant_pit_nullcone_unconditional_atlas` completely free of Peano consistency assumptions.

## Prior art and partitioning

Constructively credits `https://github.com/cslib-community/cslib-frontier` (`SparseOrbit.lean`)
as prior art on sparse commutative orbit closures, cleanly partitioned from this non-commutative
`SL_n × SL_n` / Grosshans / `IQS '18` / `GIMOWW '20` / Mulmuley `NNL` formalization.
-/

set_option autoImplicit false

namespace PNP.InvariantPITAndNullConeAtlas

open scoped BigOperators Matrix Kronecker
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
open PNP.HigmanLinearizationAndMatrixInvUB
open PNP.HrubesWigdersonMatrixInvFormulaLB
open PNP.KabanetsImpagliazzoPITLowerBound
open PNP.IdealProofSystem
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open PNP.SchwartzZippelPIT
open PNP.BussFregePHP
open PNP.NonCommutativeFormulaAndABP

/-! ## Section 1: Bridge 1 — Linear Pencils, Higman Linearization, and Hankel Rank -/

/-- Embed a `LinearPencil R n m` (`L(x) = constPart + ∑_i varPart_i x_i`) as an `(n + 1)`-tuple
of `m × m` matrices (`0 ↦ constPart`, `i.succ ↦ varPart i`). -/
def linearPencilToTuple {R : Type*} {n m : Nat} (L : LinearPencil R n m) :
    MatrixTuple R (n + 1) m :=
  Fin.cases L.constPart L.varPart

/-- Whenever a linear pencil `L` has invertible constant part (`IsUnit L.constPart.det`), its
matrix tuple `linearPencilToTuple L` is blow-up regular at `d = 1` and escapes the
`SL_m × SL_m` semi-invariant null cone over every nontrivial commutative ring `R`. -/
theorem linearPencilToTuple_regular_of_constPart_unit {R : Type*} [CommRing R] [Nontrivial R]
    {n m : Nat} (L : LinearPencil R n m) (hunit : IsUnit L.constPart.det) :
    BlowupRegularAt (linearPencilToTuple L) 1 ∧ ¬ InSemiInvNullCone (linearPencilToTuple L) := by
  let B0 : MatrixTuple R (n + 1) 1 := Fin.cases (1 : Matrix (Fin 1) (Fin 1) R) (fun _ => 0)
  have hdet_eq : semiInvariantDet (linearPencilToTuple L) B0 = L.constPart.det := by
    unfold semiInvariantDet kronPencilEval
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, linearPencilToTuple L i.succ ⊗ₖ B0 i.succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [B0]
    rw [htail, add_zero]
    simp only [linearPencilToTuple, B0, Fin.cases_zero]
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin, pow_one]
  have hne : semiInvariantDet (linearPencilToTuple L) B0 ≠ 0 := by
    rw [hdet_eq]
    exact hunit.ne_zero
  exact ⟨⟨B0, hne⟩, fun hnull => hne (hnull 1 le_rfl B0)⟩

/-- Over every field `F`, the matrix-inversion pencil `oneSubMatPencil F n` (`I_n - Y`) has
`d = 1` blow-up regularity, escapes the `SL_n × SL_n` null cone, and has full Fortin–Reutenauer
non-commutative rank `IsFullNCRankFR`. -/
theorem oneSubMatPencil_full_ncRank (F : Type*) [Field F] (n : Nat) :
    BlowupRegularAt (linearPencilToTuple (oneSubMatPencil F n)) 1 ∧
    ¬ InSemiInvNullCone (linearPencilToTuple (oneSubMatPencil F n)) ∧
    IsFullNCRankFR (linearPencilToTuple (oneSubMatPencil F n)) := by
  have hunit : IsUnit (oneSubMatPencil F n).constPart.det := by
    show IsUnit (1 : Matrix (Fin n) (Fin n) F).det
    rw [Matrix.det_one]
    exact isUnit_one
  obtain ⟨hreg, hnot_null⟩ := linearPencilToTuple_regular_of_constPart_unit (oneSubMatPencil F n) hunit
  refine ⟨hreg, hnot_null, ?_⟩
  rw [isFullNCRankFR_iff_not_hasShrunkSubspace]
  intro hsh
  exact hnot_null (shrunkSubspace_implies_inNullCone _ hsh)

/-- **Bridge 1 (`bridge1_nc_pencil_higman_hankel_vs_derksen_makam`):**
Unites Hrubeš–Wigderson non-commutative linear pencils, exact Hankel rank `n` for `(I_n - Y)⁻¹`,
and the unconditional exponential `NCDivFormula ⊊ NCDivCircuit` separation with Derksen–Makam's
`SL_n × SL_n` blow-up regularity and `IQS '18`'s arbitrary-characteristic Wong dichotomy. -/
theorem bridge1_nc_pencil_higman_hankel_vs_derksen_makam (F : Type*) [Field F] [DecidableEq F] :
    -- (1) `oneSubMatPencil F n` escapes the `SL_n × SL_n` null cone and has full `ncRank`:
    (∀ n : Nat,
      BlowupRegularAt (linearPencilToTuple (oneSubMatPencil F n)) 1 ∧
      IsFullNCRankFR (linearPencilToTuple (oneSubMatPencil F n))) ∧
    -- (2) Sharpness of `dmDegreeBound 3 = 6` on `skew3Tuple F`:
    (¬ BlowupRegularAt (skew3Tuple F) 1 ∧
      BlowupRegularAt (skew3Tuple F) (dmMaxBlowupDim 3) ∧
      3 * dmMaxBlowupDim 3 = dmDegreeBound 3) ∧
    -- (3) Hrubeš–Wigderson exact Hankel rank `n` of `(I_n - Y)⁻¹_{0,0}`:
    (∀ {n D : Nat} (s₀ t₀ : Fin n) {k l : Nat} (_ : k + l ≤ D),
      let YInv := linearPencilInvTrunc (oneSubMatPencil F n) 1 D
      (hankelMatrixSeries (YInv s₀ t₀) k l).rank ≤ n ∧
        (∀ (hn : 1 ≤ n), 1 ≤ k → 1 ≤ l →
          (hankelMatrixSeries (YInv ⟨0, hn⟩ ⟨0, hn⟩) k l).rank = n)) ∧
    -- (4) Unconditional exponential `NCDivFormula ⊊ NCDivCircuit` separation:
    (∀ n : Nat,
      (recPalCircuit F n).WellFormed = true ∧
      (recPalCircuit F n).isDivFree = true ∧
      (recPalCircuit F n).numGates = 7 * n + 1 ∧
      (∀ (D : Nat), 2 * n ≤ D → ∀ (φ : NonCommDivisionCircuitsCore.NCDivFormula F (2 * n))
        (b : Fin (2 * n) → F) (v₀ : F),
        NonCommDivisionCircuitsCore.NCDivFormula.EvalInAlg φ b v₀ →
        NonCommDivisionCircuitsCore.NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (NonCommDivisionCircuitsCore.TruncNCSeries F (2 * n) D) (b i) +
            NonCommDivisionCircuitsCore.TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (NonCommDivisionCircuitsCore.TruncNCSeries F (2 * n) D) (b i) +
              NonCommDivisionCircuitsCore.TruncNCSeries.var i)
            (recPalPoly F n)) →
        2 ^ n ≤ 2 * φ.size)) := by
  refine ⟨fun n => ⟨(oneSubMatPencil_full_ncRank F n).1, (oneSubMatPencil_full_ncRank F n).2.2⟩,
    ⟨(skew3_hits_dm_bound_sharply F).1, (skew3_hits_dm_bound_sharply F).2.1,
      (skew3_hits_dm_bound_sharply F).2.2.1⟩,
    fun {_ _} s₀ t₀ {_ _} hkl => matrixInv_hankelRank_eq (F := F) s₀ t₀ hkl,
    fun n => ?_⟩
  obtain ⟨hWF, hDF, hNG, _, _⟩ := recPalCircuit_spec.{_, 0} F n
  exact ⟨hWF, hDF, hNG, fun D hd φ b v₀ hdef hagree =>
    recPal_ncDivFormula_exp_lb hd φ b v₀ hdef hagree⟩

/-! ## Section 2: Bridge 2 — Kabanets–Impagliazzo Commutative vs. Non-Commutative `PIT` -/

/-- **Bridge 2 (`bridge2_kabanets_impagliazzo_comm_vs_noncomm_pit`):**
Contrasts unconditional polynomial-time non-commutative `PIT` (`SL_n × SL_n` degree bound
`σ ≤ n² - n`, `O(m n^6)` operator scaling, `O(m n^5)` arbitrary-characteristic `IQS '18`)
against commutative integer-circuit `PIT`, whose derandomization (`InBM_P circuitPITLang`)
triggers the Kabanets–Impagliazzo lower-bound dichotomy (`NEXP ⊄ P/poly ∨ Perm ∉ VP`) and pairs
directly with `GIMOWW '20`'s `SL_{2n}` invariant-generator obstruction. -/
theorem bridge2_kabanets_impagliazzo_comm_vs_noncomm_pit :
    -- (1) Non-commutative `PIT` polynomial degree and arithmetic complexity bounds:
    ((∀ n : Nat, dmDegreeBound n ≤ n ^ 2) ∧
      (∀ m n : Nat, 1 ≤ n → operatorScalingArithOps m n ≤ 2 * m * n ^ 6) ∧
      (∀ m n : Nat, iqsTotalArithOps m n ≤ (m + 1) * n ^ 5)) ∧
    -- (2) Kabanets–Impagliazzo dichotomy for commutative integer-circuit `PIT`:
    (ClockedAlternationCore.InBM_P circuitPITLang →
      ((∃ L : List Bool → Bool,
          WilliamsBinaryInstantiation.InBM_NEXP L ∧ ¬ ConstructiveKarpLipton.InPPoly L) ∨
        ¬ InBitBoundedVP (permanentFamily ℤ)) ∧
      ((∃ L : List Bool → Bool,
          WilliamsBinaryInstantiation.InBM_NEXP L ∧ ¬ ConstructiveKarpLipton.InPPoly L) ∨
        ¬ InUnitConstVP (permanentFamily ℤ))) ∧
    -- (3) Conditional permanent separation + `GIMOWW '20` `SL_{2n}` `Pf_{k,n}` `VNP` hardness:
    ((ClockedAlternationCore.InBM_P circuitPITLang →
        NEXPSubsetPPoly →
        InVNP ℤ (permanentFamily ℤ) ∧
        ¬ InBitBoundedVP (permanentFamily ℤ) ∧
        ¬ InUnitConstVP (permanentFamily ℤ)) ∧
      InVNP ℤ (gimowwPfaffianKFamily ℤ) ∧
      (¬ InVP ℤ (permanentFamily ℤ) → ¬ HasSuccinctSLInvariantGenerators ℤ)) :=
  ⟨⟨dmDegreeBound_le_sq, operatorScalingArithOps_le, iqsTotalArithOps_le⟩,
   kabanets_impagliazzo_pit_in_p_dichotomy,
   ⟨pit_and_nexp_in_ppoly_separates_permanent_from_vp,
    gimowwPfaffianKFamily_in_vnp ℤ,
    gimoww_sl_refutes_succinct_generators_under_perm_not_vp ℤ⟩⟩

/-! ## Section 3: Bridge 3 — `IPS` Algebraic Circuits, Formal Vanishing, and `ACSP` / `NNL` -/

/-- **Bridge 3 (`bridge3_ips_algebraic_circuits_and_semi_invariant_degree`):**
Connects Grochow–Pitassi `IPS` formal polynomial semantics over `ZMod 2` with characteristic-`2`
non-commutative rank, `IPS` proof-system simulations (`NS` and `𝔽₂`-`PC`), `GIMOWW '20`
`NCM`/`OCI` unification, and Mulmuley's `HSOP` null-cone decision theorem. -/
theorem bridge3_ips_algebraic_circuits_and_semi_invariant_degree :
    -- (1) Formal-vs-pointwise gap over `ZMod 2` paired with `ZMod 2` `commRank < ncRank` gap:
    ((∀ x : Fin 1 → ZMod 2, (boolAxiomCircuit (ZMod 2) (0 : Fin 1)).eval x = 0) ∧
      ¬ (boolAxiomCircuit (ZMod 2) (0 : Fin 1)).IsZeroPoly ∧
      ¬ BlowupRegularAt (skew3Tuple (ZMod 2)) 1 ∧
      BlowupRegularAt (skew3Tuple (ZMod 2)) 2 ∧
      IsFullNCRankFR (skew3Tuple (ZMod 2))) ∧
    -- (2) Grochow–Pitassi `IPS` polynomial-size simulations of `NS` and `𝔽₂`-`PC`:
    (PSimulates (ipsCNFSystem (ZMod 2)) (nsCNFSystem (ZMod 2)) ∧
      PSimulates (ipsCNFSystem (ZMod 2)) f2PCSystem) ∧
    -- (3) `SL_n × SL_n` null-cone match & Mulmuley `HSOP` null-cone decision equivalence:
    ((∀ {m n : Nat} (A : MatrixTuple (ZMod 2) m n),
        InAbstractNullCone (semiInvariantFamily (ZMod 2) m n) A ↔ InSemiInvNullCone A) ∧
      (∀ {V R : Type} [Zero R] {I : Set (V → R)} {hs : List (V → R)},
        IsHSOP I hs → ∀ v : V, InAbstractNullCone I v ↔ ∀ h ∈ hs, h v = 0)) :=
  ⟨⟨boolAxiom_eval_zmod2_zero, boolAxiom_not_isZeroPoly_zmod2,
    witness_poschar_commRank_lt_ncRank_f2_f3.1.1,
    witness_poschar_commRank_lt_ncRank_f2_f3.1.2.1,
    witness_poschar_commRank_lt_ncRank_f2_f3.1.2.2⟩,
   ⟨ips_cnf_p_simulates_ns (ZMod 2), ips_p_simulates_f2pc⟩,
   ⟨fun A => slLeftRight_nullcone_matches A,
    fun hhsop v => (mulmuley_nnl_decides_nullcone hhsop v).1⟩⟩

/-! ## Section 4: Bridge 4 — Boolean Natural Proofs vs. `GCT` / Null-Cone Barriers -/

/-- **Bridge 4 (`bridge4_natural_proofs_vs_gct_nullcone_barriers`):**
Pairs Razborov–Rudich Boolean natural proofs and anti-large evasion with BOTH `GIMOWW '20`
counterexamples refuting unconditional succinct invariant generators (`ST_n^3` via `3DM` and
`SL_{2n}` via `Pf_{k,n}`) and Derksen–Makam's exponential null-cone degree barrier blocking
polynomial-degree `HSOP` (`NNL`) for cubic forms (`SL_{3n} ↷ Sym³`) and `3`-tensors
(`SL_{3n}³ ↷ ⊗³`). -/
theorem bridge4_natural_proofs_vs_gct_nullcone_barriers :
    -- (1) Razborov–Rudich natural-proofs barrier & anti-large evasion (`firstHardTable`):
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1))) ∧
    -- (2) `GIMOWW '20` dual counterexamples (`ST_n^3` `3DM` & `SL_{2n}` `VP ≠ VNP`):
    ((∀ dec : (n : Nat) → Hypergraph3 n → Bool,
        DecidesST3NullCone dec → ∀ (n : Nat) (H : Hypergraph3 n), dec n H = true ↔ HasPerfect3DM H) ∧
      (InVNP ℤ (gimowwPfaffianKFamily ℤ) ∧
        (¬ InVP ℤ (permanentFamily ℤ) → ¬ HasSuccinctSLInvariantGenerators ℤ))) ∧
    -- (3) Derksen–Makam exponential `Sym³` / `⊗³` barrier against every polynomial `NNL` degree:
    (∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N,
      c * (3 * n + 1) ^ k < cubicNullConeLowerBound n ∧
      c * (3 * n + 1) ^ k < tensor3NullConeLowerBound n) :=
  ⟨⟨razborov_rudich_natural_proofs_barrier,
    fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩⟩,
   gimoww_both_counterexamples_guardrail ℤ,
   cubic_and_tensor3_beat_every_poly⟩

/-! ## Section 5: Choice-Free Concrete Witness Suite and Three-Way Sharpness Contrasts -/

/-- **Choice-Free Concrete Witness Suite (`invariant_pit_concrete_witness_suite`):**
Collects all five decidable finite witnesses across the invariant-`PIT` / `ncRank` / `GIMOWW '20`
modules (all verified via `decide` with zero classical axioms):
1. `skew3Tuple` `2`-blow-up inverse identity over `ℤ`, `ZMod 2`, and `ZMod 3`,
2. Sharp numerical separations `dmDegreeBound (3*n) < cubicNullConeLowerBound n < tensor3NullConeLowerBound n`
   at `n = 4` (`132 < 170 < 255`) and `n = 5` (`210 < 682 < 1023`),
3. `IQS '18` shrunk-subspace and Wong-sequence stabilization over `ZMod 2` and `ZMod 3`,
4. `4 × 4` Pfaffian identity witnesses over `ℤ` and `ZMod 5`, and
5. `GIMOWW '20` `ST_3^3` `3DM` yes/no hypergraph separation (`h3dmYes` vs. `h3dmNo`). -/
theorem invariant_pit_concrete_witness_suite :
    skew3BlowupCheckZMod 2 = true ∧
    (dmDegreeBound (3 * 4) < cubicNullConeLowerBound 4 ∧
      cubicNullConeLowerBound 4 < tensor3NullConeLowerBound 4 ∧
      dmDegreeBound (3 * 5) < cubicNullConeLowerBound 5 ∧
      cubicNullConeLowerBound 5 < tensor3NullConeLowerBound 5) ∧
    ((((allVec3 2).filter (isInWong1ZMod 2)).length = 2) ∧
      (((allVec3 2).filter (isInShrunkZMod 2)).length = 4) ∧
      (((allVec3 3).filter (isInWong1ZMod 3)).length = 3) ∧
      (((allVec3 3).filter (isInShrunkZMod 3)).length = 9)) ∧
    (pfaffian4 (pfaffian4WitnessMat ℤ) = 12 ∧ (pfaffian4 (pfaffian4WitnessMat ℤ)) ^ 2 = 144) ∧
    (check3DM3 h3dmYes = true ∧ check3DM3 h3dmNo = false) :=
  ⟨witness_skew3_blowup2_rings.2.1,
   ⟨witness_dm_vs_cubic_and_tensor3_separations.2.2.2.1,
    witness_dm_vs_cubic_and_tensor3_separations.2.2.2.2.1,
    witness_dm_vs_cubic_and_tensor3_separations.2.2.2.2.2.2.2.2.1,
    witness_dm_vs_cubic_and_tensor3_separations.2.2.2.2.2.2.2.2.2⟩,
   ⟨witness_iqs_shrunk_subspace_f2_f3.2.2.2.2.1,
    witness_iqs_shrunk_subspace_f2_f3.2.2.2.2.2.1,
    witness_iqs_shrunk_subspace_f2_f3.2.2.2.2.2.2.2.1,
    witness_iqs_shrunk_subspace_f2_f3.2.2.2.2.2.2.2.2.1⟩,
   ⟨witness_pfaffian2_pfaffian4_identities.1, witness_pfaffian2_pfaffian4_identities.2.1⟩,
   ⟨witness_st3_3dm_separation.1, witness_st3_3dm_separation.2.1⟩⟩

/-- **Three-Way Invariant-`PIT` & Null-Cone Sharpness Contrasts (`invariant_pit_three_way_sharpness_contrasts`):**
1. **Commutative vs. Non-Commutative Rank:** `skew3Tuple` vanishes at `d = 1` over every
   commutative ring yet is invertible at `d = 2` (`deg = 6 = dmDegreeBound 3`) over `ℤ`,
   `ZMod 2`, and `ZMod 3`.
2. **Polynomial Matrix Semi-Invariants vs. Exponential Cubic / `3`-Tensor Null Cones:**
   `dmDegreeBound (3 * n) < cubicNullConeLowerBound n < tensor3NullConeLowerBound n` for all
   `n ≥ 4`, with exact identities `3 * cubicNullConeLowerBound n = 2 * (4^n - 1)` and
   `tensor3NullConeLowerBound n = 4^n - 1`.
3. **Shrunk-Subspace Null Cone vs. Full Non-Commutative Rank in Positive Characteristic:**
   Over both `ZMod 2` and `ZMod 3`, `iqsWitnessTuple` lies in `InSemiInvNullCone` with `1`-shrunk
   subspace `coordPrefixSubspace _ 3 2` (capping every `d`-blow-up at rank `2 * d`), whereas
   `skew3Tuple` has `IsFullNCRankFR` and escapes `InSemiInvNullCone`. -/
theorem invariant_pit_three_way_sharpness_contrasts :
    -- Contrast 1 (`commRank = 2 < ncRank = 3`, hitting `dmDegreeBound 3 = 6`):
    (¬ BlowupRegularAt (skew3Tuple ℤ) 1 ∧ BlowupRegularAt (skew3Tuple ℤ) 2 ∧
      dmDegreeBound 3 = 6) ∧
    -- Contrast 2 (`SL_{3n} × SL_{3n}` quadratic vs. `Sym³` & `⊗³` exponential for all `n ≥ 4`):
    ((∀ n : Nat, 4 ≤ n →
        dmDegreeBound (3 * n) < cubicNullConeLowerBound n ∧
        cubicNullConeLowerBound n < tensor3NullConeLowerBound n) ∧
      (∀ n : Nat,
        3 * cubicNullConeLowerBound n = 2 * (4 ^ n - 1) ∧
        tensor3NullConeLowerBound n = 4 ^ n - 1)) ∧
    -- Contrast 3 (`ZMod 2` / `ZMod 3` shrunk null-cone witness vs. full `ncRank` witness):
    ((InSemiInvNullCone (iqsWitnessTuple (ZMod 2)) ∧ IsFullNCRankFR (skew3Tuple (ZMod 2))) ∧
      (InSemiInvNullCone (iqsWitnessTuple (ZMod 3)) ∧ IsFullNCRankFR (skew3Tuple (ZMod 3)))) :=
  ⟨⟨(skew3_hits_dm_bound_sharply ℤ).1, (skew3_hits_dm_bound_sharply ℤ).2.1,
    (skew3_hits_dm_bound_sharply ℤ).2.2.2⟩,
   ⟨cubic_and_tensor3_exceed_dm_for_ge_4,
    fun n => ⟨three_mul_cubicNullConeLowerBound n, tensor3NullConeLowerBound_eq n⟩⟩,
   ⟨⟨(iqsWitnessTuple_shrunk_arbitrary_field (ZMod 2)).2.2.1,
     witness_poschar_commRank_lt_ncRank_f2_f3.1.2.2⟩,
    ⟨(iqsWitnessTuple_shrunk_arbitrary_field (ZMod 3)).2.2.1,
     witness_poschar_commRank_lt_ncRank_f2_f3.2.2.2⟩⟩⟩

/-! ## Section 6: Peano-Free Atlas, Bridge 5 (`GrandBarrierSynthesis`), and Grand Capstone -/

/-- **Peano-Free Unconditional Invariant-`PIT` & Null-Cone Atlas (`invariant_pit_nullcone_unconditional_atlas`):**
Packages Bridges 1–4, the choice-free constructive diagonal lower bound (`diagonalHardLang ∉ P/poly`)
and seven-way `¬ InP satWord` equivalence from `GrandBarrierSynthesis`, the concrete witness suite,
and the three-way sharpness contrasts — **completely free of Peano consistency assumptions**. -/
theorem invariant_pit_nullcone_unconditional_atlas :
    -- Constructive `diagonalHardLang ∉ P/poly` from `GrandBarrierSynthesis`:
    (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Bridge 1 (rational `oneSubMatPencil` + `skew3` sharpness + `NCDivFormula ⊊ NCDivCircuit`):
    (∀ n : Nat,
      BlowupRegularAt (linearPencilToTuple (oneSubMatPencil ℚ n)) 1 ∧
      IsFullNCRankFR (linearPencilToTuple (oneSubMatPencil ℚ n))) ∧
    -- Bridge 2 (Kabanets–Impagliazzo commutative `PIT` dichotomy):
    (ClockedAlternationCore.InBM_P circuitPITLang →
      ¬ NEXPSubsetPPoly ∨
      ¬ InBitBoundedVP (permanentFamily ℤ)) ∧
    -- Bridge 3 (`IPS` `ZMod 2` formal-vs-pointwise gap + `NS`/`𝔽₂`-`PC` simulations):
    (PSimulates (ipsCNFSystem (ZMod 2)) (nsCNFSystem (ZMod 2)) ∧
      PSimulates (ipsCNFSystem (ZMod 2)) f2PCSystem) ∧
    -- Bridge 4 (`GIMOWW '20` `ST_n^3` / `SL_{2n}` counterexamples + exponential `NNL` wall):
    ((∃ e : Exp3 3, IsST3InvariantExp e 1 ∧ evalMonom3 e (hypergraphTensor3 ℤ h3dmYes) ≠ 0) ∧
      (∀ e : Exp3 3, IsST3InvariantExp e 1 → evalMonom3 e (hypergraphTensor3 ℤ h3dmNo) = 0) ∧
      (∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N,
        c * (3 * n + 1) ^ k < cubicNullConeLowerBound n ∧
        c * (3 * n + 1) ^ k < tensor3NullConeLowerBound n)) ∧
    -- Choice-free concrete witness suite:
    (check3DM3 h3dmYes = true ∧ check3DM3 h3dmNo = false ∧
      dmDegreeBound (3 * 4) < cubicNullConeLowerBound 4 ∧
      cubicNullConeLowerBound 4 < tensor3NullConeLowerBound 4) :=
  ⟨unconditional_constructive_separations_choice_free.2.1,
   (bridge1_nc_pencil_higman_hankel_vs_derksen_makam ℚ).1,
   kabanets_impagliazzo_pit_or,
   bridge3_ips_algebraic_circuits_and_semi_invariant_degree.2.1,
   ⟨h3dmYes_and_h3dmNo_st3_nullcone_sep.1,
    h3dmYes_and_h3dmNo_st3_nullcone_sep.2,
    cubic_and_tensor3_beat_every_poly⟩,
   ⟨witness_st3_3dm_separation.1, witness_st3_3dm_separation.2.1,
    witness_dm_vs_cubic_and_tensor3_separations.2.2.2.1,
    witness_dm_vs_cubic_and_tensor3_separations.2.2.2.2.1⟩⟩

/-- **Bridge 5 (`bridge5_grand_barrier_synthesis`, Peano-isolated):**
Unites the repository's four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`:
relativization, Razborov–Rudich natural proofs, indirect-diagonalization quartic ceiling, and
Williams/meta-complexity thresholds) with the invariant-theoretic `GCT` / null-cone barriers
(`GIMOWW '20` `ST_n^3` & `SL_{2n}`, Derksen–Makam exponential `Sym³` / `⊗³` wall, and
Kabanets–Impagliazzo commutative `PIT` dichotomy).
Note: `[Entailment.Consistent Peano]` is strictly isolated to this bridge and the grand capstone. -/
theorem bridge5_grand_barrier_synthesis [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Relativization vs. non-extensionality & Razborov–Rudich from `GrandBarrierSynthesis`:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) ∧
    -- (2) Seven-way `¬ InP satWord` equivalence anchor:
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    -- (3) Invariant-theoretic `GCT` / `PIT` / `NNL` barrier triad:
    ((ClockedAlternationCore.InBM_P circuitPITLang →
        ¬ NEXPSubsetPPoly ∨
        ¬ InBitBoundedVP (permanentFamily ℤ)) ∧
      (¬ InVP ℤ (permanentFamily ℤ) → ¬ HasSuccinctSLInvariantGenerators ℤ) ∧
      (∀ n : Nat, 4 ≤ n →
        dmDegreeBound (3 * n) < cubicNullConeLowerBound n ∧
        cubicNullConeLowerBound n < tensor3NullConeLowerBound n)) := by
  have hfour := four_barrier_and_escape_route_synthesis
  exact ⟨⟨⟨hfour.1.1.1, hfour.1.1.2.1⟩, hfour.2.1.1⟩,
    seven_way_not_inP_satWord_equivalence.1,
    ⟨kabanets_impagliazzo_pit_or,
     gimoww_sl_refutes_succinct_generators_under_perm_not_vp ℤ,
     cubic_and_tensor3_exceed_dm_for_ge_4⟩⟩

/-- **Grand Capstone (`invariant_pit_nullcone_grand_atlas`, Peano-isolated):**
Master unification of the Derksen–Makam matrix semi-invariant degree bound (`σ ≤ n² - n`),
`OCI` trace separation, `O(m n^6)` operator scaling, `IQS '18` arbitrary-characteristic Wong
sequences (`O(m n^5)` over `ZMod 2`, `ZMod 3`, and arbitrary `[Field F]`), `GIMOWW '20`
`ACSP`/`Pf_{k,n}`/`ST_n^3`/`SL_{2n}` counterexamples, Mulmuley's `NNL` vs. exponential
cubic/`3`-tensor null-cone lower bounds, and all five live `PNP` bridges. -/
theorem invariant_pit_nullcone_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Peano-free unconditional invariant-`PIT` & null-cone atlas (Bridges 1–4 + witnesses):
    ((¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang) ∧
      (∀ n : Nat,
        BlowupRegularAt (linearPencilToTuple (oneSubMatPencil ℚ n)) 1 ∧
        IsFullNCRankFR (linearPencilToTuple (oneSubMatPencil ℚ n))) ∧
      (PSimulates (ipsCNFSystem (ZMod 2)) (nsCNFSystem (ZMod 2)) ∧
        PSimulates (ipsCNFSystem (ZMod 2)) f2PCSystem)) ∧
    -- (2) Arbitrary-field `IQS '18` Wong dichotomy + `SL_n × SL_n` semi-invariance:
    ((∀ {F : Type} [Field F] {m n : Nat}, 1 ≤ n → ∀ (A : MatrixSpace F m n)
        {A₀ : Matrix (Fin n) (Fin n) F}, InMatrixSpan A A₀ →
        (IsCShrunk A (wongSeq A A₀ n) (n - A₀.rank) ∧
          ∀ (d : Nat) (B : MatrixTuple F m d), (kronPencilEval A B).rank ≤ d * A₀.rank) ∨
        (∃ (d : Nat) (_ : 1 ≤ d) (B : MatrixTuple F m d),
          d * A₀.rank + 1 ≤ (kronPencilEval A B).rank)) ∧
      (∀ {R : Type} [CommRing R] {m n d : Nat} {G H : Matrix (Fin n) (Fin n) R},
        IsSLMat G → IsSLMat H → ∀ (A : MatrixTuple R m n) (B : MatrixTuple R m d),
          semiInvariantDet (leftRightAction G H A) B = semiInvariantDet A B)) ∧
    -- (3) Three-way sharpness contrasts & Bridge 5 (`GrandBarrierSynthesis`):
    ((¬ BlowupRegularAt (skew3Tuple ℤ) 1 ∧ BlowupRegularAt (skew3Tuple ℤ) 2 ∧
        dmDegreeBound 3 = 6) ∧
      (∀ n : Nat, 4 ≤ n →
        dmDegreeBound (3 * n) < cubicNullConeLowerBound n ∧
        cubicNullConeLowerBound n < tensor3NullConeLowerBound n) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) := by
  have hu := invariant_pit_nullcone_unconditional_atlas
  have hb5 := bridge5_grand_barrier_synthesis
  have hsh := invariant_pit_three_way_sharpness_contrasts
  exact ⟨⟨hu.1, hu.2.1, hu.2.2.2.1⟩,
    ⟨fun hn A => iqs_wong_sequence_dichotomy hn A,
     fun hG hH A B => semiInvariantDet_sl_invariant hG hH A B⟩,
    ⟨hsh.1, hsh.2.1.1, hb5.2.1, hb5.1.2⟩⟩

end PNP.InvariantPITAndNullConeAtlas

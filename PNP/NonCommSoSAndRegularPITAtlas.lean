/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.HWYSumOfSquaresToNCCircuitLB
import PNP.AJMRSparseAndPlusMinusRegularNCPIT
import PNP.Nisan91NonCommABPCore
import PNP.NonCommABPNisan91Atlas
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.RazShpilkaDeterministicNCPIT
import PNP.KS01DeterministicSparsePITTheorem
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Non-Commutative Sum-of-Squares Lower Bounds and Regular PIT Synthesis Atlas

This atlas synthesizes the non-commutative algebraic circuit lower-bound program of
Hrubeš, Wigderson, and Yehudayoff (*J. AMS* 2011, `doi:10.1090/S0894-0347-2011-00694-2`;
*STOC* 2010, `doi:10.1145/1806689.1806781`; *CCC* 2010, `doi:10.1109/CCC.2010.34`) and the
deterministic non-commutative polynomial identity testing (`NC-PIT`) framework of Arvind, Joglekar,
Mukhopadhyay, and Raja (*Theory of Computing* 2019, `doi:10.4086/toc.2019.v015a007`; *STOC* 2017,
`doi:10.1145/3055399.3055442`) with the surrounding algebraic complexity and barrier corpus:

1. **Pillar I (`hwy_structure_and_nonassoc_pillar`):** Constructive Strassen homogenization,
   balanced wrap-term structure decomposition for homogeneous non-commutative circuits,
   unconditional exponential non-associative vs associative separation over every field `F`
   (including `ZMod 2`), and canonical relationless lifting (`HWYNCStructureAndTensorDecompCore`).
2. **Pillar II (`hwy_sos_and_char2_pillar`):** Classical Hurwitz sum-of-squares identities,
   Hessian-rank linear lower bounds under `(2 : F) ≠ 0`, exact characteristic-`2` collapse
   refutation over `ZMod 2`, and the conditional `[CharZero F]` reduction showing that superlinear
   sum-of-squares lower bounds imply exponential non-commutative circuit lower bounds for both the
   twin-word polynomial `ncSquare` and the non-commutative permanent `ncPerm`
   (`HWYSumOfSquaresToNCCircuitLB`).
3. **Pillar III (`ajmr_nc_pit_and_amitsur_levitzki_pillar`):** The Amitsur–Levitzki `S_4` sharp
   `2 × 2` vs `3 × 3` matrix-dimension PIT trap, deterministic black-box sparse `NC-PIT` via
   modular-hash automata over every field `F`, deterministic polynomial-time white-box `NC-PIT`
   for `±`-regular circuits (`ajmrRegularPIT`), double-exponential sparsity / exponential `NCABP`
   separation (`repeatedSquareCircuit`), and executable `ZMod 2` witnesses
   (`AJMRSparseAndPlusMinusRegularNCPIT`).
4. **Pillar IV (`noncomm_hierarchy_and_pit_landscape_bridge`):** Unified cross-domain bridge to
   Nisan's *STOC 1991* exact `NCABP` / `NCFormula` lower bounds (`NonCommABPNisan91Atlas`),
   arbitrary-characteristic Wong-sequence non-commutative rank (`IQSArbitraryCharNonCommRankCore`),
   Raz–Shpilka deterministic white-box `NCABP` / `NCFormula` PIT (`RazShpilkaDeterministicNCPIT`),
   Klivans–Spielman deterministic black-box commutative sparse PIT
   (`KS01DeterministicSparsePITTheorem`), and the algebraic natural proofs win-win barrier
   (`AlgebraicNaturalProofsBarrier`).
5. **Master Atlas & Isolated Grand-Barrier Capstone (`Section 5`):**
   - `noncomm_sos_and_regular_pit_atlas` packages Pillars I–IV **unconditionally** (no arithmetic
     consistency hypothesis).
   - `noncomm_sos_regular_pit_and_grand_barrier_capstone` isolates the single
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption to its conjunction
     with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Credits and prior formalizations

We gratefully acknowledge prior Lean 4 formalizations of Amitsur–Levitzki, non-commutative rank,
and non-commutative hitting sets:
- `https://github.com/google-deepmind/formal-papers` (`AmitsurLevitzki*.lean`, `NoncommRank.lean`)
- `https://github.com/cslib-community/cslib-frontier` (`HittingSet/NoncommABP.lean`, `GeneralABP.lean`)
-/

set_option autoImplicit false

namespace PNP.NonCommSoSAndRegularPITAtlas

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.HWYSumOfSquaresToNCCircuitLB
open PNP.AJMRSparseAndPlusMinusRegularNCPIT

/-! ## Section 1: Pillar I — `HWY '10/'11` Structure Decomposition & Non-Associative Separation -/

/-- **Pillar I (`hwy_structure_and_nonassoc_pillar`):**
Bundles constructive Strassen homogenization (`NCCircuit.homogenize_spec`), the balanced wrap-term
structure theorem (`hwy11_balanced_structure_decomp`), the unconditional exponential
non-associative vs associative separation over every field `F` (`hwy10_nonassoc_vs_assoc_exp_separation`),
and canonical relationless lifting (`naToNC_ncToNALeft`). -/
theorem hwy_structure_and_nonassoc_pillar :
    (∀ (F : Type) [CommSemiring F] {n d : Nat} (hn : 0 < n) (hd : 1 ≤ d) (C : NCCircuit F n),
      (C.homogenize hn d hd).toNCCircuit.evalOut = homogPart d C.evalOut ∧
      (C.homogenize hn d hd).size = (d + 2) + C.size * (d + 1) * (2 * d + 1)) ∧
    (∀ (F : Type) [CommSemiring F] {n d : Nat}, 2 ≤ d → ∀ (C : HomogNCCircuit F n d),
      ∃ L : List (WrapTerm F n d),
        L.length ≤ C.size * (d + 1) ∧
        (∀ T ∈ L, IsBalancedWrapTerm T) ∧
        (L.map WrapTerm.eval).sum = C.toNCCircuit.evalOut) ∧
    (∀ (F : Type) [Field F] (m : Nat),
      (∀ C : NACircuit F 3, C.evalOut = naSepPoly F m → 2 ^ m ≤ C.size) ∧
      ∃ C : NCCircuit F 3,
        C.evalOut = naToNC (naSepPoly F m) ∧ C.size = 2 * m + 8 ∧ C.evalOut ≠ 0) ∧
    (∀ (F : Type) [Semiring F] {n : Nat} (f : NCPoly F n),
      naToNC (ncToNALeft f) = f) :=
  ⟨fun _ _ _ d hn hd C => C.homogenize_spec hn d hd,
   fun _ _ _ _ hd C => hwy11_balanced_structure_decomp hd C,
   fun F _ m => hwy10_nonassoc_vs_assoc_exp_separation F m,
   fun _ _ _ f => naToNC_ncToNALeft f⟩

/-! ## Section 2: Pillar II — `HWY '11` Sum-of-Squares Bridge & `ZMod 2` Collapse Refutation -/

/-- **Pillar II (`hwy_sos_and_char2_pillar`):**
Bundles classical sum-of-squares identities (`brahmagupta_fibonacci_sos`, `euler_four_square_sos`,
`trivial_sos_upper_bound`), the linear Hessian rank lower bound under `(2 : F) ≠ 0`
(`signed_sos_ge_n_of_two_ne_zero`, `sos_ge_n_of_charZero`), the mandatory characteristic-`2`
collapse witnesses over `ZMod 2` (`zmod2_sos_collapse_all_n`, `zmod2_sos_collapse_witness_decide`,
`zmod2_refutes_sos_linear_lb`), the `{0, x_0, x_1}` projection of `ncPerm` onto `ncSquare`
(`ncSubstOpt_ncPerm_eq_ncSquare`), and the main conditional `[CharZero F]` non-commutative
permanent circuit lower bound (`hwy11_sos_superlinear_implies_exp_ncPerm_lb`). -/
theorem hwy_sos_and_char2_pillar :
    (∀ (R : Type) [CommRing R],
      HasSoSIdentity R 2 2 ∧ HasSoSIdentity R 4 4 ∧ ∀ N : Nat, HasSoSIdentity R N (N * N)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ {N m : Nat},
      HasSignedSoSIdentity F N m → N ≤ m) ∧
    ((∀ n : Nat, HasSoSIdentity (ZMod 2) n 1) ∧
      (∀ {n : Nat}, 2 ≤ n → HasSoSIdentity (ZMod 2) n 1 ∧ ¬ (n ≤ 1)) ∧
      ((∀ x y : Fin 2 → ZMod 2,
          (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2) ∧
       (∀ x y : Fin 3 → ZMod 2,
          (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2) ∧
       (∀ x y : Fin 4 → ZMod 2,
          (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2))) ∧
    (∀ (F : Type) [CommSemiring F] (k : Nat),
      ncSubstOpt (permToSquareMap k) (ncPerm F (4 * k)) = ncSquare F 2 (2 * k)) ∧
    (∀ (F : Type) [Field F] [CharZero F] {k g : Nat}, 1 ≤ k →
      (∀ m : Nat, HasSignedSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m) →
      (∀ C : NCCircuit F 2, C.evalOut = ncSquare F 2 (2 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)) ∧
      (∀ C : NCCircuit F ((4 * k) * (4 * k)), C.evalOut = ncPerm F (4 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1))) :=
  ⟨fun R _ => ⟨brahmagupta_fibonacci_sos R, euler_four_square_sos R, trivial_sos_upper_bound R⟩,
   fun _ _ h2 _ _ h => signed_sos_ge_n_of_two_ne_zero h2 h,
   ⟨zmod2_sos_collapse_all_n, fun hn => zmod2_refutes_sos_linear_lb hn,
    zmod2_sos_collapse_witness_decide⟩,
   fun F _ k => ncSubstOpt_ncPerm_eq_ncSquare F k,
   fun _ _ _ _ _ hk hsos => (hwy11_sos_superlinear_implies_exp_ncPerm_lb hk).1 hsos⟩

/-! ## Section 3: Pillar III — `AJMR '19` Sparse & `±`-Regular `NC-PIT` vs. Amitsur–Levitzki -/

/-- **Pillar III (`ajmr_nc_pit_and_amitsur_levitzki_pillar`):**
Bundles the Amitsur–Levitzki `S_4` sharp `2 × 2` vs `3 × 3` PIT obstruction
(`amitsur_levitzki_small_matrix_pit_trap`), deterministic black-box sparse `NC-PIT` over every
field `F` (`ajmr_sparse_nc_pit_deterministic_hitting_set`), deterministic polynomial-time white-box
`±`-regular `NC-PIT` (`ajmrRegularPIT_iff_eval_eq_zero`, `ajmrRegularPIT_opCount_bound`),
exponential separation beyond `NCABP` (`repeatedSquareCircuit_support_card`,
`repeatedSquareCircuit_beats_ncabp`), and executable `ZMod 2` `decide` witnesses
(`ajmrRegularPIT_concrete_witnesses_zmod2`). -/
theorem ajmr_nc_pit_and_amitsur_levitzki_pillar :
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      stdPoly R 4 ≠ 0 ∧
      (∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) R, ncEvalMatrix A (stdPoly R 4) = 0) ∧
      ∃ B : Fin 4 → Matrix (Fin 3) (Fin 3) R, ncEvalMatrix B (stdPoly R 4) ≠ 0) ∧
    (∀ (F : Type) [Field F] {n D t : Nat} {f : NCPoly F n},
      IsNCSparse f t → IsNCDegLe f D →
      (f = 0 ↔
        ∀ p (hp : p ∈ (Finset.range (ajmrSparsePrimeBound n D t + 1)).filter Nat.Prime),
          ncEvalMatrix (modHashAutomatonMats F n D p (Finset.mem_filter.mp hp).2.pos) f = 0)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n Δ w : Nat}
      (C : PlusMinusRegularCircuit F n Δ w),
      (ajmrRegularPIT C = true ↔ C.eval = 0) ∧
      ajmrTotalOpCount C Δ (le_refl Δ) ≤ 6 * w ^ 2 * n + Δ * (4 * w ^ 3 + 6 * w ^ 4)) ∧
    (∀ (F : Type) [Field F] (Δ : Nat),
      (repeatedSquareCircuit F Δ).eval.coeff.support.card = 2 ^ (2 ^ Δ) ∧
      ∀ B : NCABP F 2 (2 ^ Δ), B.evalPoly = (repeatedSquareCircuit F Δ).eval →
        2 ^ Δ + 1 ≤ B.totalSize) ∧
    (ajmrRegularPIT (repeatedSquareCircuit (ZMod 2) 3) = false ∧
      ajmrRegularPIT commutatorWitnessZMod2 = false ∧
      ajmrRegularPIT zeroIdentityWitnessZMod2 = true) :=
  ⟨fun R _ _ => amitsur_levitzki_small_matrix_pit_trap R,
   fun _ _ _ _ _ _ hs hd => ajmr_sparse_nc_pit_deterministic_hitting_set hs hd,
   fun _ _ _ _ Δ _ C => ⟨ajmrRegularPIT_iff_eval_eq_zero C, ajmrRegularPIT_opCount_bound C Δ (le_refl Δ)⟩,
   fun F _ Δ => ⟨repeatedSquareCircuit_support_card F Δ, repeatedSquareCircuit_beats_ncabp F Δ⟩,
   ajmrRegularPIT_concrete_witnesses_zmod2⟩

/-! ## Section 4: Pillar IV — Cross-Domain Bridges to Nisan '91, IQS, Raz–Shpilka, KS01 & ANP -/

/-- **Pillar IV (`noncomm_hierarchy_and_pit_landscape_bridge`):**
Connects the `HWY '10/'11` and `AJMR '19` formalizations directly to five verified anchors in the
algebraic complexity and barrier corpus:
1. **Nisan '91 (`NonCommABPNisan91Atlas`):** exact `2^n` `NCABP` lower/upper bounds for `ncPerm`
   and `ncDet` plus abelianization to the commutative permanent and determinant.
2. **IQS Arbitrary-Char Non-Commutative Rank (`IQSArbitraryCharNonCommRankCore`):** the
   arbitrary-characteristic Wong-sequence shrunk-subspace vs matrix-blowup dichotomy.
3. **Raz–Shpilka Deterministic White-Box `NC-PIT` (`RazShpilkaDeterministicNCPIT`):**
   polynomial-time zero testing for `HomogNCABP` and `NCFormula` (strictly extended in degree and
   sparsity by `ajmrRegularPIT` on `PlusMinusRegularCircuit`).
4. **Klivans–Spielman Deterministic Black-Box Commutative Sparse PIT
   (`KS01DeterministicSparsePITTheorem`):** the commutative counterpart to `AJMR '19` modular-hash
   automaton black-box sparse `NC-PIT`.
5. **Algebraic Natural Proofs Barrier (`AlgebraicNaturalProofsBarrier`):** the win-win equivalence
   between algebraic natural proofs and universal hitting sets / algebraic PRGs. -/
theorem noncomm_hierarchy_and_pit_landscape_bridge :
    -- (1) Nisan '91 NCABP exact bounds & commutative abelianization of `ncPerm` / `ncDet`
    ((∀ (R : Type) [CommRing R] (n : Nat),
        ncToMvPoly (ncPerm R n) =
          (PNP.IdealProofSystem.permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X ∧
        ncToMvPoly (ncDet R n) = (PNP.NonCommABPNisan91Atlas.genericVarMatrix R n).det) ∧
      (∀ (F : Type) [Field F] (n : Nat),
        (∀ B : NCABP F (n * n) n, B.evalPoly = ncDet F n → 2 ^ n ≤ B.totalSize) ∧
        (∀ B : NCABP F (n * n) n, B.evalPoly = ncPerm F n → 2 ^ n ≤ B.totalSize))) ∧
    -- (2) IQS arbitrary-characteristic Wong-sequence dichotomy & singular-pivot augmentation
    (∀ (F : Type) [Field F] {m n : Nat}, 1 ≤ n →
      ∀ (A : PNP.IQSArbitraryCharNonCommRankCore.MatrixSpace F m n)
        {A₀ : Matrix (Fin n) (Fin n) F},
      PNP.IQSArbitraryCharNonCommRankCore.InMatrixSpan A A₀ →
      (PNP.IQSArbitraryCharNonCommRankCore.IsCShrunk A
          (PNP.IQSArbitraryCharNonCommRankCore.wongSeq A A₀ n) (n - A₀.rank) ∧
        ∀ (d : Nat) (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F m d),
          (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval A B).rank ≤ d * A₀.rank) ∨
      (∃ (d : Nat) (_ : 1 ≤ d) (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F m d),
        d * A₀.rank + 1 ≤ (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval A B).rank)) ∧
    -- (3) Raz–Shpilka deterministic white-box PIT for `HomogNCABP` and `NCFormula`
    ((∀ (F : Type) [Field F] [DecidableEq F] {n d W : Nat}
        (A : PNP.NonCommutativeFormulaAndABP.HomogNCABP F n d W),
        PNP.RazShpilkaDeterministicNCPIT.razShpilkaZeroTest A = true ↔ A.evalFormal = 0) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
        (φ : PNP.NonCommutativeFormulaAndABP.NCFormula F n),
        PNP.RazShpilkaDeterministicNCPIT.ncFormulaZeroTest φ = true ↔ φ.evalFormal = 0)) ∧
    -- (4) Klivans–Spielman deterministic black-box commutative sparse PIT
    (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R] {n d s : Nat} {pts : List R}
      {P : MvPolynomial (Fin n) R},
      PNP.KS01IsolatingWeightCore.IsSparse P s →
      PNP.KS01IsolatingWeightCore.IsTotalDegLe P d →
      pts.Nodup →
      PNP.KS01SparseHittingSetCore.ks01GeomUniDegBound n d s < pts.length →
      (PNP.KS01DeterministicSparsePITTheorem.ks01BlackBoxPIT n d s pts
          (fun a => MvPolynomial.eval a P) = true ↔ P = 0)) ∧
    -- (5) Algebraic Natural Proofs barrier and win-win dichotomy
    ((∀ (F : Type) [CommSemiring F] {n d : Nat}
        {C : PNP.AlgebraicNaturalProofs.PolyClass F n}
        {D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d},
        PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d C D_class →
        IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class)) ∧
      (∀ (F : Type) [CommSemiring F] {n d : Nat}
        (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
        (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) := by
  refine ⟨⟨fun R _ n =>
      ⟨PNP.NonCommABPNisan91Atlas.ncToMvPoly_ncPerm_eq_permanentFamily R n,
       PNP.NonCommABPNisan91Atlas.ncToMvPoly_ncDet_eq_matrix_det R n⟩,
    fun F _ n =>
      let h := PNP.NonCommABPNisan91Atlas.noncomm_abp_nisan91_atlas.2.2.1 F n
      ⟨h.2.1, h.2.2.1⟩⟩,
    fun _ _ _ _ hn A _ hspan =>
      PNP.IQSArbitraryCharNonCommRankCore.iqs_wong_sequence_dichotomy hn A hspan,
    ⟨fun _ _ _ _ _ _ A => PNP.RazShpilkaDeterministicNCPIT.raz_shpilka_ncabp_zero_iff A,
     fun _ _ _ _ φ => PNP.RazShpilkaDeterministicNCPIT.ncFormulaZeroTest_iff_evalFormal_eq_zero φ⟩,
    fun _ _ _ _ _ _ _ _ _ hs hd hnd hlen =>
      PNP.KS01DeterministicSparsePITTheorem.ks01_blackbox_sparse_pit_iff hs hd hnd hlen,
    ⟨fun _ _ _ _ _ _ H => PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier H,
     fun _ _ _ _ C D =>
       PNP.AlgebraicNaturalProofs.alg_natural_proof_iff_no_universal_hitting_set C D⟩⟩

/-! ## Section 5: Master Unconditional Atlas & Isolated Grand-Barrier Capstone -/

/-- **Unconditional Master Atlas (`noncomm_sos_and_regular_pit_atlas`):**
Conjoins Pillars I–IV completely unconditionally (zero arithmetic consistency assumptions), uniting
`HWY '10/'11` non-commutative structure/SoS lower bounds, `ZMod 2` collapse refutation, `AJMR '19`
sparse black-box and `±`-regular white-box `NC-PIT`, Amitsur–Levitzki `S_4` small-matrix traps,
and the five live algebraic complexity and barrier anchors. -/
theorem noncomm_sos_and_regular_pit_atlas :
    -- Pillar I: HWY '10/'11 homogenization, balanced decomposition & non-associative separation
    ((∀ (F : Type) [CommSemiring F] {n d : Nat} (hn : 0 < n) (hd : 1 ≤ d) (C : NCCircuit F n),
        (C.homogenize hn d hd).toNCCircuit.evalOut = homogPart d C.evalOut ∧
        (C.homogenize hn d hd).size = (d + 2) + C.size * (d + 1) * (2 * d + 1)) ∧
      (∀ (F : Type) [CommSemiring F] {n d : Nat}, 2 ≤ d → ∀ (C : HomogNCCircuit F n d),
        ∃ L : List (WrapTerm F n d),
          L.length ≤ C.size * (d + 1) ∧
          (∀ T ∈ L, IsBalancedWrapTerm T) ∧
          (L.map WrapTerm.eval).sum = C.toNCCircuit.evalOut) ∧
      (∀ (F : Type) [Field F] (m : Nat),
        (∀ C : NACircuit F 3, C.evalOut = naSepPoly F m → 2 ^ m ≤ C.size) ∧
        ∃ C : NCCircuit F 3,
          C.evalOut = naToNC (naSepPoly F m) ∧ C.size = 2 * m + 8 ∧ C.evalOut ≠ 0) ∧
      (∀ (F : Type) [Semiring F] {n : Nat} (f : NCPoly F n),
        naToNC (ncToNALeft f) = f)) ∧
    -- Pillar II: HWY '11 Sum-of-Squares ↔ ncPerm bridge & ZMod 2 collapse
    ((∀ (R : Type) [CommRing R],
        HasSoSIdentity R 2 2 ∧ HasSoSIdentity R 4 4 ∧ ∀ N : Nat, HasSoSIdentity R N (N * N)) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ {N m : Nat},
        HasSignedSoSIdentity F N m → N ≤ m) ∧
      ((∀ n : Nat, HasSoSIdentity (ZMod 2) n 1) ∧
        (∀ {n : Nat}, 2 ≤ n → HasSoSIdentity (ZMod 2) n 1 ∧ ¬ (n ≤ 1)) ∧
        ((∀ x y : Fin 2 → ZMod 2,
            (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2) ∧
         (∀ x y : Fin 3 → ZMod 2,
            (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2) ∧
         (∀ x y : Fin 4 → ZMod 2,
            (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2))) ∧
      (∀ (F : Type) [CommSemiring F] (k : Nat),
        ncSubstOpt (permToSquareMap k) (ncPerm F (4 * k)) = ncSquare F 2 (2 * k)) ∧
      (∀ (F : Type) [Field F] [CharZero F] {k g : Nat}, 1 ≤ k →
        (∀ m : Nat, HasSignedSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m) →
        (∀ C : NCCircuit F 2, C.evalOut = ncSquare F 2 (2 * k) →
          g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)) ∧
        (∀ C : NCCircuit F ((4 * k) * (4 * k)), C.evalOut = ncPerm F (4 * k) →
          g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)))) ∧
    -- Pillar III: AJMR '19 sparse black-box & ±-regular white-box NC-PIT + Amitsur–Levitzki trap
    ((∀ (R : Type) [CommRing R] [Nontrivial R],
        stdPoly R 4 ≠ 0 ∧
        (∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) R, ncEvalMatrix A (stdPoly R 4) = 0) ∧
        ∃ B : Fin 4 → Matrix (Fin 3) (Fin 3) R, ncEvalMatrix B (stdPoly R 4) ≠ 0) ∧
      (∀ (F : Type) [Field F] {n D t : Nat} {f : NCPoly F n},
        IsNCSparse f t → IsNCDegLe f D →
        (f = 0 ↔
          ∀ p (hp : p ∈ (Finset.range (ajmrSparsePrimeBound n D t + 1)).filter Nat.Prime),
            ncEvalMatrix (modHashAutomatonMats F n D p (Finset.mem_filter.mp hp).2.pos) f = 0)) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n Δ w : Nat}
        (C : PlusMinusRegularCircuit F n Δ w),
        (ajmrRegularPIT C = true ↔ C.eval = 0) ∧
        ajmrTotalOpCount C Δ (le_refl Δ) ≤ 6 * w ^ 2 * n + Δ * (4 * w ^ 3 + 6 * w ^ 4)) ∧
      (∀ (F : Type) [Field F] (Δ : Nat),
        (repeatedSquareCircuit F Δ).eval.coeff.support.card = 2 ^ (2 ^ Δ) ∧
        ∀ B : NCABP F 2 (2 ^ Δ), B.evalPoly = (repeatedSquareCircuit F Δ).eval →
          2 ^ Δ + 1 ≤ B.totalSize) ∧
      (ajmrRegularPIT (repeatedSquareCircuit (ZMod 2) 3) = false ∧
        ajmrRegularPIT commutatorWitnessZMod2 = false ∧
        ajmrRegularPIT zeroIdentityWitnessZMod2 = true)) ∧
    -- Pillar IV: Nisan '91, IQS, Raz–Shpilka, Klivans–Spielman, and Algebraic Natural Proofs
    (((∀ (R : Type) [CommRing R] (n : Nat),
          ncToMvPoly (ncPerm R n) =
            (PNP.IdealProofSystem.permanentFamily R).evalHom MvPolynomial.C n MvPolynomial.X ∧
          ncToMvPoly (ncDet R n) = (PNP.NonCommABPNisan91Atlas.genericVarMatrix R n).det) ∧
        (∀ (F : Type) [Field F] (n : Nat),
          (∀ B : NCABP F (n * n) n, B.evalPoly = ncDet F n → 2 ^ n ≤ B.totalSize) ∧
          (∀ B : NCABP F (n * n) n, B.evalPoly = ncPerm F n → 2 ^ n ≤ B.totalSize))) ∧
      (∀ (F : Type) [Field F] {m n : Nat}, 1 ≤ n →
        ∀ (A : PNP.IQSArbitraryCharNonCommRankCore.MatrixSpace F m n)
          {A₀ : Matrix (Fin n) (Fin n) F},
        PNP.IQSArbitraryCharNonCommRankCore.InMatrixSpan A A₀ →
        (PNP.IQSArbitraryCharNonCommRankCore.IsCShrunk A
            (PNP.IQSArbitraryCharNonCommRankCore.wongSeq A A₀ n) (n - A₀.rank) ∧
          ∀ (d : Nat) (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F m d),
            (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval A B).rank ≤ d * A₀.rank) ∨
        (∃ (d : Nat) (_ : 1 ≤ d) (B : PNP.DerksenMakamMatrixSemiInvariantsCore.MatrixTuple F m d),
          d * A₀.rank + 1 ≤ (PNP.DerksenMakamMatrixSemiInvariantsCore.kronPencilEval A B).rank)) ∧
      ((∀ (F : Type) [Field F] [DecidableEq F] {n d W : Nat}
          (A : PNP.NonCommutativeFormulaAndABP.HomogNCABP F n d W),
          PNP.RazShpilkaDeterministicNCPIT.razShpilkaZeroTest A = true ↔ A.evalFormal = 0) ∧
        (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
          (φ : PNP.NonCommutativeFormulaAndABP.NCFormula F n),
          PNP.RazShpilkaDeterministicNCPIT.ncFormulaZeroTest φ = true ↔ φ.evalFormal = 0)) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R] {n d s : Nat} {pts : List R}
        {P : MvPolynomial (Fin n) R},
        PNP.KS01IsolatingWeightCore.IsSparse P s →
        PNP.KS01IsolatingWeightCore.IsTotalDegLe P d →
        pts.Nodup →
        PNP.KS01SparseHittingSetCore.ks01GeomUniDegBound n d s < pts.length →
        (PNP.KS01DeterministicSparsePITTheorem.ks01BlackBoxPIT n d s pts
            (fun a => MvPolynomial.eval a P) = true ↔ P = 0)) ∧
      ((∀ (F : Type) [CommSemiring F] {n d : Nat}
          {C : PNP.AlgebraicNaturalProofs.PolyClass F n}
          {D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d},
          PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d C D_class →
          IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class)) ∧
        (∀ (F : Type) [CommSemiring F] {n d : Nat}
          (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
          Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
            ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class))) :=
  ⟨hwy_structure_and_nonassoc_pillar,
   hwy_sos_and_char2_pillar,
   ajmr_nc_pit_and_amitsur_levitzki_pillar,
   noncomm_hierarchy_and_pit_landscape_bridge⟩

/-- **Isolated Grand-Barrier Capstone (`noncomm_sos_regular_pit_and_grand_barrier_capstone`):**
The sole theorem in this four-module development carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
non-commutative sum-of-squares and regular `NC-PIT` atlas (`noncomm_sos_and_regular_pit_atlas`)
with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization, natural
proofs, algebrization, and PA-independence). -/
theorem noncomm_sos_regular_pit_and_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Unconditional non-commutative SoS & regular NC-PIT atlas (summary core)
    ((∀ (F : Type) [Field F] [CharZero F] {k g : Nat}, 1 ≤ k →
        (∀ m : Nat, HasSignedSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m) →
        ∀ C : NCCircuit F ((4 * k) * (4 * k)), C.evalOut = ncPerm F (4 * k) →
          g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n Δ w : Nat}
        (C : PlusMinusRegularCircuit F n Δ w),
        ajmrRegularPIT C = true ↔ C.eval = 0) ∧
      (∀ (F : Type) [Field F] {n D t : Nat} {f : NCPoly F n},
        IsNCSparse f t → IsNCDegLe f D →
        (f = 0 ↔
          ∀ p (hp : p ∈ (Finset.range (ajmrSparsePrimeBound n D t + 1)).filter Nat.Prime),
            ncEvalMatrix (modHashAutomatonMats F n D p (Finset.mem_filter.mp hp).2.pos) f = 0))) ∧
    -- (B) Four-barrier and escape-route synthesis (relativization, natural proofs, algebrization, PA)
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨⟨fun _ _ _ _ _ hk hsos => ((hwy11_sos_superlinear_implies_exp_ncPerm_lb hk).1 hsos).2,
    fun _ _ _ _ _ _ C => ajmrRegularPIT_iff_eval_eq_zero C,
    fun _ _ _ _ _ _ hs hd => ajmr_sparse_nc_pit_deterministic_hitting_set hs hd⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩

end PNP.NonCommSoSAndRegularPITAtlas

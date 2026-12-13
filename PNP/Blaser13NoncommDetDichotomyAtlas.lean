/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Blaser13NoncommAlgebraWedderburnCore
import PNP.Blaser13CayleyDetHardnessTheorem
import PNP.Blaser13TensorLiftBerkowitzUBTheorem
import PNP.BerkowitzNC2DeterminantCore
import PNP.ChienSinclairPIAlgebraDetLBCore
import PNP.NonCommPIAlgebraParseTreeAndRITAtlas
import PNP.ValiantPermanentAssembly
import PNP.CH89EnumerativeCountingAndSharpPCore
import PNP.CH90LucasBinomialAndModPCore
import PNP.HeytingFPBinaryBridge
import PNP.PolyTimeTransducerBridge
import PNP.GrandBarrierSynthesis

/-!
# Bläser Noncommutative Determinant Complexity Dichotomy Atlas (`TR12-142` / `ICALP '13` / `Inf. Comput. '15`)

This synthesis atlas unifies Markus Bläser's complete noncommutative determinant dichotomy
(*Noncommutativity Makes Determinants Hard*, *ECCC* `TR12-142`, *ICALP '13* LNCS 7965:156–167,
`doi:10.1007/978-3-642-39206-1_15`, *Inf. Comput.* 243:133–144, 2015,
`doi:10.1016/j.ic.2014.12.010`) with zero direct `Mathlib.*` imports:

1. **Clocked `Type 0` `BMPolyTimeFn` Packets & Complexity Bridges (`Section 1`):**
   - Defines explicit clocked `BinaryMachine` polynomial-time word builders
     `blaserAdjacencyPacketW`, `tensorLiftSchedulePacketW`, `blaserCheckedInstanceW`, and
     `blaserClockedScheduleTagW` certified directly in `BMPolyTimeFn` and `CorePolyTimeFn`, linking
     them to syntactic formula validity (`isValidFormulaW`), `#SAT` (`sharpSAT_inSharpP`), modular
     and parity classes (`Mod_p P`, `⊕P`), and `SecondOrderBoundedArith.InBM_P` / `ClockedInBM_P`.
2. **Inline Wedderburn–Malcev Structure, Hensel/Newton Splitting, & Explicit Nilpotency Witnesses
   (`Section 2`, `[Blaser13-0BB, E2, E3]`):**
   - Bundles characteristic-free `blaser_lemma3` / `blaser_lemma3_explicit`, Hensel idempotent
     lifting `3e^2 - 2e^3`, Newton `commutative_wedderburn_malcev_splitting`, and concrete
     separation witnesses (`UT_3`, `UT_4`, `M_2`, exterior `Λ_6(ℚ)`).
3. **Unconditional Noncommutative Determinant Dichotomy Atlas (`Section 3`,
   `[Blaser13-0BB, E1..E5]`):**
   - Unites `Theorem 4(1)` characteristic-free `#P` / `Mod_p P` / `⊕P` (`ZMod 2`) hardness via
     paired opposite-literal ordering and `balanceThreeCNF` (`2 ∣ m`), `Theorem 4(2)` polynomial-time
     `C^{⊗(t+1)}` tensor-lifting into `BerkowitzNC2Determinant.berkowitzDetCirc`, `Theorem 5`
     variable-algebra hardness under `nilpotencyIndex (commIdeal A) > 3m/2`, `Theorem 7` `n^{O(r)}`
     subexponential upper bounds via complete ideals, Valiant permanent completeness, Chien–Sinclair
     PI-algebra lower bounds, and `noncomm_pi_algebra_parse_tree_and_rit_atlas`.
4. **Isolated `Peano`-Consistent Grand-Barrier Capstone (`Section 4`):**
   - Sole declaration carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
     the unconditional Bläser dichotomy with `four_barrier_and_escape_route_synthesis` and
     `noncomm_pi_parse_tree_rit_and_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.Blaser13NoncommDetDichotomyAtlas

open scoped BigOperators
open PNP.FiniteSearch
open PNP.IdealProofSystem (InVP)
open PNP.ValiantPermanentSelfReduce (ThreeCNF satCount3 permMat)
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.BerkowitzNC2Determinant
open PNP.ChienSinclairPIAlgebraDetLBCore
open PNP.NonCommPIAlgebraParseTreeAndRITAtlas
open PNP.ValiantPermanentAssembly
open PNP.Blaser13NoncommAlgebraWedderburnCore
open PNP.Blaser13CayleyDetHardnessTheorem
open PNP.Blaser13TensorLiftBerkowitzUBTheorem

/-! ## Section 1: Clocked `Type 0` `BMPolyTimeFn` Builders & Reduction Bridges -/

section ClockedReductions

/-- Word-level packet pairing an encoded `3-CNF`/formula instance with a balanced dimension word. -/
def blaserAdjacencyPacketW (phiW dimW : Word) : Word :=
  pairWord phiW dimW

/-- Word-level packet pairing a split matrix encoding with a nilpotency/tensor-rank budget word. -/
def tensorLiftSchedulePacketW (matW rankW : Word) : Word :=
  pairWord matW rankW

/-- Clocked routing transducer selecting either a hardness adjacency packet (`isValidFormulaW`) or
a tensor-lifting schedule packet. -/
def blaserCheckedInstanceW (u : Word) : Word :=
  if PNP.CH89EnumerativeCountingAndSharpPCore.isValidFormulaW (fstWord u) then
    blaserAdjacencyPacketW (fstWord u) (sndWord u)
  else
    tensorLiftSchedulePacketW (fstWord u) (sndWord u)

/-- Paired schedule descriptor combining adjacency and tensor-lifting packets in one `Word`. -/
def blaserClockedScheduleTagW (u : Word) : Word :=
  pairWord (blaserAdjacencyPacketW (fstWord u) (sndWord u))
    (tensorLiftSchedulePacketW (fstWord u) (sndWord u))

/-- Exact roundtrip projection law for `blaserAdjacencyPacketW`. -/
theorem blaserAdjacencyPacketW_roundtrip (phiW dimW : Word) :
    fstWord (blaserAdjacencyPacketW phiW dimW) = phiW ∧
      sndWord (blaserAdjacencyPacketW phiW dimW) = dimW ∧
      isPairWord (blaserAdjacencyPacketW phiW dimW) = true :=
  ⟨fstWord_pairWord phiW dimW, sndWord_pairWord phiW dimW, isPairWord_pairWord phiW dimW⟩

/-- Exact roundtrip projection law for `tensorLiftSchedulePacketW`. -/
theorem tensorLiftSchedulePacketW_roundtrip (matW rankW : Word) :
    fstWord (tensorLiftSchedulePacketW matW rankW) = matW ∧
      sndWord (tensorLiftSchedulePacketW matW rankW) = rankW ∧
      isPairWord (tensorLiftSchedulePacketW matW rankW) = true :=
  ⟨fstWord_pairWord matW rankW, sndWord_pairWord matW rankW, isPairWord_pairWord matW rankW⟩

/-- `blaserAdjacencyPacketW` is computable by a polynomial-time clocked `BinaryMachine` transducer. -/
theorem bm_blaserAdjacencyPacketW :
    BMPolyTimeFn (fun u => blaserAdjacencyPacketW (fstWord u) (sndWord u)) :=
  (bmPolyTimeFn_pair bmPolyTimeFn_fst bmPolyTimeFn_snd).of_eq fun _ => rfl

/-- `tensorLiftSchedulePacketW` is computable by a polynomial-time clocked `BinaryMachine` transducer. -/
theorem bm_tensorLiftSchedulePacketW :
    BMPolyTimeFn (fun u => tensorLiftSchedulePacketW (fstWord u) (sndWord u)) :=
  (bmPolyTimeFn_pair bmPolyTimeFn_fst bmPolyTimeFn_snd).of_eq fun _ => rfl

/-- `blaserCheckedInstanceW` is computable by a polynomial-time clocked `BinaryMachine` transducer. -/
theorem bm_blaserCheckedInstanceW : BMPolyTimeFn blaserCheckedInstanceW := by
  have hval :
      BMPolyTimeFn (fun u => [PNP.CH89EnumerativeCountingAndSharpPCore.isValidFormulaW (fstWord u)]) :=
    bmPolyTimeFn_comp
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mp PNP.CH89EnumerativeCountingAndSharpPCore.core_isValidFormulaW)
      bmPolyTimeFn_fst
  exact (bmPolyTimeFn_iteBool hval bm_blaserAdjacencyPacketW bm_tensorLiftSchedulePacketW).of_eq fun _ => rfl

/-- `blaserClockedScheduleTagW` is computable in `BMPolyTimeFn` and `CorePolyTimeFn`. -/
theorem bm_blaserClockedScheduleTagW :
    BMPolyTimeFn blaserClockedScheduleTagW ∧ CorePolyTimeFn blaserClockedScheduleTagW := by
  have hbm : BMPolyTimeFn blaserClockedScheduleTagW :=
    (bmPolyTimeFn_pair bm_blaserAdjacencyPacketW bm_tensorLiftSchedulePacketW).of_eq fun _ => rfl
  exact ⟨hbm, (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hbm⟩

/-- **Clocked Reduction & Counting Bridge (`blaser13_clocked_reduction_bridge`):**
Certifies all clocked `Type 0` `BMPolyTimeFn` packet builders alongside exact formula validity,
`#SAT ∈ #P`, modular `Mod_p P` / `⊕P` counting equivalences, and bidirectional `BinaryMachine`
polynomial-time transducer bridges. -/
theorem blaser13_clocked_reduction_bridge :
    (BMPolyTimeFn (fun u => blaserAdjacencyPacketW (fstWord u) (sndWord u)) ∧
      BMPolyTimeFn (fun u => tensorLiftSchedulePacketW (fstWord u) (sndWord u)) ∧
      BMPolyTimeFn blaserCheckedInstanceW ∧
      BMPolyTimeFn blaserClockedScheduleTagW ∧
      CorePolyTimeFn blaserClockedScheduleTagW) ∧
    ((∀ phiW dimW : Word,
        fstWord (blaserAdjacencyPacketW phiW dimW) = phiW ∧
        sndWord (blaserAdjacencyPacketW phiW dimW) = dimW) ∧
      (∀ matW rankW : Word,
        fstWord (tensorLiftSchedulePacketW matW rankW) = matW ∧
        sndWord (tensorLiftSchedulePacketW matW rankW) = rankW)) ∧
    ((∀ xs : Word,
        PNP.CH89EnumerativeCountingAndSharpPCore.isValidFormulaW xs = true ↔
          (PNP.SATCertificate.decodeFormula xs).isSome) ∧
      (∀ xs : Word,
        PNP.SATCertificate.satWord xs =
          decide (0 < PNP.CH89EnumerativeCountingAndSharpPCore.sharpSAT xs)) ∧
      PNP.CH89EnumerativeCountingAndSharpPCore.InSharpP
        PNP.CH89EnumerativeCountingAndSharpPCore.sharpSAT) ∧
    ((∀ (f : Word → Word), CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
      (∀ (L : Word → Bool),
        PNP.SecondOrderBoundedArith.InBM_P L ↔ PNP.ClockedAlternationCore.InBM_P L) ∧
      (∀ (L : Word → Bool),
        PNP.SecondOrderBoundedArith.InBM_P L ↔ CorePolyTimeFn (fun x => [L x])) ∧
      (∀ {R S : SearchProblem}, BMPolyReduces R S → PolyReduces R S) ∧
      (∀ (L : Word → Bool),
        PNP.CH90LucasBinomialAndModPCore.InParityP L ↔
          ∃ f : Word → Nat, PNP.CH90LucasBinomialAndModPCore.InSharpP f ∧
            ∀ x : Word, L x = true ↔ f x % 2 = 1)) :=
  ⟨⟨bm_blaserAdjacencyPacketW, bm_tensorLiftSchedulePacketW, bm_blaserCheckedInstanceW,
      bm_blaserClockedScheduleTagW.1, bm_blaserClockedScheduleTagW.2⟩,
   ⟨fun phiW dimW => ⟨fstWord_pairWord phiW dimW, sndWord_pairWord phiW dimW⟩,
      fun matW rankW => ⟨fstWord_pairWord matW rankW, sndWord_pairWord matW rankW⟩⟩,
   ⟨PNP.CH89EnumerativeCountingAndSharpPCore.isValidFormulaW_iff,
      PNP.CH89EnumerativeCountingAndSharpPCore.satWord_eq_decide_sharpSAT_pos,
      PNP.CH89EnumerativeCountingAndSharpPCore.sharpSAT_inSharpP⟩,
   ⟨corePolyTimeFn_iff_bmPolyTimeFn,
      PNP.PolyTimeTransducerBridge.inBM_P_iff_clockedInBM_P,
      PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton,
      fun h => bmPolyReduces_implies_polyReduces h,
      PNP.CH90LucasBinomialAndModPCore.inParityP_iff_odd⟩⟩

end ClockedReductions

/-! ## Section 2: Inline Wedderburn–Malcev Structure, Hensel/Newton Splitting, & Witnesses -/

section StructureAndWitnesses

/-- **Algebra Structure & Counterexample Theorem (`blaser13_algebra_structure_and_witness_theorem`):**
Unconditionally packages Bläser's inline Artin–Wedderburn commutator characterization (`Lemma 3`),
characteristic-free Hensel idempotent lifting (`3e^2 - 2e^3`), commutative Wedderburn–Malcev
splitting over every `[PerfectField k]`, and explicit structural separation witnesses:
- `UT_3(k)` (`nilpotencyIndex = 3`, `(commIdeal)^3 = ⊥`) vs. `UT_4(k)` (`(commIdeal)^3 ≠ ⊥`);
- `M_2(k)` (`commIdeal = ⊤`);
- Exterior algebra `Λ_6(ℚ)` (`w_k^2 = 0` yet `w_0 * w_1 * w_2 ≠ 0`, `(3 : WithTop Nat) < nilpotencyIndex`). -/
theorem blaser13_algebra_structure_and_witness_theorem :
    -- (1) Inline Artin–Wedderburn `Lemma 3` (unit commutators with non-nilpotent `1 - [i, j]`):
    ((∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [Module.Finite k A],
        (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) ↔
          ∃ i j : Aˣ,
            ∀ m : Nat, (1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)) ^ m ≠ 0) ∧
      (∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [Module.Finite k A],
        (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) ↔
          ∃ i j : Aˣ,
            ¬ IsNilpotent (1 - (i : A) * (j : A) * ((i⁻¹ : Aˣ) : A) * ((j⁻¹ : Aˣ) : A)))) ∧
    -- (2) Characteristic-free Hensel lifting & `[PerfectField k]` Wedderburn–Malcev splitting:
    ((∀ {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] {r : Nat},
        I ^ r = ⊥ → ∀ x₀ : A, x₀ ^ 2 - x₀ ∈ I →
        ∃ e : A, e ^ 2 = e ∧ e - x₀ ∈ I ∧
          (∀ z : A, z * x₀ = 0 → z * e = 0) ∧ (∀ z : A, x₀ * z = 0 → e * z = 0)) ∧
      (∀ (k A : Type*) [Field k] [PerfectField k] [Ring A] [Algebra k A] [Module.Finite k A],
        (∀ x y : A ⧸ Ring.jacobson A, x * y = y * x) →
        ∃ (B : Subalgebra k A) (r : Nat),
          (∀ x y : B, x * y = y * x) ∧
          (∀ a : A, ∃ b ∈ B, ∃ j ∈ Ring.jacobson A, a = b + j) ∧
          (∀ b ∈ B, b ∈ Ring.jacobson A → b = 0) ∧
          (Ring.jacobson A) ^ r = ⊥) ∧
      (∀ (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (B : Subalgebra k A),
        (∀ x y : B, x * y = y * x) →
        ∀ x y : ↥(B ⊔ Subalgebra.center k A), x * y = y * x)) ∧
    -- (3) Explicit `UT_3`, `UT_4`, `M_2`, and exterior `Λ_6(ℚ)` witnesses:
    ((∀ (k : Type*) [CommRing k] [Nontrivial k],
        (commIdeal (utAlgebra k 3)) ^ 3 = ⊥ ∧
        (commIdeal (utAlgebra k 3)) ^ 2 ≠ ⊥ ∧
        nilpotencyIndex (commIdeal (utAlgebra k 3)) = 3 ∧
        (commIdeal (utAlgebra k 4)) ^ 3 ≠ ⊥ ∧
        (3 : WithTop Nat) < nilpotencyIndex (commIdeal (utAlgebra k 4)) ∧
        commIdeal (Matrix (Fin 2) (Fin 2) k) = ⊤) ∧
      (Nontrivial (ExteriorAlg 6 ℚ) ∧
        (exteriorComm2 (n := 6) (k := ℚ) 0 1 ^ 2 = 0 ∧
          exteriorComm2 (n := 6) (k := ℚ) 2 3 ^ 2 = 0 ∧
          exteriorComm2 (n := 6) (k := ℚ) 4 5 ^ 2 = 0) ∧
        exteriorComm2 (n := 6) (k := ℚ) 0 1 *
          exteriorComm2 (n := 6) (k := ℚ) 2 3 *
          exteriorComm2 (n := 6) (k := ℚ) 4 5 ≠ 0 ∧
        (commIdeal (ExteriorAlg 6 ℚ)) ^ 3 ≠ ⊥ ∧
        (3 : WithTop Nat) < nilpotencyIndex (commIdeal (ExteriorAlg 6 ℚ)))) :=
  ⟨⟨fun k A _ _ _ _ => blaser_lemma3_explicit k A,
      fun k A _ _ _ _ => blaser_lemma3 k A⟩,
   ⟨fun I _ _ hr x₀ hx₀ => henselLiftIdempotent I hr x₀ hx₀,
      fun k A _ _ _ _ _ hcomm => commutative_wedderburn_malcev_splitting k A hcomm,
      fun _ _ _ _ _ B hB => subalgebra_sup_center_commutative B hB⟩,
   ⟨fun k _ _ => ⟨ut3_commIdeal_cube_eq_bot k, ut3_commIdeal_sq_ne_bot k,
        ut3_nilpotencyIndex_eq_three k, (ut4_commIdeal_cube_ne_bot k).1,
        (ut4_commIdeal_cube_ne_bot k).2, (mat2_commIdeal_eq_top k).1⟩,
      exterior6_commIdeal_witness⟩⟩

end StructureAndWitnesses

/-! ## Section 3: Unconditional Noncommutative Determinant Dichotomy Atlas (`[Blaser13-0BB, E1..E5]`) -/

section DichotomyAtlas

/-- **Unconditional Bläser Noncommutative Determinant Dichotomy Atlas
(`blaser13_noncomm_det_dichotomy_atlas`):**
Zero arithmetic-consistency assumptions. Unifies:
1. Balanced paired `3-CNF` construction (`2 ∣ m`, linear clause bound `≤ 4m + 2n`) and exact
   characteristic-free Cayley-determinant identity `blaser_threeCNF_cayleyDet` over every `[Ring A]`;
2. `Theorem 4(1)`: `#P` / `Mod_p P` / `⊕P` (`ZMod 2`) hardness over **every** field `[Field k]`
   (including imperfect and characteristic-`2` fields) whenever `A ⧸ Ring.jacobson A` is
   noncommutative, covering `#3SAT`, `Formula #SAT`, and Cook–Levin `tableauDAG` witness counts;
3. `Theorem 4(2)`: polynomial-time `r * (n + 1)^(2r)` evaluation via `C^{⊗(t+1)}` tensor-lifting
   into `BerkowitzNC2Determinant.berkowitzDetCirc` over every `[PerfectField k]` when
   `A ⧸ Ring.jacobson A` is commutative;
4. `Theorem 5` & `Theorem 7`: variable-algebra `#SAT` hardness whenever
   `(3 * m / 2 : WithTop Nat) < nilpotencyIndex (commIdeal A)` contrasted against `UT_3` (`= 3`),
   and `n^{O(r)}` subexponential upper bounds for every complete ideal `(B, J)` over every `[Field k]`;
5. Direct cross-corpus bridges to `ValiantPermanentAssembly`, `BerkowitzNC2Determinant`,
   `ChienSinclairPIAlgebraDetLBCore`, and `NonCommPIAlgebraParseTreeAndRITAtlas`. -/
theorem blaser13_noncomm_det_dichotomy_atlas :
    -- (1) Balanced paired 3-CNF + exact Cayley-determinant identity over every associative ring:
    ((∀ {n : Nat} (Φ : ThreeCNF n),
        satCount3 (balanceThreeCNF Φ) = satCount3 Φ ∧
        2 ∣ (balanceThreeCNF Φ).length ∧
        (balanceThreeCNF Φ).length ≤ 4 * Φ.length + 2 * n ∧
        (litPairsList (balanceThreeCNF Φ)).length = 3 * (balanceThreeCNF Φ).length / 2) ∧
      (∀ (A : Type*) [Ring A] {n : Nat} (Φ : ThreeCNF n)
          (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A),
        (∀ μ, IsEqCoreMatrix (cs μ)) →
        cayleyDet (blaserMatrix Φ cs) =
          ((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length) * (satCount3 Φ : ℤ)) •
            ((List.finRange (3 * (balanceThreeCNF Φ).length / 2)).map fun μ =>
              cayleyDet (cs μ)).prod)) ∧
    -- (2) Theorem 4(1): characteristic-free hardness (#P, Mod_p P, ZMod 2 ParityP):
    ((∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [Module.Finite k A],
        (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) →
        ∃ (C_unit : Matrix (Fin 3) (Fin 3) A) (c : A),
          (∀ m : Nat, c ^ m ≠ 0) ∧
          (∀ {n : Nat} (Φ : ThreeCNF n),
            let P := 3 * (balanceThreeCNF Φ).length / 2
            cayleyDet (blaserMatrix Φ fun _ => C_unit) =
              ((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length + P) * (satCount3 Φ : ℤ)) • (c ^ P) ∧
            (cayleyDet (blaserMatrix Φ fun _ => C_unit) = 0 ↔ (satCount3 Φ : k) = 0)) ∧
          (∀ {n : Nat} (f : Formula n),
            let Φ := PNP.ValiantPermanentSelfReduce.formulaTo3CNF f
            let P := 3 * (balanceThreeCNF Φ).length / 2
            cayleyDet (blaserMatrix Φ fun _ => C_unit) =
              ((-1 : ℤ) ^ (PNP.ValiantPermanentSelfReduce.formula3CNFVars f +
                (balanceThreeCNF Φ).length + P) *
                (((PNP.IdealProofSystem.allAssignments n).filter fun a => f.eval a).length : ℤ)) •
                (c ^ P)) ∧
          (∀ (p : BinaryMachine.Program) (x : PNP.SATCertificate.Word) (m T : Nat),
            let dag := PNP.SATCertificate.tableauDAG p x m T
            let Φ := PNP.ValiantPermanentSelfReduce.dagTo3CNF m dag.1 dag.2
            let P := 3 * (balanceThreeCNF Φ).length / 2
            cayleyDet (blaserMatrix Φ fun _ => C_unit) =
              ((-1 : ℤ) ^ (m + dag.1.length + 1 + (balanceThreeCNF Φ).length + P) *
                (((PNP.IdealProofSystem.allAssignments m).filter fun a =>
                  decide (BinaryMachine.evaluate p
                    (x ++ PNP.ValiantPermanentSelfReduce.assignToWord a) T = some true)).length :
                  ℤ)) • (c ^ P))) ∧
      (∀ (k A : Type*) [Field k] (p : Nat) [CharP k p] [Ring A] [Algebra k A] [Module.Finite k A],
        (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) →
        ∃ C_unit : Matrix (Fin 3) (Fin 3) A, ∀ {n : Nat} (Φ : ThreeCNF n),
          cayleyDet (blaserMatrix Φ fun _ => C_unit) ≠ 0 ↔ satCount3 Φ % p ≠ 0) ∧
      (∀ (A : Type*) [Ring A] [Algebra (ZMod 2) A] [Module.Finite (ZMod 2) A],
        (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) →
        ∃ C_unit : Matrix (Fin 3) (Fin 3) A, ∀ {n : Nat} (Φ : ThreeCNF n),
          cayleyDet (blaserMatrix Φ fun _ => C_unit) ≠ 0 ↔ Odd (satCount3 Φ))) ∧
    -- (3) Theorem 4(2): polynomial-time C^{⊗(t+1)} tensor-lifting -> Berkowitz NC² over PerfectField:
    (∀ (k A : Type) [Field k] [PerfectField k] [Ring A] [Algebra k A] [Module.Finite k A],
      (∀ x y : A ⧸ Ring.jacobson A, x * y = y * x) →
      ∃ (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) (r : Nat),
        r ≤ Module.finrank k A ∧
        Module.Finite k (CommSubalgebraCarrier B hB) ∧
        Module.finrank k (CommSubalgebraCarrier B hB) ≤ Module.finrank k A ∧
        (∀ t : Nat,
          Module.Finite k (TensorPow k (CommSubalgebraCarrier B hB) t) ∧
          Module.finrank k (TensorPow k (CommSubalgebraCarrier B hB) t) =
            (Module.finrank k (CommSubalgebraCarrier B hB)) ^ (t + 1)) ∧
        (∀ (n : Nat) (M : Matrix (Fin n) (Fin n) A),
          ∃ (M_B : Matrix (Fin n) (Fin n) (CommSubalgebraCarrier B hB))
            (M_J : Matrix (Fin n) (Fin n) A),
            M = M_B.map (CommSubalgebraCarrier.toAlgHom B hB) + M_J ∧
            (∀ i j : Fin n, M_J i j ∈ Ring.jacobson A) ∧
            (∀ t : Fin r,
              (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier B hB) t.val) n).size ≤
                18 * (n + 2) ^ 5 ∧
              (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier B hB) t.val) n).depth ≤
                10 * (Nat.log2 (n + 2) + 1) ^ 2) ∧
            (∑ t : Fin r,
              (Finset.univ : Finset (StrictMonoRowTuple n t.val)).card *
                (Finset.univ : Finset (InjectiveColTuple n t.val)).card) ≤
              r * (n + 1) ^ (2 * r) ∧
            cayleyDet M =
              ∑ t : Fin r, ∑ rows : StrictMonoRowTuple n t.val,
                ∑ cols : InjectiveColTuple n t.val,
                  evalGap k (CommSubalgebraCarrier B hB) A (CommSubalgebraCarrier.toAlgHom B hB)
                    t.val (fun a => M_J (rows.1 a) (cols.1 a))
                    ((berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier B hB) t.val) n).evalHom
                      (RingHom.id _)
                      (PNP.AlgebraicNaturalProofsCore.flatMat
                        (liftedMat k (CommSubalgebraCarrier B hB) rows.1 cols.1 M_B))))) ∧
    -- (4) Theorem 5 & Theorem 7: variable-algebra dichotomy + UT_3 vs UT_4 / Lambda_6 threshold:
    ((∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [Nontrivial A]
          {n : Nat} (Φ : ThreeCNF n),
        ((3 * (balanceThreeCNF Φ).length / 2 : Nat) : WithTop Nat) < nilpotencyIndex (commIdeal A) →
        ∃ (cs : Fin (3 * (balanceThreeCNF Φ).length / 2) → Matrix (Fin 3) (Fin 3) A) (W : A),
          (∀ μ, IsEqCoreMatrix (cs μ)) ∧ W ≠ 0 ∧
          cayleyDet (blaserMatrix Φ cs) =
            ((-1 : ℤ) ^ (n + (balanceThreeCNF Φ).length) * (satCount3 Φ : ℤ)) • W ∧
          (cayleyDet (blaserMatrix Φ cs) = 0 ↔ (satCount3 Φ : k) = 0)) ∧
      (∀ (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
          (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x)
          (J : Ideal A) [J.IsTwoSided] {r : Nat},
        J ^ r = ⊥ → IsCompleteNoncommIdeal B J →
        let C : Subalgebra k A := B ⊔ Subalgebra.center k A
        let hC : ∀ x y : C, x * y = y * x := subalgebra_sup_center_commutative B hB
        Module.Finite k (CommSubalgebraCarrier C hC) ∧
        Module.finrank k (CommSubalgebraCarrier C hC) ≤ Module.finrank k A ∧
        (∀ t : Nat,
          Module.Finite k (TensorPow k (CommSubalgebraCarrier C hC) t) ∧
          Module.finrank k (TensorPow k (CommSubalgebraCarrier C hC) t) =
            (Module.finrank k (CommSubalgebraCarrier C hC)) ^ (t + 1)) ∧
        ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) A),
          ∃ (M_C : Matrix (Fin n) (Fin n) (CommSubalgebraCarrier C hC))
            (M_J : Matrix (Fin n) (Fin n) A),
            M = M_C.map (CommSubalgebraCarrier.toAlgHom C hC) + M_J ∧
            (∀ i j : Fin n, M_J i j ∈ J) ∧
            (∀ t : Fin r,
              (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier C hC) t.val) n).size ≤
                18 * (n + 2) ^ 5 ∧
              (berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier C hC) t.val) n).depth ≤
                10 * (Nat.log2 (n + 2) + 1) ^ 2) ∧
            (∑ t : Fin r,
              (Finset.univ : Finset (StrictMonoRowTuple n t.val)).card *
                (Finset.univ : Finset (InjectiveColTuple n t.val)).card) ≤
              r * (n + 1) ^ (2 * r) ∧
            cayleyDet M =
              ∑ t : Fin r, ∑ rows : StrictMonoRowTuple n t.val,
                ∑ cols : InjectiveColTuple n t.val,
                  evalGap k (CommSubalgebraCarrier C hC) A (CommSubalgebraCarrier.toAlgHom C hC)
                    t.val (fun a => M_J (rows.1 a) (cols.1 a))
                    ((berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier C hC) t.val) n).evalHom
                      (RingHom.id _)
                      (PNP.AlgebraicNaturalProofsCore.flatMat
                        (liftedMat k (CommSubalgebraCarrier C hC) rows.1 cols.1 M_C))))) ∧
    -- (5) Cross-corpus Valiant permanent, Berkowitz NC², Chien–Sinclair, and Parse-Tree/RIT bridges:
    ((∀ {n : Nat} (Φ : ThreeCNF n),
        permMat (valiantDim n Φ.length) (valiantMatrix Φ) =
          4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)) ∧
      (∀ {n : Nat} (f : Formula n),
        permMat (valiantDim (PNP.ValiantPermanentSelfReduce.formula3CNFVars f)
            (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length)
          (valiantMatrix (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)) =
          4 ^ (3 * (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length) *
            (((PNP.IdealProofSystem.allAssignments n).filter fun a => f.eval a).length : ℤ)) ∧
      (∀ (p : BinaryMachine.Program) (x : PNP.SATCertificate.Word) (m T : Nat),
        let dag := PNP.SATCertificate.tableauDAG p x m T
        let Φ := PNP.ValiantPermanentSelfReduce.dagTo3CNF m dag.1 dag.2
        permMat (valiantDim _ Φ.length) (valiantMatrix Φ) =
          4 ^ (3 * Φ.length) *
            (((PNP.IdealProofSystem.allAssignments m).filter fun a =>
              decide (BinaryMachine.evaluate p
                (x ++ PNP.ValiantPermanentSelfReduce.assignToWord a) T = some true)).length : ℤ)) ∧
      ((∀ (R : Type) [CommRing R],
          InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
          InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) ∧
        InBoolNC2 (fun n => n * n) detF2Bool) ∧
      (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
        ∀ {n : Nat}, 1 ≤ n →
          ∀ {f : PNP.Nisan91NonCommABPCore.NCPoly F (n * n)},
            PNP.ChienSinclairPIAlgebraDetLBCore.ModPIEquiv
              (groupAlgFAlgFamily F (Equiv.Perm (Fin 3))) f
              (PNP.Nisan91ExpDetPermLowerBoundTheorem.ncDet F n) →
            ∀ B : PNP.Nisan91NonCommABPCore.NCABP F (n * n) n,
              B.evalPoly = f → 2 ^ n ≤ B.totalSize) ∧
      (∀ (F : Type) [Field F] {k n : Nat}, 2 ≤ k → 1 ≤ n →
        (∀ {f : PNP.Nisan91NonCommABPCore.NCPoly F (n * n)},
          PNP.ChienSinclairPIAlgebraDetLBCore.ModMatPIEquiv F k f
            (PNP.Nisan91ExpDetPermLowerBoundTheorem.ncDet F n) →
          ∀ B : PNP.Nisan91NonCommABPCore.NCABP F (n * n) n,
            B.evalPoly = f → 2 ^ n ≤ B.totalSize))) :=
  ⟨⟨fun Φ => ⟨(balanceThreeCNF_satCount Φ).2, two_dvd_balanceThreeCNF_length Φ,
        balanceThreeCNF_length_le Φ, (litPairsList_spec Φ).1⟩,
      fun _ _ _ Φ cs hC => blaser_threeCNF_cayleyDet Φ cs hC⟩,
   ⟨fun k A _ _ _ _ hnc => blaser_theorem4_part1_hardness k A hnc,
      fun k A _ p _ _ _ _ hnc => blaser_theorem4_part1_modp k A p hnc,
      fun A _ _ _ hnc => blaser_theorem4_part1_parityp A hnc⟩,
   fun k A _ _ _ _ _ hcomm => blaser_theorem4_part2_polytime k A hcomm,
   ⟨fun k A _ _ _ _ _ Φ hnilp => blaser_theorem5_variable_alg k A Φ hnilp,
      fun k A _ _ _ _ B hB J _ _ hr hcomp =>
        blaser_theorem7_subexp_upper_bound k A B hB J hr hcomp⟩,
   ⟨fun Φ => valiant_threeCNF_perm_eq Φ,
      fun f => valiant_formula_perm_eq f,
      fun p x m T => valiant_tableauDAG_perm_eq p x m T,
      ⟨det_in_log2_depth_vp, detF2_in_NC2⟩,
      fun _ _ h3 _ hn _ heq B hB => s3_groupAlg_chienSinclair_det_lb h3 hn heq B hB,
      fun F _ _ _ hk hn => (noncomm_pi_algebra_parse_tree_and_rit_atlas.1.2.1 F hk hn).1⟩⟩

end DichotomyAtlas

/-! ## Section 4: Isolated `Peano`-Consistent Grand-Barrier Capstone -/

section PeanoCapstone

/-- **Isolated `Peano`-Consistent Bläser & Grand-Barrier Capstone
(`blaser13_noncomm_det_dichotomy_capstone`):**
The sole theorem across the four-module Bläser development carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
dichotomy (`blaser13_noncomm_det_dichotomy_atlas`), structure/counterexamples
(`blaser13_algebra_structure_and_witness_theorem`), and clocked `Type 0` builders
(`blaser13_clocked_reduction_bridge`) directly with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.NonCommPIAlgebraParseTreeAndRITAtlas.noncomm_pi_parse_tree_rit_and_grand_barrier_capstone`. -/
theorem blaser13_noncomm_det_dichotomy_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Unconditional Bläser Theorem 4(1)/4(2)/5/7 + clocked Type-0 + Valiant/Berkowitz/S_3/UT_3:
    ((BMPolyTimeFn blaserCheckedInstanceW ∧ BMPolyTimeFn blaserClockedScheduleTagW) ∧
      (∀ (A : Type*) [Ring A] [Algebra (ZMod 2) A] [Module.Finite (ZMod 2) A],
        (∃ x y : A ⧸ Ring.jacobson A, x * y ≠ y * x) →
        ∃ C_unit : Matrix (Fin 3) (Fin 3) A, ∀ {n : Nat} (Φ : ThreeCNF n),
          cayleyDet (blaserMatrix Φ fun _ => C_unit) ≠ 0 ↔ Odd (satCount3 Φ)) ∧
      (∀ (k A : Type) [Field k] [PerfectField k] [Ring A] [Algebra k A] [Module.Finite k A],
        (∀ x y : A ⧸ Ring.jacobson A, x * y = y * x) →
        ∃ (B : Subalgebra k A) (hB : ∀ x y : B, x * y = y * x) (r : Nat),
          r ≤ Module.finrank k A ∧
          ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) A),
            ∃ (M_B : Matrix (Fin n) (Fin n) (CommSubalgebraCarrier B hB))
              (M_J : Matrix (Fin n) (Fin n) A),
              M = M_B.map (CommSubalgebraCarrier.toAlgHom B hB) + M_J ∧
              (∀ i j : Fin n, M_J i j ∈ Ring.jacobson A) ∧
              cayleyDet M =
                ∑ t : Fin r, ∑ rows : StrictMonoRowTuple n t.val,
                  ∑ cols : InjectiveColTuple n t.val,
                    evalGap k (CommSubalgebraCarrier B hB) A (CommSubalgebraCarrier.toAlgHom B hB)
                      t.val (fun a => M_J (rows.1 a) (cols.1 a))
                      ((berkowitzDetCirc (TensorPow k (CommSubalgebraCarrier B hB) t.val) n).evalHom
                        (RingHom.id _)
                        (PNP.AlgebraicNaturalProofsCore.flatMat
                          (liftedMat k (CommSubalgebraCarrier B hB) rows.1 cols.1 M_B)))) ∧
      (∀ (k : Type*) [CommRing k] [Nontrivial k],
        nilpotencyIndex (commIdeal (utAlgebra k 3)) = 3 ∧
        (3 : WithTop Nat) < nilpotencyIndex (commIdeal (utAlgebra k 4)) ∧
        (3 : WithTop Nat) < nilpotencyIndex (commIdeal (ExteriorAlg 6 ℚ)))) ∧
    -- (B) Grand-Barrier Synthesis (relativization, natural proofs, indirect diag, Williams) + RIT:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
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
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (F : Type) [Field F] {n d : Nat} (φ : PNP.NonCommDivisionCircuitsCore.NCDivFormula F n),
        d ≤ (φ.size + 2) ^ (Nat.log2 (φ.size + 2) + 1) →
        (berkowitzDetCirc F ((PNP.HigmanLinearizationAndMatrixInvUB.higmanDim φ + 1) * d)).depth ≤
          10 * ((Nat.log2 (φ.size + 2) + 2) * (Nat.log2 (φ.size + 2) + 2) + 2) ^ 2)) := by
  refine ⟨⟨⟨bm_blaserCheckedInstanceW, bm_blaserClockedScheduleTagW.1⟩,
      fun A _ _ _ hnc => blaser_theorem4_part1_parityp A hnc,
      fun k A _ _ _ _ _ hcomm => ?_,
      fun k _ _ => ⟨ut3_nilpotencyIndex_eq_three k, (ut4_commIdeal_cube_ne_bot k).2,
        exterior6_commIdeal_witness.2.2.2.2⟩⟩,
    ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
      noncomm_pi_parse_tree_rit_and_grand_barrier_capstone.1.2.2⟩⟩
  obtain ⟨B, hB, r, hr, _, _, _, hM⟩ := blaser_theorem4_part2_polytime k A hcomm
  refine ⟨B, hB, r, hr, fun n M => ?_⟩
  obtain ⟨M_B, M_J, hsum, hJ, _, _, hdet⟩ := hM n M
  exact ⟨M_B, M_J, hsum, hJ, hdet⟩

end PeanoCapstone

end PNP.Blaser13NoncommDetDichotomyAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HardMatrixIdentitiesIPSAndLA
import PNP.IdealProofSystemAndValiant
import PNP.MultilinearCircuitVsFormulaAtlas
import PNP.FregeTreeAndLogDepthEquiv
import PNP.AC0FregeTseitinSeparations

/-!
# Grand Matrix & Linear-Algebraic Proof Complexity Atlas

Unifies the four core pillars of linear-algebraic and matrix proof complexity mechanized across
`LinearAlgebraProofSystemCore`, `BerkowitzNC2DeterminantCore`, `HardMatrixIdentitiesIPS`,
`HardMatrixIdentitiesF2IPS`, `HardMatrixIdentitiesERCore`, `HardMatrixIdentitiesER`, and
`HardMatrixIdentitiesIPSAndLA`, connecting them directly to `IdealProofSystemAndValiant`,
`MultilinearCircuitVsFormulaAtlas`, `FregeTreeAndLogDepthEquiv`, and `AC0FregeTseitinSeparations`.

## References & Constructive Credits
- **Soltys & Cook (*APAL* 130(1–3):277–323, 2004):** Linear algebra proof systems `LA` and `LAP`,
  the hard matrix identities `HM1` (`AB = I → BA = I`), `HM2` (`det(AB) = det(A) · det(B)`),
  `HM3` (Cayley–Hamilton `χ_A(A) = 0`), and `HM4` (`A · adj(A) = det(A) · I = adj(A) · A`), and
  their polynomial-size mutual reductions inside `LA` / `LAP`.
- **Samuelson (1942) & Berkowitz (1984):** Division-free `O(log² n)`-depth Toeplitz factorization
  of the characteristic polynomial, determinant (`DET ∈ VNC² ⊆ VP`, `DET_{𝔽₂} ∈ NC²`), and
  adjugate over arbitrary commutative rings.
- **Hrubeš & Tzameret (*SICOMP* 44(5):1324–1358, 2015) & Tzameret & Cook (*JACM* 68(2), 2021):**
  Polynomial-size `O(log² n)`-depth algebraic (`IPS_R`) and Extended Frege (`EF`) refutations of
  hard matrix identities (`AB = I → BA = I`, Cayley–Hamilton, and rectangular
  `A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}`), contrasted with unconditional exponential `DAGRes` and
  `AC⁰`-Frege lower bounds on rectangular `A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` via `PHP_n^{n+1}`
  embedding.
- **Constructive library attribution:** Builds directly on Mathlib's `Matrix`, `Matrix.det`,
  `Matrix.adjugate`, and `Matrix.aeval_self_charpoly` library, and complements `cslib`'s `ZMod`
  linear algebra.

## Open Frontier
While `AB = I → BA = I` admits constructive polynomial-size proofs in `LAP`, `O(log² n)`-depth
`IPS_R`, `ER`, and `EF` (all mechanized here), whether `AB = I → BA = I` admits polynomial-size
proofs in unrestricted propositional **Frege** (equivalently `NC¹`-Frege by the Bonet–Buss /
Spira balancing simulation formalized in `FregeTreeAndLogDepthEquiv`) remains a central open
problem in proof complexity (`MatrixInverseFregeOpenFrontier` and
`matInv_frege_compiles_to_nc1_frege`).
-/

namespace PNP.MatrixProofComplexityAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word RawLit
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause liftFormula
open PNP.ExtendedAndSubstitutionFrege
open PNP.BussFregePHP hiding BForm
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.AC02FregeWRPBarrier
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.TreeCPCommunicationCore
open PNP.AlgebraicNaturalProofsCore
open PNP.IdealProofSystem
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.LinearAlgebraProofSystem
open PNP.BerkowitzNC2Determinant
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS
open PNP.HardMatrixIdentitiesERCore
open PNP.HardMatrixIdentitiesER
open PNP.HardMatrixIdentitiesIPSAndLA

/-! ## Section 1: Four Core Matrix Proof-Complexity Pillars -/

/-- **Pillar I — Soltys–Cook (*APAL* 2004) `LA`/`LAP` Soundness, Mutual Reductions, &
Berkowitz-`LAP` Proofs (`soltysCook_la_lap_pillar`):**
Packages:
1. Unconditional `[CommRing R]` soundness of `LAOnlyProof`, `LAPProof`, and `BerkowitzLAPProof`,
2. Division-free mutual reductions inside `LA`/`LAP` (`HM2 + HM4 → HM1` in constant size `≤ 350`,
   `HM3 ↔ HM4`, and `HM3 → HM1`), and
3. Constructive polynomial-size `BerkowitzLAPProof` derivations of all four hard matrix identities
   (`HM3`, `HM4`, `HM2`, `HM1`) for every matrix pair `(A, B)`. -/
theorem soltysCook_la_lap_pillar :
    (∀ (R : Type) [CommRing R] {S : LASequent}, LAOnlyProof S → ∀ ρ : LAEnv R, S.holds ρ) ∧
    (∀ (R : Type) [CommRing R] {S : LASequent}, LAPProof S → ∀ ρ : LAEnv R, S.holds ρ) ∧
    (∀ (R : Type) [CommRing R] {S : LASequent}, BerkowitzLAPProof S →
      ∀ ρ : LAEnv R, S.holds ρ) ∧
    ((∀ (A B adjA : MatTerm) (dA dB : ScalarTerm) (n : IdxTerm),
        ∃ π : LAOnlyProof ⟨sqHyps A n ++ sqHyps B n ++ sqHyps adjA n ++
            [.meq (.mmul A B) (.mid n), .seq (.smul dA dB) (.sconst 1),
             .meq (.mmul adjA A) (.msmul dA (.mid n))],
            [.meq (.mmul B A) (.mid n)]⟩,
          π.proofSize ≤ 350) ∧
      (∀ (A : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat),
        Nonempty (LAPProof ⟨sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)],
          [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]⟩) ∧
        Nonempty (LAPProof ⟨sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)],
          [.meq (.mmul (adjFromCoeffs A c d) A) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]⟩) ∧
        Nonempty (LAPProof ⟨sqHyps A n ++
          [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))],
          [.meq (charPolyEval A c (d + 1)) (.mzero n n)]⟩)) ∧
      (∀ (A B : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat),
        Nonempty (LAPProof ⟨sqHyps A n ++ sqHyps B n ++
          [.seq (c 0) (.sconst 1), .meq (charPolyEval A c (d + 1)) (.mzero n n),
           .meq (.mmul A B) (.mid n)],
          [.meq (.mmul B A) (.mid n)]⟩))) ∧
    (∀ (A B : MatTerm) (n : Nat),
      (∃ πL : BerkowitzLAPProof ⟨sqHyps A (.iconst n),
          [.meq (.mmul A (berkAdjMatTerm A n))
            (.msmul (berkDetScalarTerm A n) (.mid (.iconst n)))]⟩,
        πL.proofSize ≤ 700 * (n + 2) ^ 2) ∧
      (∃ πR : BerkowitzLAPProof ⟨sqHyps A (.iconst n),
          [.meq (.mmul (berkAdjMatTerm A n) A)
            (.msmul (berkDetScalarTerm A n) (.mid (.iconst n)))]⟩,
        πR.proofSize ≤ 1000 * (n + 2) ^ 2) ∧
      (∃ πM : BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n),
          [.seq (berkDetScalarTerm (.mmul A B) n)
            (.smul (berkDetScalarTerm A n) (berkDetScalarTerm B n))]⟩,
        πM.proofSize ≤ 1) ∧
      (∃ πI : BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n) ++
          [.meq (.mmul A B) (.mid (.iconst n))],
          [.meq (.mmul B A) (.mid (.iconst n))]⟩,
        πI.proofSize ≤ 4100 * (n + 2) ^ 3)) := by
  refine ⟨fun R _ _ π ρ => laProof_sound π ρ,
    fun R _ _ π ρ => lapProof_sound π ρ,
    fun R _ _ π ρ => berkLAPProof_sound π ρ,
    la_hm_identities_mutual_reductions,
    fun A B n => ?_⟩
  have hlap := lap_proves_cayley_hamilton_and_ab_ba A B
  exact ⟨(hlap.2.2.1 n).1, (hlap.2.2.1 n).2, hlap.2.2.2.1 n, hlap.2.2.2.2 n⟩

/-- **`DET ∈ VNC² ⊆ VP` vs. `DET ∉ MultilinearFormula_poly`
(`det_in_vnc2_not_in_multilinear_formula_poly`):**
Unites Samuelson–Berkowitz's division-free `O(log² n)`-depth determinant circuit (`InVNC2 F`) with
Raz's (2004/2009) unconditional `n^{Ω(log n)}` syntactic multilinear formula lower bound over every
field `F`. -/
theorem det_in_vnc2_not_in_multilinear_formula_poly (F : Type) [Field F] :
    InVNC2 F (detFamily F) ∧
    InVP F (detFamily F) ∧
    ¬ InMultilinearFormulaPoly F (detFamily F) :=
  ⟨(det_in_log2_depth_vp F).1, (det_in_log2_depth_vp F).2,
   detFamily_not_inMultilinearFormulaPoly F⟩

/-- **Pillar II — Samuelson–Berkowitz Division-Free `O(log² n)`-Depth Determinant, Charpoly, &
Adjugate Circuits (`berkowitz_vnc2_and_raz_separation_pillar`):**
Packages:
1. Berkowitz's exact Toeplitz product identity over every `[CommRing R]`,
2. Explicit division-free `O(log² n)`-depth algebraic circuits for characteristic polynomial
   coefficients (`berkowitzCharPolyCirc`), determinant (`berkowitzDetCirc`), and adjugate
   (`berkowitzAdjCirc`),
3. Algebraic inclusion `DET ∈ VNC² ⊆ VP` over every `[CommRing R]`, Boolean `DET_{𝔽₂} ∈ NC²`, and
4. Separation `DET ∈ VNC² \ MultilinearFormula_poly` over every `[Field F]`. -/
theorem berkowitz_vnc2_and_raz_separation_pillar :
    (∀ (R : Type) [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R),
      charpolyCoeffsVec A = berkowitzChainProd A ∧
      charpolyCoeffsVec A =
        ((List.finRange n).map (berkowitzPaddedToeplitz A)).prod * berkUnitVec R n) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (k : Fin (n + 1)),
      (berkowitzCharPolyCirc R n k).size ≤ 17 * (n + 2) ^ 5 ∧
      (berkowitzCharPolyCirc R n k).depth ≤ 9 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      (berkowitzCharPolyCirc R n k).formalDegree ≤ 8 * (n + 2) ^ 2) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (i j : Fin n),
      (berkowitzAdjCirc R n i j).size ≤ 29 * (n + 2) ^ 5 ∧
      (berkowitzAdjCirc R n i j).depth ≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      (berkowitzAdjCirc R n i j).formalDegree ≤ 10 * (n + 2) ^ 2 ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (n * n) → S),
        (berkowitzAdjCirc R n i j).evalHom ι x =
          (Matrix.of fun r c : Fin n => x (flatMatIdx r c)).adjugate i j) ∧
    (∀ (R : Type) [CommRing R], InVNC2 R (detFamily R) ∧ InVP R (detFamily R)) ∧
    InBoolNC2 (fun n => n * n) detF2Bool ∧
    (∀ (F : Type) [Field F],
      InVNC2 F (detFamily F) ∧ InVP F (detFamily F) ∧
      ¬ InMultilinearFormulaPoly F (detFamily F)) :=
  ⟨fun _ _ _ A => berkowitz_charpoly_eq_prod_toeplitz A,
   fun R _ n k =>
     let h := berkowitzCharPolyCirc_computes_charpoly R n k
     ⟨h.1, h.2.1, h.2.2.1⟩,
   fun R _ n i j => berkowitzAdjCirc_computes_adj R n i j,
   fun R _ => det_in_log2_depth_vp R,
   detF2_in_NC2,
   fun F _ => det_in_vnc2_not_in_multilinear_formula_poly F⟩

/-- **Pillar III — Hrubeš–Tzameret (*SICOMP* 2015) & Tzameret–Cook (*JACM* 2021) Polynomial-Size
`IPS_R`, `IPS_{𝔽₂}`, `ER`, & `EF` Refutations (`hrubesTzameret_ips_and_ef_upper_bounds_pillar`):**
Packages all algebraic and propositional short refutations of hard matrix identities:
1. Over every `[CommRing R]`, `O(log² n)`-depth polynomial-size `IPS_R` refutations of
   `AB = I ∧ BA ≠ I`, Cayley–Hamilton, and rectangular `A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}`,
2. Over `𝔽₂ = ZMod 2`, `O(log² n)`-depth polynomial-size `IPS_{𝔽₂}` refutations of both CNF
   families (`matInvF2CNF` and `rectMatInvF2CNF`), and
3. Constructive `O(n^4)` Extended Resolution (`ERProof`) and polynomial-size Extended Frege
   (`EFProof`) refutations of both `rectMatInvF2CNF` and `matInvF2CNF`. -/
theorem hrubesTzameret_ips_and_ef_upper_bounds_pillar :
    (∀ (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n),
      ∃ π : IPSProof R (matInvPolyAxioms R n i₀ j₀),
        π.size ≤ 73 * (n + 2) ^ 5 ∧
        π.cert.depth ≤ 22 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
        π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n),
      (cayleyHamiltonBadEntryCirc R n i₀ j₀).size ≤ 28 * (n + 2) ^ 5 ∧
      (cayleyHamiltonBadEntryCirc R n i₀ j₀).depth ≤ 15 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      ∃ π : IPSProof R (cayleyHamiltonPolyAxioms R n i₀ j₀),
        π.size ≤ 6 ∧ π.cert.depth ≤ 1 ∧ π.formalDegree ≤ 1) ∧
    (∀ (R : Type) [CommRing R] (n : Nat),
      ∃ π : IPSProof R (rectMatInvPolyAxioms R n),
        π.size ≤ 20 * (n + 3) ^ 5 ∧
        π.cert.depth ≤ 14 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
        π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
    (∀ (n : Nat) (i₀ j₀ : Fin n),
      ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)),
        π.size ≤ 90 * (n + 2) ^ 5 ∧
        π.cert.depth ≤ 25 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
        π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
    (∀ n : Nat,
      ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)),
        π.size ≤ 36 * (n + 3) ^ 5 ∧
        π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
        π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
    (∃ C : Nat, ∀ n : Nat,
      ∃ π : ERProof (rectMatInvF2CNF n), π.size ≤ C * (n + 2) ^ 4) ∧
    (∃ C k : Nat, ∀ n : Nat,
      ∃ π : EFProof (rectMatInvF2CNF n),
        π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k) ∧
    (∃ C : Nat, ∀ (n : Nat) (i₀ j₀ : Fin n),
      ∃ π : ERProof (matInvF2CNF n i₀ j₀), π.size ≤ C * (n + 2) ^ 4) ∧
    (∃ C k : Nat, ∀ (n : Nat) (i₀ j₀ : Fin n),
      ∃ π : EFProof (matInvF2CNF n i₀ j₀),
        π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k) :=
  ⟨fun R _ n i₀ j₀ => ips_refutes_hard_matrix_identity_poly R n i₀ j₀,
   fun R _ n i₀ j₀ => ips_refutes_cayley_hamilton_poly R n i₀ j₀,
   fun R _ n => ips_refutes_rect_matrix_identity_poly R n,
   ips_refutes_matInvF2CNF_poly,
   ips_refutes_rectMatInvF2CNF_poly,
   er_refutes_rect_matrix_identity_poly,
   extendedFrege_refutes_rect_matrix_identity_poly,
   er_refutes_hard_matrix_identity_poly,
   extendedFrege_refutes_hard_matrix_identity_poly⟩

/-- **Pillar IV — Rectangular `A_{(n+1)×n} B_{n×(n+1)} = I_{n+1}` Exponential `AC⁰`-Frege /
`DAGRes` Lower Bounds & Proof-Hierarchy Integration (`rectMatrixInverse_exponential_separation_pillar`):**
Combines `rectMatrixInverse_embeds_php` (exponential `AC⁰`-Frege and `DAGRes` lower bounds vs.
polynomial `IPS_{𝔽₂}` and `EF` refutations on `rectMatInvF2CNF n`) with the broader library
hierarchy (`ips_hierarchy_synthesis` and `ac02Frege_strictly_p_dominates_ac0Frege`). -/
theorem rectMatrixInverse_exponential_separation_pillar :
    (∀ d : Nat,
      let E₀ := 5 ^ (d + 4)
      let E := 5 ^ (d + 5)
      let N₀ := (200 * E₀ ^ 2) ^ E
      ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (rectMatInvF2CNF n) d),
        4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
    (let E₀ := 5 ^ 6
     let E := 5 ^ 7
     let N₀ := (200 * E₀ ^ 2) ^ E
     ∀ (n : Nat), N₀ ≤ n → ∀ (π : DAGResProof (rectMatInvF2CNF n)),
       4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.size) ∧
    (∀ n : Nat,
      ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)),
        π.size ≤ 36 * (n + 3) ^ 5 ∧
        π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
        π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
    (∃ C k : Nat, ∀ n : Nat,
      ∃ π : EFProof (rectMatInvF2CNF n),
        π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      PSimulates (ipsCNFSystem R) IdealProofSystem.efSymbolSystem ∧
      PSimulates (ipsCNFSystem R) fregeSymbolSystem ∧
      PSimulates (ipsCNFSystem R) pkFregeSystem) ∧
    (∀ d : Nat,
      StrictPSimulates (ac02FregeSystem (max d 6)) (ac0FregeSystem d) ∧
      ¬ PSimulates (ac0PKFregeSystem d) (ac02FregeSystem 6)) :=
  ⟨rectMatrixInverse_embeds_php.1,
   rectMatrixInverse_embeds_php.2.1,
   rectMatrixInverse_embeds_php.2.2.1,
   rectMatrixInverse_embeds_php.2.2.2,
   ips_hierarchy_synthesis.1,
   ac02Frege_strictly_p_dominates_ac0Frege.2⟩

/-! ## Section 2: Open Frontier — Unrestricted `Frege` / `NC¹`-Frege for `AB = I → BA = I` -/

/-- **Open Frontier Statement (`MatrixInverseFregeOpenFrontier`):**
Whether the propositional matrix-inverse tautology `¬ (matInvF2CNF n i₀ j₀)` (`AB = I → BA = I`
over `𝔽₂`) admits polynomial-size unrestricted propositional Frege (`DAGFregeProof`) proofs.
No claim of resolution is made here; `matInv_frege_compiles_to_nc1_frege` shows that any positive
resolution automatically compiles to polynomial-size `O(log n)`-depth `NC¹`-Frege and tree-like
Frege proofs. -/
def MatrixInverseFregeOpenFrontier : Prop :=
  ∃ C k : Nat, ∀ (n : Nat) (i₀ j₀ : Fin n),
    ∃ π : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
      π.dagSize ≤ C * (n + 2) ^ k

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hlt : Nat.log2 b < Nat.log2 a
    · exfalso
      have h1 : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp (Nat.le_refl _)
      have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hlt
      omega
    · omega

private theorem log2_pow4_le (a : Nat) (ha : 1 ≤ a) :
    Nat.log2 (a ^ 4) ≤ 4 * Nat.log2 a + 4 := by
  have hlt0 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hlt4 : a ^ 4 < 2 ^ (4 * Nat.log2 a + 4) := by
    have hpow : (2 ^ (Nat.log2 a + 1)) ^ 4 = 2 ^ (4 * Nat.log2 a + 4) := by
      rw [← Nat.pow_mul]; congr 1; ring
    rw [← hpow]
    exact Nat.pow_lt_pow_left hlt0 (by decide)
  have hlt_s : a ^ 4 < 2 ^ (4 * Nat.log2 a + 4 + 1) :=
    Nat.lt_of_lt_of_le hlt4 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  exact Nat.lt_succ_iff.mp ((Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos ha))).mpr hlt_s)

/-- Logarithmic depth of the balanced `matInvF2CNF n i₀ j₀` formula:
`(BForm.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))).bDepth ≤ 8 * Nat.log2 (n + 2) + 23`. -/
theorem bDepth_matInvF2CNF_bal_le (n : Nat) (i₀ j₀ : Fin n) :
    (BForm.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))).bDepth ≤ 8 * Nat.log2 (n + 2) + 23 := by
  have ⟨hlen, hwid⟩ := matInvF2CNF_len_width n i₀ j₀
  have h1 := bDepth_cnfToBalBForm_le (matInvF2CNF n i₀ j₀) 4 hwid
  have hlen_le : (matInvF2CNF n i₀ j₀).length ≤ 10 * (n + 2) ^ 4 := by
    rw [hlen]
    have h1' : n * n + 1 ≤ (n + 2) * (n + 2) := by
      have hx : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
      omega
    have h2' : 8 * n + 2 ≤ 10 * (n + 2) := by omega
    have h3' : 1 ≤ n + 2 := by omega
    calc (n * n + 1) * (8 * n + 2)
        ≤ ((n + 2) * (n + 2)) * (10 * (n + 2)) := Nat.mul_le_mul h1' h2'
      _ = 10 * ((n + 2) ^ 3 * 1) := by ring
      _ ≤ 10 * ((n + 2) ^ 3 * (n + 2)) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ h3')
      _ = 10 * (n + 2) ^ 4 := by ring
  have hlog_mul : Nat.log2 (10 * (n + 2) ^ 4) ≤ 4 + Nat.log2 ((n + 2) ^ 4) := by
    have h16 : 10 * (n + 2) ^ 4 ≤ 16 * (n + 2) ^ 4 := Nat.mul_le_mul_right _ (by decide)
    have hpow : 16 * (n + 2) ^ 4 = (n + 2) ^ 4 * 2 ^ 4 := by ring
    have hm := log2_mono h16
    rw [hpow] at hm
    have hmul : Nat.log2 ((n + 2) ^ 4 * 2 ^ 4) ≤ Nat.log2 ((n + 2) ^ 4) + 4 := by
      have hpos : 0 < (n + 2) ^ 4 := Nat.pow_pos (by omega)
      have hlt : (n + 2) ^ 4 * 2 ^ 4 < 2 ^ (Nat.log2 ((n + 2) ^ 4) + 1 + 4) := by
        have hlt0 : (n + 2) ^ 4 < 2 ^ (Nat.log2 ((n + 2) ^ 4) + 1) := Nat.lt_log2_self
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt0 (by decide)
      exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by positivity)).mpr hlt)
    omega
  have hlog_pow : Nat.log2 ((n + 2) ^ 4) ≤ 4 * Nat.log2 (n + 2) + 4 :=
    log2_pow4_le (n + 2) (by omega)
  have hlog4 : Nat.log2 4 = 2 := by decide
  have hlog_len : Nat.log2 (matInvF2CNF n i₀ j₀).length ≤ 4 * Nat.log2 (n + 2) + 8 :=
    Nat.le_trans (log2_mono hlen_le) (by omega)
  dsimp only [BForm.bDepth]
  omega

/-- **`NC¹`-Frege Compilation of Any `Frege` Proof of `AB = I → BA = I`
(`matInv_frege_compiles_to_nc1_frege`):**
By Bonet–Buss / Spira formula balancing (`logDepthFrege_p_simulates_frege`), ANY unrestricted
`DAGFregeProof` refuting `matInvF2CNF n i₀ j₀` of size `S` constructively compiles into BOTH a
polynomial-size `O(log (S + n + 2))`-depth DAG Frege refutation AND a polynomial-size
`O(log (S + n + 2))`-depth tree-like Frege refutation. Thus solving
`MatrixInverseFregeOpenFrontier` in unrestricted Frege is polynomially equivalent to solving it in
`NC¹`-Frege (`O(log n)` depth). -/
theorem matInv_frege_compiles_to_nc1_frege (n : Nat) (i₀ j₀ : Fin n)
    (π : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀)))) :
    (∃ π' : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
      π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
      π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + n + 2) + 195) ∧
    (∃ τ' : TreeFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
      τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
      τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + n + 2) + 310) := by
  obtain ⟨_, _, ⟨π₀, hπsz, hπd⟩, ⟨τ₀, hτsz, hτd⟩⟩ := logDepthFrege_p_simulates_frege π
  have hmat := bDepth_matInvF2CNF_bal_le n i₀ j₀
  have hl1 : Nat.log2 (n + 2) ≤ Nat.log2 (π.dagSize + n + 2) := log2_mono (by omega)
  have hl2 : Nat.log2 (π.dagSize + 1) ≤ Nat.log2 (π.dagSize + n + 2) := log2_mono (by omega)
  have hl3 : Nat.log2 (π.dagSize + 2) ≤ Nat.log2 (π.dagSize + n + 2) := log2_mono (by omega)
  exact ⟨⟨π₀, hπsz, Nat.le_trans hπd (by omega)⟩, ⟨τ₀, hτsz, Nat.le_trans hτd (by omega)⟩⟩

/-! ## Section 3: Master Grand Atlas Theorem -/

/-- **Grand Matrix & Linear-Algebraic Proof Complexity Atlas
(`matrix_proof_complexity_grand_atlas`):**
Single flagship synthesis uniting all four pillars of Soltys–Cook (*APAL* 2004), Samuelson–Berkowitz
(1984), Hrubeš–Tzameret (*SICOMP* 2015), and Tzameret–Cook (*JACM* 2021) with Valiant's algebraic
complexity (`IdealProofSystemAndValiant`, `MultilinearCircuitVsFormulaAtlas`), bounded-depth Frege
separations (`AC0FregeTseitinSeparations`), and the `TreeFrege ≡_p DAGFrege ≡_p NC¹-Frege`
equivalence (`FregeTreeAndLogDepthEquiv`):
1. **Pillar I (`LA`/`LAP`):** Soundness of `LA`/`LAP`/`BerkowitzLAPProof` over every `[CommRing R]`,
   division-free Soltys–Cook mutual reductions (`HM2 + HM4 → HM1`, `HM3 ↔ HM4`, `HM3 → HM1`), and
   polynomial-size `BerkowitzLAPProof` derivations of Cayley–Hamilton, adjugate, determinant
   multiplicativity, and `AB = I → BA = I`.
2. **Pillar II (`Berkowitz` / `VNC²` / `NC²` / `Raz`):** Division-free `O(log² n)`-depth
   characteristic polynomial, determinant (`DET ∈ VNC² ⊆ VP`, `DET_{𝔽₂} ∈ NC²`), and adjugate
   circuits, combined with Raz's `DET ∉ MultilinearFormula_poly` separation.
3. **Pillar III (`IPS_R` / `IPS_{𝔽₂}` / `ER` / `EF` Upper Bounds):** `O(log² n)`-depth
   polynomial-size `IPS_R` refutations of `AB = I ∧ BA ≠ I`, Cayley–Hamilton, and rectangular
   `A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over every `[CommRing R]`, plus `O(log² n)`-depth
   `IPS_{𝔽₂}`, `O(n^4)` `ER`, and polynomial-size `EF` refutations over `𝔽₂`.
4. **Pillar IV (Exponential Lower Bounds & `Frege`/`NC¹`-Frege Frontier):** Unconditional
   exponential `AC⁰`-Frege (every constant depth `d`) and `DAGRes` lower bounds on rectangular
   `A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` via `PHP_n^{n+1}` embedding contrasted with polynomial-size
   `IPS_{𝔽₂}` and `EF` refutations, together with `IPS` hierarchy simulations, `AC⁰ ⊊_p AC⁰[2]`
   Frege, and `Frege → NC¹-Frege` compilation for `AB = I → BA = I`. -/
theorem matrix_proof_complexity_grand_atlas :
    -- Pillar I: Soltys–Cook LA / LAP soundness, mutual reductions, & Berkowitz-LAP proofs
    ((∀ (R : Type) [CommRing R] {S : LASequent}, LAOnlyProof S → ∀ ρ : LAEnv R, S.holds ρ) ∧
     (∀ (R : Type) [CommRing R] {S : LASequent}, LAPProof S → ∀ ρ : LAEnv R, S.holds ρ) ∧
     (∀ (R : Type) [CommRing R] {S : LASequent}, BerkowitzLAPProof S →
       ∀ ρ : LAEnv R, S.holds ρ) ∧
     (∀ (A B : MatTerm) (n : Nat),
       ∃ πI : BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n) ++
           [.meq (.mmul A B) (.mid (.iconst n))],
           [.meq (.mmul B A) (.mid (.iconst n))]⟩,
         πI.proofSize ≤ 4100 * (n + 2) ^ 3)) ∧
    -- Pillar II: Samuelson–Berkowitz O(log² n)-depth DET ∈ VNC² ⊆ VP, DET_{𝔽₂} ∈ NC², vs. Raz
    ((∀ (R : Type) [CommRing R], InVNC2 R (detFamily R) ∧ InVP R (detFamily R)) ∧
     InBoolNC2 (fun n => n * n) detF2Bool ∧
     (∀ (F : Type) [Field F],
       InVNC2 F (detFamily F) ∧ InVP F (detFamily F) ∧
       ¬ InMultilinearFormulaPoly F (detFamily F))) ∧
    -- Pillar III: Hrubeš–Tzameret poly-size O(log² n)-depth IPS_R, IPS_{𝔽₂}, ER, & EF refutations
    ((∀ (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n),
        ∃ π : IPSProof R (matInvPolyAxioms R n i₀ j₀),
          π.size ≤ 73 * (n + 2) ^ 5 ∧
          π.cert.depth ≤ 22 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
          π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
     (∀ (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n),
        (cayleyHamiltonBadEntryCirc R n i₀ j₀).size ≤ 28 * (n + 2) ^ 5 ∧
        (cayleyHamiltonBadEntryCirc R n i₀ j₀).depth ≤ 15 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
        ∃ π : IPSProof R (cayleyHamiltonPolyAxioms R n i₀ j₀),
          π.size ≤ 6 ∧ π.cert.depth ≤ 1 ∧ π.formalDegree ≤ 1) ∧
     (∀ (R : Type) [CommRing R] (n : Nat),
        ∃ π : IPSProof R (rectMatInvPolyAxioms R n),
          π.size ≤ 20 * (n + 3) ^ 5 ∧
          π.cert.depth ≤ 14 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
          π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
     (∀ (n : Nat) (i₀ j₀ : Fin n),
        ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)),
          π.size ≤ 90 * (n + 2) ^ 5 ∧
          π.cert.depth ≤ 25 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
          π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
     (∃ C k : Nat, ∀ (n : Nat) (i₀ j₀ : Fin n),
        ∃ π : EFProof (matInvF2CNF n i₀ j₀),
          π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k)) ∧
    -- Pillar IV: Exponential AC⁰-Frege & DAGRes LBs on rectangular A_{n+1,n} B_{n,n+1} = I_{n+1}
    -- vs. poly-size IPS_{𝔽₂} & EF, plus Frege → NC¹-Frege compilation for AB = I → BA = I
    ((∀ d : Nat,
        let E₀ := 5 ^ (d + 4)
        let E := 5 ^ (d + 5)
        let N₀ := (200 * E₀ ^ 2) ^ E
        ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (rectMatInvF2CNF n) d),
          4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
     (let E₀ := 5 ^ 6
      let E := 5 ^ 7
      let N₀ := (200 * E₀ ^ 2) ^ E
      ∀ (n : Nat), N₀ ≤ n → ∀ (π : DAGResProof (rectMatInvF2CNF n)),
        4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.size) ∧
     (∀ n : Nat,
        ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)),
          π.size ≤ 36 * (n + 3) ^ 5 ∧
          π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
          π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
     (∃ C k : Nat, ∀ n : Nat,
        ∃ π : EFProof (rectMatInvF2CNF n),
          π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k) ∧
     (∀ (n : Nat) (i₀ j₀ : Fin n)
        (π : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀)))),
        (∃ π' : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
          π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
          π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + n + 2) + 195) ∧
        (∃ τ' : TreeFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
          τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
          τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + n + 2) + 310))) :=
  ⟨⟨soltysCook_la_lap_pillar.1, soltysCook_la_lap_pillar.2.1, soltysCook_la_lap_pillar.2.2.1,
    fun A B n => (soltysCook_la_lap_pillar.2.2.2.2 A B n).2.2.2⟩,
   ⟨berkowitz_vnc2_and_raz_separation_pillar.2.2.2.1,
    berkowitz_vnc2_and_raz_separation_pillar.2.2.2.2.1,
    berkowitz_vnc2_and_raz_separation_pillar.2.2.2.2.2⟩,
   ⟨hrubesTzameret_ips_and_ef_upper_bounds_pillar.1,
    hrubesTzameret_ips_and_ef_upper_bounds_pillar.2.1,
    hrubesTzameret_ips_and_ef_upper_bounds_pillar.2.2.1,
    hrubesTzameret_ips_and_ef_upper_bounds_pillar.2.2.2.1,
    hrubesTzameret_ips_and_ef_upper_bounds_pillar.2.2.2.2.2.2.2.2⟩,
   ⟨rectMatrixInverse_exponential_separation_pillar.1,
    rectMatrixInverse_exponential_separation_pillar.2.1,
    rectMatrixInverse_exponential_separation_pillar.2.2.1,
    rectMatrixInverse_exponential_separation_pillar.2.2.2.1,
    matInv_frege_compiles_to_nc1_frege⟩⟩

end PNP.MatrixProofComplexityAtlas

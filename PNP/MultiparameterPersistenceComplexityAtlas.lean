/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiparameterInterleavingHardnessCore
import PNP.BjerkevikRectangleStabilitySharpnessCore
import PNP.MultigradedSyzygyAndSignedBarcodeCore
import PNP.BerkowitzNC2DeterminantCore
import PNP.Mulmuley87ArbitraryFieldRankNC2Core
import PNP.MaltsevLinearCSPLowerBounds
import PNP.AtseriasOchremiakCSPReductionCore
import PNP.GrandBarrierSynthesis

/-!
# Multiparameter persistence complexity atlas

This atlas assembles the three core modules on multiparameter persistence
(`PNP.MultiparameterInterleavingHardnessCore`, `PNP.BjerkevikRectangleStabilitySharpnessCore`,
`PNP.MultigradedSyzygyAndSignedBarcodeCore`) and relates them to the linear-algebra and
constraint-satisfaction anchors of the corpus.  It has no direct `Mathlib` imports.

## Pillars

1. **Pillar I — hardness** (`interleaving_hardness_pillar`): the reduction chain
   `3-SAT ≤ CI ≤ 1-Interleaving` of Bjerkevik–Botnan–Kerber (Found. Comput. Math. 20 (2020),
   `doi:10.1007/s10208-019-09442-y`; see also Bjerkevik–Botnan, SoCG 2018,
   `doi:10.4230/LIPIcs.SoCG.2018.13`), the `1`-versus-`3` gap of the interleaving distance
   (in the sense of Lesnick, Found. Comput. Math. 15 (2015), `doi:10.1007/s10208-015-9255-y`),
   and the resulting `< 3`-inapproximability.
2. **Pillar II — stability** (`stability_pillar`): the sharp constant `2n - 1` for
   rectangle-decomposable modules and the isometry for triangle-decomposable modules of Bjerkevik
   (Discrete Comput. Geom. 66 (2021), `doi:10.1007/s00454-021-00298-0`), and the unbounded ratio
   `d_B / d_I` for general interval-decomposable modules of Botnan–Lesnick (Algebr. Geom. Topol.
   18 (2018), `doi:10.2140/agt.2018.18.3133`).
3. **Pillar III — invariants** (`invariants_pillar`): continuous moduli and the absence of
   complete discrete invariants of Carlsson–Zomorodian (Discrete Comput. Geom. 42 (2009),
   `doi:10.1007/s00454-009-9176-0`), and the unique minimal signed rank barcodes of
   Botnan–Oppermann–Oudot (Found. Comput. Math. 25 (2025), `doi:10.1007/s10208-024-09672-9`).
4. **Pillar IV — bridge** (`exists_right_inverse_iff_rank`, `right_invertible_iff_mulmuley`,
   `ciSolvable_of_free`, `nc2_rank_vs_constrained_invertibility_bridge`): deciding whether a
   *given* matrix has a right inverse is a rank computation, carried out by the `NC²` circuits
   of `PNP.BerkowitzNC2Determinant` and `PNP.Mulmuley87ArbitraryFieldRankNC2`; deciding whether
   *some* pair of matrices with prescribed zero patterns is mutually inverse encodes 3-SAT.  The
   same contrast between easy unconstrained linear algebra and hard constrained problems is
   visible on the proof-complexity side in `PNP.MaltsevLinearCSPLowerBounds` (linear systems
   over `𝔽₂`, `𝔽₃` are easy to solve but hard to refute in resolution, Sherali–Adams,
   sum-of-squares, and polynomial calculus), with reductions between constraint languages governed
   by `PNP.AtseriasOchremiakCSPReductionCore.HasPPConstruct`.
5. **Atlas and capstone** (`multiparameter_persistence_complexity_atlas`,
   `multiparameter_persistence_and_grand_barrier_capstone`).

## Scope fences

* **No complexity class separation is claimed.**  "Hardness" always means an explicit,
  machine-checked, linear-size many-one reduction from 3-SAT; a polynomial-time machine model is
  not formalized in these modules.
* **Natural-proofs fence.**  The invariants studied here (ranks, rank invariants, signed barcodes,
  dimension functions) are efficiently computable, hence *constructive* in the sense of
  Razborov–Rudich.  Nothing in this development uses them as circuit lower-bound witnesses, and
  any such use would be subject to the natural-proofs barrier recorded in
  `PNP.GrandBarrierSynthesis`.
* **Consistency assumption.**  Pillars I–IV and the atlas are unconditional.  The consistency of
  Peano arithmetic is assumed only in the final capstone, and only because the four-barrier
  synthesis it quotes requires it.
* **Grids.**  All modules are indexed by integer grids with integer shifts; see the scope
  sections of the three core modules.
* **Numbering.**  Numbered references to the cited articles follow the authors' manuscripts.

## Related Lean developments

One-parameter persistence (algebraic stability, the isometry theorem, rank invariants) has been
formalized in `https://github.com/google-deepmind/formal-papers` (`PersistentHomology/*`),
`https://github.com/facebookresearch/atlas-lean` (`PersistenceConverseStability`,
`MultigradedBetti`), `https://github.com/TauCetiProject/TauCeti` (`Persistence/Module`), and
`https://github.com/quantum-atlas-ai/qatlib` (`PersistentNullity`).  The multiparameter results
assembled here are independent of, and complementary to, those developments.
-/

namespace PNP.MultiparameterPersistenceComplexityAtlas

open PNP.MultiparameterInterleavingHardnessCore
open PNP.BjerkevikRectangleStabilitySharpnessCore
open PNP.MultigradedSyzygyAndSignedBarcodeCore

/-! ## Section 1. Pillar I — hardness of the interleaving distance -/

/-- **Pillar I (Bjerkevik–Botnan–Kerber).**  Over every field `K`:
1. 3-SAT reduces to constrained invertibility;
2. 3-SAT reduces to deciding whether the interleaving distance of two staircase-decomposable
   two-parameter modules is at most `1`;
3. the interleaving distance of the two modules of a formula is `1` or `3` according to its
   satisfiability;
4. every approximation of the interleaving distance within a factor `c < 3` decides 3-SAT;
5. the reduction has linear size `5n + m + 2`. -/
theorem interleaving_hardness_pillar (K : Type) [Field K] :
    (∀ {n m : ℕ} (φ : CNF3 n m), φ.Satisfiable ↔ CISolvable K (satCI φ)) ∧
    (∀ {n m : ℕ} (φ : CNF3 n m), φ.Satisfiable ↔
      InterleavingDistanceLeOne (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ))) ∧
    (∀ {n m : ℕ} (φ : CNF3 n m),
      (φ.Satisfiable ∧
        IsInterleavingDistance (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ)) 1) ∨
      (¬ φ.Satisfiable ∧
        IsInterleavingDistance (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ)) 3)) ∧
    (∀ c : ℚ, c < 3 → ∀ approx : PersMod K (ℤ × ℤ) → PersMod K (ℤ × ℤ) → ℚ,
      (∀ M N d, IsInterleavingDistance M N d → (d : ℚ) ≤ approx M N ∧ approx M N ≤ c * d) →
      ∀ {n m : ℕ} (φ : CNF3 n m),
        approx (ciModuleM K (satCI φ)) (ciModuleN K (satCI φ)) < 3 ↔ φ.Satisfiable) ∧
    (∀ n m : ℕ, Fintype.card (SatRow n m ⊕ SatCol n) = 5 * n + m + 2) := by
  refine ⟨fun φ => satisfiable_iff_ciSolvable K φ,
    fun φ => satisfiable_iff_interleavingDistanceLeOne K φ, fun φ => ?_,
    fun c hc approx h => approx_oracle_decides_threeSAT K c hc approx h,
    fun n m => satCI_card⟩
  classical
  have h := sat_interleavingDistance K φ
  by_cases hs : φ.Satisfiable
  · exact Or.inl ⟨hs, by simpa only [hs, ↓reduceIte] using h⟩
  · exact Or.inr ⟨hs, by simpa only [hs, ↓reduceIte] using h⟩

/-! ## Section 2. Pillar II — stability constants `2n - 1`, `1`, and `∞` -/

/-- **Pillar II (Bjerkevik; Botnan–Lesnick).**  Over every field `K`:
1. `ε`-interleaved rectangle-decomposable `n`-parameter modules have a `(2n - 1) ε`-matching;
2. conversely a `δ`-matching induces a `δ`-interleaving;
3. Bjerkevik's Example 5.2 has `d_I = 2` and `d_B = 6 = 3 d_I` (grid units) in all three endpoint
   conventions, so the constant `2n - 1` is sharp for `n = 2`;
4. for triangle (open block) decomposable modules, `ε`-interleavings and `ε`-matchings exist
   simultaneously;
5. for general interval-decomposable two-parameter modules the ratio `d_B / d_I` is unbounded. -/
theorem stability_pillar (K : Type) [Field K] :
    (∀ n : ℕ, 1 ≤ n → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (ε : ℕ) (R : ι → Box n) (S : κ → Box n),
      IsInterleaved (cubeShift n ε) (boxSum K R) (boxSum K S) →
        ∃ m, IsBoxMatching ((2 * n - 1) * ε) R S m) ∧
    (∀ (n : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (δ : ℕ)
      (R : ι → Box n) (S : κ → Box n) (m : ι → Option κ),
      IsBoxMatching δ R S m → IsInterleaved (cubeShift n δ) (boxSum K R) (boxSum K S)) ∧
    (∀ mode : EndpointMode, IsBoxInterleavingDistance K (ex52I mode) (ex52J mode) 2 ∧
      IsBoxBottleneckDistance (ex52I mode) (ex52J mode) 6) ∧
    (∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (ε : ℕ)
      (R : ι → Tri) (S : κ → Tri),
      IsInterleaved (diagShift ε) (triSum K R) (triSum K S) ↔ ∃ m, IsTriMatching ε R S m) ∧
    (∀ C : ℕ, ∃ a : ℕ,
      GridInterleaved 1 (intervalSum K (fun _ : Unit => blJ1 a) fun _ => blJ1_ordConnected a)
        (intervalSum K (blN a) (blN_ordConnected a)) ∧
      ∀ δ ≤ C, ¬ ∃ m : Unit → Option (Fin 2), IsIntervalMatching K δ (fun _ => blJ1 a) (blN a)
        (fun _ => blJ1_ordConnected a) (blN_ordConnected a) m) := by
  refine ⟨fun n hn ι κ _ _ _ _ ε R S h => rectangle_stability hn ε R S h,
    fun n ι κ _ _ _ _ δ R S m hm => isInterleaved_of_boxMatching δ R S m hm,
    fun mode => ⟨(bjerkevik_example_sharp K mode).1, (bjerkevik_example_sharp K mode).2.1⟩,
    fun ι κ _ _ _ _ ε R S => triangle_isometry ε R S, fun C => ?_⟩
  obtain ⟨a, h1, _, h3⟩ := botnanLesnick_unbounded_ratio K C
  exact ⟨a, h1, h3⟩

/-! ## Section 3. Pillar III — invariants: continuous moduli and signed rank barcodes -/

/-- **Pillar III (Carlsson–Zomorodian; Botnan–Oppermann–Oudot).**  Over every field `K`:
1. the four-line modules `fourLine λ` are pairwise non-isomorphic;
2. for `λ, μ ≠ 1` they have the same rank invariant;
3. over an infinite field, for every `r ≥ 2`, no finite-valued invariant of `r`-parameter
   persistence modules is complete;
4. every integer function on a finite poset has a unique signed decomposition into the functions
   `[· ≤ x]` (for the poset of segments: into rectangle rank functions);
5. the three-line module has the signed rectangle barcode
   `[0,2]×[2,2] + [1,2]×[1,2] + [2,2]×[0,2] - [2,2]×[2,2]`;
6. its rank invariant has no positive rectangle decomposition;
7. the transition maps of an `ℕʳ`-indexed module are the monomial actions of its multigraded
   `K[x₁, …, x_r]`-module. -/
theorem invariants_pillar (K : Type) [Field K] :
    (∀ lam mu : K, Nonempty (PersIso (fourLine K lam) (fourLine K mu)) ↔ lam = mu) ∧
    (∀ lam mu : K, lam ≠ 1 → mu ≠ 1 → ∀ (s t : Fin 4 × Fin 4) (h : s ≤ t),
      rankInv (fourLine K lam) h = rankInv (fourLine K mu) h) ∧
    (Infinite K → ∀ r : ℕ, 2 ≤ r → ∀ (D : Type) [Finite D]
      (Φ : PersMod K (Fin r → Fin 4) → D), ¬ ∀ M N, Φ M = Φ N → Nonempty (PersIso M N)) ∧
    (∀ (Q : Type) [PartialOrder Q] [Fintype Q] [DecidableEq Q] [DecidableLE Q] [DecidableLT Q]
      (r : Q → ℤ), ∃! c : Q → ℤ, upSum c = r) ∧
    (∀ (s t : Fin 3 × Fin 3) (h : s ≤ t), (rankInv (threeLine K) h : ℤ) =
      segRank tlR1 ⟨s, t, h⟩ + segRank tlR2 ⟨s, t, h⟩ + segRank tlR3 ⟨s, t, h⟩ -
        segRank tlR4 ⟨s, t, h⟩) ∧
    (¬ ∃ A : Seg (Fin 3 × Fin 3) → ℕ,
      upSum (fun y => (A y : ℤ)) = fun x => (lineDim 3 x.lo.1 x.lo.2 : ℤ)) ∧
    (type_of% (@gradedAction_transition K _)) := by
  refine ⟨fun lam mu => fourLine_iso_iff K lam mu,
    fun lam mu hl hm s t h => (rankInv_fourLine K lam hl h).trans (rankInv_fourLine K mu hm h).symm,
    fun hK r hr D _ Φ => ?_, fun Q _ _ _ _ _ r => existsUnique_signed_decomposition r,
    fun s t h => threeLine_signed_barcode K h, threeLine_no_positive_barcode,
    @gradedAction_transition K _⟩
  have := hK
  exact multiparameter_no_finite_complete_invariant K r hr Φ

/-! ## Section 4. Pillar IV — unconstrained rank in `NC²` versus constrained invertibility -/

/-- A given `m × n` matrix has a right inverse exactly when it has full row rank. -/
theorem exists_right_inverse_iff_rank {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    (∃ B : Matrix (Fin n) (Fin m) K, A * B = 1) ↔ A.rank = m := by
  constructor
  · rintro ⟨B, hAB⟩
    have h1 : (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    rw [hAB, Matrix.rank_one, Fintype.card_fin] at h1
    have h2 := Matrix.rank_le_card_height A
    rw [Fintype.card_fin] at h2
    omega
  · intro hr
    have hsurj : Function.Surjective A.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi, Fintype.card_fin]
      exact hr
    choose b hb using fun i : Fin m => hsurj (Pi.single i 1)
    refine ⟨Matrix.of fun j i => b i j, ?_⟩
    ext i i'
    have h := congrFun (hb i') i
    rw [Matrix.mulVecLin_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : ∑ j, A i j * b i' j = (Pi.single i' (1 : K) : Fin m → K) i := h
    rw [Pi.single_apply] at h'
    exact h'

/-- **Right-invertibility of a given matrix is an `NC²` rank test**: `A` has a right inverse
exactly when the characteristic polynomial of Mulmuley's matrix of `A` has trailing degree
`n - m`; its coefficients are outputs of the Berkowitz circuits
(`PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuley_rank_via_berkowitz_circuit`). -/
theorem right_invertible_iff_mulmuley {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    (∃ B : Matrix (Fin n) (Fin m) K, A * B = 1) ↔
      (PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuleyFinMat A).charpoly.natTrailingDegree + m =
        n := by
  rw [exists_right_inverse_iff_rank]
  have h := PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuleyFinMat_rank_formula A
  omega

/-- Constrained invertibility without constraints is trivially solvable. -/
theorem ciSolvable_of_free (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    CISolvable K (⟨fun _ _ => true, fun _ _ => true⟩ : CIInstance ι) := by
  refine ⟨1, 1, ?_, ?_, mul_one _⟩
  · intro i j h
    cases h
  · intro i j h
    cases h

/-- **Pillar IV (bridge to the linear-algebra and CSP anchors of the corpus).**
1. Right-invertibility of a *given* matrix is the trailing-degree test of Mulmuley's
   characteristic polynomial;
2. the coefficients of that polynomial are computed, over every field, by one family of
   `O(log² N)`-depth Berkowitz circuits (Mulmuley's rank algorithm);
3. the determinant over `𝔽₂` is in Boolean `NC²`;
4. constrained invertibility with no constraints is trivial;
5. in contrast, constrained invertibility with zero patterns on both factors encodes 3-SAT;
6. linear constraint satisfaction problems `LIN₂`, `LIN₃` (solvable by Gaussian elimination)
   nevertheless require exponential-size refutations in resolution, Sherali–Adams,
   sum-of-squares, and polynomial calculus;
7. primitive-positive constructibility, the reduction notion for fixed-template constraint
   satisfaction problems, is reflexive. -/
theorem nc2_rank_vs_constrained_invertibility_bridge :
    (∀ (K : Type) [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K),
      (∃ B : Matrix (Fin n) (Fin m) K, A * B = 1) ↔
        (PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuleyFinMat A).charpoly.natTrailingDegree + m =
          n) ∧
    (type_of% @PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuley_rank_via_berkowitz_circuit) ∧
    PNP.BerkowitzNC2Determinant.InBoolNC2 (fun n => n * n)
      PNP.BerkowitzNC2Determinant.detF2Bool ∧
    (∀ (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι],
      CISolvable K (⟨fun _ _ => true, fun _ _ => true⟩ : CIInstance ι)) ∧
    (∀ (K : Type) [Field K] {n m : ℕ} (φ : CNF3 n m),
      φ.Satisfiable ↔ CISolvable K (satCI φ)) ∧
    (type_of% PNP.MaltsevLinearCSPLowerBounds.lin2_lin3_exp_dagRes_sa_sos_pc_lb) ∧
    (∀ {σ : PNP.AtseriasOchremiakCSPReductionCore.RelSig}
      (B : PNP.AtseriasOchremiakCSPReductionCore.RelStruct σ),
      PNP.AtseriasOchremiakCSPReductionCore.HasPPConstruct B B) :=
  ⟨fun _ _ _ _ A => right_invertible_iff_mulmuley A,
    @PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuley_rank_via_berkowitz_circuit,
    PNP.BerkowitzNC2Determinant.detF2_in_NC2,
    fun K _ ι _ _ => ciSolvable_of_free K ι,
    fun K _ _ _ φ => satisfiable_iff_ciSolvable K φ,
    PNP.MaltsevLinearCSPLowerBounds.lin2_lin3_exp_dagRes_sa_sos_pc_lb,
    fun B => ⟨B, ⟨PNP.AtseriasOchremiakCSPReductionCore.ppInterp_refl B⟩,
      PNP.AtseriasOchremiakCSPReductionCore.homEquiv_refl B⟩⟩

/-! ## Section 5. The unconditional atlas and the isolated grand-barrier capstone -/

/-- **Multiparameter persistence complexity atlas** (unconditional): Pillars I–III over every
field, together with the bridge of Pillar IV. -/
theorem multiparameter_persistence_complexity_atlas (K : Type) [Field K] :
    (type_of% (interleaving_hardness_pillar K)) ∧ (type_of% (stability_pillar K)) ∧
      (type_of% (invariants_pillar K)) ∧
      (type_of% nc2_rank_vs_constrained_invertibility_bridge) :=
  ⟨interleaving_hardness_pillar K, stability_pillar K, invariants_pillar K,
    nc2_rank_vs_constrained_invertibility_bridge⟩

/-- **Isolated grand-barrier capstone.**  The only declaration of this four-module development
that assumes the consistency of Peano arithmetic: it pairs the unconditional atlas with the
four-barrier synthesis `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
(relativization, natural proofs, algebrization, and independence). -/
theorem multiparameter_persistence_and_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] (K : Type) [Field K] :
    (type_of% (multiparameter_persistence_complexity_atlas K)) ∧
      (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨multiparameter_persistence_complexity_atlas K,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.MultiparameterPersistenceComplexityAtlas

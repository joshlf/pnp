/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLSSSupportTruncationCore
import PNP.KLSSUnrestrictedHomogDepth4LB
import PNP.KSTMultiRicDepth4IMMLowerBound
import PNP.FLMSShiftedPDIMMLowerBound
import PNP.FLMSTavenasOptimalityAndChasm
import PNP.KumarSarafHomogDepth4IMMLowerBound
import PNP.GKKSDepth4ChasmFrontier
import PNP.EGOWDepth3AndDepth4RankBarrier
import PNP.GrandBarrierSynthesis

/-!
# Unrestricted Homogeneous & Non-Homogeneous Multi-`r`-ic Depth-4 Lower-Bound Atlas

This atlas unifies the two new characteristic-free depth-4 (`ΣΠΣΠ`) lower-bound families and
connects them to the repository's existing algebraic-complexity and barrier anchors, explicitly
closing the two depth-4 open fronts noted in `PNP.FLMSShiftedPDIMMLowerBound` and
`PNP.KumarSarafHomogDepth4IMMLowerBound`:

1. **Unrestricted Homogeneous `ΣΠΣΠ` Lower Bound (`KLSS '14/'17`,
   `PNP.KLSSUnrestrictedHomogDepth4LB`):**
   Formalizes the `N^{Ω(√d)}` lower bound of Neeraj Kayal, Nutan Limaye, Chandan Saha, and
   Srikanth Srinivasan (*FOCS* 2014, `doi:10.1109/FOCS.2014.15`; *SIAM J. Comput.* **46**(1):307–335,
   2017, `doi:10.1137/151002423`; preceded by *STOC* 2014, `doi:10.1145/2591796.2591823`) against
   **unrestricted** homogeneous depth-4 circuits (`D4Circuit` and `SigmaPiSigmaPi` with NO bottom
   degree, bottom support, or product fan-in restriction) over **every** field, using the explicit
   Nisan–Wigderson polynomial `nwPoly F P.d P.q P.e` (`klss_preserves_depth4_chasm_barrier`).
2. **Non-Homogeneous Multi-`r`-ic `ΣΠΣΠ` Lower Bound (`KST '16/'18`,
   `PNP.KSTMultiRicDepth4IMMLowerBound`):**
   Formalizes the `n^{Ω(√(d/r))}` lower bound of Neeraj Kayal, Chandan Saha, and Sébastien Tavenas
   (*Theory of Computing* **14**(16):1–46, 2018, `doi:10.4086/toc.2018.v014a016`) against
   **non-homogeneous multi-`r`-ic** `ΣΠΣΠ` circuits (`HasIndegBound r`, with NO homogeneity,
   bottom-degree, or pure-`Y` fan-in bound) computing `immPoly F n d` (`IMM_{n, d}`), via
   shifted skewed partial derivatives `SSP_{ℓ, Y, k}`, two-stage Fubini + Markov-walk + bridge
   survival (`exists_good_kst_zeroKeep`), and an explicit multilinear non-homogeneous separating
   witness `(1 + x_0) · (1 + x_1)` (`nonHomogMultiLinearGate_hasIndegBound`,
   `nonHomogMultiLinearGate_not_isHomog`).
3. **Repository Anchor Integration:**
   Bridges directly to the degree-sum-bounded `IMM` lower bounds (`PNP.FLMSShiftedPDIMMLowerBound`,
   `doi:10.1137/140990280`), Tavenas optimality (`PNP.FLMSTavenasOptimalityAndChasm`), the
   copy-collapsed read-once unrestricted homogeneous witness (`PNP.KumarSarafHomogDepth4IMMLowerBound`,
   `doi:10.1137/140999335`), the `det`/`perm` chasm (`PNP.GKKSDepth4ChasmFrontier`,
   `doi:10.1145/2629541`), the `EGOW` linear-rank chasm barrier (`PNP.EGOWDepth3AndDepth4RankBarrier`),
   and the unconditional + Peano-consistent complexity barriers (`PNP.GrandBarrierSynthesis`).

Non-overlapping external neighbor formalizations are acknowledged:
- `https://github.com/google-deepmind/formal-papers` (`ShiftedPartial/KayalLowerBound.lean`,
  covering only bottom-degree-bounded `ΣΠΣΠ^{[t]}` circuits), and
- `https://github.com/facebookresearch/atlas-lean` (`ShiftedPartialDerivatives.lean`,
  shifted-partial-derivative definitions and subadditivity only).
-/

namespace PNP.UnrestrictedDepth4AndMultiRicAtlas

open scoped BigOperators
open PNP.KLSSSupportTruncationCore
open PNP.KLSSUnrestrictedHomogDepth4LB
open PNP.KSTMultiRicDepth4IMMLowerBound
open PNP.FLMSShiftedPDIMMLowerBound
open PNP.FLMSTavenasOptimalityAndChasm
open PNP.IteratedMatrixMultCore
open PNP.ProjectedShiftedPartialDerivsCore
open PNP.KumarSarafSupportRestrictionCore
open PNP.KumarSarafHomogDepth4IMMLowerBound
open PNP.ShiftedPartialDerivativesCore
open PNP.GKKSDepth4ChasmFrontier
open PNP.EGOWDepth3AndDepth4RankBarrier
open PNP.GrandBarrierSynthesis
open PNP.AgrawalVinayDepth4Chasm (Depth4SPSP)
open PNP.MultilinearFormulaAndLogProdCore (detPoly permPoly)

/-- **Characteristic-free unrestricted homogeneous depth-4 `NW` package:**
for every `τ ≥ 6`, there is a prime `q` and explicit polynomial `nwPoly F P.d P.q P.e` on
`P.d · P.q` variables (`P.d = 64 τ²`, `P.e = 16 τ²`) whose unrestricted homogeneous `D4Circuit`
and `SigmaPiSigmaPi` circuit sizes are at least `(P.d · P.q) ^ (Nat.sqrt P.d / 40)` over every
field `F`, with zero bottom-degree, bottom-support, or fan-in restriction. -/
theorem unrestricted_homog_depth4_nw_package (F : Type) [Field F] (τ : ℕ) (hτ : 6 ≤ τ) :
    ∃ (P : KLSSParams τ),
      Nat.Prime P.q ∧ P.d = 64 * τ ^ 2 ∧ P.e = 16 * τ ^ 2 ∧
      (nwPoly F P.d P.q P.e).IsHomogeneous P.d ∧
      nwPoly F P.d P.q P.e ≠ 0 ∧
      (∀ (Φ : D4Circuit F (NWVar P.d P.q)) {d' : ℕ}, Φ.IsHomog d' →
        Φ.eval = nwPoly F P.d P.q P.e →
        (Fintype.card (NWVar P.d P.q)) ^ (Nat.sqrt P.d / 40) ≤ Φ.size) ∧
      (∀ (eVar : Fin (P.d * P.q) ≃ NWVar P.d P.q)
          (C : SigmaPiSigmaPi F (P.d * P.q)) {d' : ℕ}, C.IsHomogeneous d' →
        MvPolynomial.rename eVar C.eval = nwPoly F P.d P.q P.e →
        (P.d * P.q) ^ (Nat.sqrt P.d / 40) ≤ (D4Circuit.ofSigmaPiSigmaPi C).size) := by
  refine ⟨mkKLSSParams hτ, ?_⟩
  set P := mkKLSSParams hτ
  exact ⟨P.hq, rfl, rfl, nwPoly_isHomogeneous F P.d P.q P.e,
    nwPoly_ne_zero F P.hq P.d_le_q P.e_le_d,
    fun Φ {d'} hΦ heval => klss_nw_unrestricted_homog_depth4_lb F P Φ hΦ heval,
    fun eVar C {d'} hC heval => klss_nw_unrestricted_spsp_lb F P eVar C hC heval⟩

/-- **Characteristic-free non-homogeneous multi-`r`-ic `IMM` package:**
unites the strict separation `(nonHomogMultiLinearGate F).HasIndegBound 1` vs.
`¬ IsHomogeneous d` with the unconditional `KST '16/'18` lower bound `(n / (16384 m)) ^ (m + 1) ≤
(4 · size) ^ 4` for all non-homogeneous multi-`r`-ic `SigmaPiSigmaPi` circuits computing
`immPoly F n d`, alongside `immPoly` multilinearity, homogeneity, and non-vanishing. -/
theorem multiric_nonhomog_depth4_imm_package (F : Type) [Field F] :
    (HGate.HasIndegBound 1 (nonHomogMultiLinearGate F) ∧
      ∀ d : ℕ, ¬ (nonHomogMultiLinearGate F).eval.IsHomogeneous d) ∧
    (∀ (r m n d : ℕ), 1 ≤ r → 1 ≤ m → 8 * m * (2 * (8 * r * m) + 1) ≤ d →
      128 * (8 * m) * (1024 * r ^ 2 * (8 * m)) ^ 4 ≤ n →
      ∃ (_hn : NeZero n),
        (immPoly F n d).IsHomogeneous d ∧
        (∀ μ ∈ (immPoly F n d).support, ∀ v, μ v ≤ 1) ∧
        immPoly F n d ≠ 0 ∧
        ∀ (C : SigmaPiSigmaPi F (d * (n * n))), SigmaPiSigmaPi.HasIndegBound r C →
          C.eval = immPoly F n d →
          (n / (16384 * m)) ^ (m + 1) ≤ (4 * (D4Circuit.ofSigmaPiSigmaPi C).size) ^ 4) := by
  refine ⟨⟨nonHomogMultiLinearGate_hasIndegBound F, nonHomogMultiLinearGate_not_isHomog F⟩, ?_⟩
  intro r m n d hr hm hd hn
  have hn_pos : 1 ≤ n := (mkKSTParams hr hm hd hn).hn_pos
  have : NeZero n := ⟨by omega⟩
  exact ⟨inferInstance, immPoly_isHomogeneous F n d, fun _ hμ => immPoly_multilinear F n d hμ,
    immPoly_ne_zero F n d, fun C hC heval =>
      kst_multiric_depth4_closed_form_lb F hr hm hd hn C hC heval⟩

/-- **Complete Unconditional Unrestricted-Homogeneous & Multi-`r`-ic Depth-4 Synthesis
(Axiom-Minimal `[propext, Classical.choice, Quot.sound]`):**
Collects both new depth-4 lower-bound breakthroughs together with the degree-sum-bounded `FLMS`
and Tavenas-optimality theorems, the Kumar–Saraf copy-collapsed read-once witness, the `GKKS`
`det`/`perm` chasm, the `EGOW` rank chasm barrier, and the choice-free `GrandBarrierSynthesis` core,
with zero `Consistent Peano` hypothesis. -/
theorem unconditional_unrestricted_depth4_and_multiric_synthesis (F : Type) [Field F] :
    -- (1) Unrestricted homogeneous `ΣΠΣΠ` lower bound (`KLSS '14/'17`, `NW`):
    (∀ τ : ℕ, 6 ≤ τ → ∃ P : KLSSParams τ,
      Nat.Prime P.q ∧ P.d = 64 * τ ^ 2 ∧ P.e = 16 * τ ^ 2 ∧
      (∀ Φ : D4Circuit F (NWVar P.d P.q), ∀ {d' : ℕ}, Φ.IsHomog d' →
        Φ.eval = nwPoly F P.d P.q P.e →
        (Fintype.card (NWVar P.d P.q)) ^ (Nat.sqrt P.d / 40) ≤ Φ.size)) ∧
    -- (2) Non-homogeneous multi-`r`-ic `ΣΠΣΠ` lower bound (`KST '16/'18`, `IMM`) + witness:
    (HGate.HasIndegBound 1 (nonHomogMultiLinearGate F) ∧
      (∀ d : ℕ, ¬ (nonHomogMultiLinearGate F).eval.IsHomogeneous d) ∧
      ∀ (r m n d : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
        (hd : 8 * m * (2 * (8 * r * m) + 1) ≤ d)
        (hn : 128 * (8 * m) * (1024 * r ^ 2 * (8 * m)) ^ 4 ≤ n),
        ∀ (C : SigmaPiSigmaPi F (d * (n * n))), SigmaPiSigmaPi.HasIndegBound r C →
          (letI : NeZero n := ⟨by have := (mkKSTParams hr hm hd hn).hn_pos; omega⟩
           C.eval = immPoly F n d) →
          (n / (16384 * m)) ^ (m + 1) ≤ (4 * (D4Circuit.ofSigmaPiSigmaPi C).size) ^ 4) ∧
    -- (3) Degree-sum-bounded `FLMS` + Tavenas optimality (`IMM`):
    (∀ {n K t : ℕ} [NeZero n], 3072 ^ 2 ≤ n → 1 ≤ t → 2 * t + 2 ≤ K * t →
      (∃ C : SigmaPiSigmaPi F (K * t * (n * n)),
        C.eval = immPoly F n (K * t) ∧ C.HasDegSumBounds (K * t) t ∧ C.size ≤ n ^ (K + 1)) ∧
      (∀ C : SigmaPiSigmaPi F (K * t * (n * n)), C.HasDegSumBounds (K * t) t →
        C.eval = immPoly F n (K * t) →
        n ^ ((K * t - 1) / (2 * t + 1)) ≤ 2 ^ 16 * C.size ^ 4)) ∧
    -- (4) Read-once unrestricted homogeneous `KS` superpolynomial witness (`ksHard`):
    (∀ (k τ : ℕ), 8 * k + 16 ≤ τ →
      ∀ (Φ : D4Circuit F (KSVar τ ((4 * τ) ^ (2 * τ)) (2 * τ) × Fin (τ ^ τ))) {d : ℕ},
        Φ.IsHomog d → Φ.eval = ksHard F τ ((4 * τ) ^ (2 * τ)) (2 * τ) (τ ^ τ) →
        ksN τ ^ k < Φ.size) ∧
    -- (5) `GKKS` homogeneous `det`/`perm` chasm + `EGOW` linear-rank chasm + choice-free core:
    ((∀ {n : ℕ} (D4 : Depth4SPSP F (n * n)), D4.IsHomogeneous n →
        D4.botProdFanin ≤ Nat.sqrt n + 1 →
        (D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) →
        2 ^ (Nat.sqrt n / 4500000) ≤ D4.size) ∧
      (∀ N D k ℓ : ℕ,
        (∀ f : degLe F N D, (spdLinearMeasure F N D k ℓ).rank f = spdDim F k ℓ f.1 ∧
          (pspdLinearMeasure F N D k ℓ).rank f ≤ spdDim F k ℓ f.1)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  refine ⟨fun τ hτ => ?_, ⟨nonHomogMultiLinearGate_hasIndegBound F,
      nonHomogMultiLinearGate_not_isHomog F, fun r m n d hr hm hd hn C hC heval =>
        kst_multiric_depth4_closed_form_lb F hr hm hd hn C hC heval⟩,
    fun {_ _ _} _ hn ht hKt => ⟨(flms_tavenas_optimal F hn ht hKt).1,
      (flms_tavenas_optimal F hn ht hKt).2.1⟩,
    fun k τ hτ Φ {d} hΦ heval => ksHard_superpoly F k τ hτ Φ hΦ heval,
    ⟨fun D4 hhom hbot heval => gkks_det_perm_homog_depth4SPSP_sqrt_lb F D4 hhom hbot heval,
      fun N D k ℓ => (egow_spd_depth4_chasm_barrier (F := F) N D 0 k ℓ).1,
      unconditional_constructive_separations_choice_free.2.1⟩⟩
  obtain ⟨P, hq, hd, he, _, _, hlb, _⟩ := unrestricted_homog_depth4_nw_package F τ hτ
  exact ⟨P, hq, hd, he, hlb⟩

/-- **Grand Frontier Capstone (`unrestricted_depth4_and_multiric_with_four_barriers`):**
Pairs the unconditional unrestricted-homogeneous (`KLSS`) and multi-`r`-ic (`KST`) depth-4
lower bounds with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this
single top-level capstone. -/
theorem unrestricted_depth4_and_multiric_with_four_barriers (F : Type) [Field F]
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ τ : ℕ, 6 ≤ τ → ∃ P : KLSSParams τ,
        Nat.Prime P.q ∧ P.d = 64 * τ ^ 2 ∧ P.e = 16 * τ ^ 2 ∧
        (∀ Φ : D4Circuit F (NWVar P.d P.q), ∀ {d' : ℕ}, Φ.IsHomog d' →
          Φ.eval = nwPoly F P.d P.q P.e →
          (Fintype.card (NWVar P.d P.q)) ^ (Nat.sqrt P.d / 40) ≤ Φ.size)) ∧
      (HGate.HasIndegBound 1 (nonHomogMultiLinearGate F) ∧
        (∀ d : ℕ, ¬ (nonHomogMultiLinearGate F).eval.IsHomogeneous d) ∧
        ∀ (r m n d : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
          (hd : 8 * m * (2 * (8 * r * m) + 1) ≤ d)
          (hn : 128 * (8 * m) * (1024 * r ^ 2 * (8 * m)) ^ 4 ≤ n),
          ∀ (C : SigmaPiSigmaPi F (d * (n * n))), SigmaPiSigmaPi.HasIndegBound r C →
            (letI : NeZero n := ⟨by have := (mkKSTParams hr hm hd hn).hn_pos; omega⟩
             C.eval = immPoly F n d) →
            (n / (16384 * m)) ^ (m + 1) ≤ (4 * (D4Circuit.ofSigmaPiSigmaPi C).size) ^ 4)) ∧
    -- Combined with the four complexity barriers (`four_barrier_and_escape_route_synthesis`):
    ((∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hsyn := unconditional_unrestricted_depth4_and_multiric_synthesis F
  have hbar := four_barrier_and_escape_route_synthesis
  exact ⟨⟨hsyn.1, hsyn.2.1⟩, ⟨hbar.1.2, hbar.2.1.1, hbar.2.2.2.1⟩⟩

end PNP.UnrestrictedDepth4AndMultiRicAtlas

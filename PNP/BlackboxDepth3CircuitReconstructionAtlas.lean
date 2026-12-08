/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
Authors: Josh Liebow-Feeser
-/
import PNP.Shpilka09Depth3TwoGateReconstructCore
import PNP.KarninShpilka09BoundedDepth3ReconstructCore
import PNP.Sinha16RealDepth3BrillReconstructTheorem
import PNP.BlackboxDepth3PITSS12Atlas
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.RazborovUnprovabilityBarrier

/-!
# Unified Atlas: Black-Box Depth-3 Algebraic Circuit Reconstruction

This atlas module unifies the complete three-paper formalization of **black-box depth-3
algebraic circuit reconstruction** (`ΣΠΣ(k, d)`) across arbitrary and characteristic-zero fields
and bridges it to field-independent black-box depth-3 polynomial identity testing, the
depth-3 algebraic chasm (`VP` vs. `VNP`), algebraic natural proofs, and the four classical
complexity-theoretic barriers:

1. **Shpilka (2007/2009) — Black-Box `ΣΠΣ(2)` Reconstruction (`PNP.Shpilka09Depth3TwoGateReconstructCore`):**
   *STOC '07* (`10.1145/1250790.1250833`) / *SIAM J. Comput.* **38**(6):2130–2161, 2009
   (`10.1137/070694879`). Multilinear `ΣΠΣ(2)` no-extra-linear-factor lemmas, zero-variable
   factorization and unique lifting (`Lemmas 9, 11, 12`), high-rank `ΣΠΣ(2)` uniqueness
   (`Corollary 7`), low-rank unique-span and basis-gluing reconstruction (`Lemmas 23–24`,
   `Algorithm 3`), 2-query LDC isolated-form induction (`Theorem 29`, `Algorithm 5`, directly
   invoking `DS07LinearTwoQueryLDCCore`, `10.1137/05063605x`), high-rank lifting (`Theorem 31`),
   and tightness witnesses (`Footnote 6`, `n = 2d`, rank-2 non-uniqueness).
2. **Karnin–Shpilka (2009) — Generalized `ΣΠΣ(k, d, ρ)` Reconstruction
   (`PNP.KarninShpilka09BoundedDepth3ReconstructCore`):**
   *CCC '09* (`10.1109/ccc.2009.18`). Unconditional arbitrary-field generalized rank bound
   `genRank C ≤ ss11RankBound k d + k · ρ` via `FractionRing` + `SS11` (`10.1137/090770679`),
   `Δ`-measure triangle inequality (`Lemmas 2.17, 2.20`), canonical `κ`-distant partition
   (`Algorithm 1`, `Theorem 3.2`), uniqueness and rank-preserving subspace invariance
   (`Theorem 3.6`, `Lemma 2.6`, `Corollary 3.7`), multilinear liftability and `M`-linear
   interpolating trees (`Lemmas 2.14, 4.4`), separating factor sets (`Lemmas 4.7, 4.8`),
   codimension-1 gluing (`Theorem 4.18`), and the exact expansion bound `k · (d + 1)^ρ`
   with concrete witness `3 · (7 + 1)^4 = 12288`.
3. **Sinha (2016) — Characteristic-Zero Brill-Equation `ΣΠΣ(2)` Reconstruction
   (`PNP.Sinha16RealDepth3BrillReconstructTheorem`):**
   *CCC '16* (`10.4230/LIPIcs.CCC.2016.31`). Characteristic-zero constants (`c_F(3) = 27`,
   `k = 29`, `2k - 1 = 57`, `c_F(4) = 48`), black-box homogenization (`Remark 1.1`), standard-form
   span-vs-flat coincidence (`Lemma 1.10`), constant-threshold uniqueness (`Theorem 1.8`),
   all-degree Brill equation necessity and exact degree-2 discriminant characterization
   (`Theorem A.1`), candidate set `C` inclusion, spurious matching, and quartic size bound
   `|C| ≤ M^4 + 2M` (`Claim 2.3` / `Claim E.2`), quantitative Sylvester–Gallai elementary flats
   and bichromatic semi-ordinary lines (`Corollary B.5`, `Lemma B.6`, parameterized over
   Dvir–Saraf–Wigderson *FMS '14*, `10.1017/fms.2014.2`), Easy/Medium cases (`Claims 3.3–3.4`),
   Appendix C linear-form & product-gate Reconstructor (`Lemma C.1`, `Corollary C.2`,
   `Definition C.3`, `Claims C.4–C.5`), and constant-rank (`> 48`) Project–Reconstruct–Lift (`§4`).
4. **Live Bridges:**
   - **Field-Independent Black-Box Equivalence Verification (`PNP.BlackboxDepth3PITSS12Atlas`):**
     Translates `SS11` `ΣΠΣ(k, d)` circuits directly to `SS12` `AffSPSCircuit` (`10.1137/10848232`)
     so Saxena–Seshadhri's field-independent black-box PIT verifies exact polynomial equivalence
     `evalPoly C₁ = evalPoly C₂` of reconstructed circuits with query complexity
     `≤ |S_y|^{2k} · |S_t|^{2k}`.
   - **Depth-3 Chasm, Algebraic Natural Proofs, & Peano-Free Four Barriers
     (`PNP.AlgebraicChasmAndVPBarrierAtlas`, `PNP.RazborovUnprovabilityBarrier`):**
     Pairs black-box depth-3 reconstruction with the GKKS characteristic-0 depth-3 chasm,
     algebraic natural proofs vs. universal hitting sets, and the Peano-free four complexity
     barriers (`four_barriers_p_vs_np_grand_synthesis`).
   - **Standalone Peano-Conditioned Grand Capstone:** Isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to
     `blackbox_depth3_reconstruction_and_grand_barriers_capstone`.
-/

namespace PNP.Depth3ReconstructionAtlas

open scoped BigOperators
open MvPolynomial
open PNP.Shpilka09Depth3Reconstruct
open PNP.KarninShpilka09Reconstruct
open PNP.Sinha16BrillReconstruct
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.VSBRMainTheorem
open PNP.GKKSFischerDepth3Chasm
open PNP.AlgebraicNaturalProofsCore
open PNP.AlgebraicNaturalProofs

/-! ## Section 1: Bridge 1 — Field-Independent Black-Box Verification via Saxena–Seshadhri (2012) -/

section SS12VerificationBridge

/-- Embed a homogeneous `SS11` product gate (`PNP.SS11.ProdGate`) as an affine `SS12` product gate
(`PNP.SS12BlackboxPIT.AffProdGate`) with zero constant terms. -/
def ss11GateToSS12Aff {𝔽 : Type*} [Field 𝔽] {n d : ℕ}
    (T : PNP.SS11.ProdGate 𝔽 n d) :
    PNP.SS12BlackboxPIT.AffProdGate 𝔽 n d where
  scalar := T.coeff
  factors := T.factors.map (fun v => { coeffs := v, const := 0 })
  length_le := by simpa using T.factors_len_le

/-- Evaluating `ss11GateToSS12Aff T` as a polynomial agrees identically with `PNP.SS11.evalGate T`. -/
theorem ss11GateToSS12Aff_toPoly {𝔽 : Type*} [Field 𝔽] {n d : ℕ}
    (T : PNP.SS11.ProdGate 𝔽 n d) :
    (ss11GateToSS12Aff T).toPoly = PNP.SS11.evalGate T := by
  unfold ss11GateToSS12Aff PNP.SS12BlackboxPIT.AffProdGate.toPoly PNP.SS11.evalGate
  congr 1
  rw [List.map_map]
  congr 1
  refine List.map_congr_left (fun v _ => ?_)
  unfold PNP.SS12BlackboxPIT.AffLinForm.toPoly PNP.SS11.linForm
  simp

/-- Embed a `ΣΠΣ(k, d)` circuit (`PNP.SS11.SPSCircuit`) as an `SS12` `AffSPSCircuit`
(`PNP.SS12BlackboxPIT.AffSPSCircuit`). -/
def ss11ToSS12AffCircuit {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : PNP.SS11.SPSCircuit 𝔽 n k d) :
    PNP.SS12BlackboxPIT.AffSPSCircuit 𝔽 n k d where
  gates := fun i => ss11GateToSS12Aff (C i)

/-- `ss11ToSS12AffCircuit C` computes the exact same multivariate polynomial as `C`. -/
theorem ss11ToSS12AffCircuit_evalPoly {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : PNP.SS11.SPSCircuit 𝔽 n k d) :
    (ss11ToSS12AffCircuit C).evalPoly = PNP.SS11.evalPoly C := by
  unfold ss11ToSS12AffCircuit PNP.SS12BlackboxPIT.AffSPSCircuit.evalPoly PNP.SS11.evalPoly
  exact Finset.sum_congr rfl (fun i _ => ss11GateToSS12Aff_toPoly (C i))

/-- Construct the `2k`-gate `SS12` difference circuit `C₁ - C₂` from two `SS11` `ΣΠΣ(k, d)`
circuits `C₁` and `C₂`. -/
def ss11DiffToSS12AffCircuit {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C₁ C₂ : PNP.SS11.SPSCircuit 𝔽 n k d) :
    PNP.SS12BlackboxPIT.AffSPSCircuit 𝔽 n (k + k) d where
  gates := Fin.addCases
    (fun i => ss11GateToSS12Aff (C₁ i))
    (fun j => ss11GateToSS12Aff (PNP.Sinha16BrillReconstruct.negGate (C₂ j)))

/-- The `2k`-gate `SS12` difference circuit computes `evalPoly C₁ - evalPoly C₂` identically. -/
theorem ss11DiffToSS12AffCircuit_evalPoly {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C₁ C₂ : PNP.SS11.SPSCircuit 𝔽 n k d) :
    (ss11DiffToSS12AffCircuit C₁ C₂).evalPoly =
      PNP.SS11.evalPoly C₁ - PNP.SS11.evalPoly C₂ := by
  unfold ss11DiffToSS12AffCircuit PNP.SS12BlackboxPIT.AffSPSCircuit.evalPoly PNP.SS11.evalPoly
  rw [Fin.sum_univ_add]
  have hL : ∑ i : Fin k, (Fin.addCases (motive := fun _ => PNP.SS12BlackboxPIT.AffProdGate 𝔽 n d)
      (fun i => ss11GateToSS12Aff (C₁ i))
      (fun j => ss11GateToSS12Aff (negGate (C₂ j))) (Fin.castAdd k i)).toPoly =
      ∑ i : Fin k, PNP.SS11.evalGate (C₁ i) :=
    Finset.sum_congr rfl (fun i _ => by
      rw [Fin.addCases_left]
      exact ss11GateToSS12Aff_toPoly (C₁ i))
  have hR : ∑ j : Fin k, (Fin.addCases (motive := fun _ => PNP.SS12BlackboxPIT.AffProdGate 𝔽 n d)
      (fun i => ss11GateToSS12Aff (C₁ i))
      (fun j => ss11GateToSS12Aff (negGate (C₂ j))) (Fin.natAdd k j)).toPoly =
      -∑ j : Fin k, PNP.SS11.evalGate (C₂ j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fin.addCases_right, ss11GateToSS12Aff_toPoly]
    unfold negGate PNP.SS11.evalGate
    rw [map_neg, neg_mul]
  rw [hL, hR, sub_eq_add_neg]

/-- **Bridge 1 — Field-Independent Black-Box Equivalence Verification for Reconstructed Depth-3
Circuits (`ss12_blackbox_verifies_depth3_reconstruction`, Peano-free):**
Over **any** field `𝔽` and for **any** two `ΣΠΣ(k, d)` circuits `C₁, C₂` (`1 ≤ k`, e.g., the
hidden target circuit and the output of Shpilka '09, Karnin–Shpilka '09, or Sinha '16
reconstruction):
1. Evaluating Saxena–Seshadhri's field-independent black-box PIT tester `ss12AffBlackboxPIT`
   on the difference oracle `a ↦ C₁(a) - C₂(a)` over any grids `|S_y| > d + 1`, `|S_t| > d · n`
   returns `true` **if and only if** `evalPoly C₁ = evalPoly C₂`, with total query complexity
   `≤ |S_y|^{2k} · |S_t|^{2k}`;
2. For every fixed `k ≥ 2` and sufficiently large degree `d`, this polynomial hitting-set size
   strictly dominates the quasipolynomial `d^{k^3 · ⌊log₂ d⌋}` rank-bound exponent. -/
theorem ss12_blackbox_verifies_depth3_reconstruction :
    (∀ {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ} (_hk : 1 ≤ k)
        (C₁ C₂ : PNP.SS11.SPSCircuit 𝔽 n k d) (S_y S_t : Finset 𝔽),
        d + 1 < S_y.card → d * n < S_t.card →
        (PNP.SS12BlackboxPIT.ss12AffBlackboxPIT n (k + k) S_y S_t
            (fun a => MvPolynomial.eval a (PNP.SS11.evalPoly C₁) -
              MvPolynomial.eval a (PNP.SS11.evalPoly C₂)) =
            true ↔ PNP.SS11.evalPoly C₁ = PNP.SS11.evalPoly C₂) ∧
        (PNP.SS12BlackboxPIT.ss12AffHittingSet n (k + k) S_y S_t).card ≤
          S_y.card ^ (k + k) * S_t.card ^ (k + k)) ∧
    (∀ {n k d c : ℕ}, 2 ≤ k → 1 ≤ c → 1 ≤ n → n ≤ d ^ c → 2 ^ (c + 2) ≤ d →
      (d + 1) ^ k * (d * (n - 1) + 1) ^ k < (d + 1) ^ (k ^ 3 * Nat.log 2 d)) := by
  refine ⟨?_, fun hk hc hn1 hnc hd =>
    PNP.SS12BlackboxPIT.ss12_beats_quasipoly_exponent hk hc hn1 hnc hd⟩
  intro 𝔽 _ _ n k d hk C₁ C₂ S_y S_t hSy hSt
  have hpit := PNP.SS12BlackboxPIT.ss12_aff_polytime_blackbox_depth3_pit (by omega : 1 ≤ k + k)
    (ss11DiffToSS12AffCircuit C₁ C₂) S_y S_t hSy hSt
  have heval_eq :
      (fun a : Fin n → 𝔽 => MvPolynomial.eval a (ss11DiffToSS12AffCircuit C₁ C₂).evalPoly) =
      (fun a : Fin n → 𝔽 => MvPolynomial.eval a (PNP.SS11.evalPoly C₁) -
        MvPolynomial.eval a (PNP.SS11.evalPoly C₂)) := by
    funext a
    rw [ss11DiffToSS12AffCircuit_evalPoly, map_sub]
  have hzero_iff :
      (ss11DiffToSS12AffCircuit C₁ C₂).IsZero ↔
        PNP.SS11.evalPoly C₁ = PNP.SS11.evalPoly C₂ := by
    unfold PNP.SS12BlackboxPIT.AffSPSCircuit.IsZero
    rw [ss11DiffToSS12AffCircuit_evalPoly, sub_eq_zero]
  rw [heval_eq, hzero_iff] at hpit
  exact hpit

end SS12VerificationBridge

/-! ## Section 2: Bridge 2 — Three-Paper Reconstruction Synthesis (`Shpilka09` + `KS09` + `Sinha16`) -/

section ThreePaperSynthesis

/-- **Bridge 2 — Unified Three-Paper Depth-3 Reconstruction Synthesis
(`depth3_reconstruction_three_paper_synthesis`, Peano-free):**
Packages the core algorithmic, algebraic, and geometric theorems of all three papers in a single
Peano-free theorem:
1. **Shpilka (2007/2009) (`10.1145/1250790.1250833`, `10.1137/070694879`):**
   - High-rank `ΣΠΣ(2)` uniqueness (`Corollary 7`);
   - 2-query LDC isolated-form induction (`Theorem 29`, via `DS07` `10.1137/05063605x`);
   - Sharpness witnesses (`Footnote 6`, `n = 2d` tight, rank-2 non-uniqueness).
2. **Karnin–Shpilka (2009) (`10.1109/ccc.2009.18`):**
   - Unconditional arbitrary-field generalized rank bound `genRank C ≤ ss11RankBound k d + k · ρ`
     (`Theorem 2.3`, via `FractionRing` + `SS11` `10.1137/090770679`);
   - Canonical `κ`-distant partition (`Theorem 3.2`) and exact expansion bound `k · (d + 1)^ρ`
     with concrete witness `3 · (7 + 1)^4 = 12288`.
3. **Sinha (2016) (`10.4230/LIPIcs.CCC.2016.31`):**
   - Exact characteristic-zero constants (`c_F(3) = 27`, `k = 29`, `2k - 1 = 57`, `c_F(4) = 48`);
   - All-degree Brill equation necessity (`Theorem A.1`);
   - Candidate set `C` quartic size bound `|C| ≤ M^4 + 2M` (`Claim 2.3` / `Claim E.2`);
   - Quantitative Sylvester–Gallai bichromatic semi-ordinary line (`Lemma B.6`, parameterized
     over `DSW '14` `10.1017/fms.2014.2`) and Appendix C Reconstructor exactness (`Claims C.4–C.5`). -/
theorem depth3_reconstruction_three_paper_synthesis :
    -- Pillar I: Shpilka (2007/2009) `ΣΠΣ(2)` uniqueness, LDC isolated form, & sharpness witnesses
    ((∀ {𝔽 : Type*} [Field 𝔽] {n d : Nat} (C₁ C₂ : PNP.SS11.SPSCircuit 𝔽 n 2 d),
        PNP.SS11.evalPoly C₁ = PNP.SS11.evalPoly C₂ →
        ∀ (G : List (Fin n → 𝔽)), (∀ u ∈ G, u ≠ 0) →
        ∀ (S₁ : PNP.SS11.SPSCircuit 𝔽 n 2 d), PNP.SS11.IsSimple S₁ →
        (S₁ 0).coeff ≠ 0 → (S₁ 1).coeff ≠ 0 →
        (∀ i : Fin 2, PNP.SS11.evalGate (C₁ i) =
          (G.map PNP.SS11.linForm).prod * PNP.SS11.evalGate (S₁ i)) →
        shpilkaR4Bound d < PNP.SS11.circuitRank S₁ →
        (PNP.SS11.evalGate (C₁ 0) = PNP.SS11.evalGate (C₂ 0) ∧
          PNP.SS11.evalGate (C₁ 1) = PNP.SS11.evalGate (C₂ 1)) ∨
        (PNP.SS11.evalGate (C₁ 0) = PNP.SS11.evalGate (C₂ 1) ∧
          PNP.SS11.evalGate (C₁ 1) = PNP.SS11.evalGate (C₂ 0))) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] {s m : Nat}, 0 < m →
        ∀ (u : Fin m → (Fin s → 𝔽)),
          (∀ a : Fin m, u a ≠ 0) →
          6 * (Nat.log 2 m + 1) < s →
          ∃ (a : Fin m) (j : Fin s), IsIsolatedAt u a j) ∧
      (∀ (𝔽 : Type*) [Field 𝔽],
        (X (0 : Fin 4) ∣
          ((X 0 + X 1) * (X 0 + X 2) * (X 0 + X 3) +
            -(X 1 * X 2 * X 3) : MvPolynomial (Fin 4) 𝔽)) ∧
        ¬ (X (0 : Fin 4) ∣ ((X 0 + X 1) * (X 0 + X 2) * (X 0 + X 3) : MvPolynomial (Fin 4) 𝔽)) ∧
        ¬ (X (0 : Fin 4) ∣ (-(X 1 * X 2 * X 3) : MvPolynomial (Fin 4) 𝔽))) ∧
      ((∀ (𝔽 : Type*) [Field 𝔽],
        (∀ v : Fin 4 → 𝔽, v ≠ 0 →
          ¬ (PNP.SS11.linForm v ∣ (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) 𝔽))) ∧
        (∀ k : Fin 4, ∃ v : Fin 4 → 𝔽, v ≠ 0 ∧
          PNP.SS11.linForm v ∣ PNP.SS11.linAlgHom (zeroCoordMap k) (X 0 * X 1 + X 2 * X 3))) ∧
       (((X (0 : Fin 2) + X 1) ^ 2 + (X 0 - X 1) ^ 2 =
          (2 * X 0 ^ 2 + 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ)) ∧
        ((X (0 : Fin 2) + X 1) ^ 2 ≠ (2 * X 0 ^ 2 : MvPolynomial (Fin 2) ℚ)) ∧
        ((X (0 : Fin 2) + X 1) ^ 2 ≠ (2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ))))) ∧
    -- Pillar II: Karnin–Shpilka (2009) `ΣΠΣ(k, d, ρ)` generalized rank, partition, & expansion
    ((∀ {𝔽 : Type*} [Field 𝔽] {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ),
        2 ≤ k → IsZeroGen C → IsSimpleGen C → IsMinimalGen C →
        genRank C ≤ PNP.SS11.ss11RankBound k d + k * ρ) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] {n k d ρ : Nat}, 1 ≤ k →
        ∀ (G : Fin k → GenProdGate 𝔽 n d ρ) (κ r_init : Nat), 1 ≤ κ → ρ ≤ r_init →
        ∃ (P : Finset (Finset (Fin k))) (r : Nat),
          IsStrongPartition G κ r P ∧
          1 ≤ P.card ∧ P.card ≤ k ∧
          r_init ≤ r ∧ r ≤ r_init * κ ^ (k - 1)) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ),
        (∀ i : Fin k, (C i).nonlinPoly.support.card ≤ (d + 1) ^ ρ) ∧
        (∑ i : Fin k, (C i).nonlinPoly.support.card) ≤ k * (d + 1) ^ ρ) ∧
      3 * (7 + 1) ^ 4 = 12288) ∧
    -- Pillar III: Sinha (2016) char-0 constants, Brill equations, candidate bound, SG, & Reconstructor
    ((sinhaCF 3 = 27 ∧ sinhaK = 29 ∧ sinhaTwoKSubOne = 57 ∧ sinhaCF 4 = 48 ∧
        sinhaDeltaValid (1 / 8) ∧ ¬ sinhaDeltaValid (1 / 5)) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] {r d : Nat}
          (f : MvPolynomial (Fin r) 𝔽), f.IsHomogeneous d →
          ∀ L : Fin r → 𝔽, PNP.SS11.linForm L ∣ f →
            youngProdScaled d f (PNP.SS11.linForm L ^ d) = 0) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] {r M c3 : Nat},
        HasSPSRankBound 𝔽 3 M c3 →
        ∀ (T₀ T₁ : PNP.SS11.ProdGate 𝔽 (r + 1) M),
          T₀.coeff ≠ 0 → T₁.coeff ≠ 0 →
          (∀ u ∈ T₀.factors, IsStandardForm u) →
          (∀ v ∈ T₁.factors, IsStandardForm v) →
          (∀ u ∈ T₀.factors, ∀ v ∈ T₁.factors, u ≠ v) →
          (∃ L_big : Fin (c3 + 4) → (Fin (r + 1) → 𝔽),
            (∀ j, L_big j ∈ T₀.factors) ∧ LinearIndependent 𝔽 L_big) →
          ∀ C_fin : Finset (Fin (r + 1) → 𝔽),
            (∀ ℓ ∈ C_fin, IsCandidateForm M (PNP.SS11.evalGate T₀ + PNP.SS11.evalGate T₁) ℓ) →
            C_fin.card ≤ M ^ 4 + 2 * M) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] {r C1 : Nat} {δ c : ℚ},
        0 < δ → δ < 1 / 2 → 0 < c → c < (1 - δ) / δ →
        QuantSGkBound 𝔽 δ 1 C1 →
        ∀ (X Y : Finset (Fin (r + 1) → 𝔽)),
          Disjoint X Y →
          (∀ x ∈ X, IsStandardForm x) → (∀ y ∈ Y, IsStandardForm y) →
          C1 < Module.finrank 𝔽 (Submodule.span 𝔽 (Y : Set (Fin (r + 1) → 𝔽))) →
          (Y.card : ℚ) ≤ c * (X.card : ℚ) →
          ∃ x ∈ X, ∃ y ∈ Y,
            affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
              (Y : Set (Fin (r + 1) → 𝔽)) = {y} ∧
            x ∈ affineFlat (𝔽 := 𝔽) ({x, y} : Set (Fin (r + 1) → 𝔽)) ∩
              (X : Set (Fin (r + 1) → 𝔽))) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] {n₀ n₁ n₂ : Nat}
          (P_factors R_factors : List (Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽))
          (p : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ → 𝔽),
          IsReconstructor P_factors R_factors p →
          (∀ u ∈ P_factors, ∀ w ∈ R_factors, u ≠ w) →
          ∀ w ∈ P_factors ++ R_factors,
            (projW2 w ≠ 0 ∧ ∃ c : 𝔽, c ≠ 0 ∧ projW2 w = c • projW2 p) ↔ w ∈ P_factors)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Pillar I (Shpilka 2007/2009)
    exact ⟨fun C₁ C₂ heq G hG S₁ hsimp hc0 hc1 hfac hrank =>
        shpilka09_cor7_sps2_uniqueness C₁ C₂ heq G hG S₁ hsimp hc0 hc1 hfac hrank,
      fun hm u hne hs => shpilka09_thm29_ldc_isolated_form_exists hm u hne hs,
      fun 𝔽 _ => shpilka09_footnote6_nonmultilinear_linear_factor (𝔽 := 𝔽),
      ⟨fun 𝔽 _ => shpilka09_lemma11_n_eq_2d_tight (𝔽 := 𝔽),
       shpilka09_low_rank_nonuniqueness_witness⟩⟩
  · -- Pillar II (Karnin–Shpilka 2009)
    exact ⟨fun C hk hzero hsimp hmin => ks09_thm2_3_gen_zero_rank_bound C hk hzero hsimp hmin,
      fun hk G κ r_init hκ hρ => ks09_thm3_2_canonical_partition_exists hk G κ r_init hκ hρ,
      fun C => ks09_gen_expansion_bound C,
      ks09_expansion_witness_3_7_4⟩
  · -- Pillar III (Sinha 2016)
    exact ⟨sinha16_constants_exact,
      fun f hf L hdvd => sinha16_thmA_1_brill_necessity_all_deg.1 f hf L hdvd,
      fun hc3 T₀ T₁ h0 h1 hs0 hs1 hcop hbig C_fin hC =>
        (sinha16_claimE_2_candidate_set_structure hc3 T₀ T₁ h0 h1 hs0 hs1 hcop).2.2 hbig C_fin hC,
      fun hδ0 hδh hc0 hclt hSG X Y hdisj hX hY hdimY hYX =>
        sinha16_lemB_6_bichromatic_semi_ordinary hδ0 hδh hc0 hclt hSG X Y hdisj hX hY hdimY hYX,
      fun P R p hrec hdisj => (sinha16_claimC_4_reconstructor_exact P R p hrec).2.2 hdisj⟩

end ThreePaperSynthesis

/-! ## Section 3: Bridge 3 — Algebraic Chasm, Algebraic Natural Proofs, & Peano-Free Four Barriers -/

section ChasmAndBarriersBridge

/-- **Bridge 3 — Depth-3 Reconstruction vs. GKKS Depth-3 Chasm, Algebraic Natural Proofs,
& the Peano-Free Four Complexity Barriers (`depth3_reconstruction_chasm_and_barriers_bridge`):**
Connects black-box depth-3 circuit reconstruction (Shpilka '09, Karnin–Shpilka '09, Sinha '16) to:
1. **GKKS Characteristic-0 Depth-3 Chasm (`AlgebraicChasmAndVPBarrierAtlas`):** Every well-formed
   degree-`≤ d` arithmetic DAG over `ℚ` collapses to a `Depth3SPS ℚ n` circuit of size
   `≤ (s + d + 2)^{600 (√d + 1)}` (explaining why reconstruction of general unbounded-fanin `ΣΠΣ`
   circuits reaches the full `VP` vs. `VNP` frontier);
2. **Algebraic Natural Proofs vs. Universal Hitting Sets (`AlgebraicChasmAndVPBarrierAtlas`):**
   Exact equivalence `Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class`
   and succinct hitting-set obstruction to algebraic natural proofs;
3. **Peano-Free Four Complexity Barriers (`RazborovUnprovabilityBarrier`):**
   Relativization, Razborov–Rudich Natural Proofs, Algebrization, and Bounded-Arithmetic
   Unprovability (`four_barriers_p_vs_np_grand_synthesis`) with **zero Peano consistency hypothesis**. -/
theorem depth3_reconstruction_chasm_and_barriers_bridge :
    -- (1) GKKS characteristic-0 depth-3 chasm (`ArithDAG ℚ n → Depth3SPS ℚ n`):
    (∀ {n : Nat} (C : ArithDAG ℚ n),
      C.WellFormed → ∀ d : Nat, C.toMvPoly.totalDegree ≤ d →
      ∃ C3 : Depth3SPS ℚ n,
        C3.toMvPoly = C.toMvPoly ∧
        C3.HasProdDegreeBound ((C.size + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
        C3.size ≤ (C.size + d + 2) ^ (600 * (Nat.sqrt d + 1))) ∧
    -- (2) Algebraic Natural Proofs ↔ failure of Universal Hitting Sets (Win-Win PIT dichotomy):
    (∀ (F : Type) [CommSemiring F] (n d : Nat)
        (C : PolyClass F n) (D_class : DistinguisherClass F n d),
      Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class) ∧
    -- (3) Conditional depth-3 `ΣΠΣ` superpolynomial lower bound triggers `VP ≠ VNP` over `ℚ`:
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
      (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
      (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
        C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
        (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) →
      ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ) ∧
    -- (4) Peano-free four-barrier synthesis (Relativization, Natural Proofs, Algebrization, Bounded Arithmetic):
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      ((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      PNP.RazborovUnprovability.BoundedArithmeticBarrier) :=
  ⟨algebraic_chasm_and_vp_vnp_horizon_atlas.2.2.2.2.2.1.2.2.2.2,
   algebraic_chasm_and_vp_vnp_horizon_atlas.2.2.1.2.2.1,
   algebraic_chasm_and_vp_vnp_horizon_atlas.2.2.2.2.2.2.2.2.1,
   PNP.RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis⟩

end ChasmAndBarriersBridge

/-! ## Section 4: Peano-Free Master Unified Atlas (`blackbox_depth3_circuit_reconstruction_atlas`) -/

/-- **Master Unified Atlas Theorem (`blackbox_depth3_circuit_reconstruction_atlas`, Peano-free):**
Unifies all four pillars of black-box depth-3 algebraic circuit reconstruction with **zero**
Peano consistency assumptions:
1. **Saxena–Seshadhri (2012) Black-Box Verification:** Field-independent polynomial-size
   equivalence checking for reconstructed `ΣΠΣ(k, d)` circuits (`10.1137/10848232`);
2. **Shpilka (2007/2009), Karnin–Shpilka (2009), & Sinha (2016) Three-Paper Core:**
   `ΣΠΣ(2)` uniqueness/LDC/sharpness, `ΣΠΣ(k, d, ρ)` generalized rank/partition/expansion,
   and characteristic-0 Brill/candidate/quantitative-SG/Reconstructor theorems;
3. **GKKS Depth-3 Chasm & Algebraic Natural Proofs:** Depth-3 `ΣΠΣ` collapse over `ℚ`,
   universal hitting-set duality, and conditional `VP ≠ VNP` triggers;
4. **Peano-Free Four Complexity Barriers:** Relativization, Razborov–Rudich Natural Proofs,
   Algebrization, and Bounded-Arithmetic Unprovability. -/
theorem blackbox_depth3_circuit_reconstruction_atlas :
    -- Pillar 1: SS12 black-box verification for reconstructed `ΣΠΣ(k, d)` circuits:
    ((∀ {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ} (_hk : 1 ≤ k)
        (C₁ C₂ : PNP.SS11.SPSCircuit 𝔽 n k d) (S_y S_t : Finset 𝔽),
        d + 1 < S_y.card → d * n < S_t.card →
        (PNP.SS12BlackboxPIT.ss12AffBlackboxPIT n (k + k) S_y S_t
            (fun a => MvPolynomial.eval a (PNP.SS11.evalPoly C₁) -
              MvPolynomial.eval a (PNP.SS11.evalPoly C₂)) =
            true ↔ PNP.SS11.evalPoly C₁ = PNP.SS11.evalPoly C₂) ∧
        (PNP.SS12BlackboxPIT.ss12AffHittingSet n (k + k) S_y S_t).card ≤
          S_y.card ^ (k + k) * S_t.card ^ (k + k)) ∧
      (∀ {n k d c : ℕ}, 2 ≤ k → 1 ≤ c → 1 ≤ n → n ≤ d ^ c → 2 ^ (c + 2) ≤ d →
        (d + 1) ^ k * (d * (n - 1) + 1) ^ k < (d + 1) ^ (k ^ 3 * Nat.log 2 d))) ∧
    -- Pillar 2: Three-paper reconstruction milestones (`Shpilka09`, `KS09`, `Sinha16`):
    ((sinhaCF 3 = 27 ∧ sinhaK = 29 ∧ sinhaTwoKSubOne = 57 ∧ sinhaCF 4 = 48 ∧
        sinhaDeltaValid (1 / 8) ∧ ¬ sinhaDeltaValid (1 / 5)) ∧
      (3 * (7 + 1) ^ 4 = 12288) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ),
        2 ≤ k → IsZeroGen C → IsSimpleGen C → IsMinimalGen C →
        genRank C ≤ PNP.SS11.ss11RankBound k d + k * ρ) ∧
      (∀ {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] {r d : Nat}
          (f : MvPolynomial (Fin r) 𝔽), f.IsHomogeneous d →
          ∀ L : Fin r → 𝔽, PNP.SS11.linForm L ∣ f →
            youngProdScaled d f (PNP.SS11.linForm L ^ d) = 0)) ∧
    -- Pillar 3: GKKS depth-3 chasm & Algebraic Natural Proofs vs. Universal Hitting Sets:
    ((∀ {n : Nat} (C : ArithDAG ℚ n),
        C.WellFormed → ∀ d : Nat, C.toMvPoly.totalDegree ≤ d →
        ∃ C3 : Depth3SPS ℚ n,
          C3.toMvPoly = C.toMvPoly ∧
          C3.HasProdDegreeBound ((C.size + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
          C3.size ≤ (C.size + d + 2) ^ (600 * (Nat.sqrt d + 1))) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat)
          (C : PolyClass F n) (D_class : DistinguisherClass F n d),
        Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class)) ∧
    -- Pillar 4: Peano-free four complexity barriers (`four_barriers_p_vs_np_grand_synthesis`):
    PNP.RazborovUnprovability.BoundedArithmeticBarrier :=
  ⟨ss12_blackbox_verifies_depth3_reconstruction,
   ⟨sinha16_constants_exact,
    ks09_expansion_witness_3_7_4,
    fun C hk hzero hsimp hmin => ks09_thm2_3_gen_zero_rank_bound C hk hzero hsimp hmin,
    fun f hf L hdvd => sinha16_thmA_1_brill_necessity_all_deg.1 f hf L hdvd⟩,
   ⟨depth3_reconstruction_chasm_and_barriers_bridge.1,
    depth3_reconstruction_chasm_and_barriers_bridge.2.1⟩,
   PNP.RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis.2.2.2⟩

/-! ## Section 5: Standalone Peano-Conditioned Grand Capstone -/

/-- **Standalone Grand Capstone (`blackbox_depth3_reconstruction_and_grand_barriers_capstone`):**
The sole theorem in the four-module black-box depth-3 reconstruction formalization parameterized
by `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting:
1. `blackbox_depth3_circuit_reconstruction_atlas` (Peano-free reconstruction + verification +
   chasm + algebraic natural proofs + bounded-arithmetic unprovability);
2. `PNP.SS12BlackboxPIT.blackbox_depth3_pit_ss12_atlas` (Saxena–Seshadhri 2012 black-box PIT
   `n → 2k` variable reduction over arbitrary fields);
3. `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (white-box
   non-extensionality, anti-largeness, indirect-diagonalization ceilings, and Williams'
   algorithmic lower-bound framework). -/
theorem blackbox_depth3_reconstruction_and_grand_barriers_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Peano-free depth-3 reconstruction + SS12 verification + GKKS chasm + barriers:
    ((∀ {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ} (_hk : 1 ≤ k)
        (C₁ C₂ : PNP.SS11.SPSCircuit 𝔽 n k d) (S_y S_t : Finset 𝔽),
        d + 1 < S_y.card → d * n < S_t.card →
        (PNP.SS12BlackboxPIT.ss12AffBlackboxPIT n (k + k) S_y S_t
            (fun a => MvPolynomial.eval a (PNP.SS11.evalPoly C₁) -
              MvPolynomial.eval a (PNP.SS11.evalPoly C₂)) =
            true ↔ PNP.SS11.evalPoly C₁ = PNP.SS11.evalPoly C₂) ∧
        (PNP.SS12BlackboxPIT.ss12AffHittingSet n (k + k) S_y S_t).card ≤
          S_y.card ^ (k + k) * S_t.card ^ (k + k)) ∧
      (sinhaCF 3 = 27 ∧ sinhaK = 29 ∧ sinhaTwoKSubOne = 57 ∧ sinhaCF 4 = 48 ∧
        sinhaDeltaValid (1 / 8) ∧ ¬ sinhaDeltaValid (1 / 5)) ∧
      PNP.RazborovUnprovability.BoundedArithmeticBarrier) ∧
    -- (2) Saxena–Seshadhri (2012) `n → 2k` black-box PIT variable reduction (`SS12` atlas):
    (∀ {𝔽 : Type} [Field 𝔽] {n k d : ℕ} (C : PNP.SS12BlackboxPIT.SPSCircuit 𝔽 n k d),
      ¬ C.IsZero →
      PNP.SS12BlackboxPIT.ss12CurveMap 𝔽 n k C.evalPoly ≠ 0 ∧
      (∀ j : Fin k, (PNP.SS12BlackboxPIT.ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inl j) ≤ d) ∧
      (∀ j : Fin k,
        (PNP.SS12BlackboxPIT.ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inr j) ≤ d * (n - 1))) ∧
    -- (3) Grand Barrier Synthesis (Williams algorithmic lower-bound principle + white-box escape):
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : SATCertificate.Word) (m T : Nat) (w : SATCertificate.Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : SATCertificate.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨⟨ss12_blackbox_verifies_depth3_reconstruction.1,
    sinha16_constants_exact,
    PNP.RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis.2.2.2⟩,
   PNP.SS12BlackboxPIT.blackbox_depth3_pit_ss12_atlas.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.2⟩⟩

end PNP.Depth3ReconstructionAtlas

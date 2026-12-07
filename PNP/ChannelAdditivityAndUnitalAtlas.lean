/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProductStateSwapTestQMA2Core
import PNP.QuantumPinskerSDPEntropyCore
import PNP.HarrowMontanaroQMA2EquivTheorem
import PNP.BrandaoHarrowLocalDeFinettiCore
import PNP.UnentangledProofsAndDeFinettiAtlas
import PNP.GrandBarrierSynthesis
import PNP.Shor04ChannelAdditivityEquivCore
import PNP.HaydenWinterRenyiViolationCore
import PNP.Hastings09MOECounterexampleTheorem

/-!
# Channel Additivity, Unital Qubit (`d = 2`), Depolarizing Channels, & Quantum Complexity Atlas

This atlas module unifies the quantum channel additivity suite (`Shor04ChannelAdditivityEquivCore`,
`HaydenWinterRenyiViolationCore`, and `Hastings09MOECounterexampleTheorem`) with:

1. **King (2002) Unital Qubit (`d = 2`) Channel Multiplicativity & Strict `d = 2` vs `d = 3` Guard
   (`Section 1`):**
   - Formalizes `IsUnitalChannel` (`∑ K_i K_iᴴ = 1`) and qubit-specific `IsQubitUnitalChannel`
     (strictly `d = 2`), constructing Pauli channels `pauliUnitalChannel w` and proving they are
     unital CPTP maps (`pauliUnitalChannel_isQubitUnital`).
   - Enforces the mandatory dimension separation `d = 2` vs `d = 3`: proves `wernerHolevo3` is
     unital at `d = 3` (`wernerHolevo3_is_unital`) yet violates `p = 5` multiplicativity
     (`king02_qubit_guard_vs_d3_wernerHolevo`), contrasting King (*J. Math. Phys.* 43:4641–4653,
     2002, `doi:10.1063/1.1500791`) qubit multiplicativity (`King02QubitUnitalPGe1Hyp`).
2. **King (2003) Quantum Depolarizing Channel Capacity & Additivity (`Section 2`):**
   - Constructs `depolarizingChannel d hd q hq0 hq1` (`Δ_{d,q}(ρ) = q ρ + (1 - q) I_d / d`) as a
     CPTP Weyl-twirl Kraus channel, proving exact pure-state output spectrum, constant `S_min` and
     `S_p^{min}`, exact Holevo capacity `χ(Δ_{d,q}) = log d - S_min(Δ_{d,q})`
     (`king03_depolarizing_single_copy_capacity`), and unconditional Holevo additivity from `S_min`
     additivity (`king03_depolarizing_holevo_add_of_moe_add`, King *IEEE Trans. Inf. Theory*
     49(1):221–229, 2003, `doi:10.1109/TIT.2002.806153`).
3. **Unified Unconditional Atlas & `decide` Witness Aggregation (`Section 3`):**
   - Bridges Shor (*Commun. Math. Phys.* '04, `doi:10.1007/s00220-004-1071-1`), Hayden–Winter
     (*Commun. Math. Phys.* '08, `doi:10.1007/s00220-008-0624-0`), Hastings (*Nature Physics* '09,
     `doi:10.1038/nphys1224`), King '02/'03, `QuantumPinskerSDPEntropyCore`,
     `HarrowMontanaroQMA2EquivTheorem`, `BrandaoHarrowLocalDeFinettiCore`, and
     `UnentangledProofsAndDeFinettiAtlas` completely unconditionally (`0` Peano assumptions).
4. **Strictly Isolated Peano-Conditional Grand-Barrier Capstone (`Section 4`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `channel_additivity_and_grand_barrier_capstone`, connecting the channel additivity atlas to
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior-Art Attribution

Related Lean 4 quantum information developments are explicitly credited without duplication:
- `https://github.com/LionSR/QICLean` (`ParallelTransposeDepolarizing.lean`, `Superactivation.lean`,
  `DistillationNonadditivity.lean`, `TensorAdditivity.lean`);
- `https://github.com/google-deepmind/formal-papers` (`InformationTheory/ChannelCapacity/Holevo.lean`,
  `Quantum/Entropy/Holevo.lean`);
- `https://github.com/cslib-community/cslib-frontier` (`QuantumHolevo.lean`).
-/

set_option autoImplicit false

namespace PNP.ChannelAdditivityAndUnitalAtlas

open scoped BigOperators ComplexConjugate ComplexOrder
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Finset Matrix
open PNP.ProductStateSwapTestQMA2Core
open PNP.QuantumPinskerSDPEntropyCore
open PNP.HarrowMontanaroQMA2EquivTheorem
open PNP.BrandaoHarrowLocalDeFinettiCore
open PNP.UnentangledProofsAndDeFinettiAtlas
open PNP.GrandBarrierSynthesis
open PNP.Shor04ChannelAdditivityEquivCore
open PNP.HaydenWinterRenyiViolationCore
open PNP.Hastings09MOECounterexampleTheorem

attribute [-instance] PNP.TreeCPDensityCore.instDecEqFinFun

/-! ## Section 1: King (2002) Unital Qubit (`d = 2` Guard) vs. `d = 3` Werner–Holevo `W_3` -/

/-- Unitality predicate for a square finite-dimensional CPTP channel on `Fin d`: `∑ g, K_g K_gᴴ = 1`. -/
def IsUnitalChannel {d : Nat} (_hd : 0 < d) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (Φ : KrausChannel (Fin d) (Fin d) γ) : Prop :=
  ∑ g : γ, Φ.K g * (Φ.K g)ᴴ = 1

/-- Every unital Kraus channel fixes the maximally mixed state `I_d / d`. -/
theorem isUnitalChannel_apply_maxMixed {d : Nat} (hd : 0 < d) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (Φ : KrausChannel (Fin d) (Fin d) γ) (hun : IsUnitalChannel hd Φ) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    Φ.apply (maxMixedDensity (Fin d)) = maxMixedDensity (Fin d) := by
  let _inst : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply densityMat_ext
  simp only [KrausChannel.apply, maxMixedDensity, Fintype.card_fin, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, ← Finset.smul_sum]
  rw [hun]

/-- Strictly `d = 2` qubit unital channel predicate (`King '02`, Theorem 1 domain). -/
def IsQubitUnitalChannel {γ : Type*} [Fintype γ] [DecidableEq γ]
    (Φ : KrausChannel (Fin 2) (Fin 2) γ) : Prop :=
  IsUnitalChannel (by omega : 0 < 2) Φ

/-- Pauli unitary family `I, X, Y, Z` indexed by `Fin 4`. -/
noncomputable def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![(1 : ℂ), 0; 0, 1]
  | 1 => !![(0 : ℂ), 1; 1, 0]
  | 2 => !![(0 : ℂ), -Complex.I; Complex.I, 0]
  | 3 => !![(1 : ℂ), 0; 0, -1]

/-- Every Pauli matrix `I, X, Y, Z` is unitary (`σᴴ σ = 1` and `σ σᴴ = 1`). -/
theorem pauliMat_unitary (i : Fin 4) :
    (pauliMat i)ᴴ * pauliMat i = 1 ∧ pauliMat i * (pauliMat i)ᴴ = 1 := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Qubit Pauli-mixture channel `Φ_w(ρ) = ∑_{i=0}^3 w_i σ_i ρ σ_iᴴ` on `Fin 2`. -/
noncomputable def pauliUnitalChannel (w : ProbDist 4) : KrausChannel (Fin 2) (Fin 2) (Fin 4) :=
  randomUnitaryChannel w pauliMat (fun i => (pauliMat_unitary i).1)

/-- Every Pauli-mixture qubit channel is strictly `d = 2` unital (`IsQubitUnitalChannel`). -/
theorem pauliUnitalChannel_isQubitUnital (w : ProbDist 4) :
    IsQubitUnitalChannel (pauliUnitalChannel w) := by
  unfold IsQubitUnitalChannel IsUnitalChannel pauliUnitalChannel randomUnitaryChannel
  have hterm : ∀ i : Fin 4,
      ((Real.sqrt (w.val i) : ℂ) • pauliMat i) * ((Real.sqrt (w.val i) : ℂ) • pauliMat i)ᴴ =
        (w.val i : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun i => by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (pauliMat_unitary i).2]
    have hsq : (Real.sqrt (w.val i) : ℂ) * star (Real.sqrt (w.val i) : ℂ) = (w.val i : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (w.nonneg i)
    rw [hsq]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, w.sum_one, Complex.ofReal_one, one_smul]

/-- **King (2002) Qubit Unital Multiplicativity Principle (`King02QubitUnitalPGe1Hyp`):**
For every pair of `d = 2` unital qubit channels `(Φ₁, Φ₂)`, minimum output von Neumann entropy
(`p = 1`) and all order-`p > 1` Rényi minimum output entropies are additive across `Φ₁ ⊗ Φ₂`. -/
def King02QubitUnitalPGe1Hyp : Prop :=
  ∀ {γ₁ γ₂ : Type} [Fintype γ₁] [Fintype γ₂] [DecidableEq γ₁] [DecidableEq γ₂]
    (Φ₁ : KrausChannel (Fin 2) (Fin 2) γ₁) (Φ₂ : KrausChannel (Fin 2) (Fin 2) γ₂),
    IsQubitUnitalChannel Φ₁ → IsQubitUnitalChannel Φ₂ →
    minOutputEntropy (Φ₁.tensor Φ₂) = minOutputEntropy Φ₁ + minOutputEntropy Φ₂ ∧
      ∀ {p : ℝ}, 1 < p → minRenyiOutputEntropy (Φ₁.tensor Φ₂) p =
        minRenyiOutputEntropy Φ₁ p + minRenyiOutputEntropy Φ₂ p

/-- The `d = 3` Werner–Holevo channel `W_3` is unital (`∑ g, K_g K_gᴴ = 1`). -/
theorem wernerHolevo3_is_unital : IsUnitalChannel (by omega : 0 < 3) wernerHolevo3 := by
  unfold IsUnitalChannel wernerHolevo3 wh3Kraus
  ext a b
  have hterm : ∀ g : Fin 3,
      ((Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0) *
        (Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0)ᴴ) =
        (Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0)ᴴ *
        (Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0) :=
    fun g => by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      fin_cases g <;> fin_cases i <;> fin_cases j <;> simp
  have hsum_k : ∑ g : Fin 3, (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun x y : Fin 3 =>
        if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun x y : Fin 3 =>
        if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0)ᴴ = 1 := by
    have hpt : ∀ g : Fin 3,
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0)ᴴ =
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0)ᴴ *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun x y : Fin 3 =>
          if x = g + 1 ∧ y = g + 2 then (1 : ℂ) else if x = g + 2 ∧ y = g + 1 then (-1 : ℂ) else 0) :=
      fun g => by
        rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, smul_smul, mul_comm (star _), hterm g]
    simp_rw [hpt]; exact wernerHolevo3.complete
  exact congrFun (congrFun hsum_k a) b

/-- **Mandatory `d = 2` vs. `d = 3` Unital Dimension Guard (`king02_qubit_guard_vs_d3_wernerHolevo`):**
Strictly confines King (2002) unital multiplicativity to `d = 2` qubit channels (`2 ≠ 3`), proving:
1. Every Pauli channel `pauliUnitalChannel w` is unital at `d = 2`;
2. `wernerHolevo3` is unital at `d = 3` (`W_3(I_3/3) = I_3/3`) yet violates Rényi multiplicativity
   for all `p ≥ 5` (`p = 5` witness `43 / 10368 > 1 / 256`);
3. Under `King02QubitUnitalPGe1Hyp`, all `d = 2` unital channels are additive for `p = 1` and `p > 1`. -/
theorem king02_qubit_guard_vs_d3_wernerHolevo :
    ((2 : Nat) ≠ 3) ∧
    (∀ w : ProbDist 4, IsQubitUnitalChannel (pauliUnitalChannel w)) ∧
    (IsUnitalChannel (by omega : 0 < 3) wernerHolevo3 ∧
      wernerHolevo3.apply (maxMixedDensity (Fin 3)) = maxMixedDensity (Fin 3) ∧
      ∀ {p : ℝ}, 5 ≤ p →
        minRenyiOutputEntropy (wernerHolevo3.tensor wernerHolevo3) p <
          2 * minRenyiOutputEntropy wernerHolevo3 p) ∧
    (King02QubitUnitalPGe1Hyp →
      ∀ {γ₁ γ₂ : Type} [Fintype γ₁] [Fintype γ₂] [DecidableEq γ₁] [DecidableEq γ₂]
        (Φ₁ : KrausChannel (Fin 2) (Fin 2) γ₁) (Φ₂ : KrausChannel (Fin 2) (Fin 2) γ₂),
        IsQubitUnitalChannel Φ₁ → IsQubitUnitalChannel Φ₂ →
        minOutputEntropy (Φ₁.tensor Φ₂) = minOutputEntropy Φ₁ + minOutputEntropy Φ₂) :=
  ⟨by decide,
   pauliUnitalChannel_isQubitUnital,
   ⟨wernerHolevo3_is_unital, wernerHolevo3_unital, wernerHolevo3_renyi_violation_witnesses.2.2⟩,
   (by intro hK _ _ _ _ _ _ Φ₁ Φ₂ h1 h2; exact (hK Φ₁ Φ₂ h1 h2).1)⟩

/-! ## Section 2: King (2003) Quantum Depolarizing Channel Capacity & Additivity -/

/-- Kraus realization of the `d`-dimensional quantum depolarizing channel
`Δ_{d,q}(ρ) = q ρ + (1 - q) (I_d / d)` for `0 < d` and `0 ≤ q ≤ 1`. -/
noncomputable def depolarizingChannel (d : Nat) (hd : 0 < d) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    KrausChannel (Fin d) (Fin d) (Option (Fin d × Fin d)) where
  K := fun opt =>
    letI : NeZero d := ⟨hd.ne'⟩
    match opt with
    | none => (Real.sqrt q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    | some (a, b) => (Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) • weylOp d a b
  complete := by
    let _inst : NeZero d := ⟨hd.ne'⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hnone : ((Real.sqrt q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ *
        ((Real.sqrt q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        (q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_one, Matrix.one_mul]
      have hsq : star (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt hq0
      rw [hsq]
    have hsome : ∀ a b : Fin d,
        (((Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) • weylOp d a b)ᴴ *
          ((Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) • weylOp d a b)) =
        (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := fun a b => by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (weylOp_unitary d a b).1]
      have hsq : star (Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) *
            (Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) =
          (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]; norm_cast
        exact Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr hq1) (Nat.cast_nonneg (d ^ 2)))
      rw [hsq]
    simp_rw [hsome, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hnone, ← add_smul]
    have hc : (q : ℂ) + ((d : ℂ) * ((d : ℂ) * (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ))) = 1 := by
      push_cast; field_simp [hd_pos.ne']; ring
    rw [hc, one_smul]

/-- Exact depolarizing action `Δ_{d,q}(ρ) = q ρ + (1 - q) (I_d / d)`. -/
theorem depolarizingChannel_apply {d : Nat} (hd : 0 < d) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ρ : DensityMat (Fin d)) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    ((depolarizingChannel d hd q hq0 hq1).apply ρ).mat =
      (q : ℂ) • ρ.mat + (1 - q : ℂ) • (maxMixedDensity (Fin d)).mat := by
  let _instN : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _inst : NeZero d := ⟨hd.ne'⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simp only [depolarizingChannel, KrausChannel.apply, Fintype.sum_option, Fintype.sum_prod_type]
  have hnone : ((Real.sqrt q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * ρ.mat *
      ((Real.sqrt q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = (q : ℂ) • ρ.mat := by
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hsq : star (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt hq0
    rw [hsq]
  have hsome : ∀ a b : Fin d,
      ((Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) • weylOp d a b) * ρ.mat *
        ((Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) • weylOp d a b)ᴴ =
      (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) • (weylOp d a b * ρ.mat * (weylOp d a b)ᴴ) := fun a b => by
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    have hsq : star (Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) *
          (Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) =
        (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; norm_cast
      exact Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr hq1) (Nat.cast_nonneg (d ^ 2)))
    rw [hsq]
  simp_rw [hsome, ← Finset.smul_sum]
  have htw := weylTwirl_matrix_identity d hd ρ.mat
  rw [ρ.trace_one, one_div] at htw
  have hmix : (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) •
        ∑ a : Fin d, ∑ b : Fin d, weylOp d a b * ρ.mat * (weylOp d a b)ᴴ =
      (1 - q : ℂ) • (maxMixedDensity (Fin d)).mat := by
    calc (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) •
          ∑ a : Fin d, ∑ b : Fin d, weylOp d a b * ρ.mat * (weylOp d a b)ᴴ
        = (1 - q : ℂ) • ((1 / ((d : ℂ) ^ 2)) •
            ∑ a : Fin d, ∑ b : Fin d, weylOp d a b * ρ.mat * (weylOp d a b)ᴴ) := by
            rw [smul_smul]; congr 1; push_cast; ring
      _ = (1 - q : ℂ) • ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by rw [one_div, htw]
      _ = (1 - q : ℂ) • (maxMixedDensity (Fin d)).mat := by
            simp [maxMixedDensity, Fintype.card_fin]
  rw [hnone, hmix]

/-- Every quantum depolarizing channel `Δ_{d,q}` is unital (`IsUnitalChannel`). -/
theorem depolarizingChannel_isUnital {d : Nat} (hd : 0 < d) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsUnitalChannel hd (depolarizingChannel d hd q hq0 hq1) := by
  let _inst : NeZero d := ⟨hd.ne'⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold IsUnitalChannel depolarizingChannel
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hnone : ((Real.sqrt q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
      ((Real.sqrt q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ =
      (q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.conjTranspose_one, Matrix.mul_one]
    have hsq : star (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt hq0
    rw [hsq]
  have hsome : ∀ a b : Fin d,
      ((Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) • weylOp d a b) *
        ((Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) • weylOp d a b)ᴴ =
      (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := fun a b => by
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, (weylOp_unitary d a b).2]
    have hsq : star (Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) *
          (Real.sqrt ((1 - q) / ((d : ℝ) ^ 2)) : ℂ) =
        (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; norm_cast
      exact Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr hq1) (Nat.cast_nonneg (d ^ 2)))
    rw [hsq]
  simp_rw [hsome, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [hnone, ← add_smul]
  have hc : (q : ℂ) + ((d : ℂ) * ((d : ℂ) * (((1 - q) / ((d : ℝ) ^ 2) : ℝ) : ℂ))) = 1 := by
    push_cast; field_simp [hd_pos.ne']; ring
  rw [hc, one_smul]

private theorem depolarizingChannel_pure_spectral_sum {d : Nat} (hd : 0 < d)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ψ : Fin d → ℂ) (hψ : IsUnitState ψ) (f : ℝ → ℝ) :
    let Φ := depolarizingChannel d hd q hq0 hq1
    ∑ i : Fin d, f ((Φ.apply (pureDensity ψ hψ)).psd.isHermitian.eigenvalues i) =
      f (q + (1 - q) / (d : ℝ)) + ((d - 1 : Nat) : ℝ) * f ((1 - q) / (d : ℝ)) := by
  let _instN : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let Φ := depolarizingChannel d hd q hq0 hq1
  let P := pureDensity ψ hψ
  let hP := P.psd.isHermitian
  let v := hermEigVec hP
  let μ := hP.eigenvalues
  have hP_sq : P.mat * P.mat = P.mat := by
    ext a₁ a₂; simp only [P, pureDensity, Matrix.mul_apply, Matrix.of_apply, ← Complex.star_def]
    have hs : (∑ x : Fin d, ψ a₁ * star (ψ x) * (ψ x * star (ψ a₂))) =
        (ψ a₁ * star (ψ a₂)) * ∑ x : Fin d, star (ψ x) * ψ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h1 : ∑ x : Fin d, star (ψ x) * ψ x = 1 := by
      have hn : (∑ x : Fin d, star (ψ x) * ψ x) = (stateNormSq ψ : ℂ) := by
        unfold stateNormSq; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun _ _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hn, hψ, Complex.ofReal_one]
    rw [hs, h1, mul_one]
  have hμ01 : ∀ i : Fin d, μ i = 0 ∨ μ i = 1 := fun i => by
    have hv := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => star (v i) ⬝ᵥ (M *ᵥ v i)) hP_sq
    have hL : star (v i) ⬝ᵥ ((P.mat * P.mat) *ᵥ v i) = ((μ i ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, herm_mulVec_eigVec hP i, Matrix.mulVec_smul,
        herm_mulVec_eigVec hP i, smul_smul, dotProduct_smul, hermEigVec_orthonormal hP i i]
      dsimp only [μ]; simp [sq]
    have hR : star (v i) ⬝ᵥ (P.mat *ᵥ v i) = ((μ i : ℝ) : ℂ) := by
      rw [herm_mulVec_eigVec hP i, dotProduct_smul, hermEigVec_orthonormal hP i i]
      dsimp only [μ]; simp
    rw [hL, hR] at hv
    have hre := congrArg Complex.re hv; simp only [Complex.ofReal_re] at hre
    have hmul : μ i * (μ i - 1) = 0 := by linarith [sq (μ i)]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum_μ : ∑ i : Fin d, μ i = 1 := density_eigenvalues_sum_one P
  have hmix : (maxMixedDensity (Fin d)).mat = ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simp [maxMixedDensity, Fintype.card_fin]
  have heig : ∀ i : Fin d, (Φ.apply P).mat *ᵥ v i =
      (((q * μ i + (1 - q) / (d : ℝ) : ℝ) : ℂ)) • v i := fun i => by
    rw [depolarizingChannel_apply hd hq0 hq1 P, hmix, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, herm_mulVec_eigVec hP i, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, smul_smul, ← add_smul]
    congr 1; push_cast; dsimp only [μ]; ring
  dsimp only
  rw [sum_eig_fn_eq_of_ortho_eigensystem (Φ.apply P) v (fun i => q * μ i + (1 - q) / (d : ℝ)) f
    (hermEigVec_orthonormal hP) (hermEigVec_complete hP) heig]
  have hpt : ∀ i : Fin d, f (q * μ i + (1 - q) / (d : ℝ)) =
      μ i * f (q + (1 - q) / (d : ℝ)) + (1 - μ i) * f ((1 - q) / (d : ℝ)) := fun i => by
    rcases hμ01 i with h0 | h1
    · rw [h0]; ring_nf
    · rw [h1]; ring_nf
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_μ]
  rw [Nat.cast_sub hd, Nat.cast_one]; ring

/-- **King (2003) Exact Single-Copy Depolarizing Capacity & Entropies (`king03_depolarizing_single_copy_capacity`):**
For every `0 < d` and `0 ≤ q ≤ 1`, `Δ_{d,q}` has constant pure-state output entropy, yielding exact
`S_min(Δ_{d,q})`, `S_p^{min}(Δ_{d,q})` (`1 < p`), and exact Holevo capacity `χ(Δ_{d,q}) = log d - S_min(Δ_{d,q})`. -/
theorem king03_depolarizing_single_copy_capacity {d : Nat} (hd : 0 < d)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let Φ := depolarizingChannel d hd q hq0 hq1
    (minOutputEntropy Φ = negMulLog (q + (1 - q) / (d : ℝ)) + ((d - 1 : Nat) : ℝ) * negMulLog ((1 - q) / (d : ℝ))) ∧
    (∀ {p : ℝ}, 1 < p → minRenyiOutputEntropy Φ p = (1 / (1 - p)) *
      Real.log ((q + (1 - q) / (d : ℝ)) ^ p + ((d - 1 : Nat) : ℝ) * ((1 - q) / (d : ℝ)) ^ p)) ∧
    (holevoCapacity Φ = Real.log (d : ℝ) - minOutputEntropy Φ) := by
  let _instN : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _inst : NeZero d := ⟨hd.ne'⟩
  let Φ := depolarizingChannel d hd q hq0 hq1
  have hS_const : ∀ (ψ : Fin d → ℂ) (hψ : IsUnitState ψ),
      vnEntropy (Φ.apply (pureDensity ψ hψ)) =
        negMulLog (q + (1 - q) / (d : ℝ)) + ((d - 1 : Nat) : ℝ) * negMulLog ((1 - q) / (d : ℝ)) :=
    fun ψ hψ => depolarizingChannel_pure_spectral_sum hd hq0 hq1 ψ hψ negMulLog
  have hSmin : minOutputEntropy Φ =
      negMulLog (q + (1 - q) / (d : ℝ)) + ((d - 1 : Nat) : ℝ) * negMulLog ((1 - q) / (d : ℝ)) := by
    refine le_antisymm ?_ (le_ciInf fun ⟨ψ, hψ⟩ => (hS_const ψ hψ).ge)
    exact (minOutputEntropy_le_pure Φ (stdUnitVec 0) (stdUnitVec_unit 0)).trans (hS_const _ _).le
  have hSp : ∀ {p : ℝ}, 1 < p → minRenyiOutputEntropy Φ p = (1 / (1 - p)) *
      Real.log ((q + (1 - q) / (d : ℝ)) ^ p + ((d - 1 : Nat) : ℝ) * ((1 - q) / (d : ℝ)) ^ p) := by
    intro p hp
    have hconst : ∀ (ψ : Fin d → ℂ) (hψ : IsUnitState ψ),
        renyiEntropy (Φ.apply (pureDensity ψ hψ)) p = (1 / (1 - p)) *
          Real.log ((q + (1 - q) / (d : ℝ)) ^ p + ((d - 1 : Nat) : ℝ) * ((1 - q) / (d : ℝ)) ^ p) := by
      intro ψ hψ; unfold renyiEntropy renyiTracePow
      rw [depolarizingChannel_pure_spectral_sum hd hq0 hq1 ψ hψ (fun t => t ^ p)]
    refine le_antisymm ?_ (le_minRenyiOutputEntropy Φ fun ψ hψ => (hconst ψ hψ).ge)
    exact (minRenyiOutputEntropy_le_pure Φ hp (stdUnitVec 0) (stdUnitVec_unit 0)).trans (hconst _ _).le
  have hchi_le : holevoCapacity Φ ≤ Real.log (d : ℝ) - minOutputEntropy Φ := by
    refine holevoCapacity_le Φ fun e => ?_
    have htop : vnEntropy (Φ.apply (mixDensity e.w e.states)) ≤ Real.log (d : ℝ) := by
      have h := vnEntropy_le_log_card (Φ.apply (mixDensity e.w e.states)); rwa [Fintype.card_fin] at h
    have hbot : minOutputEntropy Φ ≤ ∑ r : Fin e.size, e.w.val r * vnEntropy (Φ.apply (e.states r)) := by
      calc minOutputEntropy Φ = ∑ r : Fin e.size, e.w.val r * minOutputEntropy Φ := by
            rw [← Finset.sum_mul, e.w.sum_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (minOutputEntropy_le_density Φ (e.states r)) (e.w.nonneg r)
    unfold holevoQuantity; linarith
  have hchi_ge : Real.log (d : ℝ) - minOutputEntropy Φ ≤ holevoCapacity Φ := by
    let eqv := finProdFinEquiv (m := d) (n := d)
    let ψ₀ : Fin d → ℂ := stdUnitVec ⟨0, hd⟩
    let hψ₀ : IsUnitState ψ₀ := stdUnitVec_unit _
    let vecs : Fin (d * d) → (Fin d → ℂ) := fun k => weylOp d (eqv.symm k).1 (eqv.symm k).2 *ᵥ ψ₀
    have hvecs : ∀ k, IsUnitState (vecs k) := fun k => by
      unfold IsUnitState
      have hnorm : star (vecs k) ⬝ᵥ vecs k = star ψ₀ ⬝ᵥ ψ₀ := by
        dsimp only [vecs]; rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          (weylOp_unitary d _ _).1, Matrix.one_mulVec]
      have hre := congrArg Complex.re hnorm
      rw [dotProduct_re_eq_stateNormSq, dotProduct_re_eq_stateNormSq, hψ₀] at hre; exact hre
    let ens : ChannelEnsemble (Fin d) :=
      { size := d * d, size_pos := Nat.mul_pos hd hd, w := uniformDist (d * d) (Nat.mul_pos hd hd),
        states := fun k => pureDensity (vecs k) (hvecs k) }
    have hmix_in : mixDensity ens.w ens.states = maxMixedDensity (Fin d) := by
      apply densityMat_ext
      have hconj : ∀ k : Fin (d * d), (ens.states k).mat =
          weylOp d (eqv.symm k).1 (eqv.symm k).2 * (pureDensity ψ₀ hψ₀).mat *
            (weylOp d (eqv.symm k).1 (eqv.symm k).2)ᴴ := fun k => by
        ext x₁ x₂; simp only [ens, vecs, pureDensity, Matrix.of_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.star_def]
        rw [Finset.sum_mul]
        calc ∑ i, (weylOp d (eqv.symm k).1 (eqv.symm k).2 x₁ i * ψ₀ i) *
                ∑ j, starRingEnd ℂ (weylOp d (eqv.symm k).1 (eqv.symm k).2 x₂ j) *
                  starRingEnd ℂ (ψ₀ j)
            = ∑ i, ∑ j, (weylOp d (eqv.symm k).1 (eqv.symm k).2 x₁ i * ψ₀ i) *
                (starRingEnd ℂ (weylOp d (eqv.symm k).1 (eqv.symm k).2 x₂ j) *
                  starRingEnd ℂ (ψ₀ j)) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ j, ∑ i, (weylOp d (eqv.symm k).1 (eqv.symm k).2 x₁ i *
                  (ψ₀ i * starRingEnd ℂ (ψ₀ j))) *
                starRingEnd ℂ (weylOp d (eqv.symm k).1 (eqv.symm k).2 x₂ j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      unfold mixDensity
      simp_rw [hconj]
      dsimp only [ens]
      have hconst : ∀ k : Fin (d * d),
          (uniformDist (d * d) (Nat.mul_pos hd hd)).val k = 1 / ((d : ℝ) ^ 2) := fun _ => by
        simp [uniformDist]; ring
      have hcast : ((1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) = 1 / ((d : ℂ) ^ 2) := by simp
      simp_rw [hconst, hcast, ← Finset.smul_sum]
      rw [Equiv.sum_comp eqv.symm (fun c : Fin d × Fin d =>
        weylOp d c.1 c.2 * (pureDensity ψ₀ hψ₀).mat * (weylOp d c.1 c.2)ᴴ), Fintype.sum_prod_type]
      exact weylTwirl_identity d hd (pureDensity ψ₀ hψ₀)
    have hmix_out : Φ.apply (mixDensity ens.w ens.states) = maxMixedDensity (Fin d) := by
      rw [hmix_in]; exact isUnitalChannel_apply_maxMixed hd Φ (depolarizingChannel_isUnital hd hq0 hq1)
    have havg : ∑ k : Fin ens.size, ens.w.val k * vnEntropy (Φ.apply (ens.states k)) = minOutputEntropy Φ := by
      have ht : ∀ k : Fin ens.size, vnEntropy (Φ.apply (ens.states k)) = minOutputEntropy Φ := fun k => by
        simpa only [ens, hSmin] using hS_const (vecs k) (hvecs k)
      simp_rw [ht, ← Finset.sum_mul, ens.w.sum_one, one_mul]
    have hq : holevoQuantity Φ ens = Real.log (d : ℝ) - minOutputEntropy Φ := by
      unfold holevoQuantity; rw [hmix_out, vnEntropy_maxMixed, Fintype.card_fin, havg]
    exact hq ▸ le_holevoCapacity Φ ens
  exact ⟨hSmin, fun hp => hSp hp, le_antisymm hchi_le hchi_ge⟩

/-- **King (2003) Depolarizing Channel Multiplicativity Hypothesis (`King03DepolarizingAdditivityHyp`):**
Minimum output von Neumann entropy (`p = 1`) and all order-`p > 1` Rényi minimum output entropies
are additive for `Δ_{d,q} ⊗ Φ` across every finite-dimensional CPTP channel `Φ`. -/
def King03DepolarizingAdditivityHyp : Prop :=
  ∀ {d : Nat} (hd : 0 < d) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ),
    let Δ := depolarizingChannel d hd q hq0 hq1
    minOutputEntropy (Δ.tensor Φ) = minOutputEntropy Δ + minOutputEntropy Φ ∧
      ∀ {p : ℝ}, 1 < p → minRenyiOutputEntropy (Δ.tensor Φ) p =
        minRenyiOutputEntropy Δ p + minRenyiOutputEntropy Φ p

/-- **King (2003) Holevo Additivity for Depolarizing Pairs (`king03_depolarizing_holevo_add_of_moe_add`):**
Under `King03DepolarizingAdditivityHyp`, every pair of quantum depolarizing channels
`(Δ_{d₁, q₁}, Δ_{d₂, q₂})` satisfies Holevo capacity additivity `χ(Δ₁ ⊗ Δ₂) = χ(Δ₁) + χ(Δ₂)`. -/
theorem king03_depolarizing_holevo_add_of_moe_add (hK03 : King03DepolarizingAdditivityHyp)
    {d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) :
    let Δ₁ := depolarizingChannel d₁ hd₁ q₁ hq₁0 hq₁1
    let Δ₂ := depolarizingChannel d₂ hd₂ q₂ hq₂0 hq₂1
    holevoCapacity (Δ₁.tensor Δ₂) = holevoCapacity Δ₁ + holevoCapacity Δ₂ := by
  let _i1 : Nonempty (Fin d₁) := ⟨⟨0, hd₁⟩⟩
  let _i2 : Nonempty (Fin d₂) := ⟨⟨0, hd₂⟩⟩
  let Δ₁ := depolarizingChannel d₁ hd₁ q₁ hq₁0 hq₁1
  let Δ₂ := depolarizingChannel d₂ hd₂ q₂ hq₂0 hq₂1
  have hsuper := holevoCapacity_superadd Δ₁ Δ₂
  have hc1 := (king03_depolarizing_single_copy_capacity hd₁ hq₁0 hq₁1).2.2
  have hc2 := (king03_depolarizing_single_copy_capacity hd₂ hq₂0 hq₂1).2.2
  have hmoe := (hK03 hd₁ hq₁0 hq₁1 Δ₂).1
  have hsub : holevoCapacity (Δ₁.tensor Δ₂) ≤ holevoCapacity Δ₁ + holevoCapacity Δ₂ := by
    refine holevoCapacity_le (Δ₁.tensor Δ₂) fun e => ?_
    have htop : vnEntropy ((Δ₁.tensor Δ₂).apply (mixDensity e.w e.states)) ≤
        Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ) := by
      have h := vnEntropy_le_log_card ((Δ₁.tensor Δ₂).apply (mixDensity e.w e.states))
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)] at h
      exact h
    have hbot : minOutputEntropy Δ₁ + minOutputEntropy Δ₂ ≤
        ∑ r : Fin e.size, e.w.val r * vnEntropy ((Δ₁.tensor Δ₂).apply (e.states r)) := by
      rw [← hmoe]
      calc minOutputEntropy (Δ₁.tensor Δ₂)
          = ∑ r : Fin e.size, e.w.val r * minOutputEntropy (Δ₁.tensor Δ₂) := by
              rw [← Finset.sum_mul, e.w.sum_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (minOutputEntropy_le_density _ (e.states r)) (e.w.nonneg r)
    unfold holevoQuantity; linarith
  exact le_antisymm hsub hsuper

/-! ## Section 3: Concrete `decide` Witnesses & Unconditional Quantum-Channel / Barrier Atlas -/

/-- **Unified `decide` & Rational Witness Atlas (`channel_additivity_concrete_decide_witnesses`):**
Aggregates certified kernel `decide` and `ℚ` arithmetic witnesses across Werner–Holevo `p = 5`
(`43 / 10368 > 1 / 256`), Hastings `D = 2048` (`1 / 8192`), `d = 2 ≠ 3`, and the existing
`unentangled_atlas_concrete_decide_witnesses` witnesses (`QMA(2)`, `ABDFS`, `BH_LOCC`, `Pinsker`). -/
theorem channel_additivity_concrete_decide_witnesses :
    (((43 : ℚ) / 10368 > (1 : ℚ) / 256 ∧ (479 : ℚ) / 100 < 5) ∧
      (((11 : ℚ) / 2 < 11 * 1) ∧ ((1 : ℚ) / (4 * 2048) = 1 / 8192) ∧ ((2 : Nat) ≠ 3))) ∧
    ((intProdTestEval2 basisPairs2 intProd00_2 = 16 ∧
        intTrace2 basisPairs2 intMixedSep_2 = 2 ∧
        intProdTestEval2 basisPairs2 intMixedSep_2 = 10) ∧
      ((11 / 512 : ℚ) * (1 / 2) = 11 / 1024 ∧
        (2 : ℚ) ≤ 1 + 187 * (11 / 2037)) ∧
      ((1 < ratCkmrSq 2 8 64 ∧ ratBhLoccSqUpper 2 3 64 < (51 / 100 : ℚ) ^ 2) ∧
        (1 < ratCkmrSq 2 64 64 ∧ ratBhLoccSqUpper 2 6 64 < (51 / 100 : ℚ) ^ 2)) ∧
      (intDensityA4 0 0 + intDensityA4 1 1 = 4 ∧
        intDensityA4 0 0 * intDensityA4 1 1 - intDensityA4 0 1 * intDensityA4 1 0 = 2)) := by
  have hw := wernerHolevo3_renyi_violation_witnesses.2.1
  have hh := hastings_concrete_D2048_witnesses.1
  have hu := unentangled_atlas_concrete_decide_witnesses
  exact ⟨⟨hw, ⟨hh.1, hh.2.1, by decide⟩⟩,
    ⟨⟨hu.1.1, hu.1.2.1, hu.1.2.2.1⟩, ⟨hu.2.2.1.1, hu.2.2.1.2.2⟩,
      ⟨hu.2.2.2.1.1, hu.2.2.2.1.2.2⟩, ⟨hu.2.2.2.2.2.1, hu.2.2.2.2.2.2⟩⟩⟩

/-- **Unconditional Channel-Additivity & Quantum-Complexity Atlas Synthesis:**
Combines without any Peano consistency assumption:
1. Shor (2004) unconditional implications (`E_F` strong superadditivity → `χ` additivity → `S_min`
   additivity) and the conditional 4-way equivalence under `ShorConstrainedPenaltyHyp`;
2. Hayden–Winter (2008) `e = 2, k = d` `1 / 2` Bell overlap bound and deterministic `W_3` `p ≥ 5`
   Rényi violation separated from the `p = 1` `Ω_3` guard `(4 / 3) log 2 + log 3 > 2 log 2`;
3. Hastings (2009) unconditional `2 log D - (log D) / D` ceiling, `HastingsRandomUnitaryConcHyp`
   refutations of `GlobalMOEAdditivity`, `GlobalHolevoAdditivity`, `GlobalEFStrongSuperadditivity`,
   and `GlobalEFAdditivity`, plus deterministic `gram_incoherent_refutes_global_additivity`;
4. King (2002/2003) strict `d = 2` unital qubit guard vs `d = 3` unital `W_3`, exact depolarizing
   `S_min` / `χ` formulas, and depolarizing Holevo additivity;
5. Live `PNP` quantum unentangled-proof, `1`-LOCC de Finetti, and Quantum Pinsker synthesis. -/
theorem channel_additivity_and_unital_unconditional_synthesis :
    -- (1) Shor (2004) Additivity Equivalence:
    ((GlobalEFStrongSuperadditivity → GlobalEFAdditivity) ∧
      (GlobalEFStrongSuperadditivity → GlobalHolevoAdditivity) ∧
      (GlobalHolevoAdditivity → GlobalMOEAdditivity) ∧
      (ShorConstrainedPenaltyHyp →
        (GlobalMOEAdditivity ↔ GlobalHolevoAdditivity) ∧
        (GlobalHolevoAdditivity ↔ GlobalEFStrongSuperadditivity) ∧
        (GlobalEFStrongSuperadditivity ↔ GlobalEFAdditivity))) ∧
    -- (2) Hayden–Winter (2008) & W_3 p ≥ 5 Violation vs p = 1 Ω_3 Guard:
    ((∀ {d : Nat} (hd : 0 < d) (Φ : KrausChannel (Fin d) (Fin d) (Fin 2)) {p : ℝ}, 1 < p →
        (1 / 2 : ℝ) ≤ (star (bellVec d) ⬝ᵥ
            (((Φ.tensor (conjChannel Φ)).apply (bellDensity hd)).mat *ᵥ bellVec d)).re ∧
          minRenyiOutputEntropy (Φ.tensor (conjChannel Φ)) p ≤ (p / (p - 1)) * Real.log 2) ∧
      (∀ {p : ℝ}, 5 ≤ p →
        minRenyiOutputEntropy (wernerHolevo3.tensor wernerHolevo3) p <
          2 * minRenyiOutputEntropy wernerHolevo3 p) ∧
      (vnEntropy ((wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))) =
          (4 / 3 : ℝ) * Real.log 2 + Real.log 3 ∧
        2 * minOutputEntropy wernerHolevo3 <
          vnEntropy ((wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))))) ∧
    -- (3) Hastings (2009) p = 1 Counterexample & Global Additivity Refutations:
    ((∀ {N D : Nat} (_hN : 0 < N) (hD : 0 < D) (U : Fin D → Matrix (Fin N) (Fin N) ℂ)
        (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1),
        let Φ := randomUnitaryChannel (uniformDist D hD) U (fun i => (hU i).1)
        minOutputEntropy (Φ.tensor (conjChannel Φ)) ≤ 2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ)) ∧
      (HastingsRandomUnitaryConcHyp →
        ¬ GlobalMOEAdditivity ∧ ¬ GlobalHolevoAdditivity ∧ ¬ GlobalEFStrongSuperadditivity ∧
          (ShorConstrainedPenaltyHyp → ¬ GlobalEFAdditivity))) ∧
    -- (4) King (2002) d = 2 vs d = 3 Guard & King (2003) Depolarizing Additivity:
    (((2 : Nat) ≠ 3 ∧ IsUnitalChannel (by omega : 0 < 3) wernerHolevo3 ∧
        ∀ w : ProbDist 4, IsQubitUnitalChannel (pauliUnitalChannel w)) ∧
      (∀ {d : Nat} (hd : 0 < d) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
        holevoCapacity (depolarizingChannel d hd q hq0 hq1) =
          Real.log (d : ℝ) - minOutputEntropy (depolarizingChannel d hd q hq0 hq1)) ∧
      (King03DepolarizingAdditivityHyp →
        ∀ {d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
          {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1),
          let Δ₁ := depolarizingChannel d₁ hd₁ q₁ hq₁0 hq₁1
          let Δ₂ := depolarizingChannel d₂ hd₂ q₂ hq₂0 hq₂1
          holevoCapacity (Δ₁.tensor Δ₂) = holevoCapacity Δ₁ + holevoCapacity Δ₂)) ∧
    -- (5) Live Quantum QMA(2), 1-LOCC de Finetti, & Quantum Pinsker Bridges:
    ((∀ {m d : Nat}, 1 ≤ m → 1 ≤ d → ∀ {ψ : PureState m d}, IsUnitState ψ →
        productTestAcceptPure ψ ≤ 1 - (11 / 512 : ℝ) * (1 - prodOverlap ψ)) ∧
      (1 < ckmrBound 2 64 64 ∧ bhLOCCBound 2 64 64 < (51 / 100 : ℝ)) ∧
      (∀ {d : Nat} (E : RMat d) {ρ σ : SpectralState d}, QuantumAbsCont ρ σ →
        (matInner E (matSub ρ.toMatrix σ.toMatrix)) ^ 2 ≤
          2 * matFrobSq E * quantumRelEntropy ρ σ)) := by
  have hU := unentangled_proofs_and_definetti_unconditional_synthesis
  have hG := king02_qubit_guard_vs_d3_wernerHolevo
  refine ⟨⟨shor04_ef_strong_superadd_implies_ef_additivity,
      shor04_ef_strong_superadd_implies_holevo_additivity,
      shor04_holevo_additivity_implies_moe_additivity,
      shor04_global_additivity_equivalence⟩,
    ⟨fun {d} hd Φ {p} hp => hayden_winter_e2_bell_overlap_and_renyi_ub hd Φ hp,
      wernerHolevo3_renyi_violation_witnesses.2.2,
      wernerHolevo3_bell_vnEntropy_guard⟩,
    ⟨fun {N D} hN hD U hU' => hastings_two_copy_uniform_moe_ub hN hD U hU',
      fun hConc => ⟨hastings09_refutes_global_moe_additivity hConc,
        hastings09_refutes_global_holevo_additivity hConc,
        hastings09_refutes_global_ef_strong_superadditivity hConc,
        hastings09_refutes_global_ef_additivity hConc⟩⟩,
    ⟨⟨hG.1, hG.2.2.1.1, hG.2.1⟩,
      fun {d} hd {q} hq0 hq1 => (king03_depolarizing_single_copy_capacity hd hq0 hq1).2.2,
      fun hK03 {d₁ d₂} hd₁ hd₂ {q₁ q₂} hq₁0 hq₁1 hq₂0 hq₂1 =>
        king03_depolarizing_holevo_add_of_moe_add hK03 hd₁ hd₂ hq₁0 hq₁1 hq₂0 hq₂1⟩,
    ⟨hU.1.1, hU.2.2.1.1.2.2, hU.2.2.2.1⟩⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand-Barrier Capstone -/

/-- **Channel Additivity & Grand-Barrier Capstone (`channel_additivity_and_grand_barrier_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
final theorem, linking `channel_additivity_and_unital_unconditional_synthesis` and
`channel_additivity_concrete_decide_witnesses` with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
and `UnentangledProofsAndDeFinettiAtlas.unentangled_proofs_definetti_and_grand_barrier_capstone`. -/
theorem channel_additivity_and_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((GlobalEFStrongSuperadditivity → GlobalHolevoAdditivity) ∧
      (GlobalHolevoAdditivity → GlobalMOEAdditivity) ∧
      (∀ {p : ℝ}, 5 ≤ p →
        minRenyiOutputEntropy (wernerHolevo3.tensor wernerHolevo3) p <
          2 * minRenyiOutputEntropy wernerHolevo3 p) ∧
      (HastingsRandomUnitaryConcHyp → ¬ GlobalMOEAdditivity ∧ ¬ GlobalHolevoAdditivity) ∧
      ((2 : Nat) ≠ 3 ∧ IsUnitalChannel (by omega : 0 < 3) wernerHolevo3)) ∧
    ((∀ {m d : Nat}, 1 ≤ m → 1 ≤ d → ∀ {ψ : PureState m d}, IsUnitState ψ →
        productTestAcceptPure ψ ≤ 1 - (11 / 512 : ℝ) * (1 - prodOverlap ψ)) ∧
      (1 < ckmrBound 2 64 64 ∧ bhLOCCBound 2 64 64 < (51 / 100 : ℝ))) ∧
    (¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) := by
  have hS := channel_additivity_and_unital_unconditional_synthesis
  have hCap := unentangled_proofs_definetti_and_grand_barrier_capstone
  exact ⟨⟨hS.1.2.1, hS.1.2.2.1, hS.2.1.2.1,
      fun hC => ⟨(hS.2.2.1.2 hC).1, (hS.2.2.1.2 hC).2.1⟩,
      ⟨hS.2.2.2.1.1.1, hS.2.2.2.1.1.2.1⟩⟩,
    ⟨hCap.1.1, hCap.1.2.1⟩,
    hCap.2.2,
    hCap.2.1.2.2.2⟩

end PNP.ChannelAdditivityAndUnitalAtlas
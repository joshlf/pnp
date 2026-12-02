/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHLXORProtocolToPDTReduction
import PNP.DeterministicLiftingAndPartitionAtlas

/-!
# XOR Protocols & Hatami–Hosseini–Lovett Grand Atlas

This module integrates the full Hatami–Hosseini–Lovett (*FOCS 2016*, pp. 282–288; *SIAM J.
Comput.* 47(1):208–217, 2018, `doi:10.1137/17m1136869`) *Structure of Protocols for XOR
Functions* stack with the Log-Rank Conjecture for XOR functions and the deterministic query-lifting
and partition-number atlas in `PNP.DeterministicLiftingAndPartitionAtlas`:

1. **Unconditional XOR Communication & Fourier Core (`XORCommunicationStructurePackage`):**
   - Exact spectral rank `rank(M_{f ∘ ⊕}) = fourierSparsity ℚ (boolSign ℚ f)`.
   - Exact 2-round `PDT` simulation `D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)`, `PDT ↔ AffineSubspacePartition`,
     and logarithmic spectral rank lower bound `Nat.log 2 (rank(M_{f ∘ ⊕})) ≤ D^{cc}(f ∘ ⊕)`.
   - Affine-subspace Fourier restriction (`fourierCoeff_restrictFn`), `L₁`/sparsity monotonicity,
     the Sparsity Halving Theorem (`sparsity_halving_of_const_coset`), and `𝔽₂`-degree bounds
     (`2 ^ f2Deg f ≤ sparsity₀₁ f`, `f2Deg f ≤ PDT(f)`, `f2Deg f ≤ D^{cc}(f ∘ ⊕)`).
   - Monochromatic-rectangle Fourier concentration, Pigeonhole dense-fiber monochromatic coset,
     Chang's Lemma (`dim · η² ≤ 2 ln(1/α)`), and unconditional Bogolyubov `2A + 2A` subspaces
     (`L₂` and Chang bounds).
   - Unconditional `PDT(f) ≤ min n (2 ^ D^{cc}(f ∘ ⊕))`, unconditional
     `PDT(f) ≤ O(√r · log r + log² r)`, unconditional `D^{cc}(f ∘ ⊕) ≤ O(√rank · log rank)`,
     and concrete separation witnesses (`parityFn`, `innerProductFn`, `subspaceIndFn`, `andFn`,
     `addressingFn`).
2. **XOR Log-Rank Conjecture & `PDT` Equivalence:**
   - Formalizes `XORLogRankConjecture` (`D^{cc}(f ∘ ⊕) ≤ C · (log₂ rank + 1)^p`) and
     `XORLogRankPDTConjecture` (`PDT(f) ≤ C · (log₂ rank + 1)^p`).
   - Proves unconditionally `XORLogRankPDTConjecture C p → XORLogRankConjecture (2 * C) p`.
   - Proves conditionally under `HHLMonoSubspaceSpec` or `HHLQuasiPolyStepSpec` the converse
     polynomial implication `XORLogRankConjecture C p → XORLogRankPDTConjecture _ (6 * p)`.
3. **Bridge to `GPWDeterministicLiftingAtlasPackage`:**
   - Contrasts `Ind_m^n`-lifting (`D^{cc}(f ∘ Ind_m^n) = Θ(DT(f) · log m)`) and the GPW
     super-linear `(log₂ χ)^5 < (D^{cc})^4` partition separation against XOR-lifting (`DT(Parity_n) = n`
     vs. `PDT(Parity_n) = 1` and `D^{cc}(Parity_n ∘ ⊕) ≤ 2`), proving exact rank-vs-partition bounds
     `rank(M_{f ∘ ⊕}) ≤ χ(f ∘ ⊕)` and bundling `gpw_deterministic_lifting_grand_atlas`.
4. **Master Unconditional & Parameterized Atlas Packages:**
   - `xor_protocols_hhl_grand_atlas : XORProtocolsHHLAtlasPackage` (100% unconditional).
   - `xor_protocols_hhl_conditional_o6_package` (explicitly parameterized by
     `SandersBogolyubovSpec C_S`, `HHLMonoSubspaceSpec C_H`, and `HHLQuasiPolyStepSpec C_Q`).

## References

- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2016 / 2018), *Structure of protocols for XOR
  functions*, *FOCS 2016*, pp. 282–288, `doi:10.1109/focs.2016.38`; *SIAM J. Comput.*
  47(1):208–217 (2018), `doi:10.1137/17m1136869`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs. partition
  number*, *SIAM J. Comput.* 47(6):2435–2450.
- László Lovász and Michael Saks (1988), *Mighty oaks from little acorns grow: Communication
  complexity and matrix rank*, *FOCS 1988*.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.XORProtocolsHHLAtlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
  (HasDTDepth DetCommProtocol HasCCCost MonoRectPartition liftedFn)
open PNP.DeterministicLiftingAndPartitionAtlas
  (GPWDeterministicLiftingAtlasPackage gpw_deterministic_lifting_grand_atlas)
open PNP.XORCommFourierSparsityCore
  (vecZero walshSignF walshCharF fourierCoeff boolZeroOne boolSign fourierSparsity
    xorLift xorMatrix xorMatrix_rank_eq_fourierSparsity
    ParityDT ParityDT.depth ParityDT.ComputesFn HasPDTDepth
    hasCCCost_xorLift_le_two_mul_pdt xorMatrix_rank_le_rectPartition
    fourierSparsity_le_two_pow_ccCost log2_fourierSparsity_le_ccCost
    AffineSubspacePartition pdt_to_affineSubspacePartition pdt_to_affineSubspacePartition_spec)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim cosetRep restrictFn
    fourierCoeff_restrictFn fourierL1 fourierL1_restrictFn_le fourierSparsity_restrictFn_le
    sparsity_halving_of_const_coset f2Deg two_pow_f2Deg_le_fourierSparsity_zeroOne
    f2Deg_le_log2_fourierSparsity_zeroOne f2Deg_le_ccCost
    heavy_fourier_of_minority_rect' const_coset_of_mono_dense_fibers
    changs_lemma bogolyubov_subspace_2A2A bogolyubov_subspace_chang adjointProj)
open PNP.HHLXORProtocolToPDTReduction
  (pdt_lift_coset_partition hasCCCost_restrictFn
    hasPDTDepth_le_fourierSparsity hasPDTDepth_le_min_n_two_pow_ccCost
    hasPDTDepth_uncond_sqrt_sparsity_nat ccCost_xorLift_le_uncond_sqrt_rank
    pdt_le_of_mono_coset_step pdt_le_of_sparsity_drop_step
    SandersBogolyubovSpec HHLMonoSubspaceSpec HHLQuasiPolyStepSpec
    hhl_pdt_le_pow6_of_monoSubspace hhl_pdt_le_pow6_of_quasiPolyStep hhl_two_sided_equivalence
    f2Deg_le_pdt parityFn parityFn_spec innerProductFn innerProductFn_spec
    subspaceIndFn subspaceIndFn_spec andFn andFn_spec addressingFn addressingFn_spec)

/-! ## Section 1: Unconditional XOR Communication & Fourier Core Package -/

/-- Master bundle of **100% unconditional** theorems across Modules 1–3 covering Fourier
rank-sparsity equivalence, affine restriction & Sparsity Halving, `𝔽₂`-degree bounds, Chang's
Lemma, Bogolyubov `2A + 2A`, unconditional `√rank · log rank` `PDT`/`D^{cc}` upper bounds, and
concrete separation witnesses. -/
structure XORCommunicationStructurePackage : Prop where
  rank_eq_sparsity_rat :
    ∀ {n : Nat} (f : Assignment n → Bool),
      (xorMatrix (boolSign ℚ f)).rank = fourierSparsity ℚ (boolSign ℚ f)
  rank_eq_sparsity_real :
    ∀ {n : Nat} (f : Assignment n → Bool),
      (xorMatrix (boolSign ℝ f)).rank = fourierSparsity ℝ (boolSign ℝ f)
  cc_le_two_mul_pdt :
    ∀ {n d : Nat} {α : Type} {f : Assignment n → α},
      HasPDTDepth f d → HasCCCost (xorLift f) (2 * d)
  pdt_affine_partition :
    ∀ {n : Nat} {α : Type} {f : Assignment n → α} (T : ParityDT n α) (hcomp : T.ComputesFn f),
      (pdt_to_affineSubspacePartition T hcomp).cells.length ≤ 2 ^ T.depth ∧
      ∀ c ∈ (pdt_to_affineSubspacePartition T hcomp).cells, c.eqs.length ≤ T.depth
  log2_rank_le_cc :
    ∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → Nat.log 2 (xorMatrix (boolSign ℚ f)).rank ≤ c
  restrictFn_fourier :
    ∀ {F : Type} [Field F] (_h2 : (2 : F) ≠ 0) {n : Nat} (g : Assignment n → F)
      (V : LinearSubspace n) (a : Assignment n) (T : Assignment (subspaceDim V)),
      fourierCoeff F (restrictFn g V a) T =
        ∑ S ∈ Finset.univ.filter (fun S => adjointProj V S = T),
          walshCharF F S a * fourierCoeff F g S
  restrictFn_l1_and_sparsity_mono :
    ∀ {n : Nat} (g : Assignment n → ℝ) (V : LinearSubspace n) (a : Assignment n),
      fourierL1 ℝ (restrictFn g V a) ≤ fourierL1 ℝ g ∧
      fourierSparsity ℝ (restrictFn g V a) ≤ fourierSparsity ℝ g
  sparsity_halving :
    ∀ {n : Nat} {f : Assignment n → Bool},
      1 < fourierSparsity ℚ (boolSign ℚ f) →
      ∀ (V : LinearSubspace n) (a₀ a₁ : Assignment n) (c₀ : Bool),
        (∀ u : Assignment (subspaceDim V), restrictFn f V a₀ u = c₀) →
        2 * fourierSparsity ℚ (boolSign ℚ (restrictFn f V a₁)) ≤
          fourierSparsity ℚ (boolSign ℚ f)
  f2Deg_bounds :
    ∀ {n : Nat} (f : Assignment n → Bool),
      f2Deg f ≤ Nat.log 2 (fourierSparsity ℚ (boolZeroOne ℚ f)) ∧
      (∀ d : Nat, HasPDTDepth f d → f2Deg f ≤ d) ∧
      (∀ c : Nat, HasCCCost (xorLift f) c → f2Deg f ≤ c)
  changs_subspace_dim :
    ∀ {n : Nat} (A : Assignment n → Bool) {η : ℝ}, 0 ≤ η →
      ∀ (s : Finset (Assignment n)),
        0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) →
        (∀ S ∈ s, η * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤
          |fourierCoeff ℝ (boolZeroOne ℝ A) S|) →
        (subspaceDim (Submodule.span (ZMod 2)
          ((s.image PNP.XORCommFourierSparsityCore.vecZMod : Finset (Fin n → ZMod 2)) :
            Set (Fin n → ZMod 2))) : ℝ) * η ^ 2 ≤
          2 * Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
  bogolyubov_2A2A_l2_and_chang :
    ∀ {n : Nat} (A : Assignment n → Bool),
      0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) →
      (∃ V : LinearSubspace n,
        (∀ v : Assignment n, PNP.XORCommFourierSparsityCore.vecZMod v ∈ V →
          ∃ a₁ a₂ a₃ a₄ : Assignment n, A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧
            A a₄ = true ∧
            PNP.XORCommFourierSparsityCore.vecXor
              (PNP.XORCommFourierSparsityCore.vecXor a₁ a₂)
              (PNP.XORCommFourierSparsityCore.vecXor a₃ a₄) = v) ∧
        (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ^ 2 ≤
          1 - fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) ∧
      (∃ V : LinearSubspace n,
        (∀ v : Assignment n, PNP.XORCommFourierSparsityCore.vecZMod v ∈ V →
          ∃ a₁ a₂ a₃ a₄ : Assignment n, A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧
            A a₄ = true ∧
            PNP.XORCommFourierSparsityCore.vecXor
              (PNP.XORCommFourierSparsityCore.vecXor a₁ a₂)
              (PNP.XORCommFourierSparsityCore.vecXor a₃ a₄) = v) ∧
        (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤
          2 * Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)))
  coset_pdt_lift :
    ∀ {n d : Nat} {α : Type} {f : Assignment n → α} (V : LinearSubspace n),
      (∀ c : Assignment (subspaceCodim V), HasPDTDepth (restrictFn f V (cosetRep V c)) d) →
      HasPDTDepth f (subspaceCodim V + d)
  cc_restrict_mono :
    ∀ {n c : Nat} {α : Type} {f : Assignment n → α} (V : LinearSubspace n) (a : Assignment n),
      HasCCCost (xorLift f) c → HasCCCost (xorLift (restrictFn f V a)) c
  pdt_le_min_n_two_pow_cc :
    ∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → HasPDTDepth f (min n (2 ^ c))
  uncond_sqrt_rank_pdt_and_cc :
    ∀ {n : Nat} (f : Assignment n → Bool),
      let r := (xorMatrix (boolSign ℚ f)).rank
      HasPDTDepth f
        (5 * (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) +
          (Nat.log 2 r + 1) * (Nat.log 2 (r + 1) + 2) + 1) ∧
      HasCCCost (xorLift f)
        (2 * (5 * (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) +
          (Nat.log 2 r + 1) * (Nat.log 2 (r + 1) + 2) + 1))
  witness_parity :
    ∀ {n : Nat}, 1 ≤ n →
      fourierSparsity ℚ (boolSign ℚ (parityFn n)) = 1 ∧
      HasPDTDepth (parityFn n) 1 ∧ HasCCCost (xorLift (parityFn n)) 2 ∧
      ¬ HasDTDepth (parityFn n) (n - 1)
  witness_inner_product :
    ∀ k : Nat,
      fourierSparsity ℚ (boolSign ℚ (innerProductFn k)) = 4 ^ k ∧
      HasPDTDepth (innerProductFn k) (k + 1) ∧
      HasCCCost (xorLift (innerProductFn k)) (2 * (k + 1)) ∧
      ∀ c : Nat, HasCCCost (xorLift (innerProductFn k)) c → 2 * k ≤ c
  witness_subspace_ind :
    ∀ {n : Nat} (V : LinearSubspace n) [DecidablePred fun v : Fin n → ZMod 2 => v ∈ V],
      fourierSparsity ℚ (boolZeroOne ℚ (subspaceIndFn V)) = 2 ^ subspaceCodim V ∧
      HasPDTDepth (subspaceIndFn V) (subspaceCodim V) ∧
      HasCCCost (xorLift (subspaceIndFn V)) (2 * subspaceCodim V)
  witness_and :
    ∀ n : Nat,
      fourierL1 ℝ (boolZeroOne ℝ (andFn n)) = 1 ∧
      fourierL1 ℝ (boolSign ℝ (andFn n)) < 3 ∧
      f2Deg (andFn n) = n ∧ fourierSparsity ℚ (boolZeroOne ℚ (andFn n)) = 2 ^ n ∧
      (∀ d : Nat, HasPDTDepth (andFn n) d → n ≤ d) ∧
      (∀ c : Nat, HasCCCost (xorLift (andFn n)) c → n ≤ c)
  witness_addressing :
    ∀ k : Nat,
      HasDTDepth (addressingFn k) (k + 1) ∧ HasPDTDepth (addressingFn k) (k + 1) ∧
      HasCCCost (xorLift (addressingFn k)) (2 * (k + 1)) ∧ f2Deg (addressingFn k) = k + 1 ∧
      (∀ d : Nat, HasPDTDepth (addressingFn k) d → k + 1 ≤ d) ∧
      (∀ c : Nat, HasCCCost (xorLift (addressingFn k)) c → k + 1 ≤ c)

/-- Constructive instantiation of `XORCommunicationStructurePackage` (100% unconditional). -/
theorem xor_communication_structure_package : XORCommunicationStructurePackage where
  rank_eq_sparsity_rat := fun f => xorMatrix_rank_eq_fourierSparsity (by norm_num) (boolSign ℚ f)
  rank_eq_sparsity_real := fun f => xorMatrix_rank_eq_fourierSparsity (by norm_num) (boolSign ℝ f)
  cc_le_two_mul_pdt := fun hp => hasCCCost_xorLift_le_two_mul_pdt hp
  pdt_affine_partition := fun T hcomp => pdt_to_affineSubspacePartition_spec T hcomp
  log2_rank_le_cc := fun hcc => by
    rw [xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ _)]
    exact (log2_fourierSparsity_le_ccCost hcc).1
  restrictFn_fourier := @fourierCoeff_restrictFn
  restrictFn_l1_and_sparsity_mono := fun g V a =>
    ⟨fourierL1_restrictFn_le g V a, fourierSparsity_restrictFn_le (by norm_num) g V a⟩
  sparsity_halving := fun hsp V a₀ a₁ c₀ hc => sparsity_halving_of_const_coset hsp V a₀ a₁ c₀ hc
  f2Deg_bounds := fun f =>
    ⟨f2Deg_le_log2_fourierSparsity_zeroOne f, fun _ hp => f2Deg_le_pdt hp,
      fun _ hcc => f2Deg_le_ccCost hcc⟩
  changs_subspace_dim := @changs_lemma
  bogolyubov_2A2A_l2_and_chang := fun A hα =>
    ⟨bogolyubov_subspace_2A2A A hα, bogolyubov_subspace_chang A hα⟩
  coset_pdt_lift := fun V hc => pdt_lift_coset_partition V hc
  cc_restrict_mono := fun V a hcc => hasCCCost_restrictFn V a hcc
  pdt_le_min_n_two_pow_cc := fun hcc => hasPDTDepth_le_min_n_two_pow_ccCost hcc
  uncond_sqrt_rank_pdt_and_cc := fun f => by
    have hrank : (xorMatrix (boolSign ℚ f)).rank = fourierSparsity ℚ (boolSign ℚ f) :=
      xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f)
    refine ⟨?_, ccCost_xorLift_le_uncond_sqrt_rank f⟩
    rw [hrank]
    exact hasPDTDepth_uncond_sqrt_sparsity_nat f
  witness_parity := fun hn => parityFn_spec hn
  witness_inner_product := innerProductFn_spec
  witness_subspace_ind := fun V => subspaceIndFn_spec V
  witness_and := andFn_spec
  witness_addressing := addressingFn_spec

/-! ## Section 2: Log-Rank Conjecture for XOR Functions & Equivalence with `PDT` -/

/-- **Log-Rank Conjecture for XOR Functions (`XORLogRankConjecture C p`):**
Every XOR function `xorLift f` has deterministic communication complexity at most
`C * (Nat.log 2 (rank(M_{f ∘ ⊕})) + 1) ^ p`. -/
def XORLogRankConjecture (C p : Nat) : Prop :=
  ∀ {n : Nat} (f : Assignment n → Bool),
    HasCCCost (xorLift f) (C * (Nat.log 2 (xorMatrix (boolSign ℚ f)).rank + 1) ^ p)

/-- **Parity-Decision-Tree Log-Rank Conjecture (`XORLogRankPDTConjecture C p`):**
Every Boolean function `f` has parity decision tree complexity at most
`C * (Nat.log 2 (rank(M_{f ∘ ⊕})) + 1) ^ p` (equivalently `C * (log₂ sparsity_±(f) + 1)^p`). -/
def XORLogRankPDTConjecture (C p : Nat) : Prop :=
  ∀ {n : Nat} (f : Assignment n → Bool),
    HasPDTDepth f (C * (Nat.log 2 (xorMatrix (boolSign ℚ f)).rank + 1) ^ p)

/-- **Unconditional Implication `XORLogRankPDTConjecture → XORLogRankConjecture`:**
Because `D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)`, any polylogarithmic-in-rank `PDT` upper bound implies
a polylogarithmic-in-rank `D^{cc}` upper bound of the same degree `p`. -/
theorem xorLogRankPDT_implies_xorLogRank {C p : Nat} (h : XORLogRankPDTConjecture C p) :
    XORLogRankConjecture (2 * C) p := by
  intro n f
  have hp := hasCCCost_xorLift_le_two_mul_pdt (h f)
  simpa [Nat.mul_assoc] using hp

/-- **Unconditional Exponential Implication `XORLogRankConjecture → PDT`:**
Every polynomial `c = C * (log₂ rank + 1)^p` communication bound unconditionally implies
`HasPDTDepth f (min n (2 ^ c))` (`≤ min n (2 ^ (C · polylog rank))`). -/
theorem xorLogRank_implies_pdt_uncond_exp {C p : Nat} (h : XORLogRankConjecture C p) :
    ∀ {n : Nat} (f : Assignment n → Bool),
      HasPDTDepth f (min n (2 ^ (C * (Nat.log 2 (xorMatrix (boolSign ℚ f)).rank + 1) ^ p))) :=
  fun f => hasPDTDepth_le_min_n_two_pow_ccCost (h f)

private theorem pow6_poly_mul_le (A C p L : Nat) (hL : 1 ≤ L) :
    A * (C * L ^ p + 1) ^ 6 ≤ A * (C + 1) ^ 6 * L ^ (6 * p) := by
  have h1L : 1 ≤ L ^ p := Nat.one_le_pow p L hL
  have hsum : C * L ^ p + 1 ≤ (C + 1) * L ^ p := by
    calc
      C * L ^ p + 1 ≤ C * L ^ p + L ^ p := Nat.add_le_add_left h1L _
      _ = (C + 1) * L ^ p := by ring
  have hpow : (C * L ^ p + 1) ^ 6 ≤ ((C + 1) * L ^ p) ^ 6 := Nat.pow_le_pow_left hsum 6
  have hmul : ((C + 1) * L ^ p) ^ 6 = (C + 1) ^ 6 * L ^ (6 * p) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm p 6]
  rw [hmul] at hpow
  calc
    A * (C * L ^ p + 1) ^ 6 ≤ A * ((C + 1) ^ 6 * L ^ (6 * p)) := Nat.mul_le_mul_left A hpow
    _ = A * (C + 1) ^ 6 * L ^ (6 * p) := by rw [Nat.mul_assoc]

/-- **Conditional Implication `XORLogRankConjecture → XORLogRankPDTConjecture` under `HHLMonoSubspaceSpec`:**
Under `HHLMonoSubspaceSpec C_H`, `D^{cc}(f ∘ ⊕) ≤ C · (log₂ rank + 1)^p` implies
`PDT(f) ≤ (C_H + 1) · (C + 1)^6 · (log₂ rank + 1)^{6p}`. -/
theorem hhl_xorLogRank_implies_xorLogRankPDT_of_mono {C_H C p : Nat}
    (hH : HHLMonoSubspaceSpec C_H) (hlr : XORLogRankConjecture C p) :
    XORLogRankPDTConjecture ((C_H + 1) * (C + 1) ^ 6) (6 * p) := by
  intro n f
  have hp := hhl_pdt_le_pow6_of_monoSubspace hH (hlr f)
  let L := Nat.log 2 (xorMatrix (boolSign ℚ f)).rank + 1
  exact hp.mono (pow6_poly_mul_le (C_H + 1) C p L (by omega))

/-- **Conditional Implication `XORLogRankConjecture → XORLogRankPDTConjecture` under `HHLQuasiPolyStepSpec`:**
Under `HHLQuasiPolyStepSpec C_Q`, `D^{cc}(f ∘ ⊕) ≤ C · (log₂ rank + 1)^p` implies
`PDT(f) ≤ (2 * C_Q + 1) · (C + 1)^6 · (log₂ rank + 1)^{6p}`. -/
theorem hhl_xorLogRank_implies_xorLogRankPDT_of_quasiPoly {C_Q C p : Nat}
    (hQ : HHLQuasiPolyStepSpec C_Q) (hlr : XORLogRankConjecture C p) :
    XORLogRankPDTConjecture ((2 * C_Q + 1) * (C + 1) ^ 6) (6 * p) := by
  intro n f
  have hp := hhl_pdt_le_pow6_of_quasiPolyStep hQ (hlr f)
  let L := Nat.log 2 (xorMatrix (boolSign ℚ f)).rank + 1
  exact hp.mono (pow6_poly_mul_le (2 * C_Q + 1) C p L (by omega))

/-- **Polynomial Equivalence of the XOR Log-Rank Conjecture (`D^{cc}` vs. `PDT`):**
Unconditionally `∃ C p, XORLogRankPDTConjecture C p → ∃ C' p', XORLogRankConjecture C' p'`, and
under either `HHLMonoSubspaceSpec` or `HHLQuasiPolyStepSpec`,
`(∃ C p, XORLogRankConjecture C p) ↔ (∃ C p, XORLogRankPDTConjecture C p)`. -/
theorem hhl_xorLogRank_iff_pdt :
    ((∃ C p : Nat, XORLogRankPDTConjecture C p) → (∃ C p : Nat, XORLogRankConjecture C p)) ∧
    (∀ C_H : Nat, HHLMonoSubspaceSpec C_H →
      ((∃ C p : Nat, XORLogRankConjecture C p) ↔ (∃ C p : Nat, XORLogRankPDTConjecture C p))) ∧
    (∀ C_Q : Nat, HHLQuasiPolyStepSpec C_Q →
      ((∃ C p : Nat, XORLogRankConjecture C p) ↔ (∃ C p : Nat, XORLogRankPDTConjecture C p))) := by
  refine ⟨fun ⟨C, p, h⟩ => ⟨2 * C, p, xorLogRankPDT_implies_xorLogRank h⟩, ?_, ?_⟩
  · intro C_H hH
    exact ⟨fun ⟨C, p, h⟩ => ⟨_, _, hhl_xorLogRank_implies_xorLogRankPDT_of_mono hH h⟩,
      fun ⟨C, p, h⟩ => ⟨2 * C, p, xorLogRankPDT_implies_xorLogRank h⟩⟩
  · intro C_Q hQ
    exact ⟨fun ⟨C, p, h⟩ => ⟨_, _, hhl_xorLogRank_implies_xorLogRankPDT_of_quasiPoly hQ h⟩,
      fun ⟨C, p, h⟩ => ⟨2 * C, p, xorLogRankPDT_implies_xorLogRank h⟩⟩

/-! ## Section 3: Live Bridge to `GPWDeterministicLiftingAtlasPackage` -/

/-- Exact rank-vs-partition inequality for XOR functions: for every monochromatic rectangle
partition `P` of `xorLift f`, `(xorMatrix (boolSign ℚ f)).rank ≤ P.size`. -/
theorem xorMatrix_rank_le_rectPartition_boolSign {n : Nat} {f : Assignment n → Bool}
    (P : MonoRectPartition (xorLift f)) :
    (xorMatrix (boolSign ℚ f)).rank ≤ P.size :=
  xorMatrix_rank_le_rectPartition (walshSignF ℚ) P

/-- **Structural Contrast: XOR Lifting vs. GPW `Ind_m^n` Lifting & Partition Separation:**
Unconditionally combines `gpw_deterministic_lifting_grand_atlas` with the XOR protocol stack:
1. Universal partition-number bound `log₂ χ(F) ≤ D^{cc}(F)` and super-linear GPW separation
   `(C · (log₂ χ(F) + 1))^5 < D^{cc}(F)^4` for `Ind_m^n`-lifted functions (`liftedFn f m`).
2. Tight GPW deterministic lifting `D^{cc}(f ∘ Ind_m^n) = Θ(DT(f) · log m)`.
3. On XOR-lifted functions `xorLift f`, `DT(f)` fails to lower-bound `D^{cc}(f ∘ ⊕)` (`parityFn n`
   has `DT = n` yet `PDT = 1`, `D^{cc} ≤ 2`, `rank = 1`), while exact Fourier rank
   `(xorMatrix (boolSign ℚ f)).rank ≤ P.size` for every `MonoRectPartition (xorLift f)`,
   `f2Deg f ≤ Nat.log 2 sparsity₀₁(f) ≤ D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)`, and unconditionally
   `D^{cc}(f ∘ ⊕) ≤ O(√rank · log rank)`. -/
theorem xor_vs_gpw_partition_contrast :
    (∀ {X Y α : Type} {F : X → Y → α} (π : DetCommProtocol X Y α),
      π.ComputesFn F → ∃ P : MonoRectPartition F, Nat.log 2 P.size ≤ π.ccCost) ∧
    (∀ C : Nat, ∃ N M : Nat, 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool,
      let m := M ^ 5
      ∃ P : MonoRectPartition (liftedFn f m),
        ∀ π : DetCommProtocol (PNP.TreeCPDensityCore.XDom N m)
            (PNP.TreeCPDensityCore.YDom N m) Bool,
          π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 P.size + 1)) ^ 5 < π.ccCost ^ 4) ∧
    (∀ {n M : Nat} {α : Type} (_hn : 1 ≤ n) (_hM : 256 * n ≤ M) (f : Assignment n → α),
      (∀ d : Nat, HasDTDepth f d →
        HasCCCost (liftedFn f (M ^ 5)) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
        d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
      (∀ c : Nat, HasCCCost (liftedFn f (M ^ 5)) c →
        ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)) ∧
    (∀ {n : Nat} (f : Assignment n → Bool),
      (∀ P : MonoRectPartition (xorLift f), (xorMatrix (boolSign ℚ f)).rank ≤ P.size) ∧
      (∀ c : Nat, HasCCCost (xorLift f) c →
        Nat.log 2 (xorMatrix (boolSign ℚ f)).rank ≤ c ∧ f2Deg f ≤ c ∧
        HasPDTDepth f (min n (2 ^ c)))) ∧
    (∀ {n : Nat}, 1 ≤ n →
      ¬ HasDTDepth (parityFn n) (n - 1) ∧ HasPDTDepth (parityFn n) 1 ∧
      HasCCCost (xorLift (parityFn n)) 2 ∧
      (xorMatrix (boolSign ℚ (parityFn n))).rank = 1) := by
  have hG := gpw_deterministic_lifting_grand_atlas
  refine ⟨hG.log2_partition_le_cc, hG.partition_polynomial_separation, hG.gpw_fn_tight, ?_, ?_⟩
  · intro n f
    refine ⟨fun P => xorMatrix_rank_le_rectPartition_boolSign P, fun c hcc => ?_⟩
    rw [xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f)]
    exact ⟨(log2_fourierSparsity_le_ccCost hcc).1, f2Deg_le_ccCost hcc,
      hasPDTDepth_le_min_n_two_pow_ccCost hcc⟩
  · intro n hn
    obtain ⟨hsp, hpdt, hcc, hndt⟩ := parityFn_spec hn
    have hrank : (xorMatrix (boolSign ℚ (parityFn n))).rank = 1 := by
      rw [xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ (parityFn n))]
      exact hsp
    exact ⟨hndt, hpdt, hcc, hrank⟩

/-! ## Section 4: Master Unconditional & Parameterized Grand Atlas Packages -/

/-- **Unconditional XOR Protocols & Hatami–Hosseini–Lovett Grand Atlas Package:**
Integrates `XORCommunicationStructurePackage`, the unconditional XOR Log-Rank bounds, the
rank-vs-partition and `GPW` contrast, and the full `GPWDeterministicLiftingAtlasPackage`. -/
structure XORProtocolsHHLAtlasPackage : Prop where
  xorCore : XORCommunicationStructurePackage
  pdtLogRank_implies_ccLogRank :
    ∀ {C p : Nat}, XORLogRankPDTConjecture C p → XORLogRankConjecture (2 * C) p
  ccLogRank_implies_expPDT :
    ∀ {C p : Nat}, XORLogRankConjecture C p →
      ∀ {n : Nat} (f : Assignment n → Bool),
        HasPDTDepth f (min n (2 ^ (C * (Nat.log 2 (xorMatrix (boolSign ℚ f)).rank + 1) ^ p)))
  rank_le_rectPartition :
    ∀ {n : Nat} {f : Assignment n → Bool} (P : MonoRectPartition (xorLift f)),
      (xorMatrix (boolSign ℚ f)).rank ≤ P.size
  xor_vs_gpw_dt_pdt_sep :
    ∀ {n : Nat}, 1 ≤ n →
      ¬ HasDTDepth (parityFn n) (n - 1) ∧ HasPDTDepth (parityFn n) 1 ∧
      HasCCCost (xorLift (parityFn n)) 2 ∧
      (xorMatrix (boolSign ℚ (parityFn n))).rank = 1
  gpwAtlas : GPWDeterministicLiftingAtlasPackage

/-- **Grand Unconditional Atlas Instantiation (`xor_protocols_hhl_grand_atlas`):**
100% axiom-clean instantiation (standard 3 Lean axioms only) of `XORProtocolsHHLAtlasPackage`. -/
theorem xor_protocols_hhl_grand_atlas : XORProtocolsHHLAtlasPackage where
  xorCore := xor_communication_structure_package
  pdtLogRank_implies_ccLogRank := fun h => xorLogRankPDT_implies_xorLogRank h
  ccLogRank_implies_expPDT := fun h => xorLogRank_implies_pdt_uncond_exp h
  rank_le_rectPartition := fun P => xorMatrix_rank_le_rectPartition_boolSign P
  xor_vs_gpw_dt_pdt_sep := fun hn => (xor_vs_gpw_partition_contrast.2.2.2.2 hn)
  gpwAtlas := gpw_deterministic_lifting_grand_atlas

/-- **Parameterized Hatami–Hosseini–Lovett `O(c⁶)` Equivalence Package:**
Explicitly parameterized by `(C_S C_H C_Q : Nat)` representing Sanders' Bogolyubov–Ruzsa
codimension bound (`SandersBogolyubovSpec C_S`), monochromatic-coset `O(c⁵)` extraction
(`HHLMonoSubspaceSpec C_H`), and `O(c⁴)` fractional sparsity descent (`HHLQuasiPolyStepSpec C_Q`),
collecting the full `O(c⁶)` protocol-to-`PDT` upper bound and polynomial XOR Log-Rank equivalence. -/
structure HHLParameterizedEquivalencePackage (C_S C_H C_Q : Nat) : Prop where
  sanders_bogolyubov : SandersBogolyubovSpec C_S
  mono_subspace_step : HHLMonoSubspaceSpec C_H
  quasi_poly_step : HHLQuasiPolyStepSpec C_Q
  pdt_pow6_of_mono :
    ∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → HasPDTDepth f ((C_H + 1) * (c + 1) ^ 6)
  pdt_pow6_of_quasiPoly :
    ∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → HasPDTDepth f ((2 * C_Q + 1) * (c + 1) ^ 6)
  two_sided_equiv :
    ∀ {n : Nat} (f : Assignment n → Bool),
      (∀ d : Nat, HasPDTDepth f d → HasCCCost (xorLift f) (2 * d)) ∧
      (∀ c : Nat, HasCCCost (xorLift f) c →
        HasPDTDepth f ((C_H + 1) * (c + 1) ^ 6) ∧
        HasPDTDepth f ((2 * C_Q + 1) * (c + 1) ^ 6))
  xor_logRank_equiv_mono :
    (∃ C p : Nat, XORLogRankConjecture C p) ↔ (∃ C p : Nat, XORLogRankPDTConjecture C p)
  xor_logRank_degree_lift :
    ∀ {C p : Nat}, XORLogRankConjecture C p →
      XORLogRankPDTConjecture ((C_H + 1) * (C + 1) ^ 6) (6 * p) ∧
      XORLogRankPDTConjecture ((2 * C_Q + 1) * (C + 1) ^ 6) (6 * p)
  uncondAtlas : XORProtocolsHHLAtlasPackage

/-- **Parameterized HHL `O(c⁶)` Master Package Constructor (`xor_protocols_hhl_conditional_o6_package`):**
Combines explicit hypotheses `SandersBogolyubovSpec C_S`, `HHLMonoSubspaceSpec C_H`, and
`HHLQuasiPolyStepSpec C_Q` with `xor_protocols_hhl_grand_atlas` to produce the full
`HHLParameterizedEquivalencePackage C_S C_H C_Q`. -/
theorem xor_protocols_hhl_conditional_o6_package {C_S C_H C_Q : Nat}
    (hS : SandersBogolyubovSpec C_S) (hH : HHLMonoSubspaceSpec C_H)
    (hQ : HHLQuasiPolyStepSpec C_Q) :
    HHLParameterizedEquivalencePackage C_S C_H C_Q where
  sanders_bogolyubov := hS
  mono_subspace_step := hH
  quasi_poly_step := hQ
  pdt_pow6_of_mono := fun hcc => hhl_pdt_le_pow6_of_monoSubspace hH hcc
  pdt_pow6_of_quasiPoly := fun hcc => hhl_pdt_le_pow6_of_quasiPolyStep hQ hcc
  two_sided_equiv := fun _ =>
    ⟨fun _ hd => hasCCCost_xorLift_le_two_mul_pdt hd,
      fun _ hcc => ⟨hhl_pdt_le_pow6_of_monoSubspace hH hcc,
        hhl_pdt_le_pow6_of_quasiPolyStep hQ hcc⟩⟩
  xor_logRank_equiv_mono := hhl_xorLogRank_iff_pdt.2.1 C_H hH
  xor_logRank_degree_lift := fun hlr =>
    ⟨hhl_xorLogRank_implies_xorLogRankPDT_of_mono hH hlr,
      hhl_xorLogRank_implies_xorLogRankPDT_of_quasiPoly hQ hlr⟩
  uncondAtlas := xor_protocols_hhl_grand_atlas

end PNP.XORProtocolsHHLAtlas
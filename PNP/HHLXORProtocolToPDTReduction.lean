/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHLAffineSubspaceFourierCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log

/-!
# XOR Communication Protocols to Parity Decision Trees (Hatami–Hosseini–Lovett Reduction)

This module assembles the deterministic communication protocol to parity decision tree (`PDT`)
reduction of Hatami, Hosseini, and Lovett (*FOCS 2016*, pp. 282–288; *SIAM J. Comput.*
47(1):208–217, 2018, `doi:10.1137/17m1136869`) *Structure of Protocols for XOR Functions*,
explicitly separating **100% unconditional theorems** from theorems parameterized by explicit
quasi-polynomial additive-combinatorial hypotheses (`SandersBogolyubovSpec`,
`HHLMonoSubspaceSpec`, `HHLQuasiPolyStepSpec`):

1. **Constructive Coset-Partition `PDT` Lifting & Affine Restriction (`100%` Unconditional):**
   - `pdt_lift_coset_partition`: If every affine coset restriction `restrictFn f V (cosetRep V c)`
     possesses a `ParityDT` of depth at most `d`, then `f` possesses a `ParityDT` of depth at most
     `subspaceCodim V + d` obtained by querying a basis of `V^⊥` and lifting coset subtrees.
   - `hasCCCost_restrictFn`: Deterministic communication complexity is monotone under affine
     subspace restriction (`D^{cc}(f|_{a+V} ∘ ⊕) ≤ D^{cc}(f ∘ ⊕)`).
2. **Unconditional Protocol-to-`PDT` Upper Bounds (`100%` Unconditional):**
   - `hasPDTDepth_le_fourierSparsity` & `hasPDTDepth_le_min_n_two_pow_ccCost`: Pairwise Fourier-mode
     collapse proves `PDT(f) ≤ min n (sparsity_±(f)) ≤ min n (2 ^ D^{cc}(f ∘ ⊕))`.
   - `exists_const_coset_fourierL1`: Iterative `L₁`-guided heavy-character restriction together with
     `𝔽₂`-polynomial density lower bounds (`nonzero_anf_density_lb`) proves that every `f` has a
     monochromatic affine coset of codimension at most `(Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1)`
     where `r = sparsity_±(f)`.
   - `hasPDTDepth_uncond_sqrt_sparsity` & `ccCost_xorLift_le_uncond_sqrt_rank`: Combining
     `exists_const_coset_fourierL1` with `sparsity_halving_of_const_coset` proves unconditionally
     `PDT(f) ≤ O(√r · log r + log² r)` and `D^{cc}(f ∘ ⊕) ≤ O(√rank(M_{f∘⊕}) · log rank(M_{f∘⊕}))`.
   - `pdt_le_of_mono_coset_step` & `pdt_le_of_sparsity_drop_step`: General sparsity-halving and
     fractional sparsity-descent `PDT` lifting combinators (`O(K · c)` and `O(c⁶)`).
3. **Parameterized Hatami–Hosseini–Lovett `O(c⁶)` Theorem:**
   - Explicitly typed hypotheses `SandersBogolyubovSpec`, `HHLMonoSubspaceSpec`, and
     `HHLQuasiPolyStepSpec` cleanly factor Sanders' quasi-polynomial Bogolyubov–Ruzsa step,
     proving `PDT(f) ≤ (C + 1) * (c + 1)^6` (`hhl_pdt_le_pow6_of_monoSubspace`,
     `hhl_pdt_le_pow6_of_quasiPolyStep`) and two-sided equivalence
     `D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f) ≤ 2 * (C + 1) * (c + 1)^6`.
4. **Concrete Witnesses & Separations (`100%` Unconditional):**
   - `f2Deg_le_pdt`: Exact polynomial-degree lower bound `deg_{𝔽₂}(f) ≤ PDT(f)`.
   - `parityFn`: `DT(Parity_n) = n` vs `PDT(Parity_n) = 1` and `D^{cc}(Parity_n ∘ ⊕) ≤ 2`.
   - `innerProductFn`: Exact full Fourier sparsity `4 ^ k`, `2 * k ≤ D^{cc}(IP_k ∘ ⊕) ≤ 2 * (k + 1)`,
     and `PDT(IP_k) ≤ k + 1`.
   - `subspaceIndFn`: Exact `sparsity₀₁ = 2 ^ codim V` and `PDT(1_V) ≤ codim V`.
   - `andFn`: `fourierL1 ℝ (boolSign ℝ (andFn n)) < 3` (`O(1)`) while `f2Deg (andFn n) = n`,
     `sparsity₀₁(andFn n) = 2 ^ n`, `n ≤ PDT(andFn n)`, and `n ≤ D^{cc}(andFn n ∘ ⊕)`.
   - `addressingFn`: Tight `f2Deg = k + 1 = PDT(Addr_k) = DT(Addr_k)` and `k + 1 ≤ D^{cc} ≤ 2(k+1)`.

## References

- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2016 / 2018), *Structure of protocols for XOR
  functions*, *FOCS 2016*, pp. 282–288, `doi:10.1109/focs.2016.38`; *SIAM J. Comput.*
  47(1):208–217 (2018), `doi:10.1137/17m1136869`.
- Hing Yin Tsang, Chung Hoi Wong, Ning Xie, and Shengyu Zhang (2013), *Fourier sparsity, spectral
  norm, and the log-rank conjecture*, *FOCS 2013*, pp. 658–667.
- Tom Sanders (2012), *On the Bogolyubov–Ruzsa lemma*, *Anal. PDE* 5(3):627–655.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HHLXORProtocolToPDTReduction

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
  (QueryDT dtDepth HasDTDepth DetCommProtocol HasCCCost)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right
    vecXor_cancel_right vecXor_cancel_left vecXor_eq_zero_iff sum_xor_shift
    f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left f2Dot_xor_right
    f2Dot_unit_left f2Dot_unit_right exists_unit_dot_true
    walshSignF walshSignF_xor walshSignF_mul_self walshCharF walshCharF_comm
    walshCharF_zero_left walshCharF_zero_right walshCharF_mul_left walshCharF_mul_right
    walshCharF_mul_self sum_walshCharF sum_walshCharF_mul
    fourierCoeff fourierCoeff_add fourierCoeff_neg fourierCoeff_smul fourierCoeff_sub
    fourierCoeff_const fourier_inversion plancherel_identity parseval_identity
    boolZeroOne boolSign boolZeroOne_eq_sub_boolSign boolSign_sq boolZeroOne_sq
    parseval_boolSign parseval_boolZeroOne fourierSupport fourierSparsity mem_fourierSupport
    one_le_fourierSparsity_boolSign xorLift xorMatrix xorMatrix_rank_eq_fourierSparsity
    fourierCoeff_boolZeroOne_zero fourierSparsity_boolZeroOne_diff_le_one
    ParityDT ParityDT.eval ParityDT.depth ParityDT.ComputesFn HasPDTDepth HasPDTDepth.mono
    hasDTDepth_implies_hasPDTDepth hasPDTDepth_n hasCCCost_xorLift_le_two_mul_pdt
    fourierSparsity_le_two_pow_ccCost log2_fourierSparsity_le_ccCost)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim subspaceDim_add_subspaceCodim
    orthComp mem_orthComp dotDualEquiv subspaceLinearEquiv subspaceDim_orthComp
    subspaceDim_add_orthComp orthComp_orthComp card_orthComp
    subspaceEmbed vecZMod_subspaceEmbed_mem subspaceEmbed_xor subspaceEmbed_injective
    mem_subspace_iff_exists_subspaceEmbed adjointProj f2Dot_adjointProj
    adjointProj_xor adjointProj_eq_zero_iff
    cosetLinearEquiv cosetRep subspaceSplitEquiv
    restrictFn fourierCoeff_restrictFn fourierCoeff_restrictFn_zero
    sum_walshCharF_subspace fourierCoeff_boolSign_real_eq_ratCast
    fourierCoeff_boolZeroOne_real_eq_ratCast fourierSparsity_boolSign_real_eq_rat
    fourierL1 fourierL1_restrictFn_le fourierSparsity_restrictFn_le
    sparsity_halving_of_const_coset
    bitSubset bitSubset_eq_true hammingWeight anfCoeff anf_inversion
    anfSupport f2Deg two_pow_f2Deg_le_fourierSparsity_zeroOne f2Deg_le_ccCost
    fourierCoeff_boolZeroOne_zero_bounds)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

@[simp] private theorem zmodToVec_vecZMod {n : Nat} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).left_inv u

private theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> [left; right] <;> rfl

private theorem walshSignF_injective {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    Function.Injective (walshSignF F) := by
  intro a b hab
  cases a <;> cases b <;> dsimp only [walshSignF] at hab
  · rfl
  · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hab
    apply h2
    calc
      (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [← hab]
      _ = 0 := neg_add_cancel 1
  · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hab
    apply h2
    calc
      (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [hab]
      _ = 0 := neg_add_cancel 1
  · rfl

/-! ## Section 1: Constructive Coset-Partition `PDT` Lifting & Affine Restriction -/

private noncomputable def splitZModEquiv {n : Nat} (V : LinearSubspace n) :
    ((Fin (subspaceDim V) → ZMod 2) × (Fin (subspaceCodim V) → ZMod 2)) ≃ₗ[ZMod 2]
      (Fin n → ZMod 2) :=
  let fwd : ((Fin (subspaceDim V) → ZMod 2) × (Fin (subspaceCodim V) → ZMod 2)) →ₗ[ZMod 2]
      (Fin n → ZMod 2) :=
    { toFun := fun p => (subspaceLinearEquiv V p.1).1 + (cosetLinearEquiv V p.2).1
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul,
          RingHom.id_apply, smul_add] }
  let ePairs :
      ((Fin (subspaceDim V) → ZMod 2) × (Fin (subspaceCodim V) → ZMod 2)) ≃ Assignment n :=
    ((vecZModEquiv (subspaceDim V)).symm.prodCongr
      (vecZModEquiv (subspaceCodim V)).symm).trans (subspaceSplitEquiv V)
  have hcompat : ∀ p, (vecZModEquiv n) (ePairs p) = fwd p := by
    rintro ⟨u, c⟩
    have hsp : ePairs (u, c) = vecXor (cosetRep V (zmodToVec c)) (subspaceEmbed V (zmodToVec u)) :=
      rfl
    change vecZMod (ePairs (u, c)) = fwd (u, c)
    rw [hsp, vecZMod_xor]
    dsimp only [cosetRep, subspaceEmbed]
    rw [vecZMod_zmodToVec, vecZMod_zmodToVec, vecZMod_zmodToVec, vecZMod_zmodToVec, add_comm]
    rfl
  have hbij : Function.Bijective fwd := by
    have hfun : (fwd : _ → _) = fun p => (vecZModEquiv n) (ePairs p) :=
      funext fun p => (hcompat p).symm
    rw [hfun]
    exact (vecZModEquiv n).bijective.comp ePairs.bijective
  LinearEquiv.ofBijective fwd hbij

private theorem splitZModEquiv_symm_vecZMod {n : Nat} (V : LinearSubspace n) (x : Assignment n) :
    (splitZModEquiv V).symm (vecZMod x) =
      (vecZMod ((subspaceSplitEquiv V).symm x).1, vecZMod ((subspaceSplitEquiv V).symm x).2) := by
  apply (splitZModEquiv V).injective
  rw [(splitZModEquiv V).apply_symm_apply]
  have hfwd : (splitZModEquiv V)
      (vecZMod ((subspaceSplitEquiv V).symm x).1, vecZMod ((subspaceSplitEquiv V).symm x).2) =
      (subspaceLinearEquiv V (vecZMod ((subspaceSplitEquiv V).symm x).1)).1 +
        (cosetLinearEquiv V (vecZMod ((subspaceSplitEquiv V).symm x).2)).1 := rfl
  rw [hfwd]
  have hcomp := (subspaceSplitEquiv V).apply_symm_apply x
  have hcomp' := congrArg vecZMod hcomp
  have hsplit : (subspaceSplitEquiv V) ((subspaceSplitEquiv V).symm x) =
      vecXor (cosetRep V ((subspaceSplitEquiv V).symm x).2)
        (subspaceEmbed V ((subspaceSplitEquiv V).symm x).1) := rfl
  rw [hsplit, vecZMod_xor] at hcomp'
  dsimp only [cosetRep, subspaceEmbed] at hcomp'
  rw [vecZMod_zmodToVec, vecZMod_zmodToVec, add_comm] at hcomp'
  exact hcomp'.symm

private noncomputable def cosetCoordLinear {n : Nat} (V : LinearSubspace n)
    (j : Fin (subspaceCodim V)) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj j).comp ((LinearMap.snd (ZMod 2) (Fin (subspaceDim V) → ZMod 2)
    (Fin (subspaceCodim V) → ZMod 2)).comp (splitZModEquiv V).symm.toLinearMap)

private noncomputable def cosetQueryVec {n : Nat} (V : LinearSubspace n)
    (j : Fin (subspaceCodim V)) : Assignment n :=
  zmodToVec ((dotDualEquiv n).symm (cosetCoordLinear V j))

private theorem f2Dot_cosetQueryVec {n : Nat} (V : LinearSubspace n)
    (j : Fin (subspaceCodim V)) (x : Assignment n) :
    f2Dot (cosetQueryVec V j) x = ((subspaceSplitEquiv V).symm x).2 j := by
  dsimp only [f2Dot, cosetQueryVec]
  rw [vecZMod_zmodToVec]
  have heval : dotProduct ((dotDualEquiv n).symm (cosetCoordLinear V j)) (vecZMod x) =
      ((dotDualEquiv n) ((dotDualEquiv n).symm (cosetCoordLinear V j))) (vecZMod x) := rfl
  rw [heval, (dotDualEquiv n).apply_symm_apply]
  have hval : (cosetCoordLinear V j) (vecZMod x) =
      vecZMod ((subspaceSplitEquiv V).symm x).2 j := by
    dsimp only [cosetCoordLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.snd_apply,
      LinearMap.proj_apply]
    rw [splitZModEquiv_symm_vecZMod]
  simp only [hval]
  cases hbit : ((subspaceSplitEquiv V).symm x).2 j <;> simp [vecZMod, hbit]

private noncomputable def subspaceCoordLinear {n : Nat} (V : LinearSubspace n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (subspaceDim V) → ZMod 2) :=
  (LinearMap.fst (ZMod 2) (Fin (subspaceDim V) → ZMod 2)
    (Fin (subspaceCodim V) → ZMod 2)).comp (splitZModEquiv V).symm.toLinearMap

private noncomputable def liftSubspaceVec {n : Nat} (V : LinearSubspace n)
    (b : Assignment (subspaceDim V)) : Assignment n :=
  zmodToVec ((dotDualEquiv n).symm
    ((dotDualEquiv (subspaceDim V) (vecZMod b)).comp (subspaceCoordLinear V)))

private theorem f2Dot_liftSubspaceVec {n : Nat} (V : LinearSubspace n)
    (b : Assignment (subspaceDim V)) (x : Assignment n) :
    f2Dot (liftSubspaceVec V b) x = f2Dot b ((subspaceSplitEquiv V).symm x).1 := by
  dsimp only [f2Dot, liftSubspaceVec]
  rw [vecZMod_zmodToVec]
  have heval : dotProduct ((dotDualEquiv n).symm
      ((dotDualEquiv (subspaceDim V) (vecZMod b)).comp (subspaceCoordLinear V))) (vecZMod x) =
      ((dotDualEquiv n) ((dotDualEquiv n).symm
        ((dotDualEquiv (subspaceDim V) (vecZMod b)).comp (subspaceCoordLinear V))))
        (vecZMod x) := rfl
  rw [heval, (dotDualEquiv n).apply_symm_apply]
  have hval : ((dotDualEquiv (subspaceDim V) (vecZMod b)).comp (subspaceCoordLinear V))
      (vecZMod x) = vecZMod b ⬝ᵥ vecZMod ((subspaceSplitEquiv V).symm x).1 := by
    dsimp only [LinearMap.comp_apply, subspaceCoordLinear, LinearEquiv.coe_coe, LinearMap.fst_apply]
    rw [splitZModEquiv_symm_vecZMod]
    rfl
  simp only [hval]

private noncomputable def liftSubspacePDT {n : Nat} {α : Type} (V : LinearSubspace n) :
    ParityDT (subspaceDim V) α → ParityDT n α
  | .leaf out => .leaf out
  | .branch b k => .branch (liftSubspaceVec V b) fun bit => liftSubspacePDT V (k bit)

private theorem liftSubspacePDT_depth {n : Nat} {α : Type} (V : LinearSubspace n) :
    ∀ T : ParityDT (subspaceDim V) α, (liftSubspacePDT V T).depth = T.depth
  | .leaf _ => rfl
  | .branch _ k => by
      dsimp only [liftSubspacePDT, ParityDT.depth]
      rw [liftSubspacePDT_depth V (k false), liftSubspacePDT_depth V (k true)]

private theorem liftSubspacePDT_eval {n : Nat} {α : Type} (V : LinearSubspace n) :
    ∀ (T : ParityDT (subspaceDim V) α) (x : Assignment n),
      (liftSubspacePDT V T).eval x = T.eval ((subspaceSplitEquiv V).symm x).1
  | .leaf _, _ => rfl
  | .branch b k, x => by
      dsimp only [liftSubspacePDT, ParityDT.eval]
      rw [f2Dot_liftSubspaceVec]
      exact liftSubspacePDT_eval V (k (f2Dot b ((subspaceSplitEquiv V).symm x).1)) x

private noncomputable def cosetOuterPDT {n : Nat} {α : Type} (V : LinearSubspace n)
    (chooseInner : Assignment (subspaceCodim V) → ParityDT n α) :
    (m : Nat) → m ≤ subspaceCodim V → Assignment (subspaceCodim V) → ParityDT n α
  | 0, _, acc => chooseInner acc
  | m + 1, hm, acc =>
      let j : Fin (subspaceCodim V) := ⟨m, hm⟩
      .branch (cosetQueryVec V j) fun bit =>
        cosetOuterPDT V chooseInner m (Nat.le_of_lt hm)
          (fun i => if i = j then bit else acc i)

private theorem cosetOuterPDT_depth {n : Nat} {α : Type} (V : LinearSubspace n)
    (chooseInner : Assignment (subspaceCodim V) → ParityDT n α) (d : Nat)
    (hinner : ∀ c, (chooseInner c).depth ≤ d) :
    ∀ (m : Nat) (hm : m ≤ subspaceCodim V) (acc : Assignment (subspaceCodim V)),
      (cosetOuterPDT V chooseInner m hm acc).depth ≤ m + d
  | 0, _, acc => by simpa [cosetOuterPDT] using hinner acc
  | m + 1, hm, acc => by
      dsimp only [cosetOuterPDT, ParityDT.depth]
      have hF := cosetOuterPDT_depth V chooseInner d hinner m (Nat.le_of_lt hm)
        (fun i => if i = ⟨m, hm⟩ then false else acc i)
      have hT := cosetOuterPDT_depth V chooseInner d hinner m (Nat.le_of_lt hm)
        (fun i => if i = ⟨m, hm⟩ then true else acc i)
      omega

private theorem cosetOuterPDT_eval {n : Nat} {α : Type} (V : LinearSubspace n)
    (chooseInner : Assignment (subspaceCodim V) → ParityDT n α) :
    ∀ (m : Nat) (hm : m ≤ subspaceCodim V) (acc : Assignment (subspaceCodim V)) (x : Assignment n),
      (∀ i : Fin (subspaceCodim V), m ≤ i.val → acc i = ((subspaceSplitEquiv V).symm x).2 i) →
      (cosetOuterPDT V chooseInner m hm acc).eval x =
        (chooseInner ((subspaceSplitEquiv V).symm x).2).eval x
  | 0, _, acc, x, hag => by
      have heq : acc = ((subspaceSplitEquiv V).symm x).2 :=
        funext fun i => hag i (Nat.zero_le i.val)
      simp [cosetOuterPDT, heq]
  | m + 1, hm, acc, x, hag => by
      dsimp only [cosetOuterPDT, ParityDT.eval]
      rw [f2Dot_cosetQueryVec]
      apply cosetOuterPDT_eval V chooseInner m (Nat.le_of_lt hm) _ x
      intro i hi
      by_cases hij : i = ⟨m, hm⟩
      · subst hij; simp
      · have him : m + 1 ≤ i.val := by
          have hne : i.val ≠ m := fun h => hij (Fin.ext h)
          omega
        simp only [hij, ↓reduceIte]
        exact hag i him

/-- **Constructive Coset-Partition `PDT` Lifting (`pdt_lift_coset_partition`):**
If every affine coset restriction `restrictFn f V (cosetRep V c)` possesses a `ParityDT` of depth
at most `d`, then `f` possesses a `ParityDT` of depth at most `subspaceCodim V + d`. -/
theorem pdt_lift_coset_partition {n d : Nat} {α : Type} {f : Assignment n → α}
    (V : LinearSubspace n)
    (hcoset : ∀ c : Assignment (subspaceCodim V),
      HasPDTDepth (restrictFn f V (cosetRep V c)) d) :
    HasPDTDepth f (subspaceCodim V + d) := by
  classical
  let chooseInner : Assignment (subspaceCodim V) → ParityDT n α := fun c =>
    liftSubspacePDT V (Classical.choose (hcoset c))
  refine ⟨cosetOuterPDT V chooseInner (subspaceCodim V) (Nat.le_refl _) (fun _ => false),
    ?_, fun x => ?_⟩
  · refine cosetOuterPDT_depth V chooseInner d (fun c => ?_) (subspaceCodim V) (Nat.le_refl _) _
    dsimp only [chooseInner]
    rw [liftSubspacePDT_depth]
    exact (Classical.choose_spec (hcoset c)).1
  · rw [cosetOuterPDT_eval V chooseInner (subspaceCodim V) (Nat.le_refl _) _ x (fun i hi => by
      have := i.isLt; omega)]
    dsimp only [chooseInner]
    rw [liftSubspacePDT_eval]
    have hcomp := (Classical.choose_spec (hcoset ((subspaceSplitEquiv V).symm x).2)).2
      ((subspaceSplitEquiv V).symm x).1
    rw [hcomp]
    dsimp only [restrictFn]
    have hsplit : vecXor (cosetRep V ((subspaceSplitEquiv V).symm x).2)
        (subspaceEmbed V ((subspaceSplitEquiv V).symm x).1) = x := by
      change (subspaceSplitEquiv V) ((subspaceSplitEquiv V).symm x) = x
      exact (subspaceSplitEquiv V).apply_symm_apply x
    rw [hsplit]

/-- Pull back a two-party communication protocol `DetCommProtocol X Y α` along maps
`gX : X' → X` and `gY : Y' → Y` without increasing communication cost. -/
def detCommPrecomp {X Y X' Y' α : Type} (gX : X' → X) (gY : Y' → Y) :
    DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf out => .leaf out
  | .alice f l r => .alice (fun x' => f (gX x')) (detCommPrecomp gX gY l) (detCommPrecomp gX gY r)
  | .bob g l r => .bob (fun y' => g (gY y')) (detCommPrecomp gX gY l) (detCommPrecomp gX gY r)

/-- `detCommPrecomp` evaluates identically to the original protocol on mapped inputs. -/
theorem detCommPrecomp_eval {X Y X' Y' α : Type} (gX : X' → X) (gY : Y' → Y)
    (π : DetCommProtocol X Y α) (x' : X') (y' : Y') :
    (detCommPrecomp gX gY π).eval x' y' = π.eval (gX x') (gY y') := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
      dsimp only [detCommPrecomp, DetCommProtocol.eval]
      by_cases hfx : f (gX x') = true
      · simp only [hfx, ↓reduceIte, ihR]
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte, ihL]
  | bob g l r ihL ihR =>
      dsimp only [detCommPrecomp, DetCommProtocol.eval]
      by_cases hgy : g (gY y') = true
      · simp only [hgy, ↓reduceIte, ihR]
      · simp only [hgy, Bool.false_eq_true, ↓reduceIte, ihL]

/-- `detCommPrecomp` preserves `ccCost` identically. -/
theorem detCommPrecomp_ccCost {X Y X' Y' α : Type} (gX : X' → X) (gY : Y' → Y)
    (π : DetCommProtocol X Y α) : (detCommPrecomp gX gY π).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [detCommPrecomp, DetCommProtocol.ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [detCommPrecomp, DetCommProtocol.ccCost, ihL, ihR]

/-- **Affine Protocol Restriction (`hasCCCost_restrictFn`):**
Every affine restriction `restrictFn f V a` satisfies `D^{cc}(f|_{a+V} ∘ ⊕) ≤ D^{cc}(f ∘ ⊕)`. -/
theorem hasCCCost_restrictFn {n c : Nat} {α : Type} {f : Assignment n → α}
    (V : LinearSubspace n) (a : Assignment n) (hcc : HasCCCost (xorLift f) c) :
    HasCCCost (xorLift (restrictFn f V a)) c := by
  obtain ⟨π, hcost, hcomp⟩ := hcc
  let gX : Assignment (subspaceDim V) → Assignment n := fun u => vecXor a (subspaceEmbed V u)
  let gY : Assignment (subspaceDim V) → Assignment n := fun v => subspaceEmbed V v
  refine ⟨detCommPrecomp gX gY π, ?_, fun u v => ?_⟩
  · rw [detCommPrecomp_ccCost]; exact hcost
  · rw [detCommPrecomp_eval, hcomp]
    dsimp only [xorLift, restrictFn, gX, gY]
    rw [vecXor_assoc, subspaceEmbed_xor]

/-! ## Section 2: Unconditional Protocol/Sparsity-to-`PDT` Upper Bounds -/

/-- Any Boolean function with Fourier sign sparsity `≤ 1` has `PDT` depth at most `min n 1`
(specifically `0` if constant, `1` if a single parity character `±χ_S`). -/
theorem hasPDTDepth_of_sparsity_le_one {n : Nat} {f : Assignment n → Bool}
    (hsp : fourierSparsity ℚ (boolSign ℚ f) ≤ 1) :
    HasPDTDepth f (min n 1) := by
  classical
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hone : 1 ≤ fourierSparsity ℚ (boolSign ℚ f) := one_le_fourierSparsity_boolSign h2 f
  have heq1 : (fourierSupport ℚ (boolSign ℚ f)).card = 1 := by
    dsimp only [fourierSparsity] at hsp hone; omega
  obtain ⟨S₀, hS₀eq⟩ := Finset.card_eq_one.mp heq1
  have hinv_all : ∀ x : Assignment n,
      boolSign ℚ f x = fourierCoeff ℚ (boolSign ℚ f) S₀ * walshCharF ℚ S₀ x := by
    intro x
    rw [fourier_inversion h2 (boolSign ℚ f) x]
    have hsum : ∑ S : Assignment n, fourierCoeff ℚ (boolSign ℚ f) S * walshCharF ℚ S x =
        ∑ S ∈ fourierSupport ℚ (boolSign ℚ f),
          fourierCoeff ℚ (boolSign ℚ f) S * walshCharF ℚ S x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hSm
      have hz : fourierCoeff ℚ (boolSign ℚ f) S = 0 := by
        by_contra hnz; exact hSm ((mem_fourierSupport (boolSign ℚ f) S).mpr hnz)
      simp [hz]
    rw [hsum, hS₀eq, Finset.sum_singleton]
  have hS₀coeff : fourierCoeff ℚ (boolSign ℚ f) S₀ = 1 ∨
      fourierCoeff ℚ (boolSign ℚ f) S₀ = -1 := by
    have hsq := hinv_all (vecZero n)
    have hsq2 : fourierCoeff ℚ (boolSign ℚ f) S₀ ^ 2 = 1 := by
      have hb := boolSign_sq ℚ f (vecZero n)
      have hw : walshCharF ℚ S₀ (vecZero n) ^ 2 = 1 := by
        rw [sq, walshCharF_mul_self]
      calc
        fourierCoeff ℚ (boolSign ℚ f) S₀ ^ 2
            = (fourierCoeff ℚ (boolSign ℚ f) S₀ * walshCharF ℚ S₀ (vecZero n)) ^ 2 := by
                rw [mul_pow, hw, mul_one]
        _ = (boolSign ℚ f (vecZero n)) ^ 2 := by rw [← hsq]
        _ = 1 := hb
    exact sq_eq_one_iff.mp hsq2
  by_cases hzero : S₀ = vecZero n
  · have hconst : ∃ c₀ : Bool, ∀ x : Assignment n, f x = c₀ := by
      refine ⟨f (vecZero n), fun x => ?_⟩
      apply walshSignF_injective h2
      change boolSign ℚ f x = boolSign ℚ f (vecZero n)
      rw [hinv_all x, hinv_all (vecZero n), hzero, walshCharF_zero_left, walshCharF_zero_left]
    obtain ⟨c₀, hc₀⟩ := hconst
    exact ⟨.leaf c₀, Nat.zero_le _, fun x => (hc₀ x).symm⟩
  · have hn1 : 1 ≤ n := by
      by_contra hn0
      have hnz : n = 0 := by omega
      subst hnz
      apply hzero
      funext i
      exact Fin.elim0 i
    have hmin : min n 1 = 1 := by omega
    rw [hmin]
    rcases hS₀coeff with hc1 | hcm1
    · refine ⟨.branch S₀ (fun b => .leaf b), by simp [ParityDT.depth], fun x => ?_⟩
      dsimp only [ParityDT.eval]
      apply walshSignF_injective h2
      change walshSignF ℚ (f2Dot S₀ x) = boolSign ℚ f x
      rw [hinv_all x, hc1, one_mul]; rfl
    · refine ⟨.branch S₀ (fun b => .leaf (!b)), by simp [ParityDT.depth], fun x => ?_⟩
      dsimp only [ParityDT.eval]
      apply walshSignF_injective h2
      change walshSignF ℚ (!(f2Dot S₀ x)) = boolSign ℚ f x
      rw [hinv_all x, hcm1]
      dsimp only [walshCharF]
      cases (f2Dot S₀ x) <;> simp [walshSignF]

private theorem codim_orthComp_singleton {n : Nat} {a : Assignment n} (ha : a ≠ vecZero n) :
    subspaceCodim (orthComp (Submodule.span (ZMod 2) {vecZMod a})) = 1 := by
  let V := orthComp (Submodule.span (ZMod 2) {vecZMod a})
  change subspaceCodim V = 1
  rw [← subspaceDim_orthComp V]
  have hVV : orthComp V = Submodule.span (ZMod 2) {vecZMod a} := orthComp_orthComp _
  rw [hVV]
  dsimp only [subspaceDim]
  have haz : vecZMod a ≠ 0 := by
    intro hz; apply ha; apply vecZMod_injective; simpa [vecZMod_zero] using hz
  exact finrank_span_singleton haz

/-- **Pairwise Fourier-Sparsity Collapse (`pairwise_sparsity_drop`):**
If `S₁ ≠ S₂` both lie in `fourierSupport ℚ (boolSign ℚ f)`, then restricting along the
codimension-`1` hyperplane orthogonal to `S₁ ⊕ S₂` strictly decreases `fourierSparsity` on
every affine coset (`sparsity_±(f|_{a₀ + V}) + 1 ≤ sparsity_±(f)`). -/
theorem pairwise_sparsity_drop {n : Nat} {f : Assignment n → Bool} {S₁ S₂ : Assignment n}
    (h1 : S₁ ∈ fourierSupport ℚ (boolSign ℚ f))
    (h2m : S₂ ∈ fourierSupport ℚ (boolSign ℚ f)) (hne : S₁ ≠ S₂) :
    let V := orthComp (Submodule.span (ZMod 2) {vecZMod (vecXor S₁ S₂)})
    subspaceCodim V = 1 ∧
      ∀ a₀ : Assignment n,
        fourierSparsity ℚ (boolSign ℚ (restrictFn f V a₀)) + 1 ≤
          fourierSparsity ℚ (boolSign ℚ f) := by
  classical
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  let a := vecXor S₁ S₂
  let V := orthComp (Submodule.span (ZMod 2) {vecZMod a})
  have ha : a ≠ vecZero n := by
    intro hz
    exact hne ((vecXor_eq_zero_iff S₁ S₂).mp hz)
  refine ⟨codim_orthComp_singleton ha, fun a₀ => ?_⟩
  have hadj : adjointProj V S₁ = adjointProj V S₂ := by
    have hxor0 : adjointProj V a = vecZero (subspaceDim V) := by
      rw [adjointProj_eq_zero_iff]
      have hVV : orthComp V = Submodule.span (ZMod 2) {vecZMod a} := orthComp_orthComp _
      rw [hVV]
      exact Submodule.subset_span (Set.mem_singleton (vecZMod a))
    have hproj := adjointProj_xor V S₁ S₂
    change adjointProj V a = vecXor (adjointProj V S₁) (adjointProj V S₂) at hproj
    rw [hxor0] at hproj
    exact (vecXor_eq_zero_iff (adjointProj V S₁) (adjointProj V S₂)).mp hproj.symm
  have hsub : fourierSupport ℚ (boolSign ℚ (restrictFn f V a₀)) ⊆
      ((fourierSupport ℚ (boolSign ℚ f)).erase S₂).image (adjointProj V) := by
    intro T hT
    have hTnz : fourierCoeff ℚ (boolSign ℚ (restrictFn f V a₀)) T ≠ 0 :=
      (mem_fourierSupport _ T).mp hT
    have hrf : boolSign ℚ (restrictFn f V a₀) = restrictFn (boolSign ℚ f) V a₀ := rfl
    rw [hrf, fourierCoeff_restrictFn h2q (boolSign ℚ f) V a₀ T] at hTnz
    have hex : ∃ S ∈ Finset.univ.filter (fun S => adjointProj V S = T),
        walshCharF ℚ S a₀ * fourierCoeff ℚ (boolSign ℚ f) S ≠ 0 := by
      by_contra hnone
      apply hTnz
      apply Finset.sum_eq_zero
      intro S hS
      by_contra hnz
      exact hnone ⟨S, hS, hnz⟩
    obtain ⟨S, hSf, hSnz⟩ := hex
    have hSproj : adjointProj V S = T := (Finset.mem_filter.mp hSf).2
    have hSsupp : S ∈ fourierSupport ℚ (boolSign ℚ f) := by
      rw [mem_fourierSupport]
      intro hz; apply hSnz; simp [hz]
    rw [Finset.mem_image]
    by_cases hSS2 : S = S₂
    · refine ⟨S₁, Finset.mem_erase.mpr ⟨hne, h1⟩, ?_⟩
      rw [hadj, ← hSS2, hSproj]
    · exact ⟨S, Finset.mem_erase.mpr ⟨hSS2, hSsupp⟩, hSproj⟩
  have hcard : (fourierSupport ℚ (boolSign ℚ (restrictFn f V a₀))).card ≤
      ((fourierSupport ℚ (boolSign ℚ f)).erase S₂).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have herase : ((fourierSupport ℚ (boolSign ℚ f)).erase S₂).card + 1 =
      (fourierSupport ℚ (boolSign ℚ f)).card := Finset.card_erase_add_one h2m
  change (fourierSupport ℚ (boolSign ℚ (restrictFn f V a₀))).card + 1 ≤
    (fourierSupport ℚ (boolSign ℚ f)).card
  omega

/-- **Unconditional Fourier-Sparsity `PDT` Bound (`hasPDTDepth_le_fourierSparsity`):**
Every Boolean function `f : Assignment n → Bool` satisfies
`PDT(f) ≤ min n (fourierSparsity ℚ (boolSign ℚ f))`. -/
theorem hasPDTDepth_le_fourierSparsity :
    ∀ (r : Nat) {n : Nat} (f : Assignment n → Bool),
      fourierSparsity ℚ (boolSign ℚ f) ≤ r → HasPDTDepth f (min n r) := by
  intro r
  induction r with
  | zero =>
      intro n f h0
      have hone := one_le_fourierSparsity_boolSign (by norm_num : (2 : ℚ) ≠ 0) f
      omega
  | succ r ih =>
      intro n f hr
      by_cases h1 : fourierSparsity ℚ (boolSign ℚ f) ≤ 1
      · refine (hasPDTDepth_of_sparsity_le_one h1).mono ?_
        omega
      · have hgt1 : 1 < fourierSparsity ℚ (boolSign ℚ f) := by omega
        have hn1 : 1 ≤ n := by
          by_contra hn0
          have hnz : n = 0 := by omega
          subst hnz
          have hcard : (fourierSupport ℚ (boolSign ℚ f)).card ≤ 1 := by
            have hsub : fourierSupport ℚ (boolSign ℚ f) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.card_le_card hsub
            simpa using hle
          dsimp only [fourierSparsity] at hgt1
          omega
        have hex2 : ∃ S₁ S₂, S₁ ∈ fourierSupport ℚ (boolSign ℚ f) ∧
            S₂ ∈ fourierSupport ℚ (boolSign ℚ f) ∧ S₁ ≠ S₂ :=
          Finset.one_lt_card_iff.mp hgt1
        obtain ⟨S₁, S₂, hS₁, hS₂, hne⟩ := hex2
        have hdrop := pairwise_sparsity_drop hS₁ hS₂ hne
        let V := orthComp (Submodule.span (ZMod 2) {vecZMod (vecXor S₁ S₂)})
        have hcodim : subspaceCodim V = 1 := hdrop.1
        have hdim_lt : subspaceDim V ≤ n - 1 := by
          have := subspaceDim_add_subspaceCodim V
          omega
        have hlifts : ∀ c : Assignment (subspaceCodim V),
            HasPDTDepth (restrictFn f V (cosetRep V c)) (min (subspaceDim V) r) := by
          intro c
          have hdrop_c : fourierSparsity ℚ (boolSign ℚ (restrictFn f V (cosetRep V c))) + 1 ≤
              fourierSparsity ℚ (boolSign ℚ f) := hdrop.2 (cosetRep V c)
          exact ih (restrictFn f V (cosetRep V c)) (by omega)
        have hres := pdt_lift_coset_partition V hlifts
        refine hres.mono ?_
        rw [hcodim]
        omega

/-- **Unconditional Exponential Protocol-to-`PDT` Reduction:**
`HasCCCost (xorLift f) c → HasPDTDepth f (min n (2 ^ c))` (`PDT(f) ≤ min(n, 2^{D^{cc}(f ∘ ⊕)})`). -/
theorem hasPDTDepth_le_min_n_two_pow_ccCost {n c : Nat} {f : Assignment n → Bool}
    (hcc : HasCCCost (xorLift f) c) : HasPDTDepth f (min n (2 ^ c)) :=
  hasPDTDepth_le_fourierSparsity (2 ^ c) f (fourierSparsity_le_two_pow_ccCost hcc).1

private theorem sum_bitSubset_subcube_zmod2_self {n : Nat} (S₀ y : Assignment n)
    (hy : ∀ i : Fin n, S₀ i = true → y i = false) :
    (∑ u ∈ Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true),
        (if bitSubset S₀ (vecXor y u) then (1 : ZMod 2) else 0)) = 1 := by
  classical
  let s : Finset (Assignment n) :=
    Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true ∧ bitSubset S₀ (vecXor y u) = true)
  have hsum_card : (∑ u ∈ Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true),
      (if bitSubset S₀ (vecXor y u) then (1 : ZMod 2) else 0)) = (s.card : ZMod 2) := by
    rw [Finset.sum_filter]
    symm
    calc
      (s.card : ZMod 2) = ∑ _u ∈ s, (1 : ZMod 2) := by simp
      _ = ∑ u : Assignment n,
            if bitSubset u S₀ = true ∧ bitSubset S₀ (vecXor y u) = true then 1 else 0 :=
          Finset.sum_filter _ _
      _ = ∑ u : Assignment n,
            if bitSubset u S₀ = true then (if bitSubset S₀ (vecXor y u) = true then 1 else 0)
            else 0 := by
          refine Finset.sum_congr rfl fun u _ => by
            by_cases hu : bitSubset u S₀ = true <;> by_cases ht : bitSubset S₀ (vecXor y u) = true <;>
              simp [hu, ht]
  have hsing : s = {S₀} := by
    ext u
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hu1, hu2⟩
      funext i
      rw [bitSubset_eq_true] at hu1 hu2
      by_cases hSi : S₀ i = true
      · have hx := hu2 i hSi
        have hyi := hy i hSi
        simp [vecXor, hyi] at hx
        exact hx.trans hSi.symm
      · have hSf : S₀ i = false := Bool.eq_false_iff.mpr hSi
        by_cases hui : u i = true
        · exact absurd (hu1 i hui) (by rw [hSf]; decide)
        · rw [Bool.eq_false_iff.mpr hui, hSf]
    · intro hu
      rw [hu]
      refine ⟨(bitSubset_eq_true S₀ S₀).mpr fun _ h => h,
        (bitSubset_eq_true S₀ (vecXor y S₀)).mpr fun i hSi => ?_⟩
      simp [vecXor, hy i hSi, hSi]
  rw [hsum_card, hsing, Finset.card_singleton]
  simp

private theorem sum_bitSubset_subcube_zmod2_of_not_superset {n : Nat} (T S₀ y : Assignment n)
    (hnot : ∃ i₀ : Fin n, S₀ i₀ = true ∧ T i₀ = false) :
    (∑ u ∈ Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true),
        (if bitSubset T (vecXor y u) then (1 : ZMod 2) else 0)) = 0 := by
  classical
  obtain ⟨i₀, hS₀i, hTi⟩ := hnot
  let s : Finset (Assignment n) :=
    Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true ∧ bitSubset T (vecXor y u) = true)
  have hsum_card : (∑ u ∈ Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true),
      (if bitSubset T (vecXor y u) then (1 : ZMod 2) else 0)) = (s.card : ZMod 2) := by
    rw [Finset.sum_filter]
    symm
    calc
      (s.card : ZMod 2) = ∑ _u ∈ s, (1 : ZMod 2) := by simp
      _ = ∑ u : Assignment n,
            if bitSubset u S₀ = true ∧ bitSubset T (vecXor y u) = true then 1 else 0 :=
          Finset.sum_filter _ _
      _ = ∑ u : Assignment n,
            if bitSubset u S₀ = true then (if bitSubset T (vecXor y u) = true then 1 else 0)
            else 0 := by
          refine Finset.sum_congr rfl fun u _ => by
            by_cases hu : bitSubset u S₀ = true <;> by_cases ht : bitSubset T (vecXor y u) = true <;>
              simp [hu, ht]
  let s0 : Finset (Assignment n) := s.filter fun u => u i₀ = false
  let s1 : Finset (Assignment n) := s.filter fun u => u i₀ = true
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    have h0 : u i₀ = false := (Finset.mem_filter.mp hu0).2
    have h1 : u i₀ = true := (Finset.mem_filter.mp hu1).2
    rw [h0] at h1; exact Bool.noConfusion h1
  have hunion : s = s0 ∪ s1 := by
    ext u
    simp only [s0, s1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      by_cases hui : u i₀ = true
      · exact Or.inr ⟨hu, hui⟩
      · exact Or.inl ⟨hu, Bool.eq_false_iff.mpr hui⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hbij : s0.card = s1.card := by
    refine Finset.card_bij (fun u _ => vecXor u (vecUnit n i₀)) ?_ ?_ ?_
    · intro u hu
      have hum := Finset.mem_filter.mp hu
      have hus := (Finset.mem_filter.mp hum.1).2
      have hu0 : u i₀ = false := hum.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
      · rw [bitSubset_eq_true]
        intro i hui
        by_cases hi : i = i₀
        · subst hi; exact hS₀i
        · have h1 : u i = true := by simpa [vecXor, vecUnit, hi] using hui
          exact (bitSubset_eq_true u S₀).mp hus.1 i h1
      · rw [bitSubset_eq_true]
        intro i hTii
        have hi : i ≠ i₀ := by intro heq; subst heq; rw [hTi] at hTii; exact Bool.noConfusion hTii
        have hsub := (bitSubset_eq_true T (vecXor y u)).mp hus.2 i hTii
        simpa [vecXor, vecUnit, hi] using hsub
      · simp [vecXor, vecUnit, hu0]
    · intro u₁ _ u₂ _ heq
      have h := congrArg (fun z => vecXor z (vecUnit n i₀)) heq
      simpa using h
    · intro u hu
      have hum := Finset.mem_filter.mp hu
      have hus := (Finset.mem_filter.mp hum.1).2
      have hu1 : u i₀ = true := hum.2
      refine ⟨vecXor u (vecUnit n i₀), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
      · rw [bitSubset_eq_true]
        intro i hui
        by_cases hi : i = i₀
        · subst hi; exact hS₀i
        · have h1 : u i = true := by simpa [vecXor, vecUnit, hi] using hui
          exact (bitSubset_eq_true u S₀).mp hus.1 i h1
      · rw [bitSubset_eq_true]
        intro i hTii
        have hi : i ≠ i₀ := by intro heq; subst heq; rw [hTi] at hTii; exact Bool.noConfusion hTii
        have hsub := (bitSubset_eq_true T (vecXor y u)).mp hus.2 i hTii
        simpa [vecXor, vecUnit, hi] using hsub
      · simp [vecXor, vecUnit, hu1]
      · simp
  have hcard : s.card = s0.card + s1.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
  have h20 : ((2 : Nat) : ZMod 2) = 0 := by decide
  rw [hsum_card, hcard, ← hbij, ← two_mul, Nat.cast_mul, h20, zero_mul]

/-- **Unconditional `𝔽₂`-Polynomial Density Lower Bound (`nonzero_anf_density_lb`):**
Every Boolean function `h : Assignment n → Bool` that is not identically `false` takes value
`true` on at least `2 ^ (n - f2Deg h)` inputs, so `(1 : ℝ) ≤ (r + 1) * μ(h)` where
`r = fourierSparsity ℚ (boolSign ℚ h)`. -/
theorem nonzero_anf_density_lb {n : Nat} {h : Assignment n → Bool}
    (hne : ∃ x : Assignment n, h x = true) :
    2 ^ (n - f2Deg h) ≤ (Finset.univ.filter fun z : Assignment n => h z = true).card ∧
    (1 : ℝ) ≤ ((fourierSparsity ℚ (boolSign ℚ h) : ℝ) + 1) *
      fourierCoeff ℝ (boolZeroOne ℝ h) (vecZero n) := by
  classical
  have hsupp_ne : (anfSupport h).Nonempty := by
    by_contra hem
    have hem' : anfSupport h = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    obtain ⟨x, hx⟩ := hne
    have hinv := anf_inversion h x
    have hall0 : ∀ S : Assignment n, anfCoeff h S = 0 := by
      intro S
      by_contra hnz
      have hmem : S ∈ anfSupport h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      rw [hem'] at hmem
      cases hmem
    simp [hall0, hx] at hinv
  obtain ⟨S₀, hS₀mem, hS₀max⟩ := Finset.exists_max_image (anfSupport h) hammingWeight hsupp_ne
  have hS₀coeff : anfCoeff h S₀ = 1 := by
    have hnz : anfCoeff h S₀ ≠ 0 := (Finset.mem_filter.mp hS₀mem).2
    rcases zmod2_cases (anfCoeff h S₀) with h0 | h1
    · exact False.elim (hnz h0)
    · exact h1
  have hf2deg_eq : f2Deg h = hammingWeight S₀ := by
    apply le_antisymm
    · exact Finset.sup_le fun S hS => hS₀max S hS
    · exact Finset.le_sup (f := hammingWeight) hS₀mem
  let Yset : Finset (Assignment n) :=
    Finset.univ.filter fun y : Assignment n => ∀ i : Fin n, S₀ i = true → y i = false
  have hcoset_hit : ∀ y ∈ Yset, ∃ u : Assignment n,
      bitSubset u S₀ = true ∧ h (vecXor y u) = true := by
    intro y hy
    have hy' : ∀ i : Fin n, S₀ i = true → y i = false := (Finset.mem_filter.mp hy).2
    by_contra hnone
    have hsum0 : ∑ u ∈ Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true),
        (if h (vecXor y u) then (1 : ZMod 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have huf : h (vecXor y u) = false := by
        cases hvu : h (vecXor y u)
        · rfl
        · exact False.elim (hnone ⟨u, (Finset.mem_filter.mp hu).2, hvu⟩)
      simp [huf]
    have hsum1 : ∑ u ∈ Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true),
        (if h (vecXor y u) then (1 : ZMod 2) else 0) = 1 := by
      have hexp : ∀ u : Assignment n,
          (if h (vecXor y u) then (1 : ZMod 2) else 0) =
            ∑ T : Assignment n, anfCoeff h T * (if bitSubset T (vecXor y u) then 1 else 0) :=
        fun u => anf_inversion h (vecXor y u)
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hterm : ∀ T : Assignment n,
          (∑ u ∈ Finset.univ.filter (fun u : Assignment n => bitSubset u S₀ = true),
              anfCoeff h T * (if bitSubset T (vecXor y u) then (1 : ZMod 2) else 0)) =
            if T = S₀ then 1 else 0 := by
        intro T
        rw [← Finset.mul_sum]
        by_cases hTS : T = S₀
        · subst hTS
          rw [sum_bitSubset_subcube_zmod2_self T y hy', hS₀coeff, mul_one]
          simp
        · rw [ite_eq_right (fun h => False.elim (hTS h))]
          by_cases hnot : ∃ i₀ : Fin n, S₀ i₀ = true ∧ T i₀ = false
          · rw [sum_bitSubset_subcube_zmod2_of_not_superset T S₀ y hnot, mul_zero]
          · have hsup : ∀ i : Fin n, S₀ i = true → T i = true := fun i hi => by
              cases hTi : T i
              · exact False.elim (hnot ⟨i, hi, hTi⟩)
              · rfl
            have hTnot : anfCoeff h T = 0 := by
              by_contra hTnz
              have hTmem : T ∈ anfSupport h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTnz⟩
              have hle := hS₀max T hTmem
              have hlt : hammingWeight S₀ < hammingWeight T := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun i hi => Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hsup i (Finset.mem_filter.mp hi).2⟩, ?_⟩
                intro heq
                apply hTS
                funext i
                have hi1 : i ∈ Finset.univ.filter (fun j => T j = true) ↔
                    i ∈ Finset.univ.filter (fun j => S₀ j = true) := by rw [heq]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
                cases hTi : T i <;> cases hSi : S₀ i
                · rfl
                · exfalso; have := hi1.mpr hSi; rw [hTi] at this; exact Bool.noConfusion this
                · exfalso; have := hi1.mp hTi; rw [hSi] at this; exact Bool.noConfusion this
                · rfl
              omega
            rw [hTnot, zero_mul]
      rw [Finset.sum_congr rfl fun T _ => hterm T]
      simp
    rw [hsum0] at hsum1
    exact one_ne_zero hsum1.symm
  let pickU : Assignment n → Assignment n := fun y =>
    if hy : y ∈ Yset then Classical.choose (hcoset_hit y hy) else vecZero n
  let Zset := Finset.univ.filter fun z : Assignment n => h z = true
  have hY_le_Z : Yset.card ≤ Zset.card := by
    refine Finset.card_le_card_of_injOn (fun y => vecXor y (pickU y)) ?_ ?_
    · intro y hy
      have hyf : y ∈ Yset := Finset.mem_coe.mp hy
      have hspec := Classical.choose_spec (hcoset_hit y hyf)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [pickU, hyf, ↓reduceDIte]
      exact hspec.2
    · intro y₁ hy₁ y₂ hy₂ heq
      have hy₁f : y₁ ∈ Yset := Finset.mem_coe.mp hy₁
      have hy₂f : y₂ ∈ Yset := Finset.mem_coe.mp hy₂
      have hy₁' : ∀ i : Fin n, S₀ i = true → y₁ i = false := (Finset.mem_filter.mp hy₁f).2
      have hy₂' : ∀ i : Fin n, S₀ i = true → y₂ i = false := (Finset.mem_filter.mp hy₂f).2
      have hu₁ : bitSubset (pickU y₁) S₀ = true := by
        simp only [pickU, hy₁f, ↓reduceDIte]
        exact (Classical.choose_spec (hcoset_hit y₁ hy₁f)).1
      have hu₂ : bitSubset (pickU y₂) S₀ = true := by
        simp only [pickU, hy₂f, ↓reduceDIte]
        exact (Classical.choose_spec (hcoset_hit y₂ hy₂f)).1
      funext i
      have hi := congrFun heq i
      by_cases hSi : S₀ i = true
      · rw [hy₁' i hSi, hy₂' i hSi]
      · have hSf : S₀ i = false := Bool.eq_false_iff.mpr hSi
        have hu1i : pickU y₁ i = false := by
          cases hpu : pickU y₁ i
          · rfl
          · exfalso; have := (bitSubset_eq_true _ _).mp hu₁ i hpu; rw [hSf] at this
            exact Bool.noConfusion this
        have hu2i : pickU y₂ i = false := by
          cases hpu : pickU y₂ i
          · rfl
          · exfalso; have := (bitSubset_eq_true _ _).mp hu₂ i hpu; rw [hSf] at this
            exact Bool.noConfusion this
        simpa [vecXor, hu1i, hu2i] using hi
  let outSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => S₀ i = false
  have hY_card : Yset.card = 2 ^ outSet.card := by
    let eOut : Yset ≃ (outSet → Bool) :=
      { toFun := fun y i => y.1 i.1
        invFun := fun g => ⟨fun i => if hi : S₀ i = false then g ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hi⟩⟩ else false,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hSi => by
            have hnf : ¬ (S₀ i = false) := by rw [hSi]; decide
            simp [hnf]⟩⟩
        left_inv := fun y => by
          ext i
          by_cases hSf : S₀ i = false
          · simp [hSf]
          · have hSt : S₀ i = true := by
              cases hS0 : S₀ i
              · exact False.elim (hSf hS0)
              · rfl
            simp [hSf, (Finset.mem_filter.mp y.2).2 i hSt]
        right_inv := fun g => by
          ext i
          have hSf : S₀ i.1 = false := (Finset.mem_filter.mp i.2).2
          simp [hSf] }
    have hc := Fintype.card_congr eOut
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hc
    exact hc
  have hout_eq : outSet.card = n - hammingWeight S₀ := by
    have hdisj : Disjoint outSet (Finset.univ.filter fun i => S₀ i = true) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have a1 : S₀ i = false := (Finset.mem_filter.mp h1).2
      have a2 : S₀ i = true := (Finset.mem_filter.mp h2).2
      rw [a1] at a2; exact Bool.noConfusion a2
    have hun : outSet ∪ (Finset.univ.filter fun i => S₀ i = true) = Finset.univ := by
      ext i; simp only [outSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases S₀ i <;> simp
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hcard
    dsimp only [hammingWeight]; omega
  have hlb : 2 ^ (n - f2Deg h) ≤ Zset.card := by
    rw [hf2deg_eq, ← hout_eq, ← hY_card]
    exact hY_le_Z
  refine ⟨hlb, ?_⟩
  have h2deg := two_pow_f2Deg_le_fourierSparsity_zeroOne hne
  have hsp_diff := (fourierSparsity_boolZeroOne_diff_le_one (by norm_num : (2 : ℚ) ≠ 0) h).1
  have hsp_le : 2 ^ f2Deg h ≤ fourierSparsity ℚ (boolSign ℚ h) + 1 := h2deg.trans hsp_diff
  have hμ_eq : fourierCoeff ℝ (boolZeroOne ℝ h) (vecZero n) =
      (Zset.card : ℝ) / (2 ^ n : ℝ) := by
    dsimp only [fourierCoeff, Zset]
    rw [Finset.sum_congr rfl fun x _ => by
      rw [walshCharF_zero_left, mul_one]]
    have hsumZ : ∑ x : Assignment n, boolZeroOne ℝ h x = (Zset.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [boolZeroOne]
      cases h x <;> simp
    rw [hsumZ, div_eq_inv_mul]
  have hdeg_le_n : f2Deg h ≤ n := by
    rw [hf2deg_eq]
    dsimp only [hammingWeight]
    exact (Finset.card_filter_le Finset.univ _).trans (by simp)
  have hpow_mul : 2 ^ f2Deg h * 2 ^ (n - f2Deg h) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hdeg_le_n]
  have hnat : 2 ^ n ≤ (fourierSparsity ℚ (boolSign ℚ h) + 1) * Zset.card := by
    calc
      2 ^ n = 2 ^ f2Deg h * 2 ^ (n - f2Deg h) := hpow_mul.symm
      _ ≤ (fourierSparsity ℚ (boolSign ℚ h) + 1) * Zset.card := Nat.mul_le_mul hsp_le hlb
  have hreal : (2 ^ n : ℝ) ≤ ((fourierSparsity ℚ (boolSign ℚ h) : ℝ) + 1) * (Zset.card : ℝ) := by
    exact_mod_cast hnat
  rw [hμ_eq]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [← mul_div_assoc, one_le_div hpos]
  exact hreal

/-- **Non-Constant Minority-Sign Fourier Margin Bound (`nonconst_minority_margin_lb`):**
If `f : Assignment n → Bool` is non-constant, then `1 - |f_±̂(0)| ≥ 2 / (sparsity_±(f) + 1)`. -/
theorem nonconst_minority_margin_lb {n : Nat} {f : Assignment n → Bool}
    (hnc : ¬ ∃ c₀ : Bool, ∀ x : Assignment n, f x = c₀) :
    (2 : ℝ) / ((fourierSparsity ℚ (boolSign ℚ f) : ℝ) + 1) ≤
      1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| := by
  classical
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  have hboth : (∃ x : Assignment n, f x = true) ∧ (∃ y : Assignment n, f y = false) := by
    constructor
    · by_contra hnt
      apply hnc
      refine ⟨false, fun x => ?_⟩
      cases hfx : f x
      · rfl
      · exact False.elim (hnt ⟨x, hfx⟩)
    · by_contra hnf
      apply hnc
      refine ⟨true, fun x => ?_⟩
      cases hfx : f x
      · exact False.elim (hnf ⟨x, hfx⟩)
      · rfl
  let μ0 := fourierCoeff ℝ (boolSign ℝ f) (vecZero n)
  have hsp_neg : fourierSparsity ℚ (boolSign ℚ (fun x => !f x)) =
      fourierSparsity ℚ (boolSign ℚ f) := by
    dsimp only [fourierSparsity, fourierSupport]
    congr 1
    ext S
    have hcoeff_neg : fourierCoeff ℚ (boolSign ℚ (fun x => !f x)) S =
        -fourierCoeff ℚ (boolSign ℚ f) S := by
      have heq : boolSign ℚ (fun x => !f x) = fun x => -boolSign ℚ f x := by
        funext x; dsimp only [boolSign]; cases f x <;> simp [walshSignF]
      rw [heq, fourierCoeff_neg]
    simp [hcoeff_neg]
  by_cases hsign : 0 ≤ μ0
  · have hμ0_eq : μ0 = 1 - 2 * fourierCoeff ℝ (boolZeroOne ℝ f) (vecZero n) := by
      have h0 := fourierCoeff_boolZeroOne_zero h2 f
      dsimp only [μ0] at h0 ⊢
      linarith
    have hlb := (nonzero_anf_density_lb hboth.1).2
    have hdenom : (0 : ℝ) < (fourierSparsity ℚ (boolSign ℚ f) : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hsign, hμ0_eq]
    have hmul : (2 : ℝ) ≤ ((fourierSparsity ℚ (boolSign ℚ f) : ℝ) + 1) *
        (2 * fourierCoeff ℝ (boolZeroOne ℝ f) (vecZero n)) := by linarith
    have hdiv := (div_le_iff₀ hdenom).mpr (by linarith :
      2 ≤ (1 - (1 - 2 * fourierCoeff ℝ (boolZeroOne ℝ f) (vecZero n))) *
        ((fourierSparsity ℚ (boolSign ℚ f) : ℝ) + 1))
    exact hdiv
  · push Not at hsign
    let f' : Assignment n → Bool := fun x => !f x
    have hne' : ∃ y : Assignment n, f' y = true := by
      obtain ⟨y, hy⟩ := hboth.2
      exact ⟨y, by simp [f', hy]⟩
    have hμ_neg : fourierCoeff ℝ (boolSign ℝ f') (vecZero n) = -μ0 := by
      have heq : boolSign ℝ f' = fun x => -boolSign ℝ f x := by
        funext x; dsimp only [f', boolSign]; cases f x <;> simp [walshSignF]
      dsimp only [μ0]
      rw [heq, fourierCoeff_neg]
    have hμ0_eq : -μ0 = 1 - 2 * fourierCoeff ℝ (boolZeroOne ℝ f') (vecZero n) := by
      have h0 := fourierCoeff_boolZeroOne_zero h2 f'
      rw [hμ_neg] at h0
      linarith
    have hlb := (nonzero_anf_density_lb hne').2
    rw [hsp_neg] at hlb
    have hdenom : (0 : ℝ) < (fourierSparsity ℚ (boolSign ℚ f) : ℝ) + 1 := by positivity
    rw [abs_of_neg hsign, hμ0_eq]
    have hdiv := (div_le_iff₀ hdenom).mpr (by linarith :
      2 ≤ (1 - (1 - 2 * fourierCoeff ℝ (boolZeroOne ℝ f') (vecZero n))) *
        ((fourierSparsity ℚ (boolSign ℚ f) : ℝ) + 1))
    exact hdiv

private theorem abs_add_eq_of_mul_nonneg {x y : ℝ} (hxy : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
      · push Not at hy
        exfalso
        have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hlt : x * y < 0 := mul_neg_of_pos_of_neg hxpos hy
        linarith
      · push Not at hx
        exfalso
        have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
        have hlt : x * y < 0 := mul_neg_of_neg_of_pos hx hypos
        linarith
      · push Not at hx hy
        rw [abs_of_neg hx, abs_of_neg hy, abs_of_neg (add_neg hx hy)]
        ring

private theorem single_step_l1_bias_boost {n m : Nat} (hm : 1 ≤ m)
    {f : Assignment n → Bool}
    (hL1 : fourierL1 ℝ (boolSign ℝ f) ≤ (m : ℝ))
    (hlt : |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| < 1) :
    ∃ (V : LinearSubspace n) (a₁ : Assignment n),
      subspaceCodim V = 1 ∧
      1 - |fourierCoeff ℝ (boolSign ℝ (restrictFn f V a₁)) (vecZero (subspaceDim V))| ≤
        ((m - 1 : ℝ) / (m : ℝ)) * (1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)|) := by
  classical
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  let g := boolSign ℝ f
  let α0 := |fourierCoeff ℝ g (vecZero n)|
  have hp := parseval_boolSign h2 f
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hp
  have hα0_sq_lt : fourierCoeff ℝ g (vecZero n) ^ 2 < 1 := by
    have hsq := sq_abs (fourierCoeff ℝ g (vecZero n))
    have hab : α0 ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg (fourierCoeff ℝ g (vecZero n))]
    simpa [g, α0] using hab
  have hrem_pos : 0 < ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ g S ^ 2 := by
    change fourierCoeff ℝ g (vecZero n) ^ 2 +
      ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ g S ^ 2 = 1 at hp
    linarith
  have hne : (Finset.univ.erase (vecZero n) : Finset (Assignment n)).Nonempty := by
    by_contra hem
    have hem' := Finset.not_nonempty_iff_eq_empty.mp hem
    rw [hem', Finset.sum_empty] at hrem_pos
    exact lt_irrefl 0 hrem_pos
  obtain ⟨S₁, hS₁mem, hS₁max⟩ := Finset.exists_max_image
    (Finset.univ.erase (vecZero n)) (fun S => |fourierCoeff ℝ g S|) hne
  have hS₁nz : S₁ ≠ vecZero n := (Finset.mem_erase.mp hS₁mem).1
  let L := fourierL1 ℝ g
  have hL_rem : ∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ g S| = L - α0 := by
    dsimp only [L, fourierL1, α0]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))]
    ring
  have hrem_le : ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ g S ^ 2 ≤
      |fourierCoeff ℝ g S₁| * (L - α0) := by
    rw [← hL_rem, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [← sq_abs (fourierCoeff ℝ g S), sq]
    exact mul_le_mul_of_nonneg_right (hS₁max S hS) (abs_nonneg _)
  have hL_le_m : L - α0 ≤ (m : ℝ) := by
    have hαnn : 0 ≤ α0 := abs_nonneg _
    have hLg : L ≤ (m : ℝ) := hL1
    linarith
  have h1_sub_le : 1 - α0 ≤ |fourierCoeff ℝ g S₁| * (m : ℝ) := by
    have hsq_eq : (1 - α0) * (1 + α0) = 1 - fourierCoeff ℝ g (vecZero n) ^ 2 := by
      rw [← sq_abs (fourierCoeff ℝ g (vecZero n))]; dsimp only [α0]; ring
    have hrem_eq : 1 - fourierCoeff ℝ g (vecZero n) ^ 2 =
        ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ g S ^ 2 := by
      change fourierCoeff ℝ g (vecZero n) ^ 2 +
        ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ g S ^ 2 = 1 at hp
      linarith
    have hle1 : (1 - α0) ≤ (1 - α0) * (1 + α0) := by nlinarith [abs_nonneg (fourierCoeff ℝ g (vecZero n))]
    have hle2 : |fourierCoeff ℝ g S₁| * (L - α0) ≤ |fourierCoeff ℝ g S₁| * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hL_le_m (abs_nonneg _)
    exact hle1.trans (by rw [hsq_eq, hrem_eq]; exact hrem_le.trans hle2)
  let V := orthComp (Submodule.span (ZMod 2) {vecZMod S₁})
  have hcodim : subspaceCodim V = 1 := codim_orthComp_singleton hS₁nz
  obtain ⟨i₀, hi₀⟩ := exists_unit_dot_true hS₁nz
  let μ0 := fourierCoeff ℝ g (vecZero n)
  let μ1 := fourierCoeff ℝ g S₁
  let a₁ : Assignment n := if 0 ≤ μ0 * μ1 then vecZero n else vecUnit n i₀
  have hw_pos : walshCharF ℝ S₁ (vecZero n) = 1 := walshCharF_zero_right ℝ S₁
  have hw_neg : walshCharF ℝ S₁ (vecUnit n i₀) = -1 := by
    dsimp only [walshCharF]; rw [hi₀]; simp [walshSignF]
  have hmul_nn : 0 ≤ μ0 * (walshCharF ℝ S₁ a₁ * μ1) := by
    by_cases h0 : 0 ≤ μ0 * μ1
    · simp only [a₁, h0, ↓reduceIte, hw_pos, one_mul]
    · have hn0 : ¬ (0 ≤ μ0 * μ1) := h0
      push Not at h0
      simp only [a₁, hn0, ↓reduceIte, hw_neg]
      nlinarith
  have hfilter : Finset.univ.filter (fun S : Assignment n => vecZMod S ∈ orthComp V) =
      {vecZero n, S₁} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hVV : orthComp V = Submodule.span (ZMod 2) {vecZMod S₁} := orthComp_orthComp _
    rw [hVV, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      rcases zmod2_cases c with rfl | rfl
      · left; apply vecZMod_injective; simpa [vecZMod_zero] using hc.symm
      · right; apply vecZMod_injective; simpa using hc.symm
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [vecZMod_zero]⟩
      · exact ⟨1, by simp⟩
  have hcoeff_rest : fourierCoeff ℝ (boolSign ℝ (restrictFn f V a₁)) (vecZero (subspaceDim V)) =
      μ0 + walshCharF ℝ S₁ a₁ * μ1 := by
    have hrf : boolSign ℝ (restrictFn f V a₁) = restrictFn (boolSign ℝ f) V a₁ := rfl
    rw [hrf, fourierCoeff_restrictFn_zero h2 g V a₁, hfilter, Finset.sum_pair hS₁nz.symm]
    rw [walshCharF_zero_left, one_mul]
  have habs_rest : |fourierCoeff ℝ (boolSign ℝ (restrictFn f V a₁)) (vecZero (subspaceDim V))| =
      α0 + |μ1| := by
    rw [hcoeff_rest, abs_add_eq_of_mul_nonneg hmul_nn]
    have habs_w : |walshCharF ℝ S₁ a₁| = 1 := by
      dsimp only [walshCharF]; cases f2Dot S₁ a₁ <;> simp [walshSignF]
    rw [abs_mul, habs_w, one_mul]
  refine ⟨V, a₁, hcodim, ?_⟩
  rw [habs_rest]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hstep : (1 - α0) / (m : ℝ) ≤ |μ1| := (div_le_iff₀ hm_pos).mpr h1_sub_le
  have halg : (1 - α0) - (1 - α0) / (m : ℝ) = ((m - 1 : ℝ) / (m : ℝ)) * (1 - α0) := by
    field_simp [hm_pos.ne']
  linarith

private noncomputable def composeSubspace {n : Nat} (V₁ : LinearSubspace n)
    (V₂ : LinearSubspace (subspaceDim V₁)) : LinearSubspace n :=
  Submodule.map (V₁.subtype.comp (subspaceLinearEquiv V₁).toLinearMap) V₂

private theorem compose_restrictFn {n : Nat} (V₁ : LinearSubspace n) (a₁ : Assignment n)
    (V₂ : LinearSubspace (subspaceDim V₁)) (a₂ : Assignment (subspaceDim V₁)) :
    let W := composeSubspace V₁ V₂
    subspaceCodim W = subspaceCodim V₁ + subspaceCodim V₂ ∧
      ∃ e : Assignment (subspaceDim W) ≃ Assignment (subspaceDim V₂),
        ∀ {α : Type} (h : Assignment n → α) (u : Assignment (subspaceDim W)),
          restrictFn h W (vecXor a₁ (subspaceEmbed V₁ a₂)) u =
            restrictFn (restrictFn h V₁ a₁) V₂ a₂ (e u) := by
  let φ : (Fin (subspaceDim V₁) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    V₁.subtype.comp (subspaceLinearEquiv V₁).toLinearMap
  have hφ : Function.Injective φ :=
    V₁.subtype_injective.comp (subspaceLinearEquiv V₁).injective
  let W := composeSubspace V₁ V₂
  let isoW : V₂ ≃ₗ[ZMod 2] W := V₂.equivMapOfInjective φ hφ
  have hdim_eq : subspaceDim W = subspaceDim V₂ := by
    dsimp only [subspaceDim]
    exact isoW.finrank_eq.symm
  have hcodim : subspaceCodim W = subspaceCodim V₁ + subspaceCodim V₂ := by
    have h1 := subspaceDim_add_subspaceCodim V₁
    have h2 := subspaceDim_add_subspaceCodim V₂
    have hW := subspaceDim_add_subspaceCodim W
    omega
  let ψ : (Fin (subspaceDim W) → ZMod 2) ≃ₗ[ZMod 2] (Fin (subspaceDim V₂) → ZMod 2) :=
    (subspaceLinearEquiv W).trans (isoW.symm.trans (subspaceLinearEquiv V₂).symm)
  let e : Assignment (subspaceDim W) ≃ Assignment (subspaceDim V₂) :=
    (vecZModEquiv (subspaceDim W)).trans (ψ.toEquiv.trans (vecZModEquiv (subspaceDim V₂)).symm)
  refine ⟨hcodim, e, fun {α} h u => ?_⟩
  have hsub : subspaceEmbed W u = subspaceEmbed V₁ (subspaceEmbed V₂ (e u)) := by
    apply vecZMod_injective
    dsimp only [subspaceEmbed]
    rw [vecZMod_zmodToVec, vecZMod_zmodToVec]
    have he_zmod : vecZMod (e u) = ψ (vecZMod u) := by
      dsimp only [e, Equiv.trans_apply, vecZModEquiv]
      exact vecZMod_zmodToVec _
    rw [he_zmod]
    have hW_val : (subspaceLinearEquiv W (vecZMod u)).1 =
        φ (subspaceLinearEquiv V₂ (ψ (vecZMod u))).1 := by
      have h1 : (subspaceLinearEquiv V₂ (ψ (vecZMod u))) =
          isoW.symm (subspaceLinearEquiv W (vecZMod u)) := by
        dsimp only [ψ, LinearEquiv.trans_apply]
        exact (subspaceLinearEquiv V₂).apply_symm_apply _
      rw [h1]
      have h2 := congrArg Subtype.val (isoW.apply_symm_apply (subspaceLinearEquiv W (vecZMod u)))
      exact h2.symm
    rw [hW_val]
    dsimp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
    rw [vecZMod_zmodToVec]
  dsimp only [restrictFn]
  rw [hsub, vecXor_assoc, subspaceEmbed_xor]

private theorem iter_l1_bias_boost :
    ∀ (t m n : Nat) (_hm : 1 ≤ m) (f : Assignment n → Bool),
      fourierL1 ℝ (boolSign ℝ f) ≤ (m : ℝ) →
      ∃ (V : LinearSubspace n) (a : Assignment n),
        subspaceCodim V ≤ t ∧
        ((∃ c₀ : Bool, ∀ u : Assignment (subspaceDim V), restrictFn f V a u = c₀) ∨
          1 - |fourierCoeff ℝ (boolSign ℝ (restrictFn f V a)) (vecZero (subspaceDim V))| ≤
            ((m - 1 : ℝ) / (m : ℝ)) ^ t * (1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)|)) := by
  intro t
  induction t with
  | zero =>
      intro m n hm f hL1
      refine ⟨(⊤ : LinearSubspace n), vecZero n, by
        have htop : subspaceDim (⊤ : LinearSubspace n) = n := by
          dsimp only [subspaceDim]
          rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
        have hd := subspaceDim_add_subspaceCodim (⊤ : LinearSubspace n)
        omega, Or.inr ?_⟩
      have hcoeff : fourierCoeff ℝ (boolSign ℝ (restrictFn f ⊤ (vecZero n)))
          (vecZero (subspaceDim (⊤ : LinearSubspace n))) =
          fourierCoeff ℝ (boolSign ℝ f) (vecZero n) := by
        classical
        have h2 : (2 : ℝ) ≠ 0 := by norm_num
        have hrf : boolSign ℝ (restrictFn f (⊤ : LinearSubspace n) (vecZero n)) =
            restrictFn (boolSign ℝ f) ⊤ (vecZero n) := rfl
        rw [hrf, fourierCoeff_restrictFn_zero h2 (boolSign ℝ f) ⊤ (vecZero n)]
        have hfilter : Finset.univ.filter
            (fun S : Assignment n => vecZMod S ∈ orthComp (⊤ : LinearSubspace n)) =
            {vecZero n} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [mem_orthComp]
          constructor
          · intro hS
            apply vecZMod_injective
            rw [vecZMod_zero]
            funext i
            have hi := hS (Pi.single i 1) trivial
            have hdot : dotProduct (vecZMod S) (Pi.single i (1 : ZMod 2)) = vecZMod S i := by
              simp [dotProduct, Pi.single_apply]
            rw [← hdot]
            exact hi
          · rintro rfl v _
            simp [dotProduct, vecZMod_zero]
        rw [hfilter, Finset.sum_singleton, walshCharF_zero_right, one_mul]
      rw [hcoeff, pow_zero, one_mul]
  | succ t ih =>
      intro m n hm f hL1
      by_cases hlt : |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| < 1
      · obtain ⟨V₁, a₁, hcod1, hstep1⟩ := single_step_l1_bias_boost hm hL1 hlt
        let f₁ := restrictFn f V₁ a₁
        have hL1' : fourierL1 ℝ (boolSign ℝ f₁) ≤ (m : ℝ) := by
          have hrfl : boolSign ℝ f₁ = restrictFn (boolSign ℝ f) V₁ a₁ := rfl
          rw [hrfl]
          exact (fourierL1_restrictFn_le (boolSign ℝ f) V₁ a₁).trans hL1
        obtain ⟨V₂, a₂, hcod2, hres2⟩ := ih m (subspaceDim V₁) hm f₁ hL1'
        have hcomp := compose_restrictFn V₁ a₁ V₂ a₂
        let W := composeSubspace V₁ V₂
        let a := vecXor a₁ (subspaceEmbed V₁ a₂)
        have hcodW : subspaceCodim W = subspaceCodim V₁ + subspaceCodim V₂ := hcomp.1
        obtain ⟨e, he⟩ := hcomp.2
        refine ⟨W, a, by rw [hcodW]; omega, ?_⟩
        rcases hres2 with ⟨c₀, hc₀⟩ | hbound
        · left
          refine ⟨c₀, fun u => ?_⟩
          rw [he f u]
          exact hc₀ (e u)
        · right
          have hcoeff_eq : fourierCoeff ℝ (boolSign ℝ (restrictFn f W a)) (vecZero (subspaceDim W)) =
              fourierCoeff ℝ (boolSign ℝ (restrictFn f₁ V₂ a₂)) (vecZero (subspaceDim V₂)) := by
            have h2d : (2 : ℝ) ^ subspaceDim W = (2 : ℝ) ^ subspaceDim V₂ := by
              have h1 := subspaceDim_add_subspaceCodim W
              have h2 := subspaceDim_add_subspaceCodim V₂
              have hdim1 := subspaceDim_add_subspaceCodim V₁
              have heq : subspaceDim W = subspaceDim V₂ := by omega
              rw [heq]
            dsimp only [fourierCoeff]
            rw [h2d]
            congr 1
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [walshCharF_zero_left, walshCharF_zero_left, mul_one, mul_one]
            dsimp only [boolSign]
            rw [he f u]
          rw [hcoeff_eq]
          have hratio_nn : 0 ≤ (m - 1 : ℝ) / (m : ℝ) := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            exact div_nonneg (by linarith) (by linarith)
          have hpow_nn : 0 ≤ ((m - 1 : ℝ) / (m : ℝ)) ^ t := pow_nonneg hratio_nn t
          calc
            1 - |fourierCoeff ℝ (boolSign ℝ (restrictFn f₁ V₂ a₂)) (vecZero (subspaceDim V₂))|
                ≤ ((m - 1 : ℝ) / (m : ℝ)) ^ t *
                    (1 - |fourierCoeff ℝ (boolSign ℝ f₁) (vecZero (subspaceDim V₁))|) := hbound
            _ ≤ ((m - 1 : ℝ) / (m : ℝ)) ^ t *
                    (((m - 1 : ℝ) / (m : ℝ)) * (1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)|)) :=
                  mul_le_mul_of_nonneg_left hstep1 hpow_nn
            _ = ((m - 1 : ℝ) / (m : ℝ)) ^ (t + 1) *
                    (1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)|) := by
                  rw [pow_succ']; ring
      · have h2 : (2 : ℝ) ≠ 0 := by norm_num
        have hαle : |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| ≤ 1 := by
          have hp := parseval_boolSign h2 f
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hp
          have hrem : 0 ≤ ∑ S ∈ Finset.univ.erase (vecZero n),
              fourierCoeff ℝ (boolSign ℝ f) S ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsq : fourierCoeff ℝ (boolSign ℝ f) (vecZero n) ^ 2 ≤ 1 := by linarith
          have hab : |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| ^ 2 ≤ 1 ^ 2 := by
            rw [sq_abs]; simpa using hsq
          nlinarith [abs_nonneg (fourierCoeff ℝ (boolSign ℝ f) (vecZero n))]
        have heq1 : |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| = 1 := le_antisymm hαle (not_lt.mp hlt)
        have hconst : ∃ c₀ : Bool, ∀ x : Assignment n, f x = c₀ := by
          have hp := parseval_boolSign h2 f
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hp
          have hsq1 : fourierCoeff ℝ (boolSign ℝ f) (vecZero n) ^ 2 = 1 := by
            rw [← sq_abs, heq1]; norm_num
          have hsum0 : ∑ S ∈ Finset.univ.erase (vecZero n),
              fourierCoeff ℝ (boolSign ℝ f) S ^ 2 = 0 := by linarith
          have hall0 : ∀ S : Assignment n, S ≠ vecZero n →
              fourierCoeff ℝ (boolSign ℝ f) S = 0 := by
            intro S hS
            have hmem : S ∈ Finset.univ.erase (vecZero n) :=
              Finset.mem_erase.mpr ⟨hS, Finset.mem_univ _⟩
            have hle : fourierCoeff ℝ (boolSign ℝ f) S ^ 2 ≤
                ∑ T ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ (boolSign ℝ f) T ^ 2 :=
              Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem
            have hsq0 : fourierCoeff ℝ (boolSign ℝ f) S ^ 2 = 0 :=
              le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
            exact sq_eq_zero_iff.mp hsq0
          refine ⟨f (vecZero n), fun x => ?_⟩
          apply walshSignF_injective h2
          change boolSign ℝ f x = boolSign ℝ f (vecZero n)
          rw [fourier_inversion h2 (boolSign ℝ f) x, fourier_inversion h2 (boolSign ℝ f) (vecZero n)]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))]
          symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))]
          have hz1 : ∑ S ∈ Finset.univ.erase (vecZero n),
              fourierCoeff ℝ (boolSign ℝ f) S * walshCharF ℝ S x = 0 :=
            Finset.sum_eq_zero fun S hS => by
              rw [hall0 S (Finset.mem_erase.mp hS).1, zero_mul]
          have hz2 : ∑ S ∈ Finset.univ.erase (vecZero n),
              fourierCoeff ℝ (boolSign ℝ f) S * walshCharF ℝ S (vecZero n) = 0 :=
            Finset.sum_eq_zero fun S hS => by
              rw [hall0 S (Finset.mem_erase.mp hS).1, zero_mul]
          rw [hz1, hz2, add_zero, add_zero, walshCharF_zero_left, walshCharF_zero_left]
        obtain ⟨c₀, hc₀⟩ := hconst
        refine ⟨(⊤ : LinearSubspace n), vecZero n, by
          have htop : subspaceDim (⊤ : LinearSubspace n) = n := by
            dsimp only [subspaceDim]
            rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
          have hd := subspaceDim_add_subspaceCodim (⊤ : LinearSubspace n)
          omega, Or.inl ⟨c₀, fun u => hc₀ _⟩⟩

/-- Cauchy–Schwarz bound on Fourier `L₁` norm: `fourierL1 ℝ (boolSign ℝ f) ≤ Real.sqrt (sparsity_±(f))`. -/
theorem fourierL1_le_sqrt_sparsity {n : Nat} (f : Assignment n → Bool) :
    fourierL1 ℝ (boolSign ℝ f) ≤ Real.sqrt (fourierSparsity ℚ (boolSign ℚ f) : ℝ) := by
  classical
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  let g := boolSign ℝ f
  let supp := fourierSupport ℝ g
  have hL1_supp : fourierL1 ℝ g = ∑ S ∈ supp, |fourierCoeff ℝ g S| := by
    dsimp only [fourierL1]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hSm
    have hz : fourierCoeff ℝ g S = 0 := by
      by_contra hnz; exact hSm ((mem_fourierSupport g S).mpr hnz)
    simp [hz]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ => (1 : ℝ)) (fun S => |fourierCoeff ℝ g S|)
  have hones : ∑ _S ∈ supp, (1 : ℝ) ^ 2 = (supp.card : ℝ) := by simp
  have hsq_sum : ∑ S ∈ supp, |fourierCoeff ℝ g S| ^ 2 = 1 := by
    have hp := parseval_boolSign h2 f
    rw [← hp]
    simp_rw [sq_abs]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hSm
    have hz : fourierCoeff ℝ g S = 0 := by
      by_contra hnz; exact hSm ((mem_fourierSupport g S).mpr hnz)
    simp [hz]
  have hcard_eq : supp.card = fourierSparsity ℚ (boolSign ℚ f) := by
    change fourierSparsity ℝ (boolSign ℝ f) = _
    exact fourierSparsity_boolSign_real_eq_rat f
  simp only [one_mul] at hcs
  rw [hones, hsq_sum, mul_one, ← hL1_supp, hcard_eq] at hcs
  have hnn : 0 ≤ fourierL1 ℝ g := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    fourierL1 ℝ g = Real.sqrt (fourierL1 ℝ g ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (fourierSparsity ℚ (boolSign ℚ f) : ℝ) := Real.sqrt_le_sqrt hcs

private theorem one_add_mul_le_pow_nat (x : ℝ) (hx : 0 ≤ x) :
    ∀ k : Nat, 1 + (k : ℝ) * x ≤ (1 + x) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := one_add_mul_le_pow_nat x hx k
      have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      calc
        1 + ((k + 1 : Nat) : ℝ) * x ≤ 1 + (k : ℝ) * x + x + (k : ℝ) * x ^ 2 := by
          push_cast; linarith
        _ = (1 + (k : ℝ) * x) * (1 + x) := by ring
        _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + x) ^ (k + 1) := (pow_succ (1 + x) k).symm

private theorem shrink_ratio_pow_le_half (m : Nat) (hm : 1 ≤ m) :
    ((m - 1 : ℝ) / (m : ℝ)) ^ m ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hle_ratio : (m - 1 : ℝ) / (m : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
    rw [div_le_div_iff₀ hm_pos hm1_pos]
    nlinarith
  have hm_nonneg : 0 ≤ (m - 1 : ℝ) / (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_nonneg (by linarith) hm_pos.le
  have hpow1 : ((m - 1 : ℝ) / (m : ℝ)) ^ m ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m :=
    pow_le_pow_left₀ hm_nonneg hle_ratio m
  have hbern := one_add_mul_le_pow_nat (1 / (m : ℝ)) (by positivity) m
  have h2_le : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm_ne
    linarith
  have hrec : ((m : ℝ) / ((m : ℝ) + 1)) ^ m = ((1 + 1 / (m : ℝ)) ^ m)⁻¹ := by
    have heq : (m : ℝ) / ((m : ℝ) + 1) = (1 + 1 / (m : ℝ))⁻¹ := by
      field_simp [hm_pos.ne', hm1_pos.ne']
    rw [heq, inv_pow]
  have hinv_le : ((1 + 1 / (m : ℝ)) ^ m)⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2_le
  exact hpow1.trans (hrec ▸ hinv_le)

/-- **Unconditional `L₁`-Guided Constant-Coset Extraction (`exists_const_coset_fourierL1`):**
Every Boolean function `f : Assignment n → Bool` with `r = sparsity_±(f)` is constant on an
affine coset `a₀ + V` of codimension at most `(Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1)`. -/
theorem exists_const_coset_fourierL1 {n : Nat} (f : Assignment n → Bool) :
    let r := fourierSparsity ℚ (boolSign ℚ f)
    ∃ (V : LinearSubspace n) (a₀ : Assignment n) (c₀ : Bool),
      subspaceCodim V ≤ (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) ∧
      ∀ u : Assignment (subspaceDim V), restrictFn f V a₀ u = c₀ := by
  classical
  let r := fourierSparsity ℚ (boolSign ℚ f)
  let m := Nat.sqrt r + 1
  let k := Nat.log 2 (r + 1) + 1
  have hm : 1 ≤ m := by omega
  have hsqrt_le : Real.sqrt (r : ℝ) ≤ (m : ℝ) := by
    have hlt : r < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
    have hreal : (r : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : r ≤ m * m := hlt.le
      exact_mod_cast (by simpa [sq] using this)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
  have hL1_le : fourierL1 ℝ (boolSign ℝ f) ≤ (m : ℝ) :=
    (fourierL1_le_sqrt_sparsity f).trans hsqrt_le
  obtain ⟨V, a, hcodim, hres⟩ := iter_l1_bias_boost (m * k) m n hm f hL1_le
  rcases hres with ⟨c₀, hc₀⟩ | hbound
  · exact ⟨V, a, c₀, hcodim, hc₀⟩
  · have h2q : (2 : ℚ) ≠ 0 := by norm_num
    have h2r : (2 : ℝ) ≠ 0 := by norm_num
    by_cases hconst : ∃ c₀ : Bool, ∀ u : Assignment (subspaceDim V), restrictFn f V a u = c₀
    · obtain ⟨c₀, hc₀⟩ := hconst
      exact ⟨V, a, c₀, hcodim, hc₀⟩
    · exfalso
      have hmargin := nonconst_minority_margin_lb hconst
      have hsp_mono : fourierSparsity ℚ (boolSign ℚ (restrictFn f V a)) ≤ r := by
        have hrf : boolSign ℚ (restrictFn f V a) = restrictFn (boolSign ℚ f) V a := rfl
        rw [hrf]
        exact fourierSparsity_restrictFn_le h2q (boolSign ℚ f) V a
      have hmargin_r : (2 : ℝ) / ((r : ℝ) + 1) ≤
          1 - |fourierCoeff ℝ (boolSign ℝ (restrictFn f V a)) (vecZero (subspaceDim V))| := by
        have hpos1 : (0 : ℝ) < (fourierSparsity ℚ (boolSign ℚ (restrictFn f V a)) : ℝ) + 1 := by
          positivity
        have hle1 : (fourierSparsity ℚ (boolSign ℚ (restrictFn f V a)) : ℝ) + 1 ≤ (r : ℝ) + 1 := by
          exact_mod_cast (Nat.add_le_add_right hsp_mono 1)
        exact (div_le_div_of_nonneg_left (by norm_num) hpos1 hle1).trans hmargin
      have hshrink : ((m - 1 : ℝ) / (m : ℝ)) ^ (m * k) ≤ (1 / 2 : ℝ) ^ k := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (div_nonneg (by linarith) (by positivity)) m)
          (shrink_ratio_pow_le_half m hm) k
      have hpow_lt : r + 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) (r + 1)
      have hpow_lt_r : (r : ℝ) + 1 < (2 : ℝ) ^ k := by exact_mod_cast hpow_lt
      have hhalf_lt : (1 / 2 : ℝ) ^ k < (1 : ℝ) / ((r : ℝ) + 1) := by
        rw [one_div, inv_pow, one_div]
        exact inv_strictAnti₀ (by positivity) hpow_lt_r
      have h1_sub_le : 1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| ≤ 1 := by
        have := abs_nonneg (fourierCoeff ℝ (boolSign ℝ f) (vecZero n))
        linarith
      have hprod_le : ((m - 1 : ℝ) / (m : ℝ)) ^ (m * k) *
          (1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)|) ≤ (1 / 2 : ℝ) ^ k := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hnn : 0 ≤ ((m - 1 : ℝ) / (m : ℝ)) ^ (m * k) :=
          pow_nonneg (div_nonneg (by linarith) (by positivity)) (m * k)
        calc
          ((m - 1 : ℝ) / (m : ℝ)) ^ (m * k) *
              (1 - |fourierCoeff ℝ (boolSign ℝ f) (vecZero n)|)
              ≤ ((m - 1 : ℝ) / (m : ℝ)) ^ (m * k) * 1 := mul_le_mul_of_nonneg_left h1_sub_le hnn
          _ = ((m - 1 : ℝ) / (m : ℝ)) ^ (m * k) := mul_one _
          _ ≤ (1 / 2 : ℝ) ^ k := hshrink
      have h2_lt : (1 : ℝ) / ((r : ℝ) + 1) < (2 : ℝ) / ((r : ℝ) + 1) := by
        exact div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith

private noncomputable def sqrtLogPhi (r : Nat) : ℝ :=
  5 * Real.sqrt (r : ℝ) * ((Nat.log 2 (r + 1) : ℝ) + 1) +
    ((Nat.log 2 r : ℝ) + 1) * ((Nat.log 2 (r + 1) : ℝ) + 2) + 1

private theorem sqrtLogPhi_nonneg (r : Nat) : 0 ≤ sqrtLogPhi r := by
  dsimp only [sqrtLogPhi]
  have h1 : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
  positivity

private theorem sqrtLogPhi_mono {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) :
    sqrtLogPhi r₁ ≤ sqrtLogPhi r₂ := by
  dsimp only [sqrtLogPhi]
  have hs : Real.sqrt (r₁ : ℝ) ≤ Real.sqrt (r₂ : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hle)
  have hl1 : (Nat.log 2 (r₁ + 1) : ℝ) ≤ (Nat.log 2 (r₂ + 1) : ℝ) :=
    by exact_mod_cast (Nat.log_mono_right (Nat.add_le_add_right hle 1))
  have hl0 : (Nat.log 2 r₁ : ℝ) ≤ (Nat.log 2 r₂ : ℝ) :=
    by exact_mod_cast (Nat.log_mono_right hle)
  have h1 : 5 * Real.sqrt (r₁ : ℝ) * ((Nat.log 2 (r₁ + 1) : ℝ) + 1) ≤
      5 * Real.sqrt (r₂ : ℝ) * ((Nat.log 2 (r₂ + 1) : ℝ) + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) (by linarith) (by positivity) (by positivity)
  have h2 : ((Nat.log 2 r₁ : ℝ) + 1) * ((Nat.log 2 (r₁ + 1) : ℝ) + 2) ≤
      ((Nat.log 2 r₂ : ℝ) + 1) * ((Nat.log 2 (r₂ + 1) : ℝ) + 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  linarith

private theorem four_sqrt_half_le_three_sqrt (r : Nat) :
    4 * Real.sqrt ((r / 2 : Nat) : ℝ) ≤ 3 * Real.sqrt (r : ℝ) := by
  have hsq1 : (4 * Real.sqrt ((r / 2 : Nat) : ℝ)) ^ 2 = 16 * ((r / 2 : Nat) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hsq2 : (3 * Real.sqrt (r : ℝ)) ^ 2 = 9 * (r : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hhalf : 2 * (r / 2) ≤ r := Nat.mul_div_le r 2
  have hhalf_r : 16 * ((r / 2 : Nat) : ℝ) ≤ 8 * (r : ℝ) := by
    have : 2 * ((r / 2 : Nat) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hhalf
    linarith
  have hsq_le : (4 * Real.sqrt ((r / 2 : Nat) : ℝ)) ^ 2 ≤ (3 * Real.sqrt (r : ℝ)) ^ 2 := by
    have : 0 ≤ (r : ℝ) := by positivity
    linarith
  have hsub : (3 * Real.sqrt (r : ℝ) - 4 * Real.sqrt ((r / 2 : Nat) : ℝ)) *
      (3 * Real.sqrt (r : ℝ) + 4 * Real.sqrt ((r / 2 : Nat) : ℝ)) ≥ 0 := by linarith
  have ha : 0 ≤ 4 * Real.sqrt ((r / 2 : Nat) : ℝ) := by positivity
  have hb : 0 ≤ 3 * Real.sqrt (r : ℝ) := by positivity
  by_cases hsum0 : 3 * Real.sqrt (r : ℝ) + 4 * Real.sqrt ((r / 2 : Nat) : ℝ) = 0
  · linarith
  · have hpos : 0 < 3 * Real.sqrt (r : ℝ) + 4 * Real.sqrt ((r / 2 : Nat) : ℝ) :=
      lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
    have hd : 0 ≤ 3 * Real.sqrt (r : ℝ) - 4 * Real.sqrt ((r / 2 : Nat) : ℝ) := by
      nlinarith
    linarith

private theorem nat_log2_half_succ_le {r : Nat} (hr : 2 ≤ r) :
    Nat.log 2 (r / 2) + 1 ≤ Nat.log 2 r := by
  have hdiv : 0 < r / 2 := by omega
  have hpow : 2 ^ Nat.log 2 (r / 2) ≤ r / 2 := Nat.pow_log_le_self 2 hdiv.ne'
  have hpow' : 2 ^ (Nat.log 2 (r / 2) + 1) ≤ r := by
    rw [pow_succ, Nat.mul_comm]
    calc
      2 * 2 ^ Nat.log 2 (r / 2) ≤ 2 * (r / 2) := Nat.mul_le_mul_left 2 hpow
      _ ≤ r := Nat.mul_div_le r 2
  exact Nat.le_log_of_pow_le (by decide) hpow'

private theorem hasPDTDepth_uncond_sqrt_aux :
    ∀ (r : Nat) (n : Nat) (f : Assignment n → Bool),
      fourierSparsity ℚ (boolSign ℚ f) ≤ r →
      ∃ d : Nat, HasPDTDepth f d ∧ (d : ℝ) ≤ sqrtLogPhi r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      intro n f hr
      let r₀ := fourierSparsity ℚ (boolSign ℚ f)
      by_cases h1 : r₀ ≤ 1
      · refine ⟨min n 1, hasPDTDepth_of_sparsity_le_one h1, ?_⟩
        have hle1 : ((min n 1 : Nat) : ℝ) ≤ 1 := by exact_mod_cast (Nat.min_le_right n 1)
        have h1_phi : (1 : ℝ) ≤ sqrtLogPhi r := by
          dsimp only [sqrtLogPhi]
          have : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
          have : 0 ≤ 5 * Real.sqrt (r : ℝ) * ((Nat.log 2 (r + 1) : ℝ) + 1) +
              ((Nat.log 2 r : ℝ) + 1) * ((Nat.log 2 (r + 1) : ℝ) + 2) := by positivity
          linarith
        exact hle1.trans h1_phi
      · have hr2 : 2 ≤ r₀ := by omega
        have hcoset := exists_const_coset_fourierL1 f
        obtain ⟨V, a₀, c₀, hcodim, hconst⟩ := hcoset
        let d_sub := Nat.floor (sqrtLogPhi (r₀ / 2))
        have hlt_r : r₀ / 2 < r := by
          have : r₀ / 2 < r₀ := by omega
          exact lt_of_lt_of_le this hr
        have hlifts : ∀ c : Assignment (subspaceCodim V),
            HasPDTDepth (restrictFn f V (cosetRep V c)) d_sub := by
          intro c
          have hhalf := sparsity_halving_of_const_coset (by omega : 1 < r₀) V a₀ (cosetRep V c) c₀ hconst
          have hr_c : fourierSparsity ℚ (boolSign ℚ (restrictFn f V (cosetRep V c))) ≤ r₀ / 2 := by
            omega
          obtain ⟨d_c, hd_c, hle_c⟩ := ih (r₀ / 2) hlt_r (subspaceDim V) (restrictFn f V (cosetRep V c)) hr_c
          exact hd_c.mono (Nat.le_floor hle_c)
        refine ⟨subspaceCodim V + d_sub, pdt_lift_coset_partition V hlifts, ?_⟩
        have hd_sub_le : (d_sub : ℝ) ≤ sqrtLogPhi (r₀ / 2) :=
          Nat.floor_le (sqrtLogPhi_nonneg (r₀ / 2))
        have hnat_sqrt : (Nat.sqrt r₀ : ℝ) ≤ Real.sqrt (r₀ : ℝ) := by
          have hsq : Nat.sqrt r₀ * Nat.sqrt r₀ ≤ r₀ := Nat.sqrt_le r₀
          have hreal : ((Nat.sqrt r₀ : Nat) : ℝ) ^ 2 ≤ (r₀ : ℝ) := by
            exact_mod_cast (by simpa [sq] using hsq)
          exact Real.le_sqrt_of_sq_le hreal
        have hcodim_r : (subspaceCodim V : ℝ) ≤
            (Real.sqrt (r₀ : ℝ) + 1) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) := by
          have h1 : (subspaceCodim V : ℝ) ≤ ((Nat.sqrt r₀ : ℝ) + 1) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) := by
            exact_mod_cast hcodim
          have h2 : ((Nat.sqrt r₀ : ℝ) + 1) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) ≤
              (Real.sqrt (r₀ : ℝ) + 1) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact h1.trans h2
        have hlog1 : (Nat.log 2 (r₀ / 2 + 1) : ℝ) ≤ (Nat.log 2 (r₀ + 1) : ℝ) := by
          exact_mod_cast (Nat.log_mono_right (by omega : r₀ / 2 + 1 ≤ r₀ + 1))
        have hlog0 : (Nat.log 2 (r₀ / 2) : ℝ) + 1 ≤ (Nat.log 2 r₀ : ℝ) := by
          exact_mod_cast (nat_log2_half_succ_le hr2)
        have hstep1 : 5 * Real.sqrt ((r₀ / 2 : Nat) : ℝ) * ((Nat.log 2 (r₀ / 2 + 1) : ℝ) + 1) +
            Real.sqrt (r₀ : ℝ) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) ≤
            5 * Real.sqrt (r₀ : ℝ) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) := by
          have h34 := four_sqrt_half_le_three_sqrt r₀
          have h15 : 5 * Real.sqrt ((r₀ / 2 : Nat) : ℝ) ≤ 4 * Real.sqrt (r₀ : ℝ) := by
            have : Real.sqrt ((r₀ / 2 : Nat) : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt (r₀ : ℝ) := by linarith
            linarith
          have hterm1 : 5 * Real.sqrt ((r₀ / 2 : Nat) : ℝ) * ((Nat.log 2 (r₀ / 2 + 1) : ℝ) + 1) ≤
              4 * Real.sqrt (r₀ : ℝ) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) :=
            mul_le_mul h15 (by linarith) (by positivity) (by positivity)
          linarith
        have hstep2 : ((Nat.log 2 (r₀ / 2) : ℝ) + 1) * ((Nat.log 2 (r₀ / 2 + 1) : ℝ) + 2) +
            ((Nat.log 2 (r₀ + 1) : ℝ) + 1) ≤
            ((Nat.log 2 r₀ : ℝ) + 1) * ((Nat.log 2 (r₀ + 1) : ℝ) + 2) := by
          have ht1 : ((Nat.log 2 (r₀ / 2) : ℝ) + 1) * ((Nat.log 2 (r₀ / 2 + 1) : ℝ) + 2) ≤
              (Nat.log 2 r₀ : ℝ) * ((Nat.log 2 (r₀ + 1) : ℝ) + 2) :=
            mul_le_mul hlog0 (by linarith) (by positivity) (by positivity)
          linarith
        have hphi_drop : (Real.sqrt (r₀ : ℝ) + 1) * ((Nat.log 2 (r₀ + 1) : ℝ) + 1) +
            sqrtLogPhi (r₀ / 2) ≤ sqrtLogPhi r₀ := by
          dsimp only [sqrtLogPhi]
          linarith
        have htot : (subspaceCodim V + d_sub : ℝ) ≤ sqrtLogPhi r := by
          exact (add_le_add hcodim_r hd_sub_le).trans (hphi_drop.trans (sqrtLogPhi_mono hr))
        simpa [Nat.cast_add] using htot

/-- **100% Unconditional `PDT(f) ≤ O(√r · log r + log² r)` Theorem (`hasPDTDepth_uncond_sqrt_sparsity`):**
Every Boolean function `f : Assignment n → Bool` with `r = fourierSparsity ℚ (boolSign ℚ f)`
has a parity decision tree of depth `d` satisfying
`d ≤ 5 * √r * (log₂(r + 1) + 1) + (log₂ r + 1) * (log₂(r + 1) + 2) + 1`. -/
theorem hasPDTDepth_uncond_sqrt_sparsity {n : Nat} (f : Assignment n → Bool) :
    let r := fourierSparsity ℚ (boolSign ℚ f)
    ∃ d : Nat, HasPDTDepth f d ∧
      (d : ℝ) ≤ 5 * Real.sqrt (r : ℝ) * ((Nat.log 2 (r + 1) : ℝ) + 1) +
        ((Nat.log 2 r : ℝ) + 1) * ((Nat.log 2 (r + 1) : ℝ) + 2) + 1 :=
  hasPDTDepth_uncond_sqrt_aux (fourierSparsity ℚ (boolSign ℚ f)) n f (le_refl _)

/-- **Pure-`Nat` Unconditional `√sparsity · log sparsity` `PDT` Bound:**
`PDT(f) ≤ 5 * (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) + (Nat.log 2 r + 1) * (Nat.log 2 (r + 1) + 2) + 1`. -/
theorem hasPDTDepth_uncond_sqrt_sparsity_nat {n : Nat} (f : Assignment n → Bool) :
    let r := fourierSparsity ℚ (boolSign ℚ f)
    HasPDTDepth f
      (5 * (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) +
        (Nat.log 2 r + 1) * (Nat.log 2 (r + 1) + 2) + 1) := by
  obtain ⟨d, hd, hdr⟩ := hasPDTDepth_uncond_sqrt_sparsity f
  let r := fourierSparsity ℚ (boolSign ℚ f)
  refine hd.mono ?_
  have hsqrt : Real.sqrt (r : ℝ) ≤ ((Nat.sqrt r + 1 : Nat) : ℝ) := by
    have hlt : r < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      exact_mod_cast (by simpa [sq] using hlt.le)⟩
  have hr_nat : (d : ℝ) ≤ ((5 * (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) +
      (Nat.log 2 r + 1) * (Nat.log 2 (r + 1) + 2) + 1 : Nat) : ℝ) := by
    have hmul : 5 * Real.sqrt (r : ℝ) * ((Nat.log 2 (r + 1) : ℝ) + 1) ≤
        5 * ((Nat.sqrt r + 1 : Nat) : ℝ) * ((Nat.log 2 (r + 1) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (by positivity)
    have hdr' : (d : ℝ) ≤ 5 * √(r : ℝ) * ((Nat.log 2 (r + 1) : ℝ) + 1) +
        ((Nat.log 2 r : ℝ) + 1) * ((Nat.log 2 (r + 1) : ℝ) + 2) + 1 := hdr
    push_cast at hmul ⊢
    linarith [hdr', hmul]
  exact_mod_cast hr_nat

/-- **100% Unconditional `D^{cc}(f ∘ ⊕) ≤ O(√rank(M_{f∘⊕}) · log rank(M_{f∘⊕}))` Theorem:**
Every XOR function `xorLift f` has a deterministic communication protocol of cost at most
`2 * (5 * (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) + (Nat.log 2 r + 1) * (Nat.log 2 (r + 1) + 2) + 1)`
where `r = (xorMatrix (boolSign ℚ f)).rank`. -/
theorem ccCost_xorLift_le_uncond_sqrt_rank {n : Nat} (f : Assignment n → Bool) :
    let r := (xorMatrix (boolSign ℚ f)).rank
    HasCCCost (xorLift f)
      (2 * (5 * (Nat.sqrt r + 1) * (Nat.log 2 (r + 1) + 1) +
        (Nat.log 2 r + 1) * (Nat.log 2 (r + 1) + 2) + 1)) := by
  have hrank : (xorMatrix (boolSign ℚ f)).rank = fourierSparsity ℚ (boolSign ℚ f) :=
    xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f)
  rw [hrank]
  exact hasCCCost_xorLift_le_two_mul_pdt (hasPDTDepth_uncond_sqrt_sparsity_nat f)

/-- **Unconditional Monochromatic-Coset `PDT` Lifting Combinator (`pdt_le_of_mono_coset_step`):**
If every non-trivial affine restriction `h` with `D^{cc}(h ∘ ⊕) ≤ c` possesses a monochromatic affine
coset of codimension at most `K`, then `HasPDTDepth f (K * Nat.log 2 (sparsity_±(f)) + 1)` and
`HasPDTDepth f (K * c + 1)`. -/
theorem pdt_le_of_mono_coset_step (K c : Nat)
    (hstep : ∀ {m : Nat} (h : Assignment m → Bool),
      1 < fourierSparsity ℚ (boolSign ℚ h) →
      HasCCCost (xorLift h) c →
      ∃ (V : LinearSubspace m) (a₀ : Assignment m) (b₀ : Bool),
        subspaceCodim V ≤ K ∧ ∀ u : Assignment (subspaceDim V), restrictFn h V a₀ u = b₀) :
    ∀ {n : Nat} (f : Assignment n → Bool), HasCCCost (xorLift f) c →
      HasPDTDepth f (K * Nat.log 2 (fourierSparsity ℚ (boolSign ℚ f)) + 1) ∧
      HasPDTDepth f (K * c + 1) := by
  have hmain : ∀ (L : Nat) {n : Nat} (f : Assignment n → Bool),
      Nat.log 2 (fourierSparsity ℚ (boolSign ℚ f)) ≤ L →
      HasCCCost (xorLift f) c → HasPDTDepth f (K * L + 1) := by
    intro L
    induction L with
    | zero =>
        intro n f hL _
        have hone := one_le_fourierSparsity_boolSign (by norm_num : (2 : ℚ) ≠ 0) f
        have hle1 : fourierSparsity ℚ (boolSign ℚ f) ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ fourierSparsity ℚ (boolSign ℚ f) := by omega
          have hlog : 1 ≤ Nat.log 2 (fourierSparsity ℚ (boolSign ℚ f)) :=
            Nat.le_log_of_pow_le (by decide) (by simpa using h2)
          omega
        exact (hasPDTDepth_of_sparsity_le_one hle1).mono (by omega)
    | succ L ih =>
        intro n f hL hcc
        by_cases h1 : fourierSparsity ℚ (boolSign ℚ f) ≤ 1
        · exact (hasPDTDepth_of_sparsity_le_one h1).mono (by omega)
        · have hgt1 : 1 < fourierSparsity ℚ (boolSign ℚ f) := by omega
          obtain ⟨V, a₀, b₀, hcodim, hconst⟩ := hstep f hgt1 hcc
          have hcoset : ∀ u : Assignment (subspaceCodim V),
              HasPDTDepth (restrictFn f V (cosetRep V u)) (K * L + 1) := by
            intro u
            have hcc_u := hasCCCost_restrictFn V (cosetRep V u) hcc
            have hhalf := sparsity_halving_of_const_coset hgt1 V a₀ (cosetRep V u) b₀ hconst
            have hlog_u : Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (restrictFn f V (cosetRep V u)))) ≤ L := by
              have hdiv : fourierSparsity ℚ (boolSign ℚ (restrictFn f V (cosetRep V u))) ≤
                  fourierSparsity ℚ (boolSign ℚ f) / 2 := by omega
              have hpow : 2 ^ (Nat.log 2 (fourierSparsity ℚ (boolSign ℚ f)) + 1) >
                  fourierSparsity ℚ (boolSign ℚ f) := Nat.lt_pow_succ_log_self (by decide) _
              have hle_pow : fourierSparsity ℚ (boolSign ℚ f) < 2 ^ (L + 1 + 1) :=
                hpow.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
              have hdiv_lt : fourierSparsity ℚ (boolSign ℚ f) / 2 < 2 ^ (L + 1) := by
                rw [Nat.pow_succ, Nat.mul_comm] at hle_pow
                omega
              by_contra hnot
              have hL1 : L + 1 ≤ Nat.log 2
                  (fourierSparsity ℚ (boolSign ℚ (restrictFn f V (cosetRep V u)))) := by omega
              have hone_u := one_le_fourierSparsity_boolSign (by norm_num : (2 : ℚ) ≠ 0)
                (restrictFn f V (cosetRep V u))
              have hpow_u := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL1
              have hle_u := hpow_u.trans (Nat.pow_log_le_self 2 (by omega))
              omega
            exact ih (restrictFn f V (cosetRep V u)) hlog_u hcc_u
          refine (pdt_lift_coset_partition V hcoset).mono ?_
          rw [Nat.mul_succ]; omega
  intro n f hcc
  have hp1 := hmain (Nat.log 2 (fourierSparsity ℚ (boolSign ℚ f))) f (le_refl _) hcc
  have hlogc := (log2_fourierSparsity_le_ccCost hcc).1
  exact ⟨hp1, hp1.mono (by have := Nat.mul_le_mul_left K hlogc; omega)⟩

private theorem one_sub_inv_le_exp_neg (c : Nat) :
    ((c : ℝ) + 1) / ((c : ℝ) + 2) ≤ Real.exp (-(1 : ℝ) / ((c : ℝ) + 2)) := by
  have hadd := Real.add_one_le_exp (-(1 : ℝ) / ((c : ℝ) + 2))
  have hc2 : (0 : ℝ) < (c : ℝ) + 2 := by positivity
  have heq : -(1 : ℝ) / ((c : ℝ) + 2) + 1 = ((c : ℝ) + 1) / ((c : ℝ) + 2) := by
    field_simp [hc2.ne']; ring
  rwa [heq] at hadd

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private noncomputable def fracStepPhi (C c r : Nat) : ℝ :=
  (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) * Real.log (r : ℝ) + 1

private theorem pdt_le_of_sparsity_drop_aux (C c : Nat)
    (hstep : ∀ {m : Nat} (h : Assignment m → Bool),
      1 < fourierSparsity ℚ (boolSign ℚ h) →
      HasCCCost (xorLift h) c →
      ∃ V : LinearSubspace m,
        subspaceCodim V ≤ C * (c + 1) ^ 4 ∧
        ∀ a₀ : Assignment m,
          (c + 2) * fourierSparsity ℚ (boolSign ℚ (restrictFn h V a₀)) ≤
            (c + 1) * fourierSparsity ℚ (boolSign ℚ h)) :
    ∀ (r n : Nat) (f : Assignment n → Bool),
      1 ≤ r → fourierSparsity ℚ (boolSign ℚ f) ≤ r → HasCCCost (xorLift f) c →
      ∃ d : Nat, HasPDTDepth f d ∧ (d : ℝ) ≤ fracStepPhi C c r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      intro n f hr1 hr hcc
      let r₀ := fourierSparsity ℚ (boolSign ℚ f)
      have hr₀_pos : 1 ≤ r₀ := one_le_fourierSparsity_boolSign (by norm_num : (2 : ℚ) ≠ 0) f
      by_cases h1 : r₀ ≤ 1
      · refine ⟨min n 1, hasPDTDepth_of_sparsity_le_one h1, ?_⟩
        have hle1 : ((min n 1 : Nat) : ℝ) ≤ 1 := by exact_mod_cast (Nat.min_le_right n 1)
        have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
        have h1_phi : (1 : ℝ) ≤ fracStepPhi C c r := by
          dsimp only [fracStepPhi]
          have : 0 ≤ (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) * Real.log (r : ℝ) := by positivity
          linarith
        exact hle1.trans h1_phi
      · have hr2 : 2 ≤ r₀ := by omega
        obtain ⟨V, hcodim, hdrop⟩ := hstep f (by omega) hcc
        let r' := ((c + 1) * r₀) / (c + 2)
        have hr'_pos : 1 ≤ r' := by
          have hge : c + 2 ≤ (c + 1) * r₀ := by nlinarith
          exact Nat.div_pos hge (by omega)
        have hr'_lt : r' < r := by
          have hlt1 : (c + 1) * r₀ < (c + 2) * r₀ := by nlinarith
          have hlt2 : ((c + 1) * r₀) / (c + 2) < r₀ := Nat.div_lt_of_lt_mul hlt1
          exact lt_of_lt_of_le hlt2 hr
        let d_sub := Nat.floor (fracStepPhi C c r')
        have hphi_nn : 0 ≤ fracStepPhi C c r' := by
          dsimp only [fracStepPhi]
          have hlog_nn : 0 ≤ Real.log (r' : ℝ) := Real.log_nonneg (by exact_mod_cast hr'_pos)
          positivity
        have hlifts : ∀ u : Assignment (subspaceCodim V),
            HasPDTDepth (restrictFn f V (cosetRep V u)) d_sub := by
          intro u
          have hcc_u := hasCCCost_restrictFn V (cosetRep V u) hcc
          have hle_u : fourierSparsity ℚ (boolSign ℚ (restrictFn f V (cosetRep V u))) ≤ r' := by
            have hd := hdrop (cosetRep V u)
            exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [Nat.mul_comm] using hd)
          obtain ⟨d_u, hd_u, hle_d⟩ := ih r' hr'_lt (subspaceDim V)
            (restrictFn f V (cosetRep V u)) hr'_pos hle_u hcc_u
          exact hd_u.mono (Nat.le_floor hle_d)
        refine ⟨subspaceCodim V + d_sub, pdt_lift_coset_partition V hlifts, ?_⟩
        have hd_sub_le : (d_sub : ℝ) ≤ fracStepPhi C c r' := Nat.floor_le hphi_nn
        have hr'_real : (r' : ℝ) ≤ ((c + 1 : ℝ) / (c + 2 : ℝ)) * (r₀ : ℝ) := by
          have hc2 : (0 : ℝ) < (c : ℝ) + 2 := by positivity
          have hnat : (c + 2) * r' ≤ (c + 1) * r₀ := Nat.mul_div_le _ _
          have hreal : ((c : ℝ) + 2) * (r' : ℝ) ≤ ((c : ℝ) + 1) * (r₀ : ℝ) := by
            exact_mod_cast (by simpa [Nat.mul_comm] using hnat)
          rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
          linarith
        have hr'_pos_r : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_pos
        have hr₀_pos_r : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_pos
        have hlog_step : Real.log (r' : ℝ) ≤ Real.log (r₀ : ℝ) - 1 / ((c : ℝ) + 2) := by
          have h1 := Real.log_le_log hr'_pos_r hr'_real
          have hc12_pos : (0 : ℝ) < ((c : ℝ) + 1) / ((c : ℝ) + 2) := by positivity
          have hmul : Real.log ((((c : ℝ) + 1) / ((c : ℝ) + 2)) * (r₀ : ℝ)) =
              Real.log (((c : ℝ) + 1) / ((c : ℝ) + 2)) + Real.log (r₀ : ℝ) :=
            Real.log_mul hc12_pos.ne' hr₀_pos_r.ne'
          have hexp : Real.log (((c : ℝ) + 1) / ((c : ℝ) + 2)) ≤ -(1 : ℝ) / ((c : ℝ) + 2) := by
            have := Real.log_le_log hc12_pos (one_sub_inv_le_exp_neg c)
            rwa [Real.log_exp] at this
          rw [neg_div] at hexp
          linarith [h1, hmul, hexp]
        have hcod_r : (subspaceCodim V : ℝ) ≤ (C : ℝ) * ((c : ℝ) + 1) ^ 4 := by
          exact_mod_cast hcodim
        have hscale : (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) * Real.log (r' : ℝ) +
            (C : ℝ) * ((c : ℝ) + 1) ^ 4 ≤
            (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) * Real.log (r₀ : ℝ) := by
          have hc2_ne : (c : ℝ) + 2 ≠ 0 := by positivity
          have hnn : 0 ≤ (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) := by positivity
          have hm := mul_le_mul_of_nonneg_left hlog_step hnn
          have heq : (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) *
              (Real.log (r₀ : ℝ) - 1 / ((c : ℝ) + 2)) =
              (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) * Real.log (r₀ : ℝ) -
              (C : ℝ) * ((c : ℝ) + 1) ^ 4 := by
            field_simp [hc2_ne]
          linarith
        have hlog_mono : Real.log (r₀ : ℝ) ≤ Real.log (r : ℝ) :=
          Real.log_le_log hr₀_pos_r (by exact_mod_cast hr)
        have hphi_mono : fracStepPhi C c r₀ ≤ fracStepPhi C c r := by
          dsimp only [fracStepPhi]
          have hnn : 0 ≤ (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) := by positivity
          linarith [mul_le_mul_of_nonneg_left hlog_mono hnn]
        have htot : ((subspaceCodim V + d_sub : Nat) : ℝ) ≤ fracStepPhi C c r := by
          rw [Nat.cast_add]
          have hadd : (subspaceCodim V : ℝ) + (d_sub : ℝ) ≤
              (C : ℝ) * ((c : ℝ) + 1) ^ 4 + fracStepPhi C c r' := add_le_add hcod_r hd_sub_le
          dsimp only [fracStepPhi] at hadd hphi_mono ⊢
          linarith [hphi_mono, hscale]
        exact htot

/-- **Fractional Sparsity-Drop `O(c⁶)` PDT Lifting Combinator (`pdt_le_of_sparsity_drop_step`):**
If every non-trivial affine restriction `h` with `D^{cc}(h ∘ ⊕) ≤ c` possesses a subspace `V` of
codimension `≤ C * (c + 1)^4` shrinking Fourier sparsity by factor `≤ (c + 1)/(c + 2)` on every
coset, then `HasPDTDepth f ((2 * C + 1) * (c + 1) ^ 6)`. -/
theorem pdt_le_of_sparsity_drop_step (C c : Nat)
    (hstep : ∀ {m : Nat} (h : Assignment m → Bool),
      1 < fourierSparsity ℚ (boolSign ℚ h) →
      HasCCCost (xorLift h) c →
      ∃ V : LinearSubspace m,
        subspaceCodim V ≤ C * (c + 1) ^ 4 ∧
        ∀ a₀ : Assignment m,
          (c + 2) * fourierSparsity ℚ (boolSign ℚ (restrictFn h V a₀)) ≤
            (c + 1) * fourierSparsity ℚ (boolSign ℚ h)) :
    ∀ {n : Nat} (f : Assignment n → Bool), HasCCCost (xorLift f) c →
      HasPDTDepth f ((2 * C + 1) * (c + 1) ^ 6) := by
  intro n f hcc
  have hsp_le : fourierSparsity ℚ (boolSign ℚ f) ≤ 2 ^ c := (fourierSparsity_le_two_pow_ccCost hcc).1
  obtain ⟨d, hd, hdr⟩ := pdt_le_of_sparsity_drop_aux C c hstep (2 ^ c) n f
    (Nat.one_le_two_pow) hsp_le hcc
  refine hd.mono ?_
  have hlog2 : Real.log ((2 ^ c : Nat) : ℝ) ≤ (c : ℝ) := by
    have hpow : ((2 ^ c : Nat) : ℝ) = (2 : ℝ) ^ c := by norm_cast
    rw [hpow, Real.log_pow]
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
    nlinarith [log_two_le_one]
  have hstep_r : fracStepPhi C c (2 ^ c) ≤ ((2 * C + 1) * (c + 1) ^ 6 : ℝ) := by
    dsimp only [fracStepPhi]
    have hc2_le : ((c : ℝ) + 2) ≤ 2 * ((c : ℝ) + 1) := by linarith
    have hc_le : (c : ℝ) ≤ ((c : ℝ) + 1) := by linarith
    have hpow_pos : (0 : ℝ) ≤ (C : ℝ) * ((c : ℝ) + 1) ^ 4 := by positivity
    have h1 : (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) * Real.log ((2 ^ c : Nat) : ℝ) ≤
        (C : ℝ) * ((c : ℝ) + 1) ^ 4 * (2 * ((c : ℝ) + 1)) * ((c : ℝ) + 1) := by
      have hlog_nn : 0 ≤ Real.log ((2 ^ c : Nat) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ c))
      have ha : (C : ℝ) * ((c : ℝ) + 1) ^ 4 * ((c : ℝ) + 2) ≤
          (C : ℝ) * ((c : ℝ) + 1) ^ 4 * (2 * ((c : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hc2_le hpow_pos
      have hb := mul_le_mul ha (hlog2.trans hc_le) hlog_nn (by positivity)
      exact hb
    have hpow6 : (C : ℝ) * ((c : ℝ) + 1) ^ 4 * (2 * ((c : ℝ) + 1)) * ((c : ℝ) + 1) =
        2 * (C : ℝ) * ((c : ℝ) + 1) ^ 6 := by ring
    have h1_le_pow6 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 6 := by
      have : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith
      exact one_le_pow₀ this
    linarith
  have hd_nat : (d : ℝ) ≤ (((2 * C + 1) * (c + 1) ^ 6 : Nat) : ℝ) := by
    push_cast
    exact hdr.trans hstep_r
  exact_mod_cast hd_nat

/-! ## Section 3: Parameterized Hatami–Hosseini–Lovett `O(c⁶)` Theorem -/

/-- **Explicit Parameterized Sanders Quasi-Polynomial Bogolyubov–Ruzsa Hypothesis (`SandersBogolyubovSpec C_S`):**
For any dense `A : Assignment n → Bool` (`α = 1_Â(0) > 0`), there exists a linear subspace
`V ⊆ 2A + 2A` of codimension `≤ C_S * (ln(1/α) + 1)^4`, sharpening our unconditional
`bogolyubov_subspace_chang` (`codim · α ≤ 2 ln(1/α)`) to polylogarithmic codimension. -/
def SandersBogolyubovSpec (C_S : Nat) : Prop :=
  ∀ {n : Nat} (A : Assignment n → Bool),
    0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) →
    ∃ V : LinearSubspace n,
      (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
        A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
        vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
      (subspaceCodim V : ℝ) ≤
        (C_S : ℝ) * (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) + 1) ^ 4

/-- **Explicit Parameterized HHL Monochromatic-Subspace Hypothesis (`HHLMonoSubspaceSpec C_H`):**
Every non-trivial XOR function `h` with `D^{cc}(h ∘ ⊕) ≤ c` possesses a monochromatic affine coset
`a₀ + V` of codimension at most `C_H * (c + 1) ^ 5`. -/
def HHLMonoSubspaceSpec (C_H : Nat) : Prop :=
  ∀ {m c : Nat} (h : Assignment m → Bool),
    1 < fourierSparsity ℚ (boolSign ℚ h) →
    HasCCCost (xorLift h) c →
    ∃ (V : LinearSubspace m) (a₀ : Assignment m) (b₀ : Bool),
      subspaceCodim V ≤ C_H * (c + 1) ^ 5 ∧
      ∀ u : Assignment (subspaceDim V), restrictFn h V a₀ u = b₀

/-- **Explicit Parameterized HHL Quasi-Polynomial Sparsity-Drop Hypothesis (`HHLQuasiPolyStepSpec C_Q`):**
Every non-trivial XOR function `h` with `D^{cc}(h ∘ ⊕) ≤ c` possesses a subspace `V` of codimension
`≤ C_Q * (c + 1) ^ 4` reducing Fourier sign sparsity by at least `(c + 1)/(c + 2)` on all cosets. -/
def HHLQuasiPolyStepSpec (C_Q : Nat) : Prop :=
  ∀ {m c : Nat} (h : Assignment m → Bool),
    1 < fourierSparsity ℚ (boolSign ℚ h) →
    HasCCCost (xorLift h) c →
    ∃ V : LinearSubspace m,
      subspaceCodim V ≤ C_Q * (c + 1) ^ 4 ∧
      ∀ a₀ : Assignment m,
        (c + 2) * fourierSparsity ℚ (boolSign ℚ (restrictFn h V a₀)) ≤
          (c + 1) * fourierSparsity ℚ (boolSign ℚ h)

/-- **Hatami–Hosseini–Lovett `O(c⁶)` `PDT` Upper Bound under `HHLMonoSubspaceSpec`:**
`HHLMonoSubspaceSpec C_H → HasCCCost (xorLift f) c → HasPDTDepth f ((C_H + 1) * (c + 1) ^ 6)`. -/
theorem hhl_pdt_le_pow6_of_monoSubspace {C_H n c : Nat} (hHHL : HHLMonoSubspaceSpec C_H)
    {f : Assignment n → Bool} (hcc : HasCCCost (xorLift f) c) :
    HasPDTDepth f ((C_H + 1) * (c + 1) ^ 6) := by
  have hp := (pdt_le_of_mono_coset_step (C_H * (c + 1) ^ 5) c
    (fun h hgt hc => hHHL h hgt hc) f hcc).2
  refine hp.mono ?_
  have h1 : C_H * (c + 1) ^ 5 * c ≤ C_H * (c + 1) ^ 6 := by
    calc
      C_H * (c + 1) ^ 5 * c ≤ C_H * (c + 1) ^ 5 * (c + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ c)
      _ = C_H * (c + 1) ^ 6 := by ring
  have h2 : 1 ≤ (c + 1) ^ 6 := Nat.one_le_pow 6 (c + 1) (Nat.succ_pos c)
  nlinarith

/-- **Hatami–Hosseini–Lovett `O(c⁶)` `PDT` Upper Bound under `HHLQuasiPolyStepSpec`:**
`HHLQuasiPolyStepSpec C_Q → HasCCCost (xorLift f) c → HasPDTDepth f ((2 * C_Q + 1) * (c + 1) ^ 6)`. -/
theorem hhl_pdt_le_pow6_of_quasiPolyStep {C_Q n c : Nat} (hHHL : HHLQuasiPolyStepSpec C_Q)
    {f : Assignment n → Bool} (hcc : HasCCCost (xorLift f) c) :
    HasPDTDepth f ((2 * C_Q + 1) * (c + 1) ^ 6) :=
  pdt_le_of_sparsity_drop_step C_Q c (fun h hgt hc => hHHL h hgt hc) f hcc

/-- **Two-Sided HHL Structural Equivalence (`hhl_two_sided_equivalence`):**
For every `f : Assignment n → Bool`:
- Unconditionally: `D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)` (`hasCCCost_xorLift_le_two_mul_pdt`),
  `Nat.log 2 (rank(M_{f∘⊕})) ≤ D^{cc}(f ∘ ⊕)`, and `PDT(f) ≤ min n (2 ^ D^{cc}(f ∘ ⊕))`.
- Under `HHLMonoSubspaceSpec C_H` (resp. `HHLQuasiPolyStepSpec C_Q`):
  `HasCCCost (xorLift f) c → HasPDTDepth f ((C_H + 1) * (c + 1) ^ 6)` (resp. `2 * C_Q + 1`). -/
theorem hhl_two_sided_equivalence {n : Nat} (f : Assignment n → Bool) :
    (∀ d : Nat, HasPDTDepth f d → HasCCCost (xorLift f) (2 * d)) ∧
    (∀ c : Nat, HasCCCost (xorLift f) c →
      HasPDTDepth f (min n (2 ^ c)) ∧ Nat.log 2 (xorMatrix (boolSign ℚ f)).rank ≤ c) ∧
    (∀ {C_H c : Nat}, HHLMonoSubspaceSpec C_H → HasCCCost (xorLift f) c →
      HasPDTDepth f ((C_H + 1) * (c + 1) ^ 6) ∧
      HasCCCost (xorLift f) (2 * ((C_H + 1) * (c + 1) ^ 6))) ∧
    (∀ {C_Q c : Nat}, HHLQuasiPolyStepSpec C_Q → HasCCCost (xorLift f) c →
      HasPDTDepth f ((2 * C_Q + 1) * (c + 1) ^ 6) ∧
      HasCCCost (xorLift f) (2 * ((2 * C_Q + 1) * (c + 1) ^ 6))) := by
  refine ⟨fun _ hd => hasCCCost_xorLift_le_two_mul_pdt hd, fun c hcc => ?_,
    fun hH hcc => ?_, fun hQ hcc => ?_⟩
  · refine ⟨hasPDTDepth_le_min_n_two_pow_ccCost hcc, ?_⟩
    rw [xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f)]
    exact (log2_fourierSparsity_le_ccCost hcc).1
  · have hp := hhl_pdt_le_pow6_of_monoSubspace hH hcc
    exact ⟨hp, hasCCCost_xorLift_le_two_mul_pdt hp⟩
  · have hp := hhl_pdt_le_pow6_of_quasiPolyStep hQ hcc
    exact ⟨hp, hasCCCost_xorLift_le_two_mul_pdt hp⟩

/-! ## Section 4: `deg_{𝔽₂}(f) ≤ PDT(f)` & Concrete Witness Separations -/

private theorem anfCoeff_xor {n : Nat} (g₁ g₂ : Assignment n → Bool) (S : Assignment n) :
    anfCoeff (fun x => xor (g₁ x) (g₂ x)) S = anfCoeff g₁ S + anfCoeff g₂ S := by
  dsimp only [anfCoeff]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : bitSubset x S = true
  · simp [hx]; cases g₁ x <;> cases g₂ x <;> decide
  · simp [hx]

private theorem anfCoeff_const {n : Nat} (b : Bool) (S : Assignment n) :
    anfCoeff (fun _ => b) S = if S = vecZero n then (if b then 1 else 0) else 0 := by
  classical
  dsimp only [anfCoeff]
  by_cases hS : S = vecZero n
  · subst hS
    have huniq : ∀ x : Assignment n,
        (if bitSubset x (vecZero n) = true then (if b then (1 : ZMod 2) else 0) else 0) =
        if x = vecZero n then (if b then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = vecZero n
      · subst hx; simp [vecZero]
      · have hnot : bitSubset x (vecZero n) = false := by
          by_contra hb
          have hbt : bitSubset x (vecZero n) = true := Bool.eq_true_of_not_eq_false hb
          apply hx
          funext i
          cases hxi : x i
          · rfl
          · have := (bitSubset_eq_true x (vecZero n)).mp hbt i hxi
            simp [vecZero] at this
        simp [hx, hnot]
    rw [Finset.sum_congr rfl fun x _ => huniq x]
    simp
  · rw [ite_eq_right (fun h => False.elim (hS h))]
    cases b
    · simp
    · have hex : ∃ i₀ : Fin n, S i₀ = true := by
        by_contra hnone
        apply hS
        funext i
        cases hSi : S i
        · rfl
        · exact False.elim (hnone ⟨i, hSi⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      let s := Finset.univ.filter fun x : Assignment n => bitSubset x S = true
      let s0 := s.filter fun x => x i₀ = false
      let s1 := s.filter fun x => x i₀ = true
      have hsum_card : ∑ x : Assignment n,
          (if bitSubset x S = true then (1 : ZMod 2) else 0) = (s.card : ZMod 2) := by
        rw [Finset.card_filter]; simp [Finset.sum_ite]
      have hdisj : Disjoint s0 s1 := by
        rw [Finset.disjoint_left]; intro x h0 h1
        have a0 : x i₀ = false := (Finset.mem_filter.mp h0).2
        have a1 : x i₀ = true := (Finset.mem_filter.mp h1).2
        rw [a0] at a1; exact Bool.noConfusion a1
      have hunion : s = s0 ∪ s1 := by
        ext x; simp only [s0, s1, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          by_cases hxi : x i₀ = true
          · exact Or.inr ⟨hx, hxi⟩
          · exact Or.inl ⟨hx, Bool.eq_false_iff.mpr hxi⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hbij : s0.card = s1.card := by
        refine Finset.card_bij (fun x _ => vecXor x (vecUnit n i₀)) ?_ ?_ ?_
        · intro x hx
          have hxm := Finset.mem_filter.mp hx
          have hxs := (Finset.mem_filter.mp hxm.1).2
          have hx0 : x i₀ = false := hxm.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [bitSubset_eq_true]
            intro i hii
            by_cases hi : i = i₀
            · subst hi; exact hi₀
            · have h1 : x i = true := by simpa [vecXor, vecUnit, hi] using hii
              exact (bitSubset_eq_true x S).mp hxs i h1
          · simp [vecXor, vecUnit, hx0]
        · intro x₁ _ x₂ _ heq
          have h := congrArg (fun z => vecXor z (vecUnit n i₀)) heq
          simpa using h
        · intro x hx
          have hxm := Finset.mem_filter.mp hx
          have hxs := (Finset.mem_filter.mp hxm.1).2
          have hx1 : x i₀ = true := hxm.2
          refine ⟨vecXor x (vecUnit n i₀), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [bitSubset_eq_true]
            intro i hii
            by_cases hi : i = i₀
            · subst hi; exact hi₀
            · have h1 : x i = true := by simpa [vecXor, vecUnit, hi] using hii
              exact (bitSubset_eq_true x S).mp hxs i h1
          · simp [vecXor, vecUnit, hx1]
          · simp
      have hcard : s.card = s0.card + s1.card := by rw [hunion, Finset.card_union_of_disjoint hdisj]
      have h20 : ((2 : Nat) : ZMod 2) = 0 := by decide
      simp only [ite_true]
      rw [hsum_card, hcard, ← hbij, ← two_mul, Nat.cast_mul, h20, zero_mul]

private theorem anfCoeff_coord_and {n : Nat} (i : Fin n) (g : Assignment n → Bool) (T : Assignment n) :
    anfCoeff (fun x => x i && g x) T =
      if T i then anfCoeff g T + anfCoeff g (vecXor T (vecUnit n i)) else 0 := by
  classical
  dsimp only [anfCoeff]
  by_cases hTi : T i = true
  · simp only [hTi, ↓reduceIte]
    have hneg_eq : (anfCoeff g (vecXor T (vecUnit n i)) : ZMod 2) =
        -(∑ x : Assignment n, if bitSubset x (vecXor T (vecUnit n i)) then
            (if g x then (1 : ZMod 2) else 0) else 0) := by
      have h2 : ∀ a : ZMod 2, a = -a := by decide
      exact h2 _
    dsimp only [anfCoeff] at hneg_eq
    have hsplit : ∑ x : Assignment n, (if bitSubset x T then (if g x then (1 : ZMod 2) else 0) else 0) =
        ∑ x : Assignment n, (if bitSubset x T then (if x i && g x then (1 : ZMod 2) else 0) else 0) +
        ∑ x : Assignment n,
          (if bitSubset x (vecXor T (vecUnit n i)) then (if g x then (1 : ZMod 2) else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxT : bitSubset x T = true
      · have hxsub : bitSubset x (vecXor T (vecUnit n i)) = !x i := by
          by_cases hxi : x i = true
          · simp only [hxi, Bool.not_true, Bool.eq_false_iff]
            intro hsub
            rw [bitSubset_eq_true] at hsub
            have := hsub i hxi
            simp [vecXor, vecUnit, hTi] at this
          · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
            simp only [hxf, Bool.not_false]
            rw [bitSubset_eq_true]
            intro j hxj
            by_cases hj : j = i
            · subst hj; rw [hxj] at hxf; exact Bool.noConfusion hxf
            · simp [vecXor, vecUnit, hj]
              exact (bitSubset_eq_true x T).mp hxT j hxj
        simp [hxT, hxsub]
        cases hxi : x i <;> cases g x <;> decide
      · have hxf : bitSubset x T = false := Bool.eq_false_iff.mpr hxT
        have hnot : bitSubset x (vecXor T (vecUnit n i)) = false := by
          by_contra hb
          have hbt := Bool.eq_true_of_not_eq_false hb
          apply hxT
          rw [bitSubset_eq_true]
          intro j hxj
          have hj := (bitSubset_eq_true x (vecXor T (vecUnit n i))).mp hbt j hxj
          by_cases hji : j = i
          · subst hji; exact hTi
          · simpa [vecXor, vecUnit, hji] using hj
        simp [hxf, hnot]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc
      (∑ x : Assignment n,
          if bitSubset x T then (if x i && g x then (1 : ZMod 2) else 0) else 0)
          = (∑ x : Assignment n,
              if bitSubset x T then (if x i && g x then (1 : ZMod 2) else 0) else 0) +
            ((∑ x : Assignment n,
              if bitSubset x (vecXor T (vecUnit n i)) then
                (if g x then (1 : ZMod 2) else 0) else 0) +
            (∑ x : Assignment n,
              if bitSubset x (vecXor T (vecUnit n i)) then
                (if g x then (1 : ZMod 2) else 0) else 0)) := by
              rw [h2, add_zero]
      _ = _ := by rw [← add_assoc, ← hsplit]
  · have hTf : T i = false := Bool.eq_false_iff.mpr hTi
    simp only [hTf, Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxT : bitSubset x T = true
    · have hxi : x i = false := by
        cases hxi' : x i
        · rfl
        · exfalso; have := (bitSubset_eq_true x T).mp hxT i hxi'; rw [hTf] at this
          exact Bool.noConfusion this
      simp [hxT, hxi]
    · simp [hxT]

private theorem hammingWeight_le_xor_unit {n : Nat} (T : Assignment n) (i : Fin n) (hTi : T i = true) :
    hammingWeight T = hammingWeight (vecXor T (vecUnit n i)) + 1 := by
  have hins : Finset.univ.filter (fun j => T j = true) =
      insert i (Finset.univ.filter fun j => vecXor T (vecUnit n i) j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = i
    · subst hj; simp [hTi]
    · simp [hj, vecXor, vecUnit]
  have hnotmem : i ∉ Finset.univ.filter (fun j => vecXor T (vecUnit n i) j = true) := by
    simp [vecXor, vecUnit, hTi]
  dsimp only [hammingWeight]
  rw [hins, Finset.card_insert_of_notMem hnotmem]

private theorem f2Deg_coord_and_le {n d : Nat} (i : Fin n) {g : Assignment n → Bool}
    (hg : f2Deg g ≤ d) : f2Deg (fun x => x i && g x) ≤ d + 1 := by
  dsimp only [f2Deg] at hg ⊢
  rw [Finset.sup_le_iff]
  intro T hT
  have hTnz : anfCoeff (fun x => x i && g x) T ≠ 0 := (Finset.mem_filter.mp hT).2
  rw [anfCoeff_coord_and] at hTnz
  by_cases hTi : T i = true
  · simp only [hTi, ↓reduceIte] at hTnz
    have hcases : anfCoeff g T ≠ 0 ∨ anfCoeff g (vecXor T (vecUnit n i)) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hTnz
      rw [hnone.1, hnone.2, add_zero]
    rcases hcases with h1 | h2
    · have h1m : T ∈ anfSupport g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      exact (Finset.sup_le_iff.mp hg T h1m).trans (Nat.le_succ d)
    · have h2m : vecXor T (vecUnit n i) ∈ anfSupport g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      have h2le := Finset.sup_le_iff.mp hg (vecXor T (vecUnit n i)) h2m
      rw [hammingWeight_le_xor_unit T i hTi]
      omega
  · simp [hTi] at hTnz

private theorem f2Deg_xor_le {n d : Nat} {g₁ g₂ : Assignment n → Bool}
    (h1 : f2Deg g₁ ≤ d) (h2 : f2Deg g₂ ≤ d) : f2Deg (fun x => xor (g₁ x) (g₂ x)) ≤ d := by
  dsimp only [f2Deg] at h1 h2 ⊢
  rw [Finset.sup_le_iff]
  intro T hT
  have hTnz : anfCoeff (fun x => xor (g₁ x) (g₂ x)) T ≠ 0 := (Finset.mem_filter.mp hT).2
  rw [anfCoeff_xor] at hTnz
  have hcases : anfCoeff g₁ T ≠ 0 ∨ anfCoeff g₂ T ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hTnz; rw [hnone.1, hnone.2, add_zero]
  rcases hcases with ha | hb
  · exact Finset.sup_le_iff.mp h1 T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  · exact Finset.sup_le_iff.mp h2 T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

private def f2DotPrefix {n : Nat} (a x : Assignment n) : (m : Nat) → m ≤ n → Bool
  | 0, _ => false
  | m + 1, hm =>
      xor (a ⟨m, hm⟩ && x ⟨m, hm⟩) (f2DotPrefix a x m (Nat.le_of_lt hm))

private theorem f2DotPrefix_zmod {n : Nat} (a x : Assignment n) :
    ∀ (m : Nat) (hm : m ≤ n),
      f2DotPrefix a x m hm =
        decide ((∑ i : Fin m, vecZMod a (Fin.castLE hm i) * vecZMod x (Fin.castLE hm i)) = 1)
  | 0, _ => by simp [f2DotPrefix]
  | m + 1, hm => by
      have ih := f2DotPrefix_zmod a x m (Nat.le_of_lt hm)
      dsimp only [f2DotPrefix]
      rw [ih, Fin.sum_univ_castSucc]
      have ha : decide (vecZMod a ⟨m, hm⟩ * vecZMod x ⟨m, hm⟩ = 1) = (a ⟨m, hm⟩ && x ⟨m, hm⟩) := by
        cases ha' : a ⟨m, hm⟩ <;> cases hx' : x ⟨m, hm⟩ <;> simp [vecZMod, ha', hx']
      have hcast_last : Fin.castLE hm (Fin.last m) = (⟨m, hm⟩ : Fin n) := rfl
      rw [hcast_last]
      have hz1 : vecZMod a ⟨m, hm⟩ * vecZMod x ⟨m, hm⟩ = 0 ∨
          vecZMod a ⟨m, hm⟩ * vecZMod x ⟨m, hm⟩ = 1 :=
        zmod2_cases _
      have hz2 : (∑ i : Fin m, vecZMod a (Fin.castLE (Nat.le_of_lt hm) i) *
          vecZMod x (Fin.castLE (Nat.le_of_lt hm) i)) = 0 ∨
          (∑ i : Fin m, vecZMod a (Fin.castLE (Nat.le_of_lt hm) i) *
          vecZMod x (Fin.castLE (Nat.le_of_lt hm) i)) = 1 :=
        zmod2_cases _
      have hcast_eq : (∑ x_1 : Fin m, vecZMod a (Fin.castLE hm x_1.castSucc) *
          vecZMod x (Fin.castLE hm x_1.castSucc)) =
          ∑ x_1 : Fin m, vecZMod a (Fin.castLE (Nat.le_of_lt hm) x_1) *
          vecZMod x (Fin.castLE (Nat.le_of_lt hm) x_1) := rfl
      rw [hcast_eq, ← ha]
      rcases hz1 with h0 | h1 <;> rcases hz2 with s0 | s1
      · simp [h0, s0]
      · simp [h0, s1]
      · simp [h1, s0]
      · simp [h1, s1]

private theorem f2DotPrefix_eq_f2Dot {n : Nat} (a x : Assignment n) :
    f2DotPrefix a x n (le_refl n) = f2Dot a x := by
  rw [f2DotPrefix_zmod a x n (le_refl n)]
  dsimp only [f2Dot, dotProduct]
  rfl

private theorem f2Dot_aux_and_deg {n d : Nat} (a : Assignment n) {g : Assignment n → Bool}
    (hg : f2Deg g ≤ d) :
    ∀ (m : Nat) (hm : m ≤ n), f2Deg (fun x => f2DotPrefix a x m hm && g x) ≤ d + 1 := by
  intro m hm
  induction m with
  | zero =>
      have hfalse : (fun x => f2DotPrefix a x 0 hm && g x) = fun _ => false := by
        funext x; rfl
      rw [hfalse]
      dsimp only [f2Deg]
      rw [Finset.sup_le_iff]
      intro T hT
      have hTnz := (Finset.mem_filter.mp hT).2
      rw [anfCoeff_const] at hTnz
      simp at hTnz
  | succ m ihm =>
      have ihm' := ihm (Nat.le_of_lt hm)
      let i₀ : Fin n := ⟨m, hm⟩
      have hrewrite : (fun x => f2DotPrefix a x (m + 1) hm && g x) =
          fun x => xor (a i₀ && (x i₀ && g x))
            (f2DotPrefix a x m (Nat.le_of_lt hm) && g x) := by
        funext x
        dsimp only [f2DotPrefix]
        cases a i₀ <;> cases x i₀ <;> cases f2DotPrefix a x m (Nat.le_of_lt hm) <;>
          cases g x <;> simp
      rw [hrewrite]
      refine f2Deg_xor_le ?_ ihm'
      by_cases hai : a i₀ = true
      · simp only [hai, Bool.true_and]
        exact f2Deg_coord_and_le i₀ hg
      · have haf : a i₀ = false := Bool.eq_false_iff.mpr hai
        have hf0 : (fun x => a i₀ && (x i₀ && g x)) = fun _ => false := by
          funext x; simp [haf]
        rw [hf0]
        dsimp only [f2Deg]
        rw [Finset.sup_le_iff]
        intro T hT
        have hTnz := (Finset.mem_filter.mp hT).2
        rw [anfCoeff_const] at hTnz
        simp at hTnz

/-- **Exact `𝔽₂`-Degree Lower Bound on Parity Decision Trees (`f2Deg_le_pdt`):**
Every `T : ParityDT n Bool` satisfies `f2Deg T.eval ≤ T.depth`, so `HasPDTDepth f d → f2Deg f ≤ d`. -/
theorem f2Deg_le_pdt {n d : Nat} {f : Assignment n → Bool} (hpdt : HasPDTDepth f d) :
    f2Deg f ≤ d := by
  obtain ⟨T, hdep, hcomp⟩ := hpdt
  have heq : T.eval = f := funext hcomp
  rw [← heq]
  refine le_trans ?_ hdep
  clear heq hcomp hdep d f
  induction T with
  | leaf out =>
      dsimp only [ParityDT.eval, ParityDT.depth, f2Deg]
      rw [Finset.sup_le_iff]
      intro S hS
      have hSnz := (Finset.mem_filter.mp hS).2
      rw [anfCoeff_const] at hSnz
      by_cases hS0 : S = vecZero n
      · subst hS0; simp [hammingWeight, vecZero]
      · simp [hS0] at hSnz
  | branch a k ih =>
      have hF := ih false
      have hT := ih true
      let dmax := max (k false).depth (k true).depth
      have hF' : f2Deg (k false).eval ≤ dmax := hF.trans (Nat.le_max_left _ _)
      have hT' : f2Deg (k true).eval ≤ dmax := hT.trans (Nat.le_max_right _ _)
      have hrew : (ParityDT.branch a k).eval = fun x =>
          xor ((k false).eval x) (f2Dot a x && xor ((k true).eval x) ((k false).eval x)) := by
        funext x
        dsimp only [ParityDT.eval]
        cases f2Dot a x <;> cases (k false).eval x <;> cases (k true).eval x <;> decide
      rw [hrew]
      dsimp only [ParityDT.depth]
      refine f2Deg_xor_le (hF'.trans (Nat.le_succ _)) ?_
      have hdot := f2Dot_aux_and_deg a (f2Deg_xor_le hT' hF') n (le_refl n)
      have heq_f : (fun x => f2Dot a x && xor ((k true).eval x) ((k false).eval x)) =
          fun x => f2DotPrefix a x n (le_refl n) && xor ((k true).eval x) ((k false).eval x) := by
        funext x; rw [f2DotPrefix_eq_f2Dot]
      rw [heq_f]
      exact hdot

/-- All-ones vector `vecAllOnes n : Assignment n`. -/
def vecAllOnes (n : Nat) : Assignment n := fun _ => true

/-- Concrete Witness 1: **Full Parity** `parityFn n x = ⨁ᵢ xᵢ`. -/
def parityFn (n : Nat) (x : Assignment n) : Bool :=
  f2Dot (vecAllOnes n) x

private theorem queryDT_unqueried_agree {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (x : Assignment n),
      ∃ S : Finset (Fin n), S.card ≤ dtDepth t ∧
        ∀ y : Assignment n, (∀ i ∈ S, y i = x i) → t.eval y = t.eval x
  | .leaf _, _ => ⟨∅, by simp [dtDepth], fun _ _ => rfl⟩
  | .branch v k, x => by
      obtain ⟨S', hS', heq⟩ := queryDT_unqueried_agree (k (x v)) x
      refine ⟨insert v S', ?_, fun y hy => ?_⟩
      · have h1 := Finset.card_insert_le v S'
        dsimp only [dtDepth]
        have h2 : dtDepth (k (x v)) ≤ max (dtDepth (k false)) (dtDepth (k true)) := by
          cases x v
          · exact Nat.le_max_left _ _
          · exact Nat.le_max_right _ _
        omega
      · have hyv : y v = x v := hy v (Finset.mem_insert_self v S')
        dsimp only [PNP.QueryTFNP.QueryDT.eval]
        rw [hyv]
        exact heq y fun i hi => hy i (Finset.mem_insert_of_mem hi)

/-- **Witness 1 Separation (`parityFn_spec`):**
`parityFn n` has Fourier sign sparsity `1`, `HasPDTDepth ≤ 1`, `HasCCCost ≤ 2`, yet
`¬ HasDTDepth (parityFn n) (n - 1)` whenever `1 ≤ n` (`DT = n` vs `PDT = 1`). -/
theorem parityFn_spec {n : Nat} (hn : 1 ≤ n) :
    fourierSparsity ℚ (boolSign ℚ (parityFn n)) = 1 ∧
    HasPDTDepth (parityFn n) 1 ∧
    HasCCCost (xorLift (parityFn n)) 2 ∧
    ¬ HasDTDepth (parityFn n) (n - 1) := by
  have hpdt : HasPDTDepth (parityFn n) 1 := by
    refine ⟨.branch (vecAllOnes n) (fun b => .leaf b), by simp [ParityDT.depth], fun x => rfl⟩
  have hcc : HasCCCost (xorLift (parityFn n)) 2 := hasCCCost_xorLift_le_two_mul_pdt hpdt
  have hsp : fourierSparsity ℚ (boolSign ℚ (parityFn n)) = 1 := by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have hone := one_le_fourierSparsity_boolSign h2 (parityFn n)
    have hsupp : fourierSupport ℚ (boolSign ℚ (parityFn n)) = {vecAllOnes n} := by
      ext S
      rw [mem_fourierSupport, Finset.mem_singleton]
      have hchar : boolSign ℚ (parityFn n) = walshCharF ℚ (vecAllOnes n) := rfl
      rw [hchar, PNP.XORCommFourierSparsityCore.fourierCoeff_walshChar h2]
      by_cases hS : S = vecAllOnes n <;> simp [hS]
    have hcard : fourierSparsity ℚ (boolSign ℚ (parityFn n)) = 1 := by
      dsimp only [fourierSparsity]; rw [hsupp, Finset.card_singleton]
    exact hcard
  have hndt : ¬ HasDTDepth (parityFn n) (n - 1) := by
    rintro ⟨t, hdep, hcomp⟩
    obtain ⟨S, hScard, hagree⟩ := queryDT_unqueried_agree t (vecZero n)
    have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hem
      have := Finset.card_le_card hsub
      omega
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀n : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
    have hev : t.eval (vecUnit n i₀) = t.eval (vecZero n) := by
      apply hagree
      intro i hi
      have hne_i : i ≠ i₀ := fun heq => hi₀n (heq ▸ hi)
      simp [vecUnit, vecZero, hne_i]
    have hp0 : parityFn n (vecZero n) = false := f2Dot_zero_right _
    have hp1 : parityFn n (vecUnit n i₀) = true := by
      dsimp only [parityFn]
      rw [f2Dot_unit_right]
      rfl
    rw [hcomp (vecUnit n i₀), hcomp (vecZero n), hp1, hp0] at hev
    exact Bool.noConfusion hev
  exact ⟨hsp, hpdt, hcc, hndt⟩

private def innerProductAux (k : Nat) (z : Assignment (k + k)) :
    (m : Nat) → m ≤ k → Bool
  | 0, _ => false
  | m + 1, hm =>
      xor (innerProductAux k z m (Nat.le_of_lt hm))
        (z (Fin.castAdd k ⟨m, hm⟩) && z (Fin.natAdd k ⟨m, hm⟩))

/-- Concrete Witness 2: **Inner Product** `IP_k(x, y) = ⨁_{i<k} (xᵢ ∧ yᵢ)` on `Assignment (k + k)`. -/
def innerProductFn (k : Nat) (z : Assignment (k + k)) : Bool :=
  innerProductAux k z k (Nat.le_refl k)

private theorem innerProductAux_walsh {k : Nat} (z : Assignment (k + k)) :
    ∀ (m : Nat) (hm : m ≤ k),
      walshSignF ℚ (innerProductAux k z m hm) =
        ∏ i : Fin m, walshSignF ℚ (z (Fin.castAdd k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) &&
          z (Fin.natAdd k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩))
  | 0, _ => by simp [innerProductAux, walshSignF]
  | m + 1, hm => by
      dsimp only [innerProductAux]
      rw [walshSignF_xor, innerProductAux_walsh z m (Nat.le_of_lt hm), Fin.prod_univ_castSucc]
      rfl

private theorem walshCharF_add_split {k : Nat} (S z : Assignment (k + k)) :
    walshCharF ℚ S z = ∏ i : Fin k,
      (walshSignF ℚ (S (Fin.castAdd k i) && z (Fin.castAdd k i)) *
        walshSignF ℚ (S (Fin.natAdd k i) && z (Fin.natAdd k i))) := by
  dsimp only [walshCharF, f2Dot]
  have hgen : ∀ (s : Finset (Fin (k + k))),
      walshSignF ℚ (decide (∑ j ∈ s, vecZMod S j * vecZMod z j = 1)) =
        ∏ j ∈ s, walshSignF ℚ (S j && z j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [walshSignF]
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj]
        have ha : decide (vecZMod S j * vecZMod z j = 1) = (S j && z j) := by
          cases hSj : S j <;> cases hzj : z j <;> simp [vecZMod, hSj, hzj]
        have hz1 : vecZMod S j * vecZMod z j = 0 ∨ vecZMod S j * vecZMod z j = 1 :=
          zmod2_cases _
        have hz2 : (∑ t ∈ s, vecZMod S t * vecZMod z t) = 0 ∨
            (∑ t ∈ s, vecZMod S t * vecZMod z t) = 1 :=
          zmod2_cases _
        have hstep : decide (vecZMod S j * vecZMod z j + ∑ t ∈ s, vecZMod S t * vecZMod z t = 1) =
            xor (S j && z j) (decide (∑ t ∈ s, vecZMod S t * vecZMod z t = 1)) := by
          rw [← ha]
          rcases hz1 with h0 | h1 <;> rcases hz2 with s0 | s1
          · simp [h0, s0]
          · simp [h0, s1]
          · simp [h1, s0]
          · simp [h1, s1]
        rw [hstep, walshSignF_xor, ih]
  have hdot_sum : walshSignF ℚ (decide (vecZMod S ⬝ᵥ vecZMod z = 1)) =
      walshSignF ℚ (decide (∑ j : Fin (k + k), vecZMod S j * vecZMod z j = 1)) := rfl
  rw [hdot_sum, hgen Finset.univ, Fin.prod_univ_add, ← Finset.prod_mul_distrib]

private def innerProductPDT (k : Nat) :
    (m : Nat) → m ≤ k → Assignment (k + k) → ParityDT (k + k) Bool
  | 0, _, yMask => .branch yMask fun bit => .leaf bit
  | m + 1, hm, yMask =>
      let xm : Fin (k + k) := Fin.castAdd k ⟨m, hm⟩
      let ym : Fin (k + k) := Fin.natAdd k ⟨m, hm⟩
      .branch (vecUnit (k + k) xm) fun bit =>
        innerProductPDT k m (Nat.le_of_lt hm)
          (if bit then vecXor yMask (vecUnit (k + k) ym) else yMask)

private theorem innerProductPDT_depth (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (yMask : Assignment (k + k)),
      (innerProductPDT k m hm yMask).depth ≤ m + 1
  | 0, _, _ => by simp [innerProductPDT, ParityDT.depth]
  | m + 1, hm, yMask => by
      dsimp only [innerProductPDT, ParityDT.depth]
      have hF := innerProductPDT_depth k m (Nat.le_of_lt hm) yMask
      have hT := innerProductPDT_depth k m (Nat.le_of_lt hm)
        (vecXor yMask (vecUnit (k + k) (Fin.natAdd k ⟨m, hm⟩)))
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.succ_le_succ (max_le hF hT)

private theorem f2Dot_xor_natAdd_cancel {k m : Nat} (yMask z : Assignment (k + k))
    (hm : m < k) :
    f2Dot (vecXor yMask (vecUnit (k + k) (Fin.natAdd k ⟨m, hm⟩))) z =
      xor (f2Dot yMask z) (z (Fin.natAdd k ⟨m, hm⟩)) := by
  rw [f2Dot_xor_left, f2Dot_unit_left]

private theorem innerProductPDT_eval (k : Nat) (z : Assignment (k + k)) :
    ∀ (m : Nat) (hm : m ≤ k) (yMask : Assignment (k + k)),
      (innerProductPDT k m hm yMask).eval z =
        xor (f2Dot yMask z) (innerProductAux k z m hm)
  | 0, _, yMask => by
      simp [innerProductPDT, ParityDT.eval, innerProductAux]
  | m + 1, hm, yMask => by
      dsimp only [innerProductPDT, ParityDT.eval]
      rw [f2Dot_unit_left]
      rw [innerProductPDT_eval k z m (Nat.le_of_lt hm)]
      dsimp only [innerProductAux]
      cases hzm : z (Fin.castAdd k ⟨m, hm⟩)
      · simp
      · simp only [ite_true]
        rw [f2Dot_xor_natAdd_cancel]
        cases hfy : f2Dot yMask z <;> cases hin : innerProductAux k z m (Nat.le_of_lt hm) <;>
          cases hzn : z (Fin.natAdd k ⟨m, hm⟩) <;> simp

/-- **Witness 2 Separation (`innerProductFn_spec`):**
`innerProductFn k` on `2 * k` bits has full Fourier sparsity `4 ^ k`, forcing
`2 * k ≤ D^{cc}(IP_k ∘ ⊕)`, while `HasPDTDepth (innerProductFn k) (k + 1)` and
`HasCCCost (xorLift (innerProductFn k)) (2 * (k + 1))`. -/
theorem innerProductFn_spec (k : Nat) :
    fourierSparsity ℚ (boolSign ℚ (innerProductFn k)) = 4 ^ k ∧
    HasPDTDepth (innerProductFn k) (k + 1) ∧
    HasCCCost (xorLift (innerProductFn k)) (2 * (k + 1)) ∧
    ∀ c : Nat, HasCCCost (xorLift (innerProductFn k)) c → 2 * k ≤ c := by
  have hsp : fourierSparsity ℚ (boolSign ℚ (innerProductFn k)) = 4 ^ k := by
    have hcoeff_nz : ∀ S : Assignment (k + k),
        fourierCoeff ℚ (boolSign ℚ (innerProductFn k)) S ≠ 0 := by
      intro S
      let ePairs : Assignment (k + k) ≃ (Fin k → Bool × Bool) :=
        { toFun := fun z i => (z (Fin.castAdd k i), z (Fin.natAdd k i))
          invFun := fun p j => if h : j.val < k then (p ⟨j.val, h⟩).1
            else (p ⟨j.val - k, by omega⟩).2
          left_inv := fun z => by
            funext j
            by_cases hjk : j.val < k
            · simp only [hjk, ↓reduceDIte]
              congr 1
            · simp only [hjk, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp [Fin.natAdd]; omega)
          right_inv := fun p => by
            funext i
            have hi1 : (Fin.castAdd k i).val < k := i.isLt
            have hi2 : ¬ (Fin.natAdd k i).val < k := by dsimp [Fin.natAdd]; omega
            simp only [hi1, hi2, ↓reduceDIte]
            apply Prod.ext
            · rfl
            · have hsub : (⟨(Fin.natAdd k i).val - k, by dsimp [Fin.natAdd]; omega⟩ : Fin k) = i :=
                Fin.ext (by dsimp [Fin.natAdd]; omega)
              change (p ⟨(Fin.natAdd k i).val - k, _⟩).2 = (p i).2
              rw [hsub] }
      have hfactor : ∑ z : Assignment (k + k),
          boolSign ℚ (innerProductFn k) z * walshCharF ℚ S z =
          ∏ i : Fin k, ∑ ab : Bool × Bool,
            walshSignF ℚ (ab.1 && ab.2) *
              (walshSignF ℚ (S (Fin.castAdd k i) && ab.1) *
                walshSignF ℚ (S (Fin.natAdd k i) && ab.2)) := by
        rw [← Equiv.sum_comp ePairs.symm]
        have hterm : ∀ p : Fin k → Bool × Bool,
            boolSign ℚ (innerProductFn k) (ePairs.symm p) * walshCharF ℚ S (ePairs.symm p) =
              ∏ i : Fin k, (walshSignF ℚ ((p i).1 && (p i).2) *
                (walshSignF ℚ (S (Fin.castAdd k i) && (p i).1) *
                  walshSignF ℚ (S (Fin.natAdd k i) && (p i).2))) := by
          intro p
          have h1 : boolSign ℚ (innerProductFn k) (ePairs.symm p) =
              ∏ i : Fin k, walshSignF ℚ ((p i).1 && (p i).2) := by
            dsimp only [boolSign, innerProductFn]
            rw [innerProductAux_walsh (ePairs.symm p) k (le_refl k)]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi1 : (Fin.castAdd k i).val < k := i.isLt
            have hi2 : ¬ (Fin.natAdd k i).val < k := by dsimp [Fin.natAdd]; omega
            have hfl : (⟨(Fin.castAdd k i).val, hi1⟩ : Fin k) = i := Fin.ext rfl
            have hfr : (⟨(Fin.natAdd k i).val - k, by dsimp [Fin.natAdd]; omega⟩ : Fin k) = i :=
              Fin.ext (by dsimp [Fin.natAdd]; omega)
            have hl : ePairs.symm p (Fin.castAdd k i) = (p i).1 := by
              change (if h : (Fin.castAdd k i).val < k then (p ⟨_, h⟩).1 else _) = (p i).1
              simp only [hi1, ↓reduceDIte, hfl]
            have hr : ePairs.symm p (Fin.natAdd k i) = (p i).2 := by
              change (if h : (Fin.natAdd k i).val < k then (p ⟨_, h⟩).1
                else (p ⟨(Fin.natAdd k i).val - k, _⟩).2) = (p i).2
              simp only [hi2, ↓reduceDIte, hfr]
            change walshSignF ℚ (ePairs.symm p (Fin.castAdd k i) &&
              ePairs.symm p (Fin.natAdd k i)) = _
            rw [hl, hr]
          have h2 := walshCharF_add_split S (ePairs.symm p)
          have h2' : walshCharF ℚ S (ePairs.symm p) = ∏ i : Fin k,
              (walshSignF ℚ (S (Fin.castAdd k i) && (p i).1) *
                walshSignF ℚ (S (Fin.natAdd k i) && (p i).2)) := by
            rw [h2]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi1 : (Fin.castAdd k i).val < k := i.isLt
            have hi2 : ¬ (Fin.natAdd k i).val < k := by dsimp [Fin.natAdd]; omega
            have hfl : (⟨(Fin.castAdd k i).val, hi1⟩ : Fin k) = i := Fin.ext rfl
            have hfr : (⟨(Fin.natAdd k i).val - k, by dsimp [Fin.natAdd]; omega⟩ : Fin k) = i :=
              Fin.ext (by dsimp [Fin.natAdd]; omega)
            have hl : ePairs.symm p (Fin.castAdd k i) = (p i).1 := by
              change (if h : (Fin.castAdd k i).val < k then (p ⟨_, h⟩).1 else _) = (p i).1
              simp only [hi1, ↓reduceDIte, hfl]
            have hr : ePairs.symm p (Fin.natAdd k i) = (p i).2 := by
              change (if h : (Fin.natAdd k i).val < k then (p ⟨_, h⟩).1
                else (p ⟨(Fin.natAdd k i).val - k, _⟩).2) = (p i).2
              simp only [hi2, ↓reduceDIte, hfr]
            rw [hl, hr]
          rw [h1, h2', ← Finset.prod_mul_distrib]
        rw [Finset.sum_congr rfl fun p _ => hterm p]
        exact (Fintype.prod_sum (fun (i : Fin k) (ab : Bool × Bool) =>
          walshSignF ℚ (ab.1 && ab.2) *
            (walshSignF ℚ (S (Fin.castAdd k i) && ab.1) *
              walshSignF ℚ (S (Fin.natAdd k i) && ab.2)))).symm
      have hterm_nz : ∀ i : Fin k,
          (∑ ab : Bool × Bool,
            walshSignF ℚ (ab.1 && ab.2) *
              (walshSignF ℚ (S (Fin.castAdd k i) && ab.1) *
                walshSignF ℚ (S (Fin.natAdd k i) && ab.2))) ≠ 0 := by
        intro i
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        cases S (Fin.castAdd k i) <;> cases S (Fin.natAdd k i) <;> norm_num [walshSignF]
      have hprod_nz : ∑ z : Assignment (k + k),
          boolSign ℚ (innerProductFn k) z * walshCharF ℚ S z ≠ 0 := by
        rw [hfactor]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hterm_nz i
      dsimp only [fourierCoeff]
      exact mul_ne_zero (inv_ne_zero (by positivity)) hprod_nz
    have hsupp : fourierSupport ℚ (boolSign ℚ (innerProductFn k)) = Finset.univ := by
      ext S; simp [mem_fourierSupport, hcoeff_nz S]
    dsimp only [fourierSparsity]
    rw [hsupp, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment]
    calc
      2 ^ (k + k) = 2 ^ (2 * k) := by rw [two_mul]
      _ = (2 ^ 2) ^ k := pow_mul 2 2 k
      _ = 4 ^ k := by norm_num
  have hpdt : HasPDTDepth (innerProductFn k) (k + 1) := by
    refine ⟨innerProductPDT k k (le_refl k) (vecZero (k + k)),
      innerProductPDT_depth k k (le_refl k) _, fun z => ?_⟩
    rw [innerProductPDT_eval k z k (le_refl k) (vecZero (k + k)), f2Dot_zero_left, Bool.false_xor]
    rfl
  have hcc := hasCCCost_xorLift_le_two_mul_pdt hpdt
  refine ⟨hsp, hpdt, hcc, fun c hccc => ?_⟩
  have hlog := (log2_fourierSparsity_le_ccCost hccc).1
  rw [hsp] at hlog
  have h4 : 4 ^ k = 2 ^ (2 * k) := by
    calc
      4 ^ k = (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ (2 * k) := by rw [← pow_mul]
  rw [h4, Nat.log_pow (by decide : 1 < 2) (2 * k)] at hlog
  exact hlog

/-- Concrete Witness 3: **Subspace Indicator** `subspaceIndFn V x = decide (vecZMod x ∈ V)`. -/
noncomputable def subspaceIndFn {n : Nat} (V : LinearSubspace n)
    [DecidablePred fun v : Fin n → ZMod 2 => v ∈ V] (x : Assignment n) : Bool :=
  decide (vecZMod x ∈ V)

/-- **Witness 3 Exact Bounds (`subspaceIndFn_spec`):**
`subspaceIndFn V` has `0/1` Fourier sparsity `2 ^ subspaceCodim V`, `HasPDTDepth ≤ subspaceCodim V`,
and `HasCCCost ≤ 2 * subspaceCodim V`. -/
theorem subspaceIndFn_spec {n : Nat} (V : LinearSubspace n)
    [DecidablePred fun v : Fin n → ZMod 2 => v ∈ V] :
    fourierSparsity ℚ (boolZeroOne ℚ (subspaceIndFn V)) = 2 ^ subspaceCodim V ∧
    HasPDTDepth (subspaceIndFn V) (subspaceCodim V) ∧
    HasCCCost (xorLift (subspaceIndFn V)) (2 * subspaceCodim V) := by
  classical
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  have hcosetRep_zero : cosetRep V (vecZero (subspaceCodim V)) = vecZero n := by
    dsimp only [cosetRep]
    rw [vecZMod_zero, map_zero, ZeroMemClass.coe_zero]
    apply vecZMod_injective
    rw [vecZMod_zmodToVec, vecZMod_zero]
  have hmem_iff : ∀ (c : Assignment (subspaceCodim V)) (u : Assignment (subspaceDim V)),
      vecZMod (vecXor (cosetRep V c) (subspaceEmbed V u)) ∈ V ↔
        c = vecZero (subspaceCodim V) := by
    intro c u
    constructor
    · intro hsum
      rw [vecZMod_xor] at hsum
      have hu : vecZMod (subspaceEmbed V u) ∈ V := vecZMod_subspaceEmbed_mem V u
      have hc_mem : vecZMod (cosetRep V c) ∈ V := by
        have hsub := V.sub_mem hsum hu
        have hneg : -vecZMod (subspaceEmbed V u) = vecZMod (subspaceEmbed V u) := by
          have ha2 : ∀ a : ZMod 2, -a = a := by decide
          funext i; exact ha2 _
        simpa [sub_eq_add_neg, add_assoc] using hsub
      obtain ⟨u', hu'⟩ := (mem_subspace_iff_exists_subspaceEmbed V (cosetRep V c)).mp hc_mem
      have hsplit : (subspaceSplitEquiv V) (vecZero (subspaceDim V), c) =
          (subspaceSplitEquiv V) (u', vecZero (subspaceCodim V)) := by
        dsimp only [subspaceSplitEquiv, Equiv.coe_fn_mk]
        have he0 : subspaceEmbed V (vecZero (subspaceDim V)) = vecZero n := by
          dsimp only [subspaceEmbed]
          rw [vecZMod_zero, map_zero, ZeroMemClass.coe_zero]
          apply vecZMod_injective
          rw [vecZMod_zmodToVec, vecZMod_zero]
        rw [he0, hcosetRep_zero, vecXor_zero_right, vecXor_zero_left]
        exact hu'.symm
      have heq := (subspaceSplitEquiv V).injective hsplit
      exact congrArg Prod.snd heq
    · rintro rfl
      rw [hcosetRep_zero, vecXor_zero_left]
      exact vecZMod_subspaceEmbed_mem V u
  have hcoeff : ∀ S : Assignment n,
      fourierCoeff ℚ (boolZeroOne ℚ (subspaceIndFn V)) S =
        if vecZMod S ∈ orthComp V then (2 ^ subspaceCodim V : ℚ)⁻¹ else 0 := by
    intro S
    dsimp only [fourierCoeff]
    rw [PNP.HHLAffineSubspaceFourierCore.sum_over_affine_cosets V]
    have hsum_coset : ∀ c : Assignment (subspaceCodim V),
        (∑ u : Assignment (subspaceDim V),
          boolZeroOne ℚ (subspaceIndFn V) (vecXor (cosetRep V c) (subspaceEmbed V u)) *
            walshCharF ℚ S (vecXor (cosetRep V c) (subspaceEmbed V u))) =
          if c = vecZero (subspaceCodim V) then
            (if vecZMod S ∈ orthComp V then (2 ^ subspaceDim V : ℚ) else 0) else 0 := by
      intro c
      by_cases hc : c = vecZero (subspaceCodim V)
      · subst hc
        simp only [ite_true]
        have hterm : ∀ u : Assignment (subspaceDim V),
            boolZeroOne ℚ (subspaceIndFn V)
              (vecXor (cosetRep V (vecZero (subspaceCodim V))) (subspaceEmbed V u)) *
              walshCharF ℚ S
                (vecXor (cosetRep V (vecZero (subspaceCodim V))) (subspaceEmbed V u)) =
            walshCharF ℚ S (subspaceEmbed V u) := by
          intro u
          rw [hcosetRep_zero, vecXor_zero_left]
          have hind : boolZeroOne ℚ (subspaceIndFn V) (subspaceEmbed V u) = 1 := by
            dsimp only [boolZeroOne, subspaceIndFn]
            have hm := vecZMod_subspaceEmbed_mem V u
            simp [hm]
          rw [hind, one_mul]
        rw [Finset.sum_congr rfl fun u _ => hterm u]
        exact sum_walshCharF_subspace h2q V S
      · rw [ite_eq_right (fun h => False.elim (hc h))]
        apply Finset.sum_eq_zero
        intro u _
        have hind : boolZeroOne ℚ (subspaceIndFn V) (vecXor (cosetRep V c) (subspaceEmbed V u)) = 0 := by
          dsimp only [boolZeroOne, subspaceIndFn]
          have hnot : vecZMod (vecXor (cosetRep V c) (subspaceEmbed V u)) ∉ V := by
            intro hm; exact hc ((hmem_iff c u).mp hm)
          simp only [decide_eq_false_iff_not.mpr hnot, Bool.false_eq_true, ↓reduceIte]
        rw [hind, zero_mul]
    rw [Finset.sum_congr rfl fun c _ => hsum_coset c]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hS : vecZMod S ∈ orthComp V
    · simp only [hS, ↓reduceIte]
      have hdim := subspaceDim_add_subspaceCodim V
      have h2n : (2 ^ n : ℚ) = 2 ^ subspaceDim V * 2 ^ subspaceCodim V := by
        rw [← pow_add, hdim]
      rw [h2n, mul_inv, mul_comm ((2 ^ subspaceDim V : ℚ)⁻¹), mul_assoc,
        inv_mul_cancel₀ (by positivity), mul_one]
    · simp [hS]
  have hsp : fourierSparsity ℚ (boolZeroOne ℚ (subspaceIndFn V)) = 2 ^ subspaceCodim V := by
    have hsupp : fourierSupport ℚ (boolZeroOne ℚ (subspaceIndFn V)) =
        Finset.univ.filter (fun S : Assignment n => vecZMod S ∈ orthComp V) := by
      ext S
      rw [mem_fourierSupport, hcoeff S]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hS : vecZMod S ∈ orthComp V
      · simp [hS, pow_ne_zero]
      · simp [hS]
    dsimp only [fourierSparsity]
    rw [hsupp]
    let eOrth : { S : Assignment n // vecZMod S ∈ orthComp V } ≃ orthComp V :=
      { toFun := fun S => ⟨vecZMod S.1, S.2⟩
        invFun := fun v => ⟨zmodToVec v.1, by simp [v.2]⟩
        left_inv := fun S => Subtype.ext (zmodToVec_vecZMod S.1)
        right_inv := fun v => Subtype.ext (vecZMod_zmodToVec v.1) }
    have hcard := Fintype.card_congr eOrth
    rw [← Fintype.card_subtype, hcard, card_orthComp V]
  have hpdt : HasPDTDepth (subspaceIndFn V) (subspaceCodim V) := by
    have hlift := pdt_lift_coset_partition (f := subspaceIndFn V) (d := 0) V (fun c => by
      refine ⟨.leaf (decide (c = vecZero (subspaceCodim V))), Nat.le_refl 0, fun u => ?_⟩
      dsimp only [ParityDT.eval, restrictFn, subspaceIndFn]
      by_cases hc : c = vecZero (subspaceCodim V)
      · have hm := (hmem_iff c u).mpr hc
        have hm0 : vecZMod (vecXor (cosetRep V (vecZero (subspaceCodim V))) (subspaceEmbed V u)) ∈ V := by
          rw [← hc]; exact hm
        rw [hc, decide_eq_true rfl]
        cases hdec : decide (vecZMod (vecXor (cosetRep V (vecZero (subspaceCodim V)))
            (subspaceEmbed V u)) ∈ V)
        · exact absurd hm0 (of_decide_eq_false hdec)
        · rfl
      · have hnot : vecZMod (vecXor (cosetRep V c) (subspaceEmbed V u)) ∉ V := by
          intro hm; exact hc ((hmem_iff c u).mp hm)
        rw [decide_eq_false_iff_not.mpr hc]
        cases hdec : decide (vecZMod (vecXor (cosetRep V c) (subspaceEmbed V u)) ∈ V)
        · rfl
        · exact absurd (of_decide_eq_true hdec) hnot)
    simpa using hlift
  exact ⟨hsp, hpdt, hasCCCost_xorLift_le_two_mul_pdt hpdt⟩

/-- Concrete Witness 4: **All-Ones `AND_n`** `andFn n x = decide (∀ i : Fin n, x i = true)`. -/
def andFn (n : Nat) (x : Assignment n) : Bool :=
  decide (∀ i : Fin n, x i = true)

private theorem andFn_eq_true_iff {n : Nat} (x : Assignment n) :
    andFn n x = true ↔ x = vecAllOnes n := by
  dsimp only [andFn, vecAllOnes]
  simp only [decide_eq_true_eq]
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]; rfl

/-- **Witness 4 Constant-`L₁` vs. Linear-`PDT` / Linear-`D^{cc}` Separation (`andFn_spec`):**
`andFn n` has `fourierL1 ℝ (boolZeroOne ℝ (andFn n)) = 1` and `fourierL1 ℝ (boolSign ℝ (andFn n)) < 3`
(constant `L₁`), while `f2Deg (andFn n) = n`, `sparsity₀₁(andFn n) = 2 ^ n`,
`n ≤ PDT(andFn n)`, and `n ≤ D^{cc}(andFn n ∘ ⊕)`. -/
theorem andFn_spec (n : Nat) :
    fourierL1 ℝ (boolZeroOne ℝ (andFn n)) = 1 ∧
    fourierL1 ℝ (boolSign ℝ (andFn n)) < 3 ∧
    f2Deg (andFn n) = n ∧
    fourierSparsity ℚ (boolZeroOne ℚ (andFn n)) = 2 ^ n ∧
    (∀ d : Nat, HasPDTDepth (andFn n) d → n ≤ d) ∧
    (∀ c : Nat, HasCCCost (xorLift (andFn n)) c → n ≤ c) := by
  classical
  have hcoeff : ∀ (F : Type) [Field F] (S : Assignment n),
      fourierCoeff F (boolZeroOne F (andFn n)) S =
        (2 ^ n : F)⁻¹ * walshCharF F S (vecAllOnes n) := by
    intro F _ S
    dsimp only [fourierCoeff]
    congr 1
    have hterm : ∀ x : Assignment n,
        boolZeroOne F (andFn n) x * walshCharF F S x =
          if x = vecAllOnes n then walshCharF F S (vecAllOnes n) else 0 := by
      intro x
      by_cases hx : x = vecAllOnes n
      · subst hx
        have h1 : andFn n (vecAllOnes n) = true := (andFn_eq_true_iff _).mpr rfl
        simp [boolZeroOne, h1]
      · have h0 : andFn n x = false := by
          cases hfx : andFn n x
          · rfl
          · exact False.elim (hx ((andFn_eq_true_iff x).mp hfx))
        simp [boolZeroOne, h0, hx]
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    simp
  have hsp : fourierSparsity ℚ (boolZeroOne ℚ (andFn n)) = 2 ^ n := by
    have hsupp : fourierSupport ℚ (boolZeroOne ℚ (andFn n)) = Finset.univ := by
      ext S
      simp only [mem_fourierSupport, Finset.mem_univ, iff_true]
      rw [hcoeff ℚ S]
      have hw : walshCharF ℚ S (vecAllOnes n) ≠ 0 := by
        dsimp only [walshCharF]; cases f2Dot S (vecAllOnes n) <;> norm_num [walshSignF]
      exact mul_ne_zero (inv_ne_zero (by positivity)) hw
    dsimp only [fourierSparsity]
    rw [hsupp, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment]
  have hL1_zeroOne : fourierL1 ℝ (boolZeroOne ℝ (andFn n)) = 1 := by
    dsimp only [fourierL1]
    have hterm : ∀ S : Assignment n,
        |fourierCoeff ℝ (boolZeroOne ℝ (andFn n)) S| = (2 ^ n : ℝ)⁻¹ := by
      intro S
      rw [hcoeff ℝ S, abs_mul]
      have hw : |walshCharF ℝ S (vecAllOnes n)| = 1 := by
        dsimp only [walshCharF]; cases f2Dot S (vecAllOnes n) <;> simp [walshSignF]
      rw [hw, mul_one, abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_const, Finset.card_univ,
      PNP.XORCommFourierSparsityCore.card_assignment, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hL1_sign : fourierL1 ℝ (boolSign ℝ (andFn n)) < 3 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have hrel : boolSign ℝ (andFn n) = fun x => 1 - 2 * boolZeroOne ℝ (andFn n) x := by
      funext x
      dsimp only [boolSign, boolZeroOne]
      cases andFn n x <;> norm_num [walshSignF]
    have hterm : ∀ S : Assignment n,
        |fourierCoeff ℝ (boolSign ℝ (andFn n)) S| =
          |(if S = vecZero n then (1 : ℝ) else 0) -
            2 * fourierCoeff ℝ (boolZeroOne ℝ (andFn n)) S| := by
      intro S
      rw [hrel, fourierCoeff_sub, fourierCoeff_const h2, fourierCoeff_smul]
    have hzero_lt : |fourierCoeff ℝ (boolSign ℝ (andFn n)) (vecZero n)| <
        1 + 2 * |fourierCoeff ℝ (boolZeroOne ℝ (andFn n)) (vecZero n)| := by
      rw [hterm (vecZero n)]
      simp only [ite_true]
      have hc0 : fourierCoeff ℝ (boolZeroOne ℝ (andFn n)) (vecZero n) = (2 ^ n : ℝ)⁻¹ := by
        rw [hcoeff ℝ (vecZero n), walshCharF_zero_left, mul_one]
      have hpos : (0 : ℝ) < (2 ^ n : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      rw [hc0, abs_of_nonneg hpos.le]
      by_cases hle : 0 ≤ 1 - 2 * (2 ^ n : ℝ)⁻¹
      · rw [abs_of_nonneg hle]; linarith
      · push Not at hle; rw [abs_of_neg hle]; linarith
    have hne_le : ∀ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ (boolSign ℝ (andFn n)) S| ≤
          2 * |fourierCoeff ℝ (boolZeroOne ℝ (andFn n)) S| := by
      intro S hS
      rw [hterm S, ite_eq_right (fun h => False.elim ((Finset.mem_erase.mp hS).1 h))]
      rw [zero_sub, abs_neg, abs_mul]
      norm_num
    dsimp only [fourierL1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))]
    have hsum_er : ∑ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ (boolSign ℝ (andFn n)) S| ≤
        ∑ S ∈ Finset.univ.erase (vecZero n),
          2 * |fourierCoeff ℝ (boolZeroOne ℝ (andFn n)) S| :=
      Finset.sum_le_sum hne_le
    have hsum_01 : ∑ S : Assignment n, 2 * |fourierCoeff ℝ (boolZeroOne ℝ (andFn n)) S| = 2 := by
      rw [← Finset.mul_sum]
      change 2 * fourierL1 ℝ (boolZeroOne ℝ (andFn n)) = 2
      rw [hL1_zeroOne, mul_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hsum_01
    linarith
  have hf2deg : f2Deg (andFn n) = n := by
    apply le_antisymm
    · dsimp only [f2Deg]
      rw [Finset.sup_le_iff]
      intro S _
      dsimp only [hammingWeight]
      exact (Finset.card_filter_le Finset.univ _).trans (by simp)
    · have hcoeff1 : anfCoeff (andFn n) (vecAllOnes n) = 1 := by
        dsimp only [anfCoeff]
        have hterm : ∀ x : Assignment n,
            (if bitSubset x (vecAllOnes n) then (if andFn n x then (1 : ZMod 2) else 0) else 0) =
              if x = vecAllOnes n then 1 else 0 := by
          intro x
          have hsub : bitSubset x (vecAllOnes n) = true := by
            rw [bitSubset_eq_true]; intro i _; rfl
          by_cases hx : x = vecAllOnes n
          · subst hx; simp [hsub, (andFn_eq_true_iff _).mpr rfl]
          · have h0 : andFn n x = false := by
              cases hfx : andFn n x
              · rfl
              · exact False.elim (hx ((andFn_eq_true_iff x).mp hfx))
            simp [hsub, h0, hx]
        rw [Finset.sum_congr rfl fun x _ => hterm x]
        simp
      have hmem : vecAllOnes n ∈ anfSupport (andFn n) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hcoeff1]; decide
      have hhw : hammingWeight (vecAllOnes n) = n := by
        dsimp only [hammingWeight, vecAllOnes]
        simp
      calc
        n = hammingWeight (vecAllOnes n) := hhw.symm
        _ ≤ f2Deg (andFn n) := Finset.le_sup (f := hammingWeight) hmem
  exact ⟨hL1_zeroOne, hL1_sign, hf2deg, hsp,
    fun d hp => hf2deg ▸ f2Deg_le_pdt hp,
    fun c hcc => hf2deg ▸ f2Deg_le_ccCost hcc⟩

private def binDecode : ∀ {k : Nat}, Assignment k → Nat
  | 0, _ => 0
  | k + 1, x =>
      binDecode (fun i : Fin k => x i.castSucc) + (if x (Fin.last k) then 2 ^ k else 0)

private theorem binDecode_lt : ∀ {k : Nat} (x : Assignment k), binDecode x < 2 ^ k
  | 0, _ => by simp [binDecode]
  | k + 1, x => by
      have ih := binDecode_lt (fun i : Fin k => x i.castSucc)
      dsimp only [binDecode]
      rw [pow_succ, Nat.mul_two]
      cases x (Fin.last k) <;> simp <;> omega

private theorem binDecode_allOnes : ∀ k : Nat, binDecode (vecAllOnes k) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      have ih := binDecode_allOnes k
      have h1 : (fun i : Fin k => vecAllOnes (k + 1) i.castSucc) = vecAllOnes k := rfl
      dsimp only [binDecode]
      rw [h1, ih]
      have hv : vecAllOnes (k + 1) (Fin.last k) = true := rfl
      simp only [hv, ite_true]
      rw [pow_succ, Nat.mul_two]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

private theorem binDecode_eq_allOnes :
    ∀ {k : Nat} {x : Assignment k}, binDecode x = 2 ^ k - 1 → x = vecAllOnes k
  | 0, x, _ => by funext i; exact Fin.elim0 i
  | k + 1, x, h => by
      have hx_last : x (Fin.last k) = true := by
        cases hxl : x (Fin.last k)
        · exfalso
          have hlt := binDecode_lt (fun i : Fin k => x i.castSucc)
          dsimp only [binDecode] at h
          rw [hxl] at h
          simp at h
          rw [pow_succ, Nat.mul_two] at h
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        · rfl
      have hhead : binDecode (fun i : Fin k => x i.castSucc) = 2 ^ k - 1 := by
        dsimp only [binDecode] at h
        rw [hx_last] at h
        simp only [ite_true] at h
        rw [pow_succ, Nat.mul_two] at h
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have ih := binDecode_eq_allOnes hhead
      funext i
      refine Fin.lastCases hx_last (fun j => ?_) i
      exact congrFun ih j

/-- Concrete Witness 5: **Addressing Function** `Addr_k(x, y) = y[bin(x)]` on
`Assignment (k + 2 ^ k)`. -/
def addressingFn (k : Nat) (z : Assignment (k + 2 ^ k)) : Bool :=
  let idx := binDecode (fun i : Fin k => z (Fin.castAdd (2 ^ k) i))
  if h : idx < 2 ^ k then z (Fin.natAdd k ⟨idx, h⟩) else false

private def addressingDT (k : Nat) :
    (m : Nat) → m ≤ k → Assignment k → QueryDT (k + 2 ^ k) Bool
  | 0, _, acc =>
      let idx := binDecode acc
      if h : idx < 2 ^ k then .branch (Fin.natAdd k ⟨idx, h⟩) .leaf else .leaf false
  | m + 1, hm, acc =>
      let i₀ : Fin k := ⟨m, hm⟩
      .branch (Fin.castAdd (2 ^ k) i₀) fun b =>
        addressingDT k m (Nat.le_of_lt hm) (fun i => if i = i₀ then b else acc i)

private theorem addressingDT_depth (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : Assignment k),
      dtDepth (addressingDT k m hm acc) ≤ m + 1
  | 0, _, acc => by
      dsimp only [addressingDT]
      split_ifs <;> simp [dtDepth]
  | m + 1, hm, acc => by
      dsimp only [addressingDT, dtDepth]
      have hF := addressingDT_depth k m (Nat.le_of_lt hm)
        (fun i => if i = ⟨m, hm⟩ then false else acc i)
      have hT := addressingDT_depth k m (Nat.le_of_lt hm)
        (fun i => if i = ⟨m, hm⟩ then true else acc i)
      omega

private theorem addressingDT_eval (k : Nat) (z : Assignment (k + 2 ^ k)) :
    ∀ (m : Nat) (hm : m ≤ k) (acc : Assignment k),
      (∀ i : Fin k, m ≤ i.val → acc i = z (Fin.castAdd (2 ^ k) i)) →
      (addressingDT k m hm acc).eval z = addressingFn k z
  | 0, _, acc, hag => by
      have heq : acc = fun i : Fin k => z (Fin.castAdd (2 ^ k) i) :=
        funext fun i => hag i (Nat.zero_le i.val)
      subst heq
      dsimp only [addressingDT, addressingFn]
      have hlt := binDecode_lt (fun i : Fin k => z (Fin.castAdd (2 ^ k) i))
      simp only [hlt, ↓reduceDIte]
      rfl
  | m + 1, hm, acc, hag => by
      dsimp only [addressingDT, PNP.QueryTFNP.QueryDT.eval]
      apply addressingDT_eval k z m (Nat.le_of_lt hm) _
      intro i hi
      by_cases hij : i = ⟨m, hm⟩
      · subst hij; simp
      · have him : m + 1 ≤ i.val := by
          have hne : i.val ≠ m := fun h => hij (Fin.ext h)
          omega
        simp only [hij, ↓reduceIte]
        exact hag i him

/-- **Witness 5 Tight `DT = PDT = deg_{𝔽₂}` Separation (`addressingFn_spec`):**
`addressingFn k` satisfies `HasDTDepth ≤ k + 1`, `HasPDTDepth ≤ k + 1`,
`HasCCCost (xorLift (addressingFn k)) (2 * (k + 1))`, exact `f2Deg (addressingFn k) = k + 1`,
and tight lower bounds `k + 1 ≤ PDT(Addr_k)` and `k + 1 ≤ D^{cc}(Addr_k ∘ ⊕)`. -/
theorem addressingFn_spec (k : Nat) :
    HasDTDepth (addressingFn k) (k + 1) ∧
    HasPDTDepth (addressingFn k) (k + 1) ∧
    HasCCCost (xorLift (addressingFn k)) (2 * (k + 1)) ∧
    f2Deg (addressingFn k) = k + 1 ∧
    (∀ d : Nat, HasPDTDepth (addressingFn k) d → k + 1 ≤ d) ∧
    (∀ c : Nat, HasCCCost (xorLift (addressingFn k)) c → k + 1 ≤ c) := by
  have hdt : HasDTDepth (addressingFn k) (k + 1) := by
    refine ⟨addressingDT k k (le_refl k) (fun _ => false),
      addressingDT_depth k k (le_refl k) _, fun z => ?_⟩
    exact addressingDT_eval k z k (le_refl k) _ fun i hi => by have := i.isLt; omega
  have hpdt : HasPDTDepth (addressingFn k) (k + 1) := hasDTDepth_implies_hasPDTDepth hdt
  have hcc : HasCCCost (xorLift (addressingFn k)) (2 * (k + 1)) :=
    hasCCCost_xorLift_le_two_mul_pdt hpdt
  have hdeg_ge : k + 1 ≤ f2Deg (addressingFn k) := by
    have hpow : 0 < 2 ^ k := Nat.one_le_two_pow
    let S₀ : Assignment (k + 2 ^ k) :=
      fun p => if p.val < k then true else decide (p.val = k + (2 ^ k - 1))
    have hcoeff : anfCoeff (addressingFn k) S₀ = 1 := by
      dsimp only [anfCoeff]
      have hterm : ∀ z : Assignment (k + 2 ^ k),
          (if bitSubset z S₀ then (if addressingFn k z then (1 : ZMod 2) else 0) else 0) =
            if z = S₀ then 1 else 0 := by
        intro z
        by_cases hz : z = S₀
        · subst hz
          have hsub : bitSubset S₀ S₀ = true := (bitSubset_eq_true S₀ S₀).mpr fun _ h => h
          have hhead : (fun i : Fin k => S₀ (Fin.castAdd (2 ^ k) i)) = vecAllOnes k := by
            funext i
            have hi : (Fin.castAdd (2 ^ k) i).val < k := i.isLt
            simp [S₀, vecAllOnes, hi]
          have hlt1 : binDecode (vecAllOnes k) < 2 ^ k := binDecode_lt _
          have had : addressingFn k S₀ = true := by
            dsimp only [addressingFn]
            rw [hhead]
            simp only [hlt1, ↓reduceDIte]
            have hval : (Fin.natAdd k ⟨binDecode (vecAllOnes k), hlt1⟩).val = k + (2 ^ k - 1) := by
              simp [Fin.natAdd, binDecode_allOnes]
            have hnk : ¬ k + (2 ^ k - 1) < k := by omega
            simp only [S₀, hval, hnk, ↓reduceIte, decide_true]
          simp [hsub, had]
        · rw [ite_eq_right (fun h => False.elim (hz h))]
          by_cases hsub : bitSubset z S₀ = true
          · have had0 : addressingFn k z = false := by
              dsimp only [addressingFn]
              by_cases hlt : binDecode (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)) < 2 ^ k
              · simp only [hlt, ↓reduceDIte]
                by_contra ht
                have hzt : z (Fin.natAdd k ⟨binDecode
                    (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)), hlt⟩) = true := by
                  cases hzv : z (Fin.natAdd k ⟨binDecode
                      (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)), hlt⟩)
                  · exact absurd hzv (by simpa using ht)
                  · rfl
                have hs_t := (bitSubset_eq_true z S₀).mp hsub _ hzt
                have hval : (Fin.natAdd k ⟨binDecode
                    (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)), hlt⟩).val =
                    k + binDecode (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)) := rfl
                have hnk : ¬ k + binDecode (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)) < k := by
                  omega
                have hdec_eq : k + binDecode (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)) =
                    k + (2 ^ k - 1) := by
                  dsimp only [S₀] at hs_t
                  rw [hval] at hs_t
                  simp only [hnk, ↓reduceIte, decide_eq_true_eq] at hs_t
                  exact hs_t
                have hdec : binDecode (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)) = 2 ^ k - 1 := by
                  omega
                have hhead := binDecode_eq_allOnes hdec
                apply hz
                funext p
                by_cases hp : p.val < k
                · have hp_cast : p = Fin.castAdd (2 ^ k) ⟨p.val, hp⟩ := Fin.ext rfl
                  have hi := congrFun hhead ⟨p.val, hp⟩
                  dsimp only [vecAllOnes] at hi
                  have hz_eq : z p = z (Fin.castAdd (2 ^ k) ⟨p.val, hp⟩) := congrArg z hp_cast
                  rw [hz_eq, hi]
                  simp [S₀, hp]
                · have hpk : ¬ p.val < k := hp
                  by_cases hpeq : p.val = k + (2 ^ k - 1)
                  · have hp_nat : p = Fin.natAdd k ⟨binDecode
                        (fun i : Fin k => z (Fin.castAdd (2 ^ k) i)), hlt⟩ := by
                      apply Fin.ext; dsimp [Fin.natAdd]; rw [hdec]; exact hpeq
                    have hS_nat : S₀ p = true := by simp [S₀, hpk, hpeq]
                    rw [hS_nat, hp_nat, hzt]
                  · have hS0f : S₀ p = false := by simp [S₀, hpk, hpeq]
                    have hzf : z p = false := by
                      cases hzv : z p
                      · rfl
                      · exfalso; have := (bitSubset_eq_true z S₀).mp hsub p hzv
                        rw [hS0f] at this; exact Bool.noConfusion this
                    rw [hzf, hS0f]
              · simp only [hlt, ↓reduceDIte]
            simp [hsub, had0]
          · simp [hsub]
      rw [Finset.sum_congr rfl fun z _ => hterm z]
      simp
    have hmem : S₀ ∈ anfSupport (addressingFn k) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hcoeff]; decide
    have hhw : hammingWeight S₀ = k + 1 := by
      dsimp only [hammingWeight]
      let jLast : Fin (2 ^ k) := ⟨2 ^ k - 1, by omega⟩
      let eOnes : { p : Fin (k + 2 ^ k) // S₀ p = true } ≃ Unit ⊕ Fin k :=
        { toFun := fun p => if hp : p.1.val < k then Sum.inr ⟨p.1.val, hp⟩ else Sum.inl ()
          invFun := fun s => match s with
            | Sum.inl () => ⟨Fin.natAdd k jLast, by
                have hnk : ¬ (Fin.natAdd k jLast).val < k := by dsimp [Fin.natAdd]; omega
                simp [S₀, hnk, Fin.val_natAdd, jLast]⟩
            | Sum.inr i => ⟨Fin.castAdd (2 ^ k) i, by
                have hi : (Fin.castAdd (2 ^ k) i).val < k := i.isLt
                simp [S₀, hi]⟩
          left_inv := fun p => by
            rcases p with ⟨p, hp⟩
            refine Subtype.ext ?_
            by_cases hpk : p.val < k
            · simp only [hpk, ↓reduceDIte]; rfl
            · simp only [hpk, ↓reduceDIte]
              have hpeq : p.val = k + (2 ^ k - 1) := by
                simpa [S₀, hpk] using hp
              exact Fin.ext (by dsimp [Fin.natAdd, jLast]; exact hpeq.symm)
          right_inv := fun s => by
            rcases s with ⟨⟩ | i
            · have hnk : ¬ (Fin.natAdd k jLast).val < k := by dsimp [Fin.natAdd]; omega
              simp [hnk]
            · have hi : (Fin.castAdd (2 ^ k) i).val < k := i.isLt
              simp [hi] }
      have hc := Fintype.card_congr eOnes
      rw [← Fintype.card_subtype, hc, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
      omega
    calc
      k + 1 = hammingWeight S₀ := hhw.symm
      _ ≤ f2Deg (addressingFn k) := Finset.le_sup (f := hammingWeight) hmem
  have hf2deg : f2Deg (addressingFn k) = k + 1 :=
    le_antisymm (f2Deg_le_pdt hpdt) hdeg_ge
  exact ⟨hdt, hpdt, hcc, hf2deg,
    fun d hp => hf2deg ▸ f2Deg_le_pdt hp,
    fun c hccc => hf2deg ▸ f2Deg_le_ccCost hccc⟩

end PNP.HHLXORProtocolToPDTReduction

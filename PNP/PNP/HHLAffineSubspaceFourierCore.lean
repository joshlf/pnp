/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.XORCommFourierSparsityCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log

/-!
# Affine Subspace Fourier Analysis, Sparsity Halving, Chang's Lemma, & Bogolyubov

This module develops the affine-subspace harmonic analysis and additive-combinatorial core used
in Hatami, Hosseini, and Lovett (*FOCS 2016*, pp. 282–288; *SIAM J. Comput.* 47(1):208–217,
2018, `doi:10.1137/17m1136869`) *Structure of Protocols for XOR Functions*:

1. **Linear Subspaces of `𝔽₂^n`, Orthogonal Complements, & Coset Coordinates:**
   - Defines `LinearSubspace n`, `subspaceDim`, `subspaceCodim`, and orthogonal complement
     `orthComp V`.
   - Proves exact dimension duality `subspaceDim V + subspaceDim (orthComp V) = n`,
     `orthComp (orthComp V) = V`, and exact finite cardinalities `2 ^ dim V` and `2 ^ codim V`.
   - Constructs `subspaceEmbed V : Assignment (dim V) → Assignment n`, surjective linear
     adjoint projection `adjointProj V : Assignment n → Assignment (dim V)` with kernel
     `orthComp V`, and the exact affine-coset product equivalence `subspaceSplitEquiv V`.
2. **Affine Subspace Restriction, Fourier Monotonicity, Sparsity Halving, & `𝔽₂`-Degree:**
   - Proves the exact quotient-coset Fourier restriction formula (`fourierCoeff_restrictFn`):
     `f|_{V+a}̂(T) = ∑_{S : π_{V^*}(S) = T} (-1)^{⟨S, a⟩} f̂(S)`.
   - Proves monotonicity of Fourier `L₁`, `L∞`, and sparsity (`fourierSparsity_restrictFn_le`)
     under arbitrary affine restrictions, together with the rational-to-real bridge.
   - Proves the **Sparsity Halving Theorem** (`sparsity_halving_of_const_coset`): whenever
     `sparsity_±(f) > 1` and `f` is constant on one affine coset `a₀ + V`, every affine coset
     `a₁ + V` has `2 * sparsity_±(f|_{a₁ + V}) ≤ sparsity_±(f)`.
   - Formalizes `𝔽₂`-degree `f2Deg` via Algebraic Normal Form Möbius inversion (`anfCoeff`,
     `anf_inversion`), proving `2 ^ f2Deg f ≤ fourierSparsity ℚ (boolZeroOne ℚ f)` when `f` is
     not identically `false`, and unconditionally `f2Deg f ≤ Nat.log 2 (sparsity₀₁ f) ≤ D^{cc}(f ∘ ⊕)`.
3. **Monochromatic Rectangle Spectral Formula, Pigeonhole, Chang's Lemma, & Bogolyubov:**
   - Proves the exact rectangle-XOR Fourier identity (`rect_xor_fourier_identity`), largest and
     minority-color rectangle bounds, and heavy Fourier coefficient extraction
     (`heavy_fourier_of_minority_rect`).
   - Proves the Pigeonhole monochromatic coset containment lemma (`const_coset_of_mono_dense_fibers`).
   - Proves **Chang's Lemma** (`changs_lemma_indep`, `changs_lemma`) cleanly via exponential moment
     cancellation on `𝔽₂^n`: `dim(span {S | |1_Â(S)| ≥ η α}) · η^2 ≤ 2 ln(1/α)`.
   - Proves unconditional **Bogolyubov `2A + 2A`** subspace containment both via `L₂` Parseval
     (`bogolyubov_subspace_2A2A`: `codim · α^2 ≤ 1 - α`) and via Chang's Lemma
     (`bogolyubov_subspace_chang`: `codim · α ≤ 2 ln(1 / α)`).

## References

- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2016 / 2018), *Structure of protocols for XOR
  functions*, *FOCS 2016*, pp. 282–288, `doi:10.1109/focs.2016.38`; *SIAM J. Comput.*
  47(1):208–217 (2018), `doi:10.1137/17m1136869`.
- Mei-Chu Chang (2002), *A polynomial bound in Freiman's theorem*, *Duke Math. J.* 113(3):399–419.
- Nikolay N. Bogolyubov (1939), *Sur quelques propriétés arithmétiques des presque-périodes*,
  *Ann. Chaire Phys. Math. Kiev* 4:185–205.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HHLAffineSubspaceFourierCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
  (HasCCCost MonoRect MonoRectPartition rectPartition_le_two_pow_ccCost)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right
    vecXor_cancel_right vecXor_cancel_left vecXor_eq_zero_iff sum_xor_shift
    f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left f2Dot_xor_right
    walshSignF walshSignF_xor walshSignF_mul_self walshCharF walshCharF_comm
    walshCharF_zero_left walshCharF_zero_right walshCharF_mul_left walshCharF_mul_right
    walshCharF_mul_self card_assignment sum_walshCharF sum_walshCharF_mul
    fourierCoeff fourierCoeff_add fourierCoeff_neg fourierCoeff_smul fourierCoeff_sub
    fourierCoeff_const fourier_inversion plancherel_identity parseval_identity
    boolZeroOne boolSign boolZeroOne_eq_sub_boolSign boolSign_sq boolZeroOne_sq
    parseval_boolSign parseval_boolZeroOne conv fourierCoeff_conv
    fourierSupport fourierSparsity mem_fourierSupport xorLift log2_fourierSparsity_le_ccCost)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

@[simp] private theorem zmodToVec_vecZMod {n : Nat} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).left_inv u

@[simp] private theorem zmodToVec_zero (n : Nat) :
    zmodToVec (0 : Fin n → ZMod 2) = vecZero n := by
  apply vecZMod_injective
  simp [vecZMod_zero]

/-! ## Section 1: `𝔽₂^n` Linear Subspaces, Orthogonal Complements, & Coset Coordinates -/

/-- Linear subspace of `𝔽₂^n = (Fin n → ZMod 2)`. -/
abbrev LinearSubspace (n : Nat) : Type :=
  Submodule (ZMod 2) (Fin n → ZMod 2)

/-- Dimension of a linear subspace `V ⊆ 𝔽₂^n`. -/
noncomputable abbrev subspaceDim {n : Nat} (V : LinearSubspace n) : Nat :=
  Module.finrank (ZMod 2) V

/-- Codimension of a linear subspace `V ⊆ 𝔽₂^n`. -/
noncomputable abbrev subspaceCodim {n : Nat} (V : LinearSubspace n) : Nat :=
  Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V)

/-- Exact rank-nullity sum `dim V + codim V = n` for every `V : LinearSubspace n`. -/
theorem subspaceDim_add_subspaceCodim {n : Nat} (V : LinearSubspace n) :
    subspaceDim V + subspaceCodim V = n := by
  dsimp only [subspaceDim, subspaceCodim]
  rw [add_comm, Submodule.finrank_quotient_add_finrank V]
  simp

/-- Orthogonal complement `V^⊥ = { w ∈ 𝔽₂^n | ∀ v ∈ V, ⟨w, v⟩ = 0 }` of `V : LinearSubspace n`. -/
def orthComp {n : Nat} (V : LinearSubspace n) : LinearSubspace n where
  carrier := { w | ∀ v ∈ V, dotProduct w v = 0 }
  zero_mem' v _ := by simp
  add_mem' hw₁ hw₂ v hv := by
    rw [add_dotProduct, hw₁ v hv, hw₂ v hv, add_zero]
  smul_mem' c w hw v hv := by
    rw [smul_dotProduct, hw v hv, smul_zero]

/-- Membership characterization for `orthComp V`. -/
@[simp] theorem mem_orthComp {n : Nat} (V : LinearSubspace n) (w : Fin n → ZMod 2) :
    w ∈ orthComp V ↔ ∀ v ∈ V, dotProduct w v = 0 :=
  Iff.rfl

private theorem dotProduct_single_right {m : Nat} (w : Fin m → ZMod 2) (i : Fin m) :
    dotProduct w (Pi.single i (1 : ZMod 2)) = w i := by
  dsimp only [dotProduct]
  have hs : ∀ j : Fin m, w j * (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) j =
      if j = i then w i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  rw [Finset.sum_congr rfl fun j _ => hs j, Finset.sum_ite_eq']
  simp

private theorem vec_eq_sum_smul_single {m : Nat} (v : Fin m → ZMod 2) :
    v = ∑ i : Fin m, v i • Pi.single i (1 : ZMod 2) := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hs : ∀ i : Fin m, v i * (if j = i then (1 : ZMod 2) else 0) =
      if i = j then v j else 0 := by
    intro i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  rw [Finset.sum_congr rfl fun i _ => hs i, Finset.sum_ite_eq']
  simp

/-- Self-duality isomorphism `(Fin m → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2)`
via the mod-2 dot product. -/
def dotDualEquiv (m : Nat) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun w :=
    { toFun := fun v => dotProduct w v
      map_add' := fun v₁ v₂ => dotProduct_add w v₁ v₂
      map_smul' := fun c v => dotProduct_smul c w v }
  invFun φ i := φ (Pi.single i (1 : ZMod 2))
  left_inv w := by
    ext i
    exact dotProduct_single_right w i
  right_inv φ := by
    apply LinearMap.ext
    intro v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [vec_eq_sum_smul_single v]
    rw [map_sum]
    dsimp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  map_add' w₁ w₂ := by
    apply LinearMap.ext; intro v; exact add_dotProduct w₁ w₂ v
  map_smul' c w := by
    apply LinearMap.ext; intro v; exact smul_dotProduct c w v

private def evalOnSubspace {n : Nat} (V : LinearSubspace n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) where
  toFun w :=
    { toFun := fun v => dotProduct w v.1
      map_add' := fun v₁ v₂ => dotProduct_add w v₁.1 v₂.1
      map_smul' := fun c v => dotProduct_smul c w v.1 }
  map_add' w₁ w₂ := by apply LinearMap.ext; intro v; exact add_dotProduct w₁ w₂ v.1
  map_smul' c w := by apply LinearMap.ext; intro v; exact smul_dotProduct c w v.1

private theorem ker_evalOnSubspace {n : Nat} (V : LinearSubspace n) :
    LinearMap.ker (evalOnSubspace V) = orthComp V := by
  ext w
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, evalOnSubspace, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.zero_apply, Subtype.forall, mem_orthComp]

private theorem evalOnSubspace_surjective {n : Nat} (V : LinearSubspace n) :
    Function.Surjective (evalOnSubspace V) := by
  intro φ
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let proj : (Fin n → ZMod 2) →ₗ[ZMod 2] V := V.projectionOnto W hVW
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp proj
  let w : Fin n → ZMod 2 := (dotDualEquiv n).symm ψ
  refine ⟨w, ?_⟩
  apply LinearMap.ext
  rintro ⟨v, hv⟩
  have heq : (dotDualEquiv n) w v = ψ v := by
    dsimp only [w]
    rw [(dotDualEquiv n).apply_symm_apply ψ]
  dsimp only [evalOnSubspace, LinearMap.coe_mk, AddHom.coe_mk]
  change (dotDualEquiv n) w v = φ ⟨v, hv⟩
  rw [heq]
  dsimp only [ψ, LinearMap.comp_apply, proj]
  congr 1
  exact Submodule.projectionOnto_apply_left hVW ⟨v, hv⟩

/-- Canonical linear equivalence `(Fin (subspaceDim V) → ZMod 2) ≃ₗ[ZMod 2] V`. -/
noncomputable def subspaceLinearEquiv {n : Nat} (V : LinearSubspace n) :
    (Fin (subspaceDim V) → ZMod 2) ≃ₗ[ZMod 2] V :=
  LinearEquiv.ofFinrankEq (Fin (subspaceDim V) → ZMod 2) V (by simp [subspaceDim])

/-- Exact orthogonal complement dimension `dim (V^⊥) = codim V`. -/
theorem subspaceDim_orthComp {n : Nat} (V : LinearSubspace n) :
    subspaceDim (orthComp V) = subspaceCodim V := by
  let qEquiv : ((Fin n → ZMod 2) ⧸ orthComp V) ≃ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    Submodule.quotEquivOfEq (orthComp V) (LinearMap.ker (evalOnSubspace V))
        (ker_evalOnSubspace V).symm ≪≫ₗ
      (evalOnSubspace V).quotKerEquivOfSurjective (evalOnSubspace_surjective V)
  let dualVEquiv : (V →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin (subspaceDim V) → ZMod 2) :=
    { toFun := fun φ =>
        (dotDualEquiv (subspaceDim V)).symm (φ.comp (subspaceLinearEquiv V).toLinearMap)
      invFun := fun w =>
        (dotDualEquiv (subspaceDim V) w).comp (subspaceLinearEquiv V).symm.toLinearMap
      left_inv := fun φ => by
        apply LinearMap.ext; intro v
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [(dotDualEquiv (subspaceDim V)).apply_symm_apply]
        simp
      right_inv := fun w => by
        ext i
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hcomp : ((dotDualEquiv (subspaceDim V) w).comp
            (subspaceLinearEquiv V).symm.toLinearMap).comp (subspaceLinearEquiv V).toLinearMap =
            dotDualEquiv (subspaceDim V) w := by
          apply LinearMap.ext; intro u; simp
        rw [hcomp, (dotDualEquiv (subspaceDim V)).symm_apply_apply]
      map_add' := fun φ₁ φ₂ => by
        ext i
        dsimp only [dotDualEquiv, LinearEquiv.coe_symm_mk, LinearMap.comp_apply,
          LinearMap.add_apply]
        rfl
      map_smul' := fun c φ => by
        ext i
        dsimp only [dotDualEquiv, LinearEquiv.coe_symm_mk, LinearMap.comp_apply,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rfl }
  have hfin : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ orthComp V) = subspaceDim V := by
    rw [(qEquiv.trans dualVEquiv).finrank_eq]
    simp
  have hsum := Submodule.finrank_quotient_add_finrank (orthComp V)
  rw [hfin] at hsum
  simp only [Module.finrank_fin_fun] at hsum
  have hbase := subspaceDim_add_subspaceCodim V
  dsimp only [subspaceDim] at hsum hbase ⊢
  omega

/-- Exact orthogonal dimension sum `dim V + dim (V^⊥) = n`. -/
theorem subspaceDim_add_orthComp {n : Nat} (V : LinearSubspace n) :
    subspaceDim V + subspaceDim (orthComp V) = n := by
  rw [subspaceDim_orthComp V, subspaceDim_add_subspaceCodim V]

/-- Double orthogonal complement equals the original subspace: `(V^⊥)^⊥ = V`. -/
@[simp] theorem orthComp_orthComp {n : Nat} (V : LinearSubspace n) :
    orthComp (orthComp V) = V := by
  have hle : V ≤ orthComp (orthComp V) := by
    intro v hv w hw
    rw [dotProduct_comm]
    exact hw v hv
  have hdim : subspaceDim V = subspaceDim (orthComp (orthComp V)) := by
    have h1 := subspaceDim_add_orthComp V
    have h2 := subspaceDim_add_orthComp (orthComp V)
    dsimp only [subspaceDim] at h1 h2 ⊢
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- Exact cardinality of a linear subspace `V ⊆ 𝔽₂^n`: `|V| = 2 ^ dim V`. -/
theorem card_linearSubspace {n : Nat} (V : LinearSubspace n) [Fintype V] :
    Fintype.card V = 2 ^ subspaceDim V := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card 2]

/-- Exact cardinality of the orthogonal complement `V^⊥`: `|V^⊥| = 2 ^ codim V`. -/
theorem card_orthComp {n : Nat} (V : LinearSubspace n) [Fintype (orthComp V)] :
    Fintype.card (orthComp V) = 2 ^ subspaceCodim V := by
  rw [card_linearSubspace (orthComp V), subspaceDim_orthComp V]

/-- Linear embedding `Assignment (dim V) → Assignment n` parameterizing `V`. -/
noncomputable def subspaceEmbed {n : Nat} (V : LinearSubspace n)
    (u : Assignment (subspaceDim V)) : Assignment n :=
  zmodToVec (subspaceLinearEquiv V (vecZMod u)).1

/-- `vecZMod (subspaceEmbed V u) ∈ V` for all `u`. -/
theorem vecZMod_subspaceEmbed_mem {n : Nat} (V : LinearSubspace n)
    (u : Assignment (subspaceDim V)) : vecZMod (subspaceEmbed V u) ∈ V := by
  dsimp only [subspaceEmbed]
  rw [vecZMod_zmodToVec]
  exact (subspaceLinearEquiv V (vecZMod u)).2

/-- `subspaceEmbed V` maps zero to zero. -/
@[simp] theorem subspaceEmbed_zero {n : Nat} (V : LinearSubspace n) :
    subspaceEmbed V (vecZero (subspaceDim V)) = vecZero n := by
  apply vecZMod_injective
  dsimp only [subspaceEmbed]
  rw [vecZMod_zmodToVec, vecZMod_zero, map_zero, ZeroMemClass.coe_zero, vecZMod_zero]

/-- `subspaceEmbed V` is `vecXor`-linear. -/
theorem subspaceEmbed_xor {n : Nat} (V : LinearSubspace n) (u₁ u₂ : Assignment (subspaceDim V)) :
    subspaceEmbed V (vecXor u₁ u₂) = vecXor (subspaceEmbed V u₁) (subspaceEmbed V u₂) := by
  apply vecZMod_injective
  simp [subspaceEmbed, vecZMod_xor, map_add]

/-- `subspaceEmbed V` is injective. -/
theorem subspaceEmbed_injective {n : Nat} (V : LinearSubspace n) :
    Function.Injective (subspaceEmbed V) := by
  intro u₁ u₂ h
  have hz : vecZMod (subspaceEmbed V u₁) = vecZMod (subspaceEmbed V u₂) := congrArg vecZMod h
  dsimp only [subspaceEmbed] at hz
  rw [vecZMod_zmodToVec, vecZMod_zmodToVec] at hz
  have hsub : subspaceLinearEquiv V (vecZMod u₁) = subspaceLinearEquiv V (vecZMod u₂) :=
    Subtype.ext hz
  exact vecZMod_injective _ ((subspaceLinearEquiv V).injective hsub)

/-- Every `v` with `vecZMod v ∈ V` equals `subspaceEmbed V u` for a unique `u`. -/
theorem mem_subspace_iff_exists_subspaceEmbed {n : Nat} (V : LinearSubspace n) (v : Assignment n) :
    vecZMod v ∈ V ↔ ∃ u : Assignment (subspaceDim V), subspaceEmbed V u = v := by
  constructor
  · intro hv
    refine ⟨zmodToVec ((subspaceLinearEquiv V).symm ⟨vecZMod v, hv⟩), ?_⟩
    apply vecZMod_injective
    dsimp only [subspaceEmbed]
    rw [vecZMod_zmodToVec, vecZMod_zmodToVec,
      (subspaceLinearEquiv V).apply_symm_apply]
  · rintro ⟨u, rfl⟩
    exact vecZMod_subspaceEmbed_mem V u

/-- Adjoint linear projection `π_{V^*} : Assignment n → Assignment (dim V)` characterized by
`⟨π_{V^*}(S), u⟩ = ⟨S, subspaceEmbed V u⟩`. -/
noncomputable def adjointProj {n : Nat} (V : LinearSubspace n) (S : Assignment n) :
    Assignment (subspaceDim V) :=
  zmodToVec fun i => dotProduct (vecZMod S) (subspaceLinearEquiv V (Pi.single i (1 : ZMod 2))).1

/-- Fundamental adjointness identity `f2Dot (adjointProj V S) u = f2Dot S (subspaceEmbed V u)`. -/
theorem f2Dot_adjointProj {n : Nat} (V : LinearSubspace n) (S : Assignment n)
    (u : Assignment (subspaceDim V)) :
    f2Dot (adjointProj V S) u = f2Dot S (subspaceEmbed V u) := by
  dsimp only [f2Dot, adjointProj, subspaceEmbed]
  rw [vecZMod_zmodToVec, vecZMod_zmodToVec]
  have hu : vecZMod u = ∑ i : Fin (subspaceDim V), vecZMod u i • Pi.single i (1 : ZMod 2) :=
    vec_eq_sum_smul_single (vecZMod u)
  have hdot :
      dotProduct (fun i => dotProduct (vecZMod S)
          (subspaceLinearEquiv V (Pi.single i (1 : ZMod 2))).1) (vecZMod u) =
        dotProduct (vecZMod S) (subspaceLinearEquiv V (vecZMod u)).1 := by
    calc
      dotProduct (fun i => dotProduct (vecZMod S)
          (subspaceLinearEquiv V (Pi.single i (1 : ZMod 2))).1) (vecZMod u)
          = ∑ i : Fin (subspaceDim V),
              dotProduct (vecZMod S) (vecZMod u i • (subspaceLinearEquiv V (Pi.single i 1)).1) := by
            dsimp only [dotProduct]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [smul_eq_mul]
            ring
      _ = dotProduct (vecZMod S)
            (∑ i : Fin (subspaceDim V), vecZMod u i • (subspaceLinearEquiv V (Pi.single i 1)).1) := by
            simp only [dotProduct, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
      _ = dotProduct (vecZMod S) (subspaceLinearEquiv V (vecZMod u)).1 := by
            congr 1
            conv_rhs => rw [hu]
            rw [map_sum]
            simp only [Submodule.coe_sum, map_smul, SetLike.val_smul]
  rw [hdot]

/-- `adjointProj V` maps zero to zero. -/
@[simp] theorem adjointProj_zero {n : Nat} (V : LinearSubspace n) :
    adjointProj V (vecZero n) = vecZero (subspaceDim V) := by
  apply vecZMod_injective
  dsimp only [adjointProj]
  rw [vecZMod_zmodToVec, vecZMod_zero, vecZMod_zero]
  ext i; simp

/-- `adjointProj V` is `vecXor`-linear. -/
theorem adjointProj_xor {n : Nat} (V : LinearSubspace n) (S₁ S₂ : Assignment n) :
    adjointProj V (vecXor S₁ S₂) = vecXor (adjointProj V S₁) (adjointProj V S₂) := by
  apply vecZMod_injective
  simp only [adjointProj, vecZMod_xor, vecZMod_zmodToVec]
  ext i
  exact add_dotProduct (vecZMod S₁) (vecZMod S₂) _

/-- Kernel characterization: `adjointProj V S = 0 ↔ vecZMod S ∈ V^⊥`. -/
theorem adjointProj_eq_zero_iff {n : Nat} (V : LinearSubspace n) (S : Assignment n) :
    adjointProj V S = vecZero (subspaceDim V) ↔ vecZMod S ∈ orthComp V := by
  constructor
  · intro h v hv
    let u : Assignment (subspaceDim V) := zmodToVec ((subspaceLinearEquiv V).symm ⟨v, hv⟩)
    have hu_eq : subspaceEmbed V u = zmodToVec v := by
      dsimp only [subspaceEmbed, u]
      rw [vecZMod_zmodToVec, (subspaceLinearEquiv V).apply_symm_apply]
    have hvu : vecZMod (subspaceEmbed V u) = v := by
      rw [hu_eq, vecZMod_zmodToVec]
    have hdot := f2Dot_adjointProj V S u
    rw [h, f2Dot_zero_left] at hdot
    dsimp only [f2Dot] at hdot
    rw [hvu] at hdot
    have hne1 : dotProduct (vecZMod S) v ≠ 1 := by
      intro h1; simp [h1] at hdot
    have hlt : (dotProduct (vecZMod S) v).val < 2 := ZMod.val_lt _
    have hval1 : (dotProduct (vecZMod S) v).val ≠ 1 := by
      intro hv1
      apply hne1
      rw [← ZMod.natCast_zmod_val (dotProduct (vecZMod S) v), hv1]; simp
    have h0 : (dotProduct (vecZMod S) v).val = 0 := by omega
    rw [← ZMod.natCast_zmod_val (dotProduct (vecZMod S) v), h0]; simp
  · intro h
    apply vecZMod_injective
    dsimp only [adjointProj]
    rw [vecZMod_zmodToVec, vecZMod_zero]
    ext i
    exact h _ (subspaceLinearEquiv V (Pi.single i 1)).2

private noncomputable def adjointProjLinear {n : Nat} (V : LinearSubspace n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (subspaceDim V) → ZMod 2) where
  toFun w i := dotProduct w (subspaceLinearEquiv V (Pi.single i (1 : ZMod 2))).1
  map_add' w₁ w₂ := by ext i; exact add_dotProduct w₁ w₂ _
  map_smul' c w := by ext i; exact smul_dotProduct c w _

private theorem ker_adjointProjLinear {n : Nat} (V : LinearSubspace n) :
    LinearMap.ker (adjointProjLinear V) = orthComp V := by
  ext w
  rw [LinearMap.mem_ker, mem_orthComp]
  constructor
  · intro hw v hv
    have hv' : v = (subspaceLinearEquiv V ((subspaceLinearEquiv V).symm ⟨v, hv⟩)).1 := by
      simp
    let c := (subspaceLinearEquiv V).symm ⟨v, hv⟩
    have hc : v = ∑ i : Fin (subspaceDim V),
        c i • (subspaceLinearEquiv V (Pi.single i (1 : ZMod 2))).1 := by
      conv_lhs => rw [hv']
      change (subspaceLinearEquiv V c).1 = _
      conv_lhs => rw [vec_eq_sum_smul_single c, map_sum]
      simp only [Submodule.coe_sum, map_smul, SetLike.val_smul]
    rw [hc]
    simp only [dotProduct, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun hw i
    dsimp only [adjointProjLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
    have hs : ∑ j : Fin n, w j * (c i * (subspaceLinearEquiv V (Pi.single i 1)).1 j) =
        c i * dotProduct w (subspaceLinearEquiv V (Pi.single i 1)).1 := by
      dsimp only [dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hs, hi, mul_zero]
  · intro hw
    ext i
    exact hw _ (subspaceLinearEquiv V (Pi.single i 1)).2

/-- Surjectivity of `adjointProj V : Assignment n → Assignment (dim V)`. -/
theorem adjointProj_surjective {n : Nat} (V : LinearSubspace n) :
    Function.Surjective (adjointProj V) := by
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker (adjointProjLinear V))
  rw [(adjointProjLinear V).quotKerEquivRange.finrank_eq, ker_adjointProjLinear V] at hsum
  simp only [Module.finrank_fin_fun] at hsum
  have hbase := subspaceDim_add_orthComp V
  have hr : Module.finrank (ZMod 2) (LinearMap.range (adjointProjLinear V)) =
      Module.finrank (ZMod 2) (Fin (subspaceDim V) → ZMod 2) := by
    simp only [Module.finrank_fin_fun]
    dsimp only [subspaceDim] at hsum hbase ⊢
    omega
  have htop := Submodule.eq_top_of_finrank_eq hr
  have hsurj : Function.Surjective (adjointProjLinear V) := LinearMap.range_eq_top.mp htop
  intro T
  obtain ⟨w, hw⟩ := hsurj (vecZMod T)
  refine ⟨zmodToVec w, ?_⟩
  apply vecZMod_injective
  dsimp only [adjointProj]
  rw [vecZMod_zmodToVec, vecZMod_zmodToVec]
  exact hw

/-- Complementary linear subspace to `V` used for canonical affine coset representatives. -/
noncomputable def cosetComplement {n : Nat} (V : LinearSubspace n) : LinearSubspace n :=
  Classical.choose V.exists_isCompl

private theorem cosetComplement_isCompl {n : Nat} (V : LinearSubspace n) :
    IsCompl V (cosetComplement V) :=
  Classical.choose_spec V.exists_isCompl

/-- Canonical linear equivalence `(Fin (subspaceCodim V) → ZMod 2) ≃ₗ[ZMod 2] cosetComplement V`. -/
noncomputable def cosetLinearEquiv {n : Nat} (V : LinearSubspace n) :
    (Fin (subspaceCodim V) → ZMod 2) ≃ₗ[ZMod 2] cosetComplement V :=
  LinearEquiv.ofFinrankEq (Fin (subspaceCodim V) → ZMod 2) (cosetComplement V) (by
    have he := (V.quotientEquivOfIsCompl (cosetComplement V) (cosetComplement_isCompl V)).finrank_eq
    simpa [subspaceCodim] using he)

/-- Canonical coset representative `Assignment (codim V) → Assignment n`. -/
noncomputable def cosetRep {n : Nat} (V : LinearSubspace n) (c : Assignment (subspaceCodim V)) :
    Assignment n :=
  zmodToVec (cosetLinearEquiv V (vecZMod c)).1

/-- Exact product equivalence `Assignment (dim V) × Assignment (codim V) ≃ Assignment n`
sending `(u, c)` to `subspaceEmbed V u ⊕ cosetRep V c`. -/
noncomputable def subspaceSplitEquiv {n : Nat} (V : LinearSubspace n) :
    Assignment (subspaceDim V) × Assignment (subspaceCodim V) ≃ Assignment n where
  toFun p := vecXor (cosetRep V p.2) (subspaceEmbed V p.1)
  invFun x :=
    let p := (V.prodEquivOfIsCompl (cosetComplement V) (cosetComplement_isCompl V)).symm (vecZMod x)
    (zmodToVec ((subspaceLinearEquiv V).symm p.1), zmodToVec ((cosetLinearEquiv V).symm p.2))
  left_inv p := by
    rcases p with ⟨u, c⟩
    dsimp only
    rw [vecZMod_xor]
    have h1 : vecZMod (cosetRep V c) = (cosetLinearEquiv V (vecZMod c)).1 := by
      dsimp only [cosetRep]; exact vecZMod_zmodToVec _
    have h2 : vecZMod (subspaceEmbed V u) = (subspaceLinearEquiv V (vecZMod u)).1 := by
      dsimp only [subspaceEmbed]; exact vecZMod_zmodToVec _
    rw [h1, h2, add_comm]
    have hprod : (V.prodEquivOfIsCompl (cosetComplement V) (cosetComplement_isCompl V))
        (subspaceLinearEquiv V (vecZMod u), cosetLinearEquiv V (vecZMod c)) =
        (subspaceLinearEquiv V (vecZMod u)).1 + (cosetLinearEquiv V (vecZMod c)).1 := rfl
    rw [← hprod, LinearEquiv.symm_apply_apply]
    simp
  right_inv x := by
    dsimp only
    apply vecZMod_injective
    rw [vecZMod_xor]
    have h1 : vecZMod (cosetRep V (zmodToVec ((cosetLinearEquiv V).symm
        ((V.prodEquivOfIsCompl (cosetComplement V)
          (cosetComplement_isCompl V)).symm (vecZMod x)).2))) =
        ((V.prodEquivOfIsCompl (cosetComplement V)
          (cosetComplement_isCompl V)).symm (vecZMod x)).2.1 := by
      dsimp only [cosetRep]
      rw [vecZMod_zmodToVec, vecZMod_zmodToVec, (cosetLinearEquiv V).apply_symm_apply]
    have h2 : vecZMod (subspaceEmbed V (zmodToVec ((subspaceLinearEquiv V).symm
        ((V.prodEquivOfIsCompl (cosetComplement V)
          (cosetComplement_isCompl V)).symm (vecZMod x)).1))) =
        ((V.prodEquivOfIsCompl (cosetComplement V)
          (cosetComplement_isCompl V)).symm (vecZMod x)).1.1 := by
      dsimp only [subspaceEmbed]
      rw [vecZMod_zmodToVec, vecZMod_zmodToVec, (subspaceLinearEquiv V).apply_symm_apply]
    rw [h1, h2, add_comm]
    exact (V.prodEquivOfIsCompl (cosetComplement V) (cosetComplement_isCompl V)).apply_symm_apply
      (vecZMod x)

/-- Exact partition summation over all affine cosets of `V : LinearSubspace n`. -/
theorem sum_over_affine_cosets {F : Type} [AddCommMonoid F] {n : Nat} (V : LinearSubspace n)
    (g : Assignment n → F) :
    ∑ x : Assignment n, g x =
      ∑ c : Assignment (subspaceCodim V), ∑ u : Assignment (subspaceDim V),
        g (vecXor (cosetRep V c) (subspaceEmbed V u)) := by
  rw [← Equiv.sum_comp (subspaceSplitEquiv V)]
  dsimp only [subspaceSplitEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-! ## Section 2: Affine Subspace Restriction, Sparsity Halving, & `𝔽₂`-Degree -/

/-- Restriction `f|_{a + V} : Assignment (dim V) → α` of `f` to affine coset `a + V`. -/
noncomputable def restrictFn {n : Nat} {α : Type} (f : Assignment n → α) (V : LinearSubspace n)
    (a : Assignment n) : Assignment (subspaceDim V) → α :=
  fun u => f (vecXor a (subspaceEmbed V u))

/-- Character sum over a subspace `V`: `∑_{v ∈ V} χ_S(v) = 2^{dim V}` if `S ∈ V^⊥` else `0`. -/
theorem sum_walshCharF_subspace {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (V : LinearSubspace n) (S : Assignment n) [Decidable (vecZMod S ∈ orthComp V)] :
    ∑ u : Assignment (subspaceDim V), walshCharF F S (subspaceEmbed V u) =
      if vecZMod S ∈ orthComp V then (2 ^ subspaceDim V : F) else 0 := by
  have hterm : ∀ u : Assignment (subspaceDim V),
      walshCharF F S (subspaceEmbed V u) = walshCharF F (adjointProj V S) u := by
    intro u
    dsimp only [walshCharF]
    rw [f2Dot_adjointProj]
  rw [Finset.sum_congr rfl fun u _ => hterm u, sum_walshCharF h2 (subspaceDim V) (adjointProj V S)]
  by_cases hmem : vecZMod S ∈ orthComp V
  · have hzero := (adjointProj_eq_zero_iff V S).mpr hmem
    simp [hmem, hzero]
  · have hnz : adjointProj V S ≠ vecZero (subspaceDim V) := by
      intro hz; exact hmem ((adjointProj_eq_zero_iff V S).mp hz)
    simp [hmem, hnz]

/-- **Exact Affine Restriction Fourier Identity (`fourierCoeff_restrictFn`):**
For every `V : LinearSubspace n`, `a : Assignment n`, and `T : Assignment (dim V)`,
`g|_{a+V}̂(T) = ∑_{S : π_{V^*}(S) = T} (-1)^{⟨S, a⟩} ĝ(S)`. -/
theorem fourierCoeff_restrictFn {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (g : Assignment n → F) (V : LinearSubspace n) (a : Assignment n)
    (T : Assignment (subspaceDim V)) :
    fourierCoeff F (restrictFn g V a) T =
      ∑ S ∈ Finset.univ.filter (fun S => adjointProj V S = T),
        walshCharF F S a * fourierCoeff F g S := by
  classical
  conv_lhs => dsimp only [fourierCoeff, restrictFn]
  have hexp : ∀ u : Assignment (subspaceDim V),
      g (vecXor a (subspaceEmbed V u)) * walshCharF F T u =
      ∑ S : Assignment n, (fourierCoeff F g S * walshCharF F S a) *
        (walshCharF F (adjointProj V S) u * walshCharF F T u) := by
    intro u
    rw [fourier_inversion h2 g (vecXor a (subspaceEmbed V u)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← walshCharF_mul_right F S a (subspaceEmbed V u)]
    have hdot : walshCharF F S (subspaceEmbed V u) = walshCharF F (adjointProj V S) u := by
      dsimp only [walshCharF]; rw [f2Dot_adjointProj]
    rw [hdot]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∑ S : Assignment n, ∑ u : Assignment (subspaceDim V),
      (fourierCoeff F g S * walshCharF F S a) *
        (walshCharF F (adjointProj V S) u * walshCharF F T u) =
      (2 ^ subspaceDim V : F) * ∑ S ∈ Finset.univ.filter (fun S => adjointProj V S = T),
        walshCharF F S a * fourierCoeff F g S := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, sum_walshCharF_mul h2 (subspaceDim V) (adjointProj V S) T]
    by_cases hST : adjointProj V S = T
    · simp only [hST, ↓reduceIte]; ring
    · simp [hST]
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (subspaceDim V) h2), one_mul]

/-- Constant-mode `T = 0` affine restriction Fourier formula:
`g|_{a+V}̂(0) = ∑_{S ∈ V^⊥} (-1)^{⟨S, a⟩} ĝ(S)`. -/
theorem fourierCoeff_restrictFn_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (g : Assignment n → F) (V : LinearSubspace n) (a : Assignment n)
    [DecidablePred fun S : Assignment n => vecZMod S ∈ orthComp V] :
    fourierCoeff F (restrictFn g V a) (vecZero (subspaceDim V)) =
      ∑ S ∈ Finset.univ.filter (fun S => vecZMod S ∈ orthComp V),
        walshCharF F S a * fourierCoeff F g S := by
  classical
  rw [fourierCoeff_restrictFn h2 g V a (vecZero (subspaceDim V))]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjointProj_eq_zero_iff]

/-- Rational-to-real bridge for `walshCharF`. -/
theorem walshCharF_real_eq_ratCast {n : Nat} (S x : Assignment n) :
    walshCharF ℝ S x = ((walshCharF ℚ S x : ℚ) : ℝ) := by
  dsimp only [walshCharF, walshSignF]
  cases f2Dot S x <;> norm_num

/-- Rational-to-real bridge for `boolSign` Fourier coefficients. -/
theorem fourierCoeff_boolSign_real_eq_ratCast {n : Nat} (f : Assignment n → Bool)
    (S : Assignment n) :
    fourierCoeff ℝ (boolSign ℝ f) S = ((fourierCoeff ℚ (boolSign ℚ f) S : ℚ) : ℝ) := by
  have hsum : ∑ x : Assignment n, boolSign ℝ f x * walshCharF ℝ S x =
      ((∑ x : Assignment n, boolSign ℚ f x * walshCharF ℚ S x : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : boolSign ℝ f x = ((boolSign ℚ f x : ℚ) : ℝ) := by
      dsimp only [boolSign, walshSignF]; cases f x <;> norm_num
    have h2 : walshCharF ℝ S x = ((walshCharF ℚ S x : ℚ) : ℝ) := walshCharF_real_eq_ratCast S x
    rw [h1, h2, Rat.cast_mul]
  dsimp only [fourierCoeff]
  rw [hsum]
  push_cast
  rfl

/-- Rational-to-real bridge for `boolZeroOne` Fourier coefficients. -/
theorem fourierCoeff_boolZeroOne_real_eq_ratCast {n : Nat} (f : Assignment n → Bool)
    (S : Assignment n) :
    fourierCoeff ℝ (boolZeroOne ℝ f) S = ((fourierCoeff ℚ (boolZeroOne ℚ f) S : ℚ) : ℝ) := by
  have hsum : ∑ x : Assignment n, boolZeroOne ℝ f x * walshCharF ℝ S x =
      ((∑ x : Assignment n, boolZeroOne ℚ f x * walshCharF ℚ S x : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : boolZeroOne ℝ f x = ((boolZeroOne ℚ f x : ℚ) : ℝ) := by
      dsimp only [boolZeroOne]; cases f x <;> norm_num
    have h2 : walshCharF ℝ S x = ((walshCharF ℚ S x : ℚ) : ℝ) := walshCharF_real_eq_ratCast S x
    rw [h1, h2, Rat.cast_mul]
  dsimp only [fourierCoeff]
  rw [hsum]
  push_cast
  rfl

/-- Exact equality of `ℝ` and `ℚ` `boolSign` Fourier supports and sparsities. -/
theorem fourierSparsity_boolSign_real_eq_rat {n : Nat} (f : Assignment n → Bool) :
    fourierSparsity ℝ (boolSign ℝ f) = fourierSparsity ℚ (boolSign ℚ f) := by
  classical
  dsimp only [fourierSparsity, fourierSupport]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    fourierCoeff_boolSign_real_eq_ratCast, Rat.cast_ne_zero]

/-- Spectral `L₁` norm `‖ĝ‖₁ = ∑_S |ĝ(S)|` over `ℚ` or `ℝ`. -/
noncomputable def fourierL1 (F : Type) [Field F] [LinearOrder F] {n : Nat}
    (g : Assignment n → F) : F :=
  ∑ S : Assignment n, |fourierCoeff F g S|

/-- Spectral `L₁` monotonicity under affine subspace restriction: `‖g|_{a+V}̂‖₁ ≤ ‖ĝ‖₁`. -/
theorem fourierL1_restrictFn_le {n : Nat} (g : Assignment n → ℝ) (V : LinearSubspace n)
    (a : Assignment n) :
    fourierL1 ℝ (restrictFn g V a) ≤ fourierL1 ℝ g := by
  classical
  dsimp only [fourierL1]
  have hstep : ∀ T : Assignment (subspaceDim V),
      |fourierCoeff ℝ (restrictFn g V a) T| ≤
        ∑ S ∈ Finset.univ.filter (fun S => adjointProj V S = T), |fourierCoeff ℝ g S| := by
    intro T
    rw [fourierCoeff_restrictFn (by norm_num : (2 : ℝ) ≠ 0) g V a T]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun S _ => ?_
    rw [abs_mul]
    have hw : |walshCharF ℝ S a| = 1 := by
      dsimp only [walshCharF, walshSignF]
      cases f2Dot S a <;> simp
    rw [hw, one_mul]
  calc
    ∑ T : Assignment (subspaceDim V), |fourierCoeff ℝ (restrictFn g V a) T|
        ≤ ∑ T : Assignment (subspaceDim V),
            ∑ S ∈ Finset.univ.filter (fun S => adjointProj V S = T), |fourierCoeff ℝ g S| :=
          Finset.sum_le_sum fun T _ => hstep T
    _ = ∑ S : Assignment n, |fourierCoeff ℝ g S| := by
          exact Finset.sum_fiberwise_of_maps_to (fun S _ => Finset.mem_univ (adjointProj V S)) _

/-- Spectral `L∞` coefficient bound under affine restriction:
`|g|_{a+V}̂(T)| ≤ ∑_{S : π_{V^*}(S) = T} |ĝ(S)| ≤ ‖ĝ‖₁`. -/
theorem abs_fourierCoeff_restrictFn_le {n : Nat} (g : Assignment n → ℝ) (V : LinearSubspace n)
    (a : Assignment n) (T : Assignment (subspaceDim V)) :
    |fourierCoeff ℝ (restrictFn g V a) T| ≤ fourierL1 ℝ g := by
  calc
    |fourierCoeff ℝ (restrictFn g V a) T|
        ≤ ∑ T' : Assignment (subspaceDim V), |fourierCoeff ℝ (restrictFn g V a) T'| :=
          Finset.single_le_sum (fun T' _ => abs_nonneg (fourierCoeff ℝ (restrictFn g V a) T'))
            (Finset.mem_univ T)
    _ ≤ fourierL1 ℝ g := fourierL1_restrictFn_le g V a

/-- **Fourier Sparsity Monotonicity (`fourierSparsity_restrictFn_le`):**
For every field `F` with `(2 : F) ≠ 0`, `fourierSparsity F (restrictFn g V a) ≤ fourierSparsity F g`. -/
theorem fourierSparsity_restrictFn_le {F : Type} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n : Nat} (g : Assignment n → F) (V : LinearSubspace n) (a : Assignment n) :
    fourierSparsity F (restrictFn g V a) ≤ fourierSparsity F g := by
  classical
  dsimp only [fourierSparsity]
  have hsub : fourierSupport F (restrictFn g V a) ⊆
      (fourierSupport F g).image (adjointProj V) := by
    intro T hT
    rw [mem_fourierSupport, fourierCoeff_restrictFn h2 g V a T] at hT
    have hne : ∃ S ∈ Finset.univ.filter (fun S => adjointProj V S = T),
        walshCharF F S a * fourierCoeff F g S ≠ 0 := by
      by_contra hnone
      apply hT
      refine Finset.sum_eq_zero fun S hS => ?_
      by_contra hnz
      exact hnone ⟨S, hS, hnz⟩
    obtain ⟨S, hSfilt, hSnz⟩ := hne
    rw [Finset.mem_filter] at hSfilt
    refine Finset.mem_image.mpr ⟨S, ?_, hSfilt.2⟩
    rw [mem_fourierSupport]
    intro hc
    apply hSnz
    rw [hc, mul_zero]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem fourierCoeff_restrictFn_supp {F : Type} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n : Nat} (g : Assignment n → F) (V : LinearSubspace n)
    (a : Assignment n) (T : Assignment (subspaceDim V)) :
    fourierCoeff F (restrictFn g V a) T =
      ∑ S ∈ (fourierSupport F g).filter (fun S => adjointProj V S = T),
        walshCharF F S a * fourierCoeff F g S := by
  classical
  rw [fourierCoeff_restrictFn h2 g V a T]
  have hsub : (fourierSupport F g).filter (fun S => adjointProj V S = T) ⊆
      Finset.univ.filter (fun S => adjointProj V S = T) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact hS.2
  refine (Finset.sum_subset hsub fun S hS hnot => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fourierSupport] at hS hnot
  have hc : fourierCoeff F g S = 0 := by
    by_contra hnz
    exact hnot ⟨hnz, hS⟩
  rw [hc, mul_zero]

private theorem walshCharF_rat_sq {n : Nat} (S a : Assignment n) :
    walshCharF ℚ S a ^ 2 = 1 := by
  rw [sq, walshCharF_mul_self]

/-- **Sparsity Halving Theorem (`sparsity_halving_of_const_coset`):**
If `sparsity_±(f) > 1` and `f` is constant on an affine coset `a₀ + V`, then on EVERY affine
coset `a₁ + V`, `2 * sparsity_±(f|_{a₁ + V}) ≤ sparsity_±(f)`. -/
theorem sparsity_halving_of_const_coset {n : Nat} {f : Assignment n → Bool}
    (hsp : 1 < fourierSparsity ℚ (boolSign ℚ f)) (V : LinearSubspace n) (a₀ a₁ : Assignment n)
    (c₀ : Bool) (hconst : ∀ u : Assignment (subspaceDim V), restrictFn f V a₀ u = c₀) :
    2 * fourierSparsity ℚ (boolSign ℚ (restrictFn f V a₁)) ≤ fourierSparsity ℚ (boolSign ℚ f) := by
  classical
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  let g := boolSign ℚ f
  let g₁ := boolSign ℚ (restrictFn f V a₁)
  let supp := fourierSupport ℚ g
  let supp₁ := fourierSupport ℚ g₁
  let fiber : Assignment (subspaceDim V) → Finset (Assignment n) :=
    fun T => supp.filter (fun S => adjointProj V S = T)
  have htwo : ∀ T ∈ supp₁, 2 ≤ (fiber T).card := by
    intro T hT
    have hne1 : 0 < (fiber T).card := by
      by_contra h0
      have hcard0 : (fiber T).card = 0 := by omega
      have hempty : fiber T = ∅ := Finset.card_eq_zero.mp hcard0
      have hc := fourierCoeff_restrictFn_supp h2 g V a₁ T
      have hg1 : boolSign ℚ (restrictFn f V a₁) = restrictFn g V a₁ := rfl
      rw [← hg1] at hc
      change fourierCoeff ℚ g₁ T = ∑ S ∈ fiber T, walshCharF ℚ S a₁ * fourierCoeff ℚ g S at hc
      rw [hempty, Finset.sum_empty] at hc
      rw [mem_fourierSupport] at hT
      exact hT hc
    have hnot1 : (fiber T).card ≠ 1 := by
      intro hcard1
      obtain ⟨S₀, hS₀eq⟩ := Finset.card_eq_one.mp hcard1
      have hS₀mem : S₀ ∈ supp := by
        have hmem : S₀ ∈ fiber T := by rw [hS₀eq]; exact Finset.mem_singleton_self S₀
        exact (Finset.mem_filter.mp hmem).1
      have hS₀nz : fourierCoeff ℚ g S₀ ≠ 0 := (mem_fourierSupport g S₀).mp hS₀mem
      have hc0 := fourierCoeff_restrictFn_supp h2 g V a₀ T
      have hres0 : restrictFn g V a₀ = fun _ => walshSignF ℚ c₀ := by
        funext u
        have hu := hconst u
        dsimp only [restrictFn, g, boolSign] at hu ⊢
        rw [hu]
      rw [hres0, fourierCoeff_const h2] at hc0
      change _ = ∑ S ∈ fiber T, walshCharF ℚ S a₀ * fourierCoeff ℚ g S at hc0
      rw [hS₀eq, Finset.sum_singleton] at hc0
      by_cases hTz : T = vecZero (subspaceDim V)
      · rw [hTz] at hc0
        simp only [↓reduceIte] at hc0
        have hsq1 : (fourierCoeff ℚ g S₀) ^ 2 = 1 := by
          have hsq : (walshSignF ℚ c₀) ^ 2 =
              (walshCharF ℚ S₀ a₀ * fourierCoeff ℚ g S₀) ^ 2 := congrArg (· ^ 2) hc0
          have hsign_sq : (walshSignF ℚ c₀) ^ 2 = 1 := by
            rw [sq, walshSignF_mul_self]
          rw [hsign_sq, mul_pow, walshCharF_rat_sq, one_mul] at hsq
          exact hsq.symm
        have herase : (supp.erase S₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hS₀mem]
          dsimp only [supp, g, fourierSparsity] at hsp ⊢
          omega
        obtain ⟨S₁, hS₁mem⟩ := herase
        have hS₁supp : S₁ ∈ supp := (Finset.mem_erase.mp hS₁mem).2
        have hS₁ne : S₁ ≠ S₀ := (Finset.mem_erase.mp hS₁mem).1
        have hS₁nz : fourierCoeff ℚ g S₁ ≠ 0 := (mem_fourierSupport g S₁).mp hS₁supp
        have hS₁pos : 0 < fourierCoeff ℚ g S₁ ^ 2 := sq_pos_of_ne_zero hS₁nz
        have hpair : fourierCoeff ℚ g S₀ ^ 2 + fourierCoeff ℚ g S₁ ^ 2 ≤
            ∑ S : Assignment n, fourierCoeff ℚ g S ^ 2 := by
          have hsub : ({S₀, S₁} : Finset (Assignment n)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun S _ _ => sq_nonneg (fourierCoeff ℚ g S))
          rw [Finset.sum_pair hS₁ne.symm] at hsum
          exact hsum
        rw [parseval_boolSign h2 f, hsq1] at hpair
        linarith
      · simp only [hTz, ↓reduceIte] at hc0
        have hw : walshCharF ℚ S₀ a₀ ≠ 0 := by
          intro h0; have := walshCharF_rat_sq S₀ a₀; rw [h0, zero_pow (by decide)] at this
          norm_num at this
        exact hS₀nz ((mul_eq_zero.mp hc0.symm).resolve_left hw)
    omega
  have hcard_sum : ∑ T ∈ supp₁, 2 ≤ ∑ T ∈ supp₁, (fiber T).card :=
    Finset.sum_le_sum fun T hT => htwo T hT
  have hfib : ∑ T ∈ supp₁, (fiber T).card =
      (supp.filter fun S => adjointProj V S ∈ supp₁).card := by
    symm
    have hfw := Finset.card_eq_sum_card_fiberwise (f := adjointProj V)
      (s := supp.filter fun S => adjointProj V S ∈ supp₁) (t := supp₁)
      (fun S hS => (Finset.mem_filter.mp hS).2)
    rw [hfw]
    refine Finset.sum_congr rfl fun T hT => ?_
    dsimp only [fiber]
    congr 1
    ext S
    simp only [Finset.mem_filter, and_assoc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2 ▸ hT, h.2⟩⟩
  have hle_supp : (supp.filter fun S => adjointProj V S ∈ supp₁).card ≤ supp.card :=
    Finset.card_filter_le _ _
  have h2c : ∑ _T ∈ supp₁, (2 : Nat) = 2 * supp₁.card := by
    simp [mul_comm]
  change 2 * supp₁.card ≤ supp.card
  omega

/-- Bitwise subset relation `x ⊆ S` on `Assignment n`. -/
def bitSubset {n : Nat} (x S : Assignment n) : Bool :=
  decide (∀ i : Fin n, x i = true → S i = true)

/-- Characterization of `bitSubset x S = true`. -/
@[simp] theorem bitSubset_eq_true {n : Nat} (x S : Assignment n) :
    bitSubset x S = true ↔ ∀ i : Fin n, x i = true → S i = true := by
  simp [bitSubset]

/-- Hamming weight `|{ i : S i = true }|` of `S : Assignment n`. -/
def hammingWeight {n : Nat} (S : Assignment n) : Nat :=
  (Finset.univ.filter fun i => S i = true).card

/-- Algebraic Normal Form (ANF) multilinear polynomial coefficient over `𝔽₂` via Möbius
transform: `anfCoeff f S = ∑_{x ⊆ S} f(x) (mod 2)`. -/
def anfCoeff {n : Nat} (f : Assignment n → Bool) (S : Assignment n) : ZMod 2 :=
  ∑ x : Assignment n, if bitSubset x S then (if f x then 1 else 0) else 0

/-- Exact `𝔽₂` Möbius inversion recovering `f(x)` from its ANF coefficients:
`f(x) = ∑_{S ⊆ x} anfCoeff f S (mod 2)`. -/
theorem anf_inversion {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    (if f x then (1 : ZMod 2) else 0) =
      ∑ S : Assignment n, anfCoeff f S * (if bitSubset S x then (1 : ZMod 2) else 0) := by
  classical
  have hexp : ∑ S : Assignment n, anfCoeff f S * (if bitSubset S x then (1 : ZMod 2) else 0) =
      ∑ y : Assignment n, (if f y then (1 : ZMod 2) else 0) *
        ∑ S : Assignment n, if bitSubset y S = true ∧ bitSubset S x = true then 1 else 0 := by
    dsimp only [anfCoeff]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hyS : bitSubset y S = true <;> by_cases hSx : bitSubset S x = true <;>
      simp [hyS, hSx]
  have hinterval : ∀ y : Assignment n,
      (∑ S : Assignment n, if bitSubset y S = true ∧ bitSubset S x = true then (1 : ZMod 2) else 0) =
        if y = x then 1 else 0 := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      have huniq : ∀ S : Assignment n,
          (if bitSubset y S = true ∧ bitSubset S y = true then (1 : ZMod 2) else 0) =
          if S = y then 1 else 0 := by
        intro S
        by_cases hSy : S = y
        · subst hSy; simp
        · have hnot : ¬ (bitSubset y S = true ∧ bitSubset S y = true) := by
            rintro ⟨h1, h2⟩
            apply hSy
            funext i
            rw [bitSubset_eq_true] at h1 h2
            by_cases hSi : S i = true <;> by_cases hyi : y i = true
            · rw [hSi, hyi]
            · have := h2 i hSi; rw [this] at hyi; exact absurd rfl hyi
            · have := h1 i hyi; rw [this] at hSi; exact absurd rfl hSi
            · rw [Bool.eq_false_iff.mpr hSi, Bool.eq_false_iff.mpr hyi]
          rw [ite_eq_right (fun h => False.elim (hnot h)),
            ite_eq_right (fun h => False.elim (hSy h))]
      rw [Finset.sum_congr rfl fun S _ => huniq S]
      simp
    · by_cases hsub : bitSubset y x = true
      · have hex : ∃ i₀ : Fin n, x i₀ = true ∧ y i₀ = false := by
          by_contra hnone
          apply hyx
          funext i
          rw [bitSubset_eq_true] at hsub
          by_cases hyi : y i = true
          · rw [hyi, hsub i hyi]
          · have hyf : y i = false := Bool.eq_false_iff.mpr hyi
            have hxf : x i = false := by
              cases hxi : x i
              · rfl
              · exact False.elim (hnone ⟨i, hxi, hyf⟩)
            rw [hyf, hxf]
        obtain ⟨i₀, hx0, hy0⟩ := hex
        let s : Finset (Assignment n) :=
          Finset.univ.filter fun S => bitSubset y S = true ∧ bitSubset S x = true
        let s0 : Finset (Assignment n) := s.filter fun S => S i₀ = false
        let s1 : Finset (Assignment n) := s.filter fun S => S i₀ = true
        have hs_eq : ∑ S : Assignment n,
            (if bitSubset y S = true ∧ bitSubset S x = true then (1 : ZMod 2) else 0) =
            (s.card : ZMod 2) := by
          rw [← Finset.sum_filter]
          simp [s]
        have hdisj : Disjoint s0 s1 := by
          rw [Finset.disjoint_left]
          intro S hS0 hS1
          have h0 : S i₀ = false := (Finset.mem_filter.mp hS0).2
          have h1 : S i₀ = true := (Finset.mem_filter.mp hS1).2
          rw [h0] at h1
          exact Bool.noConfusion h1
        have hunion : s = s0 ∪ s1 := by
          ext S
          simp only [s0, s1, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hS
            by_cases hSi : S i₀ = true
            · exact Or.inr ⟨hS, hSi⟩
            · exact Or.inl ⟨hS, Bool.eq_false_iff.mpr hSi⟩
          · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
        have hbij : s0.card = s1.card := by
          refine Finset.card_bij (fun S _ => vecXor S (vecUnit n i₀)) ?_ ?_ ?_
          · intro S hS
            have hSmem := Finset.mem_filter.mp hS
            have hSin := Finset.mem_filter.mp hSmem.1
            have hS0 : S i₀ = false := hSmem.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
            · rw [bitSubset_eq_true]
              intro i hyi
              by_cases hi : i = i₀
              · subst hi; rw [hyi] at hy0; exact Bool.noConfusion hy0
              · have h1 := (bitSubset_eq_true y S).mp hSin.2.1 i hyi
                simp [vecXor, vecUnit, hi, h1]
            · rw [bitSubset_eq_true]
              intro i hSi
              by_cases hi : i = i₀
              · subst hi; exact hx0
              · have h2 : S i = true := by simpa [vecXor, vecUnit, hi] using hSi
                exact (bitSubset_eq_true S x).mp hSin.2.2 i h2
            · simp [vecXor, vecUnit, hS0]
          · intro S₁ _ S₂ _ heq
            have h := congrArg (fun z => vecXor z (vecUnit n i₀)) heq
            simpa using h
          · intro S hS
            have hSmem := Finset.mem_filter.mp hS
            have hSin := Finset.mem_filter.mp hSmem.1
            have hS1 : S i₀ = true := hSmem.2
            refine ⟨vecXor S (vecUnit n i₀), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
            · rw [bitSubset_eq_true]
              intro i hyi
              by_cases hi : i = i₀
              · subst hi; rw [hyi] at hy0; exact Bool.noConfusion hy0
              · have h1 := (bitSubset_eq_true y S).mp hSin.2.1 i hyi
                simp [vecXor, vecUnit, hi, h1]
            · rw [bitSubset_eq_true]
              intro i hSi
              by_cases hi : i = i₀
              · subst hi; exact hx0
              · have h2 : S i = true := by simpa [vecXor, vecUnit, hi] using hSi
                exact (bitSubset_eq_true S x).mp hSin.2.2 i h2
            · simp [vecXor, vecUnit, hS1]
            · simp
        have hcard : s.card = s0.card + s1.card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have h20 : ((2 : Nat) : ZMod 2) = 0 := by decide
        rw [hs_eq, hcard, ← hbij, ← two_mul, Nat.cast_mul, h20, zero_mul]
        simp [hyx]
      · have hzero : ∀ S : Assignment n, ¬ (bitSubset y S = true ∧ bitSubset S x = true) := by
          rintro S ⟨h1, h2⟩
          apply hsub
          rw [bitSubset_eq_true] at h1 h2 ⊢
          intro i hyi
          exact h2 i (h1 i hyi)
        have hsum0 : (∑ S : Assignment n,
            if bitSubset y S = true ∧ bitSubset S x = true then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun S _ => ite_eq_right (fun h => False.elim (hzero S h))
        rw [hsum0]
        simp [hyx]
  rw [hexp, Finset.sum_congr rfl fun y _ => by rw [hinterval y]]
  simp

/-- Nonzero ANF monomials `{ S | anfCoeff f S ≠ 0 }`. -/
def anfSupport {n : Nat} (f : Assignment n → Bool) : Finset (Assignment n) :=
  Finset.univ.filter fun S => anfCoeff f S ≠ 0

/-- Exact `𝔽₂`-polynomial degree `deg_{𝔽₂}(f)` (`0` when `f ≡ false`). -/
def f2Deg {n : Nat} (f : Assignment n → Bool) : Nat :=
  (anfSupport f).sup hammingWeight

private def subcubeSubspace {n : Nat} (S : Assignment n) : LinearSubspace n where
  carrier := { v | ∀ i : Fin n, S i = false → v i = 0 }
  zero_mem' i _ := rfl
  add_mem' hw₁ hw₂ i hSi := by simp [hw₁ i hSi, hw₂ i hSi]
  smul_mem' c w hw i hSi := by simp [hw i hSi]

private theorem subcubeSubspace_dim {n : Nat} (S : Assignment n) :
    subspaceDim (subcubeSubspace S) = hammingWeight S := by
  classical
  let idxSet := Finset.univ.filter fun i : Fin n => S i = true
  let iso : (idxSet → ZMod 2) ≃ₗ[ZMod 2] subcubeSubspace S :=
    { toFun := fun g =>
        ⟨fun i => if hi : S i = true then g ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          else 0,
         fun i hSi => by
           have hf : ¬ (S i = true) := by rw [hSi]; decide
           simp [hf]⟩
      invFun := fun v i => v.1 i.1
      left_inv := fun g => by
        ext ⟨i, hi⟩
        have hSi : S i = true := (Finset.mem_filter.mp hi).2
        simp [hSi]
      right_inv := fun v => by
        ext i
        by_cases hSi : S i = true
        · simp [hSi]
        · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
          simp [hSi, v.2 i hSf]
      map_add' := fun g₁ g₂ => by
        ext i
        by_cases hSi : S i = true <;> simp [hSi]
      map_smul' := fun c g => by
        ext i
        by_cases hSi : S i = true <;> simp [hSi] }
  have hcard : Fintype.card (subcubeSubspace S) = 2 ^ hammingWeight S := by
    rw [Fintype.card_congr iso.toEquiv.symm, Fintype.card_fun, ZMod.card 2, Fintype.card_coe]
    rfl
  rw [card_linearSubspace] at hcard
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hcard

private theorem zmodToVec_mem_subcube_iff {n : Nat} (S x : Assignment n) :
    vecZMod x ∈ subcubeSubspace S ↔ bitSubset x S = true := by
  constructor
  · intro hx
    rw [bitSubset_eq_true]
    intro i hxi
    cases hSi : S i
    · have h0 := hx i hSi
      simp [vecZMod, hxi] at h0
    · rfl
  · intro hx i hSi
    rw [bitSubset_eq_true] at hx
    have hxf : x i = false := by
      cases hxi : x i
      · rfl
      · rw [hx i hxi] at hSi; exact Bool.noConfusion hSi
    simp [vecZMod, hxf]

/-- **Exponential `𝔽₂`-Degree Lower Bound on `{0, 1}` Fourier Sparsity:**
Whenever `f` is not identically `false`, `2 ^ f2Deg f ≤ fourierSparsity ℚ (boolZeroOne ℚ f)`. -/
theorem two_pow_f2Deg_le_fourierSparsity_zeroOne {n : Nat} {f : Assignment n → Bool}
    (hne : ∃ x : Assignment n, f x = true) :
    2 ^ f2Deg f ≤ fourierSparsity ℚ (boolZeroOne ℚ f) := by
  classical
  have hnonempty : (anfSupport f).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x, hx⟩ := hne
    have hinv := anf_inversion f x
    have hall0 : ∀ S : Assignment n, anfCoeff f S = 0 := by
      intro S
      have hnotin : S ∉ anfSupport f := by rw [hemp]; simp
      simpa [anfSupport] using hnotin
    simp [hall0, hx] at hinv
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (anfSupport f) hammingWeight hnonempty
  have hdeg : f2Deg f = hammingWeight S := by
    apply Nat.le_antisymm
    · exact Finset.sup_le fun S' hS' => hSmax S' hS'
    · exact Finset.le_sup (f := hammingWeight) hSmem
  let V := subcubeSubspace S
  let g := restrictFn f V (vecZero n)
  have hsub_sp : fourierSparsity ℚ (boolZeroOne ℚ g) ≤
      fourierSparsity ℚ (boolZeroOne ℚ f) := by
    have hres : boolZeroOne ℚ g = restrictFn (boolZeroOne ℚ f) V (vecZero n) := rfl
    rw [hres]
    exact fourierSparsity_restrictFn_le (by norm_num : (2 : ℚ) ≠ 0) (boolZeroOne ℚ f) V (vecZero n)
  have hall_nz : ∀ T : Assignment (subspaceDim V),
      fourierCoeff ℚ (boolZeroOne ℚ g) T ≠ 0 := by
    intro T
    let NT : ℤ := ∑ u : Assignment (subspaceDim V),
      (if g u then (1 : ℤ) else 0) * walshCharF ℤ T u
    have hq : ((NT : ℚ)) =
        (2 ^ subspaceDim V : ℚ) * fourierCoeff ℚ (boolZeroOne ℚ g) T := by
      dsimp only [fourierCoeff, boolZeroOne, NT]
      have hpow : (2 ^ subspaceDim V : ℚ) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      have hwal : ((walshCharF ℤ T u : ℤ) : ℚ) = walshCharF ℚ T u := by
        dsimp only [walshCharF, walshSignF]
        cases f2Dot T u <;> norm_num
      by_cases hgu : g u = true <;> simp [hgu, hwal]
    have hmod2 : (NT : ZMod 2) = anfCoeff f S := by
      dsimp only [NT]
      push_cast
      have hw1 : ∀ u : Assignment (subspaceDim V), (walshCharF ℤ T u : ZMod 2) = 1 := by
        intro u
        dsimp only [walshCharF, walshSignF]
        cases f2Dot T u
        · simp
        · exact (by decide : ((-1 : ℤ) : ZMod 2) = 1)
      simp_rw [hw1, mul_one]
      let e : Assignment (subspaceDim V) ≃ { x : Assignment n // bitSubset x S = true } :=
        { toFun := fun u => ⟨subspaceEmbed V u,
            (zmodToVec_mem_subcube_iff S (subspaceEmbed V u)).mp (vecZMod_subspaceEmbed_mem V u)⟩
          invFun := fun x => zmodToVec ((subspaceLinearEquiv V).symm
            ⟨vecZMod x.1, (zmodToVec_mem_subcube_iff S x.1).mpr x.2⟩)
          left_inv := fun u => by
            have h2 : (⟨vecZMod (subspaceEmbed V u),
                (zmodToVec_mem_subcube_iff S (subspaceEmbed V u)).mpr
                  ((zmodToVec_mem_subcube_iff S (subspaceEmbed V u)).mp
                    (vecZMod_subspaceEmbed_mem V u))⟩ : V) =
                subspaceLinearEquiv V (vecZMod u) := by
              ext1; dsimp only [subspaceEmbed]; exact vecZMod_zmodToVec _
            dsimp only
            rw [h2, (subspaceLinearEquiv V).symm_apply_apply]
            exact zmodToVec_vecZMod u
          right_inv := fun x => by
            ext1
            apply vecZMod_injective
            dsimp only [subspaceEmbed]
            rw [vecZMod_zmodToVec, vecZMod_zmodToVec,
              (subspaceLinearEquiv V).apply_symm_apply] }
      have hsum_e : ∑ u : Assignment (subspaceDim V),
          (if g u then (1 : ZMod 2) else 0) =
          ∑ x : { x : Assignment n // bitSubset x S = true },
            (if f x.1 then (1 : ZMod 2) else 0) := by
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hgu : g u = f (subspaceEmbed V u) := by
          dsimp only [g, restrictFn]; rw [vecXor_zero_left]
        dsimp only [e, Equiv.coe_fn_mk]
        rw [hgu]
      rw [hsum_e]
      dsimp only [anfCoeff]
      have hsub_sum : ∑ x : { x : Assignment n // bitSubset x S = true },
          (if f x.1 then (1 : ZMod 2) else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Assignment n => bitSubset x S = true),
            if f x then (1 : ZMod 2) else 0 :=
        (Finset.sum_subtype (Finset.univ.filter fun x : Assignment n => bitSubset x S = true)
          (fun x => by simp) (fun x => if f x then (1 : ZMod 2) else 0)).symm
      rw [hsub_sum, Finset.sum_filter]
    have hNT_nz : NT ≠ 0 := by
      intro hz
      have hz2 : (NT : ZMod 2) = 0 := by simp [hz]
      rw [hmod2] at hz2
      exact (Finset.mem_filter.mp hSmem).2 hz2
    intro hc0
    rw [hc0, mul_zero] at hq
    exact hNT_nz (Int.cast_eq_zero.mp hq)
  have hcard_g : fourierSparsity ℚ (boolZeroOne ℚ g) = 2 ^ subspaceDim V := by
    dsimp only [fourierSparsity, fourierSupport]
    have huniv : (Finset.univ.filter fun T => fourierCoeff ℚ (boolZeroOne ℚ g) T ≠ 0) =
        Finset.univ := by
      ext T; simp [hall_nz T]
    rw [huniv, Finset.card_univ, card_assignment]
  rw [hdeg, ← subcubeSubspace_dim S]
  change 2 ^ subspaceDim V ≤ fourierSparsity ℚ (boolZeroOne ℚ f)
  rw [← hcard_g]
  exact hsub_sp

/-- **`𝔽₂`-Degree ≤ Log Fourier Sparsity (`f2Deg_le_log2_fourierSparsity_zeroOne`):**
For every Boolean function `f`, `deg_{𝔽₂}(f) ≤ Nat.log 2 (sparsity₀₁(f))`. -/
theorem f2Deg_le_log2_fourierSparsity_zeroOne {n : Nat} (f : Assignment n → Bool) :
    f2Deg f ≤ Nat.log 2 (fourierSparsity ℚ (boolZeroOne ℚ f)) := by
  by_cases hne : ∃ x : Assignment n, f x = true
  · have hpow := two_pow_f2Deg_le_fourierSparsity_zeroOne hne
    have hpos : 0 < fourierSparsity ℚ (boolZeroOne ℚ f) :=
      lt_of_lt_of_le (Nat.pow_pos (by decide)) hpow
    exact (Nat.le_log_iff_pow_le (by decide) hpos.ne').mpr hpow
  · have hf_false : ∀ x : Assignment n, f x = false := by
      intro x
      cases hfx : f x
      · rfl
      · exact False.elim (hne ⟨x, hfx⟩)
    have hdeg0 : f2Deg f = 0 := by
      have hanf : ∀ S, anfCoeff f S = 0 := by
        intro S
        dsimp only [anfCoeff]
        simp [hf_false]
      have hemp : anfSupport f = ∅ := by
        ext S; simp [anfSupport, hanf S]
      simp [f2Deg, hemp]
    rw [hdeg0]
    exact Nat.zero_le _

/-- **Unconditional `𝔽₂`-Degree Lower Bound on XOR Communication (`f2Deg_le_ccCost`):**
`deg_{𝔽₂}(f) ≤ D^{cc}(f ∘ ⊕)`. -/
theorem f2Deg_le_ccCost {n c : Nat} {f : Assignment n → Bool}
    (hcc : HasCCCost (xorLift f) c) : f2Deg f ≤ c :=
  (f2Deg_le_log2_fourierSparsity_zeroOne f).trans (log2_fourierSparsity_le_ccCost hcc).2

/-! ## Section 3: Rectangle Spectral Formula, Pigeonhole, Chang's Lemma, & Bogolyubov -/

/-- Exact bilinear XOR average Fourier identity over any field `F` with `(2 : F) ≠ 0`:
`2^{-2n} ∑_{x, y} g₁(x) g₂(y) h(x ⊕ y) = ∑_S ĥ(S) ĝ₁(S) ĝ₂(S)`. -/
theorem avg_pair_xor_eq_fourier {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (h g₁ g₂ : Assignment n → F) :
    (2 ^ n : F)⁻¹ * ∑ x : Assignment n, g₁ x * ((2 ^ n : F)⁻¹ * ∑ y : Assignment n,
      g₂ y * h (vecXor x y)) =
      ∑ S : Assignment n, fourierCoeff F h S * fourierCoeff F g₁ S * fourierCoeff F g₂ S := by
  have hexp : ∀ x y : Assignment n,
      g₂ y * h (vecXor x y) =
      ∑ S : Assignment n, fourierCoeff F h S * (walshCharF F S x * (g₂ y * walshCharF F S y)) := by
    intro x y
    rw [fourier_inversion h2 h (vecXor x y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← walshCharF_mul_right F S x y]
    ring
  have hinner : ∀ x : Assignment n,
      (2 ^ n : F)⁻¹ * ∑ y : Assignment n, g₂ y * h (vecXor x y) =
      ∑ S : Assignment n, fourierCoeff F h S * fourierCoeff F g₂ S * walshCharF F S x := by
    intro x
    simp_rw [hexp x]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hin : ∑ y : Assignment n, fourierCoeff F h S * (walshCharF F S x * (g₂ y * walshCharF F S y)) =
        (fourierCoeff F h S * walshCharF F S x) * ∑ y : Assignment n, g₂ y * walshCharF F S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hin]
    dsimp only [fourierCoeff]
    ring
  simp_rw [hinner]
  have houter : (2 ^ n : F)⁻¹ * ∑ x : Assignment n,
      g₁ x * ∑ S : Assignment n, fourierCoeff F h S * fourierCoeff F g₂ S * walshCharF F S x =
      ∑ S : Assignment n, fourierCoeff F h S * fourierCoeff F g₂ S *
        ((2 ^ n : F)⁻¹ * ∑ x : Assignment n, g₁ x * walshCharF F S x) := by
    have hs : ∀ x : Assignment n,
        g₁ x * ∑ S : Assignment n, fourierCoeff F h S * fourierCoeff F g₂ S * walshCharF F S x =
        ∑ S : Assignment n,
          (fourierCoeff F h S * fourierCoeff F g₂ S) * (g₁ x * walshCharF F S x) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hs]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [houter]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only [fourierCoeff]
  ring

/-- **Monochromatic Rectangle Spectral Identity (`rect_xor_fourier_identity`):**
If `A × B` is `b₀`-monochromatic for `xorLift f` with densities `α = 1_Â(0)` and `β = 1_B̂(0)`,
then `walshSignF ℝ b₀ * α * β = ∑_S f_±̂(S) · 1_Â(S) · 1_B̂(S)`. -/
theorem rect_xor_fourier_identity {n : Nat} {f : Assignment n → Bool}
    (A B : Assignment n → Bool) (b₀ : Bool)
    (hmono : ∀ x y : Assignment n, A x = true → B y = true → f (vecXor x y) = b₀) :
    let gA := boolZeroOne ℝ A
    let gB := boolZeroOne ℝ B
    let α := fourierCoeff ℝ gA (vecZero n)
    let β := fourierCoeff ℝ gB (vecZero n)
    walshSignF ℝ b₀ * α * β =
      ∑ S : Assignment n, fourierCoeff ℝ (boolSign ℝ f) S * fourierCoeff ℝ gA S *
        fourierCoeff ℝ gB S := by
  intro gA gB α β
  have hid := avg_pair_xor_eq_fourier (by norm_num : (2 : ℝ) ≠ 0) (boolSign ℝ f) gA gB
  have hlhs : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x *
      ((2 ^ n : ℝ)⁻¹ * ∑ y : Assignment n, gB y * boolSign ℝ f (vecXor x y)) =
      walshSignF ℝ b₀ * α * β := by
    have hpoint : ∀ x y : Assignment n,
        gA x * (gB y * boolSign ℝ f (vecXor x y)) = gA x * (gB y * walshSignF ℝ b₀) := by
      intro x y
      by_cases hAx : A x = true <;> by_cases hBy : B y = true
      · dsimp only [boolSign]
        rw [hmono x y hAx hBy]
      · have hByf : B y = false := Bool.eq_false_iff.mpr hBy
        simp [gB, boolZeroOne, hByf]
      · have hAxf : A x = false := Bool.eq_false_iff.mpr hAx
        simp [gA, boolZeroOne, hAxf]
      · have hAxf : A x = false := Bool.eq_false_iff.mpr hAx
        simp [gA, boolZeroOne, hAxf]
    have hsum1 : ∑ x : Assignment n, gA x *
        ((2 ^ n : ℝ)⁻¹ * ∑ y : Assignment n, gB y * boolSign ℝ f (vecXor x y)) =
        (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, ∑ y : Assignment n,
          gA x * (gB y * boolSign ℝ f (vecXor x y)) := by
      have hin : ∀ x : Assignment n,
          gA x * ((2 ^ n : ℝ)⁻¹ * ∑ y : Assignment n, gB y * boolSign ℝ f (vecXor x y)) =
          (2 ^ n : ℝ)⁻¹ * ∑ y : Assignment n, gA x * (gB y * boolSign ℝ f (vecXor x y)) := by
        intro x
        rw [mul_left_comm, Finset.mul_sum]
      simp_rw [hin]
      rw [← Finset.mul_sum]
    rw [hsum1]
    simp_rw [hpoint]
    dsimp only [α, β, fourierCoeff]
    simp only [walshCharF_zero_left, mul_one]
    have hfactor : ∑ x : Assignment n, ∑ y : Assignment n,
        gA x * (gB y * walshSignF ℝ b₀) =
        walshSignF ℝ b₀ * (∑ x : Assignment n, gA x) * (∑ y : Assignment n, gB y) := by
      have h1 : ∀ x : Assignment n, ∑ y : Assignment n, gA x * (gB y * walshSignF ℝ b₀) =
          (walshSignF ℝ b₀ * gA x) * ∑ y : Assignment n, gB y := by
        intro x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfactor]
    ring
  rw [← hlhs, hid]

/-- Auxiliary nonnegativity and upper bound `0 ≤ 1_Â(0) ≤ 1`. -/
theorem fourierCoeff_boolZeroOne_zero_bounds {n : Nat} (A : Assignment n → Bool) :
    0 ≤ fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ∧
    fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤ 1 := by
  dsimp only [fourierCoeff, boolZeroOne]
  simp only [walshCharF_zero_left, mul_one]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  constructor
  · apply mul_nonneg (inv_nonneg.mpr hpos.le)
    refine Finset.sum_nonneg fun x _ => ?_
    cases A x <;> norm_num
  · have hsum : ∑ x : Assignment n, (if A x = true then (1 : ℝ) else 0) ≤
        ∑ _x : Assignment n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      cases A x <;> norm_num
    have hcard : ∑ _x : Assignment n, (1 : ℝ) = (2 ^ n : ℝ) := by
      simp
    rw [hcard] at hsum
    calc
      (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, (if A x = true then (1 : ℝ) else 0)
          ≤ (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- **Minority-Color Heavy Fourier Coefficient (`heavy_fourier_of_minority_rect`):**
If `A × B` is nonempty (`0 < α`, `0 < β`) and `b₀`-monochromatic with
`walshSignF ℝ b₀ * f_±̂(0) ≤ 0`, then there exists `S ≠ 0` such that `α * β ≤ f_±̂(S) ^ 2`. -/
theorem heavy_fourier_of_minority_rect {n : Nat} {f : Assignment n → Bool}
    (A B : Assignment n → Bool) (b₀ : Bool)
    (hmono : ∀ x y : Assignment n, A x = true → B y = true → f (vecXor x y) = b₀)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
    (hβ : 0 < fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n))
    (hmin : walshSignF ℝ b₀ * fourierCoeff ℝ (boolZeroOne ℝ (fun _ => true)) (vecZero n) * 0 ≤ 0)
    (hmin' : walshSignF ℝ b₀ * fourierCoeff ℝ (boolSign ℝ f) (vecZero n) ≤ 0) :
    ∃ S : Assignment n, S ≠ vecZero n ∧
      fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) *
        fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n) ≤
        fourierCoeff ℝ (boolSign ℝ f) S ^ 2 := by
  classical
  let _ := hmin
  let gA := boolZeroOne ℝ A
  let gB := boolZeroOne ℝ B
  let α := fourierCoeff ℝ gA (vecZero n)
  let β := fourierCoeff ℝ gB (vecZero n)
  have hid := rect_xor_fourier_identity A B b₀ hmono
  change walshSignF ℝ b₀ * α * β =
      ∑ S : Assignment n, fourierCoeff ℝ (boolSign ℝ f) S * fourierCoeff ℝ gA S *
        fourierCoeff ℝ gB S at hid
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hid
  have hrem : (walshSignF ℝ b₀ - fourierCoeff ℝ (boolSign ℝ f) (vecZero n)) * (α * β) =
      ∑ S ∈ Finset.univ.erase (vecZero n),
        fourierCoeff ℝ (boolSign ℝ f) S * (fourierCoeff ℝ gA S * fourierCoeff ℝ gB S) := by
    have h0 : fourierCoeff ℝ (boolSign ℝ f) (vecZero n) * fourierCoeff ℝ gA (vecZero n) *
        fourierCoeff ℝ gB (vecZero n) = fourierCoeff ℝ (boolSign ℝ f) (vecZero n) * (α * β) := by
      dsimp only [α, β]; ring
    have hdiff := congrArg (· - fourierCoeff ℝ (boolSign ℝ f) (vecZero n) * (α * β)) hid
    have heq : walshSignF ℝ b₀ * α * β - fourierCoeff ℝ (boolSign ℝ f) (vecZero n) * (α * β) =
        (walshSignF ℝ b₀ - fourierCoeff ℝ (boolSign ℝ f) (vecZero n)) * (α * β) := by ring
    rw [heq, h0] at hdiff
    have hsum_eq : ∑ S ∈ Finset.univ.erase (vecZero n),
        fourierCoeff ℝ (boolSign ℝ f) S * fourierCoeff ℝ gA S * fourierCoeff ℝ gB S =
        ∑ S ∈ Finset.univ.erase (vecZero n),
          fourierCoeff ℝ (boolSign ℝ f) S * (fourierCoeff ℝ gA S * fourierCoeff ℝ gB S) :=
      Finset.sum_congr rfl fun S _ => by ring
    linarith
  have h1le : 1 ≤ |walshSignF ℝ b₀ - fourierCoeff ℝ (boolSign ℝ f) (vecZero n)| := by
    cases hb : b₀
    · simp only [hb, walshSignF, Bool.false_eq_true, ↓reduceIte] at hmin' ⊢
      have hle0 : fourierCoeff ℝ (boolSign ℝ f) (vecZero n) ≤ 0 := by linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp only [hb, walshSignF, ↓reduceIte] at hmin' ⊢
      have hge0 : 0 ≤ fourierCoeff ℝ (boolSign ℝ f) (vecZero n) := by linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hgap : α * β ≤ |∑ S ∈ Finset.univ.erase (vecZero n),
      fourierCoeff ℝ (boolSign ℝ f) S * (fourierCoeff ℝ gA S * fourierCoeff ℝ gB S)| := by
    rw [← hrem, abs_mul, abs_of_pos (mul_pos hα hβ)]
    dsimp only [α, β]
    exact le_mul_of_one_le_left (mul_pos hα hβ).le h1le
  by_contra hnone
  push Not at hnone
  have hlhs_sq : (α * β) ^ 2 < (α * β) *
      (∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) ^ 2 := by
    have h1 : ∀ S ∈ Finset.univ.erase (vecZero n),
        fourierCoeff ℝ (boolSign ℝ f) S ^ 2 < α * β :=
      fun S hS => hnone S (Finset.mem_erase.mp hS).1
    have hall_le : ∑ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ (boolSign ℝ f) S * (fourierCoeff ℝ gA S * fourierCoeff ℝ gB S)| ≤
        Real.sqrt (α * β) *
          ∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [abs_mul]
      have hsqS : |fourierCoeff ℝ (boolSign ℝ f) S| ≤ Real.sqrt (α * β) := by
        rw [Real.le_sqrt (abs_nonneg _) (mul_pos hα hβ).le, sq_abs]
        exact (h1 S hS).le
      exact mul_le_mul_of_nonneg_right hsqS (abs_nonneg _)
    have hpos_sum : 0 < ∑ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| := by
      by_contra h0
      have hle0 : ∑ S ∈ Finset.univ.erase (vecZero n),
          |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| ≤ 0 := by linarith
      have hnonneg : 0 ≤ ∑ S ∈ Finset.univ.erase (vecZero n),
          |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have heq0 : ∑ S ∈ Finset.univ.erase (vecZero n),
          |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| = 0 := le_antisymm hle0 hnonneg
      have hzero_rhs : α * β ≤ 0 := by
        have htri := hgap.trans (Finset.abs_sum_le_sum_abs _ _)
        have hm := htri.trans hall_le
        rw [heq0, mul_zero] at hm
        exact hm
      linarith [mul_pos hα hβ]
    have hstrict_term : ∃ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ (boolSign ℝ f) S * (fourierCoeff ℝ gA S * fourierCoeff ℝ gB S)| <
          Real.sqrt (α * β) * |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| := by
      by_contra hnone_strict
      push Not at hnone_strict
      have hsome : ∃ S ∈ Finset.univ.erase (vecZero n),
          0 < |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| := by
        by_contra hnone_pos
        push Not at hnone_pos
        have hz : ∑ S ∈ Finset.univ.erase (vecZero n),
            |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| = 0 :=
          Finset.sum_eq_zero fun S hS => le_antisymm (hnone_pos S hS) (abs_nonneg _)
        linarith
      obtain ⟨S, hS, hSpos⟩ := hsome
      have hlt_abs : |fourierCoeff ℝ (boolSign ℝ f) S| < Real.sqrt (α * β) := by
        rw [← Real.sqrt_sq (abs_nonneg _)]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        rw [sq_abs]
        exact h1 S hS
      have hlt_mul : |fourierCoeff ℝ (boolSign ℝ f) S * (fourierCoeff ℝ gA S * fourierCoeff ℝ gB S)| <
          Real.sqrt (α * β) * |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| := by
        rw [abs_mul]
        exact mul_lt_mul_of_pos_right hlt_abs hSpos
      linarith [hnone_strict S hS]
    obtain ⟨S₀, hS₀, hS₀lt⟩ := hstrict_term
    have hlt_sum : α * β < Real.sqrt (α * β) *
        ∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S| := by
      refine lt_of_le_of_lt (hgap.trans (Finset.abs_sum_le_sum_abs _ _)) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun S hS => ?_) ⟨S₀, hS₀, hS₀lt⟩
      rw [abs_mul]
      have hsqS : |fourierCoeff ℝ (boolSign ℝ f) S| ≤ Real.sqrt (α * β) := by
        rw [Real.le_sqrt (abs_nonneg _) (mul_pos hα hβ).le, sq_abs]
        exact (h1 S hS).le
      exact mul_le_mul_of_nonneg_right hsqS (abs_nonneg _)
    have hsq := mul_self_lt_mul_self (mul_pos hα hβ).le hlt_sum
    have hsq_rt : (Real.sqrt (α * β) * ∑ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) ^ 2 =
        (α * β) * (∑ S ∈ Finset.univ.erase (vecZero n),
          |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hα hβ).le]
    linarith [hsq, hsq_rt]
  have hsum_A : ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2 = α * (1 - α) := by
    have hp := parseval_boolZeroOne (by norm_num : (2 : ℝ) ≠ 0) A
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hp
    change α ^ 2 + ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2 = α at hp
    linarith
  have hsum_B : ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gB S ^ 2 = β * (1 - β) := by
    have hp := parseval_boolZeroOne (by norm_num : (2 : ℝ) ≠ 0) B
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hp
    change β ^ 2 + ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gB S ^ 2 = β at hp
    linarith
  have hcs_sum : (∑ S ∈ Finset.univ.erase (vecZero n),
      |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) ^ 2 ≤
      (∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2) *
        (∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gB S ^ 2) := by
    have heq : (∑ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) =
        ∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ gA S| * |fourierCoeff ℝ gB S| :=
      Finset.sum_congr rfl fun S _ => abs_mul _ _
    rw [heq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (vecZero n))
      (fun S => |fourierCoeff ℝ gA S|) (fun S => |fourierCoeff ℝ gB S|)).trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun S _ => sq_abs _
  have hcs_fin : (∑ S ∈ Finset.univ.erase (vecZero n),
      |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) ^ 2 ≤ α * (1 - α) * (β * (1 - β)) := by
    have heq : (∑ S ∈ Finset.univ.erase (vecZero n),
        |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) =
        ∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ gA S| * |fourierCoeff ℝ gB S| :=
      Finset.sum_congr rfl fun S _ => abs_mul _ _
    rw [heq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (vecZero n))
      (fun S => |fourierCoeff ℝ gA S|) (fun S => |fourierCoeff ℝ gB S|)).trans (by
      have hA_eq : ∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ gA S| ^ 2 = α * (1 - α) := by
        simp_rw [sq_abs]; exact hsum_A
      have hB_eq : ∑ S ∈ Finset.univ.erase (vecZero n), |fourierCoeff ℝ gB S| ^ 2 = β * (1 - β) := by
        simp_rw [sq_abs]; exact hsum_B
      rw [hA_eq, hB_eq])
  have h1α : 1 - α ≤ 1 := by linarith
  have h1β : 1 - β ≤ 1 := by linarith
  have h1α_nn : 0 ≤ 1 - α := by linarith [fourierCoeff_boolZeroOne_zero_bounds A]
  have h1β_nn : 0 ≤ 1 - β := by linarith [fourierCoeff_boolZeroOne_zero_bounds B]
  have hrhs_le : (α * β) * (∑ S ∈ Finset.univ.erase (vecZero n),
      |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) ^ 2 ≤ (α * β) ^ 2 := by
    have h12 : (1 - α) * (1 - β) ≤ 1 := by
      have h1 : (1 - α) * (1 - β) ≤ 1 * 1 := mul_le_mul h1α h1β h1β_nn (by norm_num)
      linarith
    have hmul : α * (1 - α) * (β * (1 - β)) ≤ α * β := by
      calc
        α * (1 - α) * (β * (1 - β)) = (α * β) * ((1 - α) * (1 - β)) := by ring
        _ ≤ (α * β) * 1 := mul_le_mul_of_nonneg_left h12 (mul_pos hα hβ).le
        _ = α * β := mul_one _
    calc
      (α * β) * (∑ S ∈ Finset.univ.erase (vecZero n),
          |fourierCoeff ℝ gA S * fourierCoeff ℝ gB S|) ^ 2
          ≤ (α * β) * (α * (1 - α) * (β * (1 - β))) :=
            mul_le_mul_of_nonneg_left hcs_fin (mul_pos hα hβ).le
      _ ≤ (α * β) * (α * β) := mul_le_mul_of_nonneg_left hmul (mul_pos hα hβ).le
      _ = (α * β) ^ 2 := by ring
  linarith

/-- Simplified signature of `heavy_fourier_of_minority_rect` without redundant placeholder. -/
theorem heavy_fourier_of_minority_rect' {n : Nat} {f : Assignment n → Bool}
    (A B : Assignment n → Bool) (b₀ : Bool)
    (hmono : ∀ x y : Assignment n, A x = true → B y = true → f (vecXor x y) = b₀)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
    (hβ : 0 < fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n))
    (hmin : walshSignF ℝ b₀ * fourierCoeff ℝ (boolSign ℝ f) (vecZero n) ≤ 0) :
    ∃ S : Assignment n, S ≠ vecZero n ∧
      fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) *
        fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n) ≤
        fourierCoeff ℝ (boolSign ℝ f) S ^ 2 :=
  heavy_fourier_of_minority_rect A B b₀ hmono hα hβ (by norm_num) hmin

/-- **Largest-Rectangle Extraction (`max_rect_of_partition`):**
Every monochromatic rectangle partition `P` of `xorLift f` contains a monochromatic rectangle
`r ∈ P.parts` of density `α * β ≥ 1 / P.size` (`1 ≤ P.size * α * β`). -/
theorem max_rect_of_partition {n : Nat} {f : Assignment n → Bool}
    (P : MonoRectPartition (xorLift f)) :
    ∃ r ∈ P.parts,
      0 < fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) ∧
      0 < fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) ∧
      (1 : ℝ) ≤ (P.size : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) *
        fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) := by
  classical
  have hcov : ∀ x y : Assignment n,
      (1 : ℝ) ≤ (P.parts.map fun r =>
        if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0).sum := by
    intro x y
    obtain ⟨r₀, hr₀, hr₀m⟩ := P.covers x y
    have hr₀' : r₀.A x = true ∧ r₀.B y = true := by simpa [MonoRect.mem] using hr₀m
    have hgen : ∀ L : List (MonoRect (Assignment n) (Assignment n) Bool),
        r₀ ∈ L → (1 : ℝ) ≤ (L.map fun r => if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0).sum := by
      intro L hL
      induction L with
      | nil => cases hL
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hL with rfl | hmem
          · have hnn : 0 ≤ (as.map fun r =>
                if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0).sum := by
              apply List.sum_nonneg
              intro z hz
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
              split_ifs <;> norm_num
            simp only [hr₀', and_self, ite_true]; linarith
          · have h0 : 0 ≤ if a.A x = true ∧ a.B y = true then (1 : ℝ) else 0 := by
              split_ifs <;> norm_num
            linarith [ih hmem]
    exact hgen P.parts hr₀
  have hsum_cov : (2 ^ (2 * n) : ℝ) ≤
      (P.parts.map fun r =>
        (2 ^ (2 * n) : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) *
          fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n)).sum := by
    have hpair : ∀ r : MonoRect (Assignment n) (Assignment n) Bool,
        (2 ^ (2 * n) : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) *
          fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) =
        ∑ x : Assignment n, ∑ y : Assignment n,
          if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0 := by
      intro r
      dsimp only [fourierCoeff, boolZeroOne]
      simp only [walshCharF_zero_left, mul_one]
      have hpow : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero n (by norm_num)
      have h2n : (2 ^ (2 * n) : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by
        rw [two_mul, pow_add]
      have hfactor : (∑ x : Assignment n, if r.A x = true then (1 : ℝ) else 0) *
          (∑ y : Assignment n, if r.B y = true then (1 : ℝ) else 0) =
          ∑ x : Assignment n, ∑ y : Assignment n,
            if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : r.A x = true <;> by_cases hy : r.B y = true <;> simp [hx, hy]
      rw [h2n, ← hfactor]
      field_simp [hpow]
    have hswap : (P.parts.map fun r =>
        ∑ x : Assignment n, ∑ y : Assignment n,
          if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0).sum =
        ∑ x : Assignment n, ∑ y : Assignment n,
          (P.parts.map fun r => if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0).sum := by
      induction P.parts with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    have hle : (∑ _x : Assignment n, ∑ _y : Assignment n, (1 : ℝ)) ≤
        ∑ x : Assignment n, ∑ y : Assignment n,
          (P.parts.map fun r => if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0).sum :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hcov x y
    have hconst : (∑ _x : Assignment n, ∑ _y : Assignment n, (1 : ℝ)) = (2 ^ (2 * n) : ℝ) := by
      simp [two_mul, pow_add]
    calc
      (2 ^ (2 * n) : ℝ) = ∑ _x : Assignment n, ∑ _y : Assignment n, (1 : ℝ) := hconst.symm
      _ ≤ _ := hle
      _ = (P.parts.map fun r =>
            ∑ x : Assignment n, ∑ y : Assignment n,
              if r.A x = true ∧ r.B y = true then (1 : ℝ) else 0).sum := hswap.symm
      _ = _ := by
            congr 1
            exact List.map_congr_left fun r _ => (hpair r).symm
  have hPpos : (0 : ℝ) < P.parts.length := by
    by_contra h0
    have hl : P.parts.length = 0 := by
      have : (P.parts.length : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    have hle0 := hsum_cov
    rw [List.length_eq_zero_iff.mp hl] at hle0
    simp at hle0
    have : (0 : ℝ) < 2 ^ (2 * n) := by positivity
    linarith
  have hex : ∃ r ∈ P.parts,
      (2 ^ (2 * n) : ℝ) / P.parts.length ≤
      (2 ^ (2 * n) : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) *
        fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) := by
    by_contra hnone
    push Not at hnone
    have hsum_lt : ∀ L : List (MonoRect (Assignment n) (Assignment n) Bool),
        L ≠ [] →
        (∀ r ∈ L, (2 ^ (2 * n) : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) *
          fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) < (2 ^ (2 * n) : ℝ) / P.parts.length) →
        (L.map fun r => (2 ^ (2 * n) : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) *
          fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n)).sum <
          (L.length : ℝ) * ((2 ^ (2 * n) : ℝ) / P.parts.length) := by
      intro L hL hlt
      induction L with
      | nil => exact absurd rfl hL
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have ha := hlt a List.mem_cons_self
          by_cases has : as = []
          · subst has; simp; exact ha
          · have hih := ih has fun r hr => hlt r (List.mem_cons_of_mem a hr)
            linarith
    have hne_nil : P.parts ≠ [] := fun h => by rw [h] at hPpos; simp at hPpos
    have hlt_tot := hsum_lt P.parts hne_nil hnone
    have hcancel : (P.parts.length : ℝ) * ((2 ^ (2 * n) : ℝ) / P.parts.length) =
        (2 ^ (2 * n) : ℝ) := mul_div_cancel₀ _ hPpos.ne'
    linarith
  obtain ⟨r, hr_mem, hr_ge⟩ := hex
  have h2n_pos : (0 : ℝ) < (2 ^ (2 * n) : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ (P.parts.length : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) *
      fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) := by
    have hmul := mul_le_mul_of_nonneg_left hr_ge hPpos.le
    rw [mul_div_cancel₀ _ hPpos.ne'] at hmul
    nlinarith
  have hAnn : 0 ≤ fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) :=
    (fourierCoeff_boolZeroOne_zero_bounds r.A).1
  have hBnn : 0 ≤ fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) :=
    (fourierCoeff_boolZeroOne_zero_bounds r.B).1
  have hApos : 0 < fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) := by
    by_contra hle
    have h0 : fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero n) = 0 := le_antisymm (by linarith) hAnn
    rw [h0, mul_zero, zero_mul] at h1
    linarith
  have hBpos : 0 < fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) := by
    by_contra hle
    have h0 : fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero n) = 0 := le_antisymm (by linarith) hBnn
    rw [h0, mul_zero] at h1
    linarith
  exact ⟨r, hr_mem, hApos, hBpos, h1⟩

/-- **Pigeonhole Coset Containment in `A + B` (`coset_subset_sumset_of_dense_fibers`):**
If `A` and `B` have combined fiber size exceeding `|V| = 2 ^ dim V` on two cosets `x₀ + V` and
`y₀ + V`, then the entire affine coset `(x₀ ⊕ y₀) + V` is contained in `A + B`. -/
theorem coset_subset_sumset_of_dense_fibers {n : Nat} (A B : Assignment n → Bool)
    (V : LinearSubspace n) (x₀ y₀ : Assignment n)
    (hdense : 2 ^ subspaceDim V <
      (Finset.univ.filter fun u : Assignment (subspaceDim V) =>
        A (vecXor x₀ (subspaceEmbed V u)) = true).card +
      (Finset.univ.filter fun u : Assignment (subspaceDim V) =>
        B (vecXor y₀ (subspaceEmbed V u)) = true).card) :
    ∀ u : Assignment (subspaceDim V), ∃ x y : Assignment n,
      A x = true ∧ B y = true ∧
      vecXor x y = vecXor (vecXor x₀ y₀) (subspaceEmbed V u) := by
  classical
  intro u
  let S₁ : Finset (Assignment (subspaceDim V)) :=
    Finset.univ.filter fun v => A (vecXor x₀ (subspaceEmbed V v)) = true
  let S₂ : Finset (Assignment (subspaceDim V)) :=
    Finset.univ.filter fun v => B (vecXor y₀ (subspaceEmbed V (vecXor v u))) = true
  have hcard2 : S₂.card =
      (Finset.univ.filter fun w : Assignment (subspaceDim V) =>
        B (vecXor y₀ (subspaceEmbed V w)) = true).card := by
    refine Finset.card_bij (fun v _ => vecXor v u) ?_ ?_ ?_
    · intro v hv; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun z => vecXor z u) heq
      simpa using h
    · intro w hw
      refine ⟨vecXor w u, ?_, by simp⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simpa using hw
  have hgt : Fintype.card (Assignment (subspaceDim V)) < S₁.card + S₂.card := by
    rw [card_assignment, hcard2]
    exact hdense
  have hinter : (S₁ ∩ S₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hun := Finset.card_union_add_card_inter S₁ S₂
    rw [hemp, Finset.card_empty, Nat.add_zero] at hun
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (Assignment (subspaceDim V)) := Finset.card_le_univ _
    omega
  obtain ⟨v, hv⟩ := hinter
  have hv₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
  have hv₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  refine ⟨vecXor x₀ (subspaceEmbed V v), vecXor y₀ (subspaceEmbed V (vecXor v u)), hv₁, hv₂, ?_⟩
  rw [subspaceEmbed_xor]
  funext i
  dsimp only [vecXor]
  cases x₀ i <;> cases y₀ i <;> cases subspaceEmbed V v i <;> cases subspaceEmbed V u i <;> decide

/-- **Pigeonhole Monochromatic Coset (`const_coset_of_mono_dense_fibers`):**
When `A × B` is `b₀`-monochromatic for `xorLift f` and satisfies the density condition on
`x₀ + V` and `y₀ + V`, `f` is constant equal to `b₀` on `(x₀ ⊕ y₀) + V`. -/
theorem const_coset_of_mono_dense_fibers {n : Nat} {f : Assignment n → Bool}
    (A B : Assignment n → Bool) (b₀ : Bool)
    (hmono : ∀ x y : Assignment n, A x = true → B y = true → f (vecXor x y) = b₀)
    (V : LinearSubspace n) (x₀ y₀ : Assignment n)
    (hdense : 2 ^ subspaceDim V <
      (Finset.univ.filter fun u : Assignment (subspaceDim V) =>
        A (vecXor x₀ (subspaceEmbed V u)) = true).card +
      (Finset.univ.filter fun u : Assignment (subspaceDim V) =>
        B (vecXor y₀ (subspaceEmbed V u)) = true).card) :
    ∀ u : Assignment (subspaceDim V), restrictFn f V (vecXor x₀ y₀) u = b₀ := by
  intro u
  obtain ⟨x, y, hx, hy, hxy⟩ := coset_subset_sumset_of_dense_fibers A B V x₀ y₀ hdense u
  dsimp only [restrictFn]
  rw [← hxy]
  exact hmono x y hx hy

private noncomputable def xorSumFinset {n d : Nat} (T : Finset (Fin d))
    (r : Fin d → Assignment n) : Assignment n :=
  zmodToVec (∑ i ∈ T, vecZMod (r i))

private theorem vecZMod_xorSumFinset {n d : Nat} (T : Finset (Fin d))
    (r : Fin d → Assignment n) :
    vecZMod (xorSumFinset T r) = ∑ i ∈ T, vecZMod (r i) := by
  dsimp only [xorSumFinset]
  exact (vecZModEquiv n).right_inv _

private theorem prod_walshCharF_eq_xorSumFinset {n d : Nat} (T : Finset (Fin d))
    (r : Fin d → Assignment n) (x : Assignment n) :
    ∏ i ∈ T, walshCharF ℝ (r i) x = walshCharF ℝ (xorSumFinset T r) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [xorSumFinset]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, walshCharF_mul_left]
      have hvec : vecXor (r a) (xorSumFinset s r) = xorSumFinset (insert a s) r := by
        apply vecZMod_injective
        rw [vecZMod_xor, vecZMod_xorSumFinset, vecZMod_xorSumFinset, Finset.sum_insert ha]
      rw [hvec]

private theorem exp_half_sum_le_exp_sq_div_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have habs1 : |t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  have habs2 : |-t| ≤ 1 := by rwa [abs_neg]
  have hb1 := (abs_sub_le_iff.mp (Real.exp_bound habs1 (n := 4) (by decide))).1
  have hb2 := (abs_sub_le_iff.mp (Real.exp_bound habs2 (n := 4) (by decide))).1
  have hsum1 : ∑ m ∈ Finset.range 4, t ^ m / (Nat.factorial m : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [Nat.factorial]
  have hsum2 : ∑ m ∈ Finset.range 4, (-t) ^ m / (Nat.factorial m : ℝ) =
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [Nat.factorial]
    ring
  rw [hsum1, abs_of_nonneg ht0] at hb1
  rw [hsum2, abs_neg, abs_of_nonneg ht0] at hb2
  have hexp_avg : (Real.exp t + Real.exp (-t)) / 2 ≤
      1 + t ^ 2 / 2 + t ^ 4 * (5 / 96) := by
    have hrem : ((4 : Nat).succ : ℝ) / ((Nat.factorial 4 : ℝ) * ((4 : Nat) : ℝ)) = 5 / 96 := by
      norm_num [Nat.factorial]
    rw [hrem] at hb1 hb2
    linarith
  have hpoly : 1 + t ^ 2 / 2 + t ^ 4 * (5 / 96) ≤ 1 + t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 := by
    have h4 : 0 ≤ t ^ 4 := by positivity
    linarith
  have hlow : 1 + t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
    have hser := Real.sum_le_exp_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity) 3
    have h3 : ∑ i ∈ Finset.range 3, (t ^ 2 / 2) ^ i / (Nat.factorial i : ℝ) =
        1 + t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp [Nat.factorial]
    linarith
  exact hexp_avg.trans (hpoly.trans hlow)

/-- **Chang's Lemma on Linearly Independent Large Characters (`changs_lemma_indep`):**
For any `A : Assignment n → Bool` of density `α = 1_Â(0) > 0`, any `η ≥ 0`, and any
`𝔽₂`-linearly independent family `r : Fin d → Assignment n` with `|1_Â(r_i)| ≥ η α`,
we have `(d : ℝ) · η ^ 2 ≤ 2 · Real.log (1 / α)`. -/
theorem changs_lemma_indep {n d : Nat} (A : Assignment n → Bool) {η : ℝ} (hη : 0 ≤ η)
    (r : Fin d → Assignment n)
    (hlin : LinearIndependent (ZMod 2) (fun i => vecZMod (r i)))
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
    (hlarge : ∀ i : Fin d,
      η * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤
        |fourierCoeff ℝ (boolZeroOne ℝ A) (r i)|) :
    (d : ℝ) * η ^ 2 ≤ 2 * Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) := by
  let gA := boolZeroOne ℝ A
  let α := fourierCoeff ℝ gA (vecZero n)
  have hα_le : α ≤ 1 := (fourierCoeff_boolZeroOne_zero_bounds A).2
  have hlog_nn : 0 ≤ Real.log (1 / α) := by
    apply Real.log_nonneg
    rw [one_le_div hα]
    exact hα_le
  by_cases hd0 : d = 0
  · subst hd0; rw [Nat.cast_zero, zero_mul]; linarith
  by_cases hη0 : η = 0
  · subst hη0; rw [sq, zero_mul, mul_zero]; linarith
  have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
  have hηle1 : η ≤ 1 := by
    obtain ⟨i₀⟩ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    have habs : |fourierCoeff ℝ gA (r i₀)| ≤ α := by
      dsimp only [α, fourierCoeff]
      have hpos : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
      rw [abs_mul, abs_of_nonneg hpos]
      refine mul_le_mul_of_nonneg_left ?_ hpos
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      have hg_nn : 0 ≤ gA x := by dsimp only [gA, boolZeroOne]; cases A x <;> norm_num
      have hw : |walshCharF ℝ (r i₀) x| = 1 := by
        dsimp only [walshCharF, walshSignF]; cases f2Dot (r i₀) x <;> simp
      rw [abs_mul, abs_of_nonneg hg_nn, hw, mul_one, walshCharF_zero_left, mul_one]
    have hmul : η * α ≤ 1 * α := (hlarge i₀).trans (habs.trans (by rw [one_mul]))
    exact le_of_mul_le_mul_right hmul hα
  let σ : Fin d → ℝ := fun i => if 0 ≤ fourierCoeff ℝ gA (r i) then 1 else -1
  have hσ_abs : ∀ i, σ i * fourierCoeff ℝ gA (r i) = |fourierCoeff ℝ gA (r i)| := by
    intro i
    dsimp only [σ]
    by_cases h : 0 ≤ fourierCoeff ℝ gA (r i)
    · simp [h, abs_of_nonneg h]
    · have hneg : fourierCoeff ℝ gA (r i) < 0 := lt_of_not_ge h
      simp [h, abs_of_neg hneg]
  have hσ_sq : ∀ i, σ i ^ 2 = 1 := by
    intro i; dsimp only [σ]; split_ifs <;> norm_num
  let g : Assignment n → ℝ := fun x => ∑ i : Fin d, σ i * walshCharF ℝ (r i) x
  let μ : ℝ := (d : ℝ) * η
  have hmean_ge : μ * α ≤ (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * g x := by
    have hcalc : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * g x =
        ∑ i : Fin d, σ i * fourierCoeff ℝ gA (r i) := by
      have hs : ∀ x : Assignment n,
          gA x * g x = ∑ i : Fin d, σ i * (gA x * walshCharF ℝ (r i) x) := by
        intro x
        dsimp only [g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hs]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      dsimp only [fourierCoeff]
      ring
    rw [hcalc]
    have hsum : ∑ i : Fin d, (η * α) ≤ ∑ i : Fin d, σ i * fourierCoeff ℝ gA (r i) :=
      Finset.sum_le_sum fun i _ => by rw [hσ_abs i]; exact hlarge i
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    simpa [μ, mul_assoc] using hsum
  have hlower : α * Real.exp (η * μ) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * Real.exp (η * g x) := by
    have hpt : ∀ x : Assignment n,
        Real.exp (η * μ) * (gA x + η * (gA x * g x - μ * gA x)) ≤ gA x * Real.exp (η * g x) := by
      intro x
      have hg_nn : 0 ≤ gA x := by dsimp only [gA, boolZeroOne]; cases A x <;> norm_num
      have hex := Real.add_one_le_exp (η * (g x - μ))
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex (Real.exp_pos (η * μ)).le)
        hg_nn
      have hid1 : gA x * (Real.exp (η * μ) * Real.exp (η * (g x - μ))) = gA x * Real.exp (η * g x) := by
        rw [← Real.exp_add]
        congr 2
        ring
      have hid2 : gA x * (Real.exp (η * μ) * (η * (g x - μ) + 1)) =
          Real.exp (η * μ) * (gA x + η * (gA x * g x - μ * gA x)) := by ring
      linarith
    have hsum : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
        Real.exp (η * μ) * (gA x + η * (gA x * g x - μ * gA x)) ≤
        (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * Real.exp (η * g x) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    have hleft : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
        Real.exp (η * μ) * (gA x + η * (gA x * g x - μ * gA x)) =
        Real.exp (η * μ) * (α + η * (((2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * g x) - μ * α)) := by
      rw [← Finset.mul_sum]
      have hsplit : ∑ x : Assignment n, (gA x + η * (gA x * g x - μ * gA x)) =
          (∑ x : Assignment n, gA x) + η * ((∑ x : Assignment n, gA x * g x) -
            μ * ∑ x : Assignment n, gA x) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsplit]
      have hα_sum : α = (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x := by
        dsimp only [α, fourierCoeff]
        simp only [walshCharF_zero_left, mul_one]
      rw [hα_sum]
      ring
    rw [hleft] at hsum
    have hpos_rhs : α * Real.exp (η * μ) ≤
        Real.exp (η * μ) * (α + η * (((2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * g x) - μ * α)) := by
      have hnn : 0 ≤ η * (((2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * g x) - μ * α) :=
        mul_nonneg hη (by linarith)
      nlinarith [Real.exp_pos (η * μ)]
    exact hpos_rhs.trans hsum
  have hupper1 : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gA x * Real.exp (η * g x) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, Real.exp (η * g x) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    have hg_le : gA x ≤ 1 := by dsimp only [gA, boolZeroOne]; cases A x <;> norm_num
    exact mul_le_of_le_one_left (Real.exp_pos _).le hg_le
  let E : ℝ := (Real.exp η + Real.exp (-η)) / 2
  let O : ℝ := (Real.exp η - Real.exp (-η)) / 2
  have hexact : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, Real.exp (η * g x) = E ^ d := by
    have hprod_x : ∀ x : Assignment n,
        Real.exp (η * g x) = ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset,
          E ^ (Finset.univ \ T).card * (∏ i ∈ T, O * σ i) * walshCharF ℝ (xorSumFinset T r) x := by
      intro x
      dsimp only [g]
      rw [Finset.mul_sum, Real.exp_sum]
      have hterm : ∀ i : Fin d,
          Real.exp (η * (σ i * walshCharF ℝ (r i) x)) =
            (O * σ i * walshCharF ℝ (r i) x) + E := by
        intro i
        have hpm : σ i * walshCharF ℝ (r i) x = 1 ∨ σ i * walshCharF ℝ (r i) x = -1 := by
          dsimp only [σ, walshCharF, walshSignF]
          split_ifs <;> norm_num
        have hasso : O * σ i * walshCharF ℝ (r i) x = O * (σ i * walshCharF ℝ (r i) x) := by
          ring
        rw [hasso]
        rcases hpm with h1 | hm1
        · rw [h1]; dsimp only [E, O]; ring
        · rw [hm1]; dsimp only [E, O]; ring
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hfactor : ∏ i ∈ T, (O * σ i * walshCharF ℝ (r i) x) =
          (∏ i ∈ T, O * σ i) * ∏ i ∈ T, walshCharF ℝ (r i) x := Finset.prod_mul_distrib
      rw [Finset.prod_const, hfactor, prod_walshCharF_eq_xorSumFinset]
      ring
    simp_rw [hprod_x]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hfilt : ∀ T ∈ (Finset.univ : Finset (Fin d)).powerset,
        (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
          (E ^ (Finset.univ \ T).card * (∏ i ∈ T, O * σ i) * walshCharF ℝ (xorSumFinset T r) x) =
        if T = ∅ then E ^ d else 0 := by
      intro T _
      rw [← Finset.mul_sum, sum_walshCharF (by norm_num : (2 : ℝ) ≠ 0) n (xorSumFinset T r)]
      by_cases hT : T = ∅
      · subst hT
        have hz : xorSumFinset (∅ : Finset (Fin d)) r = vecZero n := by
          apply vecZMod_injective
          rw [vecZMod_xorSumFinset, Finset.sum_empty, vecZMod_zero]
        simp only [↓reduceIte, hz, Finset.sdiff_empty, Finset.card_fin, Finset.prod_empty, mul_one]
        have hpow : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero n (by norm_num)
        rw [← mul_assoc, mul_comm _ (E ^ d), mul_assoc, inv_mul_cancel₀ hpow, mul_one]
      · have hne0 : xorSumFinset T r ≠ vecZero n := by
          intro hzero
          have hvec : ∑ i ∈ T, (1 : ZMod 2) • vecZMod (r i) = 0 := by
            have := congrArg vecZMod hzero
            rw [vecZMod_xorSumFinset, vecZMod_zero] at this
            simpa using this
          have hzero_coeff := linearIndependent_iff'.mp hlin T (fun _ => (1 : ZMod 2)) hvec
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
          have h10 : (1 : ZMod 2) = 0 := hzero_coeff i hi
          exact one_ne_zero h10
        simp [hT, hne0]
    rw [Finset.sum_congr rfl fun T hT => hfilt T hT]
    simp
  have hE_le : E ≤ Real.exp (η ^ 2 / 2) := exp_half_sum_le_exp_sq_div_two hη hηle1
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    linarith [Real.exp_pos η, Real.exp_pos (-η)]
  have hEd : E ^ d ≤ Real.exp ((d : ℝ) * (η ^ 2 / 2)) := by
    calc
      E ^ d ≤ Real.exp (η ^ 2 / 2) ^ d := pow_le_pow_left₀ hE_nn hE_le d
      _ = Real.exp ((d : ℝ) * (η ^ 2 / 2)) := (Real.exp_nat_mul (η ^ 2 / 2) d).symm
  have hcomb : α * Real.exp ((d : ℝ) * η ^ 2) ≤ Real.exp ((d : ℝ) * (η ^ 2 / 2)) := by
    have hημ : η * μ = (d : ℝ) * η ^ 2 := by dsimp only [μ]; ring
    rw [← hημ]
    exact hlower.trans (hupper1.trans (hexact.le.trans hEd))
  have hdiv : Real.exp ((d : ℝ) * η ^ 2 / 2) ≤ 1 / α := by
    have hsplit : Real.exp ((d : ℝ) * η ^ 2) =
        Real.exp ((d : ℝ) * η ^ 2 / 2) * Real.exp ((d : ℝ) * η ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiv_arg : (d : ℝ) * (η ^ 2 / 2) = (d : ℝ) * η ^ 2 / 2 := by ring
    rw [hsplit, hdiv_arg] at hcomb
    have hepos : 0 < Real.exp ((d : ℝ) * η ^ 2 / 2) := Real.exp_pos _
    have h1 : α * Real.exp ((d : ℝ) * η ^ 2 / 2) ≤ 1 := by
      nlinarith
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hlog := Real.log_le_log (Real.exp_pos _) hdiv
  rw [Real.log_exp] at hlog
  linarith

/-- **Chang's Lemma on Finite Spectral Sets (`changs_lemma`):**
For any `A : Assignment n → Bool` of density `α > 0`, any `η ≥ 0`, and any `s : Finset (Assignment n)`
with `∀ S ∈ s, |1_Â(S)| ≥ η · α`,
`dim(span s) · η ^ 2 ≤ 2 · Real.log (1 / α)`. -/
theorem changs_lemma {n : Nat} (A : Assignment n → Bool) {η : ℝ} (hη : 0 ≤ η)
    (s : Finset (Assignment n))
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
    (hs : ∀ S ∈ s,
      η * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤
        |fourierCoeff ℝ (boolZeroOne ℝ A) S|) :
    (subspaceDim (Submodule.span (ZMod 2) ((s.image vecZMod : Finset (Fin n → ZMod 2)) :
        Set (Fin n → ZMod 2))) : ℝ) * η ^ 2 ≤
      2 * Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) := by
  classical
  let t : Set (Fin n → ZMod 2) := (s.image vecZMod : Finset (Fin n → ZMod 2))
  obtain ⟨b, hb_sub, hspan_eq, hlin⟩ := exists_linearIndependent (ZMod 2) t
  have hb_fin : b.Finite := (Finset.finite_toSet _).subset hb_sub
  let _ : Fintype b := hb_fin.fintype
  let d := Fintype.card b
  have hdim_eq : subspaceDim (Submodule.span (ZMod 2) t) = d := by
    dsimp only [subspaceDim]
    rw [← hspan_eq]
    have hcard := finrank_span_eq_card (R := ZMod 2) (M := Fin n → ZMod 2) hlin
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hcard
    simpa [d] using hcard
  let e : Fin d ≃ b := (Fintype.equivFin b).symm
  let r : Fin d → Assignment n := fun i => zmodToVec (e i).1
  have hr_vec : (fun i => vecZMod (r i)) = fun i => (e i).1 := by
    funext i
    dsimp only [r]
    exact vecZMod_zmodToVec _
  have hr_lin : LinearIndependent (ZMod 2) (fun i => vecZMod (r i)) := by
    rw [hr_vec]
    exact hlin.comp e e.injective
  have hr_mem : ∀ i : Fin d, r i ∈ s := by
    intro i
    have hmem_t : (e i).1 ∈ t := hb_sub (e i).2
    rw [Finset.mem_coe, Finset.mem_image] at hmem_t
    obtain ⟨S, hS, hSeq⟩ := hmem_t
    have hrS : r i = S := by
      apply vecZMod_injective
      dsimp only [r]
      rw [vecZMod_zmodToVec, hSeq]
    rwa [hrS]
  rw [hdim_eq]
  exact changs_lemma_indep A hη r hr_lin hα fun i => hs (r i) (hr_mem i)

private theorem conv4_pos_of_bogolyubov {n : Nat} (A : Assignment n → Bool)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
    (v : Assignment n)
    (hV : vecZMod v ∈ orthComp (Submodule.span (ZMod 2)
      (((Finset.univ.filter fun S : Assignment n =>
        S ≠ vecZero n ∧
        fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ^ 3 ≤
          fourierCoeff ℝ (boolZeroOne ℝ A) S ^ 2).image vecZMod :
        Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)))) :
    ∃ a₁ a₂ a₃ a₄ : Assignment n,
      A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
      vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v := by
  classical
  let gA := boolZeroOne ℝ A
  let α := fourierCoeff ℝ gA (vecZero n)
  let h := conv ℝ gA gA
  let h4 := conv ℝ h h
  have hval : ∀ S : Assignment n,
      fourierCoeff ℝ h4 S = fourierCoeff ℝ gA S ^ 4 := by
    intro S
    dsimp only [h4, h]
    rw [fourierCoeff_conv, fourierCoeff_conv]
    ring
  have hinv := fourier_inversion (by norm_num : (2 : ℝ) ≠ 0) h4 v
  simp_rw [hval] at hinv
  let Λ : Finset (Assignment n) :=
    Finset.univ.filter fun S : Assignment n =>
      S ≠ vecZero n ∧ α ^ 3 ≤ fourierCoeff ℝ gA S ^ 2
  have hchar_Λ : ∀ S ∈ Λ, walshCharF ℝ S v = 1 := by
    intro S hS
    have hSspan : vecZMod S ∈ Submodule.span (ZMod 2)
        ((Λ.image vecZMod : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem vecZMod hS))
    have hdot0 : dotProduct (vecZMod v) (vecZMod S) = 0 := hV (vecZMod S) hSspan
    have hdotf : f2Dot S v = false := by
      dsimp only [f2Dot]
      rw [dotProduct_comm, hdot0]
      decide
    simp [walshCharF, walshSignF, hdotf]
  let Λ0 : Finset (Assignment n) := insert (vecZero n) Λ
  let R : Finset (Assignment n) := Finset.univ \ Λ0
  have hpos_h4 : 0 < h4 v := by
    rw [hinv, ← Finset.sum_sdiff (Finset.subset_univ Λ0)]
    have hΛ0_sum : α ^ 4 ≤ ∑ S ∈ Λ0, fourierCoeff ℝ gA S ^ 4 * walshCharF ℝ S v := by
      have h0not : vecZero n ∉ Λ := by simp [Λ]
      rw [Finset.sum_insert h0not, walshCharF_zero_left, mul_one]
      have hΛ_nn : 0 ≤ ∑ S ∈ Λ, fourierCoeff ℝ gA S ^ 4 * walshCharF ℝ S v := by
        refine Finset.sum_nonneg fun S hS => ?_
        rw [hchar_Λ S hS, mul_one]
        positivity
      have hα4 : α ^ 4 = fourierCoeff ℝ gA (vecZero n) ^ 4 := rfl
      linarith
    have hR_bound : ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 * walshCharF ℝ S v > -(α ^ 4) := by
      have habs_R : ∑ S ∈ R, |fourierCoeff ℝ gA S ^ 4 * walshCharF ℝ S v| ≤
          ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 := by
        refine Finset.sum_le_sum fun S _ => ?_
        have hw : |walshCharF ℝ S v| = 1 := by
          dsimp only [walshCharF, walshSignF]; cases f2Dot S v <;> simp
        rw [abs_mul, hw, mul_one, abs_of_nonneg (by positivity)]
      have hR_lt : ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 < α ^ 4 := by
        by_cases hR0 : ∑ S ∈ R, fourierCoeff ℝ gA S ^ 2 = 0
        · have hR40 : ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 = 0 := by
            refine Finset.sum_eq_zero fun S hS => ?_
            have h20 : fourierCoeff ℝ gA S ^ 2 = 0 := by
              have hle := Finset.single_le_sum (fun x _ => sq_nonneg (fourierCoeff ℝ gA x)) hS
              exact le_antisymm (hle.trans hR0.le) (sq_nonneg _)
            have hc0 : fourierCoeff ℝ gA S = 0 := sq_eq_zero_iff.mp h20
            rw [hc0]; simp
          rw [hR40]
          positivity
        · have hR_pos : 0 < ∑ S ∈ R, fourierCoeff ℝ gA S ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hR0)
          have hsome : ∃ S ∈ R, 0 < fourierCoeff ℝ gA S ^ 2 := by
            by_contra hnone
            push Not at hnone
            have hz : ∑ S ∈ R, fourierCoeff ℝ gA S ^ 2 = 0 :=
              Finset.sum_eq_zero fun S hS => le_antisymm (hnone S hS) (sq_nonneg _)
            linarith
          obtain ⟨S₀, hS₀R, hS₀pos⟩ := hsome
          have hlt_pow3 : ∀ S ∈ R, fourierCoeff ℝ gA S ^ 2 < α ^ 3 := by
            intro S hS
            have hnotΛ0 : S ∉ Λ0 := (Finset.mem_sdiff.mp hS).2
            have hne0 : S ≠ vecZero n := fun h => hnotΛ0 (by rw [h]; exact Finset.mem_insert_self _ _)
            have hnotΛ : S ∉ Λ := fun h => hnotΛ0 (Finset.mem_insert_of_mem h)
            by_contra hge
            push Not at hge
            exact hnotΛ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne0, hge⟩)
          have h4_lt : ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 <
              α ^ 3 * ∑ S ∈ R, fourierCoeff ℝ gA S ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_lt_sum (fun S hS => ?_) ⟨S₀, hS₀R, ?_⟩
            · have hle3 := (hlt_pow3 S hS).le
              calc
                fourierCoeff ℝ gA S ^ 4 = fourierCoeff ℝ gA S ^ 2 * fourierCoeff ℝ gA S ^ 2 := by ring
                _ ≤ α ^ 3 * fourierCoeff ℝ gA S ^ 2 :=
                      mul_le_mul_of_nonneg_right hle3 (sq_nonneg _)
            · have hlt3 := hlt_pow3 S₀ hS₀R
              calc
                fourierCoeff ℝ gA S₀ ^ 4 = fourierCoeff ℝ gA S₀ ^ 2 * fourierCoeff ℝ gA S₀ ^ 2 := by ring
                _ < α ^ 3 * fourierCoeff ℝ gA S₀ ^ 2 :=
                      mul_lt_mul_of_pos_right hlt3 hS₀pos
          have hparse : ∑ S ∈ R, fourierCoeff ℝ gA S ^ 2 ≤ α * (1 - α) := by
            have hp := parseval_boolZeroOne (by norm_num : (2 : ℝ) ≠ 0) A
            have hsub : R ⊆ Finset.univ.erase (vecZero n) := by
              intro S hS
              have hnotΛ0 : S ∉ Λ0 := (Finset.mem_sdiff.mp hS).2
              exact Finset.mem_erase.mpr ⟨fun h => hnotΛ0 (by rw [h]; exact Finset.mem_insert_self _ _),
                Finset.mem_univ S⟩
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun S _ _ => sq_nonneg (fourierCoeff ℝ gA S))
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hp
            change α ^ 2 + ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2 = α at hp
            linarith
          have h1α : α ^ 3 * (α * (1 - α)) ≤ α ^ 4 := by
            have hα4 : α ^ 3 * (α * (1 - α)) = α ^ 4 * (1 - α) := by ring
            rw [hα4]
            nlinarith [pow_pos hα 4]
          have hα3nn : 0 ≤ α ^ 3 := by positivity
          calc
            ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 < α ^ 3 * ∑ S ∈ R, fourierCoeff ℝ gA S ^ 2 := h4_lt
            _ ≤ α ^ 3 * (α * (1 - α)) := mul_le_mul_of_nonneg_left hparse hα3nn
            _ ≤ α ^ 4 := h1α
      have hneg_R : -(∑ S ∈ R, fourierCoeff ℝ gA S ^ 4) ≤
          ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 * walshCharF ℝ S v := by
        have h1 := (abs_le.mp (Finset.abs_sum_le_sum_abs (fun S =>
          fourierCoeff ℝ gA S ^ 4 * walshCharF ℝ S v) R)).1
        linarith
      change -(α ^ 4) < ∑ S ∈ R, fourierCoeff ℝ gA S ^ 4 * walshCharF ℝ S v
      linarith
    have hsumR_eq : Finset.univ \ Λ0 = R := rfl
    rw [hsumR_eq]
    linarith
  have hsum_pos : 0 < ∑ x : Assignment n, ∑ y : Assignment n,
      (gA y * gA (vecXor y x)) *
      (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) := by
    dsimp only [h4, h, conv] at hpos_h4
    by_contra hnone
    have hle0 : ∑ x : Assignment n, ∑ y : Assignment n,
        (gA y * gA (vecXor y x)) *
        (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) ≤ 0 := by linarith
    have h0_le : 0 ≤ ∑ x : Assignment n, ∑ y : Assignment n,
        (gA y * gA (vecXor y x)) *
        (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) := by
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      have hg : ∀ w, 0 ≤ gA w := fun w => by dsimp only [gA, boolZeroOne]; cases A w <;> norm_num
      exact mul_nonneg (mul_nonneg (hg y) (hg _))
        (Finset.sum_nonneg fun z _ => mul_nonneg (hg z) (hg _))
    have heq0 : ∑ x : Assignment n, ∑ y : Assignment n,
        (gA y * gA (vecXor y x)) *
        (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) = 0 := le_antisymm hle0 h0_le
    have hh40 : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
        ((2 ^ n : ℝ)⁻¹ * ∑ y : Assignment n, gA y * gA (vecXor y x)) *
        ((2 ^ n : ℝ)⁻¹ * ∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) = 0 := by
      have hfactor : ∑ x : Assignment n,
          ((2 ^ n : ℝ)⁻¹ * ∑ y : Assignment n, gA y * gA (vecXor y x)) *
          ((2 ^ n : ℝ)⁻¹ * ∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) =
          ((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹) * ∑ x : Assignment n, ∑ y : Assignment n,
            (gA y * gA (vecXor y x)) *
            (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hstep : (∑ y : Assignment n, gA y * gA (vecXor y x)) *
            (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) =
            ∑ y : Assignment n, (gA y * gA (vecXor y x)) *
              (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) := Finset.sum_mul _ _ _
        rw [← hstep]
        ring
      rw [hfactor, heq0, mul_zero, mul_zero]
    linarith
  have hex : ∃ x y z : Assignment n,
      0 < (gA y * gA (vecXor y x)) * (gA z * gA (vecXor z (vecXor x v))) := by
    by_contra hnone
    push Not at hnone
    have heq0 : ∑ x : Assignment n, ∑ y : Assignment n,
        (gA y * gA (vecXor y x)) *
        (∑ z : Assignment n, gA z * gA (vecXor z (vecXor x v))) ≤ 0 := by
      refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_nonpos fun z _ => hnone x y z
    linarith
  obtain ⟨x, y, z, hpos_prod⟩ := hex
  have hg_true : ∀ w : Assignment n, 0 < gA w → A w = true := by
    intro w hw
    dsimp only [gA, boolZeroOne] at hw
    cases hAw : A w <;> simp [hAw] at hw
    rfl
  have hg_pos : ∀ a b c d : Assignment n,
      0 < (gA a * gA b) * (gA c * gA d) →
      A a = true ∧ A b = true ∧ A c = true ∧ A d = true := by
    intro a b c d hprod
    have hnn : ∀ w, 0 ≤ gA w := fun w => by dsimp only [gA, boolZeroOne]; cases A w <;> norm_num
    have ha : 0 < gA a := by
      by_contra h0; have : gA a = 0 := le_antisymm (by linarith) (hnn a)
      rw [this, zero_mul, zero_mul] at hprod; linarith
    have hb : 0 < gA b := by
      by_contra h0; have : gA b = 0 := le_antisymm (by linarith) (hnn b)
      rw [this, mul_zero, zero_mul] at hprod; linarith
    have hc : 0 < gA c := by
      by_contra h0; have : gA c = 0 := le_antisymm (by linarith) (hnn c)
      rw [this, zero_mul, mul_zero] at hprod; linarith
    have hd : 0 < gA d := by
      by_contra h0; have : gA d = 0 := le_antisymm (by linarith) (hnn d)
      rw [this, mul_zero, mul_zero] at hprod; linarith
    exact ⟨hg_true a ha, hg_true b hb, hg_true c hc, hg_true d hd⟩
  obtain ⟨hy, hyx, hz, hzxv⟩ := hg_pos y (vecXor y x) z (vecXor z (vecXor x v)) hpos_prod
  refine ⟨y, vecXor y x, z, vecXor z (vecXor x v), hy, hyx, hz, hzxv, ?_⟩
  funext i
  dsimp only [vecXor]
  cases y i <;> cases x i <;> cases z i <;> cases v i <;> decide

/-- **Unconditional Bogolyubov `2A + 2A` Subspace Containment (L₂ Parseval Bound):**
For any `A : Assignment n → Bool` of density `α = 1_Â(0) > 0`, there exists a linear subspace
`V : LinearSubspace n` contained in `2A + 2A` with `(codim V : ℝ) · α^2 ≤ 1 - α`. -/
theorem bogolyubov_subspace_2A2A {n : Nat} (A : Assignment n → Bool)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) :
    ∃ V : LinearSubspace n,
      (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
        A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
        vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
      (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ^ 2 ≤
        1 - fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) := by
  classical
  let gA := boolZeroOne ℝ A
  let α := fourierCoeff ℝ gA (vecZero n)
  let Λ : Finset (Assignment n) :=
    Finset.univ.filter fun S : Assignment n =>
      S ≠ vecZero n ∧ α ^ 3 ≤ fourierCoeff ℝ gA S ^ 2
  let W : LinearSubspace n :=
    Submodule.span (ZMod 2) ((Λ.image vecZMod : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))
  let V : LinearSubspace n := orthComp W
  refine ⟨V, fun v hv => conv4_pos_of_bogolyubov A hα v hv, ?_⟩
  have hcodim : subspaceCodim V ≤ Λ.card := by
    rw [← subspaceDim_orthComp V]
    have hWW : orthComp V = W := orthComp_orthComp W
    rw [hWW]
    dsimp only [subspaceDim, W]
    exact (finrank_span_finset_le_card (Λ.image vecZMod)).trans Finset.card_image_le
  have hsum_Λ : (Λ.card : ℝ) * α ^ 3 ≤ α * (1 - α) := by
    have h1 : (Λ.card : ℝ) * α ^ 3 ≤ ∑ S ∈ Λ, fourierCoeff ℝ gA S ^ 2 := by
      have hconst : (Λ.card : ℝ) * α ^ 3 = ∑ _S ∈ Λ, α ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2.2
    have h2 : ∑ S ∈ Λ, fourierCoeff ℝ gA S ^ 2 ≤ α * (1 - α) := by
      have hsub : Λ ⊆ Finset.univ.erase (vecZero n) := fun S hS =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ S⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun S _ _ => sq_nonneg (fourierCoeff ℝ gA S))
      have hp := parseval_boolZeroOne (by norm_num : (2 : ℝ) ≠ 0) A
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n))] at hp
      change α ^ 2 + ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2 = α at hp
      linarith
    exact h1.trans h2
  have hcodim_real : (subspaceCodim V : ℝ) ≤ (Λ.card : ℝ) := by exact_mod_cast hcodim
  have hα3 : (subspaceCodim V : ℝ) * α ^ 3 ≤ α * (1 - α) :=
    (mul_le_mul_of_nonneg_right hcodim_real (by positivity)).trans hsum_Λ
  have hmul : α * ((subspaceCodim V : ℝ) * α ^ 2) ≤ α * (1 - α) := by
    calc
      α * ((subspaceCodim V : ℝ) * α ^ 2) = (subspaceCodim V : ℝ) * α ^ 3 := by ring
      _ ≤ α * (1 - α) := hα3
  exact le_of_mul_le_mul_left hmul hα

/-- **Unconditional Chang–Bogolyubov `2A + 2A` Subspace Containment:**
Combining Bogolyubov's large-spectrum construction with Chang's Lemma yields a subspace
`V ⊆ 2A + 2A` with `(codim V : ℝ) · α ≤ 2 · Real.log (1 / α)`. -/
theorem bogolyubov_subspace_chang {n : Nat} (A : Assignment n → Bool)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) :
    ∃ V : LinearSubspace n,
      (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
        A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
        vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
      (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤
        2 * Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) := by
  classical
  let gA := boolZeroOne ℝ A
  let α := fourierCoeff ℝ gA (vecZero n)
  let Λ : Finset (Assignment n) :=
    Finset.univ.filter fun S : Assignment n =>
      S ≠ vecZero n ∧ α ^ 3 ≤ fourierCoeff ℝ gA S ^ 2
  let W : LinearSubspace n :=
    Submodule.span (ZMod 2) ((Λ.image vecZMod : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))
  let V : LinearSubspace n := orthComp W
  refine ⟨V, fun v hv => conv4_pos_of_bogolyubov A hα v hv, ?_⟩
  have hcodim : subspaceCodim V = subspaceDim W := by
    rw [← subspaceDim_orthComp V, orthComp_orthComp W]
  have hchang := changs_lemma A (Real.sqrt_nonneg α) Λ hα (fun S hS => by
    have hsq3 : α ^ 3 ≤ fourierCoeff ℝ gA S ^ 2 := (Finset.mem_filter.mp hS).2.2
    have hη_sq : (Real.sqrt α * α) ^ 2 ≤ |fourierCoeff ℝ gA S| ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα.le, sq_abs]
      calc
        α * α ^ 2 = α ^ 3 := by ring
        _ ≤ fourierCoeff ℝ gA S ^ 2 := hsq3
    have hle := sq_le_sq.mp hη_sq
    rwa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg α) hα.le), abs_abs] at hle)
  rw [hcodim]
  dsimp only [W]
  conv_lhs => rw [← Real.sq_sqrt hα.le]
  exact hchang

end PNP.HHLAffineSubspaceFourierCore

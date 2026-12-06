/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Span.Basic
import PNP.AHKChowRingAndBrandenIngletonCore
import PNP.CopyLemmaAndZhangYeungCore

/-!
# Group-Characterizable Entropy, Subspace-Rank Cones, & Constructive `Ingleton_4 = L_4` Core

This module formalizes linear subspace-rank cones `L_n`, Chan–Yeung (`'02`) group-characterizable
entropy regions `Υ_n`, the symmetric-group `S_5` Ingleton obstruction (`120 < 128`), and the
constructive `HRSV '00` / Matúš characterization `Ingleton_4 = L_4`:

1. **Subspace-Rank Cones `L_n` & Group-Characterizable Regions `Υ_n` (`Section 1`):**
   - Defines `subspaceRankVec`, `LinearEntropicRegion n` (`L_n^{lin}`), `SubspaceRankCone n` (`L_n`),
     and `GroupCharacterizableRegion n` (`Υ_n`).
   - Proves `LinearEntropicRegion n ⊆ GroupCharacterizableRegion n ⊆ EntropicRegion n` and
     `SubspaceRankCone n ⊆ AlmostEntropicCone n`, lifting Ingleton's inequality to `L_n`.
2. **Symmetric-Group `S_5` Witness (`120 < 128`) & `4`-Atom RV Witness (`Section 2`):**
   - Constructs four subgroups `G_A, G_B, G_C, G_D ≤ S_5` of orders `8, 8, 20, 6` with choice-free
     verification `s5_group_ingleton_violation_decide` (`□ = log₂(15/16) < 0`, `min ZY ≥ log₂(225/64)`).
   - Separates `L_4 ⊊ Υ_4` and certifies the `4`-atom binary AND/OR Ingleton violation.
3. **Constructive `Ingleton_4 = L_4` Theorem (`Section 3`):**
   - Proves `ingletonCone4_eq_subspaceRankCone4`: every `4`-variable polymatroid obeying all six
     Ingleton inequalities lies in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`, via a single-pass
     monotone peeling over explicit `ZMod 2` and `ZMod 3` subspace realizations.

## References & Prior Art

- Terence H. Chan and Raymond W. Yeung (`Chan–Yeung '02`), *IEEE Trans. Inf. Theory* 48(7):1992–1995
  (`doi:10.1109/TIT.2002.1013138`).
- Terence H. Chan (`Chan '03`), *IEEE Trans. Inf. Theory* 49(12):3261–3267
  (`doi:10.1109/tit.2003.820037`); (`Chan '07`), *ISIT 2007* (`doi:10.1109/ISIT.2007.4557275`);
  Terence H. Chan and Alex Grant (`Chan–Grant '08`), *IEEE Trans. Inf. Theory* 54(10):4470–4487
  (`doi:10.1109/TIT.2008.928963`).
- Daniel Hammer, Andrei Romashchenko, Alexander Shen, and Nikolai Vereshchagin (`HRSV '00`),
  *J. Comput. Syst. Sci.* 60(2):442–464 (`doi:10.1006/jcss.1999.1677`).
- Konstantin Makarychev, Yury Makarychev, Andrei Romashchenko, and Nikolai Vereshchagin
  (`MMRV '02`), *Commun. Inf. Syst.* 2(2):147–166 (`doi:10.4310/cis.2002.v2.n2.a3`).
- Prior Lean 4 information-theory and secret-sharing formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`Shearer.lean`, `Fano.lean`,
  `SecretSharing/*`) and `https://github.com/google-deepmind/formal-papers` (`ZhangYeung.lean`,
  `AlmostEntropic.lean`, commit `91adefe6`); non-duplicated contributions here include the
  subspace-rank and group-characterizable cones (`L_n ⊆ Υ_n`), the concrete `S_5` subgroup-lattice
  Ingleton witness (`120 < 128`), and the constructive `Ingleton_4 = L_4` characterization.
-/

set_option autoImplicit false

namespace PNP.GroupEntropySubspaceCore

open scoped BigOperators
open PNP.HypergraphEntropy
open PNP.AHKChowRingAndBrandenIngletonCore
open PNP.CopyLemmaAndZhangYeungCore

/-! ## Section 1: Subspace-Rank Cones `L_n` & Group-Characterizable Regions `Υ_n` -/

section SubspaceAndGroupCones

/-- Subspace-rank entropy vector `S ↦ finrank_F(⨆_{i ∈ S} W_i)` induced by `n` subspaces
`W : Fin n → Submodule F V` of a finite-dimensional vector space `V` over a division ring `F`. -/
noncomputable def subspaceRankVec {n : Nat} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) : EntropyVec n :=
  fun S => (Module.finrank F ↥(⨆ i ∈ S, W i) : ℝ)

/-- Union distributes over indexed subspace suprema `⨆ i ∈ S, W i`. -/
theorem iSup_union_submod {n : Nat} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (S T : Finset (Fin n)) :
    (⨆ i ∈ S ∪ T, W i) = (⨆ i ∈ S, W i) ⊔ (⨆ i ∈ T, W i) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases Finset.mem_union.mp hi with hS | hT
    · exact le_sup_of_le_left (le_biSup W hS)
    · exact le_sup_of_le_right (le_biSup W hT)
  · exact sup_le (iSup₂_le fun i hi => le_biSup W (Finset.mem_union_left T hi))
      (iSup₂_le fun i hi => le_biSup W (Finset.mem_union_right S hi))

/-- Every `subspaceRankVec W` over a finite-dimensional space over a division ring `F` satisfies
Ingleton's inequality `0 ≤ ingletonExpr (subspaceRankVec W) C D A B` on arbitrary subsets
`A, B, C, D ⊆ Fin n`. -/
theorem ingleton_ineq_subspaceRankVec {n : Nat} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V)
    (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr (subspaceRankVec W) C D A B := by
  let V₁ : Submodule F V := ⨆ i ∈ C, W i
  let V₂ : Submodule F V := ⨆ i ∈ D, W i
  let V₃ : Submodule F V := ⨆ i ∈ A, W i
  let V₄ : Submodule F V := ⨆ i ∈ B, W i
  have hing := ingleton_ineq_of_subspace_rank V₁ V₂ V₃ V₄
  have hingR :
      (Module.finrank F ↥V₁ : ℝ) + (Module.finrank F ↥V₂ : ℝ) +
        (Module.finrank F ↥(V₃ ⊔ V₄) : ℝ) + (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) : ℝ) +
        (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) : ℝ) ≤
      (Module.finrank F ↥(V₁ ⊔ V₂) : ℝ) + (Module.finrank F ↥(V₁ ⊔ V₃) : ℝ) +
        (Module.finrank F ↥(V₁ ⊔ V₄) : ℝ) + (Module.finrank F ↥(V₂ ⊔ V₃) : ℝ) +
        (Module.finrank F ↥(V₂ ⊔ V₄) : ℝ) := by
    exact_mod_cast hing
  unfold ingletonExpr condMutualInfo mutualInfo subspaceRankVec
  rw [iSup_union_submod W C A, iSup_union_submod W D A, iSup_union_submod W (C ∪ D) A,
    iSup_union_submod W C B, iSup_union_submod W D B, iSup_union_submod W (C ∪ D) B,
    iSup_union_submod W A B, iSup_union_submod W C D]
  change 0 ≤
    ((Module.finrank F ↥(V₁ ⊔ V₃) : ℝ) + (Module.finrank F ↥(V₂ ⊔ V₃) : ℝ) -
      (Module.finrank F ↥V₃ : ℝ) - (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) : ℝ)) +
    ((Module.finrank F ↥(V₁ ⊔ V₄) : ℝ) + (Module.finrank F ↥(V₂ ⊔ V₄) : ℝ) -
      (Module.finrank F ↥V₄ : ℝ) - (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) : ℝ)) +
    ((Module.finrank F ↥V₃ : ℝ) + (Module.finrank F ↥V₄ : ℝ) - (Module.finrank F ↥(V₃ ⊔ V₄) : ℝ)) -
    ((Module.finrank F ↥V₁ : ℝ) + (Module.finrank F ↥V₂ : ℝ) - (Module.finrank F ↥(V₁ ⊔ V₂) : ℝ))
  linarith

/-- Every `subspaceRankVec W` is a polymatroid (`subspaceRankVec W ∈ PolymatroidCone n`). -/
theorem subspaceRankVec_isPolymatroid {n : Nat} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    IsPolymatroid (subspaceRankVec W) where
  empty_eq := by
    unfold subspaceRankVec
    have hbot : (⨆ i ∈ (∅ : Finset (Fin n)), W i) = ⊥ := by simp
    rw [hbot]; simp
  mono hST := by
    unfold subspaceRankVec
    exact Nat.cast_le.mpr (Submodule.finrank_mono (iSup₂_le fun i hi => le_biSup W (hST hi)))
  submod S T := by
    unfold subspaceRankVec
    rw [iSup_union_submod]
    have hle : (⨆ i ∈ S ∩ T, W i) ≤ (⨆ i ∈ S, W i) ⊓ (⨆ i ∈ T, W i) :=
      iSup₂_le fun i hi =>
        le_inf (le_biSup W (Finset.mem_inter.mp hi).1) (le_biSup W (Finset.mem_inter.mp hi).2)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i ∈ S, W i) (⨆ i ∈ T, W i)
    have h2 := Submodule.finrank_mono hle
    have hnat : Module.finrank F ↥((⨆ i ∈ S, W i) ⊔ (⨆ i ∈ T, W i)) +
        Module.finrank F ↥(⨆ i ∈ S ∩ T, W i) ≤
        Module.finrank F ↥(⨆ i ∈ S, W i) + Module.finrank F ↥(⨆ i ∈ T, W i) := by omega
    exact_mod_cast hnat

/-- Finite-field **Linear Entropic Region** (`LinearEntropicRegion n`, `L_n^{lin}`): exact entropy
vectors `S ↦ log₂ |F| · finrank_F(⨆_{i ∈ S} W_i)` realized by finite-dimensional subspaces over a
finite field `F`. -/
def LinearEntropicRegion (n : Nat) : Set (EntropyVec n) :=
  { h | ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : Nat)
      (W : Fin n → Submodule F (Fin m → F)),
      h = fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S }

/-- Finite-field **Subspace-Rank Generator** predicate: `h = subspaceRankVec W` for subspaces
`W : Fin n → Submodule F (Fin m → F)` over some finite field `F`. -/
def IsFiniteFieldSubspaceRank {n : Nat} (h : EntropyVec n) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : Nat)
    (W : Fin n → Submodule F (Fin m → F)), h = subspaceRankVec W

/-- **Subspace-Rank Cone (`SubspaceRankCone n`, `L_n`):** the convex conic hull of finite-field
subspace-rank entropy vectors `subspaceRankVec W` (generated inductively by `0`, finite-field
subspace ranks, nonnegative scalar multiplication, and finite addition). -/
inductive SubspaceRankCone (n : Nat) : EntropyVec n → Prop
  | zero : SubspaceRankCone n (fun _ => 0)
  | of_subspace {h : EntropyVec n} : IsFiniteFieldSubspaceRank h → SubspaceRankCone n h
  | smul {c : ℝ} {h : EntropyVec n} : 0 ≤ c → SubspaceRankCone n h →
      SubspaceRankCone n (fun S => c * h S)
  | add {h₁ h₂ : EntropyVec n} : SubspaceRankCone n h₁ → SubspaceRankCone n h₂ →
      SubspaceRankCone n (fun S => h₁ S + h₂ S)

/-- Every vector in `LinearEntropicRegion n` lies in `SubspaceRankCone n`. -/
theorem linearEntropic_subset_subspaceRankCone {n : Nat} {h : EntropyVec n}
    (hh : h ∈ LinearEntropicRegion n) : SubspaceRankCone n h := by
  rcases hh with ⟨F, _, _, m, W, rfl⟩
  have h2le : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    exact_mod_cast this
  have hlog : 0 ≤ Real.logb 2 (Fintype.card F : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact SubspaceRankCone.smul hlog (SubspaceRankCone.of_subspace ⟨F, inferInstance, inferInstance, m, W, rfl⟩)

/-- Every vector in `SubspaceRankCone n` obeys Ingleton's inequality on all four subsets
`A, B, C, D ⊆ Fin n`. -/
theorem ingleton_ineq_subspaceRankCone {n : Nat} {h : EntropyVec n} (hh : SubspaceRankCone n h)
    (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr h C D A B := by
  induction hh with
  | zero => unfold ingletonExpr condMutualInfo mutualInfo; norm_num
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      exact ingleton_ineq_subspaceRankVec W A B C D
  | @smul c' h' hc _ ih =>
      have hsc : ingletonExpr (fun S => c' * h' S) C D A B = c' * ingletonExpr h' C D A B := by
        unfold ingletonExpr condMutualInfo mutualInfo; ring
      rw [hsc]; exact mul_nonneg hc ih
  | @add h₁ h₂ _ _ ih₁ ih₂ =>
      have had : ingletonExpr (fun S => h₁ S + h₂ S) C D A B =
          ingletonExpr h₁ C D A B + ingletonExpr h₂ C D A B := by
        unfold ingletonExpr condMutualInfo mutualInfo; ring
      rw [had]; linarith

/-- `SubspaceRankCone n` is closed under arbitrary subset-block pullbacks `pullbackVec h f`. -/
theorem subspaceRankCone_pullback {n m : Nat} (f : Fin m → Finset (Fin n)) {h : EntropyVec n}
    (hh : SubspaceRankCone n h) : SubspaceRankCone m (pullbackVec h f) := by
  induction hh with
  | zero => exact SubspaceRankCone.zero
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, d, W, rfl⟩
      refine SubspaceRankCone.of_subspace
        ⟨F, inferInstance, inferInstance, d, fun j => ⨆ i ∈ f j, W i, ?_⟩
      funext S; unfold pullbackVec subspaceRankVec
      congr 1
      refine congrArg (fun U : Submodule F (Fin d → F) => Module.finrank F ↥U) (le_antisymm ?_ ?_)
      · exact iSup₂_le fun i hi => by
          rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
          exact (le_biSup W hij).trans (le_biSup (fun j => ⨆ i ∈ f j, W i) hj)
      · exact iSup₂_le fun j hj => iSup₂_le fun i hij =>
          le_biSup W (Finset.mem_biUnion.mpr ⟨j, hj, hij⟩)
  | smul hc _ ih => exact SubspaceRankCone.smul hc ih
  | add _ _ ih₁ ih₂ => exact SubspaceRankCone.add ih₁ ih₂

/-- `SubspaceRankCone n` is closed under point-index pullbacks `S ↦ h (S.image f)`. -/
theorem subspaceRankCone_pullback_map {n m : Nat} (f : Fin m → Fin n) {h : EntropyVec n}
    (hh : SubspaceRankCone n h) : SubspaceRankCone m (fun S => h (S.image f)) := by
  have heq : (fun S : Finset (Fin m) => h (S.image f)) = pullbackVec h (fun j => {f j}) := by
    funext S; unfold pullbackVec; congr 1; ext i; simp [eq_comm]
  rw [heq]; exact subspaceRankCone_pullback (fun j => {f j}) hh

/-- **Group-Characterizable Entropy Vector (`groupEntVec G H`):**
for a finite group `G` and `n` subgroups `H : Fin n → Subgroup G`, maps each subset `S ⊆ Fin n` to
`log₂ |G : ⋂_{i ∈ S} H_i| = log₂ (|G| / |⋂_{i ∈ S} H_i|)` (Chan–Yeung `'02`). -/
noncomputable def groupEntVec {n : Nat} (G : Type) [Group G] [Fintype G]
    (H : Fin n → Subgroup G) : EntropyVec n :=
  fun S =>
    let K : Subgroup G := ⨅ i ∈ S, H i
    Real.logb 2 ((Fintype.card G : ℝ) / (Nat.card ↥K : ℝ))

/-- **Group-Characterizable Region (`GroupCharacterizableRegion n`, `Υ_n`):**
the set of all entropy vectors `groupEntVec G H` realized by finite groups `G` and subgroup
tuples `H : Fin n → Subgroup G`. -/
def GroupCharacterizableRegion (n : Nat) : Set (EntropyVec n) :=
  { h | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Fin n → Subgroup G),
      h = groupEntVec G H }

private lemma groupEntVec_eq_logb_index {n : Nat} (G : Type) [Group G] [Fintype G]
    (H : Fin n → Subgroup G) (S : Finset (Fin n)) :
    groupEntVec G H S = Real.logb 2 (((⨅ i ∈ S, H i : Subgroup G).index : Nat) : ℝ) := by
  unfold groupEntVec; dsimp only
  set K : Subgroup G := ⨅ i ∈ S, H i
  have hmul := Subgroup.card_mul_index K
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have hKpos : 0 < Nat.card ↥K := by
    have : Nonempty ↥K := ⟨⟨1, K.one_mem⟩⟩
    exact Nat.card_pos
  have hKne : (Nat.card ↥K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hdiv : (Fintype.card G : ℝ) / (Nat.card ↥K : ℝ) = (K.index : ℝ) := by
    rw [← hG, ← hmul, Nat.cast_mul, mul_div_cancel_left₀ _ hKne]
  rw [hdiv]

/-- **Linear-to-Group Embedding (`linearEntropic_subset_groupCharacterizable`):**
Every finite-field linear entropy vector `h ∈ LinearEntropicRegion n` is group-characterizable
(`h ∈ GroupCharacterizableRegion n`, i.e., `L_n^{lin} ⊆ Υ_n`), realized by the finite additive
group `G = Multiplicative (Fin m → F)` and dual annihilator subgroups `H_i = V_i^⊥`. -/
theorem linearEntropic_subset_groupCharacterizable {n : Nat} {h : EntropyVec n}
    (hh : h ∈ LinearEntropicRegion n) : h ∈ GroupCharacterizableRegion n := by
  classical
  rcases hh with ⟨F, _, _, m, W, rfl⟩
  let perp : Submodule F (Fin m → F) → Submodule F (Fin m → F) := fun U =>
    { carrier := { x | ∀ u ∈ U, (∑ j : Fin m, x j * u j) = 0 }
      add_mem' := fun hx hy u hu => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx u hu, hy u hu, add_zero]
      zero_mem' := fun u _ => by simp
      smul_mem' := fun c x hx u hu => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx u hu, mul_zero] }
  let toMulSub : Submodule F (Fin m → F) → Subgroup (Multiplicative (Fin m → F)) := fun U =>
    U.toAddSubgroup.toSubgroup
  refine ⟨Multiplicative (Fin m → F), inferInstance, inferInstance, fun i => toMulSub (perp (W i)), ?_⟩
  funext S
  rw [groupEntVec_eq_logb_index]
  let U : Submodule F (Fin m → F) := ⨆ i ∈ S, W i
  have hinf_eq : (⨅ i ∈ S, toMulSub (perp (W i))) = toMulSub (perp U) := by
    ext x
    simp only [Subgroup.mem_iInf]
    change (∀ i ∈ S, ∀ u ∈ W i, ∑ j : Fin m, Multiplicative.toAdd x j * u j = 0) ↔
      ∀ u ∈ U, ∑ j : Fin m, Multiplicative.toAdd x j * u j = 0
    constructor
    · intro hS u hu
      let K : Submodule F (Fin m → F) :=
        { carrier := { v | ∑ j : Fin m, Multiplicative.toAdd x j * v j = 0 }
          add_mem' := fun ha hb => by
            simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at ha hb ⊢
            rw [ha, hb, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c v hv => by
            simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hv ⊢
            have : (∑ j : Fin m, Multiplicative.toAdd x j * (c * v j)) =
                c * ∑ j : Fin m, Multiplicative.toAdd x j * v j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [this, hv, mul_zero] }
      have hUK : U ≤ K := iSup₂_le fun i hi v hv => hS i hi v hv
      exact hUK hu
    · intro hU i hi u hu; exact hU u (le_biSup W hi hu)
  rw [hinf_eq]
  -- Evaluate `finrank (perp U)` via the surjective evaluation linear map `evalU : (Fin m → F) →ₗ[F] (U →ₗ[F] F)`.
  let evalU : (Fin m → F) →ₗ[F] (U →ₗ[F] F) :=
    { toFun := fun x =>
        { toFun := fun u => ∑ j : Fin m, x j * u.1 j
          map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
      map_add' := fun x y => by
        ext u; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker evalU = perp U := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    rfl
  have hsurj : Function.Surjective evalU := by
    intro φ
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl U
    -- Extend `φ : U →ₗ[F] F` to `ψ : (Fin m → F) →ₗ[F] F` vanishing on `Q`.
    let e : (↥U × ↥Q) ≃ₗ[F] (Fin m → F) := Submodule.prodEquivOfIsCompl U Q hQ
    let ψ : (Fin m → F) →ₗ[F] F := (φ.comp (LinearMap.fst F ↥U ↥Q)).comp e.symm.toLinearMap
    refine ⟨fun j => ψ (Pi.single j 1), ?_⟩
    ext ⟨u, hu⟩
    change (∑ j : Fin m, ψ (Pi.single j 1) * u j) = φ ⟨u, hu⟩
    have hu_exp : u = ∑ j : Fin m, u j • (Pi.single j (1 : F) : Fin m → F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hψ_u : ψ u = ∑ j : Fin m, ψ (Pi.single j 1) * u j := by
      conv_lhs => rw [hu_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hψ_u]
    have he_u : e (⟨u, hu⟩, 0) = u := by
      change u + 0 = u; exact add_zero u
    have he_symm : e.symm u = (⟨u, hu⟩, 0) :=
      e.injective (by rw [LinearEquiv.apply_symm_apply, he_u])
    simp [ψ, he_symm]
  have hquot_equiv := LinearMap.quotKerEquivOfSurjective evalU hsurj
  have hfin_eq : Module.finrank F ((Fin m → F) ⧸ perp U) = Module.finrank F ↥U := by
    rw [← hker, LinearEquiv.finrank_eq hquot_equiv, Module.finrank_linearMap, Module.finrank_self,
      mul_one]
  have hindex_eq : (toMulSub (perp U)).index = (Fintype.card F) ^ (Module.finrank F ↥U) := by
    have hcard_mul := Subgroup.card_mul_index (toMulSub (perp U))
    have hG_card : Nat.card (Multiplicative (Fin m → F)) = (Fintype.card F) ^ m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
        Fintype.card_fun, Fintype.card_fin]
    have hK_card : Nat.card ↥(toMulSub (perp U)) = (Fintype.card F) ^ (Module.finrank F ↥(perp U)) := by
      have heq_t : Nat.card ↥(toMulSub (perp U)) = Nat.card ↥(perp U) :=
        Nat.card_congr
          { toFun := fun x => ⟨Multiplicative.toAdd x.1, x.2⟩
            invFun := fun x => ⟨Multiplicative.ofAdd x.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq_t, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := ↥(perp U))]
    have hsum_rk := Submodule.finrank_quotient_add_finrank (perp U)
    rw [hfin_eq, Module.finrank_pi, Fintype.card_fin] at hsum_rk
    have hFpos : 0 < (Fintype.card F) ^ (Module.finrank F ↥(perp U)) :=
      pow_pos Fintype.card_pos _
    rw [hK_card, hG_card] at hcard_mul
    have hpow_eq : Fintype.card F ^ m =
        Fintype.card F ^ Module.finrank F ↥(perp U) * Fintype.card F ^ Module.finrank F ↥U := by
      rw [← pow_add, add_comm, hsum_rk]
    rw [hpow_eq] at hcard_mul
    exact Nat.eq_of_mul_eq_mul_left hFpos hcard_mul
  rw [hindex_eq, Nat.cast_pow, Real.logb_pow]
  unfold subspaceRankVec; ring

/-- **Group-to-Entropic Embedding (`groupCharacterizable_subset_entropic`):**
Every group-characterizable entropy vector `h ∈ GroupCharacterizableRegion n` is genuinely entropic
(`h ∈ EntropicRegion n`, i.e., `Υ_n ⊆ Γ^*_n`), realized by the uniform distribution over `G` with
left-coset random variables `X_i(g) = g H_i` (Chan–Yeung `'02`). -/
theorem groupCharacterizable_subset_entropic {n : Nat} {h : EntropyVec n}
    (hh : h ∈ GroupCharacterizableRegion n) : h ∈ EntropicRegion n := by
  classical
  rcases hh with ⟨G, _, _, H, rfl⟩
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  let P : FinDist G :=
    { prob := fun _ => 1 / (Fintype.card G : ℝ)
      nonneg := fun _ => by positivity
      sum_one := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
        exact mul_inv_cancel₀ hGpos.ne' }
  let coset : Fin n → G → Finset G := fun i g =>
    Finset.univ.filter fun x => g⁻¹ * x ∈ H i
  let sys : FiniteRVSystem n :=
    { Ω := G
      instFintypeΩ := inferInstance
      instDecEqΩ := inferInstance
      dist := P
      Val := Finset G
      instFintypeVal := inferInstance
      instDecEqVal := inferInstance
      rv := coset }
  refine ⟨sys, ?_⟩
  funext S
  let K : Subgroup G := ⨅ i ∈ S, H i
  have hproj_iff : ∀ g₁ g₂ : G, sys.proj S g₁ = sys.proj S g₂ ↔ g₁⁻¹ * g₂ ∈ K := by
    intro g₁ g₂
    rw [FiniteRVSystem.proj_eq_iff]
    simp only [K, Subgroup.mem_iInf]
    constructor
    · intro hEq i hi
      have h1 : g₂ ∈ coset i g₂ := by simp [coset, (H i).one_mem]
      have hEq' : coset i g₁ = coset i g₂ := hEq i hi
      rw [← hEq'] at h1
      simpa [coset] using h1
    · intro hK i hi
      change coset i g₁ = coset i g₂
      ext x
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
      have h12 : g₁⁻¹ * g₂ ∈ H i := hK i hi
      constructor
      · intro h1x
        have : g₂⁻¹ * x = (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x) := by group
        rw [this]; exact (H i).mul_mem ((H i).inv_mem h12) h1x
      · intro h2x
        have : g₁⁻¹ * x = (g₁⁻¹ * g₂) * (g₂⁻¹ * x) := by group
        rw [this]; exact (H i).mul_mem h12 h2x
  have hquot_iff : ∀ g₁ g₂ : G,
      sys.proj S g₁ = sys.proj S g₂ ↔ (g₁ : G ⧸ K) = (g₂ : G ⧸ K) := fun g₁ g₂ => by
    rw [hproj_iff, QuotientGroup.eq]
  have hent_eq : entVec sys S = shannonEntropy (pushforwardDist P (fun g : G => (g : G ⧸ K))) :=
    shannonEntropy_pushforward_eq_of_iff P (sys.proj S) (fun g : G => (g : G ⧸ K)) hquot_iff
  rw [hent_eq, groupEntVec_eq_logb_index]
  have hfiber : ∀ q : G ⧸ K,
      (pushforwardDist P (fun g : G => (g : G ⧸ K))).prob q = 1 / (K.index : ℝ) := by
    intro q
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    unfold pushforwardDist; dsimp only
    have hflt : (Finset.univ.filter fun g : G => (g : G ⧸ K) = (g₀ : G ⧸ K)) =
        (Finset.univ : Finset ↥K).map
          ⟨fun k => g₀ * k.1, fun a b hab => Subtype.ext (mul_left_cancel hab)⟩ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      rw [QuotientGroup.eq]
      constructor
      · intro hmem
        refine ⟨⟨g₀⁻¹ * g, ?_⟩, ?_⟩
        · have : (g⁻¹ * g₀)⁻¹ = g₀⁻¹ * g := by group
          rw [← this]; exact K.inv_mem hmem
        · change g₀ * (g₀⁻¹ * g) = g; group
      · rintro ⟨⟨k, hk⟩, hgk⟩
        have hgk' : g₀ * k = g := hgk
        rw [← hgk']
        have : (g₀ * k)⁻¹ * g₀ = k⁻¹ := by group
        rw [this]; exact K.inv_mem hk
    rw [hflt, Finset.sum_const, Finset.card_map, Finset.card_univ, nsmul_eq_mul]
    have hmul := Subgroup.card_mul_index K
    have hKpos : 0 < Fintype.card ↥K := Fintype.card_pos
    have hmulR : (Fintype.card ↥K : ℝ) * (K.index : ℝ) = (Fintype.card G : ℝ) := by
      have h1 : Fintype.card ↥K * K.index = Fintype.card G := by
        simpa [Nat.card_eq_fintype_card] using hmul
      exact_mod_cast h1
    have hidx_pos : (0 : ℝ) < (K.index : ℝ) := by
      have : 0 < K.index := Subgroup.index_ne_zero_of_finite.bot_lt
      exact_mod_cast this
    have hKne : (Fintype.card ↥K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
    change (Fintype.card ↥K : ℝ) * (1 / (Fintype.card G : ℝ)) = 1 / (K.index : ℝ)
    rw [← hmulR]; field_simp [hKne, hidx_pos.ne']
  unfold shannonEntropy
  simp only [hfiber]
  have hcard_q : Fintype.card (G ⧸ K) = K.index := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  have hidx_pos : (0 : ℝ) < (K.index : ℝ) := by
    have : 0 < K.index := Subgroup.index_ne_zero_of_finite.bot_lt
    exact_mod_cast this
  rw [Finset.sum_const, Finset.card_univ, hcard_q, nsmul_eq_mul,
    Real.logb_div (by norm_num) hidx_pos.ne', Real.logb_one]
  field_simp [hidx_pos.ne']; ring

/-- **Subspace-Rank Cone Inclusion (`subspaceRankCone_subset_almostEntropic`):**
Every vector in `SubspaceRankCone n` (`L_n`) lies in `AlmostEntropicCone n` (`closure(Γ^*_n)`). -/
theorem subspaceRankCone_subset_almostEntropic {n : Nat} {h : EntropyVec n}
    (hh : SubspaceRankCone n h) : h ∈ AlmostEntropicCone n := by
  induction hh with
  | zero => exact entropicRegion_subset_almostEntropic n (zero_mem_entropicRegion n)
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      have hlin : (fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S) ∈
          LinearEntropicRegion n := ⟨F, inferInstance, inferInstance, m, W, rfl⟩
      have hgrp := linearEntropic_subset_groupCharacterizable hlin
      have hent := groupCharacterizable_subset_entropic hgrp
      have halm := entropicRegion_subset_almostEntropic n hent
      have h2le : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
        have : 2 ≤ Fintype.card F := Fintype.one_lt_card
        exact_mod_cast this
      have hlog_pos : 0 < Real.logb 2 (Fintype.card F : ℝ) :=
        Real.logb_pos (by norm_num) (by linarith)
      have hinv := smul_mem_almostEntropic halm (inv_nonneg.mpr hlog_pos.le)
      have heq : (fun S => (Real.logb 2 (Fintype.card F : ℝ))⁻¹ *
          (Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S)) = subspaceRankVec W := by
        funext S; field_simp [hlog_pos.ne']
      exact heq ▸ hinv
  | smul hc _ ih => exact smul_mem_almostEntropic ih hc
  | add _ _ ih₁ ih₂ => exact add_mem_almostEntropic ih₁ ih₂

end SubspaceAndGroupCones

/-! ## Section 2: `S_5` Subgroup Witness (`120 < 128`) & `4`-Atom RV Ingleton Witness -/

section S5AndFourAtomWitnesses

/-- Computable representation of a map `Fin 5 → Fin 5` for fast kernel reduction over `S_5`. -/
structure Perm5 where
  -- Image of `0`.
  p0 : Fin 5
  -- Image of `1`.
  p1 : Fin 5
  -- Image of `2`.
  p2 : Fin 5
  -- Image of `3`.
  p3 : Fin 5
  -- Image of `4`.
  p4 : Fin 5
  deriving DecidableEq

/-- Evaluate a `Perm5` on `i : Fin 5`. -/
def Perm5.apply (p : Perm5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p.p0
  | ⟨1, _⟩ => p.p1
  | ⟨2, _⟩ => p.p2
  | ⟨3, _⟩ => p.p3
  | ⟨4, _⟩ => p.p4

/-- Composition of two `Perm5` maps (`(p.comp q).apply i = p.apply (q.apply i)`). -/
def Perm5.comp (p q : Perm5) : Perm5 :=
  ⟨p.apply q.p0, p.apply q.p1, p.apply q.p2, p.apply q.p3, p.apply q.p4⟩

/-- Identity `Perm5`. -/
def Perm5.id : Perm5 := ⟨0, 1, 2, 3, 4⟩

/-- Parity (even-permutation test) of a `Perm5` via inversion count mod `2`. -/
def Perm5.isEven (p : Perm5) : Bool :=
  let inv :=
    (if p.p0.1 > p.p1.1 then 1 else 0) + (if p.p0.1 > p.p2.1 then 1 else 0) +
    (if p.p0.1 > p.p3.1 then 1 else 0) + (if p.p0.1 > p.p4.1 then 1 else 0) +
    (if p.p1.1 > p.p2.1 then 1 else 0) + (if p.p1.1 > p.p3.1 then 1 else 0) +
    (if p.p1.1 > p.p4.1 then 1 else 0) + (if p.p2.1 > p.p3.1 then 1 else 0) +
    (if p.p2.1 > p.p4.1 then 1 else 0) + (if p.p3.1 > p.p4.1 then 1 else 0)
  inv % 2 == 0

private def perm5Insert (x : Fin 5) : List (List (Fin 5)) → List (List (Fin 5))
  | [] => []
  | l :: ls =>
      let rec ins : List (Fin 5) → List (List (Fin 5))
        | [] => [[x]]
        | y :: ys => (x :: y :: ys) :: (ins ys).map (y :: ·)
      ins l ++ perm5Insert x ls

private def allPerms5List : List (List (Fin 5)) :=
  perm5Insert 0 (perm5Insert 1 (perm5Insert 2 (perm5Insert 3 [[4]])))

/-- Explicit `120`-element list of all permutations in `S_5` as `Perm5` values. -/
def s5AllPerms : List Perm5 :=
  allPerms5List.filterMap fun l =>
    match l with
    | [a, b, c, d, e] => some ⟨a, b, c, d, e⟩
    | _ => none

private def pairEq (a b c d : Fin 5) : Bool :=
  (a == c && b == d) || (a == d && b == c)

/-- Decidable membership predicate for the `D_8` subgroup `G_A ≤ S_5` (`|G_A| = 8`):
fixes `3` and preserves the partition `{{0, 1}, {2, 4}}`. -/
def s5MemA (p : Perm5) : Bool :=
  p.p3 == 3 && (pairEq p.p0 p.p1 0 1 || pairEq p.p0 p.p1 2 4)

/-- Decidable membership predicate for the `D_8` subgroup `G_B ≤ S_5` (`|G_B| = 8`):
fixes `4` and preserves the partition `{{0, 3}, {1, 2}}`. -/
def s5MemB (p : Perm5) : Bool :=
  p.p4 == 4 && (pairEq p.p0 p.p3 0 3 || pairEq p.p0 p.p3 1 2)

/-- Decidable membership predicate for the affine group `G_C = AGL(1, 5) ≤ S_5` (`|G_C| = 20`):
maps `x ↦ a x + b (mod 5)` with `a ∈ {1, 2, 3, 4}`, `b ∈ {0, 1, 2, 3, 4}`. -/
def s5MemC (p : Perm5) : Bool :=
  let b := p.p0.1
  let a := (p.p1.1 + 5 - b) % 5
  a != 0 &&
    p.p2.1 == (2 * a + b) % 5 &&
    p.p3.1 == (3 * a + b) % 5 &&
    p.p4.1 == (4 * a + b) % 5

/-- Decidable membership predicate for the `S_3 ↪ A_5` subgroup `G_D ≤ S_5` (`|G_D| = 6`):
even permutations preserving `{0, 2}`. -/
def s5MemD (p : Perm5) : Bool :=
  p.isEven && pairEq p.p0 p.p2 0 2

private def s5SubgroupClosed (mem : Perm5 → Bool) : Bool :=
  let elems := s5AllPerms.filter mem
  mem Perm5.id &&
    elems.all fun x => elems.all fun y => mem (x.comp y)

private def s5InterOrder (mask : Nat) : Nat :=
  (s5AllPerms.filter fun p =>
    (if mask % 2 == 1 then s5MemA p else true) &&
    (if (mask / 2) % 2 == 1 then s5MemB p else true) &&
    (if (mask / 4) % 2 == 1 then s5MemC p else true) &&
    (if (mask / 8) % 2 == 1 then s5MemD p else true)).length

private def s5ZYRatioCheck : Bool :=
  let ords : List Nat := (List.range 16).map s5InterOrder
  let ord (m : Nat) : Nat := ords.getD m 1
  let perms4 : List (Nat × Nat × Nat × Nat) :=
    [(1,2,4,8),(1,2,8,4),(1,4,2,8),(1,4,8,2),(1,8,2,4),(1,8,4,2),
     (2,1,4,8),(2,1,8,4),(2,4,1,8),(2,4,8,1),(2,8,1,4),(2,8,4,1),
     (4,1,2,8),(4,1,8,2),(4,2,1,8),(4,2,8,1),(4,8,1,2),(4,8,2,1),
     (8,1,2,4),(8,1,4,2),(8,2,1,4),(8,2,4,1),(8,4,1,2),(8,4,2,1)]
  perms4.all fun (a, b, c, d) =>
    let num := ord a * ord c ^ 2 * ord d ^ 2 * ord (a + b) * ord (a + c + d) ^ 4 * ord (b + c + d)
    let den := ord (a + c) ^ 3 * ord (a + d) ^ 3 * ord (b + c) * ord (b + d) * ord (c + d) ^ 3
    decide (64 * num ≥ 225 * den)

private theorem s5_card_nodup_decide : s5AllPerms.length = 120 ∧ s5AllPerms.Nodup := by decide
private theorem s5_closedA_decide : s5SubgroupClosed s5MemA = true := by decide
private theorem s5_closedB_decide : s5SubgroupClosed s5MemB = true := by decide
private theorem s5_closedC_decide : s5SubgroupClosed s5MemC = true := by decide
private theorem s5_closedD_decide : s5SubgroupClosed s5MemD = true := by decide
private theorem s5_ord_0 : s5InterOrder 0 = 120 := by decide
private theorem s5_ord_1 : s5InterOrder 1 = 8 := by decide
private theorem s5_ord_2 : s5InterOrder 2 = 8 := by decide
private theorem s5_ord_3 : s5InterOrder 3 = 1 := by decide
private theorem s5_ord_4 : s5InterOrder 4 = 20 := by decide
private theorem s5_ord_5 : s5InterOrder 5 = 4 := by decide
private theorem s5_ord_6 : s5InterOrder 6 = 4 := by decide
private theorem s5_ord_7 : s5InterOrder 7 = 1 := by decide
private theorem s5_ord_8 : s5InterOrder 8 = 6 := by decide
private theorem s5_ord_9 : s5InterOrder 9 = 2 := by decide
private theorem s5_ord_10 : s5InterOrder 10 = 2 := by decide
private theorem s5_ord_11 : s5InterOrder 11 = 1 := by decide
private theorem s5_ord_12 : s5InterOrder 12 = 2 := by decide
private theorem s5_ord_13 : s5InterOrder 13 = 1 := by decide
private theorem s5_ord_14 : s5InterOrder 14 = 1 := by decide
private theorem s5_ord_15 : s5InterOrder 15 = 1 := by decide
private theorem s5_orders_decide :
    (List.range 16).map s5InterOrder =
      [120, 8, 8, 1, 20, 4, 4, 1, 6, 2, 2, 1, 2, 1, 1, 1] := by
  change [s5InterOrder 0, s5InterOrder 1, s5InterOrder 2, s5InterOrder 3,
    s5InterOrder 4, s5InterOrder 5, s5InterOrder 6, s5InterOrder 7,
    s5InterOrder 8, s5InterOrder 9, s5InterOrder 10, s5InterOrder 11,
    s5InterOrder 12, s5InterOrder 13, s5InterOrder 14, s5InterOrder 15] = _
  rw [s5_ord_0, s5_ord_1, s5_ord_2, s5_ord_3, s5_ord_4, s5_ord_5, s5_ord_6, s5_ord_7,
    s5_ord_8, s5_ord_9, s5_ord_10, s5_ord_11, s5_ord_12, s5_ord_13, s5_ord_14, s5_ord_15]
private theorem s5_ing_ratios_decide :
    (s5InterOrder 13 * s5InterOrder 14 * s5InterOrder 3 * s5InterOrder 4 * s5InterOrder 8 = 120) ∧
    (s5InterOrder 5 * s5InterOrder 9 * s5InterOrder 6 * s5InterOrder 10 * s5InterOrder 12 = 128) := by
  rw [s5_ord_13, s5_ord_14, s5_ord_3, s5_ord_4, s5_ord_8,
    s5_ord_5, s5_ord_9, s5_ord_6, s5_ord_10, s5_ord_12]
  decide
private theorem s5_zy_check_decide : s5ZYRatioCheck = true := by
  unfold s5ZYRatioCheck
  rw [s5_orders_decide]
  decide

/-- **Choice-Free `decide` Witness #2 (`s5_group_ingleton_violation_decide`):**
Purely computable verification over all `120` permutations of `S_5` certifying:
1. `|S_5| = 120` and all four predicates `G_A, G_B, G_C, G_D` are closed subgroups of orders
   `8, 8, 20, 6`;
2. Exact `16`-subset intersection lattice `{120, 8, 8, 1, 20, 4, 4, 1, 6, 2, 2, 1, 2, 1, 1, 1}`;
3. Strict Ingleton violation ratio `120 < 128` (`□(C, D; A, B) = log₂(15/16) < 0`);
4. Every one of the `24` permutations of Zhang–Yeung satisfies `num / den ≥ 225 / 64 > 1`
   (`ZY ≥ log₂(225/64) > 0`). -/
theorem s5_group_ingleton_violation_decide :
    s5AllPerms.length = 120 ∧
    s5AllPerms.Nodup ∧
    s5SubgroupClosed s5MemA = true ∧
    s5SubgroupClosed s5MemB = true ∧
    s5SubgroupClosed s5MemC = true ∧
    s5SubgroupClosed s5MemD = true ∧
    (List.range 16).map s5InterOrder =
      [120, 8, 8, 1, 20, 4, 4, 1, 6, 2, 2, 1, 2, 1, 1, 1] ∧
    (s5InterOrder 13 * s5InterOrder 14 * s5InterOrder 3 * s5InterOrder 4 * s5InterOrder 8 = 120) ∧
    (s5InterOrder 5 * s5InterOrder 9 * s5InterOrder 6 * s5InterOrder 10 * s5InterOrder 12 = 128) ∧
    s5ZYRatioCheck = true :=
  ⟨s5_card_nodup_decide.1, s5_card_nodup_decide.2, s5_closedA_decide, s5_closedB_decide,
   s5_closedC_decide, s5_closedD_decide, s5_orders_decide,
   s5_ing_ratios_decide.1, s5_ing_ratios_decide.2, s5_zy_check_decide⟩

private def toPerm5 (p : Equiv.Perm (Fin 5)) : Perm5 :=
  ⟨p 0, p 1, p 2, p 3, p 4⟩

private lemma toPerm5_apply (p : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (toPerm5 p).apply i = p i := by
  fin_cases i <;> rfl

private lemma toPerm5_comp (p q : Equiv.Perm (Fin 5)) :
    toPerm5 (p * q) = (toPerm5 p).comp (toPerm5 q) := by
  unfold toPerm5 Perm5.comp
  simp only [Equiv.Perm.mul_apply]
  congr 1 <;> exact (toPerm5_apply p _).symm

private lemma toPerm5_id : toPerm5 (1 : Equiv.Perm (Fin 5)) = Perm5.id := rfl

private lemma toPerm5_injective : Function.Injective toPerm5 := by
  intro p q h
  ext i
  have h1 := congrArg (fun r => r.apply i) h
  rw [toPerm5_apply p i, toPerm5_apply q i] at h1
  exact congrArg Fin.val h1

private lemma toPerm5_mem_s5AllPerms (p : Equiv.Perm (Fin 5)) : toPerm5 p ∈ s5AllPerms := by
  have hbij : s5AllPerms.all (fun r =>
      decide (r.p0 ≠ r.p1 ∧ r.p0 ≠ r.p2 ∧ r.p0 ≠ r.p3 ∧ r.p0 ≠ r.p4 ∧
        r.p1 ≠ r.p2 ∧ r.p1 ≠ r.p3 ∧ r.p1 ≠ r.p4 ∧
        r.p2 ≠ r.p3 ∧ r.p2 ≠ r.p4 ∧ r.p3 ≠ r.p4)) = true := by decide
  have hcard_img : (Finset.univ.image toPerm5).card = 120 := by
    rw [Finset.card_image_of_injective _ toPerm5_injective, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hsub : s5AllPerms.toFinset ⊆ Finset.univ.image toPerm5 := by
    intro r hr
    rw [List.mem_toFinset] at hr
    rw [List.all_eq_true] at hbij
    have hne := decide_eq_true_eq.mp (hbij r hr)
    rcases hne with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    have hinj : Function.Injective r.apply := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Perm5.apply] at hij <;>
        first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
    let e : Equiv.Perm (Fin 5) := Equiv.ofBijective r.apply (Finite.injective_iff_bijective.mp hinj)
    refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
    cases r; rfl
  have heq : s5AllPerms.toFinset = Finset.univ.image toPerm5 := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [List.toFinset_card_of_nodup s5_group_ingleton_violation_decide.2.1,
      s5_group_ingleton_violation_decide.1, hcard_img]
  rw [← List.mem_toFinset, heq]
  exact Finset.mem_image_of_mem toPerm5 (Finset.mem_univ p)

private def subgroupOfPerm5Pred (mem : Perm5 → Bool) (hclosed : s5SubgroupClosed mem = true) :
    Subgroup (Equiv.Perm (Fin 5)) := by
  have hc := hclosed
  unfold s5SubgroupClosed at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter] at hc
  have hone : mem Perm5.id = true := hc.1
  have hmul : ∀ p q : Equiv.Perm (Fin 5), mem (toPerm5 p) = true → mem (toPerm5 q) = true →
      mem (toPerm5 (p * q)) = true := fun p q hp hq => by
    rw [toPerm5_comp]
    exact hc.2 _ ⟨toPerm5_mem_s5AllPerms p, hp⟩ _ ⟨toPerm5_mem_s5AllPerms q, hq⟩
  have hpow : ∀ (p : Equiv.Perm (Fin 5)) (k : Nat), mem (toPerm5 p) = true →
      mem (toPerm5 (p ^ k)) = true := by
    intro p k hp
    induction k with
    | zero => simpa [toPerm5_id] using hone
    | succ k ih => rw [pow_succ]; exact hmul (p ^ k) p ih hp
  have hinv : ∀ p : Equiv.Perm (Fin 5), mem (toPerm5 p) = true →
      mem (toPerm5 p⁻¹) = true := by
    intro p hp
    have hord : p ^ Fintype.card (Equiv.Perm (Fin 5)) = 1 := pow_card_eq_one
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin 5)) := Fintype.card_pos
    have hpeq : p⁻¹ = p ^ (Fintype.card (Equiv.Perm (Fin 5)) - 1) := by
      apply mul_left_cancel (a := p)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, hord]
    rw [hpeq]
    exact hpow p _ hp
  exact
    { carrier := { p | mem (toPerm5 p) = true }
      one_mem' := by simpa [toPerm5_id] using hone
      mul_mem' := fun hp hq => hmul _ _ hp hq
      inv_mem' := fun hp => hinv _ hp }

/-- Concrete subgroup tuple `(G_A, G_B, G_C, G_D)` inside `Equiv.Perm (Fin 5)` witnessing the
strict separation `L_4 ⊊ Υ_4` (`□(C, D; A, B) = log₂(15/16) < 0`). -/
def s5Subgroups : Fin 4 → Subgroup (Equiv.Perm (Fin 5))
  | ⟨0, _⟩ => subgroupOfPerm5Pred s5MemA s5_group_ingleton_violation_decide.2.2.1
  | ⟨1, _⟩ => subgroupOfPerm5Pred s5MemB s5_group_ingleton_violation_decide.2.2.2.1
  | ⟨2, _⟩ => subgroupOfPerm5Pred s5MemC s5_group_ingleton_violation_decide.2.2.2.2.1
  | ⟨3, _⟩ => subgroupOfPerm5Pred s5MemD s5_group_ingleton_violation_decide.2.2.2.2.2.1

/-- Group-characterizable entropy vector of `(G_A, G_B, G_C, G_D)` in `S_5`. -/
noncomputable def s5GroupEntVec : EntropyVec 4 :=
  groupEntVec (Equiv.Perm (Fin 5)) s5Subgroups

private lemma s5_inter_card_eq (S : Finset (Fin 4)) :
    let mask : Nat :=
      (if (0 : Fin 4) ∈ S then 1 else 0) + (if (1 : Fin 4) ∈ S then 2 else 0) +
      (if (2 : Fin 4) ∈ S then 4 else 0) + (if (3 : Fin 4) ∈ S then 8 else 0)
    Nat.card ↥(⨅ i ∈ S, s5Subgroups i : Subgroup (Equiv.Perm (Fin 5))) = s5InterOrder mask := by
  classical
  intro mask
  rw [Nat.card_eq_fintype_card]
  have hmem_iff : ∀ p : Equiv.Perm (Fin 5),
      p ∈ (⨅ i ∈ S, s5Subgroups i : Subgroup (Equiv.Perm (Fin 5))) ↔
      ((if mask % 2 == 1 then s5MemA (toPerm5 p) else true) &&
       (if (mask / 2) % 2 == 1 then s5MemB (toPerm5 p) else true) &&
       (if (mask / 4) % 2 == 1 then s5MemC (toPerm5 p) else true) &&
       (if (mask / 8) % 2 == 1 then s5MemD (toPerm5 p) else true)) = true := by
    intro p
    simp only [Subgroup.mem_iInf, Bool.and_eq_true]
    have hm0 : (mask % 2 == 1) = decide ((0 : Fin 4) ∈ S) := by
      dsimp only [mask]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3]
    have hm1 : ((mask / 2) % 2 == 1) = decide ((1 : Fin 4) ∈ S) := by
      dsimp only [mask]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3]
    have hm2 : ((mask / 4) % 2 == 1) = decide ((2 : Fin 4) ∈ S) := by
      dsimp only [mask]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3]
    have hm3 : ((mask / 8) % 2 == 1) = decide ((3 : Fin 4) ∈ S) := by
      dsimp only [mask]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3]
    rw [hm0, hm1, hm2, hm3]
    constructor
    · intro h
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · by_cases h0 : (0 : Fin 4) ∈ S
        · simp only [h0, decide_true, ↓reduceIte]; exact h 0 h0
        · simp [h0]
      · by_cases h1 : (1 : Fin 4) ∈ S
        · simp only [h1, decide_true, ↓reduceIte]; exact h 1 h1
        · simp [h1]
      · by_cases h2 : (2 : Fin 4) ∈ S
        · simp only [h2, decide_true, ↓reduceIte]; exact h 2 h2
        · simp [h2]
      · by_cases h3 : (3 : Fin 4) ∈ S
        · simp only [h3, decide_true, ↓reduceIte]; exact h 3 h3
        · simp [h3]
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi
      fin_cases i
      · change (0 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h0; exact h0
      · change (1 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h1; exact h1
      · change (2 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h2; exact h2
      · change (3 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h3; exact h3
  let pred : Perm5 → Bool := fun r =>
    (if mask % 2 == 1 then s5MemA r else true) &&
    (if (mask / 2) % 2 == 1 then s5MemB r else true) &&
    (if (mask / 4) % 2 == 1 then s5MemC r else true) &&
    (if (mask / 8) % 2 == 1 then s5MemD r else true)
  have hcard_flt : Fintype.card ↥(⨅ i ∈ S, s5Subgroups i : Subgroup (Equiv.Perm (Fin 5))) =
      (Finset.univ.filter fun p : Equiv.Perm (Fin 5) => pred (toPerm5 p) = true).card := by
    rw [Fintype.card_subtype]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem_iff p
  rw [hcard_flt]
  have heq_set : (Finset.univ.filter fun p : Equiv.Perm (Fin 5) => pred (toPerm5 p) = true).image toPerm5 =
      (s5AllPerms.filter pred).toFinset := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨toPerm5_mem_s5AllPerms p, hp⟩
    · rintro ⟨hr, hpr⟩
      have hcard_img : (Finset.univ.image toPerm5).card = 120 := by
        rw [Finset.card_image_of_injective _ toPerm5_injective, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin]
        decide
      have hsub_all : Finset.univ.image toPerm5 ⊆ s5AllPerms.toFinset := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact List.mem_toFinset.mpr (toPerm5_mem_s5AllPerms p)
      have heq_all : Finset.univ.image toPerm5 = s5AllPerms.toFinset := by
        refine Finset.eq_of_subset_of_card_le hsub_all ?_
        rw [List.toFinset_card_of_nodup s5_group_ingleton_violation_decide.2.1,
          s5_group_ingleton_violation_decide.1, hcard_img]
      have hrm : r ∈ Finset.univ.image toPerm5 := heq_all.symm ▸ List.mem_toFinset.mpr hr
      rcases Finset.mem_image.mp hrm with ⟨p, _, rfl⟩
      exact ⟨p, hpr, rfl⟩
  rw [← Finset.card_image_of_injective _ toPerm5_injective, heq_set,
    List.toFinset_card_of_nodup (s5_group_ingleton_violation_decide.2.1.filter _)]
  rfl

/-- **`S_5` Subgroup Witness Separating `L_4 ⊊ Υ_4` (`s5_groupEntVec_violates_ingleton`):**
`s5GroupEntVec ∈ GroupCharacterizableRegion 4` obeys `□(C, D; A, B) = log₂(15 / 16) < 0` and
therefore lies strictly outside `SubspaceRankCone 4` (`L_4`). -/
theorem s5_groupEntVec_violates_ingleton :
    s5GroupEntVec ∈ GroupCharacterizableRegion 4 ∧
    ingletonExpr s5GroupEntVec {2} {3} {0} {1} = Real.logb 2 (15 / 16) ∧
    ingletonExpr s5GroupEntVec {2} {3} {0} {1} < 0 ∧
    ¬ SubspaceRankCone 4 s5GroupEntVec := by
  have hmem : s5GroupEntVec ∈ GroupCharacterizableRegion 4 :=
    ⟨Equiv.Perm (Fin 5), inferInstance, inferInstance, s5Subgroups, rfl⟩
  have hcardG : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  have hval : ∀ (S : Finset (Fin 4)) (k : Nat),
      s5InterOrder ((if (0 : Fin 4) ∈ S then 1 else 0) + (if (1 : Fin 4) ∈ S then 2 else 0) +
        (if (2 : Fin 4) ∈ S then 4 else 0) + (if (3 : Fin 4) ∈ S then 8 else 0)) = k →
      s5GroupEntVec S = Real.logb 2 (120 / (k : ℝ)) := fun S k hk => by
    unfold s5GroupEntVec groupEntVec; dsimp only
    rw [hcardG, s5_inter_card_eq S, hk]
  have hA := hval {0} 8 (by decide)
  have hB := hval {1} 8 (by decide)
  have hC := hval {2} 20 (by decide)
  have hD := hval {3} 6 (by decide)
  have hAB := hval ({0} ∪ {1}) 1 (by decide)
  have hCA := hval ({2} ∪ {0}) 4 (by decide)
  have hDA := hval ({3} ∪ {0}) 2 (by decide)
  have hCB := hval ({2} ∪ {1}) 4 (by decide)
  have hDB := hval ({3} ∪ {1}) 2 (by decide)
  have hCD := hval ({2} ∪ {3}) 2 (by decide)
  have hCDA := hval ({2} ∪ {3} ∪ {0}) 1 (by decide)
  have hCDB := hval ({2} ∪ {3} ∪ {1}) 1 (by decide)
  have hbox : ingletonExpr s5GroupEntVec {2} {3} {0} {1} = Real.logb 2 (15 / 16) := by
    unfold ingletonExpr condMutualInfo mutualInfo
    rw [hCA, hDA, hA, hCDA, hCB, hDB, hB, hCDB, hAB, hC, hD, hCD]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have l120 : Real.logb 2 (120 / (1 : ℝ)) = Real.logb 2 120 := by norm_num
    have l20 : Real.logb 2 (120 / (20 : ℝ)) = Real.logb 2 6 := by norm_num
    have l6 : Real.logb 2 (120 / (6 : ℝ)) = Real.logb 2 20 := by norm_num
    have l4 : Real.logb 2 (120 / (4 : ℝ)) = Real.logb 2 30 := by norm_num
    have l2 : Real.logb 2 (120 / (2 : ℝ)) = Real.logb 2 60 := by norm_num
    rw [l120, l20, l6, l4, l2]
    have hlog_add :
        Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 60 =
          Real.logb 2 (30 * 60 * 30 * 60 * 60) := by
      rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
        Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num)]
    have hlog_sub :
        Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 6 + Real.logb 2 20 =
          Real.logb 2 (120 * 120 * 120 * 6 * 20) := by
      rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
        Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num)]
    have hlin :
        (Real.logb 2 30 + Real.logb 2 60 - Real.logb 2 (120 / 8) - Real.logb 2 120) +
        (Real.logb 2 30 + Real.logb 2 60 - Real.logb 2 (120 / 8) - Real.logb 2 120) +
        (Real.logb 2 (120 / 8) + Real.logb 2 (120 / 8) - Real.logb 2 120) -
        (Real.logb 2 6 + Real.logb 2 20 - Real.logb 2 60) =
        (Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 60) -
        (Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 6 + Real.logb 2 20) := by
      ring
    rw [hlin, hlog_add, hlog_sub, ← Real.logb_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hneg : Real.logb 2 (15 / 16) < 0 :=
    Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hmem, hbox, hbox ▸ hneg, fun hL => ?_⟩
  linarith [ingleton_ineq_subspaceRankCone hL {0} {1} {2} {3}]

/-- **`4`-Atom Binary RV Ingleton Witness (`fourAtomRV_violates_ingleton`):**
On the `4`-atom sample space `Bool × Bool`, `binaryAndOrSystem (1 / 32)` produces an entropic
vector in `EntropicRegion 4` violating Ingleton's inequality (`□(C, D; A, B) ≤ -(1/1024) < 0`),
and hence outside `SubspaceRankCone 4`. -/
theorem fourAtomRV_violates_ingleton :
    ∃ h ∈ EntropicRegion 4,
      ingletonExpr h {2} {3} {0} {1} ≤ -(1 / 1024 : ℝ) ∧
      ¬ SubspaceRankCone 4 h := by
  have hp0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hp12 : (1 / 32 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 32 : ℝ) ≤ 1 := by norm_num
  let sys := binaryAndOrSystem (1 / 32) hp0.le hp1
  have hb := (binaryAndOrSystem_bounds hp0 hp12).2.2
  have hlog32 : Real.logb 2 (1 / (1 / 32 : ℝ)) = 5 := by
    have : (1 / (1 / 32 : ℝ)) = (2 : ℝ) ^ (5 : Nat) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  rw [hlog32] at hb
  have hle : ingletonExpr (entVec sys) {2} {3} {0} {1} ≤ -(1 / 1024 : ℝ) := by
    change ingletonExpr (entVec (binaryAndOrSystem (1 / 32) hp0.le (by linarith))) {2} {3} {0} {1} ≤ _
    linarith
  refine ⟨entVec sys, ⟨sys, rfl⟩, hle, fun hL => ?_⟩
  linarith [ingleton_ineq_subspaceRankCone hL {0} {1} {2} {3}]

end S5AndFourAtomWitnesses

/-! ## Section 3: Constructive `Ingleton_4 = L_4` Theorem (`HRSV '00`) -/

section Ingleton4EqualsL4

/-- Computable deduplicated span list of vectors in `Fin m → ZMod p`, used to certify exact
`Module.finrank` over `ZMod 2` and `ZMod 3` for the extreme rays of `Ingleton_4`. -/
def spanList {p m : Nat} [NeZero p] : List (Fin m → ZMod p) → List (Fin m → ZMod p)
  | [] => [0]
  | v :: vs =>
      let prev := spanList vs
      (prev.flatMap fun u => (List.finRange p).map fun c => u + (c.val : ZMod p) • v).dedup

private lemma mem_spanList_iff {p m : Nat} [Fact (Nat.Prime p)]
    (vs : List (Fin m → ZMod p)) (x : Fin m → ZMod p) :
    x ∈ spanList vs ↔ x ∈ Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
  induction vs generalizing x with
  | nil =>
      simp only [spanList, List.mem_singleton, List.toFinset_nil, Finset.coe_empty,
        Submodule.span_empty, Submodule.mem_bot]
  | cons v vs ih =>
      simp only [spanList, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      have hset : ((v :: vs).toFinset : Set (Fin m → ZMod p)) =
          insert v (vs.toFinset : Set (Fin m → ZMod p)) := by ext y; simp
      rw [hset, Submodule.mem_span_insert]
      constructor
      · rintro ⟨u, hu, c, rfl⟩
        exact ⟨(c.val : ZMod p), u, (ih u).mp hu, add_comm _ _⟩
      · rintro ⟨a, y, hy, rfl⟩
        refine ⟨y, (ih y).mpr hy, ⟨a.val, ZMod.val_lt a⟩, ?_⟩
        simp only [ZMod.natCast_zmod_val, add_comm]

private lemma spanList_nodup {p m : Nat} [NeZero p] (vs : List (Fin m → ZMod p)) :
    (spanList vs).Nodup := by
  cases vs with
  | nil => simp [spanList]
  | cons v vs => exact List.nodup_dedup _

private lemma finrank_iSup_of_spanList {p m : Nat} [Fact (Nat.Prime p)]
    (gens : Fin 4 → List (Fin m → ZMod p))
    (f : Finset (Fin 4) → Nat)
    (hcheck : ∀ b0 b1 b2 b3 : Bool,
      let vs := (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
        (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])
      let S : Finset (Fin 4) :=
        (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪
        (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)
      (spanList vs).length = p ^ (f S)) :
    let W : Fin 4 → Submodule (ZMod p) (Fin m → ZMod p) :=
      fun i => Submodule.span (ZMod p) ((gens i).toFinset : Set (Fin m → ZMod p))
    subspaceRankVec W = fun S => (f S : ℝ) := by
  classical
  intro W
  funext S
  let b0 := decide ((0 : Fin 4) ∈ S)
  let b1 := decide ((1 : Fin 4) ∈ S)
  let b2 := decide ((2 : Fin 4) ∈ S)
  let b3 := decide ((3 : Fin 4) ∈ S)
  have hS_eq : S = (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪
      (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅) := by
    ext i
    dsimp only [b0, b1, b2, b3]
    fin_cases i <;>
      (by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
       by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
       simp [h0, h1, h2, h3])
  let vs := (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
    (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])
  have hU_eq : (⨆ i ∈ S, W i) = Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
    apply le_antisymm
    · refine iSup₂_le fun i hi => Submodule.span_le.mpr fun x hx => Submodule.subset_span ?_
      simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
      fin_cases i
      · change (0 : Fin 4) ∈ S at hi
        change x ∈ gens 0 at hx
        simp only [vs, b0, hi, decide_true, ↓reduceIte, List.mem_append]; left; left; left; exact hx
      · change (1 : Fin 4) ∈ S at hi
        change x ∈ gens 1 at hx
        simp only [vs, b1, hi, decide_true, ↓reduceIte, List.mem_append]; left; left; right; exact hx
      · change (2 : Fin 4) ∈ S at hi
        change x ∈ gens 2 at hx
        simp only [vs, b2, hi, decide_true, ↓reduceIte, List.mem_append]; left; right; exact hx
      · change (3 : Fin 4) ∈ S at hi
        change x ∈ gens 3 at hx
        simp only [vs, b3, hi, decide_true, ↓reduceIte, List.mem_append]; right; exact hx
    · refine Submodule.span_le.mpr fun x hx => ?_
      simp only [Finset.mem_coe, List.mem_toFinset, vs, List.mem_append] at hx
      rcases hx with ((h0 | h1) | h2) | h3
      · by_cases hm : (0 : Fin 4) ∈ S
        · simp only [b0, hm, decide_true, ↓reduceIte] at h0
          exact le_biSup W hm (Submodule.subset_span (by simpa using h0))
        · simp [b0, hm] at h0
      · by_cases hm : (1 : Fin 4) ∈ S
        · simp only [b1, hm, decide_true, ↓reduceIte] at h1
          exact le_biSup W hm (Submodule.subset_span (by simpa using h1))
        · simp [b1, hm] at h1
      · by_cases hm : (2 : Fin 4) ∈ S
        · simp only [b2, hm, decide_true, ↓reduceIte] at h2
          exact le_biSup W hm (Submodule.subset_span (by simpa using h2))
        · simp [b2, hm] at h2
      · by_cases hm : (3 : Fin 4) ∈ S
        · simp only [b3, hm, decide_true, ↓reduceIte] at h3
          exact le_biSup W hm (Submodule.subset_span (by simpa using h3))
        · simp [b3, hm] at h3
  have hcard_eq : Fintype.card ↥(⨆ i ∈ S, W i) = (spanList vs).length := by
    rw [hU_eq, Fintype.card_subtype, ← List.toFinset_card_of_nodup (spanList_nodup vs)]
    congr 1; ext x; simp [mem_spanList_iff]
  have hpow : p ^ Module.finrank (ZMod p) ↥(⨆ i ∈ S, W i) = p ^ f S := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := ↥(⨆ i ∈ S, W i))
    rw [ZMod.card, hcard_eq] at hc
    rw [← hc]
    have hchk := hcheck b0 b1 b2 b3
    rwa [← hS_eq] at hchk
  have h1lt : 1 < p := Nat.Prime.one_lt Fact.out
  have hrk : Module.finrank (ZMod p) ↥(⨆ i ∈ S, W i) = f S :=
    Nat.pow_right_injective h1lt hpow
  unfold subspaceRankVec; rw [hrk]

private def rayRank1 (M : Finset (Fin 4)) : EntropyVec 4 :=
  fun S => if (M ∩ S).Nonempty then 1 else 0

private lemma rayRank1_mem (M : Finset (Fin 4)) : SubspaceRankCone 4 (rayRank1 M) := by
  let W : Fin 4 → Submodule (ZMod 2) (Fin 1 → ZMod 2) :=
    fun i => if i ∈ M then ⊤ else ⊥
  refine SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 1, W, ?_⟩
  funext S; unfold rayRank1 subspaceRankVec
  by_cases hne : (M ∩ S).Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨i, hi⟩ := hne
    have htop : (⨆ j ∈ S, W j) = ⊤ := top_unique (by
      have hiM : i ∈ M := (Finset.mem_inter.mp hi).1
      have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
      have hWi : W i = ⊤ := by simp [W, hiM]
      exact hWi ▸ le_biSup W hiS)
    rw [htop, finrank_top, Module.finrank_pi]; norm_num
  · simp only [hne, ↓reduceIte]
    have hbot : (⨆ j ∈ S, W j) = ⊥ := bot_unique (iSup₂_le fun j hj => by
      have hjM : j ∉ M := fun hm => hne ⟨j, Finset.mem_inter.mpr ⟨hm, hj⟩⟩
      simp [W, hjM])
    rw [hbot]; simp

private def muToVec (μ : Finset (Fin 4) → ℝ) : EntropyVec 4 :=
  fun S => ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin 4) => (A ∩ S).Nonempty), μ A

private lemma muToVec_eq_sum_rayRank1 (μ : Finset (Fin 4) → ℝ) :
    muToVec μ = fun S => ∑ A : Finset (Fin 4), μ A * rayRank1 A S := by
  funext S; unfold muToVec rayRank1
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring

private lemma muToVec_mem_of_nonneg {μ : Finset (Fin 4) → ℝ} (hnn : ∀ A, 0 ≤ μ A) :
    SubspaceRankCone 4 (muToVec μ) := by
  rw [muToVec_eq_sum_rayRank1]
  have hsum : ∀ T : Finset (Finset (Fin 4)),
      SubspaceRankCone 4 (fun S => ∑ A ∈ T, μ A * rayRank1 A S) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using SubspaceRankCone.zero
    | insert a s ha ih =>
        have : (fun S => ∑ A ∈ insert a s, μ A * rayRank1 A S) =
            fun S => μ a * rayRank1 a S + ∑ A ∈ s, μ A * rayRank1 A S := by
          funext S; exact Finset.sum_insert ha
        rw [this]
        exact SubspaceRankCone.add (SubspaceRankCone.smul (hnn a) (rayRank1_mem a)) ih
  exact hsum Finset.univ

-- Canonical 8 non-rank-1 extreme ray generators (all others obtained by `Equiv.Perm (Fin 4)` pullback!).
private def rayU34Nat (S : Finset (Fin 4)) : Nat := min 3 S.card
private def rayU24Nat (S : Finset (Fin 4)) : Nat := min 2 S.card
private def rayU23Nat (S : Finset (Fin 4)) : Nat := min 2 (S.erase 0).card
private def rayU23SpanNat (S : Finset (Fin 4)) : Nat :=
  if (0 : Fin 4) ∈ S then 2 else min 2 S.card
private def rayStar4Nat (S : Finset (Fin 4)) : Nat :=
  if S = ∅ then 0 else if S = {0} then 1
  else if S.card = 1 then 2
  else if S.card = 2 ∧ (0 : Fin 4) ∈ S then 3
  else 4
private def rayPlaneNat (S : Finset (Fin 4)) : Nat :=
  if S = ∅ then 0 else if S = {0} then 2
  else if S.card = 1 then 1
  else if S.card = 2 ∧ (0 : Fin 4) ∉ S then 2
  else 3
private def rayDupNat (S : Finset (Fin 4)) : Nat :=
  if S = ∅ then 0 else if S ⊆ {0, 1} ∨ S = {2} ∨ S = {3} then 1 else 2
private def rayQuad5Nat (S : Finset (Fin 4)) : Nat :=
  if S.card = 0 then 0 else if S.card = 1 then 2 else if S.card = 2 then 4 else 5

private lemma rayU34_mem : SubspaceRankCone 4 (fun S => (rayU34Nat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 3 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0, 0]] | 1 => [![0, 1, 0]] | 2 => [![0, 0, 1]] | _ => [![1, 1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU34Nat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 3, _, rfl⟩

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma rayU24_mem : SubspaceRankCone 4 (fun S => (rayU24Nat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 3) := fun i =>
    match i.1 with
    | 0 => [![1, 0]] | 1 => [![0, 1]] | 2 => [![1, 1]] | _ => [![1, 2]]
  have heq := finrank_iSup_of_spanList gens rayU24Nat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 3, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayU23_mem : SubspaceRankCone 4 (fun S => (rayU23Nat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [] | 1 => [![1, 0]] | 2 => [![0, 1]] | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU23Nat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayU23Span_mem : SubspaceRankCone 4 (fun S => (rayU23SpanNat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0], ![0, 1]] | 1 => [![1, 0]] | 2 => [![0, 1]] | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU23SpanNat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayStar4_mem : SubspaceRankCone 4 (fun S => (rayStar4Nat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 4 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0, 1, 1]]
    | 1 => [![1, 0, 0, 0], ![0, 1, 0, 0]]
    | 2 => [![0, 0, 1, 0], ![0, 0, 0, 1]]
    | _ => [![1, 0, 1, 0], ![0, 1, 0, 1]]
  have heq := finrank_iSup_of_spanList gens rayStar4Nat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 4, _, rfl⟩

private lemma rayPlane_mem : SubspaceRankCone 4 (fun S => (rayPlaneNat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 3 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 1, 0], ![0, 1, 1]]
    | 1 => [![1, 0, 0]]
    | 2 => [![0, 1, 0]]
    | _ => [![0, 0, 1]]
  have heq := finrank_iSup_of_spanList gens rayPlaneNat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 3, _, rfl⟩

private lemma rayDup_mem : SubspaceRankCone 4 (fun S => (rayDupNat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0]] | 1 => [![1, 0]] | 2 => [![0, 1]] | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayDupNat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayQuad5_mem : SubspaceRankCone 4 (fun S => (rayQuad5Nat S : ℝ)) := by
  let gens : Fin 4 → List (Fin 5 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]]
    | 1 => [![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]]
    | 2 => [![0, 0, 0, 0, 1], ![1, 0, 1, 0, 0]]
    | _ => [![0, 1, 1, 0, 0], ![0, 0, 0, 1, 1]]
  have heq := finrank_iSup_of_spanList gens rayQuad5Nat (by decide)
  rw [← heq]
  exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 5, _, rfl⟩

-- I-measure coordinates for 4 variables (15 nonempty atoms).
private def iAtom (h : EntropyVec 4) (A : Finset (Fin 4)) : ℝ :=
  if A = ∅ then 0
  else ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * (h Finset.univ - h (Finset.univ \ T))

private lemma muToVec_iAtom (h : EntropyVec 4) (h0 : h ∅ = 0) :
    muToVec (iAtom h) = h := by
  funext S
  have h16 : ∀ (f : Finset (Fin 4) → ℝ), f ∅ = 0 →
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 4) => (A ∩ S).Nonempty),
        if A = ∅ then 0
        else ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * (f Finset.univ - f (Finset.univ \ T))) =
      f S := by
    intro f hf0
    -- Verify the linear identity on all 16 subsets `S` directly via Möbius inversion on `Finset (Fin 4)`.
    let g : Finset (Fin 4) → ℝ := fun T => f Finset.univ - f (Finset.univ \ T)
    have hcomp : ∀ U : Finset (Fin 4),
        ∑ A ∈ U.powerset, (if A = ∅ then 0 else ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * g T) =
        g U := by
      intro U
      have hg0 : g ∅ = 0 := by simp [g]
      have hterm0 :
        (∑ T ∈ (∅ : Finset (Fin 4)).powerset, ((-1 : ℝ) ^ ((∅ : Finset (Fin 4)).card - T.card)) * g T) = 0 := by
        simp [hg0]
      have hdrop : (∑ A ∈ U.powerset, if A = ∅ then 0 else
            ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * g T) =
          ∑ A ∈ U.powerset, ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * g T := by
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hA : A = ∅
        · subst hA; exact hterm0.symm
        · simp [hA]
      rw [hdrop]
      -- Swap sums: `∑_{T ⊆ U} g T * ∑_{T ⊆ A ⊆ U} (-1)^{|A| - |T|} = g U`.
      have hswap : (∑ A ∈ U.powerset, ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * g T) =
          ∑ T ∈ U.powerset, g T * ∑ A ∈ U.powerset.filter (fun A => T ⊆ A), (-1 : ℝ) ^ (A.card - T.card) := by
        trans ∑ A ∈ U.powerset, ∑ T ∈ U.powerset,
            if T ⊆ A then ((-1 : ℝ) ^ (A.card - T.card)) * g T else 0
        · refine Finset.sum_congr rfl fun A hA => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hTA => ⟨hTA.trans (Finset.mem_powerset.mp hA), hTA⟩, fun h => h.2⟩
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => mul_comm _ _
      rw [hswap]
      have hpow_neg1 : ∀ W : Finset (Fin 4), W.Nonempty → ∑ D ∈ W.powerset, (-1 : ℝ) ^ D.card = 0 := by
        intro W ⟨a, ha⟩
        let W' := W.erase a
        have haW' : a ∉ W' := Finset.notMem_erase a W
        have hWeq : insert a W' = W := Finset.insert_erase ha
        rw [← hWeq, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun D hD => ?_
            have haD : a ∉ D := fun h => haW' (Finset.mem_powerset.mp hD h)
            rw [Finset.card_insert_of_notMem haD, pow_succ]; ring
          · intro D₁ hD₁ D₂ hD₂ heq
            have ha₁ : a ∉ D₁ := fun h => haW' (Finset.mem_powerset.mp hD₁ h)
            have ha₂ : a ∉ D₂ := fun h => haW' (Finset.mem_powerset.mp hD₂ h)
            simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (·.erase a) heq
        · rw [Finset.disjoint_left]
          intro D hD1 hD2
          rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
          exact haW' (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))
      have hinner : ∀ T ∈ U.powerset,
          (∑ A ∈ U.powerset.filter (fun A => T ⊆ A), (-1 : ℝ) ^ (A.card - T.card)) =
            if T = U then 1 else 0 := by
        intro T hTU
        have hTsub : T ⊆ U := Finset.mem_powerset.mp hTU
        have hbij : ∑ A ∈ U.powerset.filter (fun A => T ⊆ A), (-1 : ℝ) ^ (A.card - T.card) =
            ∑ D ∈ (U \ T).powerset, (-1 : ℝ) ^ D.card := by
          refine Finset.sum_bij (fun A _ => A \ T) ?_ ?_ ?_ ?_
          · intro A hA
            rw [Finset.mem_filter, Finset.mem_powerset] at hA
            exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hA.1 (Finset.Subset.refl T))
          · intro A₁ hA₁ A₂ hA₂ heq
            rw [Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
            rw [← Finset.union_sdiff_of_subset hA₁.2, ← Finset.union_sdiff_of_subset hA₂.2, heq]
          · intro D hD
            have hDsub : D ⊆ U \ T := Finset.mem_powerset.mp hD
            refine ⟨T ∪ D, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset hTsub (hDsub.trans Finset.sdiff_subset), Finset.subset_union_left⟩
            · have hdisj : Disjoint T D :=
                Finset.disjoint_right.mpr fun x hxD => (Finset.mem_sdiff.mp (hDsub hxD)).2
              exact Finset.union_sdiff_cancel_left hdisj
          · intro A hA
            rw [Finset.mem_filter, Finset.mem_powerset] at hA
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.2]
        rw [hbij]
        by_cases hTUeq : T = U
        · subst hTUeq; simp
        · simp only [hTUeq, ↓reduceIte]
          exact hpow_neg1 (U \ T)
            (Finset.sdiff_nonempty.mpr fun h => hTUeq (Finset.Subset.antisymm hTsub h))
      calc ∑ T ∈ U.powerset, g T * ∑ A ∈ U.powerset.filter (fun A => T ⊆ A), (-1 : ℝ) ^ (A.card - T.card)
          = ∑ T ∈ U.powerset, g T * (if T = U then 1 else 0) :=
            Finset.sum_congr rfl fun T hT => by rw [hinner T hT]
        _ = g U := by simp
    have hsplit :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 4) => (A ∩ S).Nonempty),
          if A = ∅ then 0 else ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * g T) +
        (∑ A ∈ (Finset.univ \ S).powerset,
          if A = ∅ then 0 else ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * g T) =
        ∑ A ∈ (Finset.univ : Finset (Fin 4)).powerset,
          if A = ∅ then 0 else ∑ T ∈ A.powerset, ((-1 : ℝ) ^ (A.card - T.card)) * g T := by
      rw [← Finset.sum_union]
      · congr 1; ext A
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powerset, Finset.subset_univ, iff_true]
        by_cases hne : (A ∩ S).Nonempty
        · exact Or.inl hne
        · right; intro x hx; rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ x, fun hxS => hne ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩⟩
      · rw [Finset.disjoint_left]
        intro A hA1 hA2
        rw [Finset.mem_filter] at hA1; rw [Finset.mem_powerset] at hA2
        obtain ⟨x, hx⟩ := hA1.2
        exact (Finset.mem_sdiff.mp (hA2 (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
    have hfull := hcomp Finset.univ
    have hrest := hcomp (Finset.univ \ S)
    rw [hfull, hrest] at hsplit
    have hss : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
    have huf : Finset.univ \ (Finset.univ : Finset (Fin 4)) = ∅ := by simp
    simp only [g, hss, huf, hf0] at hsplit
    linarith
  exact h16 h h0

private structure IMeas4 where
  s0 : ℝ
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ
  p01 : ℝ
  p02 : ℝ
  p03 : ℝ
  p12 : ℝ
  p13 : ℝ
  p23 : ℝ
  t0 : ℝ
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  q : ℝ

private def fin4Mask (A : Finset (Fin 4)) : Nat :=
  (if (0 : Fin 4) ∈ A then 1 else 0) + (if (1 : Fin 4) ∈ A then 2 else 0) +
  (if (2 : Fin 4) ∈ A then 4 else 0) + (if (3 : Fin 4) ∈ A then 8 else 0)

private def IMeas4.toAtom (m : IMeas4) (A : Finset (Fin 4)) : ℝ :=
  match fin4Mask A with
  | 1 => m.s0
  | 2 => m.s1
  | 4 => m.s2
  | 8 => m.s3
  | 3 => m.p01
  | 5 => m.p02
  | 9 => m.p03
  | 6 => m.p12
  | 10 => m.p13
  | 12 => m.p23
  | 14 => m.t0
  | 13 => m.t1
  | 11 => m.t2
  | 7 => m.t3
  | 15 => m.q
  | _ => 0

private def IMeas4.toVec (m : IMeas4) : EntropyVec 4 := muToVec m.toAtom

private def IMeas4.ofVec (h : EntropyVec 4) : IMeas4 where
  s0 := iAtom h {0}
  s1 := iAtom h {1}
  s2 := iAtom h {2}
  s3 := iAtom h {3}
  p01 := iAtom h {0, 1}
  p02 := iAtom h {0, 2}
  p03 := iAtom h {0, 3}
  p12 := iAtom h {1, 2}
  p13 := iAtom h {1, 3}
  p23 := iAtom h {2, 3}
  t0 := iAtom h {1, 2, 3}
  t1 := iAtom h {0, 2, 3}
  t2 := iAtom h {0, 1, 3}
  t3 := iAtom h {0, 1, 2}
  q := iAtom h Finset.univ

private lemma finset_fin4_cases (A : Finset (Fin 4)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {3} ∨
    A = {0, 1} ∨ A = {0, 2} ∨ A = {0, 3} ∨ A = {1, 2} ∨ A = {1, 3} ∨ A = {2, 3} ∨
    A = {1, 2, 3} ∨ A = {0, 2, 3} ∨ A = {0, 1, 3} ∨ A = {0, 1, 2} ∨ A = Finset.univ := by
  have hall : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} := by decide
  have hmem : A ∈ ({∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} : Finset (Finset (Fin 4))) :=
    hall ▸ Finset.mem_univ A
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma IMeas4.ofVec_toVec (h : EntropyVec 4) (h0 : h ∅ = 0) :
    (IMeas4.ofVec h).toVec = h := by
  conv_rhs => rw [← muToVec_iAtom h h0]
  unfold IMeas4.toVec muToVec
  funext S
  refine Finset.sum_congr rfl fun A _ => ?_
  rcases finset_fin4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · simp [IMeas4.toAtom, fin4Mask, iAtom]
  all_goals simp [IMeas4.toAtom, IMeas4.ofVec, fin4Mask]

private lemma IMeas4.toVec_sub (a b : IMeas4) :
    (⟨a.s0 - b.s0, a.s1 - b.s1, a.s2 - b.s2, a.s3 - b.s3,
      a.p01 - b.p01, a.p02 - b.p02, a.p03 - b.p03, a.p12 - b.p12, a.p13 - b.p13, a.p23 - b.p23,
      a.t0 - b.t0, a.t1 - b.t1, a.t2 - b.t2, a.t3 - b.t3, a.q - b.q⟩ : IMeas4).toVec =
    fun S => a.toVec S - b.toVec S := by
  funext S; unfold IMeas4.toVec muToVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rcases finset_fin4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IMeas4.toAtom, fin4Mask]

private lemma IMeas4.toVec_add_of_sub {a b : IMeas4} (hb : SubspaceRankCone 4 b.toVec)
    (hrem : SubspaceRankCone 4
      (⟨a.s0 - b.s0, a.s1 - b.s1, a.s2 - b.s2, a.s3 - b.s3,
        a.p01 - b.p01, a.p02 - b.p02, a.p03 - b.p03, a.p12 - b.p12, a.p13 - b.p13, a.p23 - b.p23,
        a.t0 - b.t0, a.t1 - b.t1, a.t2 - b.t2, a.t3 - b.t3, a.q - b.q⟩ : IMeas4).toVec) :
    SubspaceRankCone 4 a.toVec := by
  have heq : a.toVec = fun S => b.toVec S + (a.toVec S - b.toVec S) := by funext S; ring
  rw [heq]; rw [IMeas4.toVec_sub] at hrem
  exact SubspaceRankCone.add hb hrem

private lemma IMeas4.toVec_smul (c : ℝ) (a : IMeas4) :
    (⟨c * a.s0, c * a.s1, c * a.s2, c * a.s3,
      c * a.p01, c * a.p02, c * a.p03, c * a.p12, c * a.p13, c * a.p23,
      c * a.t0, c * a.t1, c * a.t2, c * a.t3, c * a.q⟩ : IMeas4).toVec =
    fun S => c * a.toVec S := by
  funext S; unfold IMeas4.toVec muToVec
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
  rcases finset_fin4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IMeas4.toAtom, fin4Mask]

-- Clean coordinate expansion of `r.toVec S` for any `r : IMeas4`.
private lemma imeas_toVec_expand (r : IMeas4) (S : Finset (Fin 4)) :
    r.toVec S =
      (if (0 : Fin 4) ∈ S then r.s0 else 0) + (if (1 : Fin 4) ∈ S then r.s1 else 0) +
      (if (2 : Fin 4) ∈ S then r.s2 else 0) + (if (3 : Fin 4) ∈ S then r.s3 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then r.p01 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then r.p02 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.p03 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then r.p12 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.p13 else 0) +
      (if (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.p23 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.t0 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.t1 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.t2 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then r.t3 else 0) +
      (if S.Nonempty then r.q else 0) := by
  have hall : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} := by decide
  have h1 : ∀ a : Fin 4, (({a} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S := fun a => by
    simp [Finset.Nonempty]
  have h2 : ∀ a b : Fin 4, (({a, b} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S ∨ b ∈ S := fun a b => by
    simp [Finset.Nonempty, or_and_right, exists_or]
  have h3 : ∀ a b c : Fin 4,
      (({a, b, c} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S ∨ b ∈ S ∨ c ∈ S := fun a b c => by
    simp [Finset.Nonempty, or_and_right, exists_or]
  have hta : r.toAtom {0} = r.s0 ∧ r.toAtom {1} = r.s1 ∧ r.toAtom {2} = r.s2 ∧
      r.toAtom {3} = r.s3 ∧ r.toAtom {0, 1} = r.p01 ∧ r.toAtom {0, 2} = r.p02 ∧
      r.toAtom {0, 3} = r.p03 ∧ r.toAtom {1, 2} = r.p12 ∧ r.toAtom {1, 3} = r.p13 ∧
      r.toAtom {2, 3} = r.p23 ∧ r.toAtom {1, 2, 3} = r.t0 ∧ r.toAtom {0, 2, 3} = r.t1 ∧
      r.toAtom {0, 1, 3} = r.t2 ∧ r.toAtom {0, 1, 2} = r.t3 ∧ r.toAtom Finset.univ = r.q := by
    refine ⟨by simp [IMeas4.toAtom, fin4Mask], by simp [IMeas4.toAtom, fin4Mask],
      by simp [IMeas4.toAtom, fin4Mask], by simp [IMeas4.toAtom, fin4Mask],
      by simp [IMeas4.toAtom, fin4Mask], by simp [IMeas4.toAtom, fin4Mask],
      by simp [IMeas4.toAtom, fin4Mask], by simp [IMeas4.toAtom, fin4Mask],
      by simp [IMeas4.toAtom, fin4Mask], by simp [IMeas4.toAtom, fin4Mask],
      by simp [IMeas4.toAtom, fin4Mask], by simp [IMeas4.toAtom, fin4Mask],
      by simp [IMeas4.toAtom, fin4Mask], by simp [IMeas4.toAtom, fin4Mask],
      by simp [IMeas4.toAtom, fin4Mask]⟩
  unfold IMeas4.toVec muToVec
  rw [Finset.sum_filter, hall]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Finset.empty_inter, Finset.not_nonempty_empty, Finset.univ_inter, h1, h2, h3,
    ↓reduceIte, hta.1, hta.2.1, hta.2.2.1, hta.2.2.2.1, hta.2.2.2.2.1, hta.2.2.2.2.2.1,
    hta.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.1,
    hta.2.2.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hta.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  ring

-- Predicate capturing the 30 Shannon + 6 Ingleton inequalities in I-measure coordinates.
private def IMeas4.IsIng4 (m : IMeas4) : Prop :=
  0 ≤ m.s0 ∧ 0 ≤ m.s1 ∧ 0 ≤ m.s2 ∧ 0 ≤ m.s3 ∧
  0 ≤ m.p01 ∧ 0 ≤ m.p02 ∧ 0 ≤ m.p03 ∧ 0 ≤ m.p12 ∧ 0 ≤ m.p13 ∧ 0 ≤ m.p23 ∧
  0 ≤ m.p01 + m.t2 ∧ 0 ≤ m.p01 + m.t3 ∧
  0 ≤ m.p02 + m.t1 ∧ 0 ≤ m.p02 + m.t3 ∧
  0 ≤ m.p03 + m.t1 ∧ 0 ≤ m.p03 + m.t2 ∧
  0 ≤ m.p12 + m.t0 ∧ 0 ≤ m.p12 + m.t3 ∧
  0 ≤ m.p13 + m.t0 ∧ 0 ≤ m.p13 + m.t2 ∧
  0 ≤ m.p23 + m.t0 ∧ 0 ≤ m.p23 + m.t1 ∧
  0 ≤ m.p01 + m.t2 + m.t3 + m.q ∧
  0 ≤ m.p02 + m.t1 + m.t3 + m.q ∧
  0 ≤ m.p03 + m.t1 + m.t2 + m.q ∧
  0 ≤ m.p12 + m.t0 + m.t3 + m.q ∧
  0 ≤ m.p13 + m.t0 + m.t2 + m.q ∧
  0 ≤ m.p23 + m.t0 + m.t1 + m.q ∧
  0 ≤ m.p01 + m.p23 + m.t0 + m.t1 ∧
  0 ≤ m.p01 + m.p23 + m.t2 + m.t3 ∧
  0 ≤ m.p02 + m.p13 + m.t0 + m.t2 ∧
  0 ≤ m.p02 + m.p13 + m.t1 + m.t3 ∧
  0 ≤ m.p03 + m.p12 + m.t0 + m.t3 ∧
  0 ≤ m.p03 + m.p12 + m.t1 + m.t2

private lemma ofVec_isIng4 {h : EntropyVec 4} (hpm : IsPolymatroid h)
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) :
    (IMeas4.ofVec h).IsIng4 := by
  have heq : ∀ S : Finset (Fin 4), h S = (IMeas4.ofVec h).toVec S := fun S =>
    (congrFun (IMeas4.ofVec_toVec h hpm.empty_eq) S).symm
  set m := IMeas4.ofVec h
  have hv : ∀ S : Finset (Fin 4), h S =
      (if (0 : Fin 4) ∈ S then m.s0 else 0) + (if (1 : Fin 4) ∈ S then m.s1 else 0) +
      (if (2 : Fin 4) ∈ S then m.s2 else 0) + (if (3 : Fin 4) ∈ S then m.s3 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then m.p01 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then m.p02 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.p03 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then m.p12 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.p13 else 0) +
      (if (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.p23 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.t0 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.t1 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then m.t2 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then m.t3 else 0) +
      (if S.Nonempty then m.q else 0) := fun S => (heq S).trans (imeas_toVec_expand m S)
  have hs0 : 0 ≤ m.s0 := by
    have := hpm.mono (show ({1, 2, 3} : Finset (Fin 4)) ⊆ Finset.univ by decide)
    rw [hv {1, 2, 3}, hv Finset.univ] at this; norm_num at this; linarith
  have hs1 : 0 ≤ m.s1 := by
    have := hpm.mono (show ({0, 2, 3} : Finset (Fin 4)) ⊆ Finset.univ by decide)
    rw [hv {0, 2, 3}, hv Finset.univ] at this; norm_num at this; linarith
  have hs2 : 0 ≤ m.s2 := by
    have := hpm.mono (show ({0, 1, 3} : Finset (Fin 4)) ⊆ Finset.univ by decide)
    rw [hv {0, 1, 3}, hv Finset.univ] at this; norm_num at this; linarith
  have hs3 : 0 ≤ m.s3 := by
    have := hpm.mono (show ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ by decide)
    rw [hv {0, 1, 2}, hv Finset.univ] at this; norm_num at this; linarith
  have hcmi : ∀ A B C : Finset (Fin 4), 0 ≤ condMutualInfo h A B C :=
    fun A B C => hpm.condMutualInfo_nonneg A B C
  have hmi : ∀ A B : Finset (Fin 4), 0 ≤ mutualInfo h A B :=
    fun A B => hpm.mutualInfo_nonneg A B
  unfold IMeas4.IsIng4
  refine ⟨hs0, hs1, hs2, hs3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hcmi {0} {1} {2, 3}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {2} {1, 3}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {3} {1, 2}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {1} {2} {0, 3}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {1} {3} {0, 2}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {2} {3} {0, 1}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {1} {2}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {1} {3}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {2} {1}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {2} {3}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {3} {1}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {0} {3} {2}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {1} {2} {0}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {1} {2} {3}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {1} {3} {0}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {1} {3} {2}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {2} {3} {0}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hcmi {2} {3} {1}; unfold condMutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hmi {0} {1}; unfold mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hmi {0} {2}; unfold mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hmi {0} {3}; unfold mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hmi {1} {2}; unfold mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hmi {1} {3}; unfold mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hmi {2} {3}; unfold mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hing 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold ingletonExpr condMutualInfo mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hing 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold ingletonExpr condMutualInfo mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hing 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold ingletonExpr condMutualInfo mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hing 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold ingletonExpr condMutualInfo mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hing 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold ingletonExpr condMutualInfo mutualInfo at this; simp only [hv] at this; norm_num at this; linarith
  · have := hing 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold ingletonExpr condMutualInfo mutualInfo at this; simp only [hv] at this; norm_num at this; linarith

private def rayIMeas (s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3 q : Int) : IMeas4 :=
  ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23, t0, t1, t2, t3, q⟩

private lemma rayIMeas_mem_of_int_check (s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3 q : Int)
    (f : Finset (Fin 4) → Nat) (hf : SubspaceRankCone 4 (fun S => (f S : ℝ)))
    (hchk : ∀ S : Finset (Fin 4),
      (if (0 : Fin 4) ∈ S then s0 else 0) + (if (1 : Fin 4) ∈ S then s1 else 0) +
      (if (2 : Fin 4) ∈ S then s2 else 0) + (if (3 : Fin 4) ∈ S then s3 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then p01 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then p02 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then p03 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then p12 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then p13 else 0) +
      (if (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then p23 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then t0 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then t1 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then t2 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then t3 else 0) +
      (if S.Nonempty then q else 0) = (f S : Int)) :
    SubspaceRankCone 4 (rayIMeas s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3 q).toVec := by
  have heq : (rayIMeas s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3 q).toVec =
      fun S => (f S : ℝ) := by
    funext S
    rw [imeas_toVec_expand]
    have hR : ((f S : Int) : ℝ) = (f S : ℝ) := by norm_cast
    rw [← hR, ← hchk S]
    unfold rayIMeas
    push_cast
    rfl
  rwa [heq]

private lemma rayIMeas_perm_mem (r : IMeas4) (σ : Equiv.Perm (Fin 4))
    (hr : SubspaceRankCone 4 r.toVec) (r' : IMeas4)
    (h16 : ∀ S : Finset (Fin 4), r'.toVec S = r.toVec (S.image σ)) :
    SubspaceRankCone 4 r'.toVec := by
  have heq : r'.toVec = fun S => r.toVec (S.image σ) := funext h16
  rw [heq]; exact subspaceRankCone_pullback_map σ hr

-- All 8 canonical I-measure rays and their `Equiv.Perm (Fin 4)` symmetry families!
private def imU34 : IMeas4 := rayIMeas 0 0 0 0 1 1 1 1 1 1 (-1) (-1) (-1) (-1) 1
private def imU24 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 0 0 0 1 1 1 1 (-2)
private def imQuad5 : IMeas4 := rayIMeas 0 0 0 0 1 1 1 1 1 1 0 0 0 0 (-1)
private def imU23_0 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 1 1 1 (-1) 0 0 0 0
private def imU23_1 : IMeas4 := rayIMeas 0 0 0 0 0 1 1 0 0 1 0 (-1) 0 0 0
private def imU23_2 : IMeas4 := rayIMeas 0 0 0 0 1 0 1 0 1 0 0 0 (-1) 0 0
private def imU23_3 : IMeas4 := rayIMeas 0 0 0 0 1 1 0 1 0 0 0 0 0 (-1) 0
private def imStar_0 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 1 1 1 0 1 1 1 (-2)
private def imStar_1 : IMeas4 := rayIMeas 0 0 0 0 0 1 1 0 0 1 1 0 1 1 (-2)
private def imStar_2 : IMeas4 := rayIMeas 0 0 0 0 1 0 1 0 1 0 1 1 0 1 (-2)
private def imStar_3 : IMeas4 := rayIMeas 0 0 0 0 1 1 0 1 0 0 1 1 1 0 (-2)
private def imPlane_0 : IMeas4 := rayIMeas 0 0 0 0 1 1 1 0 0 0 1 0 0 0 (-1)
private def imPlane_1 : IMeas4 := rayIMeas 0 0 0 0 1 0 0 1 1 0 0 1 0 0 (-1)
private def imPlane_2 : IMeas4 := rayIMeas 0 0 0 0 0 1 0 1 0 1 0 0 1 0 (-1)
private def imPlane_3 : IMeas4 := rayIMeas 0 0 0 0 0 0 1 0 1 1 0 0 0 1 (-1)
private def imSpan_0 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 0 0 0 0 1 1 1 (-1)
private def imSpan_1 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 0 0 0 1 0 1 1 (-1)
private def imSpan_2 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 0 0 0 1 1 0 1 (-1)
private def imSpan_3 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 0 0 0 1 1 1 0 (-1)
private def imDup_01 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 0 0 1 0 0 1 1 (-1)
private def imDup_02 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 0 1 0 0 1 0 1 (-1)
private def imDup_03 : IMeas4 := rayIMeas 0 0 0 0 0 0 0 1 0 0 0 1 1 0 (-1)
private def imDup_12 : IMeas4 := rayIMeas 0 0 0 0 0 0 1 0 0 0 1 0 0 1 (-1)
private def imDup_13 : IMeas4 := rayIMeas 0 0 0 0 0 1 0 0 0 0 1 0 1 0 (-1)
private def imDup_23 : IMeas4 := rayIMeas 0 0 0 0 1 0 0 0 0 0 1 1 0 0 (-1)

private lemma rayIMeas_perm_of_check
    (s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3 q : Int)
    (σ : Equiv.Perm (Fin 4)) (f : Finset (Fin 4) → Nat)
    (hf : SubspaceRankCone 4 (fun S => (f S : ℝ)))
    (hchk : ∀ S : Finset (Fin 4),
      (if (0 : Fin 4) ∈ S then s0 else 0) + (if (1 : Fin 4) ∈ S then s1 else 0) +
      (if (2 : Fin 4) ∈ S then s2 else 0) + (if (3 : Fin 4) ∈ S then s3 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then p01 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then p02 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then p03 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then p12 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then p13 else 0) +
      (if (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then p23 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then t0 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then t1 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then t2 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then t3 else 0) +
      (if S.Nonempty then q else 0) = (f (S.image σ) : Int)) :
    SubspaceRankCone 4 (rayIMeas s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3 q).toVec :=
  rayIMeas_mem_of_int_check s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3 q
    (fun S => f (S.image σ)) (subspaceRankCone_pullback_map σ hf) hchk

private lemma imRays_mem :
    SubspaceRankCone 4 imU34.toVec ∧ SubspaceRankCone 4 imU24.toVec ∧
    SubspaceRankCone 4 imQuad5.toVec ∧
    SubspaceRankCone 4 imU23_0.toVec ∧ SubspaceRankCone 4 imU23_1.toVec ∧
    SubspaceRankCone 4 imU23_2.toVec ∧ SubspaceRankCone 4 imU23_3.toVec ∧
    SubspaceRankCone 4 imStar_0.toVec ∧ SubspaceRankCone 4 imStar_1.toVec ∧
    SubspaceRankCone 4 imStar_2.toVec ∧ SubspaceRankCone 4 imStar_3.toVec ∧
    SubspaceRankCone 4 imPlane_0.toVec ∧ SubspaceRankCone 4 imPlane_1.toVec ∧
    SubspaceRankCone 4 imPlane_2.toVec ∧ SubspaceRankCone 4 imPlane_3.toVec ∧
    SubspaceRankCone 4 imSpan_0.toVec ∧ SubspaceRankCone 4 imSpan_1.toVec ∧
    SubspaceRankCone 4 imSpan_2.toVec ∧ SubspaceRankCone 4 imSpan_3.toVec ∧
    SubspaceRankCone 4 imDup_01.toVec ∧ SubspaceRankCone 4 imDup_02.toVec ∧
    SubspaceRankCone 4 imDup_03.toVec ∧ SubspaceRankCone 4 imDup_12.toVec ∧
    SubspaceRankCone 4 imDup_13.toVec ∧ SubspaceRankCone 4 imDup_23.toVec :=
  ⟨rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayU34Nat rayU34_mem (by decide),
   rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayU24Nat rayU24_mem (by decide),
   rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayQuad5Nat rayQuad5_mem (by decide),
   rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayU23Nat rayU23_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 1) rayU23Nat rayU23_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 2) rayU23Nat rayU23_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 3) rayU23Nat rayU23_mem (by decide),
   rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayStar4Nat rayStar4_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 1) rayStar4Nat rayStar4_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 2) rayStar4Nat rayStar4_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 3) rayStar4Nat rayStar4_mem (by decide),
   rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayPlaneNat rayPlane_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 1) rayPlaneNat rayPlane_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 2) rayPlaneNat rayPlane_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 3) rayPlaneNat rayPlane_mem (by decide),
   rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayU23SpanNat rayU23Span_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 1) rayU23SpanNat rayU23Span_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 2) rayU23SpanNat rayU23Span_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 3) rayU23SpanNat rayU23Span_mem (by decide),
   rayIMeas_mem_of_int_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rayDupNat rayDup_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 1 2) rayDupNat rayDup_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 1 3) rayDupNat rayDup_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 2) rayDupNat rayDup_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 3) rayDupNat rayDup_mem (by decide),
   rayIMeas_perm_of_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) rayDupNat rayDup_mem (by decide)⟩

private def peelStep (m r : IMeas4) (c : ℝ) : IMeas4 where
  s0 := m.s0 - c * r.s0
  s1 := m.s1 - c * r.s1
  s2 := m.s2 - c * r.s2
  s3 := m.s3 - c * r.s3
  p01 := m.p01 - c * r.p01
  p02 := m.p02 - c * r.p02
  p03 := m.p03 - c * r.p03
  p12 := m.p12 - c * r.p12
  p13 := m.p13 - c * r.p13
  p23 := m.p23 - c * r.p23
  t0 := m.t0 - c * r.t0
  t1 := m.t1 - c * r.t1
  t2 := m.t2 - c * r.t2
  t3 := m.t3 - c * r.t3
  q := m.q - c * r.q

private lemma peelStep_mem {m r : IMeas4} {c : ℝ} (hc : 0 ≤ c) (hr : SubspaceRankCone 4 r.toVec)
    (hrem : SubspaceRankCone 4 (peelStep m r c).toVec) : SubspaceRankCone 4 m.toVec := by
  have hcr : SubspaceRankCone 4
      (⟨c * r.s0, c * r.s1, c * r.s2, c * r.s3, c * r.p01, c * r.p02, c * r.p03, c * r.p12,
        c * r.p13, c * r.p23, c * r.t0, c * r.t1, c * r.t2, c * r.t3, c * r.q⟩ : IMeas4).toVec := by
    rw [IMeas4.toVec_smul]; exact SubspaceRankCone.smul hc hr
  exact IMeas4.toVec_add_of_sub hcr hrem

-- Stage 2: given `s = 0`, `p ≥ 0`, `t ≥ 0`, `q ≤ 0`, and all `6` mutual informations `I(i;j) ≥ 0`,
-- one monotone pass over the `20` Stage-2 rays reduces `q` to `0` (`SubspaceRankCone 4 m.toVec`).
private def Stage2Valid (m : IMeas4) : Prop :=
  0 ≤ m.s0 ∧ 0 ≤ m.s1 ∧ 0 ≤ m.s2 ∧ 0 ≤ m.s3 ∧
  0 ≤ m.p01 ∧ 0 ≤ m.p02 ∧ 0 ≤ m.p03 ∧ 0 ≤ m.p12 ∧ 0 ≤ m.p13 ∧ 0 ≤ m.p23 ∧
  0 ≤ m.t0 ∧ 0 ≤ m.t1 ∧ 0 ≤ m.t2 ∧ 0 ≤ m.t3 ∧
  m.q ≤ 0 ∧
  0 ≤ m.p01 + m.t2 + m.t3 + m.q ∧
  0 ≤ m.p02 + m.t1 + m.t3 + m.q ∧
  0 ≤ m.p03 + m.t1 + m.t2 + m.q ∧
  0 ≤ m.p12 + m.t0 + m.t3 + m.q ∧
  0 ≤ m.p13 + m.t0 + m.t2 + m.q ∧
  0 ≤ m.p23 + m.t0 + m.t1 + m.q

private lemma stage2_h1zero (ta tb tc td pab pac pad pbc pbd pcd D : ℝ)
    (_hDpos : 0 < D) (_hta : ta = 0) (htb : 0 < tb) (htc : 0 < tc) (htd : 0 < td)
    (hpab : 0 ≤ pab) (hpac : 0 ≤ pac) (hpad : 0 ≤ pad)
    (hpbc : 0 ≤ pbc) (hpbd : 0 ≤ pbd) (hpcd : 0 ≤ pcd)
    (h1 : D ≤ pab + tc + td) (h2 : D ≤ pac + tb + td) (h3 : D ≤ pad + tb + tc)
    (h4 : D ≤ pbc + td) (h5 : D ≤ pbd + tc) (h6 : D ≤ pcd + tb)
    (hS : pbc = 0 ∨ pbd = 0 ∨ pcd = 0)
    (hSp : pab + tc + td = D ∨ pac + tb + td = D ∨ pad + tb + tc = D)
    (hPd : pad = 0 ∨ pbd = 0 ∨ pcd = 0)
    (hPc : pac = 0 ∨ pbc = 0 ∨ pcd = 0)
    (hPb : pab = 0 ∨ pbc = 0 ∨ pbd = 0)
    (hDab : pcd = 0 ∨ pab + tc + td = D)
    (hDac : pbd = 0 ∨ pac + tb + td = D)
    (_hDad : pbc = 0 ∨ pad + tb + tc = D) : False := by
  rcases hS with rfl | rfl | rfl
  · have hIab : D < pab + tc + td := by linarith
    have hIac : D < pac + tb + td := by linarith
    have hIad : pad + tb + tc = D := by rcases hSp with h | h | h <;> linarith
    rcases hPd with h | h | h
    · have hpcd0 : pcd = 0 := by rcases hDab with h' | h' <;> linarith
      linarith
    · linarith
    · linarith
  · have hIab : D < pab + tc + td := by linarith
    have hIad : D < pad + tb + tc := by linarith
    have hIac : pac + tb + td = D := by rcases hSp with h | h | h <;> linarith
    rcases hPc with h | h | h
    · have hpcd0 : pcd = 0 := by rcases hDab with h' | h' <;> linarith
      linarith
    · linarith
    · linarith
  · have hIac : D < pac + tb + td := by linarith
    have hIad : D < pad + tb + tc := by linarith
    have hIab : pab + tc + td = D := by rcases hSp with h | h | h <;> linarith
    rcases hPb with h | h | h
    · have hpbd0 : pbd = 0 := by rcases hDac with h' | h' <;> linarith
      linarith
    · linarith
    · linarith

private lemma stage2_h2zero (tc td pab pac pad pbc pbd pcd D : ℝ)
    (hDpos : 0 < D) (htc : 0 < tc) (_htd : 0 < td)
    (hpab : 0 ≤ pab) (_hpac : 0 ≤ pac) (_hpad : 0 ≤ pad)
    (_hpbc : 0 ≤ pbc) (_hpbd : 0 ≤ pbd) (_hpcd : 0 ≤ pcd)
    (h1 : D ≤ pcd) (h2 : D ≤ pac + td) (h3 : D ≤ pbc + td)
    (h4 : D ≤ pad + tc) (h5 : D ≤ pbd + tc)
    (hPc : pac = 0 ∨ pbc = 0 ∨ pcd = 0)
    (hPd : pad = 0 ∨ pbd = 0 ∨ pcd = 0)
    (hDab : pcd = 0 ∨ pab + tc + td = D) : False := by
  have htdD : D ≤ td := by rcases hPc with h | h | h <;> linarith
  have htcD : D ≤ tc := by rcases hPd with h | h | h <;> linarith
  rcases hDab with h | h <;> linarith

private lemma stage2_mzero {a b : ℝ} (h : min a b = 0) : a = 0 ∨ b = 0 := by
  rcases le_total a b with hab | hba
  · left; rwa [min_eq_left hab] at h
  · right; rwa [min_eq_right hba] at h

private lemma stage2_zP {q t a b c : ℝ} (hq : q < 0) (ht : 0 < t)
    (h : min (-q) (min t (min a (min b c))) = 0) : a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases stage2_mzero h with h | h; · linarith
  rcases stage2_mzero h with h | h; · linarith
  rcases stage2_mzero h with h | h; · exact Or.inl h
  exact Or.inr (stage2_mzero h)

private lemma stage2_zS {q t1 t2 t3 a b c : ℝ} (hq : q < 0)
    (h : min (-q / 2) (min (min t1 (min t2 t3)) (min a (min b c))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3) : a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases stage2_mzero h with h | h; · linarith
  rcases stage2_mzero h with h | h
  · rcases stage2_mzero h with h | h; · linarith
    rcases stage2_mzero h with h | h <;> linarith
  · rcases stage2_mzero h with h | h; · exact Or.inl h
    exact Or.inr (stage2_mzero h)

private lemma stage2_zD {q p t1 t2 I : ℝ} (hq : q < 0)
    (h : min (-q) (min p (min t1 (min t2 I))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) : p = 0 ∨ I = 0 := by
  rcases stage2_mzero h with h | h; · linarith
  rcases stage2_mzero h with h | h; · exact Or.inl h
  rcases stage2_mzero h with h | h; · linarith
  rcases stage2_mzero h with h | h; · linarith
  exact Or.inr h

private lemma stage2_zSp {q t1 t2 t3 i1 i2 i3 : ℝ} (hq : q < 0)
    (h : min (-q) (min (min t1 (min t2 t3)) (min i1 (min i2 i3))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3) : i1 = 0 ∨ i2 = 0 ∨ i3 = 0 := by
  rcases stage2_mzero h with h | h; · linarith
  rcases stage2_mzero h with h | h
  · rcases stage2_mzero h with h | h; · linarith
    rcases stage2_mzero h with h | h <;> linarith
  · rcases stage2_mzero h with h | h; · exact Or.inl h
    exact Or.inr (stage2_mzero h)

private lemma stage2_contradiction_of_all_zero {m : IMeas4} (hv : Stage2Valid m) (hD : m.q < 0)
    (hU24 : min (-m.q / 2) (min (min m.t0 m.t1) (min m.t2 m.t3)) = 0)
    (hS0 : min (-m.q / 2) (min (min m.t1 (min m.t2 m.t3)) (min m.p12 (min m.p13 m.p23))) = 0)
    (hS1 : min (-m.q / 2) (min (min m.t0 (min m.t2 m.t3)) (min m.p02 (min m.p03 m.p23))) = 0)
    (hS2 : min (-m.q / 2) (min (min m.t0 (min m.t1 m.t3)) (min m.p01 (min m.p03 m.p13))) = 0)
    (hS3 : min (-m.q / 2) (min (min m.t0 (min m.t1 m.t2)) (min m.p01 (min m.p02 m.p12))) = 0)
    (hP0 : min (-m.q) (min m.t0 (min m.p01 (min m.p02 m.p03))) = 0)
    (hP1 : min (-m.q) (min m.t1 (min m.p01 (min m.p12 m.p13))) = 0)
    (hP2 : min (-m.q) (min m.t2 (min m.p02 (min m.p12 m.p23))) = 0)
    (hP3 : min (-m.q) (min m.t3 (min m.p03 (min m.p13 m.p23))) = 0)
    (hQ5 : min (-m.q) (min (min m.p01 (min m.p02 m.p03)) (min m.p12 (min m.p13 m.p23))) = 0)
    (hD01 : min (-m.q) (min m.p23 (min m.t2 (min m.t3 (m.p01 + m.t2 + m.t3 + m.q)))) = 0)
    (hD02 : min (-m.q) (min m.p13 (min m.t1 (min m.t3 (m.p02 + m.t1 + m.t3 + m.q)))) = 0)
    (hD03 : min (-m.q) (min m.p12 (min m.t1 (min m.t2 (m.p03 + m.t1 + m.t2 + m.q)))) = 0)
    (hD12 : min (-m.q) (min m.p03 (min m.t0 (min m.t3 (m.p12 + m.t0 + m.t3 + m.q)))) = 0)
    (hD13 : min (-m.q) (min m.p02 (min m.t0 (min m.t2 (m.p13 + m.t0 + m.t2 + m.q)))) = 0)
    (hD23 : min (-m.q) (min m.p01 (min m.t0 (min m.t1 (m.p23 + m.t0 + m.t1 + m.q)))) = 0)
    (hSp0 : min (-m.q) (min (min m.t1 (min m.t2 m.t3))
      (min (m.p01 + m.t2 + m.t3 + m.q) (min (m.p02 + m.t1 + m.t3 + m.q) (m.p03 + m.t1 + m.t2 + m.q)))) = 0)
    (hSp1 : min (-m.q) (min (min m.t0 (min m.t2 m.t3))
      (min (m.p01 + m.t2 + m.t3 + m.q) (min (m.p12 + m.t0 + m.t3 + m.q) (m.p13 + m.t0 + m.t2 + m.q)))) = 0)
    (hSp2 : min (-m.q) (min (min m.t0 (min m.t1 m.t3))
      (min (m.p02 + m.t1 + m.t3 + m.q) (min (m.p12 + m.t0 + m.t3 + m.q) (m.p23 + m.t0 + m.t1 + m.q)))) = 0)
    (hSp3 : min (-m.q) (min (min m.t0 (min m.t1 m.t2))
      (min (m.p03 + m.t1 + m.t2 + m.q) (min (m.p13 + m.t0 + m.t2 + m.q) (m.p23 + m.t0 + m.t1 + m.q)))) = 0) :
    False := by
  rcases hv with ⟨_, _, _, _, hp01, hp02, hp03, hp12, hp13, hp23, ht0, ht1, ht2, ht3, _,
    hI01, hI02, hI03, hI12, hI13, hI23⟩
  have hDpos : 0 < -m.q := by linarith
  have zU24 : m.t0 = 0 ∨ m.t1 = 0 ∨ m.t2 = 0 ∨ m.t3 = 0 := by
    rcases stage2_mzero hU24 with h | h; · linarith
    rcases stage2_mzero h with h | h <;> rcases stage2_mzero h with h | h <;> tauto
  have zQ5 : m.p01 = 0 ∨ m.p02 = 0 ∨ m.p03 = 0 ∨ m.p12 = 0 ∨ m.p13 = 0 ∨ m.p23 = 0 := by
    rcases stage2_mzero hQ5 with h | h; · linarith
    rcases stage2_mzero h with h | h <;> rcases stage2_mzero h with h | h
    · exact Or.inl h
    · rcases stage2_mzero h with h | h <;> tauto
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases stage2_mzero h with h | h <;> tauto
  rcases eq_or_lt_of_le ht0 with e0 | g0 <;> rcases eq_or_lt_of_le ht1 with e1 | g1 <;>
    rcases eq_or_lt_of_le ht2 with e2 | g2 <;> rcases eq_or_lt_of_le ht3 with e3 | g3
  · rcases zQ5 with h | h | h | h | h | h <;> linarith
  · rcases stage2_zP hD g3 hP3 with h | h | h <;> linarith
  · rcases stage2_zP hD g2 hP2 with h | h | h <;> linarith
  · exact stage2_h2zero m.t2 m.t3 m.p01 m.p02 m.p03 m.p12 m.p13 m.p23 (-m.q) hDpos g2 g3
      hp01 hp02 hp03 hp12 hp13 hp23 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (stage2_zP hD g2 hP2) (stage2_zP hD g3 hP3)
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD01 g2 g3))
  · rcases stage2_zP hD g1 hP1 with h | h | h <;> linarith
  · exact stage2_h2zero m.t1 m.t3 m.p02 m.p01 m.p03 m.p12 m.p23 m.p13 (-m.q) hDpos g1 g3
      hp02 hp01 hp03 hp12 hp23 hp13 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (stage2_zP hD g1 hP1)
      (by rcases stage2_zP hD g3 hP3 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD02 g1 g3))
  · exact stage2_h2zero m.t1 m.t2 m.p03 m.p01 m.p02 m.p13 m.p23 m.p12 (-m.q) hDpos g1 g2
      hp03 hp01 hp02 hp13 hp23 hp12 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (by rcases stage2_zP hD g1 hP1 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (by rcases stage2_zP hD g2 hP2 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD03 g1 g2))
  · exact stage2_h1zero m.t0 m.t1 m.t2 m.t3 m.p01 m.p02 m.p03 m.p12 m.p13 m.p23 (-m.q) hDpos
      e0.symm g1 g2 g3 hp01 hp02 hp03 hp12 hp13 hp23
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (stage2_zS hD hS0 g1 g2 g3)
      (by rcases stage2_zSp hD hSp0 g1 g2 g3 with h | h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith)))
      (stage2_zP hD g3 hP3) (stage2_zP hD g2 hP2) (stage2_zP hD g1 hP1)
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD01 g2 g3))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD02 g1 g3))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD03 g1 g2))
  · rcases stage2_zP hD g0 hP0 with h | h | h <;> linarith
  · exact stage2_h2zero m.t0 m.t3 m.p12 m.p01 m.p13 m.p02 m.p23 m.p03 (-m.q) hDpos g0 g3
      hp12 hp01 hp13 hp02 hp23 hp03 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (stage2_zP hD g0 hP0)
      (by rcases stage2_zP hD g3 hP3 with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD12 g0 g3))
  · exact stage2_h2zero m.t0 m.t2 m.p13 m.p01 m.p12 m.p03 m.p23 m.p02 (-m.q) hDpos g0 g2
      hp13 hp01 hp12 hp03 hp23 hp02 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (by rcases stage2_zP hD g0 hP0 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (by rcases stage2_zP hD g2 hP2 with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD13 g0 g2))
  · exact stage2_h1zero m.t1 m.t0 m.t2 m.t3 m.p01 m.p12 m.p13 m.p02 m.p03 m.p23 (-m.q) hDpos
      e1.symm g0 g2 g3 hp01 hp12 hp13 hp02 hp03 hp23
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (stage2_zS hD hS1 g0 g2 g3)
      (by rcases stage2_zSp hD hSp1 g0 g2 g3 with h | h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith)))
      (by rcases stage2_zP hD g3 hP3 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (by rcases stage2_zP hD g2 hP2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (stage2_zP hD g0 hP0)
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD01 g2 g3))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD12 g0 g3))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD13 g0 g2))
  · exact stage2_h2zero m.t0 m.t1 m.p23 m.p02 m.p12 m.p03 m.p13 m.p01 (-m.q) hDpos g0 g1
      hp23 hp02 hp12 hp03 hp13 hp01 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (by rcases stage2_zP hD g0 hP0 with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      (by rcases stage2_zP hD g1 hP1 with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD23 g0 g1))
  · exact stage2_h1zero m.t2 m.t0 m.t1 m.t3 m.p02 m.p12 m.p23 m.p01 m.p03 m.p13 (-m.q) hDpos
      e2.symm g0 g1 g3 hp02 hp12 hp23 hp01 hp03 hp13
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (stage2_zS hD hS2 g0 g1 g3)
      (by rcases stage2_zSp hD hSp2 g0 g1 g3 with h | h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith)))
      (by rcases stage2_zP hD g3 hP3 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
      (by rcases stage2_zP hD g1 hP1 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (by rcases stage2_zP hD g0 hP0 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD02 g1 g3))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD12 g0 g3))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD23 g0 g1))
  · exact stage2_h1zero m.t3 m.t0 m.t1 m.t2 m.p03 m.p13 m.p23 m.p01 m.p02 m.p12 (-m.q) hDpos
      e3.symm g0 g1 g2 hp03 hp13 hp23 hp01 hp02 hp12
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (stage2_zS hD hS3 g0 g1 g2)
      (by rcases stage2_zSp hD hSp3 g0 g1 g2 with h | h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith)))
      (by rcases stage2_zP hD g2 hP2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
      (by rcases stage2_zP hD g1 hP1 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
      (by rcases stage2_zP hD g0 hP0 with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD03 g1 g2))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD13 g0 g2))
      (Or.imp id (fun h => by linarith) (stage2_zD hD hD23 g0 g1))
  · rcases zU24 with h | h | h | h <;> linarith

-- Monotonicity relation between Stage-2 states: every monitored quantity only decreases.
private def Stage2Le (m' m : IMeas4) : Prop :=
  -m'.q ≤ -m.q ∧
  m'.p01 ≤ m.p01 ∧ m'.p02 ≤ m.p02 ∧ m'.p03 ≤ m.p03 ∧
  m'.p12 ≤ m.p12 ∧ m'.p13 ≤ m.p13 ∧ m'.p23 ≤ m.p23 ∧
  m'.t0 ≤ m.t0 ∧ m'.t1 ≤ m.t1 ∧ m'.t2 ≤ m.t2 ∧ m'.t3 ≤ m.t3 ∧
  m'.p01 + m'.t2 + m'.t3 + m'.q ≤ m.p01 + m.t2 + m.t3 + m.q ∧
  m'.p02 + m'.t1 + m'.t3 + m'.q ≤ m.p02 + m.t1 + m.t3 + m.q ∧
  m'.p03 + m'.t1 + m'.t2 + m'.q ≤ m.p03 + m.t1 + m.t2 + m.q ∧
  m'.p12 + m'.t0 + m'.t3 + m'.q ≤ m.p12 + m.t0 + m.t3 + m.q ∧
  m'.p13 + m'.t0 + m'.t2 + m'.q ≤ m.p13 + m.t0 + m.t2 + m.q ∧
  m'.p23 + m'.t0 + m'.t1 + m'.q ≤ m.p23 + m.t0 + m.t1 + m.q

private lemma Stage2Le.trans {a b c : IMeas4} (h1 : Stage2Le a b) (h2 : Stage2Le b c) :
    Stage2Le a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

-- Clean general lemma for ANY Stage-2 ray step (`q = -1` or `q = -2`)!
private lemma peel_stage2_general {x r : IMeas4} {c : ℝ}
    (hx : Stage2Valid x) (hc : 0 ≤ c)
    (hs : r.s0 = 0 ∧ r.s1 = 0 ∧ r.s2 = 0 ∧ r.s3 = 0)
    (hrnn : 0 ≤ r.p01 ∧ 0 ≤ r.p02 ∧ 0 ≤ r.p03 ∧ 0 ≤ r.p12 ∧ 0 ≤ r.p13 ∧ 0 ≤ r.p23 ∧
      0 ≤ r.t0 ∧ 0 ≤ r.t1 ∧ 0 ≤ r.t2 ∧ 0 ≤ r.t3 ∧ r.q ≤ 0)
    (hId : 0 ≤ r.p01 + r.t2 + r.t3 + r.q ∧ 0 ≤ r.p02 + r.t1 + r.t3 + r.q ∧
      0 ≤ r.p03 + r.t1 + r.t2 + r.q ∧ 0 ≤ r.p12 + r.t0 + r.t3 + r.q ∧
      0 ≤ r.p13 + r.t0 + r.t2 + r.q ∧ 0 ≤ r.p23 + r.t0 + r.t1 + r.q)
    (hbound : c * (-r.q) ≤ -x.q ∧
      c * r.p01 ≤ x.p01 ∧ c * r.p02 ≤ x.p02 ∧ c * r.p03 ≤ x.p03 ∧
      c * r.p12 ≤ x.p12 ∧ c * r.p13 ≤ x.p13 ∧ c * r.p23 ≤ x.p23 ∧
      c * r.t0 ≤ x.t0 ∧ c * r.t1 ≤ x.t1 ∧ c * r.t2 ≤ x.t2 ∧ c * r.t3 ≤ x.t3 ∧
      c * (r.p01 + r.t2 + r.t3 + r.q) ≤ x.p01 + x.t2 + x.t3 + x.q ∧
      c * (r.p02 + r.t1 + r.t3 + r.q) ≤ x.p02 + x.t1 + x.t3 + x.q ∧
      c * (r.p03 + r.t1 + r.t2 + r.q) ≤ x.p03 + x.t1 + x.t2 + x.q ∧
      c * (r.p12 + r.t0 + r.t3 + r.q) ≤ x.p12 + x.t0 + x.t3 + x.q ∧
      c * (r.p13 + r.t0 + r.t2 + r.q) ≤ x.p13 + x.t0 + x.t2 + x.q ∧
      c * (r.p23 + r.t0 + r.t1 + r.q) ≤ x.p23 + x.t0 + x.t1 + x.q) :
    Stage2Valid (peelStep x r c) ∧ Stage2Le (peelStep x r c) x := by
  rcases hx with ⟨hs0, hs1, hs2, hs3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hs with ⟨rs0, rs1, rs2, rs3⟩
  rcases hrnn with ⟨rp01, rp02, rp03, rp12, rp13, rp23, rt0, rt1, rt2, rt3, rq⟩
  rcases hId with ⟨d1, d2, d3, d4, d5, d6⟩
  rcases hbound with ⟨bq, b01, b02, b03, b12, b13, b23, bt0, bt1, bt2, bt3,
    bI1, bI2, bI3, bI4, bI5, bI6⟩
  unfold Stage2Valid Stage2Le peelStep
  have hmq : 0 ≤ c * (-r.q) := mul_nonneg hc (by linarith)
  refine ⟨⟨by rw [rs0, mul_zero, sub_zero]; exact hs0,
    by rw [rs1, mul_zero, sub_zero]; exact hs1,
    by rw [rs2, mul_zero, sub_zero]; exact hs2,
    by rw [rs3, mul_zero, sub_zero]; exact hs3,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith,
     by linarith [mul_nonneg hc rp01], by linarith [mul_nonneg hc rp02],
     by linarith [mul_nonneg hc rp03], by linarith [mul_nonneg hc rp12],
     by linarith [mul_nonneg hc rp13], by linarith [mul_nonneg hc rp23],
     by linarith [mul_nonneg hc rt0], by linarith [mul_nonneg hc rt1],
     by linarith [mul_nonneg hc rt2], by linarith [mul_nonneg hc rt3],
     by linarith [mul_nonneg hc d1], by linarith [mul_nonneg hc d2],
     by linarith [mul_nonneg hc d3], by linarith [mul_nonneg hc d4],
     by linarith [mul_nonneg hc d5], by linarith [mul_nonneg hc d6]⟩⟩

private lemma min_eq_zero_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b = 0) : a = 0 := by
  linarith

private lemma min_sub_const (a b c : ℝ) : min (a - c) (b - c) = min a b - c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h c)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h c)]

private lemma imeas_toVec_mem_of_nonneg (m : IMeas4)
    (hs0 : 0 ≤ m.s0) (hs1 : 0 ≤ m.s1) (hs2 : 0 ≤ m.s2) (hs3 : 0 ≤ m.s3)
    (hp01 : 0 ≤ m.p01) (hp02 : 0 ≤ m.p02) (hp03 : 0 ≤ m.p03)
    (hp12 : 0 ≤ m.p12) (hp13 : 0 ≤ m.p13) (hp23 : 0 ≤ m.p23)
    (ht0 : 0 ≤ m.t0) (ht1 : 0 ≤ m.t1) (ht2 : 0 ≤ m.t2) (ht3 : 0 ≤ m.t3)
    (hq : 0 ≤ m.q) : SubspaceRankCone 4 m.toVec := by
  refine muToVec_mem_of_nonneg fun A => ?_
  rcases finset_fin4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IMeas4.toAtom, fin4Mask] <;> assumption

private lemma mz2 {a₁ a₂ b₁ b₂ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂)
    (hz : min b₁ b₂ = 0) : min a₁ a₂ = 0 := by
  have hnn : 0 ≤ min a₁ a₂ := le_min h1 h2
  have hle : min a₁ a₂ ≤ min b₁ b₂ := min_le_min l1 l2
  linarith

private lemma mz5 {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅)
    (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂) (l3 : a₃ ≤ b₃) (l4 : a₄ ≤ b₄) (l5 : a₅ ≤ b₅)
    (hz : min b₁ (min b₂ (min b₃ (min b₄ b₅))) = 0) :
    min a₁ (min a₂ (min a₃ (min a₄ a₅))) = 0 :=
  mz2 h1 (le_min h2 (le_min h3 (le_min h4 h5))) l1
    (min_le_min l2 (min_le_min l3 (min_le_min l4 l5))) hz

private lemma mz7 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅) (h6 : 0 ≤ a₆)
    (h7 : 0 ≤ a₇) (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂) (l3 : a₃ ≤ b₃) (l4 : a₄ ≤ b₄) (l5 : a₅ ≤ b₅)
    (l6 : a₆ ≤ b₆) (l7 : a₇ ≤ b₇)
    (hz : min b₁ (min (min b₂ (min b₃ b₄)) (min b₅ (min b₆ b₇))) = 0) :
    min a₁ (min (min a₂ (min a₃ a₄)) (min a₅ (min a₆ a₇))) = 0 :=
  mz2 h1 (le_min (le_min h2 (le_min h3 h4)) (le_min h5 (le_min h6 h7))) l1
    (min_le_min (min_le_min l2 (min_le_min l3 l4)) (min_le_min l5 (min_le_min l6 l7))) hz

private lemma stage2_peel_first10 {m : IMeas4} (hv : Stage2Valid m) :
    ∃ m10 : IMeas4, Stage2Valid m10 ∧
      min (-m10.q / 2) (min (min m10.t0 m10.t1) (min m10.t2 m10.t3)) = 0 ∧
      min (-m10.q / 2) (min (min m10.t1 (min m10.t2 m10.t3)) (min m10.p12 (min m10.p13 m10.p23))) = 0 ∧
      min (-m10.q / 2) (min (min m10.t0 (min m10.t2 m10.t3)) (min m10.p02 (min m10.p03 m10.p23))) = 0 ∧
      min (-m10.q / 2) (min (min m10.t0 (min m10.t1 m10.t3)) (min m10.p01 (min m10.p03 m10.p13))) = 0 ∧
      min (-m10.q / 2) (min (min m10.t0 (min m10.t1 m10.t2)) (min m10.p01 (min m10.p02 m10.p12))) = 0 ∧
      min (-m10.q) (min m10.t0 (min m10.p01 (min m10.p02 m10.p03))) = 0 ∧
      min (-m10.q) (min m10.t1 (min m10.p01 (min m10.p12 m10.p13))) = 0 ∧
      min (-m10.q) (min m10.t2 (min m10.p02 (min m10.p12 m10.p23))) = 0 ∧
      min (-m10.q) (min m10.t3 (min m10.p03 (min m10.p13 m10.p23))) = 0 ∧
      min (-m10.q) (min (min m10.p01 (min m10.p02 m10.p03)) (min m10.p12 (min m10.p13 m10.p23))) = 0 ∧
      (SubspaceRankCone 4 m10.toVec → SubspaceRankCone 4 m.toVec) := by
  have hm := imRays_mem
  -- First 10 sequential peels (U24, Star0..3, Plane0..3, Quad5)!
  let m0 := m
  let cU24 := min (-m0.q / 2) (min (min m0.t0 m0.t1) (min m0.t2 m0.t3))
  let m1 := peelStep m0 imU24 cU24
  have hcU24 : 0 ≤ cU24 := le_min (by linarith [hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (le_min (le_min hv.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1)
      (le_min hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  have ⟨hv1, hl1⟩ : Stage2Valid m1 ∧ Stage2Le m1 m0 := peel_stage2_general hv hcU24
    (by simp [imU24, rayIMeas]) (by simp [imU24, rayIMeas]) (by norm_num [imU24, rayIMeas])
    (by dsimp [imU24, rayIMeas]; push_cast
        have hle : cU24 ≤ cU24 := le_rfl
        conv_rhs at hle => dsimp only [cU24]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3⟩, ⟨b4, b5⟩⟩
        rcases hv with ⟨_, _, _, _, hp01, hp02, hp03, hp12, hp13, hp23, _, _, _, _, _,
          hI1, hI2, hI3, hI4, hI5, hI6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzU24 : min (-m1.q / 2) (min (min m1.t0 m1.t1) (min m1.t2 m1.t3)) = 0 := by
    dsimp [m1, peelStep, imU24, rayIMeas]; push_cast
    have hq : -(m0.q - cU24 * -2) / 2 = -m0.q / 2 - cU24 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cU24
  -- Star4_0..3
  let cS0 := min (-m1.q / 2) (min (min m1.t1 (min m1.t2 m1.t3)) (min m1.p12 (min m1.p13 m1.p23)))
  let m2 := peelStep m1 imStar_0 cS0
  have hcS0 : 0 ≤ cS0 := by
    rcases hv1 with ⟨_, _, _, _, _, _, _, hp12, hp13, hp23, _, ht1, ht2, ht3, hq, _⟩
    exact le_min (by linarith) (le_min (le_min ht1 (le_min ht2 ht3)) (le_min hp12 (le_min hp13 hp23)))
  have ⟨hv2, hl2⟩ : Stage2Valid m2 ∧ Stage2Le m2 m1 := peel_stage2_general hv1 hcS0
    (by simp [imStar_0, rayIMeas]) (by simp [imStar_0, rayIMeas]) (by norm_num [imStar_0, rayIMeas])
    (by dsimp [imStar_0, rayIMeas]; push_cast
        have hle : cS0 ≤ cS0 := le_rfl
        conv_rhs at hle => dsimp only [cS0]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv1 with ⟨_, _, _, _, a, b, c, _, _, _, d, _, _, _, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzS0 : min (-m2.q / 2) (min (min m2.t1 (min m2.t2 m2.t3)) (min m2.p12 (min m2.p13 m2.p23))) = 0 := by
    dsimp [m2, peelStep, imStar_0, rayIMeas]; push_cast
    have hq : -(m1.q - cS0 * -2) / 2 = -m1.q / 2 - cS0 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cS0
  let cS1 := min (-m2.q / 2) (min (min m2.t0 (min m2.t2 m2.t3)) (min m2.p02 (min m2.p03 m2.p23)))
  let m3 := peelStep m2 imStar_1 cS1
  have hcS1 : 0 ≤ cS1 := by
    rcases hv2 with ⟨_, _, _, _, _, hp02, hp03, _, _, hp23, ht0, _, ht2, ht3, hq, _⟩
    exact le_min (by linarith) (le_min (le_min ht0 (le_min ht2 ht3)) (le_min hp02 (le_min hp03 hp23)))
  have ⟨hv3, hl3⟩ : Stage2Valid m3 ∧ Stage2Le m3 m2 := peel_stage2_general hv2 hcS1
    (by simp [imStar_1, rayIMeas]) (by simp [imStar_1, rayIMeas]) (by norm_num [imStar_1, rayIMeas])
    (by dsimp [imStar_1, rayIMeas]; push_cast
        have hle : cS1 ≤ cS1 := le_rfl
        conv_rhs at hle => dsimp only [cS1]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv2 with ⟨_, _, _, _, a, _, _, b, c, _, _, d, _, _, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzS1 : min (-m3.q / 2) (min (min m3.t0 (min m3.t2 m3.t3)) (min m3.p02 (min m3.p03 m3.p23))) = 0 := by
    dsimp [m3, peelStep, imStar_1, rayIMeas]; push_cast
    have hq : -(m2.q - cS1 * -2) / 2 = -m2.q / 2 - cS1 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cS1
  let cS2 := min (-m3.q / 2) (min (min m3.t0 (min m3.t1 m3.t3)) (min m3.p01 (min m3.p03 m3.p13)))
  let m4 := peelStep m3 imStar_2 cS2
  have hcS2 : 0 ≤ cS2 := by
    rcases hv3 with ⟨_, _, _, _, hp01, _, hp03, _, hp13, _, ht0, ht1, _, ht3, hq, _⟩
    exact le_min (by linarith) (le_min (le_min ht0 (le_min ht1 ht3)) (le_min hp01 (le_min hp03 hp13)))
  have ⟨hv4, hl4⟩ : Stage2Valid m4 ∧ Stage2Le m4 m3 := peel_stage2_general hv3 hcS2
    (by simp [imStar_2, rayIMeas]) (by simp [imStar_2, rayIMeas]) (by norm_num [imStar_2, rayIMeas])
    (by dsimp [imStar_2, rayIMeas]; push_cast
        have hle : cS2 ≤ cS2 := le_rfl
        conv_rhs at hle => dsimp only [cS2]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv3 with ⟨_, _, _, _, _, a, _, b, _, c, _, _, d, _, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzS2 : min (-m4.q / 2) (min (min m4.t0 (min m4.t1 m4.t3)) (min m4.p01 (min m4.p03 m4.p13))) = 0 := by
    dsimp [m4, peelStep, imStar_2, rayIMeas]; push_cast
    have hq : -(m3.q - cS2 * -2) / 2 = -m3.q / 2 - cS2 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cS2
  let cS3 := min (-m4.q / 2) (min (min m4.t0 (min m4.t1 m4.t2)) (min m4.p01 (min m4.p02 m4.p12)))
  let m5 := peelStep m4 imStar_3 cS3
  have hcS3 : 0 ≤ cS3 := by
    rcases hv4 with ⟨_, _, _, _, hp01, hp02, _, hp12, _, _, ht0, ht1, ht2, _, hq, _⟩
    exact le_min (by linarith) (le_min (le_min ht0 (le_min ht1 ht2)) (le_min hp01 (le_min hp02 hp12)))
  have ⟨hv5, hl5⟩ : Stage2Valid m5 ∧ Stage2Le m5 m4 := peel_stage2_general hv4 hcS3
    (by simp [imStar_3, rayIMeas]) (by simp [imStar_3, rayIMeas]) (by norm_num [imStar_3, rayIMeas])
    (by dsimp [imStar_3, rayIMeas]; push_cast
        have hle : cS3 ≤ cS3 := le_rfl
        conv_rhs at hle => dsimp only [cS3]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv4 with ⟨_, _, _, _, _, _, a, _, b, c, _, _, _, d, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzS3 : min (-m5.q / 2) (min (min m5.t0 (min m5.t1 m5.t2)) (min m5.p01 (min m5.p02 m5.p12))) = 0 := by
    dsimp [m5, peelStep, imStar_3, rayIMeas]; push_cast
    have hq : -(m4.q - cS3 * -2) / 2 = -m4.q / 2 - cS3 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cS3
  -- Plane_0..3
  let cP0 := min (-m5.q) (min m5.t0 (min m5.p01 (min m5.p02 m5.p03)))
  let m6 := peelStep m5 imPlane_0 cP0
  have hcP0 : 0 ≤ cP0 := by
    rcases hv5 with ⟨_, _, _, _, hp01, hp02, hp03, _, _, _, ht0, _, _, _, hq, _⟩
    exact le_min (by linarith) (le_min ht0 (le_min hp01 (le_min hp02 hp03)))
  have ⟨hv6, hl6⟩ : Stage2Valid m6 ∧ Stage2Le m6 m5 := peel_stage2_general hv5 hcP0
    (by simp [imPlane_0, rayIMeas]) (by simp [imPlane_0, rayIMeas]) (by norm_num [imPlane_0, rayIMeas])
    (by dsimp [imPlane_0, rayIMeas]; push_cast
        have hle : cP0 ≤ cP0 := le_rfl
        conv_rhs at hle => dsimp only [cP0]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv5 with ⟨_, _, _, _, _, _, _, a, b, c, _, d, e, f, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzP0 : min (-m6.q) (min m6.t0 (min m6.p01 (min m6.p02 m6.p03))) = 0 := by
    dsimp [m6, peelStep, imPlane_0, rayIMeas]; push_cast
    have hq : -(m5.q - cP0 * -1) = -m5.q - cP0 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cP0
  let cP1 := min (-m6.q) (min m6.t1 (min m6.p01 (min m6.p12 m6.p13)))
  let m7 := peelStep m6 imPlane_1 cP1
  have hcP1 : 0 ≤ cP1 := by
    rcases hv6 with ⟨_, _, _, _, hp01, _, _, hp12, hp13, _, _, ht1, _, _, hq, _⟩
    exact le_min (by linarith) (le_min ht1 (le_min hp01 (le_min hp12 hp13)))
  have ⟨hv7, hl7⟩ : Stage2Valid m7 ∧ Stage2Le m7 m6 := peel_stage2_general hv6 hcP1
    (by simp [imPlane_1, rayIMeas]) (by simp [imPlane_1, rayIMeas]) (by norm_num [imPlane_1, rayIMeas])
    (by dsimp [imPlane_1, rayIMeas]; push_cast
        have hle : cP1 ≤ cP1 := le_rfl
        conv_rhs at hle => dsimp only [cP1]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv6 with ⟨_, _, _, _, _, a, b, _, _, c, d, _, e, f, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzP1 : min (-m7.q) (min m7.t1 (min m7.p01 (min m7.p12 m7.p13))) = 0 := by
    dsimp [m7, peelStep, imPlane_1, rayIMeas]; push_cast
    have hq : -(m6.q - cP1 * -1) = -m6.q - cP1 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cP1
  let cP2 := min (-m7.q) (min m7.t2 (min m7.p02 (min m7.p12 m7.p23)))
  let m8 := peelStep m7 imPlane_2 cP2
  have hcP2 : 0 ≤ cP2 := by
    rcases hv7 with ⟨_, _, _, _, _, hp02, _, hp12, _, hp23, _, _, ht2, _, hq, _⟩
    exact le_min (by linarith) (le_min ht2 (le_min hp02 (le_min hp12 hp23)))
  have ⟨hv8, hl8⟩ : Stage2Valid m8 ∧ Stage2Le m8 m7 := peel_stage2_general hv7 hcP2
    (by simp [imPlane_2, rayIMeas]) (by simp [imPlane_2, rayIMeas]) (by norm_num [imPlane_2, rayIMeas])
    (by dsimp [imPlane_2, rayIMeas]; push_cast
        have hle : cP2 ≤ cP2 := le_rfl
        conv_rhs at hle => dsimp only [cP2]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv7 with ⟨_, _, _, _, a, _, b, _, c, _, d, e, _, f, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzP2 : min (-m8.q) (min m8.t2 (min m8.p02 (min m8.p12 m8.p23))) = 0 := by
    dsimp [m8, peelStep, imPlane_2, rayIMeas]; push_cast
    have hq : -(m7.q - cP2 * -1) = -m7.q - cP2 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cP2
  let cP3 := min (-m8.q) (min m8.t3 (min m8.p03 (min m8.p13 m8.p23)))
  let m9 := peelStep m8 imPlane_3 cP3
  have hcP3 : 0 ≤ cP3 := by
    rcases hv8 with ⟨_, _, _, _, _, _, hp03, _, hp13, hp23, _, _, _, ht3, hq, _⟩
    exact le_min (by linarith) (le_min ht3 (le_min hp03 (le_min hp13 hp23)))
  have ⟨hv9, hl9⟩ : Stage2Valid m9 ∧ Stage2Le m9 m8 := peel_stage2_general hv8 hcP3
    (by simp [imPlane_3, rayIMeas]) (by simp [imPlane_3, rayIMeas]) (by norm_num [imPlane_3, rayIMeas])
    (by dsimp [imPlane_3, rayIMeas]; push_cast
        have hle : cP3 ≤ cP3 := le_rfl
        conv_rhs at hle => dsimp only [cP3]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv8 with ⟨_, _, _, _, a, b, _, c, _, _, d, e, f, _, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzP3 : min (-m9.q) (min m9.t3 (min m9.p03 (min m9.p13 m9.p23))) = 0 := by
    dsimp [m9, peelStep, imPlane_3, rayIMeas]; push_cast
    have hq : -(m8.q - cP3 * -1) = -m8.q - cP3 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cP3
  -- Quad5
  let cQ5 := min (-m9.q) (min (min m9.p01 (min m9.p02 m9.p03)) (min m9.p12 (min m9.p13 m9.p23)))
  let m10 := peelStep m9 imQuad5 cQ5
  have hcQ5 : 0 ≤ cQ5 := by
    rcases hv9 with ⟨_, _, _, _, a, b, c, d, e, f, _, _, _, _, hq, _⟩
    exact le_min (by linarith) (le_min (le_min a (le_min b c)) (le_min d (le_min e f)))
  have ⟨hv10, hl10⟩ : Stage2Valid m10 ∧ Stage2Le m10 m9 := peel_stage2_general hv9 hcQ5
    (by simp [imQuad5, rayIMeas]) (by simp [imQuad5, rayIMeas]) (by norm_num [imQuad5, rayIMeas])
    (by dsimp [imQuad5, rayIMeas]; push_cast
        have hle : cQ5 ≤ cQ5 := le_rfl
        conv_rhs at hle => dsimp only [cQ5]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv9 with ⟨_, _, _, _, _, _, _, _, _, _, t0, t1, t2, t3, _, e1, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzQ5 : min (-m10.q) (min (min m10.p01 (min m10.p02 m10.p03)) (min m10.p12 (min m10.p13 m10.p23))) = 0 := by
    dsimp [m10, peelStep, imQuad5, rayIMeas]; push_cast
    have hq : -(m9.q - cQ5 * -1) = -m9.q - cQ5 := by ring
    rw [hq]; simp only [mul_one, min_sub_const]; exact sub_self cQ5
  have l9_10 := hl10
  have l8_10 := l9_10.trans hl9
  have l7_10 := l8_10.trans hl8
  have l6_10 := l7_10.trans hl7
  have l5_10 := l6_10.trans hl6
  have l4_10 := l5_10.trans hl5
  have l3_10 := l4_10.trans hl4
  have l2_10 := l3_10.trans hl3
  have l1_10 := l2_10.trans hl2
  have ⟨_, _, _, _, p01, p02, p03, p12, p13, p23, t0, t1, t2, t3, qle, _⟩ := hv10
  have hq2 : 0 ≤ -m10.q / 2 := by linarith
  have hq1 : 0 ≤ -m10.q := by linarith
  refine ⟨m10, hv10,
    mz2 hq2 (le_min (le_min t0 t1) (le_min t2 t3)) (by linarith [l1_10.1])
      (min_le_min (min_le_min l1_10.2.2.2.2.2.2.2.1 l1_10.2.2.2.2.2.2.2.2.1)
        (min_le_min l1_10.2.2.2.2.2.2.2.2.2.1 l1_10.2.2.2.2.2.2.2.2.2.2.1)) hzU24,
    mz7 hq2 t1 t2 t3 p12 p13 p23 (by linarith [l2_10.1])
      l2_10.2.2.2.2.2.2.2.2.1 l2_10.2.2.2.2.2.2.2.2.2.1 l2_10.2.2.2.2.2.2.2.2.2.2.1
      l2_10.2.2.2.2.1 l2_10.2.2.2.2.2.1 l2_10.2.2.2.2.2.2.1 hzS0,
    mz7 hq2 t0 t2 t3 p02 p03 p23 (by linarith [l3_10.1])
      l3_10.2.2.2.2.2.2.2.1 l3_10.2.2.2.2.2.2.2.2.2.1 l3_10.2.2.2.2.2.2.2.2.2.2.1
      l3_10.2.2.1 l3_10.2.2.2.1 l3_10.2.2.2.2.2.2.1 hzS1,
    mz7 hq2 t0 t1 t3 p01 p03 p13 (by linarith [l4_10.1])
      l4_10.2.2.2.2.2.2.2.1 l4_10.2.2.2.2.2.2.2.2.1 l4_10.2.2.2.2.2.2.2.2.2.2.1
      l4_10.2.1 l4_10.2.2.2.1 l4_10.2.2.2.2.2.1 hzS2,
    mz7 hq2 t0 t1 t2 p01 p02 p12 (by linarith [l5_10.1])
      l5_10.2.2.2.2.2.2.2.1 l5_10.2.2.2.2.2.2.2.2.1 l5_10.2.2.2.2.2.2.2.2.2.1
      l5_10.2.1 l5_10.2.2.1 l5_10.2.2.2.2.1 hzS3,
    mz5 hq1 t0 p01 p02 p03 l6_10.1 l6_10.2.2.2.2.2.2.2.1 l6_10.2.1 l6_10.2.2.1
      l6_10.2.2.2.1 hzP0,
    mz5 hq1 t1 p01 p12 p13 l7_10.1 l7_10.2.2.2.2.2.2.2.2.1 l7_10.2.1 l7_10.2.2.2.2.1
      l7_10.2.2.2.2.2.1 hzP1,
    mz5 hq1 t2 p02 p12 p23 l8_10.1 l8_10.2.2.2.2.2.2.2.2.2.1 l8_10.2.2.1 l8_10.2.2.2.2.1
      l8_10.2.2.2.2.2.2.1 hzP2,
    mz5 hq1 t3 p03 p13 p23 l9_10.1 l9_10.2.2.2.2.2.2.2.2.2.2.1 l9_10.2.2.2.1
      l9_10.2.2.2.2.2.1 l9_10.2.2.2.2.2.2.1 hzP3,
    hzQ5,
    fun hm10 =>
      peelStep_mem hcU24 hm.2.1
        (peelStep_mem hcS0 hm.2.2.2.2.2.2.2.1
        (peelStep_mem hcS1 hm.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcS2 hm.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcS3 hm.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcP0 hm.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcP1 hm.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcP2 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcP3 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcQ5 hm.2.2.1 hm10)))))))))⟩

private lemma stage2_peel_dup6 {m10 : IMeas4} (hv10 : Stage2Valid m10) :
    ∃ m16 : IMeas4, Stage2Valid m16 ∧ Stage2Le m16 m10 ∧
      min (-m16.q) (min m16.p23 (min m16.t2 (min m16.t3 (m16.p01 + m16.t2 + m16.t3 + m16.q)))) = 0 ∧
      min (-m16.q) (min m16.p13 (min m16.t1 (min m16.t3 (m16.p02 + m16.t1 + m16.t3 + m16.q)))) = 0 ∧
      min (-m16.q) (min m16.p12 (min m16.t1 (min m16.t2 (m16.p03 + m16.t1 + m16.t2 + m16.q)))) = 0 ∧
      min (-m16.q) (min m16.p03 (min m16.t0 (min m16.t3 (m16.p12 + m16.t0 + m16.t3 + m16.q)))) = 0 ∧
      min (-m16.q) (min m16.p02 (min m16.t0 (min m16.t2 (m16.p13 + m16.t0 + m16.t2 + m16.q)))) = 0 ∧
      min (-m16.q) (min m16.p01 (min m16.t0 (min m16.t1 (m16.p23 + m16.t0 + m16.t1 + m16.q)))) = 0 ∧
      (SubspaceRankCone 4 m16.toVec → SubspaceRankCone 4 m10.toVec) := by
  have hm := imRays_mem
  -- Dup_01..23
  let cD01 := min (-m10.q) (min m10.p23 (min m10.t2 (min m10.t3 (m10.p01 + m10.t2 + m10.t3 + m10.q))))
  let m11 := peelStep m10 imDup_01 cD01
  have hcD01 : 0 ≤ cD01 := by
    rcases hv10 with ⟨_, _, _, _, _, _, _, _, _, p23, _, _, t2, t3, hq, hI01, _⟩
    exact le_min (by linarith) (le_min p23 (le_min t2 (le_min t3 hI01)))
  have ⟨hv11, hl11⟩ : Stage2Valid m11 ∧ Stage2Le m11 m10 := peel_stage2_general hv10 hcD01
    (by simp [imDup_01, rayIMeas]) (by simp [imDup_01, rayIMeas]) (by norm_num [imDup_01, rayIMeas])
    (by dsimp [imDup_01, rayIMeas]; push_cast
        have hle : cD01 ≤ cD01 := le_rfl
        conv_rhs at hle => dsimp only [cD01]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv10 with ⟨_, _, _, _, a, b, c, d, e, _, t0, t1, _, _, _, _, e2, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzD01 : min (-m11.q) (min m11.p23 (min m11.t2 (min m11.t3 (m11.p01 + m11.t2 + m11.t3 + m11.q)))) = 0 := by
    dsimp [m11, peelStep, imDup_01, rayIMeas]; push_cast
    have h1 : -(m10.q - cD01 * -1) = -m10.q - cD01 := by ring
    have h2 : m10.p01 - cD01 * 0 + (m10.t2 - cD01 * 1) + (m10.t3 - cD01 * 1) + (m10.q - cD01 * -1) =
        (m10.p01 + m10.t2 + m10.t3 + m10.q) - cD01 := by ring
    rw [h1, h2]; simp only [mul_one, min_sub_const]; exact sub_self cD01
  let cD02 := min (-m11.q) (min m11.p13 (min m11.t1 (min m11.t3 (m11.p02 + m11.t1 + m11.t3 + m11.q))))
  let m12 := peelStep m11 imDup_02 cD02
  have hcD02 : 0 ≤ cD02 := by
    rcases hv11 with ⟨_, _, _, _, _, _, _, _, p13, _, _, t1, _, t3, hq, _, hI02, _⟩
    exact le_min (by linarith) (le_min p13 (le_min t1 (le_min t3 hI02)))
  have ⟨hv12, hl12⟩ : Stage2Valid m12 ∧ Stage2Le m12 m11 := peel_stage2_general hv11 hcD02
    (by simp [imDup_02, rayIMeas]) (by simp [imDup_02, rayIMeas]) (by norm_num [imDup_02, rayIMeas])
    (by dsimp [imDup_02, rayIMeas]; push_cast
        have hle : cD02 ≤ cD02 := le_rfl
        conv_rhs at hle => dsimp only [cD02]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv11 with ⟨_, _, _, _, a, b, c, d, _, e, t0, _, t2, _, _, e1, _, e3, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzD02 : min (-m12.q) (min m12.p13 (min m12.t1 (min m12.t3 (m12.p02 + m12.t1 + m12.t3 + m12.q)))) = 0 := by
    dsimp [m12, peelStep, imDup_02, rayIMeas]; push_cast
    have h1 : -(m11.q - cD02 * -1) = -m11.q - cD02 := by ring
    have h2 : m11.p02 - cD02 * 0 + (m11.t1 - cD02 * 1) + (m11.t3 - cD02 * 1) + (m11.q - cD02 * -1) =
        (m11.p02 + m11.t1 + m11.t3 + m11.q) - cD02 := by ring
    rw [h1, h2]; simp only [mul_one, min_sub_const]; exact sub_self cD02
  let cD03 := min (-m12.q) (min m12.p12 (min m12.t1 (min m12.t2 (m12.p03 + m12.t1 + m12.t2 + m12.q))))
  let m13 := peelStep m12 imDup_03 cD03
  have hcD03 : 0 ≤ cD03 := by
    rcases hv12 with ⟨_, _, _, _, _, _, _, p12, _, _, _, t1, t2, _, hq, _, _, hI03, _⟩
    exact le_min (by linarith) (le_min p12 (le_min t1 (le_min t2 hI03)))
  have ⟨hv13, hl13⟩ : Stage2Valid m13 ∧ Stage2Le m13 m12 := peel_stage2_general hv12 hcD03
    (by simp [imDup_03, rayIMeas]) (by simp [imDup_03, rayIMeas]) (by norm_num [imDup_03, rayIMeas])
    (by dsimp [imDup_03, rayIMeas]; push_cast
        have hle : cD03 ≤ cD03 := le_rfl
        conv_rhs at hle => dsimp only [cD03]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv12 with ⟨_, _, _, _, a, b, c, _, d, e, t0, _, _, t3, _, e1, e2, _, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzD03 : min (-m13.q) (min m13.p12 (min m13.t1 (min m13.t2 (m13.p03 + m13.t1 + m13.t2 + m13.q)))) = 0 := by
    dsimp [m13, peelStep, imDup_03, rayIMeas]; push_cast
    have h1 : -(m12.q - cD03 * -1) = -m12.q - cD03 := by ring
    have h2 : m12.p03 - cD03 * 0 + (m12.t1 - cD03 * 1) + (m12.t2 - cD03 * 1) + (m12.q - cD03 * -1) =
        (m12.p03 + m12.t1 + m12.t2 + m12.q) - cD03 := by ring
    rw [h1, h2]; simp only [mul_one, min_sub_const]; exact sub_self cD03
  let cD12 := min (-m13.q) (min m13.p03 (min m13.t0 (min m13.t3 (m13.p12 + m13.t0 + m13.t3 + m13.q))))
  let m14 := peelStep m13 imDup_12 cD12
  have hcD12 : 0 ≤ cD12 := by
    rcases hv13 with ⟨_, _, _, _, _, _, p03, _, _, _, t0, _, _, t3, hq, _, _, _, hI12, _⟩
    exact le_min (by linarith) (le_min p03 (le_min t0 (le_min t3 hI12)))
  have ⟨hv14, hl14⟩ : Stage2Valid m14 ∧ Stage2Le m14 m13 := peel_stage2_general hv13 hcD12
    (by simp [imDup_12, rayIMeas]) (by simp [imDup_12, rayIMeas]) (by norm_num [imDup_12, rayIMeas])
    (by dsimp [imDup_12, rayIMeas]; push_cast
        have hle : cD12 ≤ cD12 := le_rfl
        conv_rhs at hle => dsimp only [cD12]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv13 with ⟨_, _, _, _, a, b, _, c, d, e, _, t1, t2, _, _, e1, e2, e3, _, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzD12 : min (-m14.q) (min m14.p03 (min m14.t0 (min m14.t3 (m14.p12 + m14.t0 + m14.t3 + m14.q)))) = 0 := by
    dsimp [m14, peelStep, imDup_12, rayIMeas]; push_cast
    have h1 : -(m13.q - cD12 * -1) = -m13.q - cD12 := by ring
    have h2 : m13.p12 - cD12 * 0 + (m13.t0 - cD12 * 1) + (m13.t3 - cD12 * 1) + (m13.q - cD12 * -1) =
        (m13.p12 + m13.t0 + m13.t3 + m13.q) - cD12 := by ring
    rw [h1, h2]; simp only [mul_one, min_sub_const]; exact sub_self cD12
  let cD13 := min (-m14.q) (min m14.p02 (min m14.t0 (min m14.t2 (m14.p13 + m14.t0 + m14.t2 + m14.q))))
  let m15 := peelStep m14 imDup_13 cD13
  have hcD13 : 0 ≤ cD13 := by
    rcases hv14 with ⟨_, _, _, _, _, p02, _, _, _, _, t0, _, t2, _, hq, _, _, _, _, hI13, _⟩
    exact le_min (by linarith) (le_min p02 (le_min t0 (le_min t2 hI13)))
  have ⟨hv15, hl15⟩ : Stage2Valid m15 ∧ Stage2Le m15 m14 := peel_stage2_general hv14 hcD13
    (by simp [imDup_13, rayIMeas]) (by simp [imDup_13, rayIMeas]) (by norm_num [imDup_13, rayIMeas])
    (by dsimp [imDup_13, rayIMeas]; push_cast
        have hle : cD13 ≤ cD13 := le_rfl
        conv_rhs at hle => dsimp only [cD13]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv14 with ⟨_, _, _, _, a, _, b, c, d, e, _, t1, _, t3, _, e1, e2, e3, e4, _, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzD13 : min (-m15.q) (min m15.p02 (min m15.t0 (min m15.t2 (m15.p13 + m15.t0 + m15.t2 + m15.q)))) = 0 := by
    dsimp [m15, peelStep, imDup_13, rayIMeas]; push_cast
    have h1 : -(m14.q - cD13 * -1) = -m14.q - cD13 := by ring
    have h2 : m14.p13 - cD13 * 0 + (m14.t0 - cD13 * 1) + (m14.t2 - cD13 * 1) + (m14.q - cD13 * -1) =
        (m14.p13 + m14.t0 + m14.t2 + m14.q) - cD13 := by ring
    rw [h1, h2]; simp only [mul_one, min_sub_const]; exact sub_self cD13
  let cD23 := min (-m15.q) (min m15.p01 (min m15.t0 (min m15.t1 (m15.p23 + m15.t0 + m15.t1 + m15.q))))
  let m16 := peelStep m15 imDup_23 cD23
  have hcD23 : 0 ≤ cD23 := by
    rcases hv15 with ⟨_, _, _, _, p01, _, _, _, _, _, t0, t1, _, _, hq, _, _, _, _, _, hI23⟩
    exact le_min (by linarith) (le_min p01 (le_min t0 (le_min t1 hI23)))
  have ⟨hv16, hl16⟩ : Stage2Valid m16 ∧ Stage2Le m16 m15 := peel_stage2_general hv15 hcD23
    (by simp [imDup_23, rayIMeas]) (by simp [imDup_23, rayIMeas]) (by norm_num [imDup_23, rayIMeas])
    (by dsimp [imDup_23, rayIMeas]; push_cast
        have hle : cD23 ≤ cD23 := le_rfl
        conv_rhs at hle => dsimp only [cD23]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, b2, b3, b4, b5⟩
        rcases hv15 with ⟨_, _, _, _, _, a, b, c, d, e, _, _, t2, t3, _, e1, e2, e3, e4, e5, _⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzD23 : min (-m16.q) (min m16.p01 (min m16.t0 (min m16.t1 (m16.p23 + m16.t0 + m16.t1 + m16.q)))) = 0 := by
    dsimp [m16, peelStep, imDup_23, rayIMeas]; push_cast
    have h1 : -(m15.q - cD23 * -1) = -m15.q - cD23 := by ring
    have h2 : m15.p23 - cD23 * 0 + (m15.t0 - cD23 * 1) + (m15.t1 - cD23 * 1) + (m15.q - cD23 * -1) =
        (m15.p23 + m15.t0 + m15.t1 + m15.q) - cD23 := by ring
    rw [h1, h2]; simp only [mul_one, min_sub_const]; exact sub_self cD23
  -- Span_0..3
  have l15_16 := hl16
  have l14_16 := l15_16.trans hl15
  have l13_16 := l14_16.trans hl14
  have l12_16 := l13_16.trans hl13
  have l11_16 := l12_16.trans hl12
  have l10_16 := l11_16.trans hl11
  have ⟨_, _, _, _, p01, p02, p03, p12, p13, p23, t0, t1, t2, t3, qle,
    i01, i02, i03, i12, i13, _⟩ := hv16
  have hq1 : 0 ≤ -m16.q := by linarith
  refine ⟨m16, hv16, l10_16,
    mz5 hq1 p23 t2 t3 i01 l11_16.1 l11_16.2.2.2.2.2.2.1 l11_16.2.2.2.2.2.2.2.2.2.1
      l11_16.2.2.2.2.2.2.2.2.2.2.1 l11_16.2.2.2.2.2.2.2.2.2.2.2.1 hzD01,
    mz5 hq1 p13 t1 t3 i02 l12_16.1 l12_16.2.2.2.2.2.1 l12_16.2.2.2.2.2.2.2.2.1
      l12_16.2.2.2.2.2.2.2.2.2.2.1 l12_16.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD02,
    mz5 hq1 p12 t1 t2 i03 l13_16.1 l13_16.2.2.2.2.1 l13_16.2.2.2.2.2.2.2.2.1
      l13_16.2.2.2.2.2.2.2.2.2.1 l13_16.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD03,
    mz5 hq1 p03 t0 t3 i12 l14_16.1 l14_16.2.2.2.1 l14_16.2.2.2.2.2.2.2.1
      l14_16.2.2.2.2.2.2.2.2.2.2.1 l14_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD12,
    mz5 hq1 p02 t0 t2 i13 l15_16.1 l15_16.2.2.1 l15_16.2.2.2.2.2.2.2.1
      l15_16.2.2.2.2.2.2.2.2.2.1 l15_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD13,
    hzD23,
    fun hm16 =>
      peelStep_mem hcD01 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcD02 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcD03 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcD12 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcD13 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (peelStep_mem hcD23 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm16)))))⟩

private lemma stage2_peel_complete {m : IMeas4} (hv : Stage2Valid m) :
    SubspaceRankCone 4 m.toVec := by
  have hm := imRays_mem
  obtain ⟨m10, hv10, hzU24, hzS0, hzS1, hzS2, hzS3, hzP0, hzP1, hzP2, hzP3, hzQ5, hunwind10⟩ :=
    stage2_peel_first10 hv
  obtain ⟨m16, hv16, l10_16, hzD01, hzD02, hzD03, hzD12, hzD13, hzD23, hunwind6⟩ :=
    stage2_peel_dup6 hv10
  let cSp0 := min (-m16.q) (min (min m16.t1 (min m16.t2 m16.t3))
    (min (m16.p01 + m16.t2 + m16.t3 + m16.q)
      (min (m16.p02 + m16.t1 + m16.t3 + m16.q) (m16.p03 + m16.t1 + m16.t2 + m16.q))))
  let m17 := peelStep m16 imSpan_0 cSp0
  have hcSp0 : 0 ≤ cSp0 := by
    rcases hv16 with ⟨_, _, _, _, _, _, _, _, _, _, _, t1, t2, t3, hq, i1, i2, i3, _⟩
    exact le_min (by linarith) (le_min (le_min t1 (le_min t2 t3)) (le_min i1 (le_min i2 i3)))
  have ⟨hv17, hl17⟩ : Stage2Valid m17 ∧ Stage2Le m17 m16 := peel_stage2_general hv16 hcSp0
    (by simp [imSpan_0, rayIMeas]) (by simp [imSpan_0, rayIMeas]) (by norm_num [imSpan_0, rayIMeas])
    (by dsimp [imSpan_0, rayIMeas]; push_cast
        have hle : cSp0 ≤ cSp0 := le_rfl
        conv_rhs at hle => dsimp only [cSp0]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv16 with ⟨_, _, _, _, a, b, c, d, e, f, t0, _, _, _, _, _, _, _, e4, e5, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzSp0 : min (-m17.q) (min (min m17.t1 (min m17.t2 m17.t3))
      (min (m17.p01 + m17.t2 + m17.t3 + m17.q)
        (min (m17.p02 + m17.t1 + m17.t3 + m17.q) (m17.p03 + m17.t1 + m17.t2 + m17.q)))) = 0 := by
    dsimp [m17, peelStep, imSpan_0, rayIMeas]; push_cast
    have hq : -(m16.q - cSp0 * -1) = -m16.q - cSp0 := by ring
    have h1 : m16.p01 - cSp0 * 0 + (m16.t2 - cSp0 * 1) + (m16.t3 - cSp0 * 1) + (m16.q - cSp0 * -1) =
        (m16.p01 + m16.t2 + m16.t3 + m16.q) - cSp0 := by ring
    have h2 : m16.p02 - cSp0 * 0 + (m16.t1 - cSp0 * 1) + (m16.t3 - cSp0 * 1) + (m16.q - cSp0 * -1) =
        (m16.p02 + m16.t1 + m16.t3 + m16.q) - cSp0 := by ring
    have h3 : m16.p03 - cSp0 * 0 + (m16.t1 - cSp0 * 1) + (m16.t2 - cSp0 * 1) + (m16.q - cSp0 * -1) =
        (m16.p03 + m16.t1 + m16.t2 + m16.q) - cSp0 := by ring
    rw [hq, h1, h2, h3]; simp only [mul_one, min_sub_const]; exact sub_self cSp0
  let cSp1 := min (-m17.q) (min (min m17.t0 (min m17.t2 m17.t3))
    (min (m17.p01 + m17.t2 + m17.t3 + m17.q)
      (min (m17.p12 + m17.t0 + m17.t3 + m17.q) (m17.p13 + m17.t0 + m17.t2 + m17.q))))
  let m18 := peelStep m17 imSpan_1 cSp1
  have hcSp1 : 0 ≤ cSp1 := by
    rcases hv17 with ⟨_, _, _, _, _, _, _, _, _, _, t0, _, t2, t3, hq, i1, _, _, i4, i5, _⟩
    exact le_min (by linarith) (le_min (le_min t0 (le_min t2 t3)) (le_min i1 (le_min i4 i5)))
  have ⟨hv18, hl18⟩ : Stage2Valid m18 ∧ Stage2Le m18 m17 := peel_stage2_general hv17 hcSp1
    (by simp [imSpan_1, rayIMeas]) (by simp [imSpan_1, rayIMeas]) (by norm_num [imSpan_1, rayIMeas])
    (by dsimp [imSpan_1, rayIMeas]; push_cast
        have hle : cSp1 ≤ cSp1 := le_rfl
        conv_rhs at hle => dsimp only [cSp1]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv17 with ⟨_, _, _, _, a, b, c, d, e, f, _, t1, _, _, _, _, e2, e3, _, _, e6⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzSp1 : min (-m18.q) (min (min m18.t0 (min m18.t2 m18.t3))
      (min (m18.p01 + m18.t2 + m18.t3 + m18.q)
        (min (m18.p12 + m18.t0 + m18.t3 + m18.q) (m18.p13 + m18.t0 + m18.t2 + m18.q)))) = 0 := by
    dsimp [m18, peelStep, imSpan_1, rayIMeas]; push_cast
    have hq : -(m17.q - cSp1 * -1) = -m17.q - cSp1 := by ring
    have h1 : m17.p01 - cSp1 * 0 + (m17.t2 - cSp1 * 1) + (m17.t3 - cSp1 * 1) + (m17.q - cSp1 * -1) =
        (m17.p01 + m17.t2 + m17.t3 + m17.q) - cSp1 := by ring
    have h2 : m17.p12 - cSp1 * 0 + (m17.t0 - cSp1 * 1) + (m17.t3 - cSp1 * 1) + (m17.q - cSp1 * -1) =
        (m17.p12 + m17.t0 + m17.t3 + m17.q) - cSp1 := by ring
    have h3 : m17.p13 - cSp1 * 0 + (m17.t0 - cSp1 * 1) + (m17.t2 - cSp1 * 1) + (m17.q - cSp1 * -1) =
        (m17.p13 + m17.t0 + m17.t2 + m17.q) - cSp1 := by ring
    rw [hq, h1, h2, h3]; simp only [mul_one, min_sub_const]; exact sub_self cSp1
  let cSp2 := min (-m18.q) (min (min m18.t0 (min m18.t1 m18.t3))
    (min (m18.p02 + m18.t1 + m18.t3 + m18.q)
      (min (m18.p12 + m18.t0 + m18.t3 + m18.q) (m18.p23 + m18.t0 + m18.t1 + m18.q))))
  let m19 := peelStep m18 imSpan_2 cSp2
  have hcSp2 : 0 ≤ cSp2 := by
    rcases hv18 with ⟨_, _, _, _, _, _, _, _, _, _, t0, t1, _, t3, hq, _, i2, _, i4, _, i6⟩
    exact le_min (by linarith) (le_min (le_min t0 (le_min t1 t3)) (le_min i2 (le_min i4 i6)))
  have ⟨hv19, hl19⟩ : Stage2Valid m19 ∧ Stage2Le m19 m18 := peel_stage2_general hv18 hcSp2
    (by simp [imSpan_2, rayIMeas]) (by simp [imSpan_2, rayIMeas]) (by norm_num [imSpan_2, rayIMeas])
    (by dsimp [imSpan_2, rayIMeas]; push_cast
        have hle : cSp2 ≤ cSp2 := le_rfl
        conv_rhs at hle => dsimp only [cSp2]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv18 with ⟨_, _, _, _, a, b, c, d, e, f, _, _, t2, _, _, e1, _, e3, _, e5, _⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzSp2 : min (-m19.q) (min (min m19.t0 (min m19.t1 m19.t3))
      (min (m19.p02 + m19.t1 + m19.t3 + m19.q)
        (min (m19.p12 + m19.t0 + m19.t3 + m19.q) (m19.p23 + m19.t0 + m19.t1 + m19.q)))) = 0 := by
    dsimp [m19, peelStep, imSpan_2, rayIMeas]; push_cast
    have hq : -(m18.q - cSp2 * -1) = -m18.q - cSp2 := by ring
    have h1 : m18.p02 - cSp2 * 0 + (m18.t1 - cSp2 * 1) + (m18.t3 - cSp2 * 1) + (m18.q - cSp2 * -1) =
        (m18.p02 + m18.t1 + m18.t3 + m18.q) - cSp2 := by ring
    have h2 : m18.p12 - cSp2 * 0 + (m18.t0 - cSp2 * 1) + (m18.t3 - cSp2 * 1) + (m18.q - cSp2 * -1) =
        (m18.p12 + m18.t0 + m18.t3 + m18.q) - cSp2 := by ring
    have h3 : m18.p23 - cSp2 * 0 + (m18.t0 - cSp2 * 1) + (m18.t1 - cSp2 * 1) + (m18.q - cSp2 * -1) =
        (m18.p23 + m18.t0 + m18.t1 + m18.q) - cSp2 := by ring
    rw [hq, h1, h2, h3]; simp only [mul_one, min_sub_const]; exact sub_self cSp2
  let cSp3 := min (-m19.q) (min (min m19.t0 (min m19.t1 m19.t2))
    (min (m19.p03 + m19.t1 + m19.t2 + m19.q)
      (min (m19.p13 + m19.t0 + m19.t2 + m19.q) (m19.p23 + m19.t0 + m19.t1 + m19.q))))
  let m20 := peelStep m19 imSpan_3 cSp3
  have hcSp3 : 0 ≤ cSp3 := by
    rcases hv19 with ⟨_, _, _, _, _, _, _, _, _, _, t0, t1, t2, _, hq, _, _, i3, _, i5, i6⟩
    exact le_min (by linarith) (le_min (le_min t0 (le_min t1 t2)) (le_min i3 (le_min i5 i6)))
  have ⟨hv20, hl20⟩ : Stage2Valid m20 ∧ Stage2Le m20 m19 := peel_stage2_general hv19 hcSp3
    (by simp [imSpan_3, rayIMeas]) (by simp [imSpan_3, rayIMeas]) (by norm_num [imSpan_3, rayIMeas])
    (by dsimp [imSpan_3, rayIMeas]; push_cast
        have hle : cSp3 ≤ cSp3 := le_rfl
        conv_rhs at hle => dsimp only [cSp3]
        simp only [le_min_iff] at hle
        rcases hle with ⟨b1, ⟨b2, b3, b4⟩, ⟨b5, b6, b7⟩⟩
        rcases hv19 with ⟨_, _, _, _, a, b, c, d, e, f, _, _, _, t3, _, e1, e2, _, e4, _, _⟩
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hzSp3 : min (-m20.q) (min (min m20.t0 (min m20.t1 m20.t2))
      (min (m20.p03 + m20.t1 + m20.t2 + m20.q)
        (min (m20.p13 + m20.t0 + m20.t2 + m20.q) (m20.p23 + m20.t0 + m20.t1 + m20.q)))) = 0 := by
    dsimp [m20, peelStep, imSpan_3, rayIMeas]; push_cast
    have hq : -(m19.q - cSp3 * -1) = -m19.q - cSp3 := by ring
    have h1 : m19.p03 - cSp3 * 0 + (m19.t1 - cSp3 * 1) + (m19.t2 - cSp3 * 1) + (m19.q - cSp3 * -1) =
        (m19.p03 + m19.t1 + m19.t2 + m19.q) - cSp3 := by ring
    have h2 : m19.p13 - cSp3 * 0 + (m19.t0 - cSp3 * 1) + (m19.t2 - cSp3 * 1) + (m19.q - cSp3 * -1) =
        (m19.p13 + m19.t0 + m19.t2 + m19.q) - cSp3 := by ring
    have h3 : m19.p23 - cSp3 * 0 + (m19.t0 - cSp3 * 1) + (m19.t1 - cSp3 * 1) + (m19.q - cSp3 * -1) =
        (m19.p23 + m19.t0 + m19.t1 + m19.q) - cSp3 := by ring
    rw [hq, h1, h2, h3]; simp only [mul_one, min_sub_const]; exact sub_self cSp3
  -- Chain `Stage2Le` from `m16..m19` to `m20`!
  have l19_20 := hl20
  have l18_20 := l19_20.trans hl19
  have l17_20 := l18_20.trans hl18
  have l16_20 := l17_20.trans hl17
  have l10_20 := l16_20.trans l10_16
  have hq20 : m20.q = 0 := by
    by_contra hne
    have hlt : m20.q < 0 := lt_of_le_of_ne hv20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne
    have ⟨_, _, _, _, p01, p02, p03, p12, p13, p23, t0, t1, t2, t3, qle,
      i01, i02, i03, i12, i13, i23⟩ := hv20
    have hq2 : 0 ≤ -m20.q / 2 := by linarith
    have hq1 : 0 ≤ -m20.q := by linarith
    exact stage2_contradiction_of_all_zero hv20 hlt
      (mz2 hq2 (le_min (le_min t0 t1) (le_min t2 t3)) (by linarith [l10_20.1])
        (min_le_min (min_le_min l10_20.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.1)
          (min_le_min l10_20.2.2.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.2.2.1)) hzU24)
      (mz7 hq2 t1 t2 t3 p12 p13 p23 (by linarith [l10_20.1])
        l10_20.2.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.2.2.1
        l10_20.2.2.2.2.1 l10_20.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.1 hzS0)
      (mz7 hq2 t0 t2 t3 p02 p03 p23 (by linarith [l10_20.1])
        l10_20.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.2.2.1
        l10_20.2.2.1 l10_20.2.2.2.1 l10_20.2.2.2.2.2.2.1 hzS1)
      (mz7 hq2 t0 t1 t3 p01 p03 p13 (by linarith [l10_20.1])
        l10_20.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.2.2.1
        l10_20.2.1 l10_20.2.2.2.1 l10_20.2.2.2.2.2.1 hzS2)
      (mz7 hq2 t0 t1 t2 p01 p02 p12 (by linarith [l10_20.1])
        l10_20.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.2.2.2.1
        l10_20.2.1 l10_20.2.2.1 l10_20.2.2.2.2.1 hzS3)
      (mz5 hq1 t0 p01 p02 p03 l10_20.1 l10_20.2.2.2.2.2.2.2.1 l10_20.2.1 l10_20.2.2.1
        l10_20.2.2.2.1 hzP0)
      (mz5 hq1 t1 p01 p12 p13 l10_20.1 l10_20.2.2.2.2.2.2.2.2.1 l10_20.2.1 l10_20.2.2.2.2.1
        l10_20.2.2.2.2.2.1 hzP1)
      (mz5 hq1 t2 p02 p12 p23 l10_20.1 l10_20.2.2.2.2.2.2.2.2.2.1 l10_20.2.2.1 l10_20.2.2.2.2.1
        l10_20.2.2.2.2.2.2.1 hzP2)
      (mz5 hq1 t3 p03 p13 p23 l10_20.1 l10_20.2.2.2.2.2.2.2.2.2.2.1 l10_20.2.2.2.1
        l10_20.2.2.2.2.2.1 l10_20.2.2.2.2.2.2.1 hzP3)
      (mz7 hq1 p01 p02 p03 p12 p13 p23 l10_20.1
        l10_20.2.1 l10_20.2.2.1 l10_20.2.2.2.1 l10_20.2.2.2.2.1 l10_20.2.2.2.2.2.1
        l10_20.2.2.2.2.2.2.1 hzQ5)
      (mz5 hq1 p23 t2 t3 i01 l16_20.1 l16_20.2.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.2.1
        l16_20.2.2.2.2.2.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.2.2.2.1 hzD01)
      (mz5 hq1 p13 t1 t3 i02 l16_20.1 l16_20.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.1
        l16_20.2.2.2.2.2.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD02)
      (mz5 hq1 p12 t1 t2 i03 l16_20.1 l16_20.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.1
        l16_20.2.2.2.2.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD03)
      (mz5 hq1 p03 t0 t3 i12 l16_20.1 l16_20.2.2.2.1 l16_20.2.2.2.2.2.2.2.1
        l16_20.2.2.2.2.2.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD12)
      (mz5 hq1 p02 t0 t2 i13 l16_20.1 l16_20.2.2.1 l16_20.2.2.2.2.2.2.2.1
        l16_20.2.2.2.2.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzD13)
      (mz5 hq1 p01 t0 t1 i23 l16_20.1 l16_20.2.1 l16_20.2.2.2.2.2.2.2.1
        l16_20.2.2.2.2.2.2.2.2.1 l16_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hzD23)
      (mz7 hq1 t1 t2 t3 i01 i02 i03 l17_20.1
        l17_20.2.2.2.2.2.2.2.2.1 l17_20.2.2.2.2.2.2.2.2.2.1 l17_20.2.2.2.2.2.2.2.2.2.2.1
        l17_20.2.2.2.2.2.2.2.2.2.2.2.1 l17_20.2.2.2.2.2.2.2.2.2.2.2.2.1
        l17_20.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzSp0)
      (mz7 hq1 t0 t2 t3 i01 i12 i13 l18_20.1
        l18_20.2.2.2.2.2.2.2.1 l18_20.2.2.2.2.2.2.2.2.2.1 l18_20.2.2.2.2.2.2.2.2.2.2.1
        l18_20.2.2.2.2.2.2.2.2.2.2.2.1 l18_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        l18_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzSp1)
      (mz7 hq1 t0 t1 t3 i02 i12 i23 l19_20.1
        l19_20.2.2.2.2.2.2.2.1 l19_20.2.2.2.2.2.2.2.2.1 l19_20.2.2.2.2.2.2.2.2.2.2.1
        l19_20.2.2.2.2.2.2.2.2.2.2.2.2.1 l19_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        l19_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hzSp2)
      hzSp3
  have hm20 : SubspaceRankCone 4 m20.toVec := by
    rcases hv20 with ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23, t0, t1, t2, t3, _⟩
    exact imeas_toVec_mem_of_nonneg m20 s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 t0 t1 t2 t3
      (by linarith)
  exact hunwind10 (hunwind6
    (peelStep_mem hcSp0 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (peelStep_mem hcSp1 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (peelStep_mem hcSp2 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (peelStep_mem hcSp3 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm20)))))

private lemma stage1_finish_t_nonneg (x : IMeas4) (hx : x.IsIng4)
    (ht0 : 0 ≤ x.t0) (ht1 : 0 ≤ x.t1) (ht2 : 0 ≤ x.t2) (ht3 : 0 ≤ x.t3) :
    SubspaceRankCone 4 x.toVec := by
  rcases le_or_gt 0 x.q with hq | hq
  · rcases hx with ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23, _⟩
    exact imeas_toVec_mem_of_nonneg x s0 s1 s2 s3 p01 p02 p03 p12 p13 p23 ht0 ht1 ht2 ht3 hq
  · rcases hx with ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23,
      _, _, _, _, _, _, _, _, _, _, _, _, i1, i2, i3, i4, i5, i6, _⟩
    exact stage2_peel_complete ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23,
      ht0, ht1, ht2, ht3, hq.le, i1, i2, i3, i4, i5, i6⟩

private lemma stage1_peel_two_a (x : IMeas4) (hx : x.IsIng4)
    (hcase : (x.p01 = 0 ∧ 0 ≤ x.t2 ∧ 0 ≤ x.t3) ∨
      (x.p02 = 0 ∧ 0 ≤ x.t1 ∧ 0 ≤ x.t3) ∨
      (x.p03 = 0 ∧ 0 ≤ x.t1 ∧ 0 ≤ x.t2)) : SubspaceRankCone 4 x.toVec := by
  have hm := imRays_mem
  rcases hx with ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    i1, i2, i3, i4, i5, i6, g1, g2, g3, g4, g5, g6⟩
  rcases hcase with ⟨hp, ht2, ht3⟩ | ⟨hp, ht1, ht3⟩ | ⟨hp, ht1, ht2⟩
  · -- `p01 = 0, t2 ≥ 0, t3 ≥ 0`: peel `c0 = max 0 (-t0)` of `U23_0`, then `c1 = max 0 (-t1)` of `U23_1`!
    let c0 := max 0 (-x.t0); let c1 := max 0 (-x.t1)
    let y := peelStep (peelStep x imU23_0 c0) imU23_1 c1
    have hc0 : 0 ≤ c0 := le_max_left _ _; have hc1 : 0 ≤ c1 := le_max_left _ _
    have hc0_ub1 : c0 ≤ x.p12 := max_le p12 (by linarith)
    have hc0_ub2 : c0 ≤ x.p13 := max_le p13 (by linarith)
    have hc1_ub1 : c1 ≤ x.p02 := max_le p02 (by linarith)
    have hc1_ub2 : c1 ≤ x.p03 := max_le p03 (by linarith)
    have hc01_ub : c0 + c1 ≤ x.p23 := by
      dsimp only [c0, c1]
      rcases le_total 0 (-x.t0) with h0 | h0 <;> rcases le_total 0 (-x.t1) with h1 | h1
      · rw [max_eq_right h0, max_eq_right h1]; linarith
      · rw [max_eq_right h0, max_eq_left h1]; linarith
      · rw [max_eq_left h0, max_eq_right h1]; linarith
      · rw [max_eq_left h0, max_eq_left h1]; linarith
    have ht0_y : 0 ≤ x.t0 + c0 := by linarith [le_max_right (0 : ℝ) (-x.t0)]
    have ht1_y : 0 ≤ x.t1 + c1 := by linarith [le_max_right (0 : ℝ) (-x.t1)]
    refine peelStep_mem hc0 hm.2.2.2.1 (peelStep_mem hc1 hm.2.2.2.2.1 ?_)
    have hy_t : 0 ≤ y.t0 ∧ 0 ≤ y.t1 ∧ 0 ≤ y.t2 ∧ 0 ≤ y.t3 := by
      dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hy_p : 0 ≤ y.p01 ∧ 0 ≤ y.p02 ∧ 0 ≤ y.p03 ∧ 0 ≤ y.p12 ∧ 0 ≤ y.p13 ∧ 0 ≤ y.p23 := by
      dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hy_i : 0 ≤ y.p01 + y.t2 + y.t3 + y.q ∧ 0 ≤ y.p02 + y.t1 + y.t3 + y.q ∧
        0 ≤ y.p03 + y.t1 + y.t2 + y.q ∧ 0 ≤ y.p12 + y.t0 + y.t3 + y.q ∧
        0 ≤ y.p13 + y.t0 + y.t2 + y.q ∧ 0 ≤ y.p23 + y.t0 + y.t1 + y.q := by
      dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases le_or_gt 0 y.q with hq | hq
    · exact imeas_toVec_mem_of_nonneg y
        (by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith)
        hy_p.1 hy_p.2.1 hy_p.2.2.1 hy_p.2.2.2.1 hy_p.2.2.2.2.1 hy_p.2.2.2.2.2
        hy_t.1 hy_t.2.1 hy_t.2.2.1 hy_t.2.2.2 hq
    · exact stage2_peel_complete ⟨by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_1, rayIMeas]; push_cast; linarith,
        hy_p.1, hy_p.2.1, hy_p.2.2.1, hy_p.2.2.2.1, hy_p.2.2.2.2.1, hy_p.2.2.2.2.2,
        hy_t.1, hy_t.2.1, hy_t.2.2.1, hy_t.2.2.2, hq.le,
        hy_i.1, hy_i.2.1, hy_i.2.2.1, hy_i.2.2.2.1, hy_i.2.2.2.2.1, hy_i.2.2.2.2.2⟩
  · -- `p02 = 0, t1 ≥ 0, t3 ≥ 0`: peel `U23_0` and `U23_2`!
    let c0 := max 0 (-x.t0); let c2 := max 0 (-x.t2)
    let y := peelStep (peelStep x imU23_0 c0) imU23_2 c2
    have hc0 : 0 ≤ c0 := le_max_left _ _; have hc2 : 0 ≤ c2 := le_max_left _ _
    have hc0_ub1 : c0 ≤ x.p12 := max_le p12 (by linarith)
    have hc0_ub2 : c0 ≤ x.p23 := max_le p23 (by linarith)
    have hc2_ub1 : c2 ≤ x.p01 := max_le p01 (by linarith)
    have hc2_ub2 : c2 ≤ x.p03 := max_le p03 (by linarith)
    have hc02_ub : c0 + c2 ≤ x.p13 := by
      dsimp only [c0, c2]
      rcases le_total 0 (-x.t0) with h0 | h0 <;> rcases le_total 0 (-x.t2) with h2 | h2
      · rw [max_eq_right h0, max_eq_right h2]; linarith
      · rw [max_eq_right h0, max_eq_left h2]; linarith
      · rw [max_eq_left h0, max_eq_right h2]; linarith
      · rw [max_eq_left h0, max_eq_left h2]; linarith
    have ht0_y : 0 ≤ x.t0 + c0 := by linarith [le_max_right (0 : ℝ) (-x.t0)]
    have ht2_y : 0 ≤ x.t2 + c2 := by linarith [le_max_right (0 : ℝ) (-x.t2)]
    refine peelStep_mem hc0 hm.2.2.2.1 (peelStep_mem hc2 hm.2.2.2.2.2.1 ?_)
    have hy_t : 0 ≤ y.t0 ∧ 0 ≤ y.t1 ∧ 0 ≤ y.t2 ∧ 0 ≤ y.t3 := by
      dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hy_p : 0 ≤ y.p01 ∧ 0 ≤ y.p02 ∧ 0 ≤ y.p03 ∧ 0 ≤ y.p12 ∧ 0 ≤ y.p13 ∧ 0 ≤ y.p23 := by
      dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hy_i : 0 ≤ y.p01 + y.t2 + y.t3 + y.q ∧ 0 ≤ y.p02 + y.t1 + y.t3 + y.q ∧
        0 ≤ y.p03 + y.t1 + y.t2 + y.q ∧ 0 ≤ y.p12 + y.t0 + y.t3 + y.q ∧
        0 ≤ y.p13 + y.t0 + y.t2 + y.q ∧ 0 ≤ y.p23 + y.t0 + y.t1 + y.q := by
      dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases le_or_gt 0 y.q with hq | hq
    · exact imeas_toVec_mem_of_nonneg y
        (by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith)
        hy_p.1 hy_p.2.1 hy_p.2.2.1 hy_p.2.2.2.1 hy_p.2.2.2.2.1 hy_p.2.2.2.2.2
        hy_t.1 hy_t.2.1 hy_t.2.2.1 hy_t.2.2.2 hq
    · exact stage2_peel_complete ⟨by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_2, rayIMeas]; push_cast; linarith,
        hy_p.1, hy_p.2.1, hy_p.2.2.1, hy_p.2.2.2.1, hy_p.2.2.2.2.1, hy_p.2.2.2.2.2,
        hy_t.1, hy_t.2.1, hy_t.2.2.1, hy_t.2.2.2, hq.le,
        hy_i.1, hy_i.2.1, hy_i.2.2.1, hy_i.2.2.2.1, hy_i.2.2.2.2.1, hy_i.2.2.2.2.2⟩
  · -- `p03 = 0, t1 ≥ 0, t2 ≥ 0`: peel `U23_0` and `U23_3`!
    let c0 := max 0 (-x.t0); let c3 := max 0 (-x.t3)
    let y := peelStep (peelStep x imU23_0 c0) imU23_3 c3
    have hc0 : 0 ≤ c0 := le_max_left _ _; have hc3 : 0 ≤ c3 := le_max_left _ _
    have hc0_ub1 : c0 ≤ x.p13 := max_le p13 (by linarith)
    have hc0_ub2 : c0 ≤ x.p23 := max_le p23 (by linarith)
    have hc3_ub1 : c3 ≤ x.p01 := max_le p01 (by linarith)
    have hc3_ub2 : c3 ≤ x.p02 := max_le p02 (by linarith)
    have hc03_ub : c0 + c3 ≤ x.p12 := by
      dsimp only [c0, c3]
      rcases le_total 0 (-x.t0) with h0 | h0 <;> rcases le_total 0 (-x.t3) with h3 | h3
      · rw [max_eq_right h0, max_eq_right h3]; linarith
      · rw [max_eq_right h0, max_eq_left h3]; linarith
      · rw [max_eq_left h0, max_eq_right h3]; linarith
      · rw [max_eq_left h0, max_eq_left h3]; linarith
    have ht0_y : 0 ≤ x.t0 + c0 := by linarith [le_max_right (0 : ℝ) (-x.t0)]
    have ht3_y : 0 ≤ x.t3 + c3 := by linarith [le_max_right (0 : ℝ) (-x.t3)]
    refine peelStep_mem hc0 hm.2.2.2.1 (peelStep_mem hc3 hm.2.2.2.2.2.2.1 ?_)
    have hy_t : 0 ≤ y.t0 ∧ 0 ≤ y.t1 ∧ 0 ≤ y.t2 ∧ 0 ≤ y.t3 := by
      dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hy_p : 0 ≤ y.p01 ∧ 0 ≤ y.p02 ∧ 0 ≤ y.p03 ∧ 0 ≤ y.p12 ∧ 0 ≤ y.p13 ∧ 0 ≤ y.p23 := by
      dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hy_i : 0 ≤ y.p01 + y.t2 + y.t3 + y.q ∧ 0 ≤ y.p02 + y.t1 + y.t3 + y.q ∧
        0 ≤ y.p03 + y.t1 + y.t2 + y.q ∧ 0 ≤ y.p12 + y.t0 + y.t3 + y.q ∧
        0 ≤ y.p13 + y.t0 + y.t2 + y.q ∧ 0 ≤ y.p23 + y.t0 + y.t1 + y.q := by
      dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases le_or_gt 0 y.q with hq | hq
    · exact imeas_toVec_mem_of_nonneg y
        (by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith)
        hy_p.1 hy_p.2.1 hy_p.2.2.1 hy_p.2.2.2.1 hy_p.2.2.2.2.1 hy_p.2.2.2.2.2
        hy_t.1 hy_t.2.1 hy_t.2.2.1 hy_t.2.2.2 hq
    · exact stage2_peel_complete ⟨by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_0, imU23_3, rayIMeas]; push_cast; linarith,
        hy_p.1, hy_p.2.1, hy_p.2.2.1, hy_p.2.2.2.1, hy_p.2.2.2.2.1, hy_p.2.2.2.2.2,
        hy_t.1, hy_t.2.1, hy_t.2.2.1, hy_t.2.2.2, hq.le,
        hy_i.1, hy_i.2.1, hy_i.2.2.1, hy_i.2.2.2.1, hy_i.2.2.2.2.1, hy_i.2.2.2.2.2⟩

private lemma stage1_peel_two_b (x : IMeas4) (hx : x.IsIng4)
    (hcase : (x.p12 = 0 ∧ 0 ≤ x.t0 ∧ 0 ≤ x.t3) ∨
      (x.p13 = 0 ∧ 0 ≤ x.t0 ∧ 0 ≤ x.t2) ∨
      (x.p23 = 0 ∧ 0 ≤ x.t0 ∧ 0 ≤ x.t1)) : SubspaceRankCone 4 x.toVec := by
  have hm := imRays_mem
  rcases hx with ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23,
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    i1, i2, i3, i4, i5, i6, g1, g2, g3, g4, g5, g6⟩
  rcases hcase with ⟨hp, ht0, ht3⟩ | ⟨hp, ht0, ht2⟩ | ⟨hp, ht0, ht1⟩
  · -- `p12 = 0, t0 ≥ 0, t3 ≥ 0`: peel `U23_1` and `U23_2`!
    let c1 := max 0 (-x.t1); let c2 := max 0 (-x.t2)
    let y := peelStep (peelStep x imU23_1 c1) imU23_2 c2
    have hc1 : 0 ≤ c1 := le_max_left _ _; have hc2 : 0 ≤ c2 := le_max_left _ _
    have hc1_ub1 : c1 ≤ x.p02 := max_le p02 (by linarith)
    have hc1_ub2 : c1 ≤ x.p23 := max_le p23 (by linarith)
    have hc2_ub1 : c2 ≤ x.p01 := max_le p01 (by linarith)
    have hc2_ub2 : c2 ≤ x.p13 := max_le p13 (by linarith)
    have hc12_ub : c1 + c2 ≤ x.p03 := by
      dsimp only [c1, c2]
      rcases le_total 0 (-x.t1) with h1 | h1 <;> rcases le_total 0 (-x.t2) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; linarith
      · rw [max_eq_right h1, max_eq_left h2]; linarith
      · rw [max_eq_left h1, max_eq_right h2]; linarith
      · rw [max_eq_left h1, max_eq_left h2]; linarith
    have ht1_y : 0 ≤ x.t1 + c1 := by linarith [le_max_right (0 : ℝ) (-x.t1)]
    have ht2_y : 0 ≤ x.t2 + c2 := by linarith [le_max_right (0 : ℝ) (-x.t2)]
    refine peelStep_mem hc1 hm.2.2.2.2.1 (peelStep_mem hc2 hm.2.2.2.2.2.1 ?_)
    have hy_t : 0 ≤ y.t0 ∧ 0 ≤ y.t1 ∧ 0 ≤ y.t2 ∧ 0 ≤ y.t3 := by
      dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hy_p : 0 ≤ y.p01 ∧ 0 ≤ y.p02 ∧ 0 ≤ y.p03 ∧ 0 ≤ y.p12 ∧ 0 ≤ y.p13 ∧ 0 ≤ y.p23 := by
      dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hy_i : 0 ≤ y.p01 + y.t2 + y.t3 + y.q ∧ 0 ≤ y.p02 + y.t1 + y.t3 + y.q ∧
        0 ≤ y.p03 + y.t1 + y.t2 + y.q ∧ 0 ≤ y.p12 + y.t0 + y.t3 + y.q ∧
        0 ≤ y.p13 + y.t0 + y.t2 + y.q ∧ 0 ≤ y.p23 + y.t0 + y.t1 + y.q := by
      dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases le_or_gt 0 y.q with hq | hq
    · exact imeas_toVec_mem_of_nonneg y
        (by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith)
        hy_p.1 hy_p.2.1 hy_p.2.2.1 hy_p.2.2.2.1 hy_p.2.2.2.2.1 hy_p.2.2.2.2.2
        hy_t.1 hy_t.2.1 hy_t.2.2.1 hy_t.2.2.2 hq
    · exact stage2_peel_complete ⟨by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_1, imU23_2, rayIMeas]; push_cast; linarith,
        hy_p.1, hy_p.2.1, hy_p.2.2.1, hy_p.2.2.2.1, hy_p.2.2.2.2.1, hy_p.2.2.2.2.2,
        hy_t.1, hy_t.2.1, hy_t.2.2.1, hy_t.2.2.2, hq.le,
        hy_i.1, hy_i.2.1, hy_i.2.2.1, hy_i.2.2.2.1, hy_i.2.2.2.2.1, hy_i.2.2.2.2.2⟩
  · -- `p13 = 0, t0 ≥ 0, t2 ≥ 0`: peel `U23_1` and `U23_3`!
    let c1 := max 0 (-x.t1); let c3 := max 0 (-x.t3)
    let y := peelStep (peelStep x imU23_1 c1) imU23_3 c3
    have hc1 : 0 ≤ c1 := le_max_left _ _; have hc3 : 0 ≤ c3 := le_max_left _ _
    have hc1_ub1 : c1 ≤ x.p03 := max_le p03 (by linarith)
    have hc1_ub2 : c1 ≤ x.p23 := max_le p23 (by linarith)
    have hc3_ub1 : c3 ≤ x.p01 := max_le p01 (by linarith)
    have hc3_ub2 : c3 ≤ x.p12 := max_le p12 (by linarith)
    have hc13_ub : c1 + c3 ≤ x.p02 := by
      dsimp only [c1, c3]
      rcases le_total 0 (-x.t1) with h1 | h1 <;> rcases le_total 0 (-x.t3) with h3 | h3
      · rw [max_eq_right h1, max_eq_right h3]; linarith
      · rw [max_eq_right h1, max_eq_left h3]; linarith
      · rw [max_eq_left h1, max_eq_right h3]; linarith
      · rw [max_eq_left h1, max_eq_left h3]; linarith
    have ht1_y : 0 ≤ x.t1 + c1 := by linarith [le_max_right (0 : ℝ) (-x.t1)]
    have ht3_y : 0 ≤ x.t3 + c3 := by linarith [le_max_right (0 : ℝ) (-x.t3)]
    refine peelStep_mem hc1 hm.2.2.2.2.1 (peelStep_mem hc3 hm.2.2.2.2.2.2.1 ?_)
    have hy_t : 0 ≤ y.t0 ∧ 0 ≤ y.t1 ∧ 0 ≤ y.t2 ∧ 0 ≤ y.t3 := by
      dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hy_p : 0 ≤ y.p01 ∧ 0 ≤ y.p02 ∧ 0 ≤ y.p03 ∧ 0 ≤ y.p12 ∧ 0 ≤ y.p13 ∧ 0 ≤ y.p23 := by
      dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hy_i : 0 ≤ y.p01 + y.t2 + y.t3 + y.q ∧ 0 ≤ y.p02 + y.t1 + y.t3 + y.q ∧
        0 ≤ y.p03 + y.t1 + y.t2 + y.q ∧ 0 ≤ y.p12 + y.t0 + y.t3 + y.q ∧
        0 ≤ y.p13 + y.t0 + y.t2 + y.q ∧ 0 ≤ y.p23 + y.t0 + y.t1 + y.q := by
      dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases le_or_gt 0 y.q with hq | hq
    · exact imeas_toVec_mem_of_nonneg y
        (by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith)
        hy_p.1 hy_p.2.1 hy_p.2.2.1 hy_p.2.2.2.1 hy_p.2.2.2.2.1 hy_p.2.2.2.2.2
        hy_t.1 hy_t.2.1 hy_t.2.2.1 hy_t.2.2.2 hq
    · exact stage2_peel_complete ⟨by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_1, imU23_3, rayIMeas]; push_cast; linarith,
        hy_p.1, hy_p.2.1, hy_p.2.2.1, hy_p.2.2.2.1, hy_p.2.2.2.2.1, hy_p.2.2.2.2.2,
        hy_t.1, hy_t.2.1, hy_t.2.2.1, hy_t.2.2.2, hq.le,
        hy_i.1, hy_i.2.1, hy_i.2.2.1, hy_i.2.2.2.1, hy_i.2.2.2.2.1, hy_i.2.2.2.2.2⟩
  · -- `p23 = 0, t0 ≥ 0, t1 ≥ 0`: peel `U23_2` and `U23_3`!
    let c2 := max 0 (-x.t2); let c3 := max 0 (-x.t3)
    let y := peelStep (peelStep x imU23_2 c2) imU23_3 c3
    have hc2 : 0 ≤ c2 := le_max_left _ _; have hc3 : 0 ≤ c3 := le_max_left _ _
    have hc2_ub1 : c2 ≤ x.p03 := max_le p03 (by linarith)
    have hc2_ub2 : c2 ≤ x.p13 := max_le p13 (by linarith)
    have hc3_ub1 : c3 ≤ x.p02 := max_le p02 (by linarith)
    have hc3_ub2 : c3 ≤ x.p12 := max_le p12 (by linarith)
    have hc23_ub : c2 + c3 ≤ x.p01 := by
      dsimp only [c2, c3]
      rcases le_total 0 (-x.t2) with h2 | h2 <;> rcases le_total 0 (-x.t3) with h3 | h3
      · rw [max_eq_right h2, max_eq_right h3]; linarith
      · rw [max_eq_right h2, max_eq_left h3]; linarith
      · rw [max_eq_left h2, max_eq_right h3]; linarith
      · rw [max_eq_left h2, max_eq_left h3]; linarith
    have ht2_y : 0 ≤ x.t2 + c2 := by linarith [le_max_right (0 : ℝ) (-x.t2)]
    have ht3_y : 0 ≤ x.t3 + c3 := by linarith [le_max_right (0 : ℝ) (-x.t3)]
    refine peelStep_mem hc2 hm.2.2.2.2.2.1 (peelStep_mem hc3 hm.2.2.2.2.2.2.1 ?_)
    have hy_t : 0 ≤ y.t0 ∧ 0 ≤ y.t1 ∧ 0 ≤ y.t2 ∧ 0 ≤ y.t3 := by
      dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hy_p : 0 ≤ y.p01 ∧ 0 ≤ y.p02 ∧ 0 ≤ y.p03 ∧ 0 ≤ y.p12 ∧ 0 ≤ y.p13 ∧ 0 ≤ y.p23 := by
      dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hy_i : 0 ≤ y.p01 + y.t2 + y.t3 + y.q ∧ 0 ≤ y.p02 + y.t1 + y.t3 + y.q ∧
        0 ≤ y.p03 + y.t1 + y.t2 + y.q ∧ 0 ≤ y.p12 + y.t0 + y.t3 + y.q ∧
        0 ≤ y.p13 + y.t0 + y.t2 + y.q ∧ 0 ≤ y.p23 + y.t0 + y.t1 + y.q := by
      dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases le_or_gt 0 y.q with hq | hq
    · exact imeas_toVec_mem_of_nonneg y
        (by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith)
        (by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith)
        hy_p.1 hy_p.2.1 hy_p.2.2.1 hy_p.2.2.2.1 hy_p.2.2.2.2.1 hy_p.2.2.2.2.2
        hy_t.1 hy_t.2.1 hy_t.2.2.1 hy_t.2.2.2 hq
    · exact stage2_peel_complete ⟨by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith,
        by dsimp [y, peelStep, imU23_2, imU23_3, rayIMeas]; push_cast; linarith,
        hy_p.1, hy_p.2.1, hy_p.2.2.1, hy_p.2.2.2.1, hy_p.2.2.2.2.1, hy_p.2.2.2.2.2,
        hy_t.1, hy_t.2.1, hy_t.2.2.1, hy_t.2.2.2, hq.le,
        hy_i.1, hy_i.2.1, hy_i.2.2.1, hy_i.2.2.2.1, hy_i.2.2.2.2.1, hy_i.2.2.2.2.2⟩

private lemma stage1_to_stage2 {m : IMeas4} (hi : m.IsIng4) :
    SubspaceRankCone 4 m.toVec := by
  have hm := imRays_mem
  -- Step 1a: peel `U_{3,4}` by `c = min (max 0 (-min t0..t3)) (min p01..p23)`.
  let minT := min (min m.t0 m.t1) (min m.t2 m.t3)
  let minP := min (min m.p01 (min m.p02 m.p03)) (min m.p12 (min m.p13 m.p23))
  let cU := min (max 0 (-minT)) minP
  let m1 := peelStep m imU34 cU
  have hcU_nn : 0 ≤ cU := by
    rcases hi with ⟨_, _, _, _, p01, p02, p03, p12, p13, p23, _⟩
    exact le_min (le_max_left _ _) (le_min (le_min p01 (le_min p02 p03)) (le_min p12 (le_min p13 p23)))
  have hcU_leP : cU ≤ minP := min_le_right _ _
  have hi1 : m1.IsIng4 := by
    rcases hi with ⟨s0, s1, s2, s3, p01, p02, p03, p12, p13, p23,
      a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      i1, i2, i3, i4, i5, i6, g1, g2, g3, g4, g5, g6⟩
    have h01 : cU ≤ m.p01 := le_trans hcU_leP (le_trans (min_le_left _ _) (min_le_left _ _))
    have h02 : cU ≤ m.p02 :=
      le_trans hcU_leP (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h03 : cU ≤ m.p03 :=
      le_trans hcU_leP (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h12 : cU ≤ m.p12 := le_trans hcU_leP (le_trans (min_le_right _ _) (min_le_left _ _))
    have h13 : cU ≤ m.p13 :=
      le_trans hcU_leP (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h23 : cU ≤ m.p23 :=
      le_trans hcU_leP (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    unfold IMeas4.IsIng4; dsimp [m1, peelStep, imU34, rayIMeas]; push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- After peeling `U34`, either all `t_k ≥ 0` or some `p_{ij} = 0`, which forces ≥ 2 triples `≥ 0`
  -- and makes peeling `max 0 (-t_k)` of `U23_k` preserve `IsIng4` for all `k = 0..3`!
  have hzero_pair_or_all_t :
      (0 ≤ m1.t0 ∧ 0 ≤ m1.t1 ∧ 0 ≤ m1.t2 ∧ 0 ≤ m1.t3) ∨
      m1.p01 = 0 ∨ m1.p02 = 0 ∨ m1.p03 = 0 ∨ m1.p12 = 0 ∨ m1.p13 = 0 ∨ m1.p23 = 0 := by
    rcases le_total (max 0 (-minT)) minP with hle | hge
    · left
      have hc : cU = max 0 (-minT) := min_eq_left hle
      have hge0 : -minT ≤ cU := hc ▸ le_max_right _ _
      have ht0 : minT ≤ m.t0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have ht1 : minT ≤ m.t1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have ht2 : minT ≤ m.t2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have ht3 : minT ≤ m.t3 := le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp [m1, peelStep, imU34, rayIMeas]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right
      have hc : cU = minP := min_eq_right hge
      have hsub : min (min m1.p01 (min m1.p02 m1.p03)) (min m1.p12 (min m1.p13 m1.p23)) = 0 := by
        dsimp [m1, peelStep, imU34, rayIMeas]; push_cast
        simp only [mul_one, hc, min_sub_const]; exact sub_self minP
      have mz : ∀ {a b : ℝ}, min a b = 0 → a = 0 ∨ b = 0 := fun {a b} h => by
        rcases le_total a b with h1 | h2
        · left; rwa [min_eq_left h1] at h
        · right; rwa [min_eq_right h2] at h
      rcases mz hsub with h | h <;> rcases mz h with h | h
      · exact Or.inl h
      · rcases mz h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases mz h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  -- Step 1b: sequentially peel `max 0 (-t_k)` of `U23_k` (`k = 0, 1, 2, 3`).
  -- Key observation: if `x` satisfies `IsIng4` AND at least two triples other than `t_k` are `≥ 0`,
  -- OR `x.t_k ≥ 0`, then peeling `c = max 0 (-x.t_k)` of `U23_k` preserves `IsIng4` and makes `t_k ≥ 0`!
  -- In fact, in `m1`, at most TWO triples can be `< 0` (if `p_{ab} = 0`, then both `t_c ≥ 0, t_d ≥ 0`
  -- by `p_{ab} + t_c ≥ 0, p_{ab} + t_d ≥ 0`!), and peeling the at-most-two negative triples via `U23_a`, `U23_b`
  -- leaves all 4 triples `≥ 0` and preserves all 6 `I(i;j) ≥ 0`!
  refine peelStep_mem hcU_nn hm.1 ?_
  have ⟨_, _, _, _, _, _, _, _, _, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _⟩ := hi1
  rcases hzero_pair_or_all_t with ⟨ht0, ht1, ht2, ht3⟩ | h | h | h | h | h | h
  · exact stage1_finish_t_nonneg m1 hi1 ht0 ht1 ht2 ht3
  · exact stage1_peel_two_a m1 hi1 (Or.inl ⟨h, by linarith, by linarith⟩)
  · exact stage1_peel_two_a m1 hi1 (Or.inr (Or.inl ⟨h, by linarith, by linarith⟩))
  · exact stage1_peel_two_a m1 hi1 (Or.inr (Or.inr ⟨h, by linarith, by linarith⟩))
  · exact stage1_peel_two_b m1 hi1 (Or.inl ⟨h, by linarith, by linarith⟩)
  · exact stage1_peel_two_b m1 hi1 (Or.inr (Or.inl ⟨h, by linarith, by linarith⟩))
  · exact stage1_peel_two_b m1 hi1 (Or.inr (Or.inr ⟨h, by linarith, by linarith⟩))

/-- **Constructive `Ingleton_4 = L_4` Theorem (`ingletonCone4_eq_subspaceRankCone4`):**
A `4`-variable entropy vector `h : EntropyVec 4` lies in `SubspaceRankCone 4` (`L_4`) if and only
if `h ∈ PolymatroidCone 4` and `h` satisfies all six singleton Ingleton inequalities
(`HRSV '00` / Matúš `'99`). Consequently, every `4`-variable polymatroid satisfying Ingleton lies
in `AlmostEntropicCone 4` (`closure(Γ^*_4)`). -/
theorem ingletonCone4_eq_subspaceRankCone4 (h : EntropyVec 4) :
    SubspaceRankCone 4 h ↔
      (h ∈ PolymatroidCone 4 ∧
        ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          0 ≤ ingletonExpr h {i} {j} {k} {l}) := by
  constructor
  · intro hL
    have hpm : IsPolymatroid h := almostEntropic_subset_polymatroid 4 (subspaceRankCone_subset_almostEntropic hL)
    exact ⟨hpm, fun i j k l _ _ _ _ _ _ => ingleton_ineq_subspaceRankCone hL {k} {l} {i} {j}⟩
  · rintro ⟨hpm, hing⟩
    have hvec := IMeas4.ofVec_toVec h hpm.empty_eq
    rw [← hvec]
    exact stage1_to_stage2 (ofVec_isIng4 hpm hing)

end Ingleton4EqualsL4

end PNP.GroupEntropySubspaceCore

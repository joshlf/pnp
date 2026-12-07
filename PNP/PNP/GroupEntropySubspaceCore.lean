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
    have hbits : (mask % 2 == 1) = decide ((0 : Fin 4) ∈ S) ∧
        ((mask / 2) % 2 == 1) = decide ((1 : Fin 4) ∈ S) ∧
        ((mask / 4) % 2 == 1) = decide ((2 : Fin 4) ∈ S) ∧
        ((mask / 8) % 2 == 1) = decide ((3 : Fin 4) ∈ S) := by
      dsimp only [mask]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3]
    obtain ⟨hm0, hm1, hm2, hm3⟩ := hbits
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

private def evalBool4 (f : Bool → Bool → Bool → Bool → Nat) (S : Finset (Fin 4)) : ℝ :=
  (f (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
     (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : ℝ)

private lemma finrank_iSup_of_spanList {p m : Nat} [Fact (Nat.Prime p)]
    (gens : Fin 4 → List (Fin m → ZMod p))
    (f : Bool → Bool → Bool → Bool → Nat)
    (hcheck : ∀ b0 b1 b2 b3 : Bool,
      let vs := (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
        (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])
      (spanList vs).length = p ^ (f b0 b1 b2 b3)) :
    let W : Fin 4 → Submodule (ZMod p) (Fin m → ZMod p) :=
      fun i => Submodule.span (ZMod p) ((gens i).toFinset : Set (Fin m → ZMod p))
    subspaceRankVec W = evalBool4 f := by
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
  have hpow : p ^ Module.finrank (ZMod p) ↥(⨆ i ∈ S, W i) = p ^ f b0 b1 b2 b3 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := ↥(⨆ i ∈ S, W i))
    rw [ZMod.card, hcard_eq] at hc
    rw [← hc]
    exact hcheck b0 b1 b2 b3
  have h1lt : 1 < p := Nat.Prime.one_lt Fact.out
  have hrk : Module.finrank (ZMod p) ↥(⨆ i ∈ S, W i) = f b0 b1 b2 b3 :=
    Nat.pow_right_injective h1lt hpow
  unfold subspaceRankVec evalBool4; rw [hrk]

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

private def bcount (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)

-- Canonical 8 non-rank-1 extreme ray generators (all others obtained by `Equiv.Perm (Fin 4)` pullback!).
private def rayU34B (b0 b1 b2 b3 : Bool) : Nat := min 3 (bcount b0 b1 b2 b3)
private def rayU24B (b0 b1 b2 b3 : Bool) : Nat := min 2 (bcount b0 b1 b2 b3)
private def rayU23B (_ b1 b2 b3 : Bool) : Nat := min 2 (bcount false b1 b2 b3)
private def rayU23SpanB (b0 b1 b2 b3 : Bool) : Nat :=
  if b0 then 2 else min 2 (bcount false b1 b2 b3)
private def rayStar4B (b0 b1 b2 b3 : Bool) : Nat :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 1 else if c = 1 then 2 else if b0 ∧ c = 2 then 3 else 4
private def rayPlaneB (b0 b1 b2 b3 : Bool) : Nat :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 2 else if c = 1 then 1 else if !b0 ∧ c = 2 then 2 else 3
private def rayDupB (b0 b1 b2 b3 : Bool) : Nat :=
  if !(b0 || b1 || b2 || b3) then 0
  else if (!b2 && !b3) || (!b0 && !b1 && (b2 != b3)) then 1 else 2
private def rayQuad5B (b0 b1 b2 b3 : Bool) : Nat :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if c = 1 then 2 else if c = 2 then 4 else 5

private lemma rayU34_mem : SubspaceRankCone 4 (evalBool4 rayU34B) := by
  let gens : Fin 4 → List (Fin 3 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0, 0]] | 1 => [![0, 1, 0]] | 2 => [![0, 0, 1]] | _ => [![1, 1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU34B (by decide)
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 3, _, rfl⟩

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma rayU24_mem : SubspaceRankCone 4 (evalBool4 rayU24B) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 3) := fun i =>
    match i.1 with
    | 0 => [![1, 0]] | 1 => [![0, 1]] | 2 => [![1, 1]] | _ => [![1, 2]]
  have heq := finrank_iSup_of_spanList gens rayU24B (by decide)
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 3, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayU23_mem : SubspaceRankCone 4 (evalBool4 rayU23B) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [] | 1 => [![1, 0]] | 2 => [![0, 1]] | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU23B (by decide)
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayU23Span_mem : SubspaceRankCone 4 (evalBool4 rayU23SpanB) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0], ![0, 1]] | 1 => [![1, 0]] | 2 => [![0, 1]] | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU23SpanB (by decide)
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayPlane_mem : SubspaceRankCone 4 (evalBool4 rayPlaneB) := by
  let gens : Fin 4 → List (Fin 3 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 1, 0], ![0, 1, 1]]
    | 1 => [![1, 0, 0]] | 2 => [![0, 1, 0]] | _ => [![0, 0, 1]]
  have heq := finrank_iSup_of_spanList gens rayPlaneB (by decide)
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 3, _, rfl⟩

private lemma rayDup_mem : SubspaceRankCone 4 (evalBool4 rayDupB) := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.1 with
    | 0 => [![1, 0]] | 1 => [![1, 0]] | 2 => [![0, 1]] | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayDupB (by decide)
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma z2_finrank_span_eq_card {m k : Nat} {b : Fin k → (Fin m → ZMod 2)}
    (hb : LinearIndependent (ZMod 2) b) {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hsub : ∀ i, b i ∈ U) (hU : U ≤ Submodule.span (ZMod 2) (Set.range b)) :
    Module.finrank (ZMod 2) ↥U = k := by
  have hsp : Submodule.span (ZMod 2) (Set.range b) = U :=
    le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)) hU
  rw [← hsp, finrank_span_eq_card hb, Fintype.card_fin]

private lemma z2_li_of {m k : Nat} (b : Fin k → (Fin m → ZMod 2))
    (h : ∀ g : Fin k → ZMod 2, (∀ j : Fin m, (∑ i : Fin k, g i • b i) j = 0) → ∀ i, g i = 0) :
    LinearIndependent (ZMod 2) b :=
  Fintype.linearIndependent_iff.mpr fun g hg => h g (fun j => congrFun hg j)

private lemma z2_rk1 {m : Nat} {a : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hU : U ≤ Submodule.span (ZMod 2) {a}) (j : Fin m) (hj : a j = 1) :
    Module.finrank (ZMod 2) ↥U = 1 :=
  z2_finrank_span_eq_card (b := ![a])
    (z2_li_of _ fun g h i => by
      have e := h j
      simp only [Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_fin_one, hj, mul_one] at e
      fin_cases i; exact e)
    (fun i => by fin_cases i; exact ha)
    (hU.trans (Submodule.span_le.mpr fun _ hx => by
      rw [Set.mem_singleton_iff.mp hx]; exact Submodule.subset_span ⟨0, rfl⟩))

private lemma z2_rk2 {m : Nat} {a b : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b]))
    (j0 j1 : Fin m)
    (h0 : a j0 = 1 := by rfl) (h1 : b j0 = 0 := by rfl) (h2 : b j1 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥U = 2 :=
  z2_finrank_span_eq_card
    (z2_li_of ![a, b] fun g h i => by
      have e0 := h j0; have e1 := h j1
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2,
        smul_eq_mul, mul_one, mul_zero, add_zero] at e0 e1
      rw [e0, zero_mul, zero_add] at e1; fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hU

private lemma z2_rk3 {m : Nat} {a b c : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c]))
    (j0 j1 j2 : Fin m)
    (h0a : a j0 = 1 := by rfl) (h0b : b j0 = 0 := by rfl) (h0c : c j0 = 0 := by rfl)
    (h1b : b j1 = 1 := by rfl) (h1c : c j1 = 0 := by rfl) (h2c : c j2 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥U = 3 :=
  z2_finrank_span_eq_card
    (z2_li_of ![a, b, c] fun g h i => by
      have e0 := h j0; have e1 := h j1; have e2 := h j2
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, h0a, h0b, h0c, h1b, h1c, h2c, smul_eq_mul, mul_one, mul_zero, add_zero] at e0 e1 e2
      rw [e0, zero_mul, zero_add] at e1 e2
      rw [e1, zero_mul, zero_add] at e2; fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hU

private lemma z2_rk4 {m : Nat} {a b c d : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c, d]))
    (j0 j1 j2 j3 : Fin m)
    (h0a : a j0 = 1 := by rfl) (h0b : b j0 = 0 := by rfl)
    (h0c : c j0 = 0 := by rfl) (h0d : d j0 = 0 := by rfl)
    (h1b : b j1 = 1 := by rfl) (h1c : c j1 = 0 := by rfl) (h1d : d j1 = 0 := by rfl)
    (h2c : c j2 = 1 := by rfl) (h2d : d j2 = 0 := by rfl) (h3d : d j3 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥U = 4 :=
  z2_finrank_span_eq_card
    (z2_li_of ![a, b, c, d] fun g h i => by
      have e0 := h j0; have e1 := h j1; have e2 := h j2; have e3 := h j3
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons, h0a, h0b, h0c, h0d, h1b, h1c, h1d, h2c, h2d, h3d,
        smul_eq_mul, mul_one, mul_zero, add_zero] at e0 e1 e2 e3
      rw [e0, zero_mul, zero_add] at e1 e2 e3
      rw [e1, zero_mul, zero_add] at e2 e3
      rw [e2, zero_mul, zero_add] at e3; fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hU

private lemma z2_rk4_sup {m : Nat} {a b c d : Fin m → ZMod 2}
    {U V : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U ⊔ V) (hb : b ∈ U ⊔ V) (hc : c ∈ U ⊔ V) (hd : d ∈ U ⊔ V)
    (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c, d]))
    (hV : V ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c, d]))
    (j0 j1 j2 j3 : Fin m)
    (h0a : a j0 = 1 := by rfl) (h0b : b j0 = 0 := by rfl)
    (h0c : c j0 = 0 := by rfl) (h0d : d j0 = 0 := by rfl)
    (h1b : b j1 = 1 := by rfl) (h1c : c j1 = 0 := by rfl) (h1d : d j1 = 0 := by rfl)
    (h2c : c j2 = 1 := by rfl) (h2d : d j2 = 0 := by rfl) (h3d : d j3 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥(U ⊔ V) = 4 :=
  z2_rk4 ha hb hc hd (sup_le hU hV) j0 j1 j2 j3 h0a h0b h0c h0d h1b h1c h1d h2c h2d h3d

private lemma z2_sp2 {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V] {a b : V} {U : Submodule (ZMod 2) V}
    (ha : a ∈ U) (hb : b ∈ U) : Submodule.span (ZMod 2) {a, b} ≤ U :=
  Submodule.span_le.mpr fun _ hx => by
    rcases Set.mem_insert_iff.mp hx with rfl | hx; exact ha
    rw [Set.mem_singleton_iff.mp hx]; exact hb

private lemma z2_sp1 {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V] {a : V} {U : Submodule (ZMod 2) V}
    (ha : a ∈ U) : Submodule.span (ZMod 2) {a} ≤ U :=
  Submodule.span_le.mpr fun _ hx => by rw [Set.mem_singleton_iff.mp hx]; exact ha

private lemma z2_rk_top {m : Nat} {U V : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hUV : U = ⊤) (hle : U ≤ V) : Module.finrank (ZMod 2) ↥V = m := by
  have htop : V = ⊤ := top_unique (hUV ▸ hle)
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma z2_iSup_eq_of_mem {m : Nat} (W : Fin 4 → Submodule (ZMod 2) (Fin m → ZMod 2))
    (S : Finset (Fin 4)) :
    (⨆ i ∈ S, W i) =
      (if (0 : Fin 4) ∈ S then W 0 else ⊥) ⊔ (if (1 : Fin 4) ∈ S then W 1 else ⊥) ⊔
      (if (2 : Fin 4) ∈ S then W 2 else ⊥) ⊔ (if (3 : Fin 4) ∈ S then W 3 else ⊥) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    fin_cases i
    · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (by simp_all)))
    · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right (by simp_all)))
    · exact le_sup_of_le_left (le_sup_of_le_right (by simp_all))
    · exact le_sup_of_le_right (by simp_all)
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      · split_ifs with h; exact le_biSup W h; exact bot_le

private lemma finrank_iSup_of_table {m : Nat} (W : Fin 4 → Submodule (ZMod 2) (Fin m → ZMod 2))
    (f : Bool → Bool → Bool → Bool → Nat)
    (h0000 : f false false false false = 0)
    (h1000 : Module.finrank (ZMod 2) ↥(W 0) = f true false false false)
    (h0100 : Module.finrank (ZMod 2) ↥(W 1) = f false true false false)
    (h0010 : Module.finrank (ZMod 2) ↥(W 2) = f false false true false)
    (h0001 : Module.finrank (ZMod 2) ↥(W 3) = f false false false true)
    (h1100 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1) = f true true false false)
    (h1010 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 2) = f true false true false)
    (h1001 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 3) = f true false false true)
    (h0110 : Module.finrank (ZMod 2) ↥(W 1 ⊔ W 2) = f false true true false)
    (h0101 : Module.finrank (ZMod 2) ↥(W 1 ⊔ W 3) = f false true false true)
    (h0011 : Module.finrank (ZMod 2) ↥(W 2 ⊔ W 3) = f false false true true)
    (h0111 : Module.finrank (ZMod 2) ↥(W 1 ⊔ W 2 ⊔ W 3) = f false true true true)
    (h1011 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 2 ⊔ W 3) = f true false true true)
    (h1101 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1 ⊔ W 3) = f true true false true)
    (h1110 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1 ⊔ W 2) = f true true true false)
    (h1111 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1 ⊔ W 2 ⊔ W 3) = f true true true true) :
    subspaceRankVec W = evalBool4 f := by
  funext S; unfold subspaceRankVec evalBool4; congr 1
  have mk : ∀ {U V : Submodule (ZMod 2) (Fin m → ZMod 2)} {k : Nat},
      U = V → Module.finrank (ZMod 2) ↥V = k → Module.finrank (ZMod 2) ↥U = k := by
    rintro U V k rfl h; exact h
  rcases finset_fin4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ,
      Fin.reduceEq, or_false, or_true, decide_true, decide_false]
  · exact mk (V := ⊥) (by rw [z2_iSup_eq_of_mem]; simp) (by rw [finrank_bot, h0000])
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h1000
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h0100
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h0010
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h0001
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h1100
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h1010
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h1001
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h0110
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h0101
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h0011
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp [sup_assoc]) h0111
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp [sup_assoc]) h1011
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp [sup_assoc]) h1101
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h1110
  · exact mk (by rw [z2_iSup_eq_of_mem]; simp) h1111

private lemma rayStar4_mem : SubspaceRankCone 4 (evalBool4 rayStar4B) := by
  let v0 : Fin 4 → ZMod 2 := ![1, 0, 1, 1]
  let v1a : Fin 4 → ZMod 2 := ![1, 0, 0, 0]; let v1b : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
  let v2a : Fin 4 → ZMod 2 := ![0, 0, 1, 0]; let v2b : Fin 4 → ZMod 2 := ![0, 0, 0, 1]
  let v3a : Fin 4 → ZMod 2 := ![1, 0, 1, 0]; let v3b : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
  let W : Fin 4 → Submodule (ZMod 2) (Fin 4 → ZMod 2)
    | ⟨0, _⟩ => Submodule.span (ZMod 2) {v0}
    | ⟨1, _⟩ => Submodule.span (ZMod 2) {v1a, v1b}
    | ⟨2, _⟩ => Submodule.span (ZMod 2) {v2a, v2b}
    | ⟨3, _⟩ => Submodule.span (ZMod 2) {v3a, v3b}
  have hv0 : v0 ∈ W 0 := Submodule.subset_span rfl
  have hv1a : v1a ∈ W 1 := Submodule.subset_span (by simp)
  have hv1b : v1b ∈ W 1 := Submodule.subset_span (by simp)
  have hv2a : v2a ∈ W 2 := Submodule.subset_span (by simp)
  have hv2b : v2b ∈ W 2 := Submodule.subset_span (by simp)
  have hv3a : v3a ∈ W 3 := Submodule.subset_span (by simp)
  have hv3b : v3b ∈ W 3 := Submodule.subset_span (by simp)
  have add4 : ∀ {a b c d : Fin 4 → ZMod 2} {U : Submodule (ZMod 2) (Fin 4 → ZMod 2)},
      a ∈ U → b ∈ U → c ∈ U → d ∈ U → ∀ x y z w : ZMod 2,
      x • a + y • b + z • c + w • d ∈ U := fun ha hb hc hd x y z w =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ x ha) (Submodule.smul_mem _ y hb))
      (Submodule.smul_mem _ z hc)) (Submodule.smul_mem _ w hd)
  have htop12 : W 1 ⊔ W 2 = ⊤ := top_unique fun v _ => by
    rw [show v = v 0 • v1a + v 1 • v1b + v 2 • v2a + v 3 • v2b by
      ext j; fin_cases j <;> simp [v1a, v1b, v2a, v2b]]
    exact add4 (Submodule.mem_sup_left hv1a) (Submodule.mem_sup_left hv1b)
      (Submodule.mem_sup_right hv2a) (Submodule.mem_sup_right hv2b) _ _ _ _
  have htop13 : W 1 ⊔ W 3 = ⊤ := top_unique fun v _ => by
    rw [show v = (v 0 + v 2) • v1a + (v 1 + v 3) • v1b + v 2 • v3a + v 3 • v3b by
      ext j; fin_cases j <;> simp [v1a, v1b, v3a, v3b, add_assoc, CharTwo.add_self_eq_zero]]
    exact add4 (Submodule.mem_sup_left hv1a) (Submodule.mem_sup_left hv1b)
      (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_right hv3b) _ _ _ _
  have htop23 : W 2 ⊔ W 3 = ⊤ := top_unique fun v _ => by
    rw [show v = (v 2 + v 0) • v2a + (v 3 + v 1) • v2b + v 0 • v3a + v 1 • v3b by
      ext j; fin_cases j <;> simp [v2a, v2b, v3a, v3b, add_assoc, CharTwo.add_self_eq_zero]]
    exact add4 (Submodule.mem_sup_left hv2a) (Submodule.mem_sup_left hv2b)
      (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_right hv3b) _ _ _ _
  let sp : ∀ {n} {f : Fin n → Fin 4 → ZMod 2} (i : Fin n),
      f i ∈ Submodule.span (ZMod 2) (Set.range f) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have heq := finrank_iSup_of_table W rayStar4B rfl
    (z2_rk1 hv0 le_rfl 0 rfl)
    (z2_rk2 hv1a hv1b (z2_sp2 (sp 0) (sp 1)) 0 1)
    (z2_rk2 hv2a hv2b (z2_sp2 (sp 0) (sp 1)) 2 3)
    (z2_rk2 hv3a hv3b (z2_sp2 (sp 0) (sp 1)) 0 1)
    (z2_rk3 (Submodule.mem_sup_left hv0) (Submodule.mem_sup_right hv1a) (Submodule.mem_sup_right hv1b)
      (sup_le (z2_sp1 (sp 0)) (z2_sp2 (sp 1) (sp 2))) 2 0 1)
    (z2_rk3 (Submodule.mem_sup_left hv0) (Submodule.mem_sup_right hv2a) (Submodule.mem_sup_right hv2b)
      (sup_le (z2_sp1 (sp 0)) (z2_sp2 (sp 1) (sp 2))) 0 2 3)
    (z2_rk3 (Submodule.mem_sup_right hv3b) (Submodule.mem_sup_left hv0) (Submodule.mem_sup_right hv3a)
      (sup_le (z2_sp1 (sp 1)) (z2_sp2 (sp 2) (sp 0))) 1 3 0)
    (z2_rk_top htop12 le_rfl) (z2_rk_top htop13 le_rfl) (z2_rk_top htop23 le_rfl)
    (z2_rk_top htop12 (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right)))
    (z2_rk_top htop23 (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    (z2_rk_top htop13 (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    (z2_rk_top htop12 (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    (z2_rk_top htop12 (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
      (le_sup_of_le_left le_sup_right)))
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 4, W, rfl⟩

private lemma rayQuad5_mem : SubspaceRankCone 4 (evalBool4 rayQuad5B) := by
  let v0a : Fin 5 → ZMod 2 := ![1, 0, 0, 0, 0]; let v0b : Fin 5 → ZMod 2 := ![0, 1, 0, 0, 0]
  let v1a : Fin 5 → ZMod 2 := ![0, 0, 1, 0, 0]; let v1b : Fin 5 → ZMod 2 := ![0, 0, 0, 1, 0]
  let v2a : Fin 5 → ZMod 2 := ![0, 0, 0, 0, 1]; let v2b : Fin 5 → ZMod 2 := ![1, 0, 1, 0, 0]
  let v3a : Fin 5 → ZMod 2 := ![0, 1, 1, 0, 0]; let v3b : Fin 5 → ZMod 2 := ![0, 0, 0, 1, 1]
  let W : Fin 4 → Submodule (ZMod 2) (Fin 5 → ZMod 2)
    | ⟨0, _⟩ => Submodule.span (ZMod 2) {v0a, v0b}
    | ⟨1, _⟩ => Submodule.span (ZMod 2) {v1a, v1b}
    | ⟨2, _⟩ => Submodule.span (ZMod 2) {v2a, v2b}
    | ⟨3, _⟩ => Submodule.span (ZMod 2) {v3a, v3b}
  have hv0a : v0a ∈ W 0 := Submodule.subset_span (by simp)
  have hv0b : v0b ∈ W 0 := Submodule.subset_span (by simp)
  have hv1a : v1a ∈ W 1 := Submodule.subset_span (by simp)
  have hv1b : v1b ∈ W 1 := Submodule.subset_span (by simp)
  have hv2a : v2a ∈ W 2 := Submodule.subset_span (by simp)
  have hv2b : v2b ∈ W 2 := Submodule.subset_span (by simp)
  have hv3a : v3a ∈ W 3 := Submodule.subset_span (by simp)
  have hv3b : v3b ∈ W 3 := Submodule.subset_span (by simp)
  have add5 : ∀ {a b c d e : Fin 5 → ZMod 2} {U : Submodule (ZMod 2) (Fin 5 → ZMod 2)},
      a ∈ U → b ∈ U → c ∈ U → d ∈ U → e ∈ U → ∀ x y z w u : ZMod 2,
      x • a + y • b + z • c + w • d + u • e ∈ U := fun ha hb hc hd he x y z w u =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ x ha) (Submodule.smul_mem _ y hb))
      (Submodule.smul_mem _ z hc)) (Submodule.smul_mem _ w hd)) (Submodule.smul_mem _ u he)
  have htop012 : W 0 ⊔ W 1 ⊔ W 2 = ⊤ := top_unique fun v _ => by
    rw [show v = v 0 • v0a + v 1 • v0b + v 2 • v1a + v 3 • v1b + v 4 • v2a by
      ext j; fin_cases j <;> simp [v0a, v0b, v1a, v1b, v2a]]
    exact add5 (Submodule.mem_sup_left (Submodule.mem_sup_left hv0a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv0b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1b))
      (Submodule.mem_sup_right hv2a) _ _ _ _ _
  have htop013 : W 0 ⊔ W 1 ⊔ W 3 = ⊤ := top_unique fun v _ => by
    rw [show v = v 0 • v0a + v 1 • v0b + v 2 • v1a + (v 3 + v 4) • v1b + v 4 • v3b by
      ext j; fin_cases j <;> simp [v0a, v0b, v1a, v1b, v3b, add_assoc, CharTwo.add_self_eq_zero]]
    exact add5 (Submodule.mem_sup_left (Submodule.mem_sup_left hv0a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv0b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1b))
      (Submodule.mem_sup_right hv3b) _ _ _ _ _
  have htop023 : W 0 ⊔ W 2 ⊔ W 3 = ⊤ := top_unique fun v _ => by
    rw [show v = (v 0 + v 2) • v0a + v 1 • v0b + (v 4 + v 3) • v2a + v 2 • v2b + v 3 • v3b by
      ext j; fin_cases j <;> simp [v0a, v0b, v2a, v2b, v3b, add_assoc, CharTwo.add_self_eq_zero]]
    exact add5 (Submodule.mem_sup_left (Submodule.mem_sup_left hv0a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv0b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2b))
      (Submodule.mem_sup_right hv3b) _ _ _ _ _
  have htop123 : W 1 ⊔ W 2 ⊔ W 3 = ⊤ := top_unique fun v _ => by
    rw [show v = (v 2 + v 1 + v 0) • v1a + v 3 • v1b + v 4 • v2a + v 0 • v2b + v 1 • v3a by
      ext j; fin_cases j <;> simp [v1a, v1b, v2a, v2b, v3a, add_assoc, CharTwo.add_self_eq_zero]]
    exact add5 (Submodule.mem_sup_left (Submodule.mem_sup_left hv1a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv1b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2b))
      (Submodule.mem_sup_right hv3a) _ _ _ _ _
  let sp : ∀ {n} {f : Fin n → Fin 5 → ZMod 2} (i : Fin n),
      f i ∈ Submodule.span (ZMod 2) (Set.range f) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have heq := finrank_iSup_of_table W rayQuad5B rfl
    (z2_rk2 hv0a hv0b (z2_sp2 (sp 0) (sp 1)) 0 1)
    (z2_rk2 hv1a hv1b (z2_sp2 (sp 0) (sp 1)) 2 3)
    (z2_rk2 hv2a hv2b (z2_sp2 (sp 0) (sp 1)) 4 0)
    (z2_rk2 hv3a hv3b (z2_sp2 (sp 0) (sp 1)) 1 3)
    (z2_rk4_sup (Submodule.mem_sup_left hv0a) (Submodule.mem_sup_left hv0b)
      (Submodule.mem_sup_right hv1a) (Submodule.mem_sup_right hv1b)
      (z2_sp2 (sp 0) (sp 1)) (z2_sp2 (sp 2) (sp 3)) 0 1 2 3)
    (z2_rk4_sup (Submodule.mem_sup_left hv0b) (Submodule.mem_sup_right hv2a)
      (Submodule.mem_sup_right hv2b) (Submodule.mem_sup_left hv0a)
      (z2_sp2 (sp 3) (sp 0)) (z2_sp2 (sp 1) (sp 2)) 1 4 2 0)
    (z2_rk4_sup (Submodule.mem_sup_left hv0a) (Submodule.mem_sup_right hv3b)
      (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_left hv0b)
      (z2_sp2 (sp 0) (sp 3)) (z2_sp2 (sp 2) (sp 1)) 0 3 2 1)
    (z2_rk4_sup (Submodule.mem_sup_left hv1b) (Submodule.mem_sup_right hv2a)
      (Submodule.mem_sup_right hv2b) (Submodule.mem_sup_left hv1a)
      (z2_sp2 (sp 3) (sp 0)) (z2_sp2 (sp 1) (sp 2)) 3 4 0 2)
    (z2_rk4_sup (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_left hv1a)
      (Submodule.mem_sup_right hv3b) (Submodule.mem_sup_left hv1b)
      (z2_sp2 (sp 1) (sp 3)) (z2_sp2 (sp 0) (sp 2)) 1 2 4 3)
    (z2_rk4_sup (Submodule.mem_sup_left hv2b) (Submodule.mem_sup_right hv3a)
      (Submodule.mem_sup_right hv3b) (Submodule.mem_sup_left hv2a)
      (z2_sp2 (sp 3) (sp 0)) (z2_sp2 (sp 1) (sp 2)) 0 1 3 4)
    (z2_rk_top htop123 le_rfl) (z2_rk_top htop023 le_rfl)
    (z2_rk_top htop013 le_rfl) (z2_rk_top htop012 le_rfl) (z2_rk_top htop012 le_sup_left)
  rw [← heq]; exact SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 5, W, rfl⟩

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
      rw [Finset.sum_congr rfl fun T hT => by rw [hinner T hT]]
      simp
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
    simp only [g, hss, huf, hf0, sub_zero] at hsplit
    have hX := eq_sub_of_add_eq hsplit
    rw [hX, sub_sub_cancel]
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
  unfold IMeas4.toAtom; split <;> simp only [sub_zero]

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
  unfold IMeas4.toAtom; split <;> simp only [mul_zero]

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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [IMeas4.toAtom, fin4Mask]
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
private structure IMeas4.IsIng4 (m : IMeas4) : Prop where
  s0 : 0 ≤ m.s0
  s1 : 0 ≤ m.s1
  s2 : 0 ≤ m.s2
  s3 : 0 ≤ m.s3
  p01 : 0 ≤ m.p01
  p02 : 0 ≤ m.p02
  p03 : 0 ≤ m.p03
  p12 : 0 ≤ m.p12
  p13 : 0 ≤ m.p13
  p23 : 0 ≤ m.p23
  a01_2 : 0 ≤ m.p01 + m.t2
  a01_3 : 0 ≤ m.p01 + m.t3
  a02_1 : 0 ≤ m.p02 + m.t1
  a02_3 : 0 ≤ m.p02 + m.t3
  a03_1 : 0 ≤ m.p03 + m.t1
  a03_2 : 0 ≤ m.p03 + m.t2
  a12_0 : 0 ≤ m.p12 + m.t0
  a12_3 : 0 ≤ m.p12 + m.t3
  a13_0 : 0 ≤ m.p13 + m.t0
  a13_2 : 0 ≤ m.p13 + m.t2
  a23_0 : 0 ≤ m.p23 + m.t0
  a23_1 : 0 ≤ m.p23 + m.t1
  i01 : 0 ≤ m.p01 + m.t2 + m.t3 + m.q
  i02 : 0 ≤ m.p02 + m.t1 + m.t3 + m.q
  i03 : 0 ≤ m.p03 + m.t1 + m.t2 + m.q
  i12 : 0 ≤ m.p12 + m.t0 + m.t3 + m.q
  i13 : 0 ≤ m.p13 + m.t0 + m.t2 + m.q
  i23 : 0 ≤ m.p23 + m.t0 + m.t1 + m.q
  g01 : 0 ≤ m.p01 + m.p23 + m.t0 + m.t1
  g01b : 0 ≤ m.p01 + m.p23 + m.t2 + m.t3
  g02 : 0 ≤ m.p02 + m.p13 + m.t0 + m.t2
  g02b : 0 ≤ m.p02 + m.p13 + m.t1 + m.t3
  g03 : 0 ≤ m.p03 + m.p12 + m.t0 + m.t3
  g03b : 0 ≤ m.p03 + m.p12 + m.t1 + m.t2

private def IMeas4.evalB (r : IMeas4) (b0 b1 b2 b3 : Bool) : ℝ :=
  (if b0 then r.s0 else 0) + (if b1 then r.s1 else 0) +
  (if b2 then r.s2 else 0) + (if b3 then r.s3 else 0) +
  (if b0 || b1 then r.p01 else 0) + (if b0 || b2 then r.p02 else 0) +
  (if b0 || b3 then r.p03 else 0) + (if b1 || b2 then r.p12 else 0) +
  (if b1 || b3 then r.p13 else 0) + (if b2 || b3 then r.p23 else 0) +
  (if b1 || b2 || b3 then r.t0 else 0) + (if b0 || b2 || b3 then r.t1 else 0) +
  (if b0 || b1 || b3 then r.t2 else 0) + (if b0 || b1 || b2 then r.t3 else 0) +
  (if b0 || b1 || b2 || b3 then r.q else 0)

private lemma imeas_toVec_bools (r : IMeas4) (S : Finset (Fin 4)) :
    r.toVec S = r.evalB (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
      (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) := by
  have hne : S.Nonempty ↔ (decide ((0 : Fin 4) ∈ S) || decide ((1 : Fin 4) ∈ S) ||
      decide ((2 : Fin 4) ∈ S) || decide ((3 : Fin 4) ∈ S)) = true := by
    rcases finset_fin4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [imeas_toVec_expand, IMeas4.evalB]
  simp only [hne, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private lemma imeas_ev {h : EntropyVec 4} {m : IMeas4} (hv : ∀ S, h S = m.toVec S)
    {S : Finset (Fin 4)} (b0 b1 b2 b3 : Bool) {r : ℝ}
    (hr : m.evalB b0 b1 b2 b3 = r := by simp [IMeas4.evalB])
    (h0 : decide ((0 : Fin 4) ∈ S) = b0 := by decide) (h1 : decide ((1 : Fin 4) ∈ S) = b1 := by decide)
    (h2 : decide ((2 : Fin 4) ∈ S) = b2 := by decide) (h3 : decide ((3 : Fin 4) ∈ S) = b3 := by decide) :
    h S = r := by
  rw [hv S, imeas_toVec_bools, h0, h1, h2, h3, hr]

private lemma mono4_r {h : EntropyVec 4} (hpm : IsPolymatroid h) {S : Finset (Fin 4)} {a b : ℝ}
    (ha : h S = a) (hb : h Finset.univ = b) : a ≤ b := by
  subst ha hb; exact hpm.mono (Finset.subset_univ S)

private lemma cmi4_r {h : EntropyVec 4} (hpm : IsPolymatroid h) (A B C : Finset (Fin 4))
    {AC BC ABC : Finset (Fin 4)} {a b c d : ℝ}
    (ha : h AC = a) (hb : h BC = b) (hc : h C = c) (hd : h ABC = d)
    (h1 : A ∪ C = AC := by decide) (h2 : B ∪ C = BC := by decide)
    (h3 : A ∪ B ∪ C = ABC := by decide) : 0 ≤ a + b - c - d := by
  subst ha hb hc hd; rw [← h1, ← h2, ← h3]; exact hpm.condMutualInfo_nonneg A B C

private lemma mi4_r {h : EntropyVec 4} (hpm : IsPolymatroid h) (A B : Finset (Fin 4))
    {AB : Finset (Fin 4)} {a b c : ℝ} (ha : h A = a) (hb : h B = b) (hc : h AB = c)
    (h1 : A ∪ B = AB := by decide) : 0 ≤ a + b - c := by
  subst ha hb hc; rw [← h1]; exact hpm.mutualInfo_nonneg A B

private lemma ing4_r {h : EntropyVec 4}
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) (i j k l : Fin 4)
    {IK JK IL JL IJ KL IJK IJL : Finset (Fin 4)} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ}
    (h1 : h IK = a1) (h2 : h JK = a2) (h3 : h {k} = a3) (h4 : h IJK = a4)
    (h5 : h IL = a5) (h6 : h JL = a6) (h7 : h {l} = a7) (h8 : h IJL = a8)
    (h9 : h KL = a9) (h10 : h {i} = a10) (h11 : h {j} = a11) (h12 : h IJ = a12)
    (hn : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by decide)
    (e1 : ({i} ∪ {k} : Finset (Fin 4)) = IK := by decide)
    (e2 : ({j} ∪ {k} : Finset (Fin 4)) = JK := by decide)
    (e3 : ({i} ∪ {l} : Finset (Fin 4)) = IL := by decide)
    (e4 : ({j} ∪ {l} : Finset (Fin 4)) = JL := by decide)
    (e5 : ({i} ∪ {j} : Finset (Fin 4)) = IJ := by decide)
    (e6 : ({k} ∪ {l} : Finset (Fin 4)) = KL := by decide)
    (e7 : ({i} ∪ {j} ∪ {k} : Finset (Fin 4)) = IJK := by decide)
    (e8 : ({i} ∪ {j} ∪ {l} : Finset (Fin 4)) = IJL := by decide) :
    0 ≤ (a1 + a2 - a3 - a4) + (a5 + a6 - a7 - a8) + (a3 + a7 - a9) - (a10 + a11 - a12) := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have t := hing i j k l hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  dsimp only [ingletonExpr, condMutualInfo, mutualInfo] at t
  rwa [e7, e8, e1, e2, e3, e4, e5, e6] at t

private lemma ofVec_isIng4 {h : EntropyVec 4} (hpm : IsPolymatroid h)
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) :
    (IMeas4.ofVec h).IsIng4 := by
  set m := IMeas4.ofVec h
  have hv : ∀ S : Finset (Fin 4), h S = m.toVec S := fun S =>
    (congrFun (IMeas4.ofVec_toVec h hpm.empty_eq) S).symm
  have v0 : h {0} = m.s0 + m.p01 + m.p02 + m.p03 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true false false false
  have v1 : h {1} = m.s1 + m.p01 + m.p12 + m.p13 + m.t0 + m.t2 + m.t3 + m.q :=
    imeas_ev hv false true false false
  have v2 : h {2} = m.s2 + m.p02 + m.p12 + m.p23 + m.t0 + m.t1 + m.t3 + m.q :=
    imeas_ev hv false false true false
  have v3 : h {3} = m.s3 + m.p03 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.q :=
    imeas_ev hv false false false true
  have v01 : h {0, 1} =
      m.s0 + m.s1 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true true false false
  have v02 : h {0, 2} =
      m.s0 + m.s2 + m.p01 + m.p02 + m.p03 + m.p12 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true false true false
  have v03 : h {0, 3} =
      m.s0 + m.s3 + m.p01 + m.p02 + m.p03 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true false false true
  have v12 : h {1, 2} =
      m.s1 + m.s2 + m.p01 + m.p02 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv false true true false
  have v13 : h {1, 3} =
      m.s1 + m.s3 + m.p01 + m.p03 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv false true false true
  have v23 : h {2, 3} =
      m.s2 + m.s3 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv false false true true
  have v123 : h {1, 2, 3} =
      m.s1 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
      m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv false true true true
  have v023 : h {0, 2, 3} =
      m.s0 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
      m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true false true true
  have v013 : h {0, 1, 3} =
      m.s0 + m.s1 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
      m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true true false true
  have v012 : h {0, 1, 2} =
      m.s0 + m.s1 + m.s2 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
      m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true true true false
  have vU : h Finset.univ =
      m.s0 + m.s1 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
      m.t0 + m.t1 + m.t2 + m.t3 + m.q :=
    imeas_ev hv true true true true
  refine
    { s0 := by linarith [mono4_r hpm v123 vU]
      s1 := by linarith [mono4_r hpm v023 vU]
      s2 := by linarith [mono4_r hpm v013 vU]
      s3 := by linarith [mono4_r hpm v012 vU]
      p01 := by linarith [cmi4_r hpm {0} {1} {2, 3} v023 v123 v23 vU]
      p02 := by linarith [cmi4_r hpm {0} {2} {1, 3} v013 v123 v13 vU]
      p03 := by linarith [cmi4_r hpm {0} {3} {1, 2} v012 v123 v12 vU]
      p12 := by linarith [cmi4_r hpm {1} {2} {0, 3} v013 v023 v03 vU]
      p13 := by linarith [cmi4_r hpm {1} {3} {0, 2} v012 v023 v02 vU]
      p23 := by linarith [cmi4_r hpm {2} {3} {0, 1} v012 v013 v01 vU]
      a01_2 := by linarith [cmi4_r hpm {0} {1} {2} v02 v12 v2 v012]
      a01_3 := by linarith [cmi4_r hpm {0} {1} {3} v03 v13 v3 v013]
      a02_1 := by linarith [cmi4_r hpm {0} {2} {1} v01 v12 v1 v012]
      a02_3 := by linarith [cmi4_r hpm {0} {2} {3} v03 v23 v3 v023]
      a03_1 := by linarith [cmi4_r hpm {0} {3} {1} v01 v13 v1 v013]
      a03_2 := by linarith [cmi4_r hpm {0} {3} {2} v02 v23 v2 v023]
      a12_0 := by linarith [cmi4_r hpm {1} {2} {0} v01 v02 v0 v012]
      a12_3 := by linarith [cmi4_r hpm {1} {2} {3} v13 v23 v3 v123]
      a13_0 := by linarith [cmi4_r hpm {1} {3} {0} v01 v03 v0 v013]
      a13_2 := by linarith [cmi4_r hpm {1} {3} {2} v12 v23 v2 v123]
      a23_0 := by linarith [cmi4_r hpm {2} {3} {0} v02 v03 v0 v023]
      a23_1 := by linarith [cmi4_r hpm {2} {3} {1} v12 v13 v1 v123]
      i01 := by linarith [mi4_r hpm {0} {1} v0 v1 v01]
      i02 := by linarith [mi4_r hpm {0} {2} v0 v2 v02]
      i03 := by linarith [mi4_r hpm {0} {3} v0 v3 v03]
      i12 := by linarith [mi4_r hpm {1} {2} v1 v2 v12]
      i13 := by linarith [mi4_r hpm {1} {3} v1 v3 v13]
      i23 := by linarith [mi4_r hpm {2} {3} v2 v3 v23]
      g01 := by linarith [ing4_r hing 0 1 2 3 v02 v12 v2 v012 v03 v13 v3 v013 v23 v0 v1 v01]
      g01b := by linarith [ing4_r hing 2 3 0 1 v02 v03 v0 v023 v12 v13 v1 v123 v01 v2 v3 v23]
      g02 := by linarith [ing4_r hing 0 2 1 3 v01 v12 v1 v012 v03 v23 v3 v023 v13 v0 v2 v02]
      g02b := by linarith [ing4_r hing 1 3 0 2 v01 v03 v0 v013 v12 v23 v2 v123 v02 v1 v3 v13]
      g03 := by linarith [ing4_r hing 0 3 1 2 v01 v13 v1 v013 v02 v23 v2 v023 v12 v0 v3 v03]
      g03b := by linarith [ing4_r hing 1 2 0 3 v01 v02 v0 v012 v13 v23 v3 v123 v03 v1 v2 v12] }

private structure IMeas4Int where
  s0 : Int
  s1 : Int
  s2 : Int
  s3 : Int
  p01 : Int
  p02 : Int
  p03 : Int
  p12 : Int
  p13 : Int
  p23 : Int
  t0 : Int
  t1 : Int
  t2 : Int
  t3 : Int
  q : Int

private def IMeas4Int.toR (a : IMeas4Int) : IMeas4 :=
  ⟨a.s0, a.s1, a.s2, a.s3, a.p01, a.p02, a.p03, a.p12, a.p13, a.p23, a.t0, a.t1, a.t2, a.t3, a.q⟩

private def IMeas4Int.evalB (a : IMeas4Int) (b0 b1 b2 b3 : Bool) : Int :=
  (if b0 then a.s0 else 0) + (if b1 then a.s1 else 0) +
  (if b2 then a.s2 else 0) + (if b3 then a.s3 else 0) +
  (if b0 || b1 then a.p01 else 0) + (if b0 || b2 then a.p02 else 0) +
  (if b0 || b3 then a.p03 else 0) + (if b1 || b2 then a.p12 else 0) +
  (if b1 || b3 then a.p13 else 0) + (if b2 || b3 then a.p23 else 0) +
  (if b1 || b2 || b3 then a.t0 else 0) + (if b0 || b2 || b3 then a.t1 else 0) +
  (if b0 || b1 || b3 then a.t2 else 0) + (if b0 || b1 || b2 then a.t3 else 0) +
  (if b0 || b1 || b2 || b3 then a.q else 0)

private lemma imeas_toVec_eq_int (a : IMeas4Int) (S : Finset (Fin 4)) :
    a.toR.toVec S = ((a.evalB (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
      (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : Int) : ℝ) := by
  rw [imeas_toVec_bools]; simp only [IMeas4.evalB, IMeas4Int.toR, IMeas4Int.evalB]
  push_cast; simp

private lemma rayIMeas_mem_bool (a : IMeas4Int) (f : Bool → Bool → Bool → Bool → Nat)
    (hf : SubspaceRankCone 4 (evalBool4 f))
    (hchk : ∀ b0 b1 b2 b3 : Bool, a.evalB b0 b1 b2 b3 = (f b0 b1 b2 b3 : Int) := by decide) :
    SubspaceRankCone 4 a.toR.toVec := by
  have heq : a.toR.toVec = evalBool4 f := funext fun S => by
    rw [imeas_toVec_eq_int, hchk]; rfl
  rwa [heq]

private lemma rayIMeas_perm_bool (a : IMeas4Int) (σ : Equiv.Perm (Fin 4)) (i0 i1 i2 i3 : Fin 4)
    (f : Bool → Bool → Bool → Bool → Nat) (hf : SubspaceRankCone 4 (evalBool4 f))
    (hi0 : σ.symm 0 = i0 := by rfl) (hi1 : σ.symm 1 = i1 := by rfl)
    (hi2 : σ.symm 2 = i2 := by rfl) (hi3 : σ.symm 3 = i3 := by rfl)
    (hchk : ∀ b0 b1 b2 b3 : Bool,
      let pick : Fin 4 → Bool | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      a.evalB b0 b1 b2 b3 = (f (pick i0) (pick i1) (pick i2) (pick i3) : Int) := by decide) :
    SubspaceRankCone 4 a.toR.toVec := by
  have hpull : SubspaceRankCone 4 (fun S => evalBool4 f (S.image σ)) :=
    subspaceRankCone_pullback_map σ hf
  have heq : a.toR.toVec = fun S => evalBool4 f (S.image σ) := funext fun S => by
    rw [imeas_toVec_eq_int, hchk]
    simp only [evalBool4]
    have mem_im : ∀ k : Fin 4, k ∈ S.image σ ↔ σ.symm k ∈ S := fun k =>
      ⟨fun h => by rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩; simpa using hx,
       fun h => Finset.mem_image.mpr ⟨σ.symm k, h, by simp⟩⟩
    have p0 := hi0 ▸ mem_im 0; have p1 := hi1 ▸ mem_im 1
    have p2 := hi2 ▸ mem_im 2; have p3 := hi3 ▸ mem_im 3
    have hp : ∀ k : Fin 4,
        (match k with
         | 0 => decide ((0 : Fin 4) ∈ S) | 1 => decide ((1 : Fin 4) ∈ S)
         | 2 => decide ((2 : Fin 4) ∈ S) | _ => decide ((3 : Fin 4) ∈ S)) = decide (k ∈ S) := by
      intro k; fin_cases k <;> rfl
    simp only [hp, p0, p1, p2, p3]; norm_cast
  rwa [heq]

-- All 8 canonical I-measure rays and their `Equiv.Perm (Fin 4)` symmetry families.
private def iuU34 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1⟩
private def iuU24 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, -2⟩
private def iuQuad5 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1⟩
private def iuU23_0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0⟩
private def iuU23_1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, -1, 0, 0, 0⟩
private def iuU23_2 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0⟩
private def iuU23_3 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0⟩
private def iuStar_0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, -2⟩
private def iuStar_1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, -2⟩
private def iuStar_2 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, -2⟩
private def iuStar_3 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, -2⟩
private def iuPlane_0 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, -1⟩
private def iuPlane_1 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, -1⟩
private def iuPlane_2 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, -1⟩
private def iuPlane_3 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, -1⟩
private def iuSpan_0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1⟩
private def iuSpan_1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, -1⟩
private def iuSpan_2 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1⟩
private def iuSpan_3 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1⟩
private def iuDup_01 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, -1⟩
private def iuDup_02 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, -1⟩
private def iuDup_03 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -1⟩
private def iuDup_12 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, -1⟩
private def iuDup_13 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, -1⟩
private def iuDup_23 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1⟩

private structure ImRaysMem : Prop where
  u34 : SubspaceRankCone 4 iuU34.toR.toVec
  u24 : SubspaceRankCone 4 iuU24.toR.toVec
  quad5 : SubspaceRankCone 4 iuQuad5.toR.toVec
  u23_0 : SubspaceRankCone 4 iuU23_0.toR.toVec
  u23_1 : SubspaceRankCone 4 iuU23_1.toR.toVec
  u23_2 : SubspaceRankCone 4 iuU23_2.toR.toVec
  u23_3 : SubspaceRankCone 4 iuU23_3.toR.toVec
  star0 : SubspaceRankCone 4 iuStar_0.toR.toVec
  star1 : SubspaceRankCone 4 iuStar_1.toR.toVec
  star2 : SubspaceRankCone 4 iuStar_2.toR.toVec
  star3 : SubspaceRankCone 4 iuStar_3.toR.toVec
  plane0 : SubspaceRankCone 4 iuPlane_0.toR.toVec
  plane1 : SubspaceRankCone 4 iuPlane_1.toR.toVec
  plane2 : SubspaceRankCone 4 iuPlane_2.toR.toVec
  plane3 : SubspaceRankCone 4 iuPlane_3.toR.toVec
  span0 : SubspaceRankCone 4 iuSpan_0.toR.toVec
  span1 : SubspaceRankCone 4 iuSpan_1.toR.toVec
  span2 : SubspaceRankCone 4 iuSpan_2.toR.toVec
  span3 : SubspaceRankCone 4 iuSpan_3.toR.toVec
  dup01 : SubspaceRankCone 4 iuDup_01.toR.toVec
  dup02 : SubspaceRankCone 4 iuDup_02.toR.toVec
  dup03 : SubspaceRankCone 4 iuDup_03.toR.toVec
  dup12 : SubspaceRankCone 4 iuDup_12.toR.toVec
  dup13 : SubspaceRankCone 4 iuDup_13.toR.toVec
  dup23 : SubspaceRankCone 4 iuDup_23.toR.toVec

private lemma imRays_mem : ImRaysMem where
  u34 := rayIMeas_mem_bool iuU34 rayU34B rayU34_mem
  u24 := rayIMeas_mem_bool iuU24 rayU24B rayU24_mem
  quad5 := rayIMeas_mem_bool iuQuad5 rayQuad5B rayQuad5_mem
  u23_0 := rayIMeas_mem_bool iuU23_0 rayU23B rayU23_mem
  u23_1 := rayIMeas_perm_bool iuU23_1 (Equiv.swap 0 1) 1 0 2 3 rayU23B rayU23_mem
  u23_2 := rayIMeas_perm_bool iuU23_2 (Equiv.swap 0 2) 2 1 0 3 rayU23B rayU23_mem
  u23_3 := rayIMeas_perm_bool iuU23_3 (Equiv.swap 0 3) 3 1 2 0 rayU23B rayU23_mem
  star0 := rayIMeas_mem_bool iuStar_0 rayStar4B rayStar4_mem
  star1 := rayIMeas_perm_bool iuStar_1 (Equiv.swap 0 1) 1 0 2 3 rayStar4B rayStar4_mem
  star2 := rayIMeas_perm_bool iuStar_2 (Equiv.swap 0 2) 2 1 0 3 rayStar4B rayStar4_mem
  star3 := rayIMeas_perm_bool iuStar_3 (Equiv.swap 0 3) 3 1 2 0 rayStar4B rayStar4_mem
  plane0 := rayIMeas_mem_bool iuPlane_0 rayPlaneB rayPlane_mem
  plane1 := rayIMeas_perm_bool iuPlane_1 (Equiv.swap 0 1) 1 0 2 3 rayPlaneB rayPlane_mem
  plane2 := rayIMeas_perm_bool iuPlane_2 (Equiv.swap 0 2) 2 1 0 3 rayPlaneB rayPlane_mem
  plane3 := rayIMeas_perm_bool iuPlane_3 (Equiv.swap 0 3) 3 1 2 0 rayPlaneB rayPlane_mem
  span0 := rayIMeas_mem_bool iuSpan_0 rayU23SpanB rayU23Span_mem
  span1 := rayIMeas_perm_bool iuSpan_1 (Equiv.swap 0 1) 1 0 2 3 rayU23SpanB rayU23Span_mem
  span2 := rayIMeas_perm_bool iuSpan_2 (Equiv.swap 0 2) 2 1 0 3 rayU23SpanB rayU23Span_mem
  span3 := rayIMeas_perm_bool iuSpan_3 (Equiv.swap 0 3) 3 1 2 0 rayU23SpanB rayU23Span_mem
  dup01 := rayIMeas_mem_bool iuDup_01 rayDupB rayDup_mem
  dup02 := rayIMeas_perm_bool iuDup_02 (Equiv.swap 1 2) 0 2 1 3 rayDupB rayDup_mem
  dup03 := rayIMeas_perm_bool iuDup_03 (Equiv.swap 1 3) 0 3 2 1 rayDupB rayDup_mem
  dup12 := rayIMeas_perm_bool iuDup_12 (Equiv.swap 0 2) 2 1 0 3 rayDupB rayDup_mem
  dup13 := rayIMeas_perm_bool iuDup_13 (Equiv.swap 0 3) 3 1 2 0 rayDupB rayDup_mem
  dup23 := rayIMeas_perm_bool iuDup_23 ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) 2 3 0 1 rayDupB rayDup_mem

private def peelStep (m r : IMeas4) (c : ℝ) : IMeas4 where
  s0 := m.s0 - c * r.s0; s1 := m.s1 - c * r.s1; s2 := m.s2 - c * r.s2; s3 := m.s3 - c * r.s3
  p01 := m.p01 - c * r.p01; p02 := m.p02 - c * r.p02; p03 := m.p03 - c * r.p03
  p12 := m.p12 - c * r.p12; p13 := m.p13 - c * r.p13; p23 := m.p23 - c * r.p23
  t0 := m.t0 - c * r.t0; t1 := m.t1 - c * r.t1; t2 := m.t2 - c * r.t2; t3 := m.t3 - c * r.t3
  q := m.q - c * r.q

private lemma peelStep_mem {m r : IMeas4} {c : ℝ} (hc : 0 ≤ c) (hr : SubspaceRankCone 4 r.toVec)
    (hrem : SubspaceRankCone 4 (peelStep m r c).toVec) : SubspaceRankCone 4 m.toVec := by
  have hcr : SubspaceRankCone 4
      (⟨c * r.s0, c * r.s1, c * r.s2, c * r.s3, c * r.p01, c * r.p02, c * r.p03, c * r.p12,
        c * r.p13, c * r.p23, c * r.t0, c * r.t1, c * r.t2, c * r.t3, c * r.q⟩ : IMeas4).toVec := by
    rw [IMeas4.toVec_smul]; exact SubspaceRankCone.smul hc hr
  exact IMeas4.toVec_add_of_sub hcr hrem

private structure Stage2Valid (m : IMeas4) : Prop where
  s0 : 0 ≤ m.s0
  s1 : 0 ≤ m.s1
  s2 : 0 ≤ m.s2
  s3 : 0 ≤ m.s3
  p01 : 0 ≤ m.p01
  p02 : 0 ≤ m.p02
  p03 : 0 ≤ m.p03
  p12 : 0 ≤ m.p12
  p13 : 0 ≤ m.p13
  p23 : 0 ≤ m.p23
  t0 : 0 ≤ m.t0
  t1 : 0 ≤ m.t1
  t2 : 0 ≤ m.t2
  t3 : 0 ≤ m.t3
  q : m.q ≤ 0
  i01 : 0 ≤ m.p01 + m.t2 + m.t3 + m.q
  i02 : 0 ≤ m.p02 + m.t1 + m.t3 + m.q
  i03 : 0 ≤ m.p03 + m.t1 + m.t2 + m.q
  i12 : 0 ≤ m.p12 + m.t0 + m.t3 + m.q
  i13 : 0 ≤ m.p13 + m.t0 + m.t2 + m.q
  i23 : 0 ≤ m.p23 + m.t0 + m.t1 + m.q

private lemma stage2_h1zero_case (tb tc td : ℝ) {pa pb pc pd D : ℝ}
    (htb : 0 < tb) (htc : 0 < tc) (hpa : 0 ≤ pa) (hpb : 0 ≤ pb) (hpc : 0 ≤ pc)
    (h4 : D ≤ td) (h5 : D ≤ pd + tc)
    (hSp : pa + tb + tc = D ∨ pb + tb + td = D ∨ pc + tc + td = D)
    (hD1 : pd = 0 ∨ pb + tb + td = D) : False := by
  have hb : D < pb + tb + td := by linarith
  have hc : D < pc + tc + td := by linarith
  have hpd : pd = 0 := by rcases hD1 with h | h <;> linarith
  rcases hSp with h | h | h <;> linarith

private lemma stage2_h1zero (tb tc td pab pac pad pbc pbd pcd D : ℝ)
    (htb : 0 < tb) (htc : 0 < tc) (htd : 0 < td)
    (hpab : 0 ≤ pab) (hpac : 0 ≤ pac) (hpad : 0 ≤ pad)
    (h4 : D ≤ pbc + td) (h5 : D ≤ pbd + tc) (h6 : D ≤ pcd + tb)
    (hS : pbc = 0 ∨ pbd = 0 ∨ pcd = 0)
    (hSp : pab + tc + td = D ∨ pac + tb + td = D ∨ pad + tb + tc = D)
    (hDac : pbd = 0 ∨ pac + tb + td = D)
    (hDad : pbc = 0 ∨ pad + tb + tc = D) : False := by
  rcases hS with rfl | rfl | rfl
  · exact stage2_h1zero_case tb tc td htb htc hpad hpac hpab (by linarith) h5
      (by rcases hSp with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h) hDac
  · exact stage2_h1zero_case tb td tc htb htd hpac hpad hpab (by linarith) h4
      (by rcases hSp with h | h | h; exact Or.inr (Or.inr (by linarith)); exact Or.inl h; exact Or.inr (Or.inl h))
      hDad
  · exact stage2_h1zero_case tc td tb htc htd hpab hpad hpac (by linarith) h4
      (by rcases hSp with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (by linarith))
          · exact Or.inr (Or.inl (by linarith)))
      (by rcases hDad with h | h; exact Or.inl h; exact Or.inr (by linarith))

private lemma stage2_h2zero (tc td pab pac pad pbc pbd pcd D : ℝ)
    (hDpos : 0 < D) (htc : 0 < tc) (hpab : 0 ≤ pab)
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
  rcases stage2_mzero h with h | h; · exact absurd h (neg_pos.mpr hq).ne'
  rcases stage2_mzero h with h | h; · exact absurd h ht.ne'
  rcases stage2_mzero h with h | h; · exact Or.inl h
  exact Or.inr (stage2_mzero h)

private lemma stage2_zS {q t1 t2 t3 a b c : ℝ} (hq : q < 0)
    (h : min (-q / 2) (min (min t1 (min t2 t3)) (min a (min b c))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3) : a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases stage2_mzero h with h | h; · exact absurd h (half_pos (neg_pos.mpr hq)).ne'
  rcases stage2_mzero h with h | h
  · rcases stage2_mzero h with h | h; · exact absurd h h1.ne'
    rcases stage2_mzero h with h | h; · exact absurd h h2.ne'
    exact absurd h h3.ne'
  · rcases stage2_mzero h with h | h; · exact Or.inl h
    exact Or.inr (stage2_mzero h)

private lemma stage2_zD' {q p p' t1 t2 : ℝ} (hq : q < 0)
    (h : min (-q) (min p (min t1 (min t2 (p' + t1 + t2 + q)))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) : p = 0 ∨ p' + t1 + t2 = -q := by
  rcases stage2_mzero h with h | h; · exact absurd h (neg_pos.mpr hq).ne'
  rcases stage2_mzero h with h | h; · exact Or.inl h
  rcases stage2_mzero h with h | h; · exact absurd h h1.ne'
  rcases stage2_mzero h with h | h; · exact absurd h h2.ne'
  exact Or.inr (eq_neg_of_add_eq_zero_left h)

private lemma stage2_zSp' {q t1 t2 t3 i1 i2 i3 : ℝ} (hq : q < 0)
    (h : min (-q) (min (min t1 (min t2 t3)) (min (i1 + q) (min (i2 + q) (i3 + q)))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3) : i1 = -q ∨ i2 = -q ∨ i3 = -q := by
  rcases stage2_mzero h with h | h; · exact absurd h (neg_pos.mpr hq).ne'
  rcases stage2_mzero h with h | h
  · rcases stage2_mzero h with h | h; · exact absurd h h1.ne'
    rcases stage2_mzero h with h | h; · exact absurd h h2.ne'
    exact absurd h h3.ne'
  · rcases stage2_mzero h with h | h; · exact Or.inl (eq_neg_of_add_eq_zero_left h)
    rcases stage2_mzero h with h | h
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

private lemma neg_le_of_i4 {p t1 t2 q : ℝ} (h : 0 ≤ p + t1 + t2 + q) : -q ≤ p + t1 + t2 :=
  neg_le_iff_add_nonneg.mpr h

private lemma neg_le_of_i3 {p ta tb q : ℝ} (hta : ta = 0) (h : 0 ≤ p + ta + tb + q) : -q ≤ p + tb := by
  rw [hta, add_zero] at h; exact neg_le_iff_add_nonneg.mpr h

private lemma neg_le_of_i3' {p ta tb q : ℝ} (htb : tb = 0) (h : 0 ≤ p + ta + tb + q) : -q ≤ p + ta := by
  rw [htb, add_zero] at h; exact neg_le_iff_add_nonneg.mpr h

private lemma neg_le_of_i2 {p ta tb q : ℝ} (hta : ta = 0) (htb : tb = 0) (h : 0 ≤ p + ta + tb + q) :
    -q ≤ p := by
  rw [hta, htb, add_zero, add_zero] at h; exact neg_le_iff_add_nonneg.mpr h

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
  have hDpos : 0 < -m.q := neg_pos.mpr hD
  have hD2pos : 0 < -m.q / 2 := half_pos hDpos
  have zU24 : m.t0 = 0 ∨ m.t1 = 0 ∨ m.t2 = 0 ∨ m.t3 = 0 := by
    rcases stage2_mzero hU24 with h | h; · exact absurd h hD2pos.ne'
    rcases stage2_mzero h with h | h <;> rcases stage2_mzero h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have zQ5 : m.p01 = 0 ∨ m.p02 = 0 ∨ m.p03 = 0 ∨ m.p12 = 0 ∨ m.p13 = 0 ∨ m.p23 = 0 := by
    rcases stage2_mzero hQ5 with h | h; · exact absurd h hDpos.ne'
    rcases stage2_mzero h with h | h <;> rcases stage2_mzero h with h | h
    · exact Or.inl h
    · rcases stage2_mzero h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases stage2_mzero h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have swap3 : ∀ {a b c : ℝ}, a = 0 ∨ b = 0 ∨ c = 0 → a = 0 ∨ c = 0 ∨ b = 0 := by
    rintro a b c (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
  have rot3a : ∀ {a b c : ℝ}, a = 0 ∨ b = 0 ∨ c = 0 → b = 0 ∨ c = 0 ∨ a = 0 := by
    rintro a b c (h | h | h); exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)
  let i2 := @neg_le_of_i2; let i3 := @neg_le_of_i3; let i3' := @neg_le_of_i3'
  let h2z := fun tc td pab pac pad pbc pbd pcd =>
    stage2_h2zero tc td pab pac pad pbc pbd pcd (-m.q) hDpos
  let h1z := fun tb tc td pab pac pad pbc pbd pcd =>
    stage2_h1zero tb tc td pab pac pad pbc pbd pcd (-m.q)
  let zp0 := fun g => stage2_zP hD g hP0; let zp1 := fun g => stage2_zP hD g hP1
  let zp2 := fun g => stage2_zP hD g hP2; let zp3 := fun g => stage2_zP hD g hP3
  let zs0 := stage2_zS hD hS0; let zs1 := stage2_zS hD hS1
  let zs2 := stage2_zS hD hS2; let zs3 := stage2_zS hD hS3
  let zsp0 := stage2_zSp' hD hSp0; let zsp1 := stage2_zSp' hD hSp1
  let zsp2 := stage2_zSp' hD hSp2; let zsp3 := stage2_zSp' hD hSp3
  let zd01 := stage2_zD' hD hD01; let zd02 := stage2_zD' hD hD02; let zd03 := stage2_zD' hD hD03
  let zd12 := stage2_zD' hD hD12; let zd13 := stage2_zD' hD hD13; let zd23 := stage2_zD' hD hD23
  have fail2 : ∀ {p ta tb : ℝ}, p = 0 → ta = 0 → tb = 0 → 0 ≤ p + ta + tb + m.q → False :=
    fun hp hta htb hi => hDpos.not_ge (hp ▸ i2 hta htb hi)
  rcases eq_or_lt_of_le hv.t0 with e0 | g0 <;> rcases eq_or_lt_of_le hv.t1 with e1 | g1 <;>
    rcases eq_or_lt_of_le hv.t2 with e2 | g2 <;> rcases eq_or_lt_of_le hv.t3 with e3 | g3
  · rcases zQ5 with h | h | h | h | h | h
    · exact fail2 h e2.symm e3.symm hv.i01
    · exact fail2 h e1.symm e3.symm hv.i02
    · exact fail2 h e1.symm e2.symm hv.i03
    · exact fail2 h e0.symm e3.symm hv.i12
    · exact fail2 h e0.symm e2.symm hv.i13
    · exact fail2 h e0.symm e1.symm hv.i23
  · rcases zp3 g3 with h | h | h
    · exact fail2 h e1.symm e2.symm hv.i03
    · exact fail2 h e0.symm e2.symm hv.i13
    · exact fail2 h e0.symm e1.symm hv.i23
  · rcases zp2 g2 with h | h | h
    · exact fail2 h e1.symm e3.symm hv.i02
    · exact fail2 h e0.symm e3.symm hv.i12
    · exact fail2 h e0.symm e1.symm hv.i23
  · exact h2z m.t2 m.t3 m.p01 m.p02 m.p03 m.p12 m.p13 m.p23 g2 hv.p01
      (i2 e0.symm e1.symm hv.i23) (i3 e1.symm hv.i02) (i3 e0.symm hv.i12)
      (i3 e1.symm hv.i03) (i3 e0.symm hv.i13) (zp2 g2) (zp3 g3) (zd01 g2 g3)
  · rcases zp1 g1 with h | h | h
    · exact fail2 h e2.symm e3.symm hv.i01
    · exact fail2 h e0.symm e3.symm hv.i12
    · exact fail2 h e0.symm e2.symm hv.i13
  · exact h2z m.t1 m.t3 m.p02 m.p01 m.p03 m.p12 m.p23 m.p13 g1 hv.p02
      (i2 e0.symm e2.symm hv.i13) (i3 e2.symm hv.i01) (i3 e0.symm hv.i12)
      (i3' e2.symm hv.i03) (i3 e0.symm hv.i23) (zp1 g1) (swap3 (zp3 g3)) (zd02 g1 g3)
  · exact h2z m.t1 m.t2 m.p03 m.p01 m.p02 m.p13 m.p23 m.p12 g1 hv.p03
      (i2 e0.symm e3.symm hv.i12) (i3' e3.symm hv.i01) (i3 e0.symm hv.i13)
      (i3' e3.symm hv.i02) (i3 e0.symm hv.i23) (swap3 (zp1 g1)) (swap3 (zp2 g2)) (zd03 g1 g2)
  · exact h1z m.t1 m.t2 m.t3 m.p01 m.p02 m.p03 m.p12 m.p13 m.p23 g1 g2 g3
      hv.p01 hv.p02 hv.p03 (i3 e0.symm hv.i12) (i3 e0.symm hv.i13) (i3 e0.symm hv.i23)
      (zs0 g1 g2 g3) (zsp0 g1 g2 g3) (zd02 g1 g3) (zd03 g1 g2)
  · rcases zp0 g0 with h | h | h
    · exact fail2 h e2.symm e3.symm hv.i01
    · exact fail2 h e1.symm e3.symm hv.i02
    · exact fail2 h e1.symm e2.symm hv.i03
  · exact h2z m.t0 m.t3 m.p12 m.p01 m.p13 m.p02 m.p23 m.p03 g0 hv.p12
      (i2 e1.symm e2.symm hv.i03) (i3 e2.symm hv.i01) (i3 e1.symm hv.i02)
      (i3' e2.symm hv.i13) (i3' e1.symm hv.i23) (zp0 g0) (rot3a (zp3 g3)) (zd12 g0 g3)
  · exact h2z m.t0 m.t2 m.p13 m.p01 m.p12 m.p03 m.p23 m.p02 g0 hv.p13
      (i2 e1.symm e3.symm hv.i02) (i3' e3.symm hv.i01) (i3 e1.symm hv.i03)
      (i3' e3.symm hv.i12) (i3' e1.symm hv.i23) (swap3 (zp0 g0)) (rot3a (zp2 g2)) (zd13 g0 g2)
  · exact h1z m.t0 m.t2 m.t3 m.p01 m.p12 m.p13 m.p02 m.p03 m.p23 g0 g2 g3
      hv.p01 hv.p12 hv.p13 (i3 e1.symm hv.i02) (i3 e1.symm hv.i03) (i3' e1.symm hv.i23)
      (zs1 g0 g2 g3) (zsp1 g0 g2 g3) (zd12 g0 g3) (zd13 g0 g2)
  · exact h2z m.t0 m.t1 m.p23 m.p02 m.p12 m.p03 m.p13 m.p01 g0 hv.p23
      (i2 e2.symm e3.symm hv.i01) (i3' e3.symm hv.i02) (i3' e2.symm hv.i03)
      (i3' e3.symm hv.i12) (i3' e2.symm hv.i13) (rot3a (zp0 g0)) (rot3a (zp1 g1)) (zd23 g0 g1)
  · exact h1z m.t0 m.t1 m.t3 m.p02 m.p12 m.p23 m.p01 m.p03 m.p13 g0 g1 g3
      hv.p02 hv.p12 hv.p23 (i3 e2.symm hv.i01) (i3' e2.symm hv.i03) (i3' e2.symm hv.i13)
      (zs2 g0 g1 g3) (zsp2 g0 g1 g3) (zd12 g0 g3) (zd23 g0 g1)
  · exact h1z m.t0 m.t1 m.t2 m.p03 m.p13 m.p23 m.p01 m.p02 m.p12 g0 g1 g2
      hv.p03 hv.p13 hv.p23 (i3' e3.symm hv.i01) (i3' e3.symm hv.i02) (i3' e3.symm hv.i12)
      (zs3 g0 g1 g2) (zsp3 g0 g1 g2) (zd13 g0 g2) (zd23 g0 g1)
  · rcases zU24 with h | h | h | h
    · exact absurd h g0.ne'
    · exact absurd h g1.ne'
    · exact absurd h g2.ne'
    · exact absurd h g3.ne'

private structure Stage2Le (m' m : IMeas4) : Prop where
  q : -m'.q ≤ -m.q
  p01 : m'.p01 ≤ m.p01
  p02 : m'.p02 ≤ m.p02
  p03 : m'.p03 ≤ m.p03
  p12 : m'.p12 ≤ m.p12
  p13 : m'.p13 ≤ m.p13
  p23 : m'.p23 ≤ m.p23
  t0 : m'.t0 ≤ m.t0
  t1 : m'.t1 ≤ m.t1
  t2 : m'.t2 ≤ m.t2
  t3 : m'.t3 ≤ m.t3
  i01 : m'.p01 + m'.t2 + m'.t3 + m'.q ≤ m.p01 + m.t2 + m.t3 + m.q
  i02 : m'.p02 + m'.t1 + m'.t3 + m'.q ≤ m.p02 + m.t1 + m.t3 + m.q
  i03 : m'.p03 + m'.t1 + m'.t2 + m'.q ≤ m.p03 + m.t1 + m.t2 + m.q
  i12 : m'.p12 + m'.t0 + m'.t3 + m'.q ≤ m.p12 + m.t0 + m.t3 + m.q
  i13 : m'.p13 + m'.t0 + m'.t2 + m'.q ≤ m.p13 + m.t0 + m.t2 + m.q
  i23 : m'.p23 + m'.t0 + m'.t1 + m'.q ≤ m.p23 + m.t0 + m.t1 + m.q

private lemma Stage2Le.trans {a b c : IMeas4} (h1 : Stage2Le a b) (h2 : Stage2Le b c) :
    Stage2Le a c where
  q := h1.q.trans h2.q; p01 := h1.p01.trans h2.p01; p02 := h1.p02.trans h2.p02
  p03 := h1.p03.trans h2.p03; p12 := h1.p12.trans h2.p12; p13 := h1.p13.trans h2.p13
  p23 := h1.p23.trans h2.p23; t0 := h1.t0.trans h2.t0; t1 := h1.t1.trans h2.t1
  t2 := h1.t2.trans h2.t2; t3 := h1.t3.trans h2.t3; i01 := h1.i01.trans h2.i01
  i02 := h1.i02.trans h2.i02; i03 := h1.i03.trans h2.i03; i12 := h1.i12.trans h2.i12
  i13 := h1.i13.trans h2.i13; i23 := h1.i23.trans h2.i23

private lemma sub_add4_mul (x1 x2 x3 x4 y1 y2 y3 y4 c : ℝ) :
    (x1 - c * y1) + (x2 - c * y2) + (x3 - c * y3) + (x4 - c * y4) =
      (x1 + x2 + x3 + x4) - c * (y1 + y2 + y3 + y4) := by ring

private def IMeas4Int.isRaySpec (a : IMeas4Int) : Bool :=
  a.s0 == 0 && a.s1 == 0 && a.s2 == 0 && a.s3 == 0 &&
  (0 ≤ a.p01 && a.p01 ≤ 1) && (0 ≤ a.p02 && a.p02 ≤ 1) && (0 ≤ a.p03 && a.p03 ≤ 1) &&
  (0 ≤ a.p12 && a.p12 ≤ 1) && (0 ≤ a.p13 && a.p13 ≤ 1) && (0 ≤ a.p23 && a.p23 ≤ 1) &&
  (0 ≤ a.t0 && a.t0 ≤ 1) && (0 ≤ a.t1 && a.t1 ≤ 1) && (0 ≤ a.t2 && a.t2 ≤ 1) &&
  (0 ≤ a.t3 && a.t3 ≤ 1) && a.q ≤ 0 &&
  (0 ≤ a.p01 + a.t2 + a.t3 + a.q && a.p01 + a.t2 + a.t3 + a.q ≤ 1) &&
  (0 ≤ a.p02 + a.t1 + a.t3 + a.q && a.p02 + a.t1 + a.t3 + a.q ≤ 1) &&
  (0 ≤ a.p03 + a.t1 + a.t2 + a.q && a.p03 + a.t1 + a.t2 + a.q ≤ 1) &&
  (0 ≤ a.p12 + a.t0 + a.t3 + a.q && a.p12 + a.t0 + a.t3 + a.q ≤ 1) &&
  (0 ≤ a.p13 + a.t0 + a.t2 + a.q && a.p13 + a.t0 + a.t2 + a.q ≤ 1) &&
  (0 ≤ a.p23 + a.t0 + a.t1 + a.q && a.p23 + a.t0 + a.t1 + a.q ≤ 1)

private structure Stage2RayBound (x : IMeas4) (a : IMeas4Int) (c : ℝ) : Prop where
  q : c * (-(a.q : ℝ)) ≤ -x.q
  p01 : (if a.p01 ≤ 0 then True else c ≤ x.p01) := by trivial
  p02 : (if a.p02 ≤ 0 then True else c ≤ x.p02) := by trivial
  p03 : (if a.p03 ≤ 0 then True else c ≤ x.p03) := by trivial
  p12 : (if a.p12 ≤ 0 then True else c ≤ x.p12) := by trivial
  p13 : (if a.p13 ≤ 0 then True else c ≤ x.p13) := by trivial
  p23 : (if a.p23 ≤ 0 then True else c ≤ x.p23) := by trivial
  t0 : (if a.t0 ≤ 0 then True else c ≤ x.t0) := by trivial
  t1 : (if a.t1 ≤ 0 then True else c ≤ x.t1) := by trivial
  t2 : (if a.t2 ≤ 0 then True else c ≤ x.t2) := by trivial
  t3 : (if a.t3 ≤ 0 then True else c ≤ x.t3) := by trivial
  i01 : (if a.p01 + a.t2 + a.t3 + a.q ≤ 0 then True else c ≤ x.p01 + x.t2 + x.t3 + x.q) := by trivial
  i02 : (if a.p02 + a.t1 + a.t3 + a.q ≤ 0 then True else c ≤ x.p02 + x.t1 + x.t3 + x.q) := by trivial
  i03 : (if a.p03 + a.t1 + a.t2 + a.q ≤ 0 then True else c ≤ x.p03 + x.t1 + x.t2 + x.q) := by trivial
  i12 : (if a.p12 + a.t0 + a.t3 + a.q ≤ 0 then True else c ≤ x.p12 + x.t0 + x.t3 + x.q) := by trivial
  i13 : (if a.p13 + a.t0 + a.t2 + a.q ≤ 0 then True else c ≤ x.p13 + x.t0 + x.t2 + x.q) := by trivial
  i23 : (if a.p23 + a.t0 + a.t1 + a.q ≤ 0 then True else c ≤ x.p23 + x.t0 + x.t1 + x.q) := by trivial

private lemma bnd_need {k : Int} {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hk1 : k ≤ 1) (h : if k ≤ 0 then True else c ≤ x) : c * (k : ℝ) ≤ x := by
  by_cases h0 : k ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (Int.cast_nonpos.mpr h0)).trans hx
  · simp only [h0, ↓reduceIte] at h
    exact (mul_le_of_le_one_right hc (by exact_mod_cast hk1)).trans h

private lemma q1_bnd {a : IMeas4Int} {c x : ℝ} (ha : a.q = -1) (h : c ≤ x) :
    c * (-(a.q : ℝ)) ≤ x := by rw [ha, Int.cast_neg, Int.cast_one, neg_neg, mul_one]; exact h

private lemma q2_bnd {a : IMeas4Int} {c x : ℝ} (ha : a.q = -2) (h : c ≤ x / 2) :
    c * (-(a.q : ℝ)) ≤ x := by
  rw [ha, Int.cast_neg, Int.cast_ofNat, neg_neg]; exact (le_div_iff₀ zero_lt_two).mp h

private lemma q1b {a : IMeas4Int} {x y : ℝ} (ha : a.q = -1 := by rfl) :
    min x y * (-(a.q : ℝ)) ≤ x := q1_bnd ha (min_le_left _ _)

private lemma q2b {a : IMeas4Int} {x y : ℝ} (ha : a.q = -2 := by rfl) :
    min (x / 2) y * (-(a.q : ℝ)) ≤ x := q2_bnd ha (min_le_left _ _)

private lemma div2_le {a b : ℝ} (h : a ≤ b) : a / 2 ≤ b / 2 := div_le_div_of_nonneg_right h zero_le_two

private lemma stage2_step {x : IMeas4} (hx : Stage2Valid x) {a : IMeas4Int} {c : ℝ}
    (hc : 0 ≤ c) (hr : SubspaceRankCone 4 a.toR.toVec) (hb : Stage2RayBound x a c)
    (hspec : a.isRaySpec = true := by decide) :
    ∃ m' : IMeas4, m' = peelStep x a.toR c ∧ Stage2Valid m' ∧ Stage2Le m' x ∧
      (SubspaceRankCone 4 m'.toVec → SubspaceRankCone 4 x.toVec) := by
  simp only [IMeas4Int.isRaySpec, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hp01⟩, hp02⟩, hp03⟩, hp12⟩,
    hp13⟩, hp23⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩, hq⟩, hi01⟩, hi02⟩, hi03⟩, hi12⟩, hi13⟩, hi23⟩
  have hcast : ∀ n : Int, 0 ≤ n → (0 : ℝ) ≤ (n : ℝ) := fun _ hn => by exact_mod_cast hn
  have hrq : a.toR.q ≤ 0 := Int.cast_nonpos.mpr hq
  have hmq : 0 ≤ c * (-a.toR.q) := mul_nonneg hc (neg_nonneg.mpr hrq)
  have hq' : -(x.q - c * a.toR.q) = -x.q - c * (-a.toR.q) := by ring
  refine ⟨peelStep x a.toR c, rfl,
    { s0 := by simp [peelStep, IMeas4Int.toR, hs0, hx.s0]
      s1 := by simp [peelStep, IMeas4Int.toR, hs1, hx.s1]
      s2 := by simp [peelStep, IMeas4Int.toR, hs2, hx.s2]
      s3 := by simp [peelStep, IMeas4Int.toR, hs3, hx.s3]
      p01 := sub_nonneg.mpr (bnd_need hc hx.p01 hp01.2 hb.p01)
      p02 := sub_nonneg.mpr (bnd_need hc hx.p02 hp02.2 hb.p02)
      p03 := sub_nonneg.mpr (bnd_need hc hx.p03 hp03.2 hb.p03)
      p12 := sub_nonneg.mpr (bnd_need hc hx.p12 hp12.2 hb.p12)
      p13 := sub_nonneg.mpr (bnd_need hc hx.p13 hp13.2 hb.p13)
      p23 := sub_nonneg.mpr (bnd_need hc hx.p23 hp23.2 hb.p23)
      t0 := sub_nonneg.mpr (bnd_need hc hx.t0 ht0.2 hb.t0)
      t1 := sub_nonneg.mpr (bnd_need hc hx.t1 ht1.2 hb.t1)
      t2 := sub_nonneg.mpr (bnd_need hc hx.t2 ht2.2 hb.t2)
      t3 := sub_nonneg.mpr (bnd_need hc hx.t3 ht3.2 hb.t3)
      q := neg_nonneg.mp (hq' ▸ sub_nonneg.mpr hb.q)
      i01 := by
        dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i01 hi01.2 hb.i01)
      i02 := by
        dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i02 hi02.2 hb.i02)
      i03 := by
        dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i03 hi03.2 hb.i03)
      i12 := by
        dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i12 hi12.2 hb.i12)
      i13 := by
        dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i13 hi13.2 hb.i13)
      i23 := by
        dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i23 hi23.2 hb.i23) },
    { q := by dsimp [peelStep]; rw [hq']; exact sub_le_self _ hmq
      p01 := sub_le_self _ (mul_nonneg hc (hcast _ hp01.1))
      p02 := sub_le_self _ (mul_nonneg hc (hcast _ hp02.1))
      p03 := sub_le_self _ (mul_nonneg hc (hcast _ hp03.1))
      p12 := sub_le_self _ (mul_nonneg hc (hcast _ hp12.1))
      p13 := sub_le_self _ (mul_nonneg hc (hcast _ hp13.1))
      p23 := sub_le_self _ (mul_nonneg hc (hcast _ hp23.1))
      t0 := sub_le_self _ (mul_nonneg hc (hcast _ ht0.1))
      t1 := sub_le_self _ (mul_nonneg hc (hcast _ ht1.1))
      t2 := sub_le_self _ (mul_nonneg hc (hcast _ ht2.1))
      t3 := sub_le_self _ (mul_nonneg hc (hcast _ ht3.1))
      i01 := by dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
                exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi01.1))
      i02 := by dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
                exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi02.1))
      i03 := by dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
                exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi03.1))
      i12 := by dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
                exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi12.1))
      i13 := by dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
                exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi13.1))
      i23 := by dsimp [peelStep, IMeas4Int.toR]; rw [sub_add4_mul]
                exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi23.1)) },
    peelStep_mem hc hr⟩

private lemma min_sub_const (a b c : ℝ) : min (a - c) (b - c) = min a b - c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h c)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h c)]

private lemma min_u24_self (q t0 t1 t2 t3 : ℝ) :
    let c := min (-q / 2) (min (min t0 t1) (min t2 t3))
    min (-(q - c * ((-2 : Int) : ℝ)) / 2) (min (min (t0 - c * ((1 : Int) : ℝ)) (t1 - c * ((1 : Int) : ℝ)))
      (min (t2 - c * ((1 : Int) : ℝ)) (t3 - c * ((1 : Int) : ℝ)))) = 0 := by
  intro c; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, mul_one]
  rw [show -(q - c * -2) / 2 = -q / 2 - c by ring]; simp only [min_sub_const]; exact sub_self c

private lemma min_star_self (q t1 t2 t3 p1 p2 p3 : ℝ) :
    let c := min (-q / 2) (min (min t1 (min t2 t3)) (min p1 (min p2 p3)))
    min (-(q - c * ((-2 : Int) : ℝ)) / 2)
      (min (min (t1 - c * ((1 : Int) : ℝ)) (min (t2 - c * ((1 : Int) : ℝ)) (t3 - c * ((1 : Int) : ℝ))))
      (min (p1 - c * ((1 : Int) : ℝ)) (min (p2 - c * ((1 : Int) : ℝ)) (p3 - c * ((1 : Int) : ℝ))))) = 0 := by
  intro c; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, mul_one]
  rw [show -(q - c * -2) / 2 = -q / 2 - c by ring]; simp only [min_sub_const]; exact sub_self c

private lemma min_plane_self (q t p1 p2 p3 : ℝ) :
    let c := min (-q) (min t (min p1 (min p2 p3)))
    min (-(q - c * ((-1 : Int) : ℝ))) (min (t - c * ((1 : Int) : ℝ))
      (min (p1 - c * ((1 : Int) : ℝ)) (min (p2 - c * ((1 : Int) : ℝ)) (p3 - c * ((1 : Int) : ℝ))))) = 0 := by
  intro c; simp only [Int.cast_neg, Int.cast_one, mul_one]
  rw [show -(q - c * -1) = -q - c by ring]; simp only [min_sub_const]; exact sub_self c

private lemma min_quad5_self (q p01 p02 p03 p12 p13 p23 : ℝ) :
    let c := min (-q) (min (min p01 (min p02 p03)) (min p12 (min p13 p23)))
    min (-(q - c * ((-1 : Int) : ℝ)))
      (min (min (p01 - c * ((1 : Int) : ℝ)) (min (p02 - c * ((1 : Int) : ℝ)) (p03 - c * ((1 : Int) : ℝ))))
      (min (p12 - c * ((1 : Int) : ℝ)) (min (p13 - c * ((1 : Int) : ℝ)) (p23 - c * ((1 : Int) : ℝ))))) = 0 := by
  intro c; simp only [Int.cast_neg, Int.cast_one, mul_one]
  rw [show -(q - c * -1) = -q - c by ring]; simp only [min_sub_const]; exact sub_self c

private lemma min_dup_self (q p p' t1 t2 : ℝ) :
    let c := min (-q) (min p (min t1 (min t2 (p' + t1 + t2 + q))))
    min (-(q - c * ((-1 : Int) : ℝ)))
      (min (p - c * ((1 : Int) : ℝ)) (min (t1 - c * ((1 : Int) : ℝ)) (min (t2 - c * ((1 : Int) : ℝ))
      ((p' - c * ((0 : Int) : ℝ)) + (t1 - c * ((1 : Int) : ℝ)) +
        (t2 - c * ((1 : Int) : ℝ)) + (q - c * ((-1 : Int) : ℝ)))))) = 0 := by
  intro c; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one, mul_zero, sub_zero]
  rw [show -(q - c * -1) = -q - c by ring,
    show p' + (t1 - c) + (t2 - c) + (q - c * -1) = (p' + t1 + t2 + q) - c by ring]
  simp only [min_sub_const]; exact sub_self c

private lemma min_span_self (q t1 t2 t3 p1 p2 p3 : ℝ) :
    let c := min (-q) (min (min t1 (min t2 t3))
      (min (p1 + t2 + t3 + q) (min (p2 + t1 + t3 + q) (p3 + t1 + t2 + q))))
    min (-(q - c * ((-1 : Int) : ℝ)))
      (min (min (t1 - c * ((1 : Int) : ℝ)) (min (t2 - c * ((1 : Int) : ℝ)) (t3 - c * ((1 : Int) : ℝ))))
      (min ((p1 - c * ((0 : Int) : ℝ)) + (t2 - c * ((1 : Int) : ℝ)) +
          (t3 - c * ((1 : Int) : ℝ)) + (q - c * ((-1 : Int) : ℝ)))
        (min ((p2 - c * ((0 : Int) : ℝ)) + (t1 - c * ((1 : Int) : ℝ)) +
            (t3 - c * ((1 : Int) : ℝ)) + (q - c * ((-1 : Int) : ℝ)))
          ((p3 - c * ((0 : Int) : ℝ)) + (t1 - c * ((1 : Int) : ℝ)) +
            (t2 - c * ((1 : Int) : ℝ)) + (q - c * ((-1 : Int) : ℝ)))))) = 0 := by
  intro c; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one, mul_zero, sub_zero]
  rw [show -(q - c * -1) = -q - c by ring,
    show p1 + (t2 - c) + (t3 - c) + (q - c * -1) = (p1 + t2 + t3 + q) - c by ring,
    show p2 + (t1 - c) + (t3 - c) + (q - c * -1) = (p2 + t1 + t3 + q) - c by ring,
    show p3 + (t1 - c) + (t2 - c) + (q - c * -1) = (p3 + t1 + t2 + q) - c by ring]
  simp only [min_sub_const]; exact sub_self c

private lemma imeas_toVec_mem_of_nonneg (m : IMeas4)
    (hs0 : 0 ≤ m.s0) (hs1 : 0 ≤ m.s1) (hs2 : 0 ≤ m.s2) (hs3 : 0 ≤ m.s3)
    (hp01 : 0 ≤ m.p01) (hp02 : 0 ≤ m.p02) (hp03 : 0 ≤ m.p03)
    (hp12 : 0 ≤ m.p12) (hp13 : 0 ≤ m.p13) (hp23 : 0 ≤ m.p23)
    (ht0 : 0 ≤ m.t0) (ht1 : 0 ≤ m.t1) (ht2 : 0 ≤ m.t2) (ht3 : 0 ≤ m.t3)
    (hq : 0 ≤ m.q) : SubspaceRankCone 4 m.toVec := by
  refine muToVec_mem_of_nonneg fun A => ?_
  unfold IMeas4.toAtom; split <;> first | assumption | exact le_rfl

private lemma mz2 {a₁ a₂ b₁ b₂ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂)
    (hz : min b₁ b₂ = 0) : min a₁ a₂ = 0 :=
  le_antisymm (hz ▸ min_le_min l1 l2) (le_min h1 h2)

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

private lemma half_neg_nonneg {q : ℝ} (hq : q ≤ 0) : 0 ≤ -q / 2 :=
  div_nonneg (neg_nonneg.mpr hq) zero_le_two

private lemma nn5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ min a (min b (min c (min d e))) := le_min ha (le_min hb (le_min hc (le_min hd he)))

private lemma nn7 {a b c d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ min a (min (min b (min c d)) (min e (min f g))) :=
  le_min ha (le_min (le_min hb (le_min hc hd)) (le_min he (le_min hf hg)))

private lemma u24_b1 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ b :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
private lemma u24_b2 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ c :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
private lemma u24_b3 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ d :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
private lemma u24_b4 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ e :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

private lemma m5_2 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ b :=
  le_trans (min_le_right _ _) (min_le_left _ _)
private lemma m5_3 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ c :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
private lemma m5_4 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ d :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
private lemma m5_5 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ e :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

private lemma m7_2 {a b c d e f g : ℝ} : min a (min (min b (min c d)) (min e (min f g))) ≤ b :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
private lemma m7_3 {a b c d e f g : ℝ} : min a (min (min b (min c d)) (min e (min f g))) ≤ c :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
private lemma m7_4 {a b c d e f g : ℝ} : min a (min (min b (min c d)) (min e (min f g))) ≤ d :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
private lemma m7_5 {a b c d e f g : ℝ} : min a (min (min b (min c d)) (min e (min f g))) ≤ e :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
private lemma m7_6 {a b c d e f g : ℝ} : min a (min (min b (min c d)) (min e (min f g))) ≤ f :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
private lemma m7_7 {a b c d e f g : ℝ} : min a (min (min b (min c d)) (min e (min f g))) ≤ g :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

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
  obtain ⟨m1, hm1, hv1, hl1, hw1⟩ := stage2_step hv
    (le_min (half_neg_nonneg hv.q) (le_min (le_min hv.t0 hv.t1) (le_min hv.t2 hv.t3))) hm.u24
    { q := q2b, t0 := u24_b1, t1 := u24_b2, t2 := u24_b3, t3 := u24_b4 }
  obtain ⟨m2, hm2, hv2, hl2, hw2⟩ := stage2_step hv1
    (nn7 (half_neg_nonneg hv1.q) hv1.t1 hv1.t2 hv1.t3 hv1.p12 hv1.p13 hv1.p23) hm.star0
    { q := q2b, t1 := m7_2, t2 := m7_3, t3 := m7_4, p12 := m7_5, p13 := m7_6, p23 := m7_7 }
  obtain ⟨m3, hm3, hv3, hl3, hw3⟩ := stage2_step hv2
    (nn7 (half_neg_nonneg hv2.q) hv2.t0 hv2.t2 hv2.t3 hv2.p02 hv2.p03 hv2.p23) hm.star1
    { q := q2b, t0 := m7_2, t2 := m7_3, t3 := m7_4, p02 := m7_5, p03 := m7_6, p23 := m7_7 }
  obtain ⟨m4, hm4, hv4, hl4, hw4⟩ := stage2_step hv3
    (nn7 (half_neg_nonneg hv3.q) hv3.t0 hv3.t1 hv3.t3 hv3.p01 hv3.p03 hv3.p13) hm.star2
    { q := q2b, t0 := m7_2, t1 := m7_3, t3 := m7_4, p01 := m7_5, p03 := m7_6, p13 := m7_7 }
  obtain ⟨m5, hm5, hv5, hl5, hw5⟩ := stage2_step hv4
    (nn7 (half_neg_nonneg hv4.q) hv4.t0 hv4.t1 hv4.t2 hv4.p01 hv4.p02 hv4.p12) hm.star3
    { q := q2b, t0 := m7_2, t1 := m7_3, t2 := m7_4, p01 := m7_5, p02 := m7_6, p12 := m7_7 }
  obtain ⟨m6, hm6, hv6, hl6, hw6⟩ := stage2_step hv5
    (nn5 (neg_nonneg.mpr hv5.q) hv5.t0 hv5.p01 hv5.p02 hv5.p03) hm.plane0
    { q := q1b, t0 := m5_2, p01 := m5_3, p02 := m5_4, p03 := m5_5 }
  obtain ⟨m7, hm7, hv7, hl7, hw7⟩ := stage2_step hv6
    (nn5 (neg_nonneg.mpr hv6.q) hv6.t1 hv6.p01 hv6.p12 hv6.p13) hm.plane1
    { q := q1b, t1 := m5_2, p01 := m5_3, p12 := m5_4, p13 := m5_5 }
  obtain ⟨m8, hm8, hv8, hl8, hw8⟩ := stage2_step hv7
    (nn5 (neg_nonneg.mpr hv7.q) hv7.t2 hv7.p02 hv7.p12 hv7.p23) hm.plane2
    { q := q1b, t2 := m5_2, p02 := m5_3, p12 := m5_4, p23 := m5_5 }
  obtain ⟨m9, hm9, hv9, hl9, hw9⟩ := stage2_step hv8
    (nn5 (neg_nonneg.mpr hv8.q) hv8.t3 hv8.p03 hv8.p13 hv8.p23) hm.plane3
    { q := q1b, t3 := m5_2, p03 := m5_3, p13 := m5_4, p23 := m5_5 }
  obtain ⟨m10, hm10, hv10, hl10, hw10⟩ := stage2_step hv9
    (nn7 (neg_nonneg.mpr hv9.q) hv9.p01 hv9.p02 hv9.p03 hv9.p12 hv9.p13 hv9.p23) hm.quad5
    { q := q1b, p01 := m7_2, p02 := m7_3, p03 := m7_4, p12 := m7_5, p13 := m7_6, p23 := m7_7 }
  have l9 := hl10; have l8 := l9.trans hl9; have l7 := l8.trans hl8
  have l6 := l7.trans hl7; have l5 := l6.trans hl6; have l4 := l5.trans hl5
  have l3 := l4.trans hl4; have l2 := l3.trans hl3; have l1 := l2.trans hl2
  have hq2 : 0 ≤ -m10.q / 2 := half_neg_nonneg hv10.q
  have hq1 : 0 ≤ -m10.q := neg_nonneg.mpr hv10.q
  refine ⟨m10, hv10,
    mz2 hq2 (le_min (le_min hv10.t0 hv10.t1) (le_min hv10.t2 hv10.t3))
      (div2_le l1.q) (min_le_min (min_le_min l1.t0 l1.t1) (min_le_min l1.t2 l1.t3))
      (by rw [hm1]; exact min_u24_self m.q m.t0 m.t1 m.t2 m.t3),
    mz7 hq2 hv10.t1 hv10.t2 hv10.t3 hv10.p12 hv10.p13 hv10.p23
      (div2_le l2.q) l2.t1 l2.t2 l2.t3 l2.p12 l2.p13 l2.p23
      (by rw [hm2]; exact min_star_self m1.q m1.t1 m1.t2 m1.t3 m1.p12 m1.p13 m1.p23),
    mz7 hq2 hv10.t0 hv10.t2 hv10.t3 hv10.p02 hv10.p03 hv10.p23
      (div2_le l3.q) l3.t0 l3.t2 l3.t3 l3.p02 l3.p03 l3.p23
      (by rw [hm3]; exact min_star_self m2.q m2.t0 m2.t2 m2.t3 m2.p02 m2.p03 m2.p23),
    mz7 hq2 hv10.t0 hv10.t1 hv10.t3 hv10.p01 hv10.p03 hv10.p13
      (div2_le l4.q) l4.t0 l4.t1 l4.t3 l4.p01 l4.p03 l4.p13
      (by rw [hm4]; exact min_star_self m3.q m3.t0 m3.t1 m3.t3 m3.p01 m3.p03 m3.p13),
    mz7 hq2 hv10.t0 hv10.t1 hv10.t2 hv10.p01 hv10.p02 hv10.p12
      (div2_le l5.q) l5.t0 l5.t1 l5.t2 l5.p01 l5.p02 l5.p12
      (by rw [hm5]; exact min_star_self m4.q m4.t0 m4.t1 m4.t2 m4.p01 m4.p02 m4.p12),
    mz5 hq1 hv10.t0 hv10.p01 hv10.p02 hv10.p03 l6.q l6.t0 l6.p01 l6.p02 l6.p03
      (by rw [hm6]; exact min_plane_self m5.q m5.t0 m5.p01 m5.p02 m5.p03),
    mz5 hq1 hv10.t1 hv10.p01 hv10.p12 hv10.p13 l7.q l7.t1 l7.p01 l7.p12 l7.p13
      (by rw [hm7]; exact min_plane_self m6.q m6.t1 m6.p01 m6.p12 m6.p13),
    mz5 hq1 hv10.t2 hv10.p02 hv10.p12 hv10.p23 l8.q l8.t2 l8.p02 l8.p12 l8.p23
      (by rw [hm8]; exact min_plane_self m7.q m7.t2 m7.p02 m7.p12 m7.p23),
    mz5 hq1 hv10.t3 hv10.p03 hv10.p13 hv10.p23 l9.q l9.t3 l9.p03 l9.p13 l9.p23
      (by rw [hm9]; exact min_plane_self m8.q m8.t3 m8.p03 m8.p13 m8.p23),
    by rw [hm10]; exact min_quad5_self m9.q m9.p01 m9.p02 m9.p03 m9.p12 m9.p13 m9.p23,
    fun hm10 => hw1 (hw2 (hw3 (hw4 (hw5 (hw6 (hw7 (hw8 (hw9 (hw10 hm10)))))))))⟩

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
  obtain ⟨m11, hm11, hv11, hl11, hw11⟩ := stage2_step hv10
    (nn5 (neg_nonneg.mpr hv10.q) hv10.p23 hv10.t2 hv10.t3 hv10.i01) hm.dup01
    { q := q1b, p23 := m5_2, t2 := m5_3, t3 := m5_4, i01 := m5_5 }
  obtain ⟨m12, hm12, hv12, hl12, hw12⟩ := stage2_step hv11
    (nn5 (neg_nonneg.mpr hv11.q) hv11.p13 hv11.t1 hv11.t3 hv11.i02) hm.dup02
    { q := q1b, p13 := m5_2, t1 := m5_3, t3 := m5_4, i02 := m5_5 }
  obtain ⟨m13, hm13, hv13, hl13, hw13⟩ := stage2_step hv12
    (nn5 (neg_nonneg.mpr hv12.q) hv12.p12 hv12.t1 hv12.t2 hv12.i03) hm.dup03
    { q := q1b, p12 := m5_2, t1 := m5_3, t2 := m5_4, i03 := m5_5 }
  obtain ⟨m14, hm14, hv14, hl14, hw14⟩ := stage2_step hv13
    (nn5 (neg_nonneg.mpr hv13.q) hv13.p03 hv13.t0 hv13.t3 hv13.i12) hm.dup12
    { q := q1b, p03 := m5_2, t0 := m5_3, t3 := m5_4, i12 := m5_5 }
  obtain ⟨m15, hm15, hv15, hl15, hw15⟩ := stage2_step hv14
    (nn5 (neg_nonneg.mpr hv14.q) hv14.p02 hv14.t0 hv14.t2 hv14.i13) hm.dup13
    { q := q1b, p02 := m5_2, t0 := m5_3, t2 := m5_4, i13 := m5_5 }
  obtain ⟨m16, hm16, hv16, hl16, hw16⟩ := stage2_step hv15
    (nn5 (neg_nonneg.mpr hv15.q) hv15.p01 hv15.t0 hv15.t1 hv15.i23) hm.dup23
    { q := q1b, p01 := m5_2, t0 := m5_3, t1 := m5_4, i23 := m5_5 }
  have l15 := hl16; have l14 := l15.trans hl15; have l13 := l14.trans hl14
  have l12 := l13.trans hl13; have l11 := l12.trans hl12; have l10 := l11.trans hl11
  have hq1 : 0 ≤ -m16.q := neg_nonneg.mpr hv16.q
  refine ⟨m16, hv16, l10,
    mz5 hq1 hv16.p23 hv16.t2 hv16.t3 hv16.i01 l11.q l11.p23 l11.t2 l11.t3 l11.i01
      (by rw [hm11]; exact min_dup_self m10.q m10.p23 m10.p01 m10.t2 m10.t3),
    mz5 hq1 hv16.p13 hv16.t1 hv16.t3 hv16.i02 l12.q l12.p13 l12.t1 l12.t3 l12.i02
      (by rw [hm12]; exact min_dup_self m11.q m11.p13 m11.p02 m11.t1 m11.t3),
    mz5 hq1 hv16.p12 hv16.t1 hv16.t2 hv16.i03 l13.q l13.p12 l13.t1 l13.t2 l13.i03
      (by rw [hm13]; exact min_dup_self m12.q m12.p12 m12.p03 m12.t1 m12.t2),
    mz5 hq1 hv16.p03 hv16.t0 hv16.t3 hv16.i12 l14.q l14.p03 l14.t0 l14.t3 l14.i12
      (by rw [hm14]; exact min_dup_self m13.q m13.p03 m13.p12 m13.t0 m13.t3),
    mz5 hq1 hv16.p02 hv16.t0 hv16.t2 hv16.i13 l15.q l15.p02 l15.t0 l15.t2 l15.i13
      (by rw [hm15]; exact min_dup_self m14.q m14.p02 m14.p13 m14.t0 m14.t2),
    by rw [hm16]; exact min_dup_self m15.q m15.p01 m15.p23 m15.t0 m15.t1,
    fun hm16 => hw11 (hw12 (hw13 (hw14 (hw15 (hw16 hm16)))))⟩

private lemma stage2_peel_complete {m : IMeas4} (hv : Stage2Valid m) :
    SubspaceRankCone 4 m.toVec := by
  have hm := imRays_mem
  obtain ⟨m10, hv10, hzU24, hzS0, hzS1, hzS2, hzS3, hzP0, hzP1, hzP2, hzP3, hzQ5, hw10⟩ := stage2_peel_first10 hv
  obtain ⟨m16, hv16, l10_16, hzD01, hzD02, hzD03, hzD12, hzD13, hzD23, hw16⟩ := stage2_peel_dup6 hv10
  obtain ⟨m17, hm17, hv17, hl17, hw17⟩ := stage2_step hv16
    (nn7 (neg_nonneg.mpr hv16.q) hv16.t1 hv16.t2 hv16.t3 hv16.i01 hv16.i02 hv16.i03) hm.span0
    { q := q1b, t1 := m7_2, t2 := m7_3, t3 := m7_4, i01 := m7_5, i02 := m7_6, i03 := m7_7 }
  obtain ⟨m18, hm18, hv18, hl18, hw18⟩ := stage2_step hv17
    (nn7 (neg_nonneg.mpr hv17.q) hv17.t0 hv17.t2 hv17.t3 hv17.i01 hv17.i12 hv17.i13) hm.span1
    { q := q1b, t0 := m7_2, t2 := m7_3, t3 := m7_4, i01 := m7_5, i12 := m7_6, i13 := m7_7 }
  obtain ⟨m19, hm19, hv19, hl19, hw19⟩ := stage2_step hv18
    (nn7 (neg_nonneg.mpr hv18.q) hv18.t0 hv18.t1 hv18.t3 hv18.i02 hv18.i12 hv18.i23) hm.span2
    { q := q1b, t0 := m7_2, t1 := m7_3, t3 := m7_4, i02 := m7_5, i12 := m7_6, i23 := m7_7 }
  obtain ⟨m20, hm20, hv20, hl20, hw20⟩ := stage2_step hv19
    (nn7 (neg_nonneg.mpr hv19.q) hv19.t0 hv19.t1 hv19.t2 hv19.i03 hv19.i13 hv19.i23) hm.span3
    { q := q1b, t0 := m7_2, t1 := m7_3, t2 := m7_4, i03 := m7_5, i13 := m7_6, i23 := m7_7 }
  have l19 := hl20; have l18 := l19.trans hl19; have l17 := l18.trans hl18
  have l16 := l17.trans hl17; have l10 := l16.trans l10_16
  have hq20 : m20.q = 0 := by
    by_contra hne
    have hlt : m20.q < 0 := lt_of_le_of_ne hv20.q hne
    have hq2 : 0 ≤ -m20.q / 2 := half_neg_nonneg hv20.q
    have hq1 : 0 ≤ -m20.q := neg_nonneg.mpr hv20.q
    exact stage2_contradiction_of_all_zero hv20 hlt
      (mz2 hq2 (le_min (le_min hv20.t0 hv20.t1) (le_min hv20.t2 hv20.t3))
        (div2_le l10.q) (min_le_min (min_le_min l10.t0 l10.t1) (min_le_min l10.t2 l10.t3)) hzU24)
      (mz7 hq2 hv20.t1 hv20.t2 hv20.t3 hv20.p12 hv20.p13 hv20.p23
        (div2_le l10.q) l10.t1 l10.t2 l10.t3 l10.p12 l10.p13 l10.p23 hzS0)
      (mz7 hq2 hv20.t0 hv20.t2 hv20.t3 hv20.p02 hv20.p03 hv20.p23
        (div2_le l10.q) l10.t0 l10.t2 l10.t3 l10.p02 l10.p03 l10.p23 hzS1)
      (mz7 hq2 hv20.t0 hv20.t1 hv20.t3 hv20.p01 hv20.p03 hv20.p13
        (div2_le l10.q) l10.t0 l10.t1 l10.t3 l10.p01 l10.p03 l10.p13 hzS2)
      (mz7 hq2 hv20.t0 hv20.t1 hv20.t2 hv20.p01 hv20.p02 hv20.p12
        (div2_le l10.q) l10.t0 l10.t1 l10.t2 l10.p01 l10.p02 l10.p12 hzS3)
      (mz5 hq1 hv20.t0 hv20.p01 hv20.p02 hv20.p03 l10.q l10.t0 l10.p01 l10.p02 l10.p03 hzP0)
      (mz5 hq1 hv20.t1 hv20.p01 hv20.p12 hv20.p13 l10.q l10.t1 l10.p01 l10.p12 l10.p13 hzP1)
      (mz5 hq1 hv20.t2 hv20.p02 hv20.p12 hv20.p23 l10.q l10.t2 l10.p02 l10.p12 l10.p23 hzP2)
      (mz5 hq1 hv20.t3 hv20.p03 hv20.p13 hv20.p23 l10.q l10.t3 l10.p03 l10.p13 l10.p23 hzP3)
      (mz7 hq1 hv20.p01 hv20.p02 hv20.p03 hv20.p12 hv20.p13 hv20.p23
        l10.q l10.p01 l10.p02 l10.p03 l10.p12 l10.p13 l10.p23 hzQ5)
      (mz5 hq1 hv20.p23 hv20.t2 hv20.t3 hv20.i01 l16.q l16.p23 l16.t2 l16.t3 l16.i01 hzD01)
      (mz5 hq1 hv20.p13 hv20.t1 hv20.t3 hv20.i02 l16.q l16.p13 l16.t1 l16.t3 l16.i02 hzD02)
      (mz5 hq1 hv20.p12 hv20.t1 hv20.t2 hv20.i03 l16.q l16.p12 l16.t1 l16.t2 l16.i03 hzD03)
      (mz5 hq1 hv20.p03 hv20.t0 hv20.t3 hv20.i12 l16.q l16.p03 l16.t0 l16.t3 l16.i12 hzD12)
      (mz5 hq1 hv20.p02 hv20.t0 hv20.t2 hv20.i13 l16.q l16.p02 l16.t0 l16.t2 l16.i13 hzD13)
      (mz5 hq1 hv20.p01 hv20.t0 hv20.t1 hv20.i23 l16.q l16.p01 l16.t0 l16.t1 l16.i23 hzD23)
      (mz7 hq1 hv20.t1 hv20.t2 hv20.t3 hv20.i01 hv20.i02 hv20.i03
        l17.q l17.t1 l17.t2 l17.t3 l17.i01 l17.i02 l17.i03
        (by rw [hm17]; exact min_span_self m16.q m16.t1 m16.t2 m16.t3 m16.p01 m16.p02 m16.p03))
      (mz7 hq1 hv20.t0 hv20.t2 hv20.t3 hv20.i01 hv20.i12 hv20.i13
        l18.q l18.t0 l18.t2 l18.t3 l18.i01 l18.i12 l18.i13
        (by rw [hm18]; exact min_span_self m17.q m17.t0 m17.t2 m17.t3 m17.p01 m17.p12 m17.p13))
      (mz7 hq1 hv20.t0 hv20.t1 hv20.t3 hv20.i02 hv20.i12 hv20.i23
        l19.q l19.t0 l19.t1 l19.t3 l19.i02 l19.i12 l19.i23
        (by rw [hm19]; exact min_span_self m18.q m18.t0 m18.t1 m18.t3 m18.p02 m18.p12 m18.p23))
      (by rw [hm20]; exact min_span_self m19.q m19.t0 m19.t1 m19.t2 m19.p03 m19.p13 m19.p23)
  have hm20 : SubspaceRankCone 4 m20.toVec :=
    imeas_toVec_mem_of_nonneg m20 hv20.s0 hv20.s1 hv20.s2 hv20.s3
      hv20.p01 hv20.p02 hv20.p03 hv20.p12 hv20.p13 hv20.p23 hv20.t0 hv20.t1 hv20.t2 hv20.t3 hq20.ge
  exact hw10 (hw16 (hw17 (hw18 (hw19 (hw20 hm20)))))

private lemma stage1_finish_t_nonneg (x : IMeas4) (hx : x.IsIng4)
    (ht0 : 0 ≤ x.t0) (ht1 : 0 ≤ x.t1) (ht2 : 0 ≤ x.t2) (ht3 : 0 ≤ x.t3) :
    SubspaceRankCone 4 x.toVec := by
  rcases le_or_gt 0 x.q with hq | hq
  · exact imeas_toVec_mem_of_nonneg x hx.s0 hx.s1 hx.s2 hx.s3
      hx.p01 hx.p02 hx.p03 hx.p12 hx.p13 hx.p23 ht0 ht1 ht2 ht3 hq
  · exact stage2_peel_complete
      { s0 := hx.s0, s1 := hx.s1, s2 := hx.s2, s3 := hx.s3
        p01 := hx.p01, p02 := hx.p02, p03 := hx.p03, p12 := hx.p12, p13 := hx.p13, p23 := hx.p23
        t0 := ht0, t1 := ht1, t2 := ht2, t3 := ht3, q := hq.le
        i01 := hx.i01, i02 := hx.i02, i03 := hx.i03, i12 := hx.i12, i13 := hx.i13, i23 := hx.i23 }

private lemma max_zero_neg_add_le {a b c : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ c + a) (hb : 0 ≤ c + b) (hab : 0 ≤ a + b + c) :
    max 0 (-a) + max 0 (-b) ≤ c := by
  rcases le_total 0 (-a) with h0 | h0 <;> rcases le_total 0 (-b) with h1 | h1
  · rw [max_eq_right h0, max_eq_right h1]; linarith
  · rw [max_eq_right h0, max_eq_left h1]; linarith
  · rw [max_eq_left h0, max_eq_right h1]; linarith
  · rw [max_eq_left h0, max_eq_left h1, add_zero]; exact hc

private lemma b_sub {a c : ℝ} (h : c ≤ a) : 0 ≤ a - c := sub_nonneg.mpr h
private lemma b_sub2 {a c d : ℝ} (h : c + d ≤ a) : 0 ≤ a - c - d := by
  rw [sub_sub]; exact sub_nonneg.mpr h
private lemma b_add {a c : ℝ} (h : -a ≤ c) : 0 ≤ a + c := neg_le_iff_add_nonneg'.mp h
private lemma b_neg_le {a b : ℝ} (h : 0 ≤ a + b) : -b ≤ a :=
  neg_le_iff_add_nonneg.mpr (add_comm a b ▸ h)
private lemma b_smax {a b : ℝ} (ha : 0 ≤ a) (hab : 0 ≤ a + b) : 0 ≤ a - max 0 (-b) :=
  b_sub (max_le ha (b_neg_le hab))
private lemma b_sa {a b c : ℝ} (h : 0 ≤ a + b) : 0 ≤ (a - c) + (b + c) := by
  rwa [sub_add_add_cancel]
private lemma b_i1 {p t1 t2 q c : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c) + (t1 + c) + t2 + q := by
  have : (p - c) + (t1 + c) + t2 + q = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_i1' {p t1 t2 q c : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c) + t1 + (t2 + c) + q := by
  have : (p - c) + t1 + (t2 + c) + q = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_i2 {p t1 t2 q c1 c2 : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c1 - c2) + (t1 + c1) + (t2 + c2) + q := by
  have : (p - c1 - c2) + (t1 + c1) + (t2 + c2) + q = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_iu34 {p t1 t2 q c : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c) + (t1 + c) + (t2 + c) + (q - c) := by
  have : (p - c) + (t1 + c) + (t2 + c) + (q - c) = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_gu34 {p1 p2 t1 t2 c : ℝ} (h : 0 ≤ p1 + p2 + t1 + t2) :
    0 ≤ (p1 - c) + (p2 - c) + (t1 + c) + (t2 + c) := by
  have : (p1 - c) + (p2 - c) + (t1 + c) + (t2 + c) = p1 + p2 + t1 + t2 := by ring
  rwa [this]

private lemma stage1_finish_after_peel (y : IMeas4)
    (hs0 : 0 ≤ y.s0) (hs1 : 0 ≤ y.s1) (hs2 : 0 ≤ y.s2) (hs3 : 0 ≤ y.s3)
    (hp01 : 0 ≤ y.p01) (hp02 : 0 ≤ y.p02) (hp03 : 0 ≤ y.p03)
    (hp12 : 0 ≤ y.p12) (hp13 : 0 ≤ y.p13) (hp23 : 0 ≤ y.p23)
    (ht0 : 0 ≤ y.t0) (ht1 : 0 ≤ y.t1) (ht2 : 0 ≤ y.t2) (ht3 : 0 ≤ y.t3)
    (hi01 : 0 ≤ y.p01 + y.t2 + y.t3 + y.q) (hi02 : 0 ≤ y.p02 + y.t1 + y.t3 + y.q)
    (hi03 : 0 ≤ y.p03 + y.t1 + y.t2 + y.q) (hi12 : 0 ≤ y.p12 + y.t0 + y.t3 + y.q)
    (hi13 : 0 ≤ y.p13 + y.t0 + y.t2 + y.q) (hi23 : 0 ≤ y.p23 + y.t0 + y.t1 + y.q) :
    SubspaceRankCone 4 y.toVec := by
  rcases le_or_gt 0 y.q with hq | hq
  · exact imeas_toVec_mem_of_nonneg y hs0 hs1 hs2 hs3 hp01 hp02 hp03 hp12 hp13 hp23
      ht0 ht1 ht2 ht3 hq
  · exact stage2_peel_complete
      { s0 := hs0, s1 := hs1, s2 := hs2, s3 := hs3
        p01 := hp01, p02 := hp02, p03 := hp03, p12 := hp12, p13 := hp13, p23 := hp23
        t0 := ht0, t1 := ht1, t2 := ht2, t3 := ht3, q := hq.le
        i01 := hi01, i02 := hi02, i03 := hi03, i12 := hi12, i13 := hi13, i23 := hi23 }

private lemma stage1_peel_two_a (x : IMeas4) (hx : x.IsIng4)
    (hcase : (x.p01 = 0 ∧ 0 ≤ x.t2 ∧ 0 ≤ x.t3) ∨
      (x.p02 = 0 ∧ 0 ≤ x.t1 ∧ 0 ≤ x.t3) ∨
      (x.p03 = 0 ∧ 0 ≤ x.t1 ∧ 0 ≤ x.t2)) : SubspaceRankCone 4 x.toVec := by
  have hm := imRays_mem
  rcases hcase with ⟨hp, ht2, ht3⟩ | ⟨hp, ht1, ht3⟩ | ⟨hp, ht1, ht2⟩
  · let c0 := max 0 (-x.t0); let c1 := max 0 (-x.t1)
    have hc0 : 0 ≤ c0 := le_max_left _ _; have hc1 : 0 ≤ c1 := le_max_left _ _
    have hc01 : c0 + c1 ≤ x.p23 := max_zero_neg_add_le hx.p23 hx.a23_0 hx.a23_1
      (by have := hx.g01; rw [hp, zero_add] at this; linarith)
    refine peelStep_mem hc0 hm.u23_0 (peelStep_mem hc1 hm.u23_1 ?_)
    dsimp [peelStep, IMeas4Int.toR, iuU23_0, iuU23_1]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
    exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
      hx.p01 (b_smax hx.p02 hx.a02_1) (b_smax hx.p03 hx.a03_1)
      (b_smax hx.p12 hx.a12_0) (b_smax hx.p13 hx.a13_0) (b_sub2 hc01)
      (b_add (le_max_right _ _)) (b_add (le_max_right _ _)) ht2 ht3
      hx.i01 (b_i1 hx.i02) (b_i1 hx.i03) (b_i1 hx.i12) (b_i1 hx.i13) (b_i2 hx.i23)
  · let c0 := max 0 (-x.t0); let c2 := max 0 (-x.t2)
    have hc0 : 0 ≤ c0 := le_max_left _ _; have hc2 : 0 ≤ c2 := le_max_left _ _
    have hc02 : c0 + c2 ≤ x.p13 := max_zero_neg_add_le hx.p13 hx.a13_0 hx.a13_2
      (by have := hx.g02; rw [hp, zero_add] at this; linarith)
    refine peelStep_mem hc0 hm.u23_0 (peelStep_mem hc2 hm.u23_2 ?_)
    dsimp [peelStep, IMeas4Int.toR, iuU23_0, iuU23_2]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
    exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
      (b_smax hx.p01 hx.a01_2) hx.p02 (b_smax hx.p03 hx.a03_2)
      (b_smax hx.p12 hx.a12_0) (b_sub2 hc02) (b_smax hx.p23 hx.a23_0)
      (b_add (le_max_right _ _)) ht1 (b_add (le_max_right _ _)) ht3
      (b_i1 hx.i01) hx.i02 (b_i1' hx.i03) (b_i1 hx.i12) (b_i2 hx.i13) (b_i1 hx.i23)
  · let c0 := max 0 (-x.t0); let c3 := max 0 (-x.t3)
    have hc0 : 0 ≤ c0 := le_max_left _ _; have hc3 : 0 ≤ c3 := le_max_left _ _
    have hc03 : c0 + c3 ≤ x.p12 := max_zero_neg_add_le hx.p12 hx.a12_0 hx.a12_3
      (by have := hx.g03; rw [hp, zero_add] at this; linarith)
    refine peelStep_mem hc0 hm.u23_0 (peelStep_mem hc3 hm.u23_3 ?_)
    dsimp [peelStep, IMeas4Int.toR, iuU23_0, iuU23_3]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
    exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
      (b_smax hx.p01 hx.a01_3) (b_smax hx.p02 hx.a02_3)
      hx.p03 (b_sub2 hc03) (b_smax hx.p13 hx.a13_0) (b_smax hx.p23 hx.a23_0)
      (b_add (le_max_right _ _)) ht1 ht2 (b_add (le_max_right _ _))
      (b_i1' hx.i01) (b_i1' hx.i02) hx.i03 (b_i2 hx.i12) (b_i1 hx.i13) (b_i1 hx.i23)

private lemma stage1_peel_two_b (x : IMeas4) (hx : x.IsIng4)
    (hcase : (x.p12 = 0 ∧ 0 ≤ x.t0 ∧ 0 ≤ x.t3) ∨
      (x.p13 = 0 ∧ 0 ≤ x.t0 ∧ 0 ≤ x.t2) ∨
      (x.p23 = 0 ∧ 0 ≤ x.t0 ∧ 0 ≤ x.t1)) : SubspaceRankCone 4 x.toVec := by
  have hm := imRays_mem
  rcases hcase with ⟨hp, ht0, ht3⟩ | ⟨hp, ht0, ht2⟩ | ⟨hp, ht0, ht1⟩
  · let c1 := max 0 (-x.t1); let c2 := max 0 (-x.t2)
    have hc1 : 0 ≤ c1 := le_max_left _ _; have hc2 : 0 ≤ c2 := le_max_left _ _
    have hc12 : c1 + c2 ≤ x.p03 := max_zero_neg_add_le hx.p03 hx.a03_1 hx.a03_2
      (by have := hx.g03b; rw [hp, add_zero] at this; linarith)
    refine peelStep_mem hc1 hm.u23_1 (peelStep_mem hc2 hm.u23_2 ?_)
    dsimp [peelStep, IMeas4Int.toR, iuU23_1, iuU23_2]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
    exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
      (b_smax hx.p01 hx.a01_2) (b_smax hx.p02 hx.a02_1)
      (b_sub2 hc12) hx.p12 (b_smax hx.p13 hx.a13_2) (b_smax hx.p23 hx.a23_1)
      ht0 (b_add (le_max_right _ _)) (b_add (le_max_right _ _)) ht3
      (b_i1 hx.i01) (b_i1 hx.i02) (b_i2 hx.i03) hx.i12 (b_i1' hx.i13) (b_i1' hx.i23)
  · let c1 := max 0 (-x.t1); let c3 := max 0 (-x.t3)
    have hc1 : 0 ≤ c1 := le_max_left _ _; have hc3 : 0 ≤ c3 := le_max_left _ _
    have hc13 : c1 + c3 ≤ x.p02 := max_zero_neg_add_le hx.p02 hx.a02_1 hx.a02_3
      (by have := hx.g02b; rw [hp, add_zero] at this; linarith)
    refine peelStep_mem hc1 hm.u23_1 (peelStep_mem hc3 hm.u23_3 ?_)
    dsimp [peelStep, IMeas4Int.toR, iuU23_1, iuU23_3]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
    exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
      (b_smax hx.p01 hx.a01_3) (b_sub2 hc13) (b_smax hx.p03 hx.a03_1)
      (b_smax hx.p12 hx.a12_3) hx.p13 (b_smax hx.p23 hx.a23_1)
      ht0 (b_add (le_max_right _ _)) ht2 (b_add (le_max_right _ _))
      (b_i1' hx.i01) (b_i2 hx.i02) (b_i1 hx.i03) (b_i1' hx.i12) hx.i13 (b_i1' hx.i23)
  · let c2 := max 0 (-x.t2); let c3 := max 0 (-x.t3)
    have hc2 : 0 ≤ c2 := le_max_left _ _; have hc3 : 0 ≤ c3 := le_max_left _ _
    have hc23 : c2 + c3 ≤ x.p01 := max_zero_neg_add_le hx.p01 hx.a01_2 hx.a01_3
      (by have := hx.g01b; rw [hp, add_zero] at this; linarith)
    refine peelStep_mem hc2 hm.u23_2 (peelStep_mem hc3 hm.u23_3 ?_)
    dsimp [peelStep, IMeas4Int.toR, iuU23_2, iuU23_3]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
    exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3 (b_sub2 hc23)
      (b_smax hx.p02 hx.a02_3) (b_smax hx.p03 hx.a03_2)
      (b_smax hx.p12 hx.a12_3) (b_smax hx.p13 hx.a13_2) hx.p23
      ht0 ht1 (b_add (le_max_right _ _)) (b_add (le_max_right _ _))
      (b_i2 hx.i01) (b_i1' hx.i02) (b_i1' hx.i03) (b_i1' hx.i12) (b_i1' hx.i13) hx.i23

private lemma stage1_to_stage2 {m : IMeas4} (hi : m.IsIng4) :
    SubspaceRankCone 4 m.toVec := by
  have hm := imRays_mem
  let minT := min (min m.t0 m.t1) (min m.t2 m.t3)
  let minP := min (min m.p01 (min m.p02 m.p03)) (min m.p12 (min m.p13 m.p23))
  let cU := min (max 0 (-minT)) minP
  let m1 := peelStep m iuU34.toR cU
  have hcU_nn : 0 ≤ cU :=
    le_min (le_max_left _ _) (le_min (le_min hi.p01 (le_min hi.p02 hi.p03)) (le_min hi.p12 (le_min hi.p13 hi.p23)))
  have hcU_leP : cU ≤ minP := min_le_right _ _
  have hcU_L := le_trans hcU_leP (min_le_left _ _)
  have hcU_R := le_trans hcU_leP (min_le_right _ _)
  have h01 : cU ≤ m.p01 := le_trans hcU_L (min_le_left _ _)
  have h02 : cU ≤ m.p02 := le_trans hcU_L (le_trans (min_le_right _ _) (min_le_left _ _))
  have h03 : cU ≤ m.p03 := le_trans hcU_L (le_trans (min_le_right _ _) (min_le_right _ _))
  have h12 : cU ≤ m.p12 := le_trans hcU_R (min_le_left _ _)
  have h13 : cU ≤ m.p13 := le_trans hcU_R (le_trans (min_le_right _ _) (min_le_left _ _))
  have h23 : cU ≤ m.p23 := le_trans hcU_R (le_trans (min_le_right _ _) (min_le_right _ _))
  have hi1 : m1.IsIng4 := by
    dsimp [m1, peelStep, IMeas4Int.toR, iuU34]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
    exact
      { s0 := hi.s0, s1 := hi.s1, s2 := hi.s2, s3 := hi.s3
        p01 := b_sub h01, p02 := b_sub h02, p03 := b_sub h03,
        p12 := b_sub h12, p13 := b_sub h13, p23 := b_sub h23,
        a01_2 := b_sa hi.a01_2, a01_3 := b_sa hi.a01_3, a02_1 := b_sa hi.a02_1, a02_3 := b_sa hi.a02_3,
        a03_1 := b_sa hi.a03_1, a03_2 := b_sa hi.a03_2, a12_0 := b_sa hi.a12_0, a12_3 := b_sa hi.a12_3,
        a13_0 := b_sa hi.a13_0, a13_2 := b_sa hi.a13_2, a23_0 := b_sa hi.a23_0, a23_1 := b_sa hi.a23_1,
        i01 := b_iu34 hi.i01, i02 := b_iu34 hi.i02, i03 := b_iu34 hi.i03,
        i12 := b_iu34 hi.i12, i13 := b_iu34 hi.i13, i23 := b_iu34 hi.i23,
        g01 := b_gu34 hi.g01, g01b := b_gu34 hi.g01b, g02 := b_gu34 hi.g02,
        g02b := b_gu34 hi.g02b, g03 := b_gu34 hi.g03, g03b := b_gu34 hi.g03b }
  have hzero_pair_or_all_t :
      (0 ≤ m1.t0 ∧ 0 ≤ m1.t1 ∧ 0 ≤ m1.t2 ∧ 0 ≤ m1.t3) ∨
      m1.p01 = 0 ∨ m1.p02 = 0 ∨ m1.p03 = 0 ∨ m1.p12 = 0 ∨ m1.p13 = 0 ∨ m1.p23 = 0 := by
    rcases le_total (max 0 (-minT)) minP with hle | hge
    · left
      have hc : cU = max 0 (-minT) := min_eq_left hle
      have hge0 : -minT ≤ cU := hc ▸ le_max_right _ _
      have ht0 : -m.t0 ≤ cU := le_trans (neg_le_neg (le_trans (min_le_left _ _) (min_le_left _ _))) hge0
      have ht1 : -m.t1 ≤ cU := le_trans (neg_le_neg (le_trans (min_le_left _ _) (min_le_right _ _))) hge0
      have ht2 : -m.t2 ≤ cU := le_trans (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _))) hge0
      have ht3 : -m.t3 ≤ cU := le_trans (neg_le_neg (le_trans (min_le_right _ _) (min_le_right _ _))) hge0
      dsimp [m1, peelStep, IMeas4Int.toR, iuU34]
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add]
      exact ⟨b_add ht0, b_add ht1, b_add ht2, b_add ht3⟩
    · right
      have hc : cU = minP := min_eq_right hge
      have hsub : min (min m1.p01 (min m1.p02 m1.p03)) (min m1.p12 (min m1.p13 m1.p23)) = 0 := by
        dsimp [m1, peelStep, IMeas4Int.toR, iuU34]; simp only [Int.cast_one, mul_one, hc, min_sub_const]
        exact sub_self minP
      rcases stage2_mzero hsub with h | h <;> rcases stage2_mzero h with h | h
      · exact Or.inl h
      · rcases stage2_mzero h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases stage2_mzero h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  refine peelStep_mem hcU_nn hm.u34 ?_
  have zadd : ∀ {p t : ℝ}, p = 0 → 0 ≤ p + t → 0 ≤ t := fun hp h => by rwa [hp, zero_add] at h
  rcases hzero_pair_or_all_t with ⟨ht0, ht1, ht2, ht3⟩ | h | h | h | h | h | h
  · exact stage1_finish_t_nonneg m1 hi1 ht0 ht1 ht2 ht3
  · exact stage1_peel_two_a m1 hi1 (Or.inl ⟨h, zadd h hi1.a01_2, zadd h hi1.a01_3⟩)
  · exact stage1_peel_two_a m1 hi1 (Or.inr (Or.inl ⟨h, zadd h hi1.a02_1, zadd h hi1.a02_3⟩))
  · exact stage1_peel_two_a m1 hi1 (Or.inr (Or.inr ⟨h, zadd h hi1.a03_1, zadd h hi1.a03_2⟩))
  · exact stage1_peel_two_b m1 hi1 (Or.inl ⟨h, zadd h hi1.a12_0, zadd h hi1.a12_3⟩)
  · exact stage1_peel_two_b m1 hi1 (Or.inr (Or.inl ⟨h, zadd h hi1.a13_0, zadd h hi1.a13_2⟩))
  · exact stage1_peel_two_b m1 hi1 (Or.inr (Or.inr ⟨h, zadd h hi1.a23_0, zadd h hi1.a23_1⟩))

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

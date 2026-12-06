/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GroupEntropySubspaceCore

/-!
# Kinser Five-Subspace Obstruction, Kaced–Romashchenko, `HRSV '00`, & Entropic Cone Hierarchy

Building directly on `PNP.GroupEntropySubspaceCore`, this module completes the strict entropic and
representability cone hierarchy for `n ≥ 4`:

1. **Kinser (`'11`) Five-Subspace Inequality `K_5` & `T_5` Separation (`Section 1`):**
   - Proves Kinser's five-subspace inequality `kinser5_ineq_divisionRing` over **every** division
     ring `F` and lifts it to `SubspaceRankCone n` (`L_n`).
   - Exhibits Kinser's integer polymatroid `T_5` (`kinserT5Vec`) obeying all `3,125` pairwise-disjoint
     `4`-subset Ingleton inequalities (choice-free in `kinser_t5_separates_ingleton_decide`) while
     violating `K_5` by `-1`, strictly separating `L_5` from `4`-subset Ingleton cones.
2. **Kaced–Romashchenko (`'13`), `HRSV '00` Type-Class Equivalence, & Master Hierarchy (`Section 2`):**
   - Proves `EntropicRegion n ⊊ AlmostEntropicCone n` (`n ≥ 3`) via a `3`-variable uniformity lemma
     (`entropic_xor3_log_nat`, `half_xor3_separates_entropic_from_almostEntropic`).
   - Proves Kaced–Romashchenko's essentially conditional Ingleton inequality on `AlmostEntropicCone 4`
     and its non-relaxability by any finite linear combination on `EntropicRegion 4`
     (`kaced_romashchenko_conditional_ingleton`).
   - Proves the `HRSV '00` type-class cardinality sandwich
     `(N + 1)^{-|Ω|} 2^{N H(P)} ≤ |T_P^N| ≤ 2^{N H(P)}` and linear-inequality equivalence
     (`hrsv_typeClass_entropy_sandwich`, `hrsv_linear_ineq_iff`).
   - Synthesizes the full strict cone hierarchy `L_n^{lin} ⊊ Υ_n ⊆ Γ^*_n ⊊ closure(Γ^*_n) ⊊ Γ_n`
     and `L_n ⊊ closure(Γ^*_n)` for all `n ≥ 4` (`strict_entropic_cone_hierarchy`).

## References & Prior Art

- Ryan Kinser (`Kinser '11`), *"New inequalities for subspace arrangements"*, *J. Combin. Theory
  Ser. A* 118(1):152–161 (`doi:10.1016/j.jcta.2009.10.014`).
- Tarik Kaced and Andrei Romashchenko (`Kaced–Romashchenko '13`), *"Conditional information
  inequalities for entropic and almost entropic points"*, *IEEE Trans. Inf. Theory*
  59(11):7149–7167 (`doi:10.1109/TIT.2013.2274614`).
- Daniel Hammer, Andrei Romashchenko, Alexander Shen, and Nikolai Vereshchagin (`HRSV '00`),
  *"Inequalities for Shannon entropy and Kolmogorov complexity"*, *J. Comput. Syst. Sci.*
  60(2):442–464 (`doi:10.1006/jcss.1999.1677`).
- Terence H. Chan and Raymond W. Yeung (`Chan–Yeung '02`), *IEEE Trans. Inf. Theory* 48(7):1992–1995
  (`doi:10.1109/TIT.2002.1013138`).
- Zhen Zhang and Raymond W. Yeung (`Zhang–Yeung '98`), *IEEE Trans. Inf. Theory* 44(4):1440–1452
  (`doi:10.1109/18.681320`); František Matúš (`Matúš '07`), *ISIT 2007*
  (`doi:10.1109/ISIT.2007.4557201`).
- Prior Lean 4 information-theory and secret-sharing formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`Shearer.lean`, `Fano.lean`,
  `SecretSharing/*`) and `https://github.com/google-deepmind/formal-papers` (`ZhangYeung.lean`,
  `AlmostEntropic.lean`, commit `91adefe6`); non-duplicated contributions here include Kinser's
  `5`-subspace inequality `K_5` with `T_5` separation, Kaced–Romashchenko conditional Ingleton and
  non-relaxability, `HRSV '00` type-class Kolmogorov equivalence, and the strict `5`-cone hierarchy.
-/

set_option autoImplicit false

namespace PNP.GroupEntropyAndSubspaceRankHierarchyCore

open scoped BigOperators
open PNP.HypergraphEntropy
open PNP.AHKChowRingAndBrandenIngletonCore
open PNP.CopyLemmaAndZhangYeungCore
open PNP.GroupEntropySubspaceCore

/-! ## Section 4: Kinser (`'11`) Five-Subspace Inequality `K_5` & `T_5` Separation -/

section KinserFiveSubspace

/-- **Kinser's (`'11`) Five-Subspace Rank Inequality Expression (`kinser5Expr`):**
`h(A ∪ B ∪ C) + h(A ∪ D) + h(B ∪ C ∪ D) + h(B ∪ E) + h(A ∪ C ∪ E)`
`- (h(A) + h(B) + h(C ∪ D ∪ E) + h(A ∪ B ∪ C ∪ D) + h(A ∪ B ∪ C ∪ E))`.
Nonnegative on every subspace arrangement over any division ring (`kinser5_ineq_divisionRing`). -/
def kinser5Expr {n : Nat} (h : EntropyVec n) (A B C D E : Finset (Fin n)) : ℝ :=
  h (A ∪ B ∪ C) + h (A ∪ D) + h (B ∪ C ∪ D) + h (B ∪ E) + h (A ∪ C ∪ E) -
    (h A + h B + h (C ∪ D ∪ E) + h (A ∪ B ∪ C ∪ D) + h (A ∪ B ∪ C ∪ E))

/-- **Kinser's Five-Subspace Inequality Over Every Division Ring (`kinser5_ineq_divisionRing`):**
For any finite-dimensional vector space `V` over any division ring `F` and any five subspaces
`V_A, V_B, V_C, V_D, V_E ≤ V`:
`dim(V_A) + dim(V_B) + dim(V_C ⊔ V_D ⊔ V_E) + dim(V_A ⊔ V_B ⊔ V_C ⊔ V_D) + dim(V_A ⊔ V_B ⊔ V_C ⊔ V_E)`
`≤ dim(V_A ⊔ V_B ⊔ V_C) + dim(V_A ⊔ V_D) + dim(V_B ⊔ V_C ⊔ V_D) + dim(V_B ⊔ V_E) + dim(V_A ⊔ V_C ⊔ V_E)`
(Kinser `'11`, `doi:10.1016/j.jcta.2009.10.014`). -/
theorem kinser5_ineq_divisionRing {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (VA VB VC VD VE : Submodule F V) :
    Module.finrank F ↥VA + Module.finrank F ↥VB + Module.finrank F ↥(VC ⊔ VD ⊔ VE) +
      Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VD) + Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VE) ≤
    Module.finrank F ↥(VA ⊔ VB ⊔ VC) + Module.finrank F ↥(VA ⊔ VD) +
      Module.finrank F ↥(VB ⊔ VC ⊔ VD) + Module.finrank F ↥(VB ⊔ VE) +
      Module.finrank F ↥(VA ⊔ VC ⊔ VE) := by
  let X₁ : Submodule F V := (VA ⊔ VD) ⊓ (VB ⊔ VC ⊔ VD)
  let X₂ : Submodule F V := (VB ⊔ VE) ⊓ (VA ⊔ VC ⊔ VE)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (VA ⊔ VD) (VB ⊔ VC ⊔ VD)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (VB ⊔ VE) (VA ⊔ VC ⊔ VE)
  have hs1 : (VA ⊔ VD) ⊔ (VB ⊔ VC ⊔ VD) = VA ⊔ VB ⊔ VC ⊔ VD := by ac_nf
  have hs2 : (VB ⊔ VE) ⊔ (VA ⊔ VC ⊔ VE) = VA ⊔ VB ⊔ VC ⊔ VE := by ac_nf
  rw [hs1] at h1; rw [hs2] at h2
  -- Linear map `φ : X₁ × X₂ × VC → V`, `(x₁, x₂, c) ↦ x₁ + x₂ + c`.
  let φ : (↥X₁ × ↥X₂ × ↥VC) →ₗ[F] V :=
    { toFun := fun t => t.1.1 + t.2.1.1 + t.2.2.1
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun r a => by simp [smul_add] }
  have hrange : VC ⊔ VD ⊔ VE ≤ LinearMap.range φ := by
    refine sup_le (sup_le ?_ ?_) ?_
    · intro c hc; exact ⟨(0, 0, ⟨c, hc⟩), by simp [φ]⟩
    · intro d hd
      have hd1 : d ∈ X₁ := ⟨Submodule.mem_sup_right hd, Submodule.mem_sup_right hd⟩
      exact ⟨(⟨d, hd1⟩, 0, 0), by simp [φ]⟩
    · intro e he
      have he2 : e ∈ X₂ := ⟨Submodule.mem_sup_right he, Submodule.mem_sup_right he⟩
      exact ⟨(0, ⟨e, he2⟩, 0), by simp [φ]⟩
  have hrk_range : Module.finrank F ↥(VC ⊔ VD ⊔ VE) ≤ Module.finrank F ↥(LinearMap.range φ) :=
    Submodule.finrank_mono hrange
  let ψ : (↥VA × ↥VB × ↥VC) →ₗ[F] V :=
    { toFun := fun t => t.1.1 + t.2.1.1 + t.2.2.1
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun r a => by simp [smul_add] }
  have hψ_range : LinearMap.range ψ = VA ⊔ VB ⊔ VC := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, rfl⟩
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left ha))
        (Submodule.mem_sup_left (Submodule.mem_sup_right hb)))
        (Submodule.mem_sup_right hc)
    · refine sup_le (sup_le ?_ ?_) ?_
      · intro a ha; exact ⟨(⟨a, ha⟩, 0, 0), by simp [ψ]⟩
      · intro b hb; exact ⟨(0, ⟨b, hb⟩, 0), by simp [ψ]⟩
      · intro c hc; exact ⟨(0, 0, ⟨c, hc⟩), by simp [ψ]⟩
  let ι : ↥(LinearMap.ker ψ) →ₗ[F] ↥(LinearMap.ker φ) :=
    { toFun := fun ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hzero⟩ =>
        have habc : a + b + c = 0 := hzero
        have ha1 : a ∈ X₁ := by
          refine ⟨Submodule.mem_sup_left ha, ?_⟩
          have ha_eq : a = -(b + c) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact habc)
          rw [ha_eq]
          exact Submodule.neg_mem _ (Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_left hb))
            (Submodule.mem_sup_left (Submodule.mem_sup_right hc)))
        have hb2 : b ∈ X₂ := by
          refine ⟨Submodule.mem_sup_left hb, ?_⟩
          have hb_eq : b = -(a + c) := by
            have : b + (a + c) = 0 := by rw [← habc]; abel
            exact eq_neg_of_add_eq_zero_left this
          rw [hb_eq]
          exact Submodule.neg_mem _ (Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_left ha))
            (Submodule.mem_sup_left (Submodule.mem_sup_right hc)))
        ⟨(⟨a, ha1⟩, ⟨b, hb2⟩, ⟨c, hc⟩), habc⟩
      map_add' := fun x y => by ext <;> rfl
      map_smul' := fun r x => by ext <;> rfl }
  have hι_inj : Function.Injective ι := by
    intro ⟨⟨⟨a₁, _⟩, ⟨b₁, _⟩, ⟨c₁, _⟩⟩, _⟩ ⟨⟨⟨a₂, _⟩, ⟨b₂, _⟩, ⟨c₂, _⟩⟩, _⟩ heq
    have h1 : a₁ = a₂ := congrArg (fun t => t.1.1.1) heq
    have h2 : b₁ = b₂ := congrArg (fun t => t.1.2.1.1) heq
    have h3 : c₁ = c₂ := congrArg (fun t => t.1.2.2.1) heq
    subst h1; subst h2; subst h3; rfl
  have hker_le : Module.finrank F ↥(LinearMap.ker ψ) ≤ Module.finrank F ↥(LinearMap.ker φ) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hψ_range] at hrn_ψ
  have hdom_φ : Module.finrank F (↥X₁ × ↥X₂ × ↥VC) =
      Module.finrank F ↥X₁ + Module.finrank F ↥X₂ + Module.finrank F ↥VC := by
    rw [Module.finrank_prod, Module.finrank_prod]; omega
  have hdom_ψ : Module.finrank F (↥VA × ↥VB × ↥VC) =
      Module.finrank F ↥VA + Module.finrank F ↥VB + Module.finrank F ↥VC := by
    rw [Module.finrank_prod, Module.finrank_prod]; omega
  rw [hdom_φ] at hrn_φ; rw [hdom_ψ] at hrn_ψ
  change Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VD) + Module.finrank F ↥X₁ =
    Module.finrank F ↥(VA ⊔ VD) + Module.finrank F ↥(VB ⊔ VC ⊔ VD) at h1
  change Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VE) + Module.finrank F ↥X₂ =
    Module.finrank F ↥(VB ⊔ VE) + Module.finrank F ↥(VA ⊔ VC ⊔ VE) at h2
  omega

/-- Every `subspaceRankVec` over any division ring obeys `0 ≤ kinser5Expr`. -/
theorem kinser5_ineq_subspaceRankVec {n : Nat} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V)
    (A B C D E : Finset (Fin n)) :
    0 ≤ kinser5Expr (subspaceRankVec W) A B C D E := by
  let VA : Submodule F V := ⨆ i ∈ A, W i
  let VB : Submodule F V := ⨆ i ∈ B, W i
  let VC : Submodule F V := ⨆ i ∈ C, W i
  let VD : Submodule F V := ⨆ i ∈ D, W i
  let VE : Submodule F V := ⨆ i ∈ E, W i
  have hk := kinser5_ineq_divisionRing VA VB VC VD VE
  have hkR :
      (Module.finrank F ↥VA : ℝ) + (Module.finrank F ↥VB : ℝ) +
        (Module.finrank F ↥(VC ⊔ VD ⊔ VE) : ℝ) + (Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VD) : ℝ) +
        (Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VE) : ℝ) ≤
      (Module.finrank F ↥(VA ⊔ VB ⊔ VC) : ℝ) + (Module.finrank F ↥(VA ⊔ VD) : ℝ) +
        (Module.finrank F ↥(VB ⊔ VC ⊔ VD) : ℝ) + (Module.finrank F ↥(VB ⊔ VE) : ℝ) +
        (Module.finrank F ↥(VA ⊔ VC ⊔ VE) : ℝ) := by exact_mod_cast hk
  unfold kinser5Expr subspaceRankVec
  have hABC : (⨆ i ∈ A ∪ B ∪ C, W i) = VA ⊔ VB ⊔ VC := by
    rw [iSup_union_submod W, iSup_union_submod W]
  have hAD : (⨆ i ∈ A ∪ D, W i) = VA ⊔ VD := iSup_union_submod W A D
  have hBCD : (⨆ i ∈ B ∪ C ∪ D, W i) = VB ⊔ VC ⊔ VD := by
    rw [iSup_union_submod W, iSup_union_submod W]
  have hBE : (⨆ i ∈ B ∪ E, W i) = VB ⊔ VE := iSup_union_submod W B E
  have hACE : (⨆ i ∈ A ∪ C ∪ E, W i) = VA ⊔ VC ⊔ VE := by
    rw [iSup_union_submod W, iSup_union_submod W]
  have hCDE : (⨆ i ∈ C ∪ D ∪ E, W i) = VC ⊔ VD ⊔ VE := by
    rw [iSup_union_submod W, iSup_union_submod W]
  have hABCD : (⨆ i ∈ A ∪ B ∪ C ∪ D, W i) = VA ⊔ VB ⊔ VC ⊔ VD := by
    rw [iSup_union_submod W, iSup_union_submod W, iSup_union_submod W]
  have hABCE : (⨆ i ∈ A ∪ B ∪ C ∪ E, W i) = VA ⊔ VB ⊔ VC ⊔ VE := by
    rw [iSup_union_submod W, iSup_union_submod W, iSup_union_submod W]
  rw [hABC, hAD, hBCD, hBE, hACE, hCDE, hABCD, hABCE]
  change 0 ≤ (Module.finrank F ↥(VA ⊔ VB ⊔ VC) : ℝ) + (Module.finrank F ↥(VA ⊔ VD) : ℝ) +
    (Module.finrank F ↥(VB ⊔ VC ⊔ VD) : ℝ) + (Module.finrank F ↥(VB ⊔ VE) : ℝ) +
    (Module.finrank F ↥(VA ⊔ VC ⊔ VE) : ℝ) -
    ((Module.finrank F ↥VA : ℝ) + (Module.finrank F ↥VB : ℝ) +
      (Module.finrank F ↥(VC ⊔ VD ⊔ VE) : ℝ) + (Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VD) : ℝ) +
      (Module.finrank F ↥(VA ⊔ VB ⊔ VC ⊔ VE) : ℝ))
  linarith

/-- Every vector in `SubspaceRankCone n` (`L_n`) obeys Kinser's five-subspace inequality
`0 ≤ kinser5Expr h A B C D E`. -/
theorem kinser5_ineq_subspaceRankCone {n : Nat} {h : EntropyVec n} (hh : SubspaceRankCone n h)
    (A B C D E : Finset (Fin n)) :
    0 ≤ kinser5Expr h A B C D E := by
  induction hh with
  | zero => unfold kinser5Expr; norm_num
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      exact kinser5_ineq_subspaceRankVec W A B C D E
  | @smul c' h' hc _ ih =>
      have hsc : kinser5Expr (fun S => c' * h' S) A B C D E = c' * kinser5Expr h' A B C D E := by
        unfold kinser5Expr; ring
      rw [hsc]; exact mul_nonneg hc ih
  | @add h₁ h₂ _ _ ih₁ ih₂ =>
      have had : kinser5Expr (fun S => h₁ S + h₂ S) A B C D E =
          kinser5Expr h₁ A B C D E + kinser5Expr h₂ A B C D E := by
        unfold kinser5Expr; ring
      rw [had]; linarith

/-- Purely computable bitmask evaluation (`0..31`) of Kinser's (`'11`) `5`-variable integer
polymatroid `T_5`. -/
def kinserT5Mask (m : Nat) : Nat :=
  let b0 := if m % 2 == 1 then 1 else 0
  let b1 := if (m / 2) % 2 == 1 then 1 else 0
  let b2 := if (m / 4) % 2 == 1 then 1 else 0
  let b3 := if (m / 8) % 2 == 1 then 1 else 0
  let b4 := if (m / 16) % 2 == 1 then 1 else 0
  let c := b0 + b1 + b2 + b3 + b4
  if c == 0 then 0
  else if c == 1 then if m == 4 then 1 else 2
  else if c == 2 then if b2 == 1 || m == 9 || m == 18 then 3 else 4
  else if c == 3 then if b2 == 1 && m != 28 then 4 else 5
  else 5

private def maskUnion (a b : Nat) : Nat :=
  (if a % 2 == 1 || b % 2 == 1 then 1 else 0) +
  (if (a / 2) % 2 == 1 || (b / 2) % 2 == 1 then 2 else 0) +
  (if (a / 4) % 2 == 1 || (b / 4) % 2 == 1 then 4 else 0) +
  (if (a / 8) % 2 == 1 || (b / 8) % 2 == 1 then 8 else 0) +
  (if (a / 16) % 2 == 1 || (b / 16) % 2 == 1 then 16 else 0)

private def maskInter (a b : Nat) : Nat :=
  (if a % 2 == 1 && b % 2 == 1 then 1 else 0) +
  (if (a / 2) % 2 == 1 && (b / 2) % 2 == 1 then 2 else 0) +
  (if (a / 4) % 2 == 1 && (b / 4) % 2 == 1 then 4 else 0) +
  (if (a / 8) % 2 == 1 && (b / 8) % 2 == 1 then 8 else 0) +
  (if (a / 16) % 2 == 1 && (b / 16) % 2 == 1 then 16 else 0)

private def kinserT5BoxInt (a b c d : Nat) : Int :=
  (kinserT5Mask (maskUnion a c) : Int) + (kinserT5Mask (maskUnion a d) : Int) +
  (kinserT5Mask (maskUnion b c) : Int) + (kinserT5Mask (maskUnion b d) : Int) +
  (kinserT5Mask (maskUnion c d) : Int) -
  ((kinserT5Mask (maskUnion (maskUnion a c) d) : Int) +
   (kinserT5Mask (maskUnion (maskUnion b c) d) : Int) +
   (kinserT5Mask (maskUnion a b) : Int) +
   (kinserT5Mask c : Int) + (kinserT5Mask d : Int))

private def kinserT5IngSlice (d0 : Nat) : Bool :=
  let ds : List Nat := [0, 1, 2, 3, 4]
  ds.all fun d1 => ds.all fun d2 => ds.all fun d3 => ds.all fun d4 =>
    let mk (k : Nat) : Nat :=
      (if d0 == k then 1 else 0) + (if d1 == k then 2 else 0) + (if d2 == k then 4 else 0) +
      (if d3 == k then 8 else 0) + (if d4 == k then 16 else 0)
    decide (0 ≤ kinserT5BoxInt (mk 1) (mk 2) (mk 3) (mk 4))

private def kinserT5AllDisjointIngCheck : Bool :=
  ([0, 1, 2, 3, 4] : List Nat).all kinserT5IngSlice

private lemma kinserT5IngSlice_0 : kinserT5IngSlice 0 = true := by decide
private lemma kinserT5IngSlice_1 : kinserT5IngSlice 1 = true := by decide
private lemma kinserT5IngSlice_2 : kinserT5IngSlice 2 = true := by decide
private lemma kinserT5IngSlice_3 : kinserT5IngSlice 3 = true := by decide
private lemma kinserT5IngSlice_4 : kinserT5IngSlice 4 = true := by decide

private def kinserT5PmCheck : Bool :=
  (List.range 32).all fun s => (List.range 32).all fun t =>
    let u := maskUnion s t
    let i := maskInter s t
    decide (kinserT5Mask i ≤ kinserT5Mask s ∧
      kinserT5Mask u + kinserT5Mask i ≤ kinserT5Mask s + kinserT5Mask t)

private lemma kinserT5PmCheck_eq : kinserT5PmCheck = true := by decide

/-- **Choice-Free `decide` Witness #3 (`kinser_t5_separates_ingleton_decide`):**
Purely computable kernel verification certifying that Kinser's `T_5` satisfies all polymatroid
axioms (`32 × 32` pairs) and **all `3,125` pairwise-disjoint `4`-subset Ingleton inequalities**
(including all `30` four-variable and `60` merged-pair instances), while violating `Kinser_5` by
exact integer `-1 < 0`. -/
theorem kinser_t5_separates_ingleton_decide :
    kinserT5Mask 0 = 0 ∧
    kinserT5PmCheck = true ∧
    kinserT5AllDisjointIngCheck = true ∧
    ((kinserT5Mask 7 : Int) + (kinserT5Mask 9 : Int) + (kinserT5Mask 14 : Int) +
      (kinserT5Mask 18 : Int) + (kinserT5Mask 21 : Int) -
      ((kinserT5Mask 1 : Int) + (kinserT5Mask 2 : Int) + (kinserT5Mask 28 : Int) +
       (kinserT5Mask 15 : Int) + (kinserT5Mask 23 : Int)) = -1) :=
  ⟨by decide, kinserT5PmCheck_eq,
    by unfold kinserT5AllDisjointIngCheck
       simp [kinserT5IngSlice_0, kinserT5IngSlice_1, kinserT5IngSlice_2,
         kinserT5IngSlice_3, kinserT5IngSlice_4],
    by decide⟩

/-- Mask encoding of a subset `S : Finset (Fin 5)` in `0..31`. -/
def fin5Mask (S : Finset (Fin 5)) : Nat :=
  (if (0 : Fin 5) ∈ S then 1 else 0) + (if (1 : Fin 5) ∈ S then 2 else 0) +
  (if (2 : Fin 5) ∈ S then 4 else 0) + (if (3 : Fin 5) ∈ S then 8 else 0) +
  (if (4 : Fin 5) ∈ S then 16 else 0)

/-- Kinser's (`'11`) `5`-variable polymatroid `T_5 : EntropyVec 5`. -/
def kinserT5Vec : EntropyVec 5 :=
  fun S => (kinserT5Mask (fin5Mask S) : ℝ)

private lemma fin5Mask_lt (S : Finset (Fin 5)) : fin5Mask S < 32 := by
  unfold fin5Mask; split_ifs <;> omega

private lemma fin5Mask_bits (S : Finset (Fin 5)) :
    (fin5Mask S % 2 == 1) = decide ((0 : Fin 5) ∈ S) ∧
    ((fin5Mask S / 2) % 2 == 1) = decide ((1 : Fin 5) ∈ S) ∧
    ((fin5Mask S / 4) % 2 == 1) = decide ((2 : Fin 5) ∈ S) ∧
    ((fin5Mask S / 8) % 2 == 1) = decide ((3 : Fin 5) ∈ S) ∧
    ((fin5Mask S / 16) % 2 == 1) = decide ((4 : Fin 5) ∈ S) := by
  unfold fin5Mask
  by_cases h0 : (0 : Fin 5) ∈ S <;> by_cases h1 : (1 : Fin 5) ∈ S <;>
    by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
    by_cases h4 : (4 : Fin 5) ∈ S <;> simp [h0, h1, h2, h3, h4]

private lemma fin5Mask_union (S T : Finset (Fin 5)) :
    fin5Mask (S ∪ T) = maskUnion (fin5Mask S) (fin5Mask T) := by
  have bS := fin5Mask_bits S; have bT := fin5Mask_bits T
  unfold maskUnion
  rw [bS.1, bS.2.1, bS.2.2.1, bS.2.2.2.1, bS.2.2.2.2,
    bT.1, bT.2.1, bT.2.2.1, bT.2.2.2.1, bT.2.2.2.2]
  unfold fin5Mask
  have hc : ∀ (p q : Prop) [Decidable p] [Decidable q] (w : Nat),
      (if p ∨ q then w else 0) = (if (decide p || decide q) = true then w else 0) := by
    intro p q _ _ w; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  simp only [Finset.mem_union, hc]

private lemma fin5Mask_inter (S T : Finset (Fin 5)) :
    fin5Mask (S ∩ T) = maskInter (fin5Mask S) (fin5Mask T) := by
  have bS := fin5Mask_bits S; have bT := fin5Mask_bits T
  unfold maskInter
  rw [bS.1, bS.2.1, bS.2.2.1, bS.2.2.2.1, bS.2.2.2.2,
    bT.1, bT.2.1, bT.2.2.1, bT.2.2.2.1, bT.2.2.2.2]
  unfold fin5Mask
  have hc : ∀ (p q : Prop) [Decidable p] [Decidable q] (w : Nat),
      (if p ∧ q then w else 0) = (if (decide p && decide q) = true then w else 0) := by
    intro p q _ _ w; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  simp only [Finset.mem_inter, hc]

/-- **Kinser (`'11`) `T_5` Separation of `L_5` from `4`-Subset Ingleton (`kinserT5Vec_separates_L5_from_ingleton4`):**
`kinserT5Vec ∈ PolymatroidCone 5`, satisfies `0 ≤ ingletonExpr kinserT5Vec C D A B` for **every**
four pairwise-disjoint subsets `A, B, C, D ⊆ Fin 5`, yet violates `Kinser_5` by `-1`, proving
`kinserT5Vec ∉ SubspaceRankCone 5` (`L_5` is strictly smaller than the `5`-variable Ingleton cone). -/
theorem kinserT5Vec_separates_L5_from_ingleton4 :
    kinserT5Vec ∈ PolymatroidCone 5 ∧
    (∀ A B C D : Finset (Fin 5), Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      0 ≤ ingletonExpr kinserT5Vec C D A B) ∧
    kinser5Expr kinserT5Vec {0} {1} {2} {3} {4} = -1 ∧
    ¬ SubspaceRankCone 5 kinserT5Vec := by
  have hpm_chk := kinser_t5_separates_ingleton_decide.2.1
  unfold kinserT5PmCheck at hpm_chk
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hpm_chk
  have hpm : IsPolymatroid kinserT5Vec :=
    { empty_eq := by unfold kinserT5Vec fin5Mask; simp [kinserT5Mask]
      mono := fun {S T} hST => by
        unfold kinserT5Vec
        have hinter : S ∩ T = S := Finset.inter_eq_left.mpr hST
        have hle := (hpm_chk (fin5Mask T) (fin5Mask_lt T) (fin5Mask S) (fin5Mask_lt S)).1
        rw [← fin5Mask_inter, Finset.inter_comm, hinter] at hle
        exact_mod_cast hle
      submod := fun S T => by
        unfold kinserT5Vec
        have hsub := (hpm_chk (fin5Mask S) (fin5Mask_lt S) (fin5Mask T) (fin5Mask_lt T)).2
        rw [← fin5Mask_union, ← fin5Mask_inter] at hsub
        exact_mod_cast hsub }
  have hing_disj : ∀ A B C D : Finset (Fin 5), Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      0 ≤ ingletonExpr kinserT5Vec C D A B := by
    intro A B C D hAB hAC hAD hBC hBD hCD
    let tag (i : Fin 5) : Nat :=
      if i ∈ A then 1 else if i ∈ B then 2 else if i ∈ C then 3 else if i ∈ D then 4 else 0
    have htag_mem : ∀ i : Fin 5, tag i ∈ ([0, 1, 2, 3, 4] : List Nat) := fun i => by
      dsimp only [tag]; split_ifs <;> decide
    have hchk := kinser_t5_separates_ingleton_decide.2.2.1
    unfold kinserT5AllDisjointIngCheck kinserT5IngSlice at hchk
    simp only [List.all_eq_true, decide_eq_true_eq] at hchk
    have hbox_int := hchk (tag 0) (htag_mem 0) (tag 1) (htag_mem 1) (tag 2) (htag_mem 2)
      (tag 3) (htag_mem 3) (tag 4) (htag_mem 4)
    have ht1 : ∀ i : Fin 5, (tag i == 1) = true ↔ i ∈ A := fun i => by
      dsimp only [tag]; simp only [beq_iff_eq]
      by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
        by_cases hD : i ∈ D <;> simp [hA, hB, hC, hD]
    have ht2 : ∀ i : Fin 5, (tag i == 2) = true ↔ i ∈ B := fun i => by
      dsimp only [tag]; simp only [beq_iff_eq]
      by_cases hA : i ∈ A
      · have hB : i ∉ B := Finset.disjoint_left.mp hAB hA; simp [hA, hB]
      · by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> by_cases hD : i ∈ D <;>
          simp [hA, hB, hC, hD]
    have ht3 : ∀ i : Fin 5, (tag i == 3) = true ↔ i ∈ C := fun i => by
      dsimp only [tag]; simp only [beq_iff_eq]
      by_cases hA : i ∈ A
      · have hC : i ∉ C := Finset.disjoint_left.mp hAC hA; simp [hA, hC]
      · by_cases hB : i ∈ B
        · have hC : i ∉ C := Finset.disjoint_left.mp hBC hB; simp [hA, hB, hC]
        · by_cases hC : i ∈ C <;> by_cases hD : i ∈ D <;> simp [hA, hB, hC, hD]
    have ht4 : ∀ i : Fin 5, (tag i == 4) = true ↔ i ∈ D := fun i => by
      dsimp only [tag]; simp only [beq_iff_eq]
      by_cases hA : i ∈ A
      · have hD : i ∉ D := Finset.disjoint_left.mp hAD hA; simp [hA, hD]
      · by_cases hB : i ∈ B
        · have hD : i ∉ D := Finset.disjoint_left.mp hBD hB; simp [hA, hB, hD]
        · by_cases hC : i ∈ C
          · have hD : i ∉ D := Finset.disjoint_left.mp hCD hC; simp [hA, hB, hC, hD]
          · by_cases hD : i ∈ D <;> simp [hA, hB, hC, hD]
    have hmkA : ((if tag 0 == 1 then 1 else 0) + (if tag 1 == 1 then 2 else 0) +
        (if tag 2 == 1 then 4 else 0) + (if tag 3 == 1 then 8 else 0) +
        (if tag 4 == 1 then 16 else 0)) = fin5Mask A := by unfold fin5Mask; simp only [ht1]
    have hmkB : ((if tag 0 == 2 then 1 else 0) + (if tag 1 == 2 then 2 else 0) +
        (if tag 2 == 2 then 4 else 0) + (if tag 3 == 2 then 8 else 0) +
        (if tag 4 == 2 then 16 else 0)) = fin5Mask B := by unfold fin5Mask; simp only [ht2]
    have hmkC : ((if tag 0 == 3 then 1 else 0) + (if tag 1 == 3 then 2 else 0) +
        (if tag 2 == 3 then 4 else 0) + (if tag 3 == 3 then 8 else 0) +
        (if tag 4 == 3 then 16 else 0)) = fin5Mask C := by unfold fin5Mask; simp only [ht3]
    have hmkD : ((if tag 0 == 4 then 1 else 0) + (if tag 1 == 4 then 2 else 0) +
        (if tag 2 == 4 then 4 else 0) + (if tag 3 == 4 then 8 else 0) +
        (if tag 4 == 4 then 16 else 0)) = fin5Mask D := by unfold fin5Mask; simp only [ht4]
    rw [hmkA, hmkB, hmkC, hmkD] at hbox_int
    have hbox_R : (0 : ℝ) ≤ (kinserT5BoxInt (fin5Mask A) (fin5Mask B) (fin5Mask C) (fin5Mask D) : ℝ) := by
      exact_mod_cast hbox_int
    have heq : ingletonExpr kinserT5Vec C D A B =
        (kinserT5BoxInt (fin5Mask A) (fin5Mask B) (fin5Mask C) (fin5Mask D) : ℝ) := by
      unfold ingletonExpr condMutualInfo mutualInfo kinserT5Vec kinserT5BoxInt
      push_cast
      rw [← fin5Mask_union A C, ← fin5Mask_union A D, ← fin5Mask_union B C, ← fin5Mask_union B D,
        ← fin5Mask_union C D, ← fin5Mask_union (A ∪ C) D, ← fin5Mask_union (B ∪ C) D,
        ← fin5Mask_union A B]
      have e1 : C ∪ A = A ∪ C := Finset.union_comm _ _
      have e2 : D ∪ A = A ∪ D := Finset.union_comm _ _
      have e3 : C ∪ D ∪ A = A ∪ C ∪ D := by
        ext x; simp only [Finset.mem_union, or_assoc, or_comm]
      have e4 : C ∪ B = B ∪ C := Finset.union_comm _ _
      have e5 : D ∪ B = B ∪ D := Finset.union_comm _ _
      have e6 : C ∪ D ∪ B = B ∪ C ∪ D := by
        ext x; simp only [Finset.mem_union, or_assoc, or_comm]
      rw [e1, e2, e3, e4, e5, e6]; ring
    rw [heq]; exact hbox_R
  have hk5 : kinser5Expr kinserT5Vec {0} {1} {2} {3} {4} = -1 := by
    unfold kinser5Expr kinserT5Vec
    have h1 : fin5Mask ({0} ∪ {1} ∪ {2} : Finset (Fin 5)) = 7 := by decide
    have h2 : fin5Mask ({0} ∪ {3} : Finset (Fin 5)) = 9 := by decide
    have h3 : fin5Mask ({1} ∪ {2} ∪ {3} : Finset (Fin 5)) = 14 := by decide
    have h4 : fin5Mask ({1} ∪ {4} : Finset (Fin 5)) = 18 := by decide
    have h5 : fin5Mask ({0} ∪ {2} ∪ {4} : Finset (Fin 5)) = 21 := by decide
    have h6 : fin5Mask ({0} : Finset (Fin 5)) = 1 := by decide
    have h7 : fin5Mask ({1} : Finset (Fin 5)) = 2 := by decide
    have h8 : fin5Mask ({2} ∪ {3} ∪ {4} : Finset (Fin 5)) = 28 := by decide
    have h9 : fin5Mask ({0} ∪ {1} ∪ {2} ∪ {3} : Finset (Fin 5)) = 15 := by decide
    have h10 : fin5Mask ({0} ∪ {1} ∪ {2} ∪ {4} : Finset (Fin 5)) = 23 := by decide
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    have hval := kinser_t5_separates_ingleton_decide.2.2.2
    have hR : ((kinserT5Mask 7 : Int) + (kinserT5Mask 9 : Int) + (kinserT5Mask 14 : Int) +
      (kinserT5Mask 18 : Int) + (kinserT5Mask 21 : Int) -
      ((kinserT5Mask 1 : Int) + (kinserT5Mask 2 : Int) + (kinserT5Mask 28 : Int) +
       (kinserT5Mask 15 : Int) + (kinserT5Mask 23 : Int)) : ℝ) = -1 := by exact_mod_cast hval
    push_cast at hR; linarith
  refine ⟨hpm, hing_disj, hk5, fun hL => ?_⟩
  linarith [kinser5_ineq_subspaceRankCone hL {0} {1} {2} {3} {4}]

end KinserFiveSubspace

/-! ## Section 5: `Kaced–Romashchenko '13`, `HRSV '00` Type-Class Equivalence, & Master Hierarchy -/

section KacedRomashchenkoHRSVAndHierarchy

-- 3-variable pairwise-independent functional-determination uniformity lemma (for `Γ^*_n ⊊ closure(Γ^*_n)`):
-- If `X, Y, Z` satisfy `I(X;Y) = I(X;Z) = I(Y;Z) = 0` and `H(Z|XY) = H(Y|XZ) = H(X|YZ) = 0`,
-- then `P(X = x) = 1 / |supp(X)|` for every `x ∈ supp(X)`, hence `H(X) = log₂ |supp(X)|`!
private lemma zero_klDiv_implies_eq {α : Type} [Fintype α] [DecidableEq α]
    (P Q : FinDist α) (hsupp : ∀ a, P.prob a > 0 → Q.prob a > 0)
    (hkl : klDiv P.prob Q.prob = 0) : ∀ a, P.prob a = Q.prob a := by
  -- Use `log(Q(a)/P(a)) ≤ Q(a)/P(a) - 1`, with equality iff `Q(a) = P(a)`!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ a : α, P.prob a > 0 →
      0 ≤ P.prob a * Real.log (P.prob a / Q.prob a) - (P.prob a - Q.prob a) := fun a ha => by
    have hqa : 0 < Q.prob a := hsupp a ha
    have hle := Real.log_le_sub_one_of_pos (div_pos hqa ha)
    have h1 : Real.log (Q.prob a / P.prob a) = -Real.log (P.prob a / Q.prob a) := by
      rw [← Real.log_inv, inv_div]
    rw [h1] at hle
    have hmul := mul_le_mul_of_nonneg_left hle ha.le
    have hsimp : P.prob a * (Q.prob a / P.prob a - 1) = Q.prob a - P.prob a := by
      field_simp [ha.ne']
    linarith
  have hsum_zero : ∑ a : α, (if P.prob a > 0 then
      P.prob a * Real.log (P.prob a / Q.prob a) - (P.prob a - Q.prob a) else Q.prob a) = 0 := by
    have hkl_ln : ∑ a : α, (if P.prob a > 0 then P.prob a * Real.log (P.prob a / Q.prob a) else 0) = 0 := by
      have hkl' : klDiv P.prob Q.prob = (∑ a : α, if P.prob a > 0 then
          P.prob a * Real.log (P.prob a / Q.prob a) else 0) / Real.log 2 := by
        unfold klDiv
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : P.prob a = 0
        · simp [ha]
        · have hpos : P.prob a > 0 := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
          simp only [hpos, ↓reduceIte, Real.logb]
          ring
      rw [hkl'] at hkl
      exact (div_eq_zero_iff.mp hkl).resolve_right hlog2_pos.ne'
    have hsplit : ∀ a : α, (if P.prob a > 0 then
        P.prob a * Real.log (P.prob a / Q.prob a) - (P.prob a - Q.prob a) else Q.prob a) =
        (if P.prob a > 0 then P.prob a * Real.log (P.prob a / Q.prob a) else 0) - P.prob a + Q.prob a := by
      intro a
      by_cases ha : P.prob a > 0
      · simp only [ha, ↓reduceIte]; ring
      · have h0 : P.prob a = 0 := le_antisymm (not_lt.mp ha) (P.nonneg a)
        simp only [ha, ↓reduceIte]; rw [h0]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hkl_ln, P.sum_one, Q.sum_one]
    ring
  have hnn : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ if P.prob a > 0 then
      P.prob a * Real.log (P.prob a / Q.prob a) - (P.prob a - Q.prob a) else Q.prob a := fun a _ => by
    by_cases ha : P.prob a > 0
    · simp only [ha, ↓reduceIte]; exact hterm a ha
    · simp only [ha, ↓reduceIte]; exact Q.nonneg a
  have heach := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero
  intro a
  have ha0 := heach a (Finset.mem_univ a)
  by_cases ha : P.prob a > 0
  · simp only [ha, ↓reduceIte] at ha0
    have hqa : 0 < Q.prob a := hsupp a ha
    have hlog_eq : Real.log (Q.prob a / P.prob a) = Q.prob a / P.prob a - 1 := by
      have h1 : Real.log (Q.prob a / P.prob a) = -Real.log (P.prob a / Q.prob a) := by
        rw [← Real.log_inv, inv_div]
      rw [h1]
      have : P.prob a * (-Real.log (P.prob a / Q.prob a) - (Q.prob a / P.prob a - 1)) = 0 := by
        have hsimp : P.prob a * (Q.prob a / P.prob a - 1) = Q.prob a - P.prob a := by
          field_simp [ha.ne']
        linarith
      rcases mul_eq_zero.mp this with hp0 | hdiff
      · linarith
      · linarith
    have hrat : Q.prob a / P.prob a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hqa ha) hne
      linarith
    exact ((div_eq_one_iff_eq ha.ne').mp hrat).symm
  · simp only [ha, ↓reduceIte] at ha0
    have hp0 : P.prob a = 0 := le_antisymm (not_lt.mp ha) (P.nonneg a)
    rw [hp0, ha0]

private lemma zero_mi_implies_indep {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (P : FinDist (α × β))
    (hmi : shannonEntropy (pushforwardDist P Prod.fst) +
        shannonEntropy (pushforwardDist P Prod.snd) - shannonEntropy P = 0) :
    ∀ a b, P.prob (a, b) = (pushforwardDist P Prod.fst).prob a * (pushforwardDist P Prod.snd).prob b := by
  let Q := prodDist (pushforwardDist P Prod.fst) (pushforwardDist P Prod.snd)
  have hsupp : ∀ q : α × β, P.prob q > 0 → Q.prob q > 0 := fun ⟨a, b⟩ hpos => by
    have ha : (pushforwardDist P Prod.fst).prob a ≥ P.prob (a, b) := by
      unfold pushforwardDist; dsimp only
      exact Finset.single_le_sum (f := fun q => P.prob q) (fun q _ => P.nonneg q)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), rfl⟩)
    have hb : (pushforwardDist P Prod.snd).prob b ≥ P.prob (a, b) := by
      unfold pushforwardDist; dsimp only
      exact Finset.single_le_sum (f := fun q => P.prob q) (fun q _ => P.nonneg q)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), rfl⟩)
    exact mul_pos (lt_of_lt_of_le hpos ha) (lt_of_lt_of_le hpos hb)
  have hkl_eq : klDiv P.prob Q.prob = shannonEntropy (pushforwardDist P Prod.fst) +
      shannonEntropy (pushforwardDist P Prod.snd) - shannonEntropy P := by
    unfold klDiv shannonEntropy
    have hsumP : ∑ q : α × β, P.prob q * Real.logb 2 (P.prob q / Q.prob q) =
        ∑ q : α × β, P.prob q * Real.logb 2 (P.prob q) -
        ∑ q : α × β, P.prob q * Real.logb 2 ((pushforwardDist P Prod.fst).prob q.1) -
        ∑ q : α × β, P.prob q * Real.logb 2 ((pushforwardDist P Prod.snd).prob q.2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h0 : P.prob q = 0
      · simp [h0]
      · have hpos : P.prob q > 0 := lt_of_le_of_ne (P.nonneg q) (Ne.symm h0)
        have hqpos := hsupp q hpos
        have hapos : (pushforwardDist P Prod.fst).prob q.1 > 0 := by
          have : (pushforwardDist P Prod.fst).prob q.1 ≥ P.prob q := by
            unfold pushforwardDist; dsimp only
            exact Finset.single_le_sum (f := fun r => P.prob r) (fun r _ => P.nonneg r)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩)
          linarith
        have hbpos : (pushforwardDist P Prod.snd).prob q.2 > 0 := by
          have : (pushforwardDist P Prod.snd).prob q.2 ≥ P.prob q := by
            unfold pushforwardDist; dsimp only
            exact Finset.single_le_sum (f := fun r => P.prob r) (fun r _ => P.nonneg r)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩)
          linarith
        rw [Real.logb_div hpos.ne' hqpos.ne']; dsimp only [Q, prodDist]
        rw [Real.logb_mul hapos.ne' hbpos.ne']; ring
    have hmarg1 : ∑ q : α × β, P.prob q * Real.logb 2 ((pushforwardDist P Prod.fst).prob q.1) =
        ∑ a : α, (pushforwardDist P Prod.fst).prob a * Real.logb 2 ((pushforwardDist P Prod.fst).prob a) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only; rw [← Finset.sum_mul]; congr 1
      unfold pushforwardDist; dsimp only
      have hflt : (Finset.univ.filter fun q : α × β => q.1 = a) =
          (Finset.univ : Finset β).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h => ⟨y, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => (Prod.mk.inj h).1.symm⟩
      rw [hflt, Finset.sum_map]; rfl
    have hmarg2 : ∑ q : α × β, P.prob q * Real.logb 2 ((pushforwardDist P Prod.snd).prob q.2) =
        ∑ b : β, (pushforwardDist P Prod.snd).prob b * Real.logb 2 ((pushforwardDist P Prod.snd).prob b) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only; rw [← Finset.sum_mul]; congr 1
      unfold pushforwardDist; dsimp only
      have hflt : (Finset.univ.filter fun q : α × β => q.2 = b) =
          (Finset.univ : Finset α).map ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h => ⟨x, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ => (Prod.mk.inj h).2.symm⟩
      rw [hflt, Finset.sum_map]; rfl
    simp only [Finset.sum_neg_distrib]; rw [hsumP, hmarg1, hmarg2]; ring
  have heq := zero_klDiv_implies_eq P Q hsupp (by linarith)
  intro a b; exact heq (a, b)

private lemma zero_condEntropy_implies_functional {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : FinDist (α × β))
    (hce : shannonEntropy P - shannonEntropy (pushforwardDist P Prod.fst) = 0) :
    ∀ a b₁ b₂, P.prob (a, b₁) > 0 → P.prob (a, b₂) > 0 → b₁ = b₂ := by
  -- `H(A, B) - H(A) = ∑_{a,b: P(a,b)>0} P(a,b) log₂(P(a) / P(a,b)) = 0`, each term `≥ 0`!
  have hterm_nn : ∀ q : α × β,
      0 ≤ (if P.prob q > 0 then P.prob q * Real.logb 2 ((pushforwardDist P Prod.fst).prob q.1 / P.prob q) else 0) := by
    intro q
    by_cases hpos : P.prob q > 0
    · simp only [hpos, ↓reduceIte]
      have hle : P.prob q ≤ (pushforwardDist P Prod.fst).prob q.1 := by
        unfold pushforwardDist; dsimp only
        exact Finset.single_le_sum (f := fun r => P.prob r) (fun r _ => P.nonneg r)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩)
      exact mul_nonneg hpos.le (Real.logb_nonneg (by norm_num) ((one_le_div hpos).mpr hle))
    · simp [hpos]
  have hsum_eq : ∑ q : α × β,
      (if P.prob q > 0 then P.prob q * Real.logb 2 ((pushforwardDist P Prod.fst).prob q.1 / P.prob q) else 0) =
      shannonEntropy P - shannonEntropy (pushforwardDist P Prod.fst) := by
    unfold shannonEntropy
    have hmarg : ∑ q : α × β, P.prob q * Real.logb 2 ((pushforwardDist P Prod.fst).prob q.1) =
        ∑ a : α, (pushforwardDist P Prod.fst).prob a * Real.logb 2 ((pushforwardDist P Prod.fst).prob a) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only; rw [← Finset.sum_mul]; congr 1
      unfold pushforwardDist; dsimp only
      have hflt : (Finset.univ.filter fun q : α × β => q.1 = a) =
          (Finset.univ : Finset β).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h => ⟨y, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => (Prod.mk.inj h).1.symm⟩
      rw [hflt, Finset.sum_map]; rfl
    simp only [Finset.sum_neg_distrib]; rw [← hmarg]; trans ∑ q : α × β,
        (P.prob q * Real.logb 2 ((pushforwardDist P Prod.fst).prob q.1) - P.prob q * Real.logb 2 (P.prob q))
    · refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpos : P.prob q > 0
      · have hle : P.prob q ≤ (pushforwardDist P Prod.fst).prob q.1 := by
          unfold pushforwardDist; dsimp only
          exact Finset.single_le_sum (f := fun r => P.prob r) (fun r _ => P.nonneg r)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩)
        have ha : (pushforwardDist P Prod.fst).prob q.1 > 0 := lt_of_lt_of_le hpos hle
        simp only [hpos, ↓reduceIte]
        rw [Real.logb_div ha.ne' hpos.ne']; ring
      · have h0 : P.prob q = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg q)
        simp [h0]
    · rw [Finset.sum_sub_distrib]; ring
  rw [hce] at hsum_eq
  have heach := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hterm_nn q).mp hsum_eq
  intro a b₁ b₂ h1 h2
  have hz1 := heach (a, b₁) (Finset.mem_univ _)
  simp only [h1, ↓reduceIte] at hz1
  have hlog0 : Real.logb 2 ((pushforwardDist P Prod.fst).prob a / P.prob (a, b₁)) = 0 :=
    (mul_eq_zero.mp hz1).resolve_left h1.ne'
  have hle1 : P.prob (a, b₁) ≤ (pushforwardDist P Prod.fst).prob a := by
    unfold pushforwardDist; dsimp only
    exact Finset.single_le_sum (f := fun r => P.prob r) (fun r _ => P.nonneg r)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b₁), rfl⟩)
  have hrat1 : (pushforwardDist P Prod.fst).prob a / P.prob (a, b₁) = 1 := by
    have hdiv_pos : 0 < (pushforwardDist P Prod.fst).prob a / P.prob (a, b₁) := div_pos (lt_of_lt_of_le h1 hle1) h1
    have hln : Real.log ((pushforwardDist P Prod.fst).prob a / P.prob (a, b₁)) = 0 := by
      unfold Real.logb at hlog0
      exact (div_eq_zero_iff.mp hlog0).resolve_right (Real.log_pos (by norm_num)).ne'
    exact (Real.log_eq_zero.mp hln).resolve_left hdiv_pos.ne' |> fun h => h.resolve_right (by linarith)
  have heq_p : (pushforwardDist P Prod.fst).prob a = P.prob (a, b₁) := (div_eq_one_iff_eq h1.ne').mp hrat1
  by_contra hne
  have hsum2 : P.prob (a, b₁) + P.prob (a, b₂) ≤ (pushforwardDist P Prod.fst).prob a := by
    unfold pushforwardDist; dsimp only
    have hpair : ({(a, b₁), (a, b₂)} : Finset (α × β)) ⊆ Finset.univ.filter (fun q => q.1 = a) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair fun q _ _ => P.nonneg q
    have hne_p : (a, b₁) ≠ (a, b₂) := fun h => hne (Prod.mk.inj h).2
    rwa [Finset.sum_pair hne_p] at hle
  linarith

private lemma pushforwardDist_comp {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (P : FinDist α) (f : α → β) (g : β → γ) (c : γ) :
    (pushforwardDist (pushforwardDist P f) g).prob c = (pushforwardDist P (g ∘ f)).prob c := by
  unfold pushforwardDist; dsimp only
  simp_rw [Finset.sum_filter]
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then P.prob a else 0 else 0) =
      ∑ a : α, if f a = b then (if g (f a) = c then P.prob a else 0) else 0 := fun b => by
    by_cases hgb : g b = c
    · simp only [hgb, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hfa : f a = b
      · simp [hfa, hgb]
      · simp [hfa]
    · simp only [hgb, ↓reduceIte]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      by_cases hfa : f a = b
      · simp [hfa, hgb]
      · simp [hfa]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => by
    simp only [Function.comp_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma uniform_finDist_entropy {Val : Type} [Fintype Val] [DecidableEq Val]
    (PX : FinDist Val)
    (hunif : ∀ x₁ x₂ : Val, PX.prob x₁ > 0 → PX.prob x₂ > 0 → PX.prob x₁ = PX.prob x₂) :
    ∃ m : Nat, 1 ≤ m ∧ shannonEntropy PX = Real.logb 2 (m : ℝ) := by
  let suppX : Finset Val := Finset.univ.filter fun x => PX.prob x > 0
  have hsupp_ne : suppX.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ x : Val, PX.prob x = 0 := Finset.sum_eq_zero fun x _ => by
      have hnot : x ∉ suppX := hemp ▸ Finset.notMem_empty x
      simp only [suppX, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (PX.nonneg x)
    linarith [PX.sum_one]
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  have hx₀_pos : PX.prob x₀ > 0 := (Finset.mem_filter.mp hx₀).2
  have hm1 : 1 ≤ suppX.card := Finset.one_le_card.mpr ⟨x₀, hx₀⟩
  have hsum_supp : ∑ x ∈ suppX, PX.prob x = 1 := by
    rw [← PX.sum_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hpos : PX.prob x > 0
    · simp [hpos]
    · have h0 : PX.prob x = 0 := le_antisymm (not_lt.mp hpos) (PX.nonneg x)
      simp [h0]
  have hp_eq : ∀ x ∈ suppX, PX.prob x = 1 / (suppX.card : ℝ) := by
    have hconst : ∑ x ∈ suppX, PX.prob x = (suppX.card : ℝ) * PX.prob x₀ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => hunif x x₀ (Finset.mem_filter.mp hx).2 hx₀_pos
    have hm_pos : (0 : ℝ) < (suppX.card : ℝ) := by exact_mod_cast hm1
    have hp0 : PX.prob x₀ = 1 / (suppX.card : ℝ) := by
      rw [hconst] at hsum_supp
      exact eq_div_of_mul_eq hm_pos.ne' (by linarith)
    intro x hx; rw [hunif x x₀ (Finset.mem_filter.mp hx).2 hx₀_pos, hp0]
  refine ⟨suppX.card, hm1, ?_⟩
  unfold shannonEntropy; simp only [Finset.sum_neg_distrib]
  have hsum_ent : ∑ x : Val, PX.prob x * Real.logb 2 (PX.prob x) =
      ∑ x ∈ suppX, PX.prob x * Real.logb 2 (PX.prob x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hpos : PX.prob x > 0
    · simp [hpos]
    · have h0 : PX.prob x = 0 := le_antisymm (not_lt.mp hpos) (PX.nonneg x)
      simp [h0]
  rw [hsum_ent]
  have hsum_val : ∑ x ∈ suppX, PX.prob x * Real.logb 2 (PX.prob x) =
      (suppX.card : ℝ) * ((1 / (suppX.card : ℝ)) * Real.logb 2 (1 / (suppX.card : ℝ))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => by rw [hp_eq x hx]
  have hm_pos : (0 : ℝ) < (suppX.card : ℝ) := by exact_mod_cast hm1
  rw [hsum_val, Real.logb_div (by norm_num) hm_pos.ne', Real.logb_one]
  field_simp [hm_pos.ne']; ring

private lemma xor3_dist_unif {Val : Type} [Fintype Val] [DecidableEq Val]
    (P3 P3_YZ : FinDist ((Val × Val) × Val))
    (PXY PXZ PYZ : FinDist (Val × Val)) (PX PY PZ : FinDist Val)
    (hPXY : PXY = pushforwardDist P3 Prod.fst)
    (hPXZ : PXZ = pushforwardDist P3 (fun t => (t.1.1, t.2)))
    (hP3_YZ_prob : ∀ x y z, P3_YZ.prob ((y, z), x) = P3.prob ((x, y), z))
    (hP3_YZ_fst : pushforwardDist P3_YZ Prod.fst = PYZ)
    (hindXY : ∀ a b, PXY.prob (a, b) = PX.prob a * PY.prob b)
    (hindXZ : ∀ a b, PXZ.prob (a, b) = PX.prob a * PZ.prob b)
    (hindYZ : ∀ a b, PYZ.prob (a, b) = PY.prob a * PZ.prob b)
    (hfunZ : ∀ a b₁ b₂, P3.prob (a, b₁) > 0 → P3.prob (a, b₂) > 0 → b₁ = b₂)
    (hfunX : ∀ a b₁ b₂, P3_YZ.prob (a, b₁) > 0 → P3_YZ.prob (a, b₂) > 0 → b₁ = b₂) :
    ∀ x₁ x₂ : Val, PX.prob x₁ > 0 → PX.prob x₂ > 0 → PX.prob x₁ = PX.prob x₂ := by
  have h3_eq_XY : ∀ x y z, P3.prob ((x, y), z) > 0 → P3.prob ((x, y), z) = PX.prob x * PY.prob y :=
    fun x y z hp => by
      rw [← hindXY x y, hPXY]
      unfold pushforwardDist; dsimp only
      rw [Finset.sum_eq_single ((x, y), z)]
      · intro ⟨⟨a, b⟩, d⟩ hmem hne
        rw [Finset.mem_filter] at hmem
        have ha : a = x := (Prod.mk.inj hmem.2).1
        have hb : b = y := (Prod.mk.inj hmem.2).2
        rw [ha, hb] at hne ⊢
        by_contra hnz
        have hpos : P3.prob ((x, y), d) > 0 := lt_of_le_of_ne (P3.nonneg _) (Ne.symm hnz)
        exact hne (congrArg (fun w => ((x, y), w)) (hfunZ (x, y) d z hpos hp))
      · intro hnot; simp at hnot
  have h3_eq_YZ : ∀ x y z, P3.prob ((x, y), z) > 0 → P3.prob ((x, y), z) = PY.prob y * PZ.prob z :=
    fun x y z hp => by
      rw [← hindYZ y z, ← hP3_YZ_fst]
      unfold pushforwardDist; dsimp only
      rw [← hP3_YZ_prob x y z, Finset.sum_eq_single ((y, z), x)]
      · intro ⟨⟨b, d⟩, a⟩ hmem hne
        rw [Finset.mem_filter] at hmem
        have hb : b = y := (Prod.mk.inj hmem.2).1
        have hd : d = z := (Prod.mk.inj hmem.2).2
        rw [hb, hd] at hne ⊢
        by_contra hnz
        have hpos : P3_YZ.prob ((y, z), a) > 0 := lt_of_le_of_ne (P3_YZ.nonneg _) (Ne.symm hnz)
        have hp' : P3_YZ.prob ((y, z), x) > 0 := by rwa [hP3_YZ_prob]
        exact hne (congrArg (fun w => ((y, z), w)) (hfunX (y, z) a x hpos hp'))
      · intro hnot; simp at hnot
  have hexY : ∃ y₀ : Val, PY.prob y₀ > 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ y : Val, PY.prob y = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (hall y) (PY.nonneg y)
    linarith [PY.sum_one]
  obtain ⟨y₀, hy₀⟩ := hexY
  intro x₁ x₂ hx₁ hx₂
  have hxy₁ : PXY.prob (x₁, y₀) > 0 := by rw [hindXY]; exact mul_pos hx₁ hy₀
  have hex_z₁ : ∃ z₁ : Val, P3.prob ((x₁, y₀), z₁) > 0 := by
    by_contra hall; push Not at hall
    have h0 : PXY.prob (x₁, y₀) = 0 := by
      rw [hPXY]; unfold pushforwardDist; dsimp only
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_filter] at ht
      rcases t with ⟨⟨a, b⟩, d⟩
      have ha : a = x₁ := (Prod.mk.inj ht.2).1
      have hb : b = y₀ := (Prod.mk.inj ht.2).2
      rw [ha, hb]; exact le_antisymm (hall d) (P3.nonneg _)
    linarith
  obtain ⟨z₁, hz₁⟩ := hex_z₁
  have h1 := h3_eq_XY x₁ y₀ z₁ hz₁
  have h2 := h3_eq_YZ x₁ y₀ z₁ hz₁
  have hx1_eq_z1 : PX.prob x₁ = PZ.prob z₁ := mul_right_cancel₀ hy₀.ne' (by linarith)
  have hxz₂ : PXZ.prob (x₂, z₁) > 0 := by rw [hindXZ, ← hx1_eq_z1]; exact mul_pos hx₂ hx₁
  have hex_y₂ : ∃ y₂ : Val, P3.prob ((x₂, y₂), z₁) > 0 := by
    by_contra hall; push Not at hall
    have h0 : PXZ.prob (x₂, z₁) = 0 := by
      rw [hPXZ]; unfold pushforwardDist; dsimp only
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_filter] at ht
      rcases t with ⟨⟨a, b⟩, d⟩
      have ha : a = x₂ := (Prod.mk.inj ht.2).1
      have hd : d = z₁ := (Prod.mk.inj ht.2).2
      rw [ha, hd]; exact le_antisymm (hall b) (P3.nonneg _)
    linarith
  obtain ⟨y₂, hy₂_3⟩ := hex_y₂
  have h3 := h3_eq_XY x₂ y₂ z₁ hy₂_3
  have h4 := h3_eq_YZ x₂ y₂ z₁ hy₂_3
  have hy₂_pos : PY.prob y₂ > 0 := by
    by_contra hle; push Not at hle
    have hy0 : PY.prob y₂ = 0 := le_antisymm hle (PY.nonneg _)
    rw [hy0, mul_zero] at h3; linarith
  have hx2_eq_z1 : PX.prob x₂ = PZ.prob z₁ := mul_right_cancel₀ hy₂_pos.ne' (by linarith)
  linarith

private lemma xor3_dist_log_nat {Val : Type} [Fintype Val] [DecidableEq Val]
    (P3 : FinDist ((Val × Val) × Val)) (c : ℝ)
    (hHX : shannonEntropy (pushforwardDist (pushforwardDist P3 Prod.fst) Prod.fst) = c)
    (hHY : shannonEntropy (pushforwardDist (pushforwardDist P3 Prod.fst) Prod.snd) = c)
    (hHZ : shannonEntropy (pushforwardDist P3 Prod.snd) = c)
    (hHXY : shannonEntropy (pushforwardDist P3 Prod.fst) = 2 * c)
    (hHXZ : shannonEntropy (pushforwardDist P3 (fun t => (t.1.1, t.2))) = 2 * c)
    (hHYZ : shannonEntropy (pushforwardDist P3 (fun t => (t.1.2, t.2))) = 2 * c)
    (hH3 : shannonEntropy P3 = 2 * c) :
    ∃ m : Nat, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  have hfeq : ∀ {β : Type} [Fintype β] [DecidableEq β] (P Q : FinDist β),
      (∀ b, P.prob b = Q.prob b) → P = Q := fun P Q h => by
    cases P; cases Q; congr; funext b; exact h b
  let PXY := pushforwardDist P3 Prod.fst
  let PXZ := pushforwardDist P3 (fun t => (t.1.1, t.2))
  let PYZ := pushforwardDist P3 (fun t => (t.1.2, t.2))
  let PX := pushforwardDist PXY Prod.fst
  let PY := pushforwardDist PXY Prod.snd
  let PZ := pushforwardDist P3 Prod.snd
  have hPX_XZ : pushforwardDist PXZ Prod.fst = PX :=
    hfeq _ _ fun b =>
      (pushforwardDist_comp P3 (fun t => (t.1.1, t.2)) Prod.fst b).trans
        (pushforwardDist_comp P3 Prod.fst Prod.fst b).symm
  have hPZ_XZ : pushforwardDist PXZ Prod.snd = PZ :=
    hfeq _ _ fun b => pushforwardDist_comp P3 (fun t => (t.1.1, t.2)) Prod.snd b
  have hPY_YZ : pushforwardDist PYZ Prod.fst = PY :=
    hfeq _ _ fun b =>
      (pushforwardDist_comp P3 (fun t => (t.1.2, t.2)) Prod.fst b).trans
        (pushforwardDist_comp P3 Prod.fst Prod.snd b).symm
  have hPZ_YZ : pushforwardDist PYZ Prod.snd = PZ :=
    hfeq _ _ fun b => pushforwardDist_comp P3 (fun t => (t.1.2, t.2)) Prod.snd b
  have hindXY := zero_mi_implies_indep PXY
    (by change shannonEntropy PX + shannonEntropy PY - shannonEntropy PXY = 0; linarith)
  have hindXZ := zero_mi_implies_indep PXZ (by rw [hPX_XZ, hPZ_XZ]; linarith)
  have hindYZ := zero_mi_implies_indep PYZ (by rw [hPY_YZ, hPZ_YZ]; linarith)
  rw [hPX_XZ, hPZ_XZ] at hindXZ
  rw [hPY_YZ, hPZ_YZ] at hindYZ
  have hfunZ := zero_condEntropy_implies_functional P3
    (by change shannonEntropy P3 - shannonEntropy PXY = 0; rw [hH3, hHXY]; ring)
  let P3_YZ : FinDist ((Val × Val) × Val) :=
    pushforwardDist P3 (fun t => ((t.1.2, t.2), t.1.1))
  have hP3_YZ_prob : ∀ x y z, P3_YZ.prob ((y, z), x) = P3.prob ((x, y), z) := fun x y z => by
    unfold P3_YZ pushforwardDist; dsimp only
    rw [Finset.sum_eq_single ((x, y), z)]
    · intro ⟨⟨a, b⟩, d⟩ hmem hne
      rw [Finset.mem_filter] at hmem
      have h1 := hmem.2
      simp only [Prod.mk.injEq] at h1
      exact absurd (by rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) hne
    · intro hnot; simp at hnot
  have hP3_YZ_ent : shannonEntropy P3_YZ = 2 * c := by
    rw [← hH3]; unfold shannonEntropy
    let e : ((Val × Val) × Val) ≃ ((Val × Val) × Val) :=
      { toFun := fun t => ((t.1.2, t.2), t.1.1)
        invFun := fun t => ((t.2, t.1.1), t.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨⟨x, y⟩, z⟩ _ => by
      rw [show e ((x, y), z) = ((y, z), x) from rfl, hP3_YZ_prob]
  have hP3_YZ_fst : pushforwardDist P3_YZ Prod.fst = PYZ :=
    hfeq _ _ fun _ => pushforwardDist_comp P3 (fun t => ((t.1.2, t.2), t.1.1)) Prod.fst _
  have hfunX := zero_condEntropy_implies_functional P3_YZ (by rw [hP3_YZ_ent, hP3_YZ_fst, hHYZ]; ring)
  have hunif := xor3_dist_unif P3 P3_YZ PXY PXZ PYZ PX PY PZ rfl rfl hP3_YZ_prob hP3_YZ_fst
    hindXY hindXZ hindYZ hfunZ hfunX
  obtain ⟨m, hm1, hlog⟩ := uniform_finDist_entropy PX hunif
  exact ⟨m, hm1, hHX.symm.trans hlog⟩

/-- **3-Variable Pairwise-Independent Functional-Determination Uniformity Lemma
(`entropic_xor3_log_nat`):**
If an entropic vector `h ∈ EntropicRegion n` has three indices `i, j, k` satisfying
`h({i}) = h({j}) = h({k}) = c` and `h({i, j}) = h({i, k}) = h({j, k}) = h({i, j, k}) = 2 * c`,
then `c = Real.logb 2 m` for a positive integer `m : Nat` (`1 ≤ m`). -/
theorem entropic_xor3_log_nat {n : Nat} {h : EntropyVec n} (hh : h ∈ EntropicRegion n)
    {i j k : Fin n} (c : ℝ)
    (hi : h {i} = c) (hj : h {j} = c) (hk : h {k} = c)
    (hij : h ({i} ∪ {j}) = 2 * c) (hik : h ({i} ∪ {k}) = 2 * c)
    (hjk : h ({j} ∪ {k}) = 2 * c) (hijk : h ({i} ∪ {j} ∪ {k}) = 2 * c) :
    ∃ m : Nat, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  classical
  rcases hh with ⟨sys, rfl⟩
  let fXYZ : sys.Ω → (sys.Val × sys.Val) × sys.Val := fun ω => ((sys.rv i ω, sys.rv j ω), sys.rv k ω)
  let P3 : FinDist ((sys.Val × sys.Val) × sys.Val) := pushforwardDist sys.dist fXYZ
  have hfeq : ∀ {β : Type} [Fintype β] [DecidableEq β] (P Q : FinDist β),
      (∀ b, P.prob b = Q.prob b) → P = Q := fun P Q h => by
    cases P; cases Q; congr; funext b; exact h b
  have hPXY_eq : pushforwardDist P3 Prod.fst =
      pushforwardDist sys.dist (fun ω => (sys.rv i ω, sys.rv j ω)) :=
    hfeq _ _ fun _ => pushforwardDist_comp sys.dist fXYZ Prod.fst _
  have hPXZ_eq : pushforwardDist P3 (fun t => (t.1.1, t.2)) =
      pushforwardDist sys.dist (fun ω => (sys.rv i ω, sys.rv k ω)) :=
    hfeq _ _ fun _ => pushforwardDist_comp sys.dist fXYZ (fun t => (t.1.1, t.2)) _
  have hPYZ_eq : pushforwardDist P3 (fun t => (t.1.2, t.2)) =
      pushforwardDist sys.dist (fun ω => (sys.rv j ω, sys.rv k ω)) :=
    hfeq _ _ fun _ => pushforwardDist_comp sys.dist fXYZ (fun t => (t.1.2, t.2)) _
  have hPX_eq : pushforwardDist (pushforwardDist P3 Prod.fst) Prod.fst =
      pushforwardDist sys.dist (fun ω => sys.rv i ω) :=
    hfeq _ _ fun b => by rw [hPXY_eq]; exact pushforwardDist_comp sys.dist _ Prod.fst b
  have hPY_eq : pushforwardDist (pushforwardDist P3 Prod.fst) Prod.snd =
      pushforwardDist sys.dist (fun ω => sys.rv j ω) :=
    hfeq _ _ fun b => by rw [hPXY_eq]; exact pushforwardDist_comp sys.dist _ Prod.snd b
  have hPZ_eq : pushforwardDist P3 Prod.snd =
      pushforwardDist sys.dist (fun ω => sys.rv k ω) :=
    hfeq _ _ fun _ => pushforwardDist_comp sys.dist fXYZ Prod.snd _
  refine xor3_dist_log_nat P3 c ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hPX_eq, ← hi]; unfold entVec
    exact (shannonEntropy_pushforward_eq_of_iff sys.dist (sys.proj {i}) (fun ω => sys.rv i ω) (by
      intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp)).symm
  · rw [hPY_eq, ← hj]; unfold entVec
    exact (shannonEntropy_pushforward_eq_of_iff sys.dist (sys.proj {j}) (fun ω => sys.rv j ω) (by
      intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp)).symm
  · rw [hPZ_eq, ← hk]; unfold entVec
    exact (shannonEntropy_pushforward_eq_of_iff sys.dist (sys.proj {k}) (fun ω => sys.rv k ω) (by
      intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp)).symm
  · rw [hPXY_eq, ← hij]; unfold entVec
    exact (shannonEntropy_pushforward_eq_of_iff sys.dist (sys.proj ({i} ∪ {j}))
      (fun ω => (sys.rv i ω, sys.rv j ω)) (by
        intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp [Prod.ext_iff])).symm
  · rw [hPXZ_eq, ← hik]; unfold entVec
    exact (shannonEntropy_pushforward_eq_of_iff sys.dist (sys.proj ({i} ∪ {k}))
      (fun ω => (sys.rv i ω, sys.rv k ω)) (by
        intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp [Prod.ext_iff])).symm
  · rw [hPYZ_eq, ← hjk]; unfold entVec
    exact (shannonEntropy_pushforward_eq_of_iff sys.dist (sys.proj ({j} ∪ {k}))
      (fun ω => (sys.rv j ω, sys.rv k ω)) (by
        intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp [Prod.ext_iff])).symm
  · rw [← hijk]; unfold entVec
    exact (shannonEntropy_pushforward_eq_of_iff sys.dist (sys.proj ({i} ∪ {j} ∪ {k})) fXYZ (by
      intro a b; rw [FiniteRVSystem.proj_eq_iff]
      simp [fXYZ, Prod.ext_iff, and_assoc])).symm

/-- **`Γ^*_n ⊊ closure(Γ^*_n)` Separation (`half_xor3_separates_entropic_from_almostEntropic`):**
For every `n ≥ 3`, the scaled `3`-variable pairwise-independent XOR entropy vector
`(1 / 2) • h_{XOR3}` lies in `AlmostEntropicCone n` (`closure(Γ^*_n)`) yet NOT in
`EntropicRegion n` (`Γ^*_n`), since `2^(1/2)` is irrational (`Kaced–Romashchenko '13`). -/
theorem half_xor3_separates_entropic_from_almostEntropic {n : Nat} (hn : 3 ≤ n) :
    ∃ h : EntropyVec n, h ∈ AlmostEntropicCone n ∧ h ∉ EntropicRegion n := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  -- Construct `h_XOR3 ∈ EntropicRegion n` from independent uniform bits `a, b`:
  -- `X_0 = a, X_1 = b, X_2 = xor a b, X_r = false`.
  let u4 : FinDist (Bool × Bool) :=
    { prob := fun _ => 1 / 4
      nonneg := fun _ => by norm_num
      sum_one := by simp }
  let sys : FiniteRVSystem n :=
    { Ω := Bool × Bool
      instFintypeΩ := inferInstance
      instDecEqΩ := inferInstance
      dist := u4
      Val := Bool
      instFintypeVal := inferInstance
      instDecEqVal := inferInstance
      rv := fun r q =>
        if r = i0 then q.1 else if r = i1 then q.2 else if r = i2 then xor q.1 q.2 else false }
  let h0 : EntropyVec n := entVec sys
  let h : EntropyVec n := fun S => (1 / 2 : ℝ) * h0 S
  have hh_alm : h ∈ AlmostEntropicCone n :=
    smul_mem_almostEntropic (entropicRegion_subset_almostEntropic n ⟨sys, rfl⟩) (by norm_num)
  -- Helper evaluating uniform `2`-element and `4`-element pushforward entropies.
  have h_unif2 : ∀ f : Bool × Bool → Bool,
      (pushforwardDist u4 f).prob true = 1 / 2 → (pushforwardDist u4 f).prob false = 1 / 2 →
      shannonEntropy (pushforwardDist u4 f) = 1 := fun f ht hf => by
    unfold shannonEntropy; rw [Fintype.sum_bool, ht, hf]
    have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one, Real.logb_self_eq_one (by norm_num)]
      ring
    rw [hlog]; ring
  have h_unif4 : shannonEntropy (pushforwardDist u4 id) = 2 := by
    have hfeq : ∀ P Q : FinDist (Bool × Bool), (∀ x, P.prob x = Q.prob x) → P = Q := fun P Q h => by
      cases P; cases Q; congr; funext x; exact h x
    have hid : pushforwardDist u4 id = u4 := hfeq _ _ fun x => by
      unfold pushforwardDist; simp [u4, Finset.filter_eq']
    rw [hid]; unfold shannonEntropy
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hlog : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one, h4, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    simp only [u4, hlog]; ring
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hv0 : h0 {i0} = 1 := by
    unfold h0 entVec
    rw [shannonEntropy_pushforward_eq_of_iff u4 (sys.proj {i0}) Prod.fst (by
      intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp [sys])]
    exact h_unif2 _
      (by unfold pushforwardDist; simp only [u4, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun ω : Bool × Bool => ω.1 = true).card = 2 by decide]; norm_num)
      (by unfold pushforwardDist; simp only [u4, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun ω : Bool × Bool => ω.1 = false).card = 2 by decide]; norm_num)
  have hv1 : h0 {i1} = 1 := by
    unfold h0 entVec
    rw [shannonEntropy_pushforward_eq_of_iff u4 (sys.proj {i1}) Prod.snd (by
      intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp [sys, h01.symm])]
    exact h_unif2 _
      (by unfold pushforwardDist; simp only [u4, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun ω : Bool × Bool => ω.2 = true).card = 2 by decide]; norm_num)
      (by unfold pushforwardDist; simp only [u4, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun ω : Bool × Bool => ω.2 = false).card = 2 by decide]; norm_num)
  have hv2 : h0 {i2} = 1 := by
    unfold h0 entVec
    rw [shannonEntropy_pushforward_eq_of_iff u4 (sys.proj {i2}) (fun q => xor q.1 q.2) (by
      intro a b; rw [FiniteRVSystem.proj_eq_iff]; simp [sys, h02.symm, h12.symm])]
    exact h_unif2 _
      (by unfold pushforwardDist; simp only [u4, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun ω : Bool × Bool => xor ω.1 ω.2 = true).card = 2 by decide]
          norm_num)
      (by unfold pushforwardDist; simp only [u4, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun ω : Bool × Bool => xor ω.1 ω.2 = false).card = 2 by decide]
          norm_num)
  have hv01 : h0 ({i0} ∪ {i1}) = 2 := by
    unfold h0 entVec
    rw [shannonEntropy_pushforward_eq_of_iff u4 (sys.proj ({i0} ∪ {i1})) id (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [FiniteRVSystem.proj_eq_iff]
      constructor
      · intro hp
        have p0 := hp i0 (by simp); have p1 := hp i1 (by simp)
        simp only [sys, ↓reduceIte, h01.symm] at p0 p1; exact Prod.ext p0 p1
      · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; intro _ _; rfl)]
    exact h_unif4
  have hv02 : h0 ({i0} ∪ {i2}) = 2 := by
    unfold h0 entVec
    rw [shannonEntropy_pushforward_eq_of_iff u4 (sys.proj ({i0} ∪ {i2})) id (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [FiniteRVSystem.proj_eq_iff]
      constructor
      · intro hp
        have p0 := hp i0 (by simp); have p2 := hp i2 (by simp)
        simp only [sys, ↓reduceIte, h02.symm, h12.symm] at p0 p2
        subst p0; cases b₁ <;> cases b₂ <;> cases a₁ <;> simp_all
      · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; intro _ _; rfl)]
    exact h_unif4
  have hv12 : h0 ({i1} ∪ {i2}) = 2 := by
    unfold h0 entVec
    rw [shannonEntropy_pushforward_eq_of_iff u4 (sys.proj ({i1} ∪ {i2})) id (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [FiniteRVSystem.proj_eq_iff]
      constructor
      · intro hp
        have p1 := hp i1 (by simp); have p2 := hp i2 (by simp)
        simp only [sys, ↓reduceIte, h01.symm, h02.symm, h12.symm] at p1 p2
        subst p1; cases a₁ <;> cases a₂ <;> cases b₁ <;> simp_all
      · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; intro _ _; rfl)]
    exact h_unif4
  have hv012 : h0 ({i0} ∪ {i1} ∪ {i2}) = 2 := by
    unfold h0 entVec
    rw [shannonEntropy_pushforward_eq_of_iff u4 (sys.proj ({i0} ∪ {i1} ∪ {i2})) id (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [FiniteRVSystem.proj_eq_iff]
      constructor
      · intro hp
        have p0 := hp i0 (by simp); have p1 := hp i1 (by simp)
        simp only [sys, ↓reduceIte, h01.symm] at p0 p1; exact Prod.ext p0 p1
      · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; intro _ _; rfl)]
    exact h_unif4
  refine ⟨h, hh_alm, fun hent => ?_⟩
  obtain ⟨m, hm1, hm_log⟩ := entropic_xor3_log_nat hent (i := i0) (j := i1) (k := i2) (1 / 2)
    (by simp [h, hv0]) (by simp [h, hv1]) (by simp [h, hv2])
    (by change (1 / 2 : ℝ) * h0 ({i0} ∪ {i1}) = _; rw [hv01]; norm_num)
    (by change (1 / 2 : ℝ) * h0 ({i0} ∪ {i2}) = _; rw [hv02]; norm_num)
    (by change (1 / 2 : ℝ) * h0 ({i1} ∪ {i2}) = _; rw [hv12]; norm_num)
    (by change (1 / 2 : ℝ) * h0 ({i0} ∪ {i1} ∪ {i2}) = _; rw [hv012]; norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlog2 : Real.logb 2 ((m : ℝ) ^ (2 : Nat)) = 1 := by
    rw [Real.logb_pow, ← hm_log]; ring
  have hm2 : (m : ℝ) ^ (2 : Nat) = 2 := by
    have hpow := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (pow_pos hm_pos 2)
    rw [hlog2, Real.rpow_one] at hpow
    exact hpow.symm
  have hm2_nat : m ^ 2 = 2 := by exact_mod_cast hm2
  have hle1 : m ≤ 1 ∨ 2 ≤ m := by omega
  rcases hle1 with h1 | h2
  · have : m ^ 2 ≤ 1 := by nlinarith
    omega
  · have : 4 ≤ m ^ 2 := by nlinarith
    omega

/-- **Kaced–Romashchenko (`'13`) Essentially Conditional Ingleton Inequality
(`kaced_romashchenko_conditional_ingleton`):**
1. **Conditional Validity on `closure(Γ^*_4)`:** Every `h ∈ AlmostEntropicCone 4` obeying
   `I(C; D | A) = 0` and `I(A; C | D) = 0` satisfies Ingleton's inequality `0 ≤ □(C, D; A, B)`
   (as the `s → ∞` limit of Matúš's dual sequence `M_s^{(C)} ≥ 0`).
2. **Non-Relaxability on `Γ^*_4`:** No nonnegative constants `λ, μ ≥ 0` make the unconditional
   linear relaxation `0 ≤ □(C, D; A, B) + λ · I(C; D | A) + μ · I(A; C | D)` hold across all of
   `EntropicRegion 4` (`Kaced–Romashchenko '13`, `doi:10.1109/TIT.2013.2274614`). -/
theorem kaced_romashchenko_conditional_ingleton :
    (∀ h ∈ AlmostEntropicCone 4, ∀ A B C D : Finset (Fin 4),
      condMutualInfo h C D A = 0 → condMutualInfo h A C D = 0 →
      0 ≤ ingletonExpr h C D A B) ∧
    (∀ l μ : ℝ, 0 ≤ l → 0 ≤ μ →
      ∃ h ∈ EntropicRegion 4,
        ingletonExpr h {2} {3} {0} {1} +
          l * condMutualInfo h {2} {3} {0} +
          μ * condMutualInfo h {0} {2} {3} < 0) := by
  refine ⟨fun h hh A B C D h1 h2 => ?_, fun l μ _ hμ => ?_⟩
  · by_contra hneg
    push Not at hneg
    have hpos : 0 < -ingletonExpr h C D A B := by linarith
    obtain ⟨s, hs⟩ := exists_nat_gt (condMutualInfo h A D C / (-ingletonExpr h C D A B))
    have hm := matusC_ineq_almostEntropic s hh A B C D
    unfold matusCExpr at hm
    rw [h1, h2] at hm
    have hmul : condMutualInfo h A D C < (s : ℝ) * (-ingletonExpr h C D A B) :=
      (div_lt_iff₀ hpos).mp hs
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_gt (2 * μ + 5)
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this.le
    let p : ℝ := (1 / 2 : ℝ) ^ k
    have hp0 : 0 < p := by positivity
    have hp12 : p ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
        _ = 1 / 2 := pow_one _
    have hp1 : p ≤ 1 := by linarith
    let sys := binaryAndOrSystem p hp0.le hp1
    have hb := binaryAndOrSystem_bounds hp0 hp12
    have hlogp : Real.logb 2 (1 / p) = (k : ℝ) := by
      have hinv : 1 / p = (2 : ℝ) ^ k := by dsimp [p]; rw [one_div_pow, one_div_one_div]
      rw [hinv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    refine ⟨entVec sys, ⟨sys, rfl⟩, ?_⟩
    have h1 : condMutualInfo (entVec sys) {2} {3} {0} = 0 := hb.1
    have h2 : condMutualInfo (entVec sys) {0} {2} {3} ≤ 2 * p ^ 2 := hb.2.1
    have h3 : ingletonExpr (entVec sys) {2} {3} {0} {1} ≤ -(p ^ 2 * ((k : ℝ) - 4)) := by
      have h22 := hb.2.2; rw [hlogp] at h22; exact h22
    have hp2 : 0 < p ^ 2 := pow_pos hp0 2
    have hdiff : 0 < (k : ℝ) - 4 - 2 * μ := by linarith
    have hneg : -(p ^ 2 * ((k : ℝ) - 4)) + μ * (2 * p ^ 2) < 0 := by nlinarith
    have hμ2 : μ * condMutualInfo (entVec sys) {0} {2} {3} ≤ μ * (2 * p ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hμ
    rw [h1, mul_zero, add_zero]; linarith

/-- Empirical type class `typeClass N count` of length-`N` sequences `x : Fin N → Ω` whose letter
counts equal `count : Ω → Nat`. -/
def typeClass {Ω : Type} [Fintype Ω] [DecidableEq Ω] (N : Nat) (count : Ω → Nat) :
    Finset (Fin N → Ω) :=
  Finset.univ.filter fun x : Fin N → Ω =>
    ∀ ω : Ω, (Finset.univ.filter fun t : Fin N => x t = ω).card = count ω

/-- Empirical probability distribution associated with a count vector `count : Ω → Nat` summing to
`N > 0`. -/
noncomputable def empiricalDist {Ω : Type} [Fintype Ω] [DecidableEq Ω] (N : Nat) (hN : 0 < N)
    (count : Ω → Nat) (hsum : ∑ ω : Ω, count ω = N) : FinDist Ω where
  prob := fun ω => (count ω : ℝ) / (N : ℝ)
  nonneg := fun ω => by positivity
  sum_one := by
    rw [← Finset.sum_div]
    have hR : (∑ ω : Ω, (count ω : ℝ)) = (N : ℝ) := by exact_mod_cast hsum
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hR, div_self hNne]

private lemma factorial_mul_pow_le (a b : Nat) (ha : 0 < a) :
    a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_comm (a.factorial), mul_assoc, mul_comm (a ^ d), mul_comm ((a + d).factorial)]
    refine Nat.mul_le_mul_left (a ^ a) ?_
    clear hab; induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, mul_comm (a + d + 1), ← mul_assoc]
        exact Nat.mul_le_mul ih (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [pow_add, ← mul_assoc]
    have hfac : (b + d).factorial ≤ b.factorial * (b + d) ^ d := by
      clear ha
      have hgen : ∀ k m : Nat, (b + k).factorial ≤ b.factorial * m ^ k →
          (∀ j, j ≤ k → b + j ≤ m) → True := fun _ _ _ _ => trivial
      have hstep : ∀ k : Nat, k ≤ d → (b + k).factorial ≤ b.factorial * (b + d) ^ k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, mul_comm (b + k + 1), ← mul_assoc]
            exact Nat.mul_le_mul (ih (by omega)) (by omega)
      exact hstep d le_rfl
    have hmul := Nat.mul_le_mul_right ((b + d) ^ b) hfac
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

private lemma typeClass_card_mul_prod_factorial {Ω : Type} [Fintype Ω] [DecidableEq Ω] :
    ∀ (N : Nat) (count : Ω → Nat), (∑ ω : Ω, count ω = N) →
      (typeClass N count).card * ∏ ω : Ω, (count ω).factorial = N.factorial := by
  intro N
  induction N with
  | zero =>
      intro count hsum
      have h0 : ∀ ω : Ω, count ω = 0 := fun ω =>
        (Finset.sum_eq_zero_iff.mp hsum) ω (Finset.mem_univ ω)
      have h1 : (typeClass 0 count).card = 1 := by
        have heq : typeClass 0 count = Finset.univ := by
          ext x; simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro ω; rw [h0 ω, Finset.card_eq_zero]; ext t; exact Fin.elim0 t
        rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      simp [h1, h0]
  | succ N ih =>
      intro count hsum
      -- Partition `typeClass (N + 1) count` by the last letter `x (Fin.last N) = ω₀` (with `count ω₀ > 0`)!
      have hpart : (typeClass (N + 1) count).card =
          ∑ ω₀ : Ω, (if 0 < count ω₀ then
            (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card else 0) := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (N + 1) → Ω => x (Fin.last N))
          (s := typeClass (N + 1) count) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun ω₀ _ => ?_
        by_cases hpos : 0 < count ω₀
        · simp only [hpos, ↓reduceIte]
          refine Finset.card_bij (fun x _ => fun t : Fin N => x t.castSucc) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter] at hx
            rcases hx with ⟨hxT, hxlast⟩
            simp only [typeClass, Finset.mem_filter] at hxT ⊢
            refine ⟨Finset.mem_univ _, fun ω => ?_⟩
            have hcnt := hxT.2 ω
            -- Split `Fin (N + 1)` into `Fin N` (`castSucc`) and `Fin.last N`.
            have hsplit : (Finset.univ.filter fun t : Fin (N + 1) => x t = ω).card =
                (Finset.univ.filter fun t : Fin N => x t.castSucc = ω).card +
                (if ω₀ = ω then 1 else 0) := by
              rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, hxlast]
            by_cases hω : ω = ω₀
            · subst hω; simp only [Function.update_self, ↓reduceIte] at hsplit ⊢; omega
            · have hne : ω₀ ≠ ω := fun h => hω h.symm
              simp only [Function.update_of_ne hω, hne, ↓reduceIte, add_zero] at hsplit ⊢; omega
          · intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_filter] at hx₁ hx₂
            funext t
            refine Fin.lastCases ?_ (fun i => congrFun heq i) t
            rw [hx₁.2, hx₂.2]
          · intro y hy
            rw [typeClass, Finset.mem_filter] at hy
            let x : Fin (N + 1) → Ω := Fin.snoc y ω₀
            refine ⟨x, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨?_, by dsimp only [x]; exact Fin.snoc_last _ _⟩
              rw [typeClass, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun ω => ?_⟩
              have hsplit : (Finset.univ.filter fun t : Fin (N + 1) => x t = ω).card =
                  (Finset.univ.filter fun t : Fin N => y t = ω).card + (if ω₀ = ω then 1 else 0) := by
                rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
                congr 1
                · refine Finset.sum_congr rfl fun t _ => ?_
                  have ht : x t.castSucc = y t := by dsimp only [x]; exact Fin.snoc_castSucc _ _ _
                  by_cases h : y t = ω <;> simp [ht, h]
                · have hl : x (Fin.last N) = ω₀ := by dsimp only [x]; exact Fin.snoc_last _ _
                  by_cases h : ω₀ = ω <;> simp [hl, h]
              have hyc := hy.2 ω
              by_cases hω : ω = ω₀
              · subst hω; simp only [Function.update_self, ↓reduceIte] at hyc hsplit; omega
              · have hne : ω₀ ≠ ω := fun h => hω h.symm
                simp only [Function.update_of_ne hω, hne, ↓reduceIte, add_zero] at hyc hsplit; omega
            · funext t; dsimp only [x]; exact Fin.snoc_castSucc _ _ _
        · simp only [hpos, ↓reduceIte]
          have h0 : count ω₀ = 0 := Nat.eq_zero_of_not_pos hpos
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx hlast
          simp only [typeClass, Finset.mem_filter] at hx
          have hc := hx.2 ω₀
          have hmem : Fin.last N ∈ Finset.univ.filter (fun t : Fin (N + 1) => x t = ω₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
          have hpos_c : 0 < (Finset.univ.filter (fun t : Fin (N + 1) => x t = ω₀)).card :=
            Finset.card_pos.mpr ⟨Fin.last N, hmem⟩
          omega
      rw [hpart, Finset.sum_mul]
      have hterm : ∀ ω₀ : Ω,
          (if 0 < count ω₀ then (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card else 0) *
            ∏ ω : Ω, (count ω).factorial =
          count ω₀ * N.factorial := by
        intro ω₀
        by_cases hpos : 0 < count ω₀
        · simp only [hpos, ↓reduceIte]
          let c' := Function.update count ω₀ (count ω₀ - 1)
          have hsum' : ∑ ω : Ω, c' ω = N := by
            have h1 := Finset.add_sum_erase Finset.univ count (Finset.mem_univ ω₀)
            have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ ω₀)
            have her : ∑ ω ∈ Finset.univ.erase ω₀, c' ω = ∑ ω ∈ Finset.univ.erase ω₀, count ω :=
              Finset.sum_congr rfl fun ω hω => Function.update_of_ne (Finset.ne_of_mem_erase hω) _ _
            have hc0 : c' ω₀ = count ω₀ - 1 := Function.update_self _ _ _
            omega
          have hprod : ∏ ω : Ω, (count ω).factorial = count ω₀ * ∏ ω : Ω, (c' ω).factorial := by
            rw [← Finset.mul_prod_erase Finset.univ (fun ω => (count ω).factorial) (Finset.mem_univ ω₀),
              ← Finset.mul_prod_erase Finset.univ (fun ω => (c' ω).factorial) (Finset.mem_univ ω₀)]
            have her : ∏ ω ∈ Finset.univ.erase ω₀, (c' ω).factorial =
                ∏ ω ∈ Finset.univ.erase ω₀, (count ω).factorial :=
              Finset.prod_congr rfl fun ω hω => by
                rw [show c' ω = count ω from Function.update_of_ne (Finset.ne_of_mem_erase hω) _ _]
            have hfac : (count ω₀).factorial = count ω₀ * (c' ω₀).factorial := by
              rw [show c' ω₀ = count ω₀ - 1 from Function.update_self _ _ _]
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              rw [hk, Nat.factorial_succ, Nat.succ_sub_one]
            rw [her, hfac, mul_assoc]
          rw [hprod, mul_left_comm, ih c' hsum']
        · have h0 : count ω₀ = 0 := Nat.eq_zero_of_not_pos hpos
          simp [h0]
      simp_rw [hterm, ← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- **`HRSV '00` / Cover–Thomas Type-Class Cardinality Sandwich (`hrsv_typeClass_entropy_sandwich`):**
For every finite alphabet `Ω`, block length `N ≥ 1`, and count vector `count` summing to `N` with
empirical distribution `P = empiricalDist N hN count hsum`:
`(N + 1)^{-|Ω|} · 2^{N · H(P)} ≤ |T_P^N| ≤ 2^{N · H(P)}`. -/
theorem hrsv_typeClass_entropy_sandwich {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (N : Nat) (hN : 0 < N) (count : Ω → Nat) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalDist N hN count hsum
    ((N + 1 : ℝ) ^ (Fintype.card Ω))⁻¹ * (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) ≤
      ((typeClass N count).card : ℝ) ∧
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) := by
  intro P
  let Q : (Fin N → Ω) → ℝ := fun x => ∏ t : Fin N, P.prob (x t)
  have hQ_nn : ∀ x, 0 ≤ Q x := fun x => Finset.prod_nonneg fun t _ => P.nonneg (x t)
  have hQ_sum : ∑ x : Fin N → Ω, Q x = 1 := by
    have hp := Fintype.prod_sum (fun (_ : Fin N) (ω : Ω) => P.prob ω)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, P.sum_one, one_pow] at hp
    exact hp.symm
  -- Exact value of `Q x` on any `x ∈ typeClass N c` is `∏ ω, (P.prob ω)^(c ω)`.
  have hQ_on : ∀ (c : Ω → Nat) (x : Fin N → Ω), x ∈ typeClass N c →
      Q x = ∏ ω : Ω, (P.prob ω) ^ (c ω) := by
    intro c x hx
    simp only [typeClass, Finset.mem_filter] at hx
    unfold Q
    rw [← Finset.prod_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have hconst : ∏ t ∈ Finset.univ.filter (fun t : Fin N => x t = ω), P.prob (x t) =
        ∏ _t ∈ Finset.univ.filter (fun t : Fin N => x t = ω), P.prob ω :=
      Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hconst, Finset.prod_const, hx.2 ω]
  -- Exact identity `∏ ω, (P.prob ω)^(count ω) = 2^{-(N * shannonEntropy P)}`.
  have hprod_eq : ∏ ω : Ω, (P.prob ω) ^ (count ω) = (2 : ℝ) ^ (-((N : ℝ) * shannonEntropy P)) := by
    have hterm : ∀ ω : Ω, (P.prob ω) ^ (count ω) =
        (2 : ℝ) ^ ((N : ℝ) * (P.prob ω * Real.logb 2 (P.prob ω))) := by
      intro ω
      by_cases hc : count ω = 0
      · have hp0 : P.prob ω = 0 := by simp [P, empiricalDist, hc]
        simp [hc, hp0]
      · have hcpos : 0 < count ω := Nat.pos_of_ne_zero hc
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hppos : 0 < P.prob ω := by
          unfold P empiricalDist; dsimp only; exact div_pos (by exact_mod_cast hcpos) hNpos
        have hNmul : (N : ℝ) * P.prob ω = (count ω : ℝ) := by
          unfold P empiricalDist; dsimp only; field_simp [hNpos.ne']
        rw [← Real.rpow_natCast (P.prob ω) (count ω)]
        have hr := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hppos
        conv_lhs => rw [← hr]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, hNmul, mul_comm]
    simp_rw [hterm]
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; unfold shannonEntropy; simp only [Finset.sum_neg_distrib]; rw [← Finset.mul_sum]; ring
  have hpow_pos : 0 < (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv_pow : (2 : ℝ) ^ (-((N : ℝ) * shannonEntropy P)) = ((2 : ℝ) ^ ((N : ℝ) * shannonEntropy P))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  -- Upper bound: `|T_P^N| * 2^{-N H(P)} = ∑_{x ∈ T} Q x ≤ ∑_x Q x = 1`.
  have hupper : ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) := by
    have hsumT : ∑ x ∈ typeClass N count, Q x =
        ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * shannonEntropy P)) := by
      rw [← hprod_eq, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => hQ_on count x hx
    have hle1 : ∑ x ∈ typeClass N count, Q x ≤ 1 := by
      rw [← hQ_sum]
      exact Finset.sum_le_univ_sum_of_nonneg hQ_nn
    rw [hsumT, hinv_pow] at hle1
    have hmul := mul_le_mul_of_nonneg_right hle1 hpow_pos.le
    simpa [mul_assoc, inv_mul_cancel₀ hpow_pos.ne'] using hmul
  -- Lower bound: partition all `x : Fin N → Ω` by their count function `c : Ω → Fin (N + 1)`!
  have hlower : ((N + 1 : ℝ) ^ (Fintype.card Ω))⁻¹ * (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) ≤
      ((typeClass N count).card : ℝ) := by
    let empOf : (Fin N → Ω) → (Ω → Fin (N + 1)) := fun x ω =>
      ⟨(Finset.univ.filter fun t : Fin N => x t = ω).card,
        Nat.lt_succ_of_le (by
          have := Finset.card_le_univ (Finset.univ.filter fun t : Fin N => x t = ω)
          simpa [Fintype.card_fin] using this)⟩
    have hpart := Finset.sum_fiberwise_of_maps_to (g := empOf) (s := Finset.univ) (t := Finset.univ)
      (f := Q) (fun _ _ => Finset.mem_univ _)
    rw [hQ_sum] at hpart
    -- For every type `c : Ω → Fin (N + 1)`, `∑_{x : empOf x = c} Q x ≤ ∑_{x ∈ T_count} Q x`!
    have hmax_type : ∀ c : Ω → Fin (N + 1),
        (∑ x ∈ Finset.univ.filter (fun x => empOf x = c), Q x) ≤
          ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * shannonEntropy P)) := by
      intro c
      let cNat : Ω → Nat := fun ω => (c ω).val
      have hflt_eq : Finset.univ.filter (fun x : Fin N → Ω => empOf x = c) = typeClass N cNat := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, typeClass, empOf, cNat,
          funext_iff, Fin.ext_iff]
      rw [hflt_eq]
      by_cases hempty : (typeClass N cNat).card = 0
      · rw [Finset.card_eq_zero.mp hempty, Finset.sum_empty]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
        have hsum_c : ∑ ω : Ω, cNat ω = N := by
          simp only [typeClass, Finset.mem_filter] at hx₀
          have h := Finset.card_eq_sum_card_fiberwise (f := x₀) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
          rw [Finset.card_univ, Fintype.card_fin] at h
          rw [h]; refine Finset.sum_congr rfl fun ω _ => (hx₀.2 ω).symm
        have hsum_Qc : ∑ x ∈ typeClass N cNat, Q x =
            ((typeClass N cNat).card : ℝ) * ∏ ω : Ω, (P.prob ω) ^ (cNat ω) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun x hx => hQ_on cNat x hx
        rw [hsum_Qc, ← hprod_eq]
        -- Compare `(typeClass N cNat).card * ∏ (count ω / N)^{cNat ω}` vs
        -- `(typeClass N count).card * ∏ (count ω / N)^{count ω}`!
        by_cases hzero : ∃ ω : Ω, count ω = 0 ∧ 0 < cNat ω
        · obtain ⟨ω₀, h0, hpos⟩ := hzero
          have hprod0 : ∏ ω : Ω, (P.prob ω) ^ (cNat ω) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ ω₀) ?_
            have : P.prob ω₀ = 0 := by simp [P, empiricalDist, h0]
            rw [this, zero_pow hpos.ne']
          rw [hprod0, mul_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun ω _ => pow_nonneg (P.nonneg ω) _)
        · push Not at hzero
          have hfac_nat : (∏ ω : Ω, (count ω).factorial * (count ω) ^ (cNat ω)) ≤
              ∏ ω : Ω, (cNat ω).factorial * (count ω) ^ (count ω) := by
            refine Finset.prod_le_prod fun ω _ => ?_
            by_cases ha : count ω = 0
            · have hb : cNat ω = 0 := Nat.eq_zero_of_le_zero (hzero ω ha)
              simp [ha, hb]
            · exact factorial_mul_pow_le (count ω) (cNat ω) (Nat.pos_of_ne_zero ha)
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hfac_nat
          have hm1 := typeClass_card_mul_prod_factorial N count hsum
          have hm2 := typeClass_card_mul_prod_factorial N cNat hsum_c
          have hcard_le : (typeClass N cNat).card * (∏ ω : Ω, (count ω) ^ (cNat ω)) ≤
              (typeClass N count).card * (∏ ω : Ω, (count ω) ^ (count ω)) := by
            have hfac_pos : 0 < N.factorial := Nat.factorial_pos N
            have h1 := Nat.mul_le_mul_left N.factorial hfac_nat
            -- `N! * (∏ count!) * (∏ count^c) = (|T_c| * ∏ c!) * (∏ count!) * (∏ count^c)`
            -- `≤ (|T_count| * ∏ count!) * (∏ c!) * (∏ count^count)`. Cancel `∏ count! * ∏ c! > 0`!
            have hp1 : 0 < ∏ ω : Ω, (count ω).factorial :=
              Finset.prod_pos fun ω _ => Nat.factorial_pos _
            have hp2 : 0 < ∏ ω : Ω, (cNat ω).factorial :=
              Finset.prod_pos fun ω _ => Nat.factorial_pos _
            have hlhs : N.factorial * ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (count ω) ^ (cNat ω)) =
                ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (cNat ω).factorial) *
                  ((typeClass N cNat).card * ∏ ω : Ω, (count ω) ^ (cNat ω)) := by
              rw [← hm2]; ring
            have hrhs : N.factorial * ((∏ ω : Ω, (cNat ω).factorial) * ∏ ω : Ω, (count ω) ^ (count ω)) =
                ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (cNat ω).factorial) *
                  ((typeClass N count).card * ∏ ω : Ω, (count ω) ^ (count ω)) := by
              rw [← hm1]; ring
            rw [hlhs, hrhs] at h1
            exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hp1 hp2)
          have hcard_R : ((typeClass N cNat).card : ℝ) * (∏ ω : Ω, ((count ω : ℝ) ^ (cNat ω))) ≤
              ((typeClass N count).card : ℝ) * (∏ ω : Ω, ((count ω : ℝ) ^ (count ω))) := by
            exact_mod_cast hcard_le
          have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ N := pow_pos (by exact_mod_cast hN) N
          have hdiv_eq : ∀ f : Ω → Nat, (∑ ω : Ω, f ω = N) →
              ∏ ω : Ω, (P.prob ω) ^ (f ω) = (∏ ω : Ω, (count ω : ℝ) ^ (f ω)) / (N : ℝ) ^ N := fun f hf => by
            unfold P empiricalDist; dsimp only
            simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hf]
          rw [hdiv_eq cNat hsum_c, hdiv_eq count hsum, ← mul_div_assoc, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hcard_R hNpow_pos.le
    have hsum_le : (1 : ℝ) ≤
        ((Fintype.card (Ω → Fin (N + 1)) : Nat) : ℝ) *
          (((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * shannonEntropy P))) := by
      rw [← hpart]
      calc ∑ c : Ω → Fin (N + 1), ∑ x ∈ Finset.univ.filter (fun x => empOf x = c), Q x
          ≤ ∑ _c : Ω → Fin (N + 1),
              ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * shannonEntropy P)) :=
            Finset.sum_le_sum fun c _ => hmax_type c
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_types : (Fintype.card (Ω → Fin (N + 1)) : ℝ) = (N + 1 : ℝ) ^ (Fintype.card Ω) := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [hcard_types, hinv_pow] at hsum_le
    have hbase_pos : (0 : ℝ) < (N + 1 : ℝ) ^ (Fintype.card Ω) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hbase_pos.le)
    have h2 := mul_le_mul_of_nonneg_right h1 hpow_pos.le
    have hsimp_l : ((N + 1 : ℝ) ^ Fintype.card Ω)⁻¹ * 1 * (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) =
        ((N + 1 : ℝ) ^ Fintype.card Ω)⁻¹ * (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) := by ring
    have hsimp_r : ((N + 1 : ℝ) ^ Fintype.card Ω)⁻¹ *
        ((N + 1 : ℝ) ^ Fintype.card Ω * (((typeClass N count).card : ℝ) *
          ((2 : ℝ) ^ ((N : ℝ) * shannonEntropy P))⁻¹)) * (2 : ℝ) ^ ((N : ℝ) * shannonEntropy P) =
        ((typeClass N count).card : ℝ) := by
      field_simp [hbase_pos.ne', hpow_pos.ne']
    linarith
  exact ⟨hlower, hupper⟩

private lemma finDist_ext {α : Type} [Fintype α] {P Q : FinDist α} (h : ∀ a, P.prob a = Q.prob a) :
    P = Q := by
  cases P; cases Q; congr; funext a; exact h a

/-- **`HRSV '00` Asymptotic Type-Class / Kolmogorov Linear-Inequality Equivalence
(`hrsv_linear_ineq_iff`):**
A linear functional `∑_S c_S h(S) ≥ 0` is valid across `AlmostEntropicCone n` (`closure(Γ^*_n)`)
if and only if for every finite-alphabet `n`-tuple empirical type class `T_P^N` of block length
`N ≥ 1`, its normalized marginal log-cardinalities `(1/N) log₂ |T_{P_S}^N|` satisfy the inequality
up to the explicit `O(|Ω_S| log₂(N + 1) / N)` type-class error (`HRSV '00`,
`doi:10.1006/jcss.1999.1677`). -/
theorem hrsv_linear_ineq_iff {n : Nat} (c : Finset (Fin n) → ℝ) :
    (∀ h ∈ AlmostEntropicCone n, 0 ≤ ∑ S : Finset (Fin n), c S * h S) ↔
    (∀ (Val : Type) (_ : Fintype Val) (_ : DecidableEq Val)
       (N : Nat) (_ : 0 < N) (count : (Fin n → Val) → Nat)
       (_ : ∑ x, count x = N),
       let margCount : (S : Finset (Fin n)) → (Fin n → Option Val) → Nat := fun S v =>
         ∑ x ∈ Finset.univ.filter (fun x : Fin n → Val =>
           (fun i => if i ∈ S then some (x i) else none) = v), count x;
       -(∑ S : Finset (Fin n), |c S| *
          ((Fintype.card (Fin n → Option Val) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ))) ≤
       ∑ S : Finset (Fin n), c S *
         (Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ))) := by
  constructor
  · intro hall Val _ _ N hN count hsum margCount
    let P := empiricalDist N hN count hsum
    let sys : FiniteRVSystem n :=
      { Ω := Fin n → Val
        instFintypeΩ := inferInstance
        instDecEqΩ := inferInstance
        dist := P
        Val := Val
        instFintypeVal := inferInstance
        instDecEqVal := inferInstance
        rv := fun i x => x i }
    have hent : 0 ≤ ∑ S : Finset (Fin n), c S * entVec sys S :=
      hall (entVec sys) (entropicRegion_subset_almostEntropic n ⟨sys, rfl⟩)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    -- Bound `|log₂ |T_S| / N - entVec sys S| ≤ |Ω_S| * log₂(N + 1) / N` using `hrsv_typeClass_entropy_sandwich`!
    have herr : ∀ S : Finset (Fin n),
        |Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ) - entVec sys S| ≤
          (Fintype.card (Fin n → Option Val) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ) := by
      intro S
      have hsumS : ∑ v : Fin n → Option Val, margCount S v = N := by
        dsimp only [margCount]
        rw [Finset.sum_fiberwise_of_maps_to (g := fun x : Fin n → Val =>
          fun i => if i ∈ S then some (x i) else none) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        exact hsum
      have hdist_eq : empiricalDist N hN (margCount S) hsumS = pushforwardDist P (sys.proj S) := by
        refine finDist_ext fun v => ?_
        unfold FiniteRVSystem.proj
        simp [empiricalDist, pushforwardDist, P, margCount, sys, Finset.sum_div]
      have hsand := hrsv_typeClass_entropy_sandwich N hN (margCount S) hsumS
      have hH_eq : shannonEntropy (empiricalDist N hN (margCount S) hsumS) = entVec sys S := by
        rw [hdist_eq]; rfl
      dsimp only at hsand
      rw [hH_eq] at hsand
      have hcard_pos : (0 : ℝ) < ((typeClass N (margCount S)).card : ℝ) := by
        have hpos_l : (0 : ℝ) < ((N + 1 : ℝ) ^ Fintype.card (Fin n → Option Val))⁻¹ *
            (2 : ℝ) ^ ((N : ℝ) * entVec sys S) :=
          mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _)
        linarith [hsand.1]
      have hlog_u : Real.logb 2 ((typeClass N (margCount S)).card : ℝ) ≤ (N : ℝ) * entVec sys S := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos hsand.2
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hlog_l : -((Fintype.card (Fin n → Option Val) : ℝ) * Real.logb 2 (N + 1 : ℝ)) +
          (N : ℝ) * entVec sys S ≤ Real.logb 2 ((typeClass N (margCount S)).card : ℝ) := by
        have hpos_l : (0 : ℝ) < ((N + 1 : ℝ) ^ Fintype.card (Fin n → Option Val))⁻¹ *
            (2 : ℝ) ^ ((N : ℝ) * entVec sys S) :=
          mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _)
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_l hsand.1
        rw [Real.logb_mul (inv_ne_zero (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.logb_inv, Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hle
        linarith
      have hlogN1_nn : 0 ≤ Real.logb 2 (N + 1 : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N + 1 by omega))
      rw [abs_le]
      constructor
      · have h1 : -((Fintype.card (Fin n → Option Val) : ℝ) * Real.logb 2 (N + 1 : ℝ)) / (N : ℝ) ≤
            (Real.logb 2 ((typeClass N (margCount S)).card : ℝ) - (N : ℝ) * entVec sys S) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hNpos.le
        rw [neg_div] at h1
        have h2 : (Real.logb 2 ((typeClass N (margCount S)).card : ℝ) - (N : ℝ) * entVec sys S) / (N : ℝ) =
            Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ) - entVec sys S := by
          field_simp [hNpos.ne']
        linarith
      · have h1 : Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ) ≤ entVec sys S := by
          have := div_le_div_of_nonneg_right hlog_u hNpos.le
          rwa [mul_div_cancel_left₀ _ hNpos.ne'] at this
        have h2 : 0 ≤ (Fintype.card (Fin n → Option Val) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogN1_nn) hNpos.le
        linarith
    have hdiff : ∑ S : Finset (Fin n), c S * entVec sys S -
        ∑ S : Finset (Fin n), c S * (Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ)) ≤
        ∑ S : Finset (Fin n), |c S| *
          ((Fintype.card (Fin n → Option Val) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      have h1 : c S * entVec sys S - c S * (Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ)) ≤
          |c S| * |Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ) - entVec sys S| := by
        calc c S * entVec sys S - c S * (Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ))
            = c S * (entVec sys S - Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ)) := by ring
          _ ≤ |c S * (entVec sys S - Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ))| := le_abs_self _
          _ = |c S| * |Real.logb 2 ((typeClass N (margCount S)).card : ℝ) / (N : ℝ) - entVec sys S| := by
              rw [abs_mul, abs_sub_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left (herr S) (abs_nonneg _))
    linarith
  · intro htc h hh
    -- Prove `0 ≤ ∑ c S * h S` on `AlmostEntropicCone n` by first proving it on every rational-probability
    -- `FiniteRVSystem`, then extending by density to all of `EntropicRegion n` and `AlmostEntropicCone n`!
    -- Even cleaner: for ANY `FiniteRVSystem n`, approximate its probabilities by empirical counts `count_M`
    -- with `N = M` (`|P_M(ω) - P(ω)| ≤ 1/M`), send `M → ∞` so `log₂(M+1)/M → 0` and `H(P_M) → H(P)`!
    refine almostEntropic_linear_nonneg c (fun h' hh' => ?_) h hh
    rcases hh' with ⟨sys, rfl⟩
    by_contra hneg
    push Not at hneg
    let δ : ℝ := -(∑ S : Finset (Fin n), c S * entVec sys S)
    have hδ : 0 < δ := by linarith
    -- Push `sys.dist` to `Ω₀ := Fin n → sys.Val` with finite alphabet `Ω₀`!
    let Ω₀ := Fin n → sys.Val
    let _ : Fintype Ω₀ := inferInstance
    let _ : DecidableEq Ω₀ := inferInstance
    let fJoint : sys.Ω → Ω₀ := fun ω i => sys.rv i ω
    let P₀ : FinDist Ω₀ := pushforwardDist sys.dist fJoint
    -- Since `sys.dist.sum_one = 1`, `sys.Ω` is nonempty.
    have hΩ_ne : Nonempty sys.Ω := by
      by_contra hne
      have hempty : (Finset.univ : Finset sys.Ω) = ∅ :=
        Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
      have h0 : ∑ ω : sys.Ω, sys.dist.prob ω = 0 := by rw [hempty, Finset.sum_empty]
      linarith [sys.dist.sum_one]
    obtain ⟨ω_def⟩ := hΩ_ne
    let x₀ : Ω₀ := fJoint ω_def
    let A : Nat := Fintype.card Ω₀
    have hA_pos : 0 < A := Fintype.card_pos_iff.mpr ⟨x₀⟩
    -- For any `M : Nat` (`1 ≤ M`), set `cnt_M x := ⌊M * P₀.prob x⌋₊` for `x ≠ x₀`, and put remainder on `x₀`.
    -- Then `∑ cnt_M = M`, and `|cnt_M x / M - P₀.prob x| ≤ A / M` for every `x : Ω₀`!
    -- By continuity of `shannonEntropy` on `FinDist` (finite sum of `t ↦ -t log₂ t`), for `M` sufficiently large:
    -- `|entVec sys_M S - entVec sys S|` AND `|Ω_S| log₂(M + 1) / M` are both arbitrarily small, contradicting `δ > 0`!
    have hcont : Continuous (fun p : Ω₀ → ℝ =>
        ∑ S : Finset (Fin n), c S *
          (-(∑ v : Fin n → Option sys.Val,
            (∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
              (fun i => if i ∈ S then some (x i) else none) = v), p x) *
            Real.logb 2 (∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
              (fun i => if i ∈ S then some (x i) else none) = v), p x)))) := by
      refine continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_neg.comp ?_)
      refine continuous_finsetSum _ fun v _ => ?_
      have hlin : Continuous (fun p : Ω₀ → ℝ =>
          ∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
            (fun i => if i ∈ S then some (x i) else none) = v), p x) :=
        continuous_finsetSum _ fun x _ => continuous_apply x
      have hmul_log : Continuous (fun t : ℝ => t * Real.logb 2 t) := by
        have : (fun t : ℝ => t * Real.logb 2 t) = fun t => (t * Real.log t) / Real.log 2 := by
          funext t; unfold Real.logb; ring
        rw [this]
        exact Real.continuous_mul_log.div_const _
      exact hmul_log.comp hlin
    have hval_P0 : (∑ S : Finset (Fin n), c S *
        (-(∑ v : Fin n → Option sys.Val,
          (∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
            (fun i => if i ∈ S then some (x i) else none) = v), P₀.prob x) *
          Real.logb 2 (∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
            (fun i => if i ∈ S then some (x i) else none) = v), P₀.prob x)))) = -δ := by
      dsimp only [δ]; rw [neg_neg]
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1; unfold entVec shannonEntropy
      have hpf_eq : ∀ v : Fin n → Option sys.Val,
          (∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
            (fun i => if i ∈ S then some (x i) else none) = v), P₀.prob x) =
          (pushforwardDist sys.dist (sys.proj S)).prob v := fun v => by
        unfold P₀ pushforwardDist; dsimp only
        rw [Finset.sum_filter]
        have hsum_in : ∀ x : Ω₀,
            (if (fun i => if i ∈ S then some (x i) else none) = v then
              ∑ ω ∈ Finset.univ.filter (fun ω : sys.Ω => fJoint ω = x), sys.dist.prob ω else 0) =
            ∑ ω ∈ Finset.univ.filter (fun ω : sys.Ω => fJoint ω = x),
              if sys.proj S ω = v then sys.dist.prob ω else 0 := fun x => by
          by_cases hx : (fun i => if i ∈ S then some (x i) else none) = v
          · simp only [hx, ↓reduceIte]
            refine Finset.sum_congr rfl fun ω hω => ?_
            have hfx := (Finset.mem_filter.mp hω).2
            have hp : sys.proj S ω = v := by
              rw [← hx]; funext i; unfold FiniteRVSystem.proj; split_ifs with hi
              · congr 1; exact congrFun hfx i
              · rfl
            simp [hp]
          · simp only [hx, ↓reduceIte]
            refine (Finset.sum_eq_zero fun ω hω => ?_).symm
            have hfx := (Finset.mem_filter.mp hω).2
            have hp : sys.proj S ω ≠ v := by
              intro heq; apply hx; rw [← heq]; funext i; unfold FiniteRVSystem.proj
              split_ifs with hi
              · congr 1; exact (congrFun hfx i).symm
              · rfl
            simp [hp]
        simp_rw [hsum_in]
        rw [Finset.sum_fiberwise_of_maps_to (g := fJoint) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _), ← Finset.sum_filter]
      simp_rw [hpf_eq]
      rw [Finset.sum_neg_distrib]
    rw [Metric.continuous_iff] at hcont
    obtain ⟨ε, hε, hball⟩ := hcont P₀.prob (δ / 3) (by linarith)
    -- Choose `K : Nat` large enough so `A / K < ε` AND error term `< δ / 3`!
    let C_err : ℝ := ∑ S : Finset (Fin n), |c S| *
      (Fintype.card (Fin n → Option sys.Val) : ℝ)
    have hC_nn : 0 ≤ C_err := Finset.sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    -- Pick `M = 2 ^ k` with `k` large so `Real.logb 2 (2^k + 1) ≤ k + 1` and `(k + 1) / 2^k → 0`.
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((A : ℝ) / ε + 1)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (6 * (C_err + 1) / δ + 1)
    let k : Nat := max (max k₁ k₂) 4
    let M : Nat := 2 ^ k
    have hM_pos : 0 < M := pow_pos (by norm_num) k
    have hM_R_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    -- Use `M ≥ 2 ^ k ≥ k^2` (for `k ≥ 4`) so `(k + 1) / 2^k ≤ 2 / k`!
    have hk_ge4 : 4 ≤ k := le_max_right _ _
    have h2k_aux : ∀ t : Nat, 4 ≤ t → t * t ≤ 2 ^ t := by
      intro t
      induction t with
      | zero => intro h; omega
      | succ m ih =>
          intro hm
          by_cases hm4 : 4 ≤ m
          · have h1 := ih hm4
            have h2 : 2 * m + 1 ≤ m * m := by nlinarith
            have h3 : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
            have h4 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
            omega
          · have hm3 : m = 3 := by omega
            subst hm3; decide
    have h2k_ge_k2 : k * k ≤ 2 ^ k := h2k_aux k hk_ge4
    have hM_gt_Aε : (A : ℝ) / (M : ℝ) < ε := by
      have hk1_le : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
      have hkleM : (k : ℝ) ≤ (M : ℝ) := by
        have : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        exact_mod_cast this
      have hAε : (A : ℝ) / ε < (M : ℝ) := by linarith
      exact (div_lt_iff₀ hM_R_pos).mpr (by
        have := (div_lt_iff₀ hε).mp hAε; linarith)
    -- Construct empirical count vector `cnt : Ω₀ → Nat` summing to `M` with `|cnt x / M - P₀ x| ≤ A / M`.
    let base : Ω₀ → Nat := fun x => Nat.floor ((M : ℝ) * P₀.prob x)
    have hbase_le : ∑ x ∈ Finset.univ.erase x₀, base x ≤ M := by
      have hR : (∑ x ∈ Finset.univ.erase x₀, (base x : ℝ)) ≤ (M : ℝ) := by
        calc ∑ x ∈ Finset.univ.erase x₀, (base x : ℝ)
            ≤ ∑ x ∈ Finset.univ.erase x₀, (M : ℝ) * P₀.prob x :=
              Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg hM_R_pos.le (P₀.nonneg x))
          _ ≤ ∑ x : Ω₀, (M : ℝ) * P₀.prob x :=
              Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg hM_R_pos.le (P₀.nonneg x)
          _ = (M : ℝ) := by rw [← Finset.mul_sum, P₀.sum_one, mul_one]
      exact_mod_cast hR
    let cnt : Ω₀ → Nat := fun x =>
      if x = x₀ then M - ∑ y ∈ Finset.univ.erase x₀, base y else base x
    have hsum_cnt : ∑ x : Ω₀, cnt x = M := by
      rw [← Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ x₀)]
      have hc0 : cnt x₀ = M - ∑ y ∈ Finset.univ.erase x₀, base y := by simp [cnt]
      have her : ∑ y ∈ Finset.univ.erase x₀, cnt y = ∑ y ∈ Finset.univ.erase x₀, base y :=
        Finset.sum_congr rfl fun y hy => by simp [cnt, Finset.ne_of_mem_erase hy]
      rw [hc0, her, Nat.sub_add_cancel hbase_le]
    let PM := empiricalDist M hM_pos cnt hsum_cnt
    have hdist_PM : dist PM.prob P₀.prob < ε := by
      rw [dist_pi_lt_iff hε]
      intro x
      rw [Real.dist_eq]
      by_cases hx : x = x₀
      · subst hx
        have hdiff_eq : PM.prob x₀ - P₀.prob x₀ =
            ∑ y ∈ Finset.univ.erase x₀, (P₀.prob y - PM.prob y) := by
          have h1 := PM.sum_one; have h2 := P₀.sum_one
          rw [← Finset.add_sum_erase Finset.univ PM.prob (Finset.mem_univ x₀)] at h1
          rw [← Finset.add_sum_erase Finset.univ P₀.prob (Finset.mem_univ x₀)] at h2
          rw [Finset.sum_sub_distrib]; linarith
        have hterm_b : ∀ y ∈ Finset.univ.erase x₀, |P₀.prob y - PM.prob y| ≤ 1 / (M : ℝ) := fun y hy => by
          have hne : y ≠ x₀ := Finset.ne_of_mem_erase hy
          have hcy : PM.prob y = (base y : ℝ) / (M : ℝ) := by simp [PM, empiricalDist, cnt, hne]
          rw [hcy]
          have hlo : (base y : ℝ) ≤ (M : ℝ) * P₀.prob y :=
            Nat.floor_le (mul_nonneg hM_R_pos.le (P₀.nonneg y))
          have hhi : (M : ℝ) * P₀.prob y < (base y : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [abs_le]; constructor
          · have : (0 : ℝ) ≤ P₀.prob y - (base y : ℝ) / (M : ℝ) := by
              rw [sub_nonneg, div_le_iff₀ hM_R_pos]; linarith
            linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
          · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM_R_pos]; linarith
        have habs_le : |PM.prob x₀ - P₀.prob x₀| ≤ ((Finset.univ.erase x₀).card : ℝ) * (1 / (M : ℝ)) := by
          rw [hdiff_eq]
          calc |∑ y ∈ Finset.univ.erase x₀, (P₀.prob y - PM.prob y)|
              ≤ ∑ y ∈ Finset.univ.erase x₀, |P₀.prob y - PM.prob y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y ∈ Finset.univ.erase x₀, (1 / (M : ℝ)) := Finset.sum_le_sum hterm_b
            _ = ((Finset.univ.erase x₀).card : ℝ) * (1 / (M : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((Finset.univ.erase x₀).card : ℝ) ≤ (A : ℝ) := by
          have : (Finset.univ.erase x₀).card ≤ Fintype.card Ω₀ :=
            Finset.card_le_univ (Finset.univ.erase x₀)
          exact_mod_cast this
        calc |PM.prob x₀ - P₀.prob x₀|
            ≤ ((Finset.univ.erase x₀).card : ℝ) * (1 / (M : ℝ)) := habs_le
          _ ≤ (A : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (A : ℝ) / (M : ℝ) := by ring
          _ < ε := hM_gt_Aε
      · have hcx : PM.prob x = (base x : ℝ) / (M : ℝ) := by simp [PM, empiricalDist, cnt, hx]
        rw [hcx]
        have hlo : (base x : ℝ) ≤ (M : ℝ) * P₀.prob x :=
          Nat.floor_le (mul_nonneg hM_R_pos.le (P₀.nonneg x))
        have hhi : (M : ℝ) * P₀.prob x < (base x : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1M : |(base x : ℝ) / (M : ℝ) - P₀.prob x| ≤ 1 / (M : ℝ) := by
          rw [abs_le]; constructor
          · have h1 : (M : ℝ) * P₀.prob x - 1 ≤ (base x : ℝ) := by linarith
            have h2 := div_le_div_of_nonneg_right h1 hM_R_pos.le
            have hsimp : ((M : ℝ) * P₀.prob x - 1) / (M : ℝ) = P₀.prob x - 1 / (M : ℝ) := by
              field_simp [hM_R_pos.ne']
            linarith
          · have : (base x : ℝ) / (M : ℝ) - P₀.prob x ≤ 0 := by
              rw [sub_nonpos, div_le_iff₀ hM_R_pos]; linarith
            linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
        have h1A : (1 : ℝ) / (M : ℝ) ≤ (A : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hA_pos) hM_R_pos.le
        linarith
    have hclose := hball PM.prob hdist_PM
    rw [hval_P0, Real.dist_eq] at hclose
    -- Evaluate `htc` at `(sys.Val, M, cnt)`!
    let margCount : (S : Finset (Fin n)) → (Fin n → Option sys.Val) → Nat := fun S v =>
      ∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
        (fun i => if i ∈ S then some (x i) else none) = v), cnt x
    have htc_M := htc sys.Val sys.instFintypeVal sys.instDecEqVal M hM_pos cnt hsum_cnt
    dsimp only at htc_M
    -- Upper bound `(1/M) log₂ |T_S| ≤ H(PM_S)` and error `≤ C_err * (k + 1) / 2^k < δ / 3`!
    have hlogM1 : Real.logb 2 (M + 1 : ℝ) ≤ (k + 1 : ℝ) := by
      have hle : (M + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1 : Nat) := by
        have : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
        exact_mod_cast this
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at h1
    have herr_lt : C_err * Real.logb 2 (M + 1 : ℝ) / (M : ℝ) < δ / 3 := by
      have h1 : C_err * Real.logb 2 (M + 1 : ℝ) / (M : ℝ) ≤ C_err * (k + 1 : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogM1 hC_nn) hM_R_pos.le
      have hk2_le : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have h2k_R : (k : ℝ) * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2k_ge_k2
      have hratio : (k + 1 : ℝ) / (M : ℝ) ≤ 2 / (k : ℝ) := by
        rw [div_le_div_iff₀ hM_R_pos hk_pos]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
      have hbound : C_err * (k + 1 : ℝ) / (M : ℝ) ≤ C_err * (2 / (k : ℝ)) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hratio hC_nn
      have h2k_lt : 2 * C_err / (k : ℝ) < δ / 3 := by
        rw [div_lt_iff₀ hk_pos]
        have hgt : 6 * (C_err + 1) / δ < (k : ℝ) := by linarith
        have hmul := (div_lt_iff₀ hδ).mp hgt
        linarith
      have hrew : C_err * (2 / (k : ℝ)) = 2 * C_err / (k : ℝ) := by ring
      linarith
    -- Also bound `|∑ c_S (log₂|T_S|/M - H(PM_S))| ≤ C_err * log₂(M + 1) / M < δ / 3`!
    let sysM : FiniteRVSystem n :=
      { Ω := Ω₀
        instFintypeΩ := inferInstance
        instDecEqΩ := inferInstance
        dist := PM
        Val := sys.Val
        instFintypeVal := inferInstance
        instDecEqVal := inferInstance
        rv := fun i x => x i }
    have hHM_eq : (∑ S : Finset (Fin n), c S * entVec sysM S) =
        ∑ S : Finset (Fin n), c S *
          (-(∑ v : Fin n → Option sys.Val,
            (∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
              (fun i => if i ∈ S then some (x i) else none) = v), PM.prob x) *
            Real.logb 2 (∑ x ∈ Finset.univ.filter (fun x : Ω₀ =>
              (fun i => if i ∈ S then some (x i) else none) = v), PM.prob x))) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1; unfold entVec shannonEntropy
      rw [Finset.sum_neg_distrib]; rfl
    have hdiff_tc :
        ∑ S : Finset (Fin n), c S * (Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ)) -
        ∑ S : Finset (Fin n), c S * entVec sysM S ≤
        C_err * Real.logb 2 (M + 1 : ℝ) / (M : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hC_exp : C_err * Real.logb 2 (M + 1 : ℝ) / (M : ℝ) =
          ∑ S : Finset (Fin n), |c S| *
            ((Fintype.card (Fin n → Option sys.Val) : ℝ) * Real.logb 2 (M + 1 : ℝ) / (M : ℝ)) := by
        dsimp only [C_err]; rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hC_exp]
      refine Finset.sum_le_sum fun S _ => ?_
      have hsumS : ∑ v : Fin n → Option sys.Val, margCount S v = M := by
        dsimp only [margCount]
        rw [Finset.sum_fiberwise_of_maps_to (g := fun x : Ω₀ =>
          fun i => if i ∈ S then some (x i) else none) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        exact hsum_cnt
      have hdist_eq : empiricalDist M hM_pos (margCount S) hsumS = pushforwardDist PM (sysM.proj S) := by
        refine finDist_ext fun v => ?_
        unfold FiniteRVSystem.proj
        simp [empiricalDist, pushforwardDist, PM, margCount, sysM, Finset.sum_div]
      have hsand := hrsv_typeClass_entropy_sandwich M hM_pos (margCount S) hsumS
      have hH_eq : shannonEntropy (empiricalDist M hM_pos (margCount S) hsumS) = entVec sysM S := by
        rw [hdist_eq]; rfl
      dsimp only at hsand
      rw [hH_eq] at hsand
      have hcard_pos : (0 : ℝ) < ((typeClass M (margCount S)).card : ℝ) := by
        have hpos_l : (0 : ℝ) < ((M + 1 : ℝ) ^ Fintype.card (Fin n → Option sys.Val))⁻¹ *
            (2 : ℝ) ^ ((M : ℝ) * entVec sysM S) :=
          mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _)
        linarith [hsand.1]
      have hlog_u : Real.logb 2 ((typeClass M (margCount S)).card : ℝ) ≤ (M : ℝ) * entVec sysM S := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos hsand.2
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hlog_l : -((Fintype.card (Fin n → Option sys.Val) : ℝ) * Real.logb 2 (M + 1 : ℝ)) +
          (M : ℝ) * entVec sysM S ≤ Real.logb 2 ((typeClass M (margCount S)).card : ℝ) := by
        have hpos_l : (0 : ℝ) < ((M + 1 : ℝ) ^ Fintype.card (Fin n → Option sys.Val))⁻¹ *
            (2 : ℝ) ^ ((M : ℝ) * entVec sysM S) :=
          mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _)
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_l hsand.1
        rw [Real.logb_mul (inv_ne_zero (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.logb_inv, Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hle
        linarith
      have hlogM1_nn : 0 ≤ Real.logb 2 (M + 1 : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ M + 1 by omega))
      have habs : |Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ) - entVec sysM S| ≤
          (Fintype.card (Fin n → Option sys.Val) : ℝ) * Real.logb 2 (M + 1 : ℝ) / (M : ℝ) := by
        rw [abs_le]; constructor
        · have h1 := div_le_div_of_nonneg_right (show -((Fintype.card (Fin n → Option sys.Val) : ℝ) *
              Real.logb 2 (M + 1 : ℝ)) ≤ Real.logb 2 ((typeClass M (margCount S)).card : ℝ) -
              (M : ℝ) * entVec sysM S by linarith) hM_R_pos.le
          rw [neg_div] at h1
          have h2 : (Real.logb 2 ((typeClass M (margCount S)).card : ℝ) - (M : ℝ) * entVec sysM S) / (M : ℝ) =
              Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ) - entVec sysM S := by
            field_simp [hM_R_pos.ne']
          linarith
        · have h1 : Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ) ≤ entVec sysM S := by
            have := div_le_div_of_nonneg_right hlog_u hM_R_pos.le
            rwa [mul_div_cancel_left₀ _ hM_R_pos.ne'] at this
          have h2 : 0 ≤ (Fintype.card (Fin n → Option sys.Val) : ℝ) * Real.logb 2 (M + 1 : ℝ) / (M : ℝ) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogM1_nn) hM_R_pos.le
          linarith
      calc c S * (Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ)) - c S * entVec sysM S
          = c S * (Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ) - entVec sysM S) := by ring
        _ ≤ |c S * (Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ) - entVec sysM S)| := le_abs_self _
        _ = |c S| * |Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ) - entVec sysM S| := abs_mul _ _
        _ ≤ |c S| * ((Fintype.card (Fin n → Option sys.Val) : ℝ) * Real.logb 2 (M + 1 : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have htc_rew : -(C_err * Real.logb 2 (M + 1 : ℝ) / (M : ℝ)) ≤
        ∑ S : Finset (Fin n), c S * (Real.logb 2 ((typeClass M (margCount S)).card : ℝ) / (M : ℝ)) := by
      have hC_exp : C_err * Real.logb 2 (M + 1 : ℝ) / (M : ℝ) =
          ∑ S : Finset (Fin n), |c S| *
            ((Fintype.card (Fin n → Option sys.Val) : ℝ) * Real.logb 2 (M + 1 : ℝ) / (M : ℝ)) := by
        dsimp only [C_err]; rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hC_exp]; exact htc_M
    rw [← hHM_eq] at hclose
    have hclose_u : (∑ S : Finset (Fin n), c S * entVec sysM S) < -δ + δ / 3 := by
      have := (abs_lt.mp hclose).2; linarith
    linarith

/-- **Full Strict Entropic & Representability Cone Hierarchy (`strict_entropic_cone_hierarchy`):**
For every `n ≥ 4`:
1. `LinearEntropicRegion n ⊊ GroupCharacterizableRegion n` (`L_n^{lin} ⊊ Υ_n`, separated by `S_5`);
2. `GroupCharacterizableRegion n ⊆ EntropicRegion n` (`Υ_n ⊆ Γ^*_n`, Chan–Yeung `'02`);
3. `EntropicRegion n ⊊ AlmostEntropicCone n` (`Γ^*_n ⊊ closure(Γ^*_n)`, separated by `(1/2) • h_{XOR3}`);
4. `AlmostEntropicCone n ⊊ PolymatroidCone n` (`closure(Γ^*_n) ⊊ Γ_n`, separated by `vamos4Vec`);
5. `SubspaceRankCone n ⊊ AlmostEntropicCone n` (`L_n ⊊ closure(Γ^*_n)`, separated by `S_5`). -/
theorem strict_entropic_cone_hierarchy {n : Nat} (hn : 4 ≤ n) :
    (LinearEntropicRegion n ⊆ GroupCharacterizableRegion n ∧
      ∃ h ∈ GroupCharacterizableRegion n, ¬ SubspaceRankCone n h ∧ h ∉ LinearEntropicRegion n) ∧
    (GroupCharacterizableRegion n ⊆ EntropicRegion n) ∧
    (EntropicRegion n ⊆ AlmostEntropicCone n ∧
      ∃ h ∈ AlmostEntropicCone n, h ∉ EntropicRegion n) ∧
    (AlmostEntropicCone n ⊆ PolymatroidCone n ∧
      ∃ h ∈ PolymatroidCone n, h ∉ AlmostEntropicCone n) ∧
    (∀ h, SubspaceRankCone n h → h ∈ AlmostEntropicCone n) := by
  let emb : Fin 4 → Fin n := fun i => ⟨i.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  -- Pad `s5Subgroups` to `Fin n` by assigning `⊤` to indices `j ≥ 4`.
  let s5PadSub : Fin n → Subgroup (Equiv.Perm (Fin 5)) := fun j =>
    if hj : j.1 < 4 then s5Subgroups ⟨j.1, hj⟩ else ⊤
  let s5Pad : EntropyVec n := groupEntVec (Equiv.Perm (Fin 5)) s5PadSub
  have hs5_mem : s5Pad ∈ GroupCharacterizableRegion n :=
    ⟨Equiv.Perm (Fin 5), inferInstance, inferInstance, s5PadSub, rfl⟩
  have hs5_pull : (fun S : Finset (Fin 4) => s5Pad (S.image emb)) = s5GroupEntVec := by
    funext S; unfold s5Pad s5GroupEntVec groupEntVec
    have hK : (⨅ j ∈ S.image emb, s5PadSub j) = (⨅ i ∈ S, s5Subgroups i) := by
      apply le_antisymm
      · refine le_iInf₂ fun i hi => ?_
        have hmem : emb i ∈ S.image emb := Finset.mem_image_of_mem emb hi
        have h1 := iInf₂_le (f := fun j (_ : j ∈ S.image emb) => s5PadSub j) (emb i) hmem
        simpa [s5PadSub, emb, i.isLt] using h1
      · refine le_iInf₂ fun j hj => ?_
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        have h1 := iInf₂_le (f := fun i (_ : i ∈ S) => s5Subgroups i) i hi
        simpa [s5PadSub, emb, i.isLt] using h1
    dsimp only; rw [hK]
  -- Pad a non-almost-entropic `4`-variable polymatroid from `hMix_separates_matusA 1` to `Fin n`!
  let hsep4 : EntropyVec 4 := hMix 1
  obtain ⟨hsep4_pm, _, hsep4_neg, _⟩ := hMix_separates_matusA 1
  let vamosPad : EntropyVec n := fun S =>
    hsep4 (Finset.univ.filter fun i : Fin 4 => emb i ∈ S)
  have hvamos_pm : vamosPad ∈ PolymatroidCone n := by
    refine
      { empty_eq := by unfold vamosPad; simpa using hsep4_pm.empty_eq
        mono := fun hST => by
          refine hsep4_pm.mono fun i hi => ?_
          rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ i, hST hi.2⟩
        submod := fun S T => by
          have hu : (Finset.univ.filter fun i : Fin 4 => emb i ∈ S ∪ T) =
              (Finset.univ.filter fun i : Fin 4 => emb i ∈ S) ∪
              (Finset.univ.filter fun i : Fin 4 => emb i ∈ T) := by
            ext i; simp [Finset.mem_union]
          have hi : (Finset.univ.filter fun i : Fin 4 => emb i ∈ S ∩ T) =
              (Finset.univ.filter fun i : Fin 4 => emb i ∈ S) ∩
              (Finset.univ.filter fun i : Fin 4 => emb i ∈ T) := by
            ext i; simp [Finset.mem_inter]
          unfold vamosPad; rw [hu, hi]
          exact hsep4_pm.submod _ _ }
  have hvamos_not : vamosPad ∉ AlmostEntropicCone n := by
    intro halm
    have hpb : pullbackVec vamosPad (fun i => {emb i}) ∈ AlmostEntropicCone 4 :=
      pullback_mem_almostEntropic halm (fun i => {emb i})
    have heq : pullbackVec vamosPad (fun i => {emb i}) = hsep4 := by
      funext S; unfold pullbackVec vamosPad
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_singleton]
      exact ⟨fun ⟨j, hj, hjeq⟩ => hemb_inj hjeq.symm ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    rw [heq] at hpb
    have hm2 := matusA_ineq_almostEntropic 2 hpb {0} {1} {2} {3}
    linarith
  have hs5_notL : ¬ SubspaceRankCone n s5Pad := fun hL =>
    s5_groupEntVec_violates_ingleton.2.2.2 (hs5_pull ▸ subspaceRankCone_pullback_map emb hL)
  refine ⟨⟨fun _ hh => linearEntropic_subset_groupCharacterizable hh,
      ⟨s5Pad, hs5_mem, hs5_notL, fun hlin => hs5_notL (linearEntropic_subset_subspaceRankCone hlin)⟩⟩,
    fun _ hh => groupCharacterizable_subset_entropic hh,
    ⟨entropicRegion_subset_almostEntropic n,
      half_xor3_separates_entropic_from_almostEntropic (by omega)⟩,
    ⟨almostEntropic_subset_polymatroid n,
      ⟨vamosPad, hvamos_pm, hvamos_not⟩⟩,
    fun _ hh => subspaceRankCone_subset_almostEntropic hh⟩

end KacedRomashchenkoHRSVAndHierarchy

end PNP.GroupEntropyAndSubspaceRankHierarchyCore

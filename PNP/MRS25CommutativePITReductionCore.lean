/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRS25HomogenizationCore
import PNP.MRS25NonAssocAlgebraCore
import PNP.KS01IsolatingWeightCore
import PNP.AFSSV16InterleavingAndReadKPIT

/-!
# Set-Multilinearization Reduction & Unknown-Degree Guards (`MRS25`)

This module formalizes the Section 4.2 set-multilinearization reduction and unknown-degree
guards of Mukhopadhyay, Ramya, and Shastri (*APPROX/RANDOM 2025*), downstream of
`PNP.MRS25HomogenizationCore`:

1. **Set-Multilinearization (`Lemmas 16, 17, 19, 20`, `Claim 18`, `[MRS25-E3]`, `Section 3`):**
   - Implements `setMultilinearComm` and `setMultilinearNonComm` (`size ≤ 3 * d^4 * s`,
     `prodDepth ≤ Δ`), proves `Claim 18` (`IsUnambiguous`) via `lemma8_labelTree_eq_of_yield_levels`
     and `kraftRat_treeLevels_eq_one`, exposes the literal `[MRS25-E3]` `L1313` collision witness
     (`mrs25_e3_l1313_collision_witness`), and handles unknown degree `0 ≤ deg(f) ≤ d` via
     `1 ≤ d' ≤ d` union plus the all-`0` scalar probe.
2. **Unknown-Degree Non-Associative Reduction & `[MRS25-E3/E4]` Guards:**
   - Proves unknown-degree `0 ≤ deg(f) ≤ d` equivalence (`1 ≤ d' ≤ d` union + constant-`0`
     probe) for both `setMultilinearComm` (`(2 : F) ≠ 0`) and `setMultilinearNonComm` (arbitrary
     `[Field F]`), and establishes `[MRS25-E4]` `1`-indexed strictly positive monomial weight
     guarantees for downstream `Definition 7 / Theorem 22 / Claim 23 / Lemma 24` in
     `PNP.MRS25BlackBoxAndWhiteBoxPITTheorem`.
-/

set_option autoImplicit false

namespace PNP.MRS25CommutativePITReductionCore

open scoped BigOperators
open PNP.MRS25HomogenizationCore
open PNP.MRS25NonAssocAlgebraCore
open PNP.FLOS20NonAssocHankelRankCore
open PNP.RestrictedParseTreeNCCircuitPITCore
open PNP.Nisan91NonCommABPCore
open PNP.IdealProofSystem
open PNP.KS01IsolatingWeightCore
open PNP.AFSSV16InterleavingAndReadKPIT

/-! ## Section 3: Set-Multilinearization (`Lemmas 16, 17, 19, 20`, `Claim 18`, `[MRS25-E3]`) -/

/-- Shifted `LabelTree` over `Z`-variables (`zVarIdx i ⟨k₁ + t, _⟩ ⟨k₂ + lvl - 1, _⟩`). -/
def zShiftLabelTree {n d : Nat} : (t : LabelTree (Fin n)) →
    (k₁ k₂ : Nat) → k₁ + t.deg ≤ d → k₂ + treeDepth t ≤ d →
    LabelTree (Fin (n * d * d))
  | .leaf i, k₁, k₂, h₁, h₂ =>
      .leaf (zVarIdx i ⟨k₁, by simp only [LabelTree.deg] at h₁; omega⟩
        ⟨k₂, by simp only [treeDepth] at h₂; omega⟩)
  | .node l r, k₁, k₂, h₁, h₂ =>
      .node (zShiftLabelTree l k₁ (k₂ + 1)
          (by simp only [LabelTree.deg] at h₁; omega)
          (by simp only [treeDepth] at h₂; have := le_max_left (treeDepth l) (treeDepth r); omega))
        (zShiftLabelTree r (k₁ + l.deg) (k₂ + 1)
          (by simp only [LabelTree.deg] at h₁; omega)
          (by simp only [treeDepth] at h₂; have := le_max_right (treeDepth l) (treeDepth r); omega))

/-- `zShiftLabelTree` preserves degree (`LabelTree.deg`). -/
@[simp] theorem zShiftLabelTree_deg {n d : Nat} : ∀ (t : LabelTree (Fin n)) (k₁ k₂ : Nat)
    (h₁ : k₁ + t.deg ≤ d) (h₂ : k₂ + treeDepth t ≤ d),
    (zShiftLabelTree t k₁ k₂ h₁ h₂).deg = t.deg
  | .leaf _, _, _, _, _ => rfl
  | .node l r, k₁, k₂, h₁, h₂ => by
      simp only [zShiftLabelTree, LabelTree.deg, zShiftLabelTree_deg l, zShiftLabelTree_deg r]

private def zShiftedVar {n : Nat} (d : Nat) (t : LabelTree (Fin n)) (k₁ k₂ : Nat)
    (h₁ : k₁ + t.deg ≤ d) (h₂ : k₂ + treeDepth t ≤ d) (u : Fin t.deg) : Fin (n * d * d) :=
  @zVarIdx n d (treeVarAt t u) ⟨k₁ + u.val, by have := u.isLt; omega⟩
    ⟨k₂ + treeLevelAt t u - 1, by
      have hb1 := (treeLevelAt_bounds t u).1; have hb2 := (treeLevelAt_bounds t u).2; omega⟩

/-- Shifted `Z`-monomial exponent vector for `Claim 18` (`(k₁, k₂)`-shifted parse trees). -/
noncomputable def zMonomShiftExp {n d : Nat} (t : LabelTree (Fin n)) (k₁ k₂ : Nat)
    (h₁ : k₁ + t.deg ≤ d) (h₂ : k₂ + treeDepth t ≤ d) : Fin (n * d * d) →₀ Nat :=
  ∑ u : Fin t.deg, Finsupp.single (zShiftedVar d t k₁ k₂ h₁ h₂ u) 1

private theorem commTreeMonom_zShiftLabelTree {n d : Nat} :
    ∀ (t : LabelTree (Fin n)) (k₁ k₂ : Nat) (h₁ : k₁ + t.deg ≤ d) (h₂ : k₂ + treeDepth t ≤ d),
      commTreeMonom (Quotient.mk (commTreeSetoid (Fin (n * d * d)))
        (zShiftLabelTree t k₁ k₂ h₁ h₂)) = zMonomShiftExp t k₁ k₂ h₁ h₂
  | .leaf i, k₁, k₂, h₁, h₂ => by
      unfold zMonomShiftExp
      have hL : commTreeMonom (Quotient.mk (commTreeSetoid (Fin (n * d * d)))
          (zShiftLabelTree (.leaf i) k₁ k₂ h₁ h₂)) =
          Finsupp.single (@zVarIdx n d i ⟨k₁, by simp only [LabelTree.deg] at h₁; omega⟩
            ⟨k₂, by simp only [treeDepth] at h₂; omega⟩) 1 := rfl
      let u0 : Fin (LabelTree.leaf i).deg := ⟨0, by simp [LabelTree.deg]⟩
      have hR : (∑ u : Fin (LabelTree.leaf i).deg,
          Finsupp.single (zShiftedVar d (.leaf i) k₁ k₂ h₁ h₂ u) 1) =
          Finsupp.single (zShiftedVar d (.leaf i) k₁ k₂ h₁ h₂ u0) 1 :=
        Finset.sum_eq_single u0 (fun u _ hu => absurd (Fin.ext (by
          have := u.isLt; change u.val < 1 at this; change u.val = 0; omega)) hu)
          (fun h => absurd (Finset.mem_univ _) h)
      rw [hL, hR]; apply congrArg (fun x => Finsupp.single x 1); dsimp only [zShiftedVar]
      have hvar : treeVarAt (.leaf i) u0 = i := by simp [treeVarAt, LabelTree.yield]
      have hlvl : (⟨k₂ + treeLevelAt (.leaf i) u0 - 1,
          by have := treeLevelAt_bounds (.leaf i) u0; omega⟩ : Fin d) =
          ⟨k₂, by simp only [treeDepth] at h₂; omega⟩ := Fin.ext (by simp [treeLevelAt, treeLevels])
      rw [hvar, hlvl]; rfl
  | .node l r, k₁, k₂, h₁, h₂ => by
      have hnl : commTreeMonom (Quotient.mk (commTreeSetoid (Fin (n * d * d)))
          (zShiftLabelTree (.node l r) k₁ k₂ h₁ h₂)) =
          commTreeMonom (Quotient.mk (commTreeSetoid (Fin (n * d * d)))
            (zShiftLabelTree l k₁ (k₂ + 1) _ _)) +
          commTreeMonom (Quotient.mk (commTreeSetoid (Fin (n * d * d)))
            (zShiftLabelTree r (k₁ + l.deg) (k₂ + 1) _ _)) := rfl
      rw [hnl, commTreeMonom_zShiftLabelTree l, commTreeMonom_zShiftLabelTree r]
      unfold zMonomShiftExp zShiftedVar
      let e : Fin l.deg ⊕ Fin r.deg ≃ Fin (LabelTree.node l r).deg :=
        finSumFinEquiv.trans (Fin.castOrderIso rfl).toEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;> congr 1
      · have hidx : (⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ :
            Fin (LabelTree.node l r).deg) = e (Sum.inl u) := Fin.ext rfl
        congr 1
        · rw [← hidx, treeVarAt_node_left]
        · exact Fin.ext (by
            have hb := treeLevelAt_bounds l u
            have hlv : treeLevelAt (l.node r) (e (Sum.inl u)) = treeLevelAt l u + 1 := by
              rw [← hidx, treeLevelAt_node_left]
            change (k₂ + 1) + treeLevelAt l u - 1 = k₂ + treeLevelAt (l.node r) (e (Sum.inl u)) - 1
            rw [hlv]; omega)
      · have hev : (e (Sum.inr u)).val = l.deg + u.val := rfl
        have hidx : (⟨l.deg + u.val, Nat.add_lt_add_left u.isLt l.deg⟩ :
            Fin (LabelTree.node l r).deg) = e (Sum.inr u) := Fin.ext rfl
        congr 1
        · rw [← hidx, treeVarAt_node_right]
        · exact Fin.ext (by change (k₁ + l.deg) + u.val = k₁ + (e (Sum.inr u)).val; rw [hev]; omega)
        · exact Fin.ext (by
            have hb := treeLevelAt_bounds r u
            have hlv : treeLevelAt (l.node r) (e (Sum.inr u)) = treeLevelAt r u + 1 := by
              rw [← hidx, treeLevelAt_node_right]
            change (k₂ + 1) + treeLevelAt r u - 1 = k₂ + treeLevelAt (l.node r) (e (Sum.inr u)) - 1
            rw [hlv]; omega)

private theorem zVarIdx_j_mod {n d : Nat} (i : Fin n) (j k : Fin d) :
    ((zVarIdx i j k).val / d) % d = j.val := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt; dsimp only [zVarIdx]
  rw [show i.val * (d * d) + j.val * d + k.val = d * (i.val * d + j.val) + k.val by ring,
    Nat.mul_add_div hd, Nat.div_eq_of_lt k.isLt, Nat.add_zero,
    Nat.mul_comm i.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem zVarIdx_k_mod {n d : Nat} (i : Fin n) (j k : Fin d) :
    (zVarIdx i j k).val % d = k.val := by
  dsimp only [zVarIdx]
  rw [show i.val * (d * d) + j.val * d + k.val = k.val + d * (i.val * d + j.val) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]

private theorem sum_pow_treeLevelAt_eq_one_half {n : Nat} : ∀ (t : LabelTree (Fin n)),
    (∑ u : Fin t.deg, (1 / 2 : ℚ) ^ (treeLevelAt t u)) = (1 / 2 : ℚ)
  | .leaf x => by
      let u0 : Fin (LabelTree.leaf x).deg := ⟨0, by simp [LabelTree.deg]⟩
      rw [Finset.sum_eq_single u0]
      · simp [treeLevelAt, treeLevels]
      · intro u _ hu; exact absurd (Fin.ext (by
          have := u.isLt; change u.val < 1 at this; change u.val = 0; omega)) hu
      · intro h; exact absurd (Finset.mem_univ _) h
  | .node l r => by
      let e : Fin l.deg ⊕ Fin r.deg ≃ Fin (LabelTree.node l r).deg :=
        finSumFinEquiv.trans (Fin.castOrderIso rfl).toEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hl : (∑ u : Fin l.deg, (1 / 2 : ℚ) ^ (treeLevelAt (.node l r) (e (Sum.inl u)))) =
          (1 / 2 : ℚ) * (∑ u : Fin l.deg, (1 / 2 : ℚ) ^ (treeLevelAt l u)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        have hidx : (⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ :
            Fin (LabelTree.node l r).deg) = e (Sum.inl u) := Fin.ext rfl
        rw [← hidx, treeLevelAt_node_left, pow_succ']
      have hr : (∑ v : Fin r.deg, (1 / 2 : ℚ) ^ (treeLevelAt (.node l r) (e (Sum.inr v)))) =
          (1 / 2 : ℚ) * (∑ v : Fin r.deg, (1 / 2 : ℚ) ^ (treeLevelAt r v)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        have hidx : (⟨l.deg + v.val, Nat.add_lt_add_left v.isLt l.deg⟩ :
            Fin (LabelTree.node l r).deg) = e (Sum.inr v) := Fin.ext rfl
        rw [← hidx, treeLevelAt_node_right, pow_succ']
      rw [hl, hr, sum_pow_treeLevelAt_eq_one_half l, sum_pow_treeLevelAt_eq_one_half r]; norm_num

private theorem finset_sum_finsupp_sum {ι α R : Type} [AddCommMonoid R]
    (s : Finset ι) (g : ι → α →₀ Nat) (f : α → Nat → R) (hf0 : ∀ a, f a 0 = 0)
    (hfa : ∀ a b c, f a (b + c) = f a b + f a c) :
    (∑ i ∈ s, g i).sum f = ∑ i ∈ s, (g i).sum f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' hf0 hfa, ih]

/-- **Kraft-uniqueness of `(k₁, k₂)`-shifted tree monomials (`zMonomShiftExp_inj`):**
If `zMonomShiftExp t₁ k₁₁ k₂₁ = zMonomShiftExp t₂ k₁₂ k₂₂`, then `k₁₁ = k₁₂`, `k₂₁ = k₂₂`, and `t₁ = t₂`. -/
theorem zMonomShiftExp_inj {n d : Nat} {t₁ t₂ : LabelTree (Fin n)}
    {k₁₁ k₂₁ k₁₂ k₂₂ : Nat} (h₁₁ : k₁₁ + t₁.deg ≤ d) (h₂₁ : k₂₁ + treeDepth t₁ ≤ d)
    (h₁₂ : k₁₂ + t₂.deg ≤ d) (h₂₂ : k₂₂ + treeDepth t₂ ≤ d)
    (heq : zMonomShiftExp t₁ k₁₁ k₂₁ h₁₁ h₂₁ = zMonomShiftExp t₂ k₁₂ k₂₂ h₁₂ h₂₂) :
    k₁₁ = k₁₂ ∧ k₂₁ = k₂₂ ∧ t₁ = t₂ := by
  have hval : ∀ (t : LabelTree (Fin n)) (k₁ k₂ : Nat) (h₁ : k₁ + t.deg ≤ d)
      (h₂ : k₂ + treeDepth t ≤ d) (u : Fin t.deg),
      zMonomShiftExp t k₁ k₂ h₁ h₂ (zShiftedVar d t k₁ k₂ h₁ h₂ u) = 1 := by
    intro t k₁ k₂ h₁ h₂ u; unfold zMonomShiftExp
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; split_ifs with h
      · exact absurd (Fin.ext (by have hv := congrArg Fin.val (zVarIdx_injective h).2.1; dsimp only at hv; omega)) hvu
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmem_idx : ∀ (t : LabelTree (Fin n)) (k₁ k₂ : Nat) (h₁ : k₁ + t.deg ≤ d)
      (h₂ : k₂ + treeDepth t ≤ d) (idx : Fin (n * d * d)),
      zMonomShiftExp t k₁ k₂ h₁ h₂ idx ≠ 0 → ∃ u : Fin t.deg, idx = zShiftedVar d t k₁ k₂ h₁ h₂ u := by
    intro t k₁ k₂ h₁ h₂ idx hnz; by_contra hnone; push Not at hnone
    apply hnz; unfold zMonomShiftExp; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_zero fun u _ => ite_eq_right_iff.mpr fun h => absurd h.symm (hnone u)
  have hk₁_le : ∀ {ta tb : LabelTree (Fin n)} {ka₁ ka₂ kb₁ kb₂ : Nat}
      (ha₁ : ka₁ + ta.deg ≤ d) (ha₂ : ka₂ + treeDepth ta ≤ d)
      (hb₁ : kb₁ + tb.deg ≤ d) (hb₂ : kb₂ + treeDepth tb ≤ d),
      zMonomShiftExp ta ka₁ ka₂ ha₁ ha₂ = zMonomShiftExp tb kb₁ kb₂ hb₁ hb₂ → kb₁ ≤ ka₁ := by
    intro ta tb ka₁ ka₂ kb₁ kb₂ ha₁ ha₂ hb₁ hb₂ h; let u0 : Fin ta.deg := ⟨0, ta.one_le_deg⟩
    obtain ⟨v, hv⟩ := hmem_idx tb kb₁ kb₂ hb₁ hb₂ _ (by rw [← h, hval ta ka₁ ka₂ ha₁ ha₂ u0]; exact one_ne_zero)
    have hj := congrArg (fun x : Fin (n * d * d) => (x.val / d) % d) hv
    dsimp only [zShiftedVar] at hj; rw [zVarIdx_j_mod, zVarIdx_j_mod] at hj; dsimp only [u0] at hj; omega
  have hk₁ : k₁₁ = k₁₂ := Nat.le_antisymm (hk₁_le h₁₂ h₂₂ h₁₁ h₂₁ heq.symm) (hk₁_le h₁₁ h₂₁ h₁₂ h₂₂ heq)
  have hkraft : ∀ (t : LabelTree (Fin n)) (k₁ k₂ : Nat) (h₁ : k₁ + t.deg ≤ d) (h₂ : k₂ + treeDepth t ≤ d),
      (zMonomShiftExp t k₁ k₂ h₁ h₂).sum (fun idx c => (c : ℚ) * (1 / 2 : ℚ) ^ (idx.val % d + 1)) =
        (1 / 2 : ℚ) ^ (k₂ + 1) := fun t k₁ k₂ h₁ h₂ => by
    unfold zMonomShiftExp; rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ a b => by simp; ring)]
    have hterm : (∑ u : Fin t.deg, (Finsupp.single (zShiftedVar d t k₁ k₂ h₁ h₂ u) (1 : Nat)).sum
        fun idx c => (c : ℚ) * (1 / 2 : ℚ) ^ (idx.val % d + 1)) =
        (1 / 2 : ℚ) ^ k₂ * ∑ u : Fin t.deg, (1 / 2 : ℚ) ^ (treeLevelAt t u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finsupp.sum_single_index (by simp)]; simp only [Nat.cast_one, one_mul]
      dsimp only [zShiftedVar]; rw [zVarIdx_k_mod]; have hb := treeLevelAt_bounds t u
      rw [show (k₂ + treeLevelAt t u - 1) + 1 = k₂ + treeLevelAt t u by omega, pow_add]
    rw [hterm, sum_pow_treeLevelAt_eq_one_half t]; ring
  have hk₂ : k₂₁ = k₂₂ := by
    have hpow : (1 / 2 : ℚ) ^ (k₂₁ + 1) = (1 / 2 : ℚ) ^ (k₂₂ + 1) := by
      rw [← hkraft t₁ k₁₁ k₂₁ h₁₁ h₂₁, ← hkraft t₂ k₁₂ k₂₂ h₁₂ h₂₂, heq]
    by_contra hne; rcases lt_or_gt_of_ne hne with hab | hba
    · exact absurd hpow (ne_of_gt (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_lt_succ hab)))
    · exact absurd hpow.symm (ne_of_gt (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_lt_succ hba)))
  subst hk₁; subst hk₂
  have hdeg_sum : ∀ (t : LabelTree (Fin n)) (k₁ k₂ : Nat) (h₁ : k₁ + t.deg ≤ d)
      (h₂ : k₂ + treeDepth t ≤ d), (zMonomShiftExp t k₁ k₂ h₁ h₂).sum (fun _ c => c) = t.deg :=
    fun t k₁ k₂ h₁ h₂ => by
      unfold zMonomShiftExp; rw [finset_sum_finsupp_sum _ _ _ (fun _ => rfl) (fun _ _ _ => rfl)]; simp
  have hdeg_eq : t₁.deg = t₂.deg := by
    have := congrArg (fun f : Fin (n * d * d) →₀ Nat => f.sum fun _ v => v) heq
    rwa [hdeg_sum t₁ k₁₁ k₂₁ h₁₁ h₂₁, hdeg_sum t₂ k₁₁ k₂₁ h₁₂ h₂₂] at this
  have hmem_at : ∀ u : Fin t₁.deg,
      ∃ v : Fin t₂.deg, zShiftedVar d t₁ k₁₁ k₂₁ h₁₁ h₂₁ u = zShiftedVar d t₂ k₁₁ k₂₁ h₁₂ h₂₂ v := fun u =>
    hmem_idx t₂ k₁₁ k₂₁ h₁₂ h₂₂ _ (by rw [← heq, hval]; exact one_ne_zero)
  have hy : t₁.yield = t₂.yield := by
    apply List.ext_getElem (by simp [LabelTree.yield_length, hdeg_eq])
    intro i hi1 _; rw [LabelTree.yield_length] at hi1; obtain ⟨v, hv⟩ := hmem_at ⟨i, hi1⟩
    have hinj := zVarIdx_injective hv
    have hidx : i = v.val := by have := congrArg Fin.val hinj.2.1; dsimp only at this; omega
    subst hidx; exact hinj.1
  have hl : treeLevels t₁ = treeLevels t₂ := by
    apply List.ext_getElem (by simp [treeLevels_length, hdeg_eq])
    intro i hi1 _; rw [treeLevels_length] at hi1; obtain ⟨v, hv⟩ := hmem_at ⟨i, hi1⟩
    have hinj := zVarIdx_injective hv
    have hidx : i = v.val := by have := congrArg Fin.val hinj.2.1; dsimp only at this; omega
    subst hidx; have hlv := congrArg Fin.val hinj.2.2
    have hb1 := treeLevelAt_bounds t₁ ⟨v.val, hi1⟩; have hb2 := treeLevelAt_bounds t₂ v
    change treeLevelAt t₁ ⟨v.val, hi1⟩ = treeLevelAt t₂ v; dsimp only at hlv; omega
  exact ⟨rfl, rfl, lemma8_labelTree_eq_of_yield_levels hy hl⟩

/-- Set-multilinear evaluation map `evalPhiPoly` sending a homogeneous `NonAssocPoly` to its
`(r, c, k)` entry in `C'_d(F[Z])` (`commMode = true`) or `A'_d(F[Z])` (`commMode = false`). -/
noncomputable def evalPhiPoly {F : Type} [CommSemiring F] {n d : Nat} (commMode : Bool)
    (p : NonAssocPoly F n) (r c : Fin (d + 1)) (k : Fin d) : MvPolynomial (Fin (n * d * d)) F :=
  p.2.sum fun t coeff => MvPolynomial.C coeff *
    (if commMode then phiCommTree F n d t r c k else phiNonCommTree F n d t r c k)

private theorem evalPhiPoly_zero_eq {F : Type} [CommSemiring F] {n d : Nat} (commMode : Bool)
    (r c : Fin (d + 1)) (k : Fin d) :
    evalPhiPoly commMode (NonAssocPoly.const (0 : F) : NonAssocPoly F n) r c k = 0 := by
  simp [evalPhiPoly, NonAssocPoly.const]

private theorem evalPhiPoly_var {F : Type} [CommSemiring F] {n d : Nat} (commMode : Bool)
    (i : Fin n) (r : Fin d) (k : Fin d) :
    evalPhiPoly commMode (NonAssocPoly.var i : NonAssocPoly F n) ⟨r.val, by omega⟩
      ⟨r.val + 1, by omega⟩ k = MvPolynomial.X (zVarIdx i r k) := by
  unfold evalPhiPoly NonAssocPoly.var
  rw [Finsupp.sum_single_index (by simp)]; simp only [map_one, one_mul]
  cases commMode <;> simp [phiCommTree, phiNonCommTree, zBasisMatrix, r.isLt]

private theorem evalPhiPoly_lin {F : Type} [CommSemiring F] {n d : Nat} (commMode : Bool)
    (c₁ c₂ : F) (pA pB : NonAssocPoly F n) (r c : Fin (d + 1)) (k : Fin d) :
    evalPhiPoly commMode (NonAssocPoly.add (NonAssocPoly.smul c₁ pA) (NonAssocPoly.smul c₂ pB))
      r c k = c₁ • evalPhiPoly commMode pA r c k + c₂ • evalPhiPoly commMode pB r c k := by
  unfold evalPhiPoly NonAssocPoly.add NonAssocPoly.smul
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by cases commMode <;> simp [map_add, add_mul])]
  have hsmul : ∀ (a : F) (p : NonAssocPoly F n),
      (∑ x ∈ (a • p.2).support, MvPolynomial.C ((a • p.2) x) *
        (if commMode then phiCommTree F n d x r c k else phiNonCommTree F n d x r c k)) =
      a • ∑ x ∈ p.2.support, MvPolynomial.C (p.2 x) *
        (if commMode then phiCommTree F n d x r c k else phiNonCommTree F n d x r c k) := fun a p => by
    rw [Finset.smul_sum, Finset.sum_subset Finsupp.support_smul]
    · simp [Algebra.smul_def, mul_assoc]
    · intro x _ hx; simp [show a * p.2 x = 0 by
        simpa [Finsupp.smul_apply, smul_eq_mul] using Finsupp.notMem_support_iff.mp hx]
  simp only [Finsupp.sum, hsmul]

private theorem phiNonCommTree_zero_m {F : Type} [CommSemiring F] {n d : Nat}
    (l : LabelTree (Fin n)) (r m : Fin (d + 1)) (k' : Fin d) (hne : m.val ≠ r.val + l.deg) :
    phiNonCommTree F n d l r m k' = 0 := by
  rw [claim11_phiNonComm_entry]; split_ifs with hcond
  · exact absurd hcond.1 hne
  · rfl

private theorem phiCommTree_zero_m {F : Type} [CommSemiring F] {n d : Nat}
    (l : LabelTree (Fin n)) (r m : Fin (d + 1)) (k' : Fin d) (hne : m.val ≠ r.val + l.deg) :
    phiCommTree F n d l r m k' = 0 := by
  rw [claim13_phiComm_entry, Finset.sum_eq_zero]
  · simp
  · intro t' _; exact phiNonCommTree_zero_m t'.1 r m k' (t'.2.symm ▸ hne)

private theorem phiNonCommTree_node_deg {F : Type} [CommSemiring F] {n d : Nat}
    {l r' : LabelTree (Fin n)} (r : Fin d) (da db : Nat) (hl : l.deg = da)
    (hr : r.val + (da + db) ≤ d) {k : Fin d} (hk : k.val + 1 < d) :
    phiNonCommTree F n d (.node l r') ⟨r.val, by omega⟩ ⟨r.val + (da + db), by omega⟩ k =
      phiNonCommTree F n d l ⟨r.val, by omega⟩ ⟨r.val + da, by omega⟩ ⟨k.val + 1, hk⟩ *
      phiNonCommTree F n d r' ⟨r.val + da, by omega⟩ ⟨r.val + (da + db), by omega⟩ ⟨k.val + 1, hk⟩ := by
  let m₀ : Fin (d + 1) := ⟨r.val + da, by omega⟩
  change aPrimeMul (phiNonCommTree F n d l) (phiNonCommTree F n d r')
    ⟨r.val, by omega⟩ ⟨r.val + (da + db), by omega⟩ k = _
  dsimp only [aPrimeMul]; simp only [hk, ↓reduceDIte]
  rw [Finset.sum_eq_single m₀]
  · intro m _ hne
    rw [phiNonCommTree_zero_m l _ m _ (fun heq => hne (Fin.ext (by
      change m.val = r.val + da; dsimp only at heq; rw [← hl]; exact heq))), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem phiCommTree_node_deg {F : Type} [CommSemiring F] {n d : Nat}
    {l r' : LabelTree (Fin n)} (r : Fin d) (da db : Nat) (hl : l.deg = da) (hr' : r'.deg = db)
    (hr : r.val + (da + db) ≤ d) {k : Fin d} (hk : k.val + 1 < d) :
    phiCommTree F n d (.node l r') ⟨r.val, by omega⟩ ⟨r.val + (da + db), by omega⟩ k =
      phiCommTree F n d l ⟨r.val, by omega⟩ ⟨r.val + da, by omega⟩ ⟨k.val + 1, hk⟩ *
      phiCommTree F n d r' ⟨r.val + da, by omega⟩ ⟨r.val + (da + db), by omega⟩ ⟨k.val + 1, hk⟩ +
      phiCommTree F n d r' ⟨r.val, by omega⟩ ⟨r.val + db, by omega⟩ ⟨k.val + 1, hk⟩ *
      phiCommTree F n d l ⟨r.val + db, by omega⟩ ⟨r.val + (da + db), by omega⟩ ⟨k.val + 1, hk⟩ := by
  let m₁ : Fin (d + 1) := ⟨r.val + da, by omega⟩
  let m₂ : Fin (d + 1) := ⟨r.val + db, by omega⟩
  change cPrimeMul (phiCommTree F n d l) (phiCommTree F n d r')
    ⟨r.val, by omega⟩ ⟨r.val + (da + db), by omega⟩ k = _
  dsimp only [cPrimeMul, aPrimeMul]; simp only [hk, ↓reduceDIte]; congr 1
  · rw [Finset.sum_eq_single m₁]
    · intro m _ hne
      rw [phiCommTree_zero_m l _ m _ (fun heq => hne (Fin.ext (by
        change m.val = r.val + da; dsimp only at heq; rw [← hl]; exact heq))), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single m₂]
    · intro m _ hne
      rw [phiCommTree_zero_m r' _ m _ (fun heq => hne (Fin.ext (by
        change m.val = r.val + db; dsimp only at heq; rw [← hr']; exact heq))), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem evalPhiPoly_mul {F : Type} [CommSemiring F] {n d : Nat} (commMode : Bool)
    {pA pB : NonAssocPoly F n} (ha0 : pA.1 = 0) (hb0 : pB.1 = 0)
    {da db : Nat} (hda : ∀ l ∈ pA.2.support, l.deg = da)
    (hdb : ∀ r' ∈ pB.2.support, r'.deg = db)
    (r : Fin d) (hr : r.val + (da + db) ≤ d) (ha1 : 1 ≤ da) (hb1 : 1 ≤ db) (k : Fin d) :
    evalPhiPoly commMode (NonAssocPoly.mul pA pB) ⟨r.val, by omega⟩
      ⟨r.val + (da + db), by omega⟩ k =
      if hk : k.val + 1 < d then
        let k' : Fin d := ⟨k.val + 1, hk⟩; let r₁ : Fin d := ⟨r.val + da, by omega⟩
        let t₁ := evalPhiPoly commMode pA ⟨r.val, by omega⟩ ⟨r₁.val, by omega⟩ k' *
          evalPhiPoly commMode pB ⟨r₁.val, by omega⟩ ⟨r.val + (da + db), by omega⟩ k'
        if commMode then
          let r₂ : Fin d := ⟨r.val + db, by omega⟩
          t₁ + evalPhiPoly commMode pB ⟨r.val, by omega⟩ ⟨r₂.val, by omega⟩ k' *
            evalPhiPoly commMode pA ⟨r₂.val, by omega⟩ ⟨r.val + (da + db), by omega⟩ k'
        else t₁
      else 0 := by
  have hmul_eq : (NonAssocPoly.mul pA pB).2 = mulNonConst pA.2 pB.2 := by simp [NonAssocPoly.mul, ha0, hb0]
  have hsum_nc : ∀ (g₁ g₂ : LabelTree (Fin n) →₀ F)
      (Φ : LabelTree (Fin n) → MvPolynomial (Fin (n * d * d)) F),
      (mulNonConst g₁ g₂).sum (fun t c => MvPolynomial.C c * Φ t) =
        ∑ l ∈ g₁.support, ∑ r' ∈ g₂.support,
          MvPolynomial.C (g₁ l) * MvPolynomial.C (g₂ r') * Φ (.node l r') := fun g₁ g₂ Φ => by
    unfold mulNonConst; rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
    refine Finset.sum_congr rfl fun l _ => ?_; dsimp only
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
    refine Finset.sum_congr rfl fun r' _ => ?_; dsimp only; rw [Finsupp.sum_single_index (by simp), map_mul]
  unfold evalPhiPoly; rw [hmul_eq, hsum_nc]; by_cases hk : k.val + 1 < d
  · simp only [hk, ↓reduceDIte]; cases commMode
    · simp only [Bool.false_eq_true, ↓reduceIte, Finsupp.sum]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r' _ => ?_
      rw [phiNonCommTree_node_deg r da db (hda l hl) hr hk]; ring
    · simp only [↓reduceIte, Finsupp.sum]
      let r₁c : Fin (d + 1) := ⟨r.val + da, by omega⟩; let r₂c : Fin (d + 1) := ⟨r.val + db, by omega⟩
      let r0c : Fin (d + 1) := ⟨r.val, by omega⟩; let rec_c : Fin (d + 1) := ⟨r.val + (da + db), by omega⟩
      let k' : Fin d := ⟨k.val + 1, hk⟩
      have hsplit : ∑ l ∈ pA.2.support, ∑ r' ∈ pB.2.support, MvPolynomial.C (pA.2 l) *
            MvPolynomial.C (pB.2 r') * phiCommTree F n d (.node l r') r0c rec_c k =
          (∑ l ∈ pA.2.support, ∑ r' ∈ pB.2.support, (MvPolynomial.C (pA.2 l) * phiCommTree F n d l r0c r₁c k') *
            (MvPolynomial.C (pB.2 r') * phiCommTree F n d r' r₁c rec_c k')) +
          (∑ l ∈ pA.2.support, ∑ r' ∈ pB.2.support, (MvPolynomial.C (pB.2 r') * phiCommTree F n d r' r0c r₂c k') *
            (MvPolynomial.C (pA.2 l) * phiCommTree F n d l r₂c rec_c k')) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r' hr' => ?_
        rw [phiCommTree_node_deg r da db (hda l hl) (hdb r' hr') hr hk]; ring
      change _ = (∑ l ∈ pA.2.support, MvPolynomial.C (pA.2 l) * phiCommTree F n d l r0c r₁c k') *
          (∑ r' ∈ pB.2.support, MvPolynomial.C (pB.2 r') * phiCommTree F n d r' r₁c rec_c k') +
        (∑ r' ∈ pB.2.support, MvPolynomial.C (pB.2 r') * phiCommTree F n d r' r0c r₂c k') *
          (∑ l ∈ pA.2.support, MvPolynomial.C (pA.2 l) * phiCommTree F n d l r₂c rec_c k')
      rw [hsplit, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm (s := pB.2.support)]
  · simp only [hk, ↓reduceDIte]; refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r' _ => ?_
    cases commMode
    · simp [show phiNonCommTree F n d (.node l r') ⟨r.val, by omega⟩
        ⟨r.val + (da + db), by omega⟩ k = 0 by simp [phiNonCommTree, aPrimeMul, hk]]
    · simp [show phiCommTree F n d (.node l r') ⟨r.val, by omega⟩
        ⟨r.val + (da + db), by omega⟩ k = 0 by simp [phiCommTree, cPrimeMul, aPrimeMul, hk]]

private theorem evalCdComm_mk_zBasis {F : Type} [CommSemiring F] {n d : Nat} :
    ∀ (t : LabelTree (Fin n)),
      evalCdComm (fun i => (zBasisMatrix F n d i, (0 : MvPolynomial (Fin (n * d * d)) F)))
        (Quotient.mk (commTreeSetoid (Fin n)) t) = (phiCommTree F n d t, 0)
  | .leaf _ => rfl
  | .node l r' => by
      have ihL := evalCdComm_mk_zBasis (F := F) (n := n) (d := d) l
      have ihR := evalCdComm_mk_zBasis (F := F) (n := n) (d := d) r'
      change cMul (evalCdComm _ (Quotient.mk _ l)) (evalCdComm _ (Quotient.mk _ r')) = _
      rw [ihL, ihR]; exact Prod.ext (funext fun a => funext fun b => funext fun k => by
        dsimp only [cMul, phiCommTree]; simp) (by dsimp only [cMul]; simp)

private theorem mem_commTreeFiber_iff {X : Type} [Fintype X] (u : CommTree X) (t : LabelTreeDeg X u.deg) :
    t ∈ commTreeFiber u ↔ Quotient.mk (commTreeSetoid X) t.1 = u := by
  classical
  unfold commTreeFiber
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- Bridging identity for `Lemma 16`: `evalPhiPoly true` equals
`(evalPolyInCd MvPolynomial.C (projToComm (0, p.2)) Z).1`. -/
theorem evalPhiPoly_comm_eq_evalPolyInCd {F : Type} [CommSemiring F] {n d : Nat}
    (p : NonAssocPoly F n) (r c : Fin (d + 1)) (k : Fin d) :
    evalPhiPoly true p r c k =
      (evalPolyInCd MvPolynomial.C (projToComm (0, p.2))
        (fun i => (zBasisMatrix F n d i, 0))).1 r c k := by
  classical
  have hp_eq : (evalPolyInCd MvPolynomial.C (projToComm (0, p.2))
      (fun i => (zBasisMatrix F n d i, 0))).1 r c k =
      (projToComm (0, p.2)).2.sum fun u coeff => MvPolynomial.C coeff * phiComm F n d u r c k := by
    dsimp only [evalPolyInCd, Finsupp.sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rcases Quotient.exists_rep u with ⟨t, rfl⟩; rw [evalCdComm_mk_zBasis t]; rfl
  rw [hp_eq]; unfold evalPhiPoly; simp only [Finsupp.sum, ↓reduceIte]
  have hpc : ∀ u : CommTree (Fin n), (projToComm (0, p.2)).2 u = ∑ t ∈ commTreeFiber u, p.2 t.1 :=
    fun u => projToComm_eq_commProject p.2 u
  let U : Finset (CommTree (Fin n)) := p.2.support.image (Quotient.mk (commTreeSetoid (Fin n)))
  have hsum_U : ∑ u ∈ (projToComm (0, p.2)).2.support,
        MvPolynomial.C ((projToComm (0, p.2)).2 u) * phiComm F n d u r c k =
      ∑ u ∈ U, MvPolynomial.C ((projToComm (0, p.2)).2 u) * phiComm F n d u r c k :=
    Finset.sum_subset (fun u hu => by
      by_contra hnot; apply Finsupp.mem_support_iff.mp hu
      rw [hpc]; refine Finset.sum_eq_zero fun t ht => ?_; by_contra hnz
      exact hnot (Finset.mem_image.mpr ⟨t.1, Finsupp.mem_support_iff.mpr hnz, (mem_commTreeFiber_iff u t).mp ht⟩))
      fun u _ hnot => by
        simp [show (projToComm (0, p.2)).2 u = 0 by by_contra hnz; exact hnot (Finsupp.mem_support_iff.mpr hnz)]
  rw [hsum_U]
  have hsplit : ∀ u : CommTree (Fin n), MvPolynomial.C ((projToComm (0, p.2)).2 u) * phiComm F n d u r c k =
        ∑ t ∈ p.2.support, if Quotient.mk (commTreeSetoid (Fin n)) t = u then
          MvPolynomial.C (p.2 t) * phiCommTree F n d t r c k else 0 := fun u => by
    have hzero : ∀ t ∈ commTreeFiber u, t ∉ (commTreeFiber u).filter (fun t => t.1 ∈ p.2.support) →
        p.2 t.1 = 0 := fun t ht hnot => by
      by_contra hnz; exact hnot (Finset.mem_filter.mpr ⟨ht, Finsupp.mem_support_iff.mpr hnz⟩)
    rw [hpc u, map_sum, Finset.sum_mul,
      ← Finset.sum_subset (Finset.filter_subset _ _)
        (fun t ht hnot => by rw [hzero t ht hnot, map_zero, zero_mul]),
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t.1)
      (fun t ht => let hf := Finset.mem_filter.mp ht; Finset.mem_filter.mpr ⟨hf.2, (mem_commTreeFiber_iff u t).mp hf.1⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun t ht => let hf := Finset.mem_filter.mp ht; have hdeg : t.deg = u.deg := by rw [← hf.2]; rfl
        ⟨⟨t, hdeg⟩, Finset.mem_filter.mpr ⟨(mem_commTreeFiber_iff u ⟨t, hdeg⟩).mpr hf.2, hf.1⟩, rfl⟩)
      (fun t ht => by
        have hq : Quotient.mk (commTreeSetoid (Fin n)) t.1 = u :=
          (mem_commTreeFiber_iff u t).mp (Finset.mem_filter.mp ht).1
        rw [congrArg (fun x => phiComm F n d x r c k) hq.symm]; rfl)
  simp_rw [hsplit]; rw [Finset.sum_comm]; refine Eq.symm (Finset.sum_congr rfl fun t ht => ?_)
  exact (Finset.sum_eq_single (Quotient.mk (commTreeSetoid (Fin n)) t)
    (fun _ _ hne => by simp [Ne.symm hne]) fun hnot => absurd (Finset.mem_image_of_mem _ ht) hnot).trans (by simp)

-- Gate builder combinators for `setMultilinearCore` (strictly `≤ 3` gates per `(r, k)`).
private def assocCombineOpt {F : Type} {m : Nat} (c₁ : F) (w₁ : Option Nat)
    (c₂ : F) (w₂ : Option Nat) (gs : List (AssocGate F m)) :
    List (AssocGate F m) × Option Nat :=
  match w₁, w₂ with
  | none, none => (gs, none)
  | some a, none => (gs ++ [.smul c₁ a], some gs.length)
  | none, some b => (gs ++ [.smul c₂ b], some gs.length)
  | some a, some b =>
      (gs ++ [.smul c₁ a, .smul c₂ b, .add gs.length (gs.length + 1)], some (gs.length + 2))

private def assocMulOpt {F : Type} {m : Nat} (w₁ w₂ : Option Nat) (gs : List (AssocGate F m)) :
    List (AssocGate F m) × Option Nat :=
  match w₁, w₂ with
  | some x, some y => (gs ++ [.mul x y], some gs.length)
  | _, _ => (gs, none)

private def assocAddOpt {F : Type} {m : Nat} (w₁ w₂ : Option Nat) (gs : List (AssocGate F m)) :
    List (AssocGate F m) × Option Nat :=
  match w₁, w₂ with
  | none, w => (gs, w)
  | some a, none => (gs, some a)
  | some a, some b => (gs ++ [.add a b], some gs.length)

private def setMultilinearEmit {F : Type} {n d : Nat} (commMode : Bool)
    (g : NonAssocGate F n) (du da db : Nat) (wa wb : Fin d → Fin d → Option Nat)
    (r k : Fin d) (gs : List (AssocGate F (n * d * d))) :
    List (AssocGate F (n * d * d)) × Option Nat :=
  if _hr : r.val + du ≤ d then
    match g with
    | .const _ => (gs, none)
    | .var i => (gs ++ [.var (zVarIdx i r k)], some gs.length)
    | .linComb c₁ _ c₂ _ => assocCombineOpt c₁ (wa r k) c₂ (wb r k) gs
    | .mul _ _ =>
        if hk : k.val + 1 < d then
          if _hd : da + db = du ∧ 1 ≤ da ∧ 1 ≤ db then
            let k' : Fin d := ⟨k.val + 1, hk⟩
            let r₁ : Fin d := ⟨r.val + da, by omega⟩
            let res₁ := assocMulOpt (wa r k') (wb r₁ k') gs
            if commMode then
              let r₂ : Fin d := ⟨r.val + db, by omega⟩
              let res₂ := assocMulOpt (wb r k') (wa r₂ k') res₁.1
              assocAddOpt res₁.2 res₂.2 res₂.1
            else res₁
          else (gs, none)
        else (gs, none)
  else (gs, none)

private def allRK (d : Nat) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun r => (List.finRange d).map fun k => (r, k)

private def setMultilinearFillGrid {F : Type} {n d : Nat} (commMode : Bool)
    (g : NonAssocGate F n) (du da db : Nat) (wa wb : Fin d → Fin d → Option Nat) :
    List (Fin d × Fin d) → List (AssocGate F (n * d * d)) → (Fin d → Fin d → Option Nat) →
      List (AssocGate F (n * d * d)) × (Fin d → Fin d → Option Nat)
  | [], gs, tab => (gs, tab)
  | (r, k) :: rest, gs, tab =>
      let res := setMultilinearEmit commMode g du da db wa wb r k gs
      setMultilinearFillGrid commMode g du da db wa wb rest res.1
        (fun r' k' => if r' = r ∧ k' = k then res.2 else tab r' k')

private def setMultilinearGo {F : Type} {n d : Nat} (commMode : Bool) :
    List (NonAssocGate F n) → List Nat → List Nat → List (Fin d → Fin d → Option Nat) →
      List (AssocGate F (n * d * d)) →
      List (AssocGate F (n * d * d)) × List (Fin d → Fin d → Option Nat)
  | [], _, _, ws, gs => (gs, ws)
  | g :: rest, ds, allDs, ws, gs =>
      let du := ds.headD 0
      let (da, db) := match g with
        | .linComb _ a _ _ => (allDs.getD a 0, 0)
        | .mul a b => (allDs.getD a 0, allDs.getD b 0)
        | _ => (0, 0)
      let (wa, wb) := match g with
        | .linComb _ a _ b => (ws.getD a (fun _ _ => none), ws.getD b (fun _ _ => none))
        | .mul a b => (ws.getD a (fun _ _ => none), ws.getD b (fun _ _ => none))
        | _ => (fun _ _ => none, fun _ _ => none)
      let filled := setMultilinearFillGrid commMode g du da db wa wb (allRK d) gs (fun _ _ => none)
      setMultilinearGo commMode rest ds.tail allDs (ws ++ [filled.2]) filled.1

/-- Set-multilinearization reduction core (`Lemmas 17 & 20`, `[MRS25-E3]` `k₁ + d₂` fix): builds
an unambiguous constant-free `AssocDAGCircuit` gate list over `Z` variables of total size
`≤ 3 * d^4 * s` and depth `≤ C.maxProdDepth`, together with per-gate `(r, k)` wire tables. -/
def setMultilinearCore {F : Type} [CommSemiring F] {n d : Nat} (commMode : Bool)
    (C : NonAssocArithCircuit F n) :
    List (AssocGate F (n * d * d)) × List (Fin d → Fin d → Option Nat) :=
  let H := homogNonAssoc C d
  setMultilinearGo commMode H.gates H.gateDegs H.gateDegs [] []

private def setMultilinearOfMode {F : Type} [CommSemiring F] {n d : Nat}
    (commMode : Bool) (C : NonAssocArithCircuit F n) (kdeg : Fin d) : AssocDAGCircuit F (n * d * d) :=
  let H := homogNonAssoc C d; let sm := setMultilinearCore commMode C
  let outWire := match H.wires.getD C.out (fun _ => none) kdeg with
    | none => none
    | some u => sm.2.getD u (fun _ _ => none) ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩
        ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩
  match outWire with | none => ⟨[.zero], 0⟩ | some w => ⟨sm.1, w⟩

/-- Commutative set-multilinear circuit `Ψ₁` (`Lemma 17`) outputting degree `kdeg + 1`. -/
def setMultilinearComm {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (kdeg : Fin d) : AssocDAGCircuit F (n * d * d) :=
  setMultilinearOfMode true C kdeg

/-- Noncommutative set-multilinear circuit `Ψ₁` (`Lemma 20`) outputting degree `kdeg + 1`. -/
def setMultilinearNonComm {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (kdeg : Fin d) : AssocDAGCircuit F (n * d * d) :=
  setMultilinearOfMode false C kdeg

private theorem zShiftLabelTree_congr_k {n d : Nat} (t : LabelTree (Fin n))
    {k₁ k₁' k₂ k₂' : Nat} (hk₁ : k₁ = k₁') (hk₂ : k₂ = k₂')
    (h₁ : k₁ + t.deg ≤ d) (h₂ : k₂ + treeDepth t ≤ d)
    (h₁' : k₁' + t.deg ≤ d) (h₂' : k₂' + treeDepth t ≤ d) :
    zShiftLabelTree t k₁ k₂ h₁ h₂ = zShiftLabelTree t k₁' k₂' h₁' h₂' := by
  subst hk₁; subst hk₂; rfl

private theorem assocGatesValid_append_singleton {F : Type} {m : Nat} :
    ∀ (idx : Nat) (gs : List (AssocGate F m)) (g : AssocGate F m),
      assocGatesValid idx gs = true → g.valid (idx + gs.length) = true →
      assocGatesValid idx (gs ++ [g]) = true
  | _, [], g, _, hg => by simpa [assocGatesValid] using hg
  | idx, h :: hs, g, hh, hg => by
      simp only [List.cons_append, assocGatesValid, Bool.and_eq_true] at hh ⊢
      exact ⟨hh.1, assocGatesValid_append_singleton (idx + 1) hs g hh.2
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 hs.length] using hg)⟩

private def SMGatesOK {F : Type} (n d M : Nat) (gs : List (AssocGate F (n * d * d))) : Prop :=
  assocGatesValid 0 gs = true ∧ (∀ g ∈ gs, ∀ c : F, g ≠ .const c) ∧
  (∀ v < gs.length, (evalAssocProdDepths [] gs).getD v 0 ≤ M) ∧
  (∀ v < gs.length, ∀ u ∈ (evalAssocParseTrees [] gs).getD v ∅,
    ∃ (t0 : LabelTree (Fin n)) (k₁ k₂ : Nat) (h₁ : k₁ + t0.deg ≤ d) (h₂ : k₂ + treeDepth t0 ≤ d),
      u = Quotient.mk (commTreeSetoid (Fin (n * d * d))) (zShiftLabelTree t0 k₁ k₂ h₁ h₂))

private def SMWireOK {F : Type} [CommSemiring F] {n d : Nat}
    (gs : List (AssocGate F (n * d * d))) (o : Option Nat) (r k : Fin d)
    (du Md : Nat) (val : MvPolynomial (Fin (n * d * d)) F) : Prop :=
  (∀ w, o = some w → w < gs.length ∧ (evalAssocProdDepths [] gs).getD w 0 ≤ Md ∧
    ∀ u ∈ (evalAssocParseTrees [] gs).getD w ∅,
      ∃ (t0 : LabelTree (Fin n)) (h₁ : r.val + t0.deg ≤ d) (h₂ : k.val + treeDepth t0 ≤ d),
        t0.deg = du ∧ u = Quotient.mk (commTreeSetoid (Fin (n * d * d)))
          (zShiftLabelTree t0 r.val k.val h₁ h₂)) ∧
  (o = none → val = 0) ∧ (∀ w, o = some w → (evalAssocGatesMv [] gs).getD w 0 = val)

private theorem sm_prefix_mono {F : Type} [CommSemiring F] {m : Nat}
    (gs suf : List (AssocGate F m)) {w : Nat} (hw : w < gs.length) :
    (evalAssocProdDepths [] (gs ++ suf)).getD w 0 = (evalAssocProdDepths [] gs).getD w 0 ∧
    (evalAssocGatesMv [] (gs ++ suf)).getD w 0 = (evalAssocGatesMv [] gs).getD w 0 ∧
    (evalAssocParseTrees [] (gs ++ suf)).getD w ∅ = (evalAssocParseTrees [] gs).getD w ∅ := by
  have h1 : (evalAssocProdDepths ([] : List Nat) gs).length = gs.length := by
    rw [evalAssocProdDepths_len, List.length_nil, Nat.zero_add]
  have h2 : (evalAssocGatesMv ([] : List (MvPolynomial (Fin m) F)) gs).length = gs.length := by
    rw [evalAssocGatesMv_len, List.length_nil, Nat.zero_add]
  have h3 : (evalAssocParseTrees ([] : List (Finset (CommTree (Fin m)))) gs).length = gs.length := by
    rw [evalAssocParseTrees_len, List.length_nil, Nat.zero_add]
  exact ⟨by rw [evalAssocProdDepths_append, evalAssocProdDepths_prefix_getD _ _ (h1 ▸ hw)],
    by rw [evalAssocGatesMv_append, evalAssocGatesMv_prefix_getD _ _ (h2 ▸ hw)],
    by rw [evalAssocParseTrees_append, evalAssocParseTrees_prefix_getD _ _ (h3 ▸ hw)]⟩

private theorem smWireOK_mono {F : Type} [CommSemiring F] {n d : Nat}
    {gs suf : List (AssocGate F (n * d * d))} {o : Option Nat} {r k : Fin d} {du Md : Nat}
    {val : MvPolynomial (Fin (n * d * d)) F} (h : SMWireOK gs o r k du Md val) :
    SMWireOK (gs ++ suf) o r k du Md val := by
  refine ⟨fun w hw => ?_, h.2.1, fun w hw => ?_⟩
  · obtain ⟨hw1, hw2, hw3⟩ := h.1 w hw; obtain ⟨m1, _, m3⟩ := sm_prefix_mono gs suf hw1
    exact ⟨Nat.lt_of_lt_of_le hw1 (by simp), m1 ▸ hw2, fun u hu => hw3 u (m3 ▸ hu)⟩
  · rw [(sm_prefix_mono gs suf (h.1 w hw).1).2.1]; exact h.2.2 w hw

private noncomputable def evalPhiSlot {F : Type} [CommSemiring F] {n d : Nat} (commMode : Bool)
    (p : NonAssocPoly F n) (du : Nat) (r k : Fin d) : MvPolynomial (Fin (n * d * d)) F :=
  if _hr : r.val + du ≤ d then
    evalPhiPoly commMode p ⟨r.val, by omega⟩ ⟨r.val + du, by omega⟩ k else 0

private theorem smPushGate_ok {F : Type} [CommSemiring F] {n d M Md : Nat}
    {gs : List (AssocGate F (n * d * d))} (hok : SMGatesOK n d M gs) (hMd : Md ≤ M)
    (g : AssocGate F (n * d * d)) {r k : Fin d} (du : Nat) (val : MvPolynomial (Fin (n * d * d)) F)
    (hnc : ∀ c : F, g ≠ .const c) (hval : g.valid gs.length = true)
    (hd : (match g with
      | .zero => 0 | .const _ => 0 | .var _ => 0 | .smul _ a => (evalAssocProdDepths [] gs).getD a 0
      | .add a b => max ((evalAssocProdDepths [] gs).getD a 0) ((evalAssocProdDepths [] gs).getD b 0)
      | .mul a b => 1 + max ((evalAssocProdDepths [] gs).getD a 0) ((evalAssocProdDepths [] gs).getD b 0)) ≤ Md)
    (hpt : ∀ u ∈ (match g with
      | .zero => (∅ : Finset (CommTree (Fin (n * d * d))))
      | .const _ => ∅ | .var i => {commTreeLeaf i} | .smul _ a => (evalAssocParseTrees [] gs).getD a ∅
      | .add a b => (evalAssocParseTrees [] gs).getD a ∅ ∪ (evalAssocParseTrees [] gs).getD b ∅
      | .mul a b => ((evalAssocParseTrees [] gs).getD a ∅ ×ˢ (evalAssocParseTrees [] gs).getD b ∅).image
          fun p : CommTree (Fin (n * d * d)) × CommTree (Fin (n * d * d)) => commTreeNode p.1 p.2),
      ∃ (t0 : LabelTree (Fin n)) (h₁ : r.val + t0.deg ≤ d) (h₂ : k.val + treeDepth t0 ≤ d),
        t0.deg = du ∧ u = Quotient.mk (commTreeSetoid (Fin (n * d * d)))
          (zShiftLabelTree t0 r.val k.val h₁ h₂))
    (hev : (match g with
      | .zero => 0 | .const c => MvPolynomial.C c | .var i => MvPolynomial.X i
      | .smul c a => c • (evalAssocGatesMv [] gs).getD a 0
      | .add a b => (evalAssocGatesMv [] gs).getD a 0 + (evalAssocGatesMv [] gs).getD b 0
      | .mul a b => (evalAssocGatesMv [] gs).getD a 0 * (evalAssocGatesMv [] gs).getD b 0) = val) :
    SMGatesOK n d M (gs ++ [g]) ∧ SMWireOK (gs ++ [g]) (some gs.length) r k du Md val := by
  have h1 : (evalAssocProdDepths ([] : List Nat) gs).length = gs.length := by
    rw [evalAssocProdDepths_len, List.length_nil, Nat.zero_add]
  have h2 : (evalAssocGatesMv ([] : List (MvPolynomial (Fin (n * d * d)) F)) gs).length = gs.length := by
    rw [evalAssocGatesMv_len, List.length_nil, Nat.zero_add]
  have h3 : (evalAssocParseTrees ([] : List (Finset (CommTree (Fin (n * d * d))))) gs).length = gs.length := by
    rw [evalAssocParseTrees_len, List.length_nil, Nat.zero_add]
  have hdp_last : (evalAssocProdDepths [] (gs ++ [g])).getD gs.length 0 ≤ Md := by
    rw [evalAssocProdDepths_append]; simp only [evalAssocProdDepths, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_of_eq h1), h1, Nat.sub_self, List.getElem?_singleton, ite_true,
      Option.getD_some]; cases g <;> exact hd
  have hpt_last : ∀ u ∈ (evalAssocParseTrees [] (gs ++ [g])).getD gs.length ∅,
      ∃ (t0 : LabelTree (Fin n)) (h₁ : r.val + t0.deg ≤ d) (h₂ : k.val + treeDepth t0 ≤ d),
        t0.deg = du ∧ u = Quotient.mk (commTreeSetoid (Fin (n * d * d)))
          (zShiftLabelTree t0 r.val k.val h₁ h₂) := fun u hu => by
    rw [evalAssocParseTrees_append] at hu
    simp only [evalAssocParseTrees, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq h3),
      h3, Nat.sub_self, List.getElem?_singleton, ite_true, Option.getD_some] at hu
    exact hpt u (by cases g <;> exact hu)
  have hev_last : (evalAssocGatesMv [] (gs ++ [g])).getD gs.length 0 = val := by
    rw [evalAssocGatesMv_append]; simp only [evalAssocGatesMv, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_of_eq h2), h2, Nat.sub_self, List.getElem?_singleton, ite_true,
      Option.getD_some]; cases g <;> exact hev
  refine ⟨⟨assocGatesValid_append_singleton 0 gs g hok.1 (by simpa using hval), ?_, ?_, ?_⟩,
    (fun w hw => by cases hw; exact ⟨by simp, hdp_last, hpt_last⟩), (fun h => by cases h),
    (fun w hw => by cases hw; exact hev_last)⟩
  · intro g' hg' c; rcases List.mem_append.mp hg' with hg' | hg'
    · exact hok.2.1 g' hg' c
    · rw [List.mem_singleton.mp hg']; exact hnc c
  · intro v hv; rw [List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | rfl
    · rw [(sm_prefix_mono gs [g] hv').1]; exact hok.2.2.1 v hv'
    · exact hdp_last.trans hMd
  · intro v hv u hu; rw [List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | rfl
    · rw [(sm_prefix_mono gs [g] hv').2.2] at hu; exact hok.2.2.2 v hv' u hu
    · obtain ⟨t0, h₁, h₂, _, rfl⟩ := hpt_last u hu; exact ⟨t0, r.val, k.val, h₁, h₂, rfl⟩

private theorem assocAddOpt_ok {F : Type} [CommSemiring F] {n d M Md : Nat}
    {gs : List (AssocGate F (n * d * d))} (hok : SMGatesOK n d M gs) (hMd : Md ≤ M)
    {r k : Fin d} {du : Nat} {o₁ o₂ : Option Nat} {v₁ v₂ : MvPolynomial (Fin (n * d * d)) F}
    (ho₁ : SMWireOK gs o₁ r k du Md v₁) (ho₂ : SMWireOK gs o₂ r k du Md v₂) :
    let res := assocAddOpt o₁ o₂ gs
    SMGatesOK n d M res.1 ∧ res.1.length ≤ gs.length + 1 ∧ (∃ suf, res.1 = gs ++ suf) ∧
    SMWireOK res.1 res.2 r k du Md (v₁ + v₂) := by
  dsimp only [assocAddOpt]; cases o₁ with
  | none => refine ⟨hok, Nat.le_succ _, ⟨[], by simp⟩, ho₁.2.1 rfl ▸ by simpa [zero_add] using ho₂⟩
  | some a => cases o₂ with
    | none => refine ⟨hok, Nat.le_succ _, ⟨[], by simp⟩, ho₂.2.1 rfl ▸ by simpa [add_zero] using ho₁⟩
    | some b =>
        obtain ⟨ha1, ha2, ha3⟩ := ho₁.1 a rfl; obtain ⟨hb1, hb2, hb3⟩ := ho₂.1 b rfl
        have hpush := smPushGate_ok hok hMd (.add a b) du (v₁ + v₂) (fun _ h => by cases h)
          (by simp [AssocGate.valid, ha1, hb1]) (max_le ha2 hb2)
          (fun u hu => by rcases Finset.mem_union.mp hu with h | h; exact ha3 u h; exact hb3 u h)
          (by dsimp only; rw [ho₁.2.2 a rfl, ho₂.2.2 b rfl])
        exact ⟨hpush.1, by simp, ⟨[.add a b], rfl⟩, hpush.2⟩

private theorem assocCombineOpt_ok {F : Type} [CommSemiring F] {n d M Md : Nat}
    {gs : List (AssocGate F (n * d * d))} (hok : SMGatesOK n d M gs) (hMd : Md ≤ M)
    {r k : Fin d} {du : Nat} (c₁ c₂ : F) {o₁ o₂ : Option Nat} {v₁ v₂ : MvPolynomial (Fin (n * d * d)) F}
    (ho₁ : SMWireOK gs o₁ r k du Md v₁) (ho₂ : SMWireOK gs o₂ r k du Md v₂) :
    let res := assocCombineOpt c₁ o₁ c₂ o₂ gs
    SMGatesOK n d M res.1 ∧ res.1.length ≤ gs.length + 3 ∧ (∃ suf, res.1 = gs ++ suf) ∧
    SMWireOK res.1 res.2 r k du Md (c₁ • v₁ + c₂ • v₂) := by
  have push_smul : ∀ (gs0 : List (AssocGate F (n * d * d))) (hok0 : SMGatesOK n d M gs0) (c : F)
      (a : Nat) (v0 : MvPolynomial (Fin (n * d * d)) F), SMWireOK gs0 (some a) r k du Md v0 →
      SMGatesOK n d M (gs0 ++ [@AssocGate.smul F (n * d * d) c a]) ∧
      (gs0 ++ [@AssocGate.smul F (n * d * d) c a]).length ≤ gs0.length + 1 ∧
      SMWireOK (gs0 ++ [@AssocGate.smul F (n * d * d) c a]) (some gs0.length) r k du Md (c • v0) := by
    intro gs0 hok0 c a v0 ho; obtain ⟨ha1, ha2, ha3⟩ := ho.1 a rfl
    have hp := smPushGate_ok hok0 hMd (@AssocGate.smul F (n * d * d) c a) du (c • v0)
      (fun _ h => by cases h) (by simp [AssocGate.valid, ha1]) ha2 ha3 (by dsimp only; rw [ho.2.2 a rfl])
    exact ⟨hp.1, by simp, hp.2⟩
  cases o₁ with
  | none =>
      cases o₂ with
      | none =>
          dsimp only [assocCombineOpt]
          exact ⟨hok, by simp, ⟨[], by simp⟩, ⟨(fun _ h => by cases h),
            fun _ => by rw [ho₁.2.1 rfl, ho₂.2.1 rfl, smul_zero, smul_zero, add_zero], fun _ h => by cases h⟩⟩
      | some b =>
          dsimp only [assocCombineOpt]; obtain ⟨hok', _, hw'⟩ := push_smul gs hok c₂ b v₂ ho₂
          refine ⟨hok', by simp, ⟨[.smul c₂ b], rfl⟩, ?_⟩; simpa [ho₁.2.1 rfl] using hw'
  | some a =>
      cases o₂ with
      | none =>
          dsimp only [assocCombineOpt]; obtain ⟨hok', _, hw'⟩ := push_smul gs hok c₁ a v₁ ho₁
          refine ⟨hok', by simp, ⟨[.smul c₁ a], rfl⟩, ?_⟩; simpa [ho₂.2.1 rfl] using hw'
      | some b =>
        dsimp only [assocCombineOpt]; obtain ⟨hok1, _, hw1⟩ := push_smul gs hok c₁ a v₁ ho₁
        let gs1 := gs ++ [.smul c₁ a]; have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
        obtain ⟨hok2, _, hw2⟩ := push_smul gs1 hok1 c₂ b v₂ (smWireOK_mono ho₂)
        have hadd := assocAddOpt_ok hok2 hMd (smWireOK_mono hw1) (hlen1 ▸ hw2); dsimp only [assocAddOpt] at hadd
        have hgs_eq : gs ++ [.smul c₁ a, .smul c₂ b, .add gs.length (gs.length + 1)] =
            (gs1 ++ [@AssocGate.smul F (n * d * d) c₂ b]) ++ [.add gs.length (gs.length + 1)] := by
          simp [gs1, List.append_assoc]
        have hlen2 : (gs1 ++ [@AssocGate.smul F (n * d * d) c₂ b]).length = gs.length + 2 := by simp [gs1]
        exact ⟨hgs_eq ▸ hadd.1, by simp, ⟨[.smul c₁ a, .smul c₂ b, .add gs.length (gs.length + 1)], rfl⟩,
          hgs_eq ▸ hlen2 ▸ hadd.2.2.2⟩

private theorem assocMulOpt_ok {F : Type} [CommSemiring F] {n d M Md : Nat}
    {gs : List (AssocGate F (n * d * d))} (hok : SMGatesOK n d M gs) (hMd : Md ≤ M) (hMd1 : 1 ≤ Md)
    {r k : Fin d} (hk : k.val + 1 < d) {d₁ d₂ : Nat} (_hd₂1 : 1 ≤ d₂) (hd12 : r.val + (d₁ + d₂) ≤ d)
    {o₁ o₂ : Option Nat} {v₁ v₂ : MvPolynomial (Fin (n * d * d)) F}
    (ho₁ : SMWireOK gs o₁ r ⟨k.val + 1, hk⟩ d₁ (Md - 1) v₁)
    (ho₂ : SMWireOK gs o₂ ⟨r.val + d₁, by omega⟩ ⟨k.val + 1, hk⟩ d₂ (Md - 1) v₂) :
    let res := assocMulOpt o₁ o₂ gs
    SMGatesOK n d M res.1 ∧ res.1.length ≤ gs.length + 1 ∧ (∃ suf, res.1 = gs ++ suf) ∧
    SMWireOK res.1 res.2 r k (d₁ + d₂) Md (v₁ * v₂) := by
  dsimp only [assocMulOpt]; cases o₁ with
  | none => exact ⟨hok, by simp, ⟨[], by simp⟩,
      ⟨(fun _ h => by cases h), fun _ => by rw [ho₁.2.1 rfl, zero_mul], fun _ h => by cases h⟩⟩
  | some x => cases o₂ with
    | none => exact ⟨hok, by simp, ⟨[], by simp⟩,
        ⟨(fun _ h => by cases h), fun _ => by rw [ho₂.2.1 rfl, mul_zero], fun _ h => by cases h⟩⟩
    | some y =>
        obtain ⟨hx1, hx2, hx3⟩ := ho₁.1 x rfl; obtain ⟨hy1, hy2, hy3⟩ := ho₂.1 y rfl
        have hpush := smPushGate_ok hok hMd (.mul x y) (d₁ + d₂) (v₁ * v₂) (fun _ h => by cases h)
          (by simp [AssocGate.valid, hx1, hy1]) (by dsimp only; omega)
          (fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨⟨u₁, u₂⟩, hab, rfl⟩
            rcases Finset.mem_product.mp hab with ⟨hu₁, hu₂⟩
            obtain ⟨tL, hL1, hL2, hdL, rfl⟩ := hx3 u₁ hu₁; obtain ⟨tR, hR1, hR2, hdR, rfl⟩ := hy3 u₂ hu₂
            dsimp only at hL2 hR2
            have hnd1 : r.val + (LabelTree.node tL tR).deg ≤ d := by simp only [LabelTree.deg]; omega
            have hnd2 : k.val + treeDepth (.node tL tR) ≤ d := by
              simp only [treeDepth]; have := le_max_left (treeDepth tL) (treeDepth tR)
              have := le_max_right (treeDepth tL) (treeDepth tR); omega
            refine ⟨.node tL tR, hnd1, hnd2, by simp [LabelTree.deg, hdL, hdR], ?_⟩
            have hr_eq : (⟨r.val + d₁, by omega⟩ : Fin d).val = r.val + tL.deg := by dsimp only; omega
            change Quotient.mk (commTreeSetoid (Fin (n * d * d))) (.node _ _) =
              Quotient.mk (commTreeSetoid (Fin (n * d * d))) (.node _ _)
            congr 2; exact zShiftLabelTree_congr_k tR hr_eq rfl _ _ _ _)
          (by dsimp only; rw [ho₁.2.2 x rfl, ho₂.2.2 y rfl])
        exact ⟨hpush.1, by simp, ⟨[.mul x y], rfl⟩, hpush.2⟩

private def SMGateSpec {F : Type} [CommSemiring F] {n d : Nat} (Md : Nat) (commMode : Bool)
    (g : NonAssocGate F n) (du da db : Nat) (pG pA pB : NonAssocPoly F n)
    (wa wb : Fin d → Fin d → Option Nat) (gs : List (AssocGate F (n * d * d))) : Prop :=
  match g with
  | .const _ => ∀ (r c : Fin (d + 1)) (k : Fin d), evalPhiPoly commMode pG r c k = 0
  | .var i => du = 1 ∧ ∀ (r c : Fin (d + 1)) (k : Fin d), evalPhiPoly commMode pG r c k =
      evalPhiPoly commMode (NonAssocPoly.var i : NonAssocPoly F n) r c k
  | .linComb c₁ _ c₂ _ => da = du ∧
      (∀ r k, SMWireOK gs (wa r k) r k du Md (evalPhiSlot commMode pA du r k)) ∧
      (∀ r k, SMWireOK gs (wb r k) r k du Md (evalPhiSlot commMode pB du r k)) ∧
      (∀ (r c : Fin (d + 1)) (k : Fin d), evalPhiPoly commMode pG r c k =
        c₁ • evalPhiPoly commMode pA r c k + c₂ • evalPhiPoly commMode pB r c k)
  | .mul _ _ => da + db = du ∧ 1 ≤ da ∧ 1 ≤ db ∧ pA.1 = 0 ∧ pB.1 = 0 ∧
      (∀ l ∈ pA.2.support, l.deg = da) ∧ (∀ r' ∈ pB.2.support, r'.deg = db) ∧
      (∀ r k, SMWireOK gs (wa r k) r k da (Md - 1) (evalPhiSlot commMode pA da r k)) ∧
      (∀ r k, SMWireOK gs (wb r k) r k db (Md - 1) (evalPhiSlot commMode pB db r k)) ∧
      (1 ≤ Md) ∧ (∀ (r c : Fin (d + 1)) (k : Fin d), evalPhiPoly commMode pG r c k =
        evalPhiPoly commMode (NonAssocPoly.mul pA pB) r c k)

private theorem smGateSpec_mono {F : Type} [CommSemiring F] {n d Md : Nat} {commMode : Bool}
    {g : NonAssocGate F n} {du da db : Nat} {pG pA pB : NonAssocPoly F n}
    {wa wb : Fin d → Fin d → Option Nat} {gs suf : List (AssocGate F (n * d * d))}
    (h : SMGateSpec Md commMode g du da db pG pA pB wa wb gs) :
    SMGateSpec Md commMode g du da db pG pA pB wa wb (gs ++ suf) := by
  cases g with
  | const _ | var _ => exact h
  | linComb _ _ _ _ =>
      exact ⟨h.1, fun r' k' => smWireOK_mono (h.2.1 r' k'), fun r' k' => smWireOK_mono (h.2.2.1 r' k'), h.2.2.2⟩
  | mul _ _ =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        fun r' k' => smWireOK_mono (h.2.2.2.2.2.2.2.1 r' k'),
        fun r' k' => smWireOK_mono (h.2.2.2.2.2.2.2.2.1 r' k'), h.2.2.2.2.2.2.2.2.2⟩

private theorem setMultilinearEmit_ok {F : Type} [CommSemiring F] {n d M Md : Nat}
    (hMd : Md ≤ M) (commMode : Bool) (g : NonAssocGate F n) (du da db : Nat)
    (pG pA pB : NonAssocPoly F n) (wa wb : Fin d → Fin d → Option Nat)
    (r k : Fin d) (gs : List (AssocGate F (n * d * d))) (hok : SMGatesOK n d M gs)
    (hdu : 1 ≤ du ∧ du ≤ d) (hg_spec : SMGateSpec Md commMode g du da db pG pA pB wa wb gs) :
    let res := setMultilinearEmit commMode g du da db wa wb r k gs
    SMGatesOK n d M res.1 ∧ res.1.length ≤ gs.length + 3 ∧ (∃ suf, res.1 = gs ++ suf) ∧
    SMWireOK res.1 res.2 r k du Md (evalPhiSlot commMode pG du r k) := by
  dsimp only [setMultilinearEmit, evalPhiSlot]; by_cases hr : r.val + du ≤ d
  · simp only [hr, ↓reduceDIte]; cases g with
    | const _ =>
        exact ⟨hok, by simp, ⟨[], by simp⟩,
          ⟨(fun _ h => by cases h), fun _ => hg_spec ⟨r.val, by omega⟩ ⟨r.val + du, by omega⟩ k, fun _ h => by cases h⟩⟩
    | var i =>
        rcases hg_spec with ⟨hdu1, hvar⟩
        have hpush := smPushGate_ok hok hMd (.var (zVarIdx i r k)) du
          (evalPhiPoly commMode pG ⟨r.val, by omega⟩ ⟨r.val + du, by omega⟩ k)
          (fun _ h => by cases h) (by simp [AssocGate.valid]) (Nat.zero_le _)
          (fun u hu => by
            rw [Finset.mem_singleton.mp hu]
            exact ⟨.leaf i, Nat.succ_le_of_lt r.isLt, by simp [treeDepth], hdu1.symm, rfl⟩)
          (by dsimp only; rw [hvar]; cases hdu1; exact (evalPhiPoly_var commMode i r k).symm)
        exact ⟨hpush.1, by simp, ⟨[.var (zVarIdx i r k)], rfl⟩, hpush.2⟩
    | linComb c₁ _ c₂ _ =>
        rcases hg_spec with ⟨_, hwa, hwb, hlin⟩
        have hwa' := hwa r k; have hwb' := hwb r k
        dsimp only [evalPhiSlot] at hwa' hwb'; simp only [hr, ↓reduceDIte] at hwa' hwb'
        have hc := assocCombineOpt_ok hok hMd c₁ c₂ hwa' hwb'
        refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_⟩; rw [hlin]; exact hc.2.2.2
    | mul _ _ =>
        rcases hg_spec with ⟨hadd, hda1, hdb1, ha0, hb0, hda, hdb, hwa, hwb, hMd1, hmul⟩
        cases hadd; by_cases hk : k.val + 1 < d
        · simp only [hk, hda1, hdb1, true_and, ↓reduceDIte]
          have hwa1 := hwa r ⟨k.val + 1, hk⟩; have hwb1 := hwb ⟨r.val + da, by omega⟩ ⟨k.val + 1, hk⟩
          dsimp only [evalPhiSlot] at hwa1 hwb1
          simp only [show r.val + da ≤ d by omega, show (r.val + da) + db ≤ d by omega, ↓reduceDIte] at hwa1 hwb1
          obtain ⟨hm1_ok, hm1_len, ⟨suf1, hsuf1⟩, hm1_w⟩ :=
            assocMulOpt_ok hok hMd hMd1 hk hdb1 (by omega : r.val + (da + db) ≤ d) hwa1 hwb1
          cases commMode
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨hm1_ok, by omega, ⟨suf1, hsuf1⟩, ?_⟩
            rw [hmul, evalPhiPoly_mul false ha0 hb0 hda hdb r (by omega) hda1 hdb1 k]
            simpa [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] using hm1_w
          · simp only [↓reduceIte]
            have hwb2 := hwb r ⟨k.val + 1, hk⟩; have hwa2 := hwa ⟨r.val + db, by omega⟩ ⟨k.val + 1, hk⟩
            dsimp only [evalPhiSlot] at hwb2 hwa2
            simp only [show r.val + db ≤ d by omega, show (r.val + db) + da ≤ d by omega, ↓reduceDIte] at hwb2 hwa2
            obtain ⟨hm2_ok, hm2_len, ⟨suf2, hsuf2⟩, hm2_w⟩ :=
              assocMulOpt_ok hm1_ok hMd hMd1 hk hda1 (by omega : r.val + (db + da) ≤ d)
                (hsuf1 ▸ smWireOK_mono hwb2) (hsuf1 ▸ smWireOK_mono hwa2)
            obtain ⟨ha_ok, ha_len, ⟨sufA, hsufA⟩, ha_w⟩ := assocAddOpt_ok hm2_ok hMd
              (hsuf2 ▸ smWireOK_mono hm1_w) (by simpa [Nat.add_comm db da] using hm2_w)
            refine ⟨ha_ok, by omega, ⟨suf1 ++ suf2 ++ sufA, by rw [hsufA, hsuf2, hsuf1]; simp [List.append_assoc]⟩, ?_⟩
            rw [hmul, evalPhiPoly_mul true ha0 hb0 hda hdb r (by omega) hda1 hdb1 k]
            simpa [hk, Nat.add_assoc, Nat.add_comm db da] using ha_w
        · simp only [hk, ↓reduceDIte]; exact ⟨hok, by simp, ⟨[], by simp⟩, ⟨(fun _ h => by cases h),
            fun _ => by rw [hmul, evalPhiPoly_mul commMode ha0 hb0 hda hdb r (by omega) hda1 hdb1 k]; simp [hk],
            fun _ h => by cases h⟩⟩
  · simp only [hr, ↓reduceDIte]
    exact ⟨hok, by simp, ⟨[], by simp⟩, ⟨(fun _ h => by cases h), fun _ => rfl, fun _ h => by cases h⟩⟩

private theorem smWireOK_md_mono {F : Type} [CommSemiring F] {n d : Nat}
    {gs : List (AssocGate F (n * d * d))} {o : Option Nat} {r k : Fin d} {du Md₁ Md₂ : Nat}
    {val : MvPolynomial (Fin (n * d * d)) F} (hle : Md₁ ≤ Md₂) (h : SMWireOK gs o r k du Md₁ val) :
    SMWireOK gs o r k du Md₂ val :=
  ⟨fun w hw => let h1 := h.1 w hw; ⟨h1.1, h1.2.1.trans hle, h1.2.2⟩, h.2.1, h.2.2⟩

private theorem setMultilinearFillGrid_ok {F : Type} [CommSemiring F] {n d M Md : Nat}
    (hMd : Md ≤ M) (commMode : Bool) (g : NonAssocGate F n) (du da db : Nat)
    (pG pA pB : NonAssocPoly F n) (wa wb : Fin d → Fin d → Option Nat)
    (gs : List (AssocGate F (n * d * d))) (_hok : SMGatesOK n d M gs) (hdu : 1 ≤ du ∧ du ≤ d)
    (hg_spec : SMGateSpec Md commMode g du da db pG pA pB wa wb gs) :
    ∀ (l : List (Fin d × Fin d)) (cur : List (AssocGate F (n * d * d))) (tab : Fin d → Fin d → Option Nat),
      SMGatesOK n d M cur → (∃ suf, cur = gs ++ suf) →
      (∀ r' k', (r', k') ∉ l → SMWireOK cur (tab r' k') r' k' du Md (evalPhiSlot commMode pG du r' k')) →
      let res := setMultilinearFillGrid commMode g du da db wa wb l cur tab
      SMGatesOK n d M res.1 ∧ res.1.length ≤ cur.length + 3 * l.length ∧ (∃ suf, res.1 = cur ++ suf) ∧
      ∀ r k, SMWireOK res.1 (res.2 r k) r k du Md (evalPhiSlot commMode pG du r k) := by
  intro l; induction l with
  | nil =>
      intro cur _ hokC _ hrest
      dsimp only [setMultilinearFillGrid]
      exact ⟨hokC, by simp, ⟨[], by simp⟩, fun r k => hrest r k (by simp)⟩
  | cons rk rest ih =>
      rcases rk with ⟨r, k⟩; intro cur tab hokC ⟨sufC, hsufC⟩ hrest
      obtain ⟨hokE, hlenE, ⟨sufE, hsufE⟩, hwE⟩ := setMultilinearEmit_ok hMd commMode g du da db pG pA pB wa wb
        r k cur hokC hdu (hsufC ▸ smGateSpec_mono hg_spec)
      set em := setMultilinearEmit commMode g du da db wa wb r k cur
      set tab₁ := fun r' k' => if r' = r ∧ k' = k then em.2 else tab r' k'
      obtain ⟨hokF, hlenF, ⟨sufF, hsufF⟩, hfin⟩ :=
        ih em.1 tab₁ hokE ⟨sufC ++ sufE, by rw [hsufE, hsufC, List.append_assoc]⟩
        fun r' k' hnot => by
          dsimp only [tab₁]; split_ifs with hcond
          · rcases hcond with ⟨rfl, rfl⟩; exact hwE
          · exact hsufE ▸ smWireOK_mono (hrest r' k' fun hmem => (List.mem_cons.mp hmem).elim
              (fun heq => hcond ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩) hnot)
      dsimp only [setMultilinearFillGrid]
      refine ⟨hokF, ?_, ⟨sufE ++ sufF, by rw [hsufF, hsufE, List.append_assoc]⟩, hfin⟩
      rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      dsimp only [em, tab₁] at hlenE hlenF; omega

/-- Exact specification of `setMultilinearCore commMode C`:
1. `sm.1` is constant-free (`0` `.const`), well-formed, and depth-bounded by `C.maxProdDepth`.
2. Every parse tree in `sm.1` is a `(k₁, k₂)`-shifted `zShiftLabelTree`.
3. Total size `sm.1.length ≤ 3 * d^4 * C.size`.
4. Every `(u, r, k)` wire computes `evalPhiSlot commMode ((evalNonCommGates [] H.gates).getD u 0)`. -/
theorem setMultilinearCore_spec {F : Type} [CommSemiring F] {n d : Nat}
    (commMode : Bool) (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) :
    let H := homogNonAssoc C d; let sm := setMultilinearCore commMode C
    SMGatesOK n d C.maxProdDepth sm.1 ∧ sm.1.length ≤ 3 * d * d * H.gates.length ∧
    sm.1.length ≤ 3 * d ^ 4 * C.size ∧ sm.2.length = H.gates.length ∧
    ∀ u < H.gates.length, ∀ r k : Fin d,
      SMWireOK sm.1 (sm.2.getD u (fun _ _ => none) r k) r k (H.gateDegs.getD u 0) C.maxProdDepth
        (evalPhiSlot commMode ((evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0))
          (H.gateDegs.getD u 0) r k) := by
  let H := homogNonAssoc C d
  obtain ⟨hokH, hHlen, _, _, _, _⟩ := homogNonAssoc_spec C hwf
  have hall_len : (allRK d).length = d * d := by simp [allRK, List.length_flatMap]
  have hmem_all : ∀ r k : Fin d, (r, k) ∈ allRK d := fun r k => by simp [allRK, List.mem_flatMap, List.mem_finRange]
  let WirePred : Nat → (Fin d → Fin d → Option Nat) → List (AssocGate F (n * d * d)) → Prop :=
    fun j tab gs => ∀ r k : Fin d, SMWireOK gs (tab r k) r k (H.gateDegs.getD j 0)
      ((evalNonAssocProdDepths [] H.gates).getD j 0)
      (evalPhiSlot commMode ((evalNonCommGates [] H.gates).getD j (NonAssocPoly.const 0))
        (H.gateDegs.getD j 0) r k)
  have hgo : ∀ (rest : List (NonAssocGate F n)) (dsRest : List Nat) (u : Nat)
      (hdrop : H.gates.drop u = rest) (hds : H.gateDegs.drop u = dsRest) (hu : u ≤ H.gates.length)
      (ws : List (Fin d → Fin d → Option Nat)) (gs : List (AssocGate F (n * d * d))),
      ws.length = u → SMGatesOK n d C.maxProdDepth gs → gs.length ≤ 3 * d * d * u →
      (∀ j < u, WirePred j (ws.getD j (fun _ _ => none)) gs) →
      let res := setMultilinearGo commMode rest dsRest H.gateDegs ws gs
      SMGatesOK n d C.maxProdDepth res.1 ∧ res.1.length ≤ 3 * d * d * H.gates.length ∧
      res.2.length = H.gates.length ∧ ∀ j < H.gates.length, WirePred j (res.2.getD j (fun _ _ => none)) res.1 := by
    intro rest; induction rest with
    | nil =>
        intro dsRest u hdrop _ _ ws gs hwl hok hlen hws
        have hueq : u = H.gates.length := by have := congrArg List.length hdrop; simp at this; omega
        subst hueq; exact ⟨hok, hlen, hwl, hws⟩
    | cons g rest ih =>
        intro dsRest u hdrop hds _ ws gs hwl hok hlen hws
        have hu_lt : u < H.gates.length := by
          by_contra hge; rw [List.drop_of_length_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
        have h1 := List.drop_eq_getElem_cons hu_lt; rw [hdrop] at h1
        have hg_eq : H.gates[u]'hu_lt = g := (List.cons.inj h1).1.symm
        have hdrop' : H.gates.drop (u + 1) = rest := (List.cons.inj h1).2.symm
        have hu_ds : u < H.gateDegs.length := hokH.2.2.1 ▸ hu_lt
        have hds_cons := hds.symm.trans (List.drop_eq_getElem_cons hu_ds)
        have hdu_eq : dsRest.headD 0 = H.gateDegs.getD u 0 := by
          rw [hds_cons]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_ds]
        have hdt_eq : dsRest.tail = H.gateDegs.drop (u + 1) := by rw [hds_cons]; rfl
        let HC : NonAssocArithCircuit F n := ⟨H.gates, u⟩
        have hwfHC : HC.WellFormed = true := Bool.and_eq_true _ _ |>.mpr ⟨hokH.1, decide_eq_true hu_lt⟩
        have hevH_u := evalNonCommGates_gate HC hwfHC u hu_lt; rw [hg_eq] at hevH_u
        have hdpH_u := evalNonAssocProdDepths_gate HC hwfHC u hu_lt; rw [hg_eq] at hdpH_u
        change (evalNonAssocProdDepths [] H.gates).getD u 0 = _ at hdpH_u
        dsimp only [H] at hdpH_u
        have hval_g := nonAssocGate_valid_of_wellFormed H.gates 0 hokH.1 hu_lt; rw [Nat.zero_add, hg_eq] at hval_g
        obtain ⟨hdu1, hdud, hMdu, _, _, hcomp_u⟩ := hokH.2.2.2 u hu_lt; rw [hg_eq] at hcomp_u
        dsimp only [setMultilinearGo]; rw [hdu_eq, hdt_eq]
        let du := H.gateDegs.getD u 0
        let dab := match (generalizing := false) g with
          | .linComb _ a _ _ => (H.gateDegs.getD a 0, 0)
          | .mul a b => (H.gateDegs.getD a 0, H.gateDegs.getD b 0)
          | _ => (0, 0)
        let da := dab.1; let db := dab.2
        let wab := match (generalizing := false) g with
          | .linComb _ a _ b => (ws.getD a (fun _ _ => none), ws.getD b (fun _ _ => none))
          | .mul a b => (ws.getD a (fun _ _ => none), ws.getD b (fun _ _ => none))
          | _ => (fun _ _ => none, fun _ _ => none)
        let wa := wab.1; let wb := wab.2
        let pG := (evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0)
        let pA := match (generalizing := false) g with
          | .linComb _ a _ _ | .mul a _ => (evalNonCommGates [] H.gates).getD a (NonAssocPoly.const 0)
          | _ => NonAssocPoly.const 0
        let pB := match (generalizing := false) g with
          | .linComb _ _ _ b | .mul _ b => (evalNonCommGates [] H.gates).getD b (NonAssocPoly.const 0)
          | _ => NonAssocPoly.const 0
        have hgspec : SMGateSpec ((evalNonAssocProdDepths [] H.gates).getD u 0)
            commMode g du da db pG pA pB wa wb gs := by
          cases g with
          | const c => exact absurd hg_eq (hokH.2.1 (H.gates[u]'hu_lt) (List.getElem_mem _) c)
          | var i => exact ⟨hcomp_u, fun r c k => by dsimp only [pG]; rw [hevH_u]⟩
          | linComb c₁ a c₂ b =>
              simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval_g
              refine ⟨hcomp_u.1, fun r k => smWireOK_md_mono (by rw [hdpH_u]; exact le_max_left _ _)
                  (hcomp_u.1 ▸ hws a hval_g.1 r k),
                fun r k => smWireOK_md_mono (by rw [hdpH_u]; exact le_max_right _ _)
                  (hcomp_u.2 ▸ hws b hval_g.2 r k),
                fun r c k => by dsimp only [pG, pA, pB]; rw [hevH_u, evalPhiPoly_lin]⟩
          | mul a b =>
              simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval_g
              have ha := hokH.2.2.2 a (Nat.lt_trans hval_g.1 hu_lt)
              have hb := hokH.2.2.2 b (Nat.lt_trans hval_g.2 hu_lt)
              refine ⟨hcomp_u, ha.1, hb.1, ha.2.2.2.1, hb.2.2.2.1, ha.2.2.2.2.1, hb.2.2.2.2.1,
                fun r k => smWireOK_md_mono (by
                  rw [hdpH_u]; dsimp only
                  rw [Nat.add_comm 1 _]
                  exact Nat.le_sub_one_of_lt (Nat.lt_succ_of_le (le_max_left _ _)))
                  (hws a hval_g.1 r k),
                fun r k => smWireOK_md_mono (by
                  rw [hdpH_u]; dsimp only
                  rw [Nat.add_comm 1 _]
                  exact Nat.le_sub_one_of_lt (Nat.lt_succ_of_le (le_max_right _ _)))
                  (hws b hval_g.2 r k),
                by rw [hdpH_u]; dsimp only; exact Nat.le_add_right 1 _,
                fun r c k => by dsimp only [pG, pA, pB]; rw [hevH_u]⟩
        obtain ⟨hokF, hlenF, ⟨sufF, hsufF⟩, hfinF⟩ := setMultilinearFillGrid_ok hMdu commMode g du da db
          pG pA pB wa wb gs hok ⟨hdu1, hdud⟩ hgspec (allRK d) gs (fun _ _ => none) hok ⟨[], by simp⟩
          (fun r' k' h => absurd (hmem_all r' k') h)
        set filled := setMultilinearFillGrid commMode g du da db wa wb (allRK d) gs (fun _ _ => none)
        have hws' : ∀ j < u + 1, WirePred j ((ws ++ [filled.2]).getD j (fun _ _ => none)) filled.1 := fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hwl ▸ hj')]
            intro r k; exact hsufF ▸ smWireOK_mono (hws j hj' r k)
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hwl), hwl,
              Nat.sub_self, List.getElem?_singleton]; exact hfinF
        exact ih (H.gateDegs.drop (u + 1)) (u + 1) hdrop' rfl hu_lt (ws ++ [filled.2]) filled.1
          (by simp [hwl]) hokF (by rw [hall_len] at hlenF; nlinarith) hws'
  obtain ⟨hok, hlen, hwl, hws⟩ := hgo H.gates H.gateDegs 0 rfl rfl (Nat.zero_le _) [] [] rfl
    ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩ (by simp) (fun _ h => by omega)
  refine ⟨hok, hlen, le_trans hlen ?_, hwl, fun u hu r k => smWireOK_md_mono (hokH.2.2.2 u hu).2.2.1 (hws u hu r k)⟩
  calc 3 * d * d * H.gates.length ≤ 3 * d * d * (d * d * C.gates.length) := Nat.mul_le_mul_left _ hHlen
    _ = 3 * d ^ 4 * C.size := by simp [NonAssocArithCircuit.size]; ring

private theorem setMultilinearOfMode_unambiguous {F : Type} [CommSemiring F] {n d : Nat}
    (commMode : Bool) (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    let Ψ : AssocDAGCircuit F (n * d * d) := setMultilinearOfMode commMode C kdeg
    Ψ.WellFormed = true ∧ Ψ.IsConstFree ∧ Ψ.size ≤ 3 * d ^ 4 * C.size + 1 ∧
    Ψ.maxProdDepth ≤ C.maxProdDepth ∧ Ψ.IsUnambiguous := by
  have hout : C.out < C.gates.length := (Bool.and_eq_true _ _ |>.mp hwf).2 |> of_decide_eq_true
  obtain ⟨_, _, _, _, _, hws⟩ := homogNonAssoc_spec C hwf
  obtain ⟨hok, _, hsz, _, hsm⟩ := setMultilinearCore_spec (d := d) commMode C hwf
  let H := homogNonAssoc C d; let sm := setMultilinearCore (d := d) commMode C
  let r0 : Fin d := ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩
  have htriv : (⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).WellFormed = true ∧
      (⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).IsConstFree ∧
      (⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).size ≤ 3 * d ^ 4 * C.size + 1 ∧
      (⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).maxProdDepth ≤ C.maxProdDepth ∧
      (⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).IsUnambiguous := by
    refine ⟨rfl, (fun g hg c heq => by simp at hg; subst hg; cases heq), by simp [AssocDAGCircuit.size],
      by simp [AssocDAGCircuit.maxProdDepth, evalAssocProdDepths],
      (fun g hg c heq => by simp at hg; subst hg; cases heq), fun u₁ hu₁ _ _ _ => ?_⟩
    exfalso; rcases Finset.mem_biUnion.mp hu₁ with ⟨v, hv, huv⟩
    simp only [AssocDAGCircuit.size, List.length_singleton, Finset.mem_range] at hv
    rcases Nat.lt_one_iff.mp hv with rfl; simp [AssocDAGCircuit.gateParseTrees, evalAssocParseTrees] at huv
  dsimp only; dsimp only [setMultilinearOfMode]
  cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) kdeg with
  | none => dsimp only; exact htriv
  | some u =>
    dsimp only
    cases hsmw : (setMultilinearCore (d := d) commMode C).2.getD u (fun _ _ => none) r0 r0 with
    | none => dsimp only; exact htriv
    | some w =>
      dsimp only
      have hu_lt := ((hws C.out hout kdeg).1 u hw).1
      have hw_lt := ((hsm u hu_lt r0 r0).1 w hsmw).1
      have hwf' : (⟨(setMultilinearCore (d := d) commMode C).1, w⟩ :
          AssocDAGCircuit F (n * d * d)).WellFormed = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨hok.1, decide_eq_true hw_lt⟩
      have hmaxd : (⟨(setMultilinearCore (d := d) commMode C).1, w⟩ :
          AssocDAGCircuit F (n * d * d)).maxProdDepth ≤ C.maxProdDepth := by
        refine list_foldl_max_le _ 0 _ (Nat.zero_le _) fun x hx => ?_
        rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
        let lst := evalAssocProdDepths [] (setMultilinearCore (d := d) commMode C).1
        have hlen : lst.length = (setMultilinearCore (d := d) commMode C).1.length := by
          dsimp only [lst]; rw [evalAssocProdDepths_len, List.length_nil, Nat.zero_add]
        have hok_idx := hok.2.2.1 idx (hlen ▸ hidx)
        have heq : lst[idx]'hidx = lst.getD idx 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
        exact heq ▸ hok_idx
      refine ⟨hwf', hok.2.1, Nat.le_trans hsz (Nat.le_succ _), hmaxd, hok.2.1, fun u₁ hu₁ u₂ hu₂ heq => ?_⟩
      rcases Finset.mem_biUnion.mp hu₁ with ⟨v₁, hv₁, huv₁⟩; rcases Finset.mem_biUnion.mp hu₂ with ⟨v₂, hv₂, huv₂⟩
      obtain ⟨t₁, k₁₁, k₂₁, h₁₁, h₂₁, rfl⟩ := hok.2.2.2 v₁ (Finset.mem_range.mp hv₁) u₁ huv₁
      obtain ⟨t₂, k₁₂, k₂₂, h₁₂, h₂₂, rfl⟩ := hok.2.2.2 v₂ (Finset.mem_range.mp hv₂) u₂ huv₂
      rw [commTreeMonom_zShiftLabelTree, commTreeMonom_zShiftLabelTree] at heq
      obtain ⟨rfl, rfl, rfl⟩ := zMonomShiftExp_inj h₁₁ h₂₁ h₁₂ h₂₂ heq
      rfl

/-- **MRS25 Claim 18 (`setMultilinearComm_unambiguous`):**
Over every `[CommSemiring F]`, `setMultilinearComm C kdeg` is well-formed, constant-free,
unambiguous (`AssocDAGCircuit.IsUnambiguous`), size `≤ 3 * d^4 * C.size + 1`, and depth
`≤ C.maxProdDepth`. -/
theorem setMultilinearComm_unambiguous {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    let Ψ := setMultilinearComm C kdeg
    Ψ.WellFormed = true ∧ Ψ.IsConstFree ∧ Ψ.size ≤ 3 * d ^ 4 * C.size + 1 ∧
    Ψ.maxProdDepth ≤ C.maxProdDepth ∧ Ψ.IsUnambiguous :=
  setMultilinearOfMode_unambiguous true C hwf kdeg

/-- **MRS25 Claim 18 (Noncommutative variant, `setMultilinearNonComm_unambiguous`):**
Over every `[CommSemiring F]`, `setMultilinearNonComm C kdeg` is well-formed, constant-free,
unambiguous (`AssocDAGCircuit.IsUnambiguous`), size `≤ 3 * d^4 * C.size + 1`, and depth
`≤ C.maxProdDepth`. -/
theorem setMultilinearNonComm_unambiguous {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    let Ψ := setMultilinearNonComm C kdeg
    Ψ.WellFormed = true ∧ Ψ.IsConstFree ∧ Ψ.size ≤ 3 * d ^ 4 * C.size + 1 ∧
    Ψ.maxProdDepth ≤ C.maxProdDepth ∧ Ψ.IsUnambiguous :=
  setMultilinearOfMode_unambiguous false C hwf kdeg

private theorem phiNonCommTree_coeff_zMonomExp {F : Type} [CommSemiring F] {n d : Nat}
    {du : Nat} (hdu : 1 ≤ du ∧ du ≤ d) (t t₀ : LabelTree (Fin n)) (ht₀_deg : t₀.deg = du) :
    (phiNonCommTree F n d t ⟨0, by omega⟩ ⟨du, Nat.lt_succ_of_le hdu.2⟩ ⟨0, by omega⟩).coeff
        (zMonomExp t₀ (ht₀_deg ▸ hdu.2)) = if t = t₀ then 1 else 0 := by
  by_cases hteq : t = t₀
  · subst hteq; rw [ite_eq_left_iff.mpr fun h => absurd rfl h, claim11_phiNonComm_entry]
    have hcond : (⟨du, Nat.lt_succ_of_le hdu.2⟩ : Fin (d + 1)).val =
        (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + t.deg ∧
        (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + treeDepth t ≤ d :=
      ⟨by simpa using ht₀_deg.symm, by simpa using le_trans (treeDepth_le_deg t) (ht₀_deg ▸ hdu.2)⟩
    split_ifs with h
    · rw [zMonomShift_zero_eq_monomial F t (ht₀_deg ▸ hdu.2), MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h => absurd rfl h]
    · exact absurd hcond h
  · rw [ite_eq_right_iff.mpr fun h => absurd h hteq, claim11_phiNonComm_entry]
    split_ifs with hcond
    · have ht_deg : t.deg ≤ d := by simp only [Nat.zero_add] at hcond; rw [← hcond.1]; exact hdu.2
      rw [zMonomShift_zero_eq_monomial F t ht_deg, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun hexp => absurd (zMonomExp_injective ht_deg (ht₀_deg ▸ hdu.2) hexp) hteq]
    · rfl

/-- **MRS25 Lemma 16 (`lemma16_evalPhiPoly_comm_nonzero_iff`, guarded `[MRS25-E1]`):**
For any constant-free degree-`du` homogeneous `p : NonAssocPoly F n` (`1 ≤ du ≤ d`) over a field
`F` with **`(2 : F) ≠ 0`**, `projToComm p ≠ (0, 0)` iff `evalPhiPoly true p ⟨0, _⟩ ⟨du, _⟩ ⟨0, _⟩ ≠ 0`. -/
theorem lemma16_evalPhiPoly_comm_nonzero_iff {F : Type} [Field F] {n d du : Nat}
    (h2 : (2 : F) ≠ 0) (hdu : 1 ≤ du ∧ du ≤ d) (p : NonAssocPoly F n) (hp0 : p.1 = 0)
    (hp_deg : ∀ t ∈ p.2.support, t.deg = du) :
    projToComm p ≠ (0, 0) ↔
      evalPhiPoly true p ⟨0, by omega⟩ ⟨du, Nat.lt_succ_of_le hdu.2⟩ ⟨0, by omega⟩ ≠ 0 := by
  have hd_pos : 0 < d := by omega
  have hp_0 : (0, p.2) = p := Prod.ext hp0.symm rfl
  constructor
  · intro hne h0
    have hpc0 : (projToComm p).1 = 0 := by rw [← hp_0]; rfl
    obtain ⟨u₀, hu₀⟩ := Finsupp.support_nonempty_iff.mpr fun h => hne (Prod.ext hpc0 h)
    have hcp : (projToComm p).2 u₀ ≠ 0 := Finsupp.mem_support_iff.mp hu₀
    have hu₀_deg : u₀.deg = du := by
      rw [← hp_0, projToComm_eq_commProject] at hcp
      obtain ⟨t₁, _, ht₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcp
      exact t₁.2.symm.trans (hp_deg t₁.1 (Finsupp.mem_support_iff.mpr ht₁))
    obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep u₀
    have ht₀_deg : t₀.deg = du := by rw [← ht₀] at hu₀_deg; exact hu₀_deg
    let m0 := zMonomExp t₀ (ht₀_deg ▸ hdu.2)
    have hphi := evalPhiPoly_comm_eq_evalPolyInCd p ⟨0, Nat.zero_lt_succ d⟩ ⟨du, Nat.lt_succ_of_le hdu.2⟩ ⟨0, hd_pos⟩
    rw [h0, hp_0] at hphi
    have hcoeff := congrArg (fun q : MvPolynomial (Fin (n * d * d)) F => q.coeff m0) hphi.symm
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, evalPolyInCd, Finsupp.sum,
      MvPolynomial.coeff_sum] at hcoeff
    simp_rw [MvPolynomial.coeff_C_mul] at hcoeff
    rw [Finset.sum_eq_single u₀] at hcoeff
    · have hcd : (evalCdComm (fun i => (zBasisMatrix F n d i,
          (0 : MvPolynomial (Fin (n * d * d)) F))) u₀).1 = phiCommTree F n d t₀ := by
        rw [← ht₀]; exact congrArg Prod.fst (evalCdComm_mk_zBasis t₀)
      rw [hcd, claim13_phiComm_entry, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_sum] at hcoeff
      let u0' : CommTree (Fin n) := Quotient.mk (commTreeSetoid (Fin n)) t₀
      have hfib : (∑ t' ∈ commTreeFiber u0',
          (phiNonCommTree F n d t'.1 ⟨0, Nat.zero_lt_succ d⟩
            ⟨du, Nat.lt_succ_of_le hdu.2⟩ ⟨0, hd_pos⟩).coeff m0) = 1 := by
        have ht₀_mem : (⟨t₀, rfl⟩ : LabelTreeDeg (Fin n) u0'.deg) ∈ commTreeFiber u0' := by simp [commTreeFiber, u0']
        rw [Finset.sum_eq_single ⟨t₀, rfl⟩]
        · rw [phiNonCommTree_coeff_zMonomExp hdu t₀ t₀ ht₀_deg]; simp
        · intro t' _ hne'; rw [phiNonCommTree_coeff_zMonomExp hdu t'.1 t₀ ht₀_deg]
          simp [show t'.1 ≠ t₀ from fun h => hne' (Subtype.ext h)]
        · intro hnot; exact absurd ht₀_mem hnot
      rw [hfib, mul_one] at hcoeff
      exact mul_ne_zero hcp (pow_ne_zero (treeSymmNodes t₀) h2) hcoeff
    · intro u _ hne; rcases Quotient.exists_rep u with ⟨t, rfl⟩
      have hcd := congrArg Prod.fst (evalCdComm_mk_zBasis (F := F) (n := n) (d := d) t)
      dsimp only at hcd
      rw [hcd, claim13_phiComm_entry, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      let ut : CommTree (Fin n) := Quotient.mk (commTreeSetoid (Fin n)) t
      have hz : (∑ t' ∈ commTreeFiber ut,
          (phiNonCommTree F n d t'.1 ⟨0, Nat.zero_lt_succ d⟩
            ⟨du, Nat.lt_succ_of_le hdu.2⟩ ⟨0, hd_pos⟩).coeff m0) = 0 :=
        Finset.sum_eq_zero fun t' ht' => by
          rw [phiNonCommTree_coeff_zMonomExp hdu t'.1 t₀ ht₀_deg]; split_ifs with heqt
          · exact absurd (observation9_commTreeFiber_disjoint (ht₀ ▸ hne : ut ≠ Quotient.mk _ t₀)
              t' ht' ⟨t₀, rfl⟩ (by simp [commTreeFiber]) heqt) id
          · rfl
      rw [hz, mul_zero, mul_zero]
    · intro hnot; exact absurd hu₀ hnot
  · intro hne hc0
    have hphi := evalPhiPoly_comm_eq_evalPolyInCd p ⟨0, Nat.zero_lt_succ d⟩ ⟨du, Nat.lt_succ_of_le hdu.2⟩ ⟨0, hd_pos⟩
    rw [hp_0, hc0] at hphi; exact hne (hphi.trans (by simp [evalPolyInCd]))

private theorem setMultilinearOfMode_toMvPoly_eq {F : Type} [CommSemiring F] {n d : Nat}
    (commMode : Bool) (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    let H := homogNonAssoc C d
    let Ψ : AssocDAGCircuit F (n * d * d) := setMultilinearOfMode commMode C kdeg
    (match H.wires.getD C.out (fun _ => none) kdeg with
      | none => Ψ.toMvPoly = 0 ∧ ∀ t : LabelTree (Fin n), t.deg = kdeg.val + 1 → C.evalNonComm.2 t = 0
      | some u =>
          let p := (evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0)
          u < H.gates.length ∧ H.gateDegs.getD u 0 = kdeg.val + 1 ∧ p.1 = 0 ∧
          (∀ t ∈ p.2.support, t.deg = kdeg.val + 1) ∧
          (∀ t : LabelTree (Fin n), t.deg = kdeg.val + 1 → p.2 t = C.evalNonComm.2 t) ∧
          Ψ.toMvPoly = evalPhiPoly commMode p ⟨0, Nat.zero_lt_succ d⟩
            ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩ ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) := by
  have hout : C.out < C.gates.length := (Bool.and_eq_true _ _ |>.mp hwf).2 |> of_decide_eq_true
  obtain ⟨hokH, _, _, _, _, hws⟩ := homogNonAssoc_spec C hwf
  obtain ⟨_, _, _, _, hsm⟩ := setMultilinearCore_spec (d := d) commMode C hwf
  let H := homogNonAssoc C d; let sm := setMultilinearCore (d := d) commMode C
  let r0 : Fin d := ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩
  dsimp only [setMultilinearOfMode]
  cases hw : H.wires.getD C.out (fun _ => none) kdeg with
  | none =>
      refine ⟨by simp [AssocDAGCircuit.toMvPoly, AssocDAGCircuit.evalGateMv, evalAssocGatesMv], fun t ht => ?_⟩
      have h := (hws C.out hout kdeg).2 t ht; rw [hw] at h; exact h.symm
  | some u =>
      obtain ⟨hu_lt, hdu⟩ := (hws C.out hout kdeg).1 u hw
      have hok_u := hokH.2.2.2 u hu_lt
      have hmatch : ∀ t : LabelTree (Fin n), t.deg = kdeg.val + 1 →
          ((evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0)).2 t = C.evalNonComm.2 t := fun t ht => by
        have h := (hws C.out hout kdeg).2 t ht; rw [hw] at h; exact h
      refine ⟨hu_lt, hdu, hok_u.2.2.2.1, fun t ht => hdu ▸ hok_u.2.2.2.2.1 t ht, hmatch, ?_⟩
      have hsm_u := hsm u hu_lt r0 r0
      have hr0_le : r0.val + (H.gateDegs.getD u 0) ≤ d := by dsimp only [r0]; rw [hdu]; omega
      have hslot_eq : evalPhiSlot commMode ((evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0))
          (H.gateDegs.getD u 0) r0 r0 =
          evalPhiPoly commMode ((evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0))
            ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩ r0 := by
        dsimp only [evalPhiSlot]; simp only [hr0_le, ↓reduceDIte]
        have hr_eq : (⟨r0.val, Nat.lt_succ_of_lt r0.isLt⟩ : Fin (d + 1)) =
            ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext (by simp [r0])
        have hc_eq : (⟨r0.val + H.gateDegs.getD u 0, by omega⟩ : Fin (d + 1)) =
            ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩ := Fin.ext (by dsimp only [r0, H]; omega)
        have hk_eq : r0 = ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩ := Fin.ext (by simp [r0])
        rw [hr_eq, hc_eq, hk_eq]
      dsimp only [sm] at hsm_u ⊢
      cases hsmw : (setMultilinearCore (d := d) commMode C).2.getD u (fun _ _ => none) r0 r0 with
      | none =>
          have h0 := hsm_u.2.1 hsmw; rw [hslot_eq] at h0; rw [h0]
          simp [AssocDAGCircuit.toMvPoly, AssocDAGCircuit.evalGateMv, evalAssocGatesMv]
      | some w =>
          have hv := hsm_u.2.2 w hsmw; rw [hslot_eq] at hv; exact hv

/-- Parse-tree degree (`≤ d`) and multilinear (`≤ 1` per variable) guarantees for both
`setMultilinearComm` and `setMultilinearNonComm` (`allParseTrees`, and `evalGateMv` support). -/
theorem setMultilinearOfMode_parseTree_bounds {F : Type} [CommSemiring F] {n d : Nat}
    (commMode : Bool) (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    let Ψ : AssocDAGCircuit F (n * d * d) :=
      if commMode then setMultilinearComm C kdeg else setMultilinearNonComm C kdeg
    (∀ u ∈ Ψ.allParseTrees, u.deg ≤ d ∧ commTreeProdDepth u ≤ C.maxProdDepth ∧
      ∀ x : Fin (n * d * d), commTreeMonom u x ≤ 1) ∧
    (∀ v α, α ∈ (Ψ.evalGateMv v).support → (∑ x : Fin (n * d * d), α x) ≤ d ∧ ∀ x, α x ≤ 1) := by
  obtain ⟨hok, _, _, _, _⟩ := setMultilinearCore_spec (d := d) commMode C hwf
  have hall_empty : (⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).allParseTrees = ∅ := by
    ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
    simp only [AssocDAGCircuit.size, List.length_singleton, Finset.mem_range] at hv
    rcases Nat.lt_one_iff.mp hv with rfl; simp [AssocDAGCircuit.gateParseTrees, evalAssocParseTrees] at huv
  have hbounds_from : ∀ Ψ : AssocDAGCircuit F (n * d * d),
      Ψ.IsConstFree → (∀ u ∈ Ψ.allParseTrees, u.deg ≤ d ∧ commTreeProdDepth u ≤ C.maxProdDepth ∧
        ∀ x : Fin (n * d * d), commTreeMonom u x ≤ 1) →
      ∀ v α, α ∈ (Ψ.evalGateMv v).support → (∑ x : Fin (n * d * d), α x) ≤ d ∧ ∀ x, α x ≤ 1 := by
    intro Ψ hcf hpt v α hα
    by_cases hv : v < Ψ.size
    · obtain ⟨u, hu, rfl⟩ := evalGateMv_support_subset_parseTrees Ψ hcf v α hα
      obtain ⟨hd1, _, hm1⟩ := hpt u (Finset.mem_biUnion.mpr ⟨v, Finset.mem_range.mpr hv, hu⟩)
      exact ⟨(commTreeMonom_sum_eq_deg u).trans_le hd1, hm1⟩
    · exfalso; have hz : Ψ.evalGateMv v = 0 := by
        dsimp only [AssocDAGCircuit.evalGateMv]; simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by rw [evalAssocGatesMv_len]; simpa [AssocDAGCircuit.size] using hv)]; rfl
      rw [hz] at hα; simp at hα
  have hshift_le1 : ∀ (t0 : LabelTree (Fin n)) (k₁ k₂ : Nat)
      (h₁ : k₁ + t0.deg ≤ d) (h₂ : k₂ + treeDepth t0 ≤ d) (x : Fin (n * d * d)),
      zMonomShiftExp t0 k₁ k₂ h₁ h₂ x ≤ 1 := fun t0 k₁ k₂ h₁ h₂ x => by
    unfold zMonomShiftExp; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases hex : ∃ v0 : Fin t0.deg, zShiftedVar d t0 k₁ k₂ h₁ h₂ v0 = x
    · obtain ⟨v0, rfl⟩ := hex; rw [Finset.sum_eq_single v0]
      · simp
      · intro v _ hne; split_ifs with h
        · exact absurd (Fin.ext (by have := congrArg Fin.val (zVarIdx_injective h).2.1; dsimp at this; omega)) hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · push Not at hex; rw [Finset.sum_eq_zero fun v _ => ite_eq_right_iff.mpr fun h => absurd h (hex v)]
      exact Nat.zero_le _
  let r0 : Fin d := ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩
  have hΨ_ok : ∀ (Ψ : AssocDAGCircuit F (n * d * d)),
      Ψ = setMultilinearOfMode commMode C kdeg →
      (∀ u ∈ Ψ.allParseTrees, u.deg ≤ d ∧ commTreeProdDepth u ≤ C.maxProdDepth ∧
        ∀ x : Fin (n * d * d), commTreeMonom u x ≤ 1) ∧
      (∀ v α, α ∈ (Ψ.evalGateMv v).support → (∑ x : Fin (n * d * d), α x) ≤ d ∧ ∀ x, α x ≤ 1) := by
    intro Ψ hΨ; subst hΨ
    have htriv : (∀ u ∈ (⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).allParseTrees,
          u.deg ≤ d ∧ commTreeProdDepth u ≤ C.maxProdDepth ∧ ∀ x, commTreeMonom u x ≤ 1) ∧
        (∀ v α, α ∈ ((⟨[.zero], 0⟩ : AssocDAGCircuit F (n * d * d)).evalGateMv v).support →
          (∑ x : Fin (n * d * d), α x) ≤ d ∧ ∀ x, α x ≤ 1) :=
      ⟨fun u hu => by rw [hall_empty] at hu; simp at hu, hbounds_from _
        (fun g hg c heq => by simp at hg; subst hg; cases heq) (fun u hu => by rw [hall_empty] at hu; simp at hu)⟩
    dsimp only [setMultilinearOfMode]
    cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) kdeg with
    | none => dsimp only; exact htriv
    | some u =>
      dsimp only
      cases hsmw : (setMultilinearCore (d := d) commMode C).2.getD u (fun _ _ => none) r0 r0 with
      | none => dsimp only; exact htriv
      | some w =>
          dsimp only
          have hpt : ∀ u' ∈ (⟨(setMultilinearCore (d := d) commMode C).1, w⟩ :
                AssocDAGCircuit F (n * d * d)).allParseTrees,
              u'.deg ≤ d ∧ commTreeProdDepth u' ≤ C.maxProdDepth ∧
              ∀ x : Fin (n * d * d), commTreeMonom u' x ≤ 1 := fun u' hu' => by
            rcases Finset.mem_biUnion.mp hu' with ⟨v, hv, huv⟩
            obtain ⟨t0, k₁, k₂, h₁, h₂, rfl⟩ := hok.2.2.2 v (Finset.mem_range.mp hv) u' huv
            have hle := commTreeProdDepth_le_maxProdDepth ⟨(setMultilinearCore (d := d) commMode C).1, w⟩ hu'
            refine ⟨by change (zShiftLabelTree t0 k₁ k₂ h₁ h₂).deg ≤ d; rw [zShiftLabelTree_deg]; omega,
              le_trans hle (list_foldl_max_le _ 0 _ (Nat.zero_le _) fun x hx => ?_),
              fun x => by rw [commTreeMonom_zShiftLabelTree]; exact hshift_le1 t0 k₁ k₂ h₁ h₂ x⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
            let lst := evalAssocProdDepths [] (setMultilinearCore (d := d) commMode C).1
            have hlen : lst.length = (setMultilinearCore (d := d) commMode C).1.length := by
              dsimp only [lst]; rw [evalAssocProdDepths_len, List.length_nil, Nat.zero_add]
            have heq : lst[idx]'hidx = lst.getD idx 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
            exact heq ▸ hok.2.2.1 idx (hlen ▸ hidx)
          exact ⟨hpt, hbounds_from _ hok.2.1 hpt⟩
  cases commMode <;> exact hΨ_ok _ rfl

/-- **MRS25 Lemma 17 (`lemma17_setMultilinearComm_correct`, guarded `[MRS25-E1]`, `[MRS25-E3]`):**
Over `[Field F]` with **`(2 : F) ≠ 0`**, `Ψ₁ := setMultilinearComm C kdeg` is well-formed,
constant-free, unambiguous, of size `≤ 3 * d^4 * C.size + 1` and depth `≤ C.maxProdDepth`,
and `Ψ₁.toMvPoly ≠ 0` iff `C.evalComm` has a nonzero degree-`(kdeg + 1)` commutative monomial. -/
theorem lemma17_setMultilinearComm_correct {F : Type} [Field F] {n d : Nat}
    (h2 : (2 : F) ≠ 0) (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    let Ψ := setMultilinearComm C kdeg
    Ψ.WellFormed = true ∧ Ψ.IsConstFree ∧ Ψ.IsUnambiguous ∧
    Ψ.size ≤ 3 * d ^ 4 * C.size + 1 ∧ Ψ.maxProdDepth ≤ C.maxProdDepth ∧
    (Ψ.toMvPoly ≠ 0 ↔ ∃ u₀ : CommTree (Fin n), u₀.deg = kdeg.val + 1 ∧ C.evalComm.2 u₀ ≠ 0) := by
  obtain ⟨hwfΨ, hcfΨ, hszΨ, hdpΨ, hunaΨ⟩ := setMultilinearComm_unambiguous C hwf kdeg
  have hev := setMultilinearOfMode_toMvPoly_eq true C hwf kdeg
  refine ⟨hwfΨ, hcfΨ, hunaΨ, hszΨ, hdpΨ, ?_⟩
  dsimp only [setMultilinearComm]
  cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) kdeg with
  | none =>
      dsimp only at hev; rw [hw] at hev; dsimp only at hev; rw [hev.1]
      refine ⟨fun h => absurd rfl h, fun ⟨u₀, hu₀, hnz⟩ => ?_⟩
      rw [C.evalComm_eq_projToComm] at hnz
      change (projToComm (0, C.evalNonComm.2)).2 u₀ ≠ 0 at hnz; rw [projToComm_eq_commProject] at hnz
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      exact False.elim (ht (hev.2 t.1 (t.2.trans hu₀)))
  | some u =>
      dsimp only at hev; rw [hw] at hev; dsimp only at hev
      obtain ⟨_, _, hp0, hp_deg, hp_match, hmv_eq⟩ := hev
      let p := (evalNonCommGates [] (homogNonAssoc C d).gates).getD u (NonAssocPoly.const 0)
      have hp_0 : (0, p.2) = p := Prod.ext hp0.symm rfl
      have hcomm_eq : ∀ u₀ : CommTree (Fin n), u₀.deg = kdeg.val + 1 →
          (projToComm p).2 u₀ = C.evalComm.2 u₀ := fun u₀ hu₀ => by
        rw [← hp_0, projToComm_eq_commProject, C.evalComm_eq_projToComm]
        change _ = (projToComm (0, C.evalNonComm.2)).2 u₀; rw [projToComm_eq_commProject]
        exact Finset.sum_congr rfl fun t _ => hp_match t.1 (t.2.trans hu₀)
      rw [hmv_eq, ← lemma16_evalPhiPoly_comm_nonzero_iff h2 ⟨Nat.succ_pos _, kdeg.isLt⟩ p hp0 hp_deg]
      constructor
      · intro hne
        obtain ⟨u₀, hu₀⟩ := Finsupp.support_nonempty_iff.mpr fun h =>
          hne (Prod.ext (by change (projToComm p).1 = 0; rw [← hp_0]; rfl) h)
        have hnz := Finsupp.mem_support_iff.mp hu₀
        have hu₀_deg : u₀.deg = kdeg.val + 1 := by
          rw [← hp_0, projToComm_eq_commProject] at hnz
          obtain ⟨t₁, _, ht₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          exact t₁.2.symm.trans (hp_deg t₁.1 (Finsupp.mem_support_iff.mpr ht₁))
        exact ⟨u₀, hu₀_deg, hcomm_eq u₀ hu₀_deg ▸ hnz⟩
      · intro ⟨u₀, hu₀, hnz⟩ h0
        have h1 : (projToComm p).2 u₀ = 0 := by rw [h0]; rfl
        rw [hcomm_eq u₀ hu₀] at h1; exact hnz h1

/-- **MRS25 Lemma 19 (`lemma19_evalPhiPoly_nonComm_nonzero_iff`):**
Over **every** `[Field F]` (including `ZMod 2` and `GF(8)`), for any constant-free degree-`du`
homogeneous `p : NonAssocPoly F n` (`1 ≤ du ≤ d`), `p ≠ (0, 0)` iff
`evalPhiPoly false p ⟨0, _⟩ ⟨du, _⟩ ⟨0, _⟩ ≠ 0`. -/
theorem lemma19_evalPhiPoly_nonComm_nonzero_iff {F : Type} [Field F] {n d du : Nat}
    (hdu : 1 ≤ du ∧ du ≤ d) (p : NonAssocPoly F n) (hp0 : p.1 = 0)
    (hp_deg : ∀ t ∈ p.2.support, t.deg = du) :
    p ≠ (0, 0) ↔
      evalPhiPoly false p ⟨0, by omega⟩ ⟨du, Nat.lt_succ_of_le hdu.2⟩ ⟨0, by omega⟩ ≠ 0 := by
  constructor
  · intro hne h0
    obtain ⟨t₀, ht₀⟩ := Finsupp.support_nonempty_iff.mpr fun h => hne (Prod.ext hp0 h)
    have ht₀_deg : t₀.deg = du := hp_deg t₀ ht₀
    have hcoeff := congrArg (fun q : MvPolynomial (Fin (n * d * d)) F =>
      q.coeff (zMonomExp t₀ (ht₀_deg ▸ hdu.2))) h0
    simp only [evalPhiPoly, Bool.false_eq_true, ↓reduceIte, Finsupp.sum, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    rw [Finset.sum_eq_single t₀] at hcoeff
    · rw [phiNonCommTree_coeff_zMonomExp hdu t₀ t₀ ht₀_deg,
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one] at hcoeff
      exact Finsupp.mem_support_iff.mp ht₀ hcoeff
    · intro t _ hne'; rw [phiNonCommTree_coeff_zMonomExp hdu t t₀ ht₀_deg,
        ite_eq_right_iff.mpr (fun h => absurd h hne'), mul_zero]
    · intro hnot; exact absurd ht₀ hnot
  · intro hne hp_eq; apply hne; simp [evalPhiPoly, show p.2 = 0 from congrArg Prod.snd hp_eq]

/-- **MRS25 Lemma 20 (`lemma20_setMultilinearNonComm_correct`, unconditional characteristic):**
Over **every** `[Field F]` (including `ZMod 2` and `GF(8)`), `Ψ₁ := setMultilinearNonComm C kdeg`
is well-formed, constant-free, unambiguous, of size `≤ 3 * d^4 * C.size + 1` and depth
`≤ C.maxProdDepth`, and `Ψ₁.toMvPoly ≠ 0` iff `C.evalNonComm` has a nonzero degree-`(kdeg + 1)`
parse tree. -/
theorem lemma20_setMultilinearNonComm_correct {F : Type} [Field F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    let Ψ := setMultilinearNonComm C kdeg
    Ψ.WellFormed = true ∧ Ψ.IsConstFree ∧ Ψ.IsUnambiguous ∧
    Ψ.size ≤ 3 * d ^ 4 * C.size + 1 ∧ Ψ.maxProdDepth ≤ C.maxProdDepth ∧
    (Ψ.toMvPoly ≠ 0 ↔ ∃ t₀ : LabelTree (Fin n), t₀.deg = kdeg.val + 1 ∧ C.evalNonComm.2 t₀ ≠ 0) := by
  obtain ⟨hwfΨ, hcfΨ, hszΨ, hdpΨ, hunaΨ⟩ := setMultilinearNonComm_unambiguous C hwf kdeg
  have hev := setMultilinearOfMode_toMvPoly_eq false C hwf kdeg
  refine ⟨hwfΨ, hcfΨ, hunaΨ, hszΨ, hdpΨ, ?_⟩
  dsimp only [setMultilinearNonComm]
  cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) kdeg with
  | none => dsimp only at hev; rw [hw] at hev; dsimp only at hev; rw [hev.1]
            exact ⟨fun h => absurd rfl h, fun ⟨t₀, ht₀, hnz⟩ => False.elim (hnz (hev.2 t₀ ht₀))⟩
  | some u =>
      dsimp only at hev; rw [hw] at hev; dsimp only at hev
      obtain ⟨_, _, hp0, hp_deg, hp_match, hmv_eq⟩ := hev
      let p := (evalNonCommGates [] (homogNonAssoc C d).gates).getD u (NonAssocPoly.const 0)
      rw [hmv_eq, ← lemma19_evalPhiPoly_nonComm_nonzero_iff ⟨Nat.succ_pos _, kdeg.isLt⟩ p hp0 hp_deg]
      have hnz_iff : p ≠ (0, 0) ↔ ∃ t₀ : LabelTree (Fin n), t₀.deg = kdeg.val + 1 ∧ C.evalNonComm.2 t₀ ≠ 0 := by
        constructor
        · intro hne; obtain ⟨t₀, ht₀⟩ := Finsupp.support_nonempty_iff.mpr fun h => hne (Prod.ext hp0 h)
          exact ⟨t₀, hp_deg t₀ ht₀, hp_match t₀ (hp_deg t₀ ht₀) ▸ Finsupp.mem_support_iff.mp ht₀⟩
        · intro ⟨t₀, ht₀, hnz⟩ h0; have h1 : p.2 t₀ = 0 := by rw [h0]; rfl
          rw [hp_match t₀ ht₀] at h1; exact hnz h1
      rw [hnz_iff]

/-- Point in `C'_d(F) × F` (or `A'_d(F) × F`) induced by `z : Fin (n * d * d) → F` via `x_i ↦ (Z_i(z), 0)`. -/
def zPointEval (F : Type) [Zero F] (n d : Nat) (z : Fin (n * d * d) → F) :
    Fin n → A'Elem F d × F :=
  fun i => (fun r c k => if h : r.val < d ∧ c.val = r.val + 1 then z (zVarIdx i ⟨r.val, h.1⟩ k) else 0, 0)

private theorem evalCdTree_zero {F : Type} [CommSemiring F] {n d : Nat} :
    ∀ t : LabelTree (Fin n), evalCdTree (fun _ : Fin n => ((0 : A'Elem F d), (0 : F))) t = (0, 0)
  | .leaf _ => rfl
  | .node l r => by
      dsimp only [evalCdTree]; rw [evalCdTree_zero l, evalCdTree_zero r]
      ext i j k <;> simp [cMul, cPrimeMul, aPrimeMul]

private theorem evalAdTree_zero {F : Type} [CommSemiring F] {n d : Nat} :
    ∀ t : LabelTree (Fin n), evalPolyInAd.evalTree (fun _ : Fin n => ((0 : A'Elem F d), (0 : F))) t = (0, 0)
  | .leaf _ => rfl
  | .node l r => by
      dsimp only [evalPolyInAd.evalTree]; rw [evalAdTree_zero l, evalAdTree_zero r]
      ext i j k <;> simp [aMul, aPrimeMul]

/-- Evaluating `f : CommNonAssocPoly F n` at `0 : Fin n → CElem F d` extracts constant term `(0, f.1)`. -/
theorem evalPolyInCd_zero {F : Type} [CommSemiring F] {n d : Nat} (f : CommNonAssocPoly F n) :
    evalPolyInCd (RingHom.id F) f (fun _ => ((0 : A'Elem F d), (0 : F))) = (0, f.1) := by
  ext i j k
  · simp only [evalPolyInCd, Finsupp.sum]; refine Finset.sum_eq_zero fun u _ => ?_
    refine Quotient.inductionOn u fun t => ?_; change f.2 (Quotient.mk _ t) * (evalCdTree _ t).1 i j k = 0
    rw [evalCdTree_zero t]; simp
  · simp only [evalPolyInCd, Finsupp.sum, RingHom.id_apply]
    have hz : ∑ x ∈ f.2.support, f.2 x * (evalCdComm (fun _ : Fin n => ((0 : A'Elem F d), (0 : F))) x).2 = 0 :=
      Finset.sum_eq_zero fun u _ => Quotient.inductionOn u fun t => by
        change f.2 (Quotient.mk _ t) * (evalCdTree _ t).2 = 0; rw [evalCdTree_zero t]; simp
    rw [hz, add_zero]

/-- Evaluating `f : NonAssocPoly F n` at `0 : Fin n → AElem F d` extracts constant term `(0, f.1)`. -/
theorem evalPolyInAd_zero {F : Type} [CommSemiring F] {n d : Nat} (f : NonAssocPoly F n) :
    evalPolyInAd (RingHom.id F) f (fun _ => ((0 : A'Elem F d), (0 : F))) = (0, f.1) := by
  ext i j k
  · simp only [evalPolyInAd, Finsupp.sum]; refine Finset.sum_eq_zero fun t _ => by rw [evalAdTree_zero t]; simp
  · simp only [evalPolyInAd, Finsupp.sum, RingHom.id_apply]
    have hz : ∑ x ∈ f.2.support, f.2 x * (evalPolyInAd.evalTree (fun _ : Fin n =>
        ((0 : A'Elem F d), (0 : F))) x).2 = 0 := Finset.sum_eq_zero fun t _ => by rw [evalAdTree_zero t]; simp
    rw [hz, add_zero]

private theorem evalPhiPoly_nonComm_eq_evalPolyInAd {F : Type} [CommSemiring F] {n d : Nat}
    (p : NonAssocPoly F n) (r c : Fin (d + 1)) (k : Fin d) :
    evalPhiPoly false p r c k = (evalPolyInAd MvPolynomial.C (0, p.2)
      (fun i => (zBasisMatrix F n d i, (0 : MvPolynomial (Fin (n * d * d)) F)))).1 r c k := by
  have ht : ∀ t : LabelTree (Fin n), evalPolyInAd.evalTree (fun i =>
      (zBasisMatrix F n d i, (0 : MvPolynomial (Fin (n * d * d)) F))) t = (phiNonCommTree F n d t, 0) := fun t => by
    induction t with | leaf _ => rfl | node l r' ihl ihr =>
      dsimp only [evalPolyInAd.evalTree, phiNonCommTree]; rw [ihl, ihr]; ext a b k' <;> simp [aMul]
  simp only [evalPhiPoly, Bool.false_eq_true, ↓reduceIte, evalPolyInAd, Finsupp.sum]
  refine Finset.sum_congr rfl fun t _ => ?_; rw [ht t]

/-- Bridging evaluation for `Theorem 4`: evaluating `(setMultilinearComm C kdeg).toMvPoly` at `z`
equals entry `(0, kdeg + 1, 0)` of `evalPolyInCd (RingHom.id F) C.evalComm (zPointEval F n d z)`. -/
theorem evalSetMultilinearComm_eq_evalPolyInCd_entry {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) (z : Fin (n * d * d) → F) :
    MvPolynomial.eval z (setMultilinearComm C kdeg).toMvPoly =
      (evalPolyInCd (RingHom.id F) C.evalComm (zPointEval F n d z)).1
        ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
        ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩ := by
  have hev := setMultilinearOfMode_toMvPoly_eq true C hwf kdeg
  let Z0 : Fin n → CElem (MvPolynomial (Fin (n * d * d)) F) d :=
    fun i => (zBasisMatrix F n d i, (0 : MvPolynomial (Fin (n * d * d)) F))
  let r0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  let c1 : Fin (d + 1) := ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
  let k0 : Fin d := ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩
  have map_aPrimeMul : ∀ (φ : MvPolynomial (Fin (n * d * d)) F →+* F)
      (A B : A'Elem (MvPolynomial (Fin (n * d * d)) F) d),
      (fun i j k => φ (aPrimeMul A B i j k)) =
        aPrimeMul (fun i j k => φ (A i j k)) (fun i j k => φ (B i j k)) := fun φ A B => by
    funext i j k; simp only [aPrimeMul]; split_ifs <;> simp [map_sum, map_mul]
  have map_cMul : ∀ (φ : MvPolynomial (Fin (n * d * d)) F →+* F)
      (x y : CElem (MvPolynomial (Fin (n * d * d)) F) d),
      mapAElem φ (cMul x y) = cMul (mapAElem φ x) (mapAElem φ y) := fun φ x y => by
    ext i j k
    · simp only [mapAElem, cMul, cPrimeMul, map_add, map_mul]
      rw [congrFun (congrFun (congrFun (map_aPrimeMul φ x.1 y.1) i) j) k,
          congrFun (congrFun (congrFun (map_aPrimeMul φ y.1 x.1) i) j) k]
    · simp [mapAElem, cMul, map_mul]
  have htree : ∀ t : LabelTree (Fin n), mapAElem (MvPolynomial.eval z) (evalCdTree Z0 t) =
      evalCdTree (zPointEval F n d z) t := fun t => by
    induction t with
    | leaf i =>
        ext r c k
        · by_cases h : r.val < d ∧ c.val = r.val + 1 <;>
            simp [evalCdTree, mapAElem, Z0, zBasisMatrix, zPointEval, h]
        · simp [evalCdTree, mapAElem, Z0, zPointEval]
    | node l r' ihl ihr => dsimp only [evalCdTree]; rw [map_cMul, ihl, ihr]
  have hevalCd : (evalPolyInCd (RingHom.id F) C.evalComm (zPointEval F n d z)).1 r0 c1 k0 =
      MvPolynomial.eval z ((evalPolyInCd MvPolynomial.C C.evalComm Z0).1 r0 c1 k0) := by
    simp only [evalPolyInCd, Finsupp.sum, map_sum, map_mul, RingHom.id_apply]
    refine Finset.sum_congr rfl fun u _ => Quotient.inductionOn u fun t => ?_
    have h1 := congrFun (congrFun (congrFun (congrArg Prod.fst (htree t)) r0) c1) k0
    simp only [mapAElem] at h1; rw [MvPolynomial.eval_C]; exact congrArg (C.evalComm.2 _ * ·) h1.symm
  rw [hevalCd]
  have hc_slice : (evalPolyInCd MvPolynomial.C C.evalComm Z0).1 r0 c1 k0 =
      (setMultilinearComm C kdeg).toMvPoly := by
    dsimp only [setMultilinearComm, Z0, r0, c1, k0]
    cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) kdeg with
    | none =>
        dsimp only at hev; rw [hw] at hev; dsimp only at hev; rw [hev.1]; simp only [evalPolyInCd, Finsupp.sum]
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases Quotient.exists_rep u with ⟨t, rfl⟩
        have hcd := congrArg Prod.fst (evalCdComm_mk_zBasis (F := F) (n := n) (d := d) t)
        change MvPolynomial.C (C.evalComm.2 (Quotient.mk _ t)) *
          (evalCdComm (fun i => (zBasisMatrix F n d i, 0)) (Quotient.mk _ t)).1
            ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
            ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩ = 0
        rw [hcd]; dsimp only
        by_cases hdeg : t.deg = kdeg.val + 1
        · have hnz := Finsupp.mem_support_iff.mp hu
          rw [C.evalComm_eq_projToComm] at hnz; change (projToComm (0, C.evalNonComm.2)).2 _ ≠ 0 at hnz
          rw [projToComm_eq_commProject] at hnz
          exact absurd (Finset.sum_eq_zero fun t' _ =>
            hev.2 t'.1 (by have htd := t'.2; change t'.1.deg = t.deg at htd; omega)) hnz
        · rw [phiCommTree_zero_m t _ _ _ (by simp [ne_comm.mp hdeg]), mul_zero]
    | some u =>
        dsimp only at hev; rw [hw] at hev; dsimp only at hev; obtain ⟨_, _, _, hp_deg, hp_match, hmv⟩ := hev
        let p := (evalNonCommGates [] (homogNonAssoc C d).gates).getD u (NonAssocPoly.const 0)
        rw [hmv, evalPhiPoly_comm_eq_evalPolyInCd p]; simp only [evalPolyInCd, Finsupp.sum]
        let S := C.evalComm.2.support ∪ (projToComm (0, p.2)).2.support
        have hsumL :
            (∑ x ∈ C.evalComm.2.support, MvPolynomial.C (C.evalComm.2 x) *
              (evalCdComm (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) =
            (∑ x ∈ S, MvPolynomial.C (C.evalComm.2 x) *
              (evalCdComm (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) :=
          Finset.sum_subset Finset.subset_union_left fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
        have hsumR :
            (∑ x ∈ (projToComm (0, p.2)).2.support, MvPolynomial.C ((projToComm (0, p.2)).2 x) *
              (evalCdComm (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) =
            (∑ x ∈ S, MvPolynomial.C ((projToComm (0, p.2)).2 x) *
              (evalCdComm (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) :=
          Finset.sum_subset Finset.subset_union_right fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
        rw [hsumL, hsumR]
        refine Finset.sum_congr rfl fun u' _ => ?_
        by_cases hd : u'.deg = kdeg.val + 1
        · rw [C.evalComm_eq_projToComm]; change MvPolynomial.C ((projToComm (0, C.evalNonComm.2)).2 u') * _ = _
          rw [projToComm_eq_commProject, projToComm_eq_commProject]
          exact congrArg (MvPolynomial.C · * _) (Finset.sum_congr rfl fun t _ => (hp_match t.1 (t.2.trans hd)).symm)
        · rcases Quotient.exists_rep u' with ⟨t, rfl⟩
          have hcd := congrArg Prod.fst (evalCdComm_mk_zBasis (F := F) (n := n) (d := d) t)
          change MvPolynomial.C (C.evalComm.2 (Quotient.mk _ t)) * _ =
            MvPolynomial.C ((projToComm (0, p.2)).2 (Quotient.mk _ t)) * _
          have hdt : t.deg ≠ kdeg.val + 1 := hd
          rw [hcd]; dsimp only
          rw [phiCommTree_zero_m t _ _ _ (by simp; omega), mul_zero, mul_zero]
  rw [hc_slice]

/-- Bridging evaluation for `Theorem 15`: evaluating `(setMultilinearNonComm C kdeg).toMvPoly` at `z`
equals entry `(0, kdeg + 1, 0)` of `evalPolyInAd (RingHom.id F) C.evalNonComm (zPointEval F n d z)`. -/
theorem evalSetMultilinearNonComm_eq_evalPolyInAd_entry {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) (z : Fin (n * d * d) → F) :
    MvPolynomial.eval z (setMultilinearNonComm C kdeg).toMvPoly =
      (evalPolyInAd (RingHom.id F) C.evalNonComm (zPointEval F n d z)).1
        ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
        ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩ := by
  have hev := setMultilinearOfMode_toMvPoly_eq false C hwf kdeg
  let Z0 : Fin n → AElem (MvPolynomial (Fin (n * d * d)) F) d :=
    fun i => (zBasisMatrix F n d i, (0 : MvPolynomial (Fin (n * d * d)) F))
  let r0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  let c1 : Fin (d + 1) := ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
  let k0 : Fin d := ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩
  have map_aMul : ∀ (φ : MvPolynomial (Fin (n * d * d)) F →+* F)
      (x y : AElem (MvPolynomial (Fin (n * d * d)) F) d),
      mapAElem φ (aMul x y) = aMul (mapAElem φ x) (mapAElem φ y) := fun φ x y => by
    ext i j k
    · simp only [mapAElem, aMul, aPrimeMul, map_add, map_mul]
      split_ifs <;> simp [map_sum, map_mul, map_zero]
    · simp [mapAElem, aMul, map_mul]
  have htree : ∀ t : LabelTree (Fin n), mapAElem (MvPolynomial.eval z) (evalPolyInAd.evalTree Z0 t) =
      evalPolyInAd.evalTree (zPointEval F n d z) t := fun t => by
    induction t with
    | leaf i =>
        ext r c k
        · by_cases h : r.val < d ∧ c.val = r.val + 1 <;>
            simp [evalPolyInAd.evalTree, mapAElem, Z0, zBasisMatrix, zPointEval, h]
        · simp [evalPolyInAd.evalTree, mapAElem, Z0, zPointEval]
    | node l r' ihl ihr => dsimp only [evalPolyInAd.evalTree]; rw [map_aMul, ihl, ihr]
  have hevalAd : (evalPolyInAd (RingHom.id F) C.evalNonComm (zPointEval F n d z)).1 r0 c1 k0 =
      MvPolynomial.eval z ((evalPolyInAd MvPolynomial.C C.evalNonComm Z0).1 r0 c1 k0) := by
    simp only [evalPolyInAd, Finsupp.sum, map_sum, map_mul, RingHom.id_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 := congrFun (congrFun (congrFun (congrArg Prod.fst (htree t)) r0) c1) k0
    simp only [mapAElem] at h1; rw [MvPolynomial.eval_C]; exact congrArg (C.evalNonComm.2 t * ·) h1.symm
  rw [hevalAd]
  have htree_phi : ∀ t : LabelTree (Fin n), (evalPolyInAd.evalTree Z0 t).1 = phiNonCommTree F n d t ∧
      (evalPolyInAd.evalTree Z0 t).2 = 0 := fun t => by
    induction t with | leaf _ => exact ⟨rfl, rfl⟩ | node l r' ihl ihr =>
      dsimp only [evalPolyInAd.evalTree, phiNonCommTree]
      refine ⟨?_, by simp [aMul, ihl.2, ihr.2]⟩; ext a b k'; simp [aMul, ihl.1, ihr.1, ihl.2, ihr.2]
  have hc_slice : (evalPolyInAd MvPolynomial.C C.evalNonComm Z0).1 r0 c1 k0 =
      (setMultilinearNonComm C kdeg).toMvPoly := by
    dsimp only [setMultilinearNonComm, Z0, r0, c1, k0]
    cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) kdeg with
    | none =>
        dsimp only at hev; rw [hw] at hev; dsimp only at hev; rw [hev.1]; simp only [evalPolyInAd, Finsupp.sum]
        refine Finset.sum_eq_zero fun t _ => ?_; rw [(htree_phi t).1]
        by_cases hdeg : t.deg = kdeg.val + 1
        · rw [hev.2 t hdeg, map_zero, zero_mul]
        · rw [phiNonCommTree_zero_m t _ _ _ (by simp [ne_comm.mp hdeg]), mul_zero]
    | some u =>
        dsimp only at hev; rw [hw] at hev; dsimp only at hev; obtain ⟨_, _, _, hp_deg, hp_match, hmv⟩ := hev
        let p := (evalNonCommGates [] (homogNonAssoc C d).gates).getD u (NonAssocPoly.const 0)
        rw [hmv, evalPhiPoly_nonComm_eq_evalPolyInAd p]; simp only [evalPolyInAd, Finsupp.sum]
        let S := C.evalNonComm.2.support ∪ p.2.support
        have hsumL :
            (∑ x ∈ C.evalNonComm.2.support, MvPolynomial.C (C.evalNonComm.2 x) *
              (evalPolyInAd.evalTree (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) =
            (∑ x ∈ S, MvPolynomial.C (C.evalNonComm.2 x) *
              (evalPolyInAd.evalTree (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) :=
          Finset.sum_subset Finset.subset_union_left fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
        have hsumR :
            (∑ x ∈ p.2.support, MvPolynomial.C (p.2 x) *
              (evalPolyInAd.evalTree (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) =
            (∑ x ∈ S, MvPolynomial.C (p.2 x) *
              (evalPolyInAd.evalTree (fun i => (zBasisMatrix F n d i, 0)) x).1
                ⟨0, Nat.zero_lt_succ d⟩ ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩
                ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) :=
          Finset.sum_subset Finset.subset_union_right fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
        rw [hsumL, hsumR]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [(htree_phi t).1]
        by_cases hd : t.deg = kdeg.val + 1
        · rw [hp_match t hd]
        · rw [phiNonCommTree_zero_m t _ _ _ (by simp [ne_comm.mp hd]), mul_zero, mul_zero]
  rw [hc_slice]

/-- **`[MRS25-E3]` Unknown-Degree Commutative Reduction (`setMultilinearComm_unknownDeg_nonzero_iff`):**
Over `[Field F]` with `(2 : F) ≠ 0`, any `C.evalComm` of total degree `≤ d` is nonzero iff either
the `0`-point probe hits its constant term OR some homogeneous slot `kdeg : Fin d` (`1 ≤ d' ≤ d`)
has `(setMultilinearComm C kdeg).toMvPoly ≠ 0`. -/
theorem setMultilinearComm_unknownDeg_nonzero_iff {F : Type} [Field F] {n d : Nat}
    (h2 : (2 : F) ≠ 0) (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true)
    (hdeg : C.evalComm.HasDegreeLe d) :
    C.evalComm ≠ (0, 0) ↔
      evalPolyInCd (RingHom.id F) C.evalComm (fun _ => ((0 : A'Elem F d), (0 : F))) ≠ (0, 0) ∨
      ∃ kdeg : Fin d, (setMultilinearComm C kdeg).toMvPoly ≠ 0 := by
  rw [evalPolyInCd_zero]; constructor
  · intro hne; by_cases hc : C.evalComm.1 ≠ 0
    · exact Or.inl fun h => hc (congrArg Prod.snd h)
    · push Not at hc
      obtain ⟨u₀, hu₀⟩ := Finsupp.support_nonempty_iff.mpr fun h => hne (Prod.ext hc h)
      have h1 := commTree_one_le_deg u₀; have hd := hdeg u₀ hu₀
      let kdeg : Fin d := ⟨u₀.deg - 1, by omega⟩
      exact Or.inr ⟨kdeg, (lemma17_setMultilinearComm_correct h2 C hwf kdeg).2.2.2.2.2.mpr
        ⟨u₀, by simp [kdeg]; omega, Finsupp.mem_support_iff.mp hu₀⟩⟩
  · rintro (hc | ⟨kdeg, hk⟩) h0
    · apply hc; rw [h0]
    · obtain ⟨u₀, _, hnz⟩ := (lemma17_setMultilinearComm_correct h2 C hwf kdeg).2.2.2.2.2.mp hk
      apply hnz; rw [h0]; rfl

/-- **`[MRS25-E3]` Unknown-Degree Noncommutative Reduction (`setMultilinearNonComm_unknownDeg_nonzero_iff`):**
Over **every** `[Field F]`, any `C.evalNonComm` of total degree `≤ d` is nonzero iff either
the `0`-point probe hits its constant term OR some homogeneous slot `kdeg : Fin d` (`1 ≤ d' ≤ d`)
has `(setMultilinearNonComm C kdeg).toMvPoly ≠ 0`. -/
theorem setMultilinearNonComm_unknownDeg_nonzero_iff {F : Type} [Field F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (hdeg : C.evalNonComm.HasDegreeLe d) :
    C.evalNonComm ≠ (0, 0) ↔
      evalPolyInAd (RingHom.id F) C.evalNonComm (fun _ => ((0 : A'Elem F d), (0 : F))) ≠ (0, 0) ∨
      ∃ kdeg : Fin d, (setMultilinearNonComm C kdeg).toMvPoly ≠ 0 := by
  rw [evalPolyInAd_zero]; constructor
  · intro hne; by_cases hc : C.evalNonComm.1 ≠ 0
    · exact Or.inl fun h => hc (congrArg Prod.snd h)
    · push Not at hc
      obtain ⟨t₀, ht₀⟩ := Finsupp.support_nonempty_iff.mpr fun h => hne (Prod.ext hc h)
      have h1 := t₀.one_le_deg; have hd := hdeg t₀ ht₀
      let kdeg : Fin d := ⟨t₀.deg - 1, by omega⟩
      exact Or.inr ⟨kdeg, (lemma20_setMultilinearNonComm_correct C hwf kdeg).2.2.2.2.2.mpr
        ⟨t₀, by simp [kdeg]; omega, Finsupp.mem_support_iff.mp ht₀⟩⟩
  · rintro (hc | ⟨kdeg, hk⟩) h0
    · apply hc; rw [h0]
    · obtain ⟨t₀, _, hnz⟩ := (lemma20_setMultilinearNonComm_correct C hwf kdeg).2.2.2.2.2.mp hk
      apply hnz; rw [h0]; rfl

/-- **`[MRS25-E3]` Witness (`mrs25_e3_l1313_collision_witness`):**
Verifies both halves of `[MRS25-E3]`: (1) the buggy diagonal slice `[k₁ + d₂, k₁ + d₂, k₂ + 1]`
vanishes identically on `x₀` whereas `[k₁ + d₂, k₁ + d_g, k₂ + 1]` (`d_g = d₁ + d₂ = 2`) is
nonzero (`X (zVarIdx 0 1 1) ≠ 0`); (2) for `C = x₀ * x₁` (`deg = 2`) embedded at `d = 3`, the
top slot `kdeg = 2` is zero while the unknown-degree union finds `kdeg = 1` (`≠ 0`). -/
theorem mrs25_e3_l1313_collision_witness :
    phiCommTree ℚ 2 2 (.leaf ⟨0, by decide⟩) ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 ∧
    phiCommTree ℚ 2 2 (.leaf ⟨0, by decide⟩) ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ≠ 0 ∧
    (let C : NonAssocArithCircuit ℚ 2 := ⟨[.var ⟨0, by decide⟩, .var ⟨1, by decide⟩, .mul 0 1], 2⟩
     (setMultilinearComm (d := 3) C ⟨2, by decide⟩).toMvPoly = 0 ∧
     (setMultilinearComm (d := 3) C ⟨1, by decide⟩).toMvPoly ≠ 0) := by
  refine ⟨by simp [phiCommTree, zBasisMatrix], ?_, ?_⟩
  · intro h
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (2 * 2 * 2)) ℚ =>
      p.coeff (Finsupp.single (zVarIdx ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩) 1)) h
    simp [phiCommTree, zBasisMatrix] at hcoeff
  · dsimp only
    let C : NonAssocArithCircuit ℚ 2 := ⟨[.var ⟨0, by decide⟩, .var ⟨1, by decide⟩, .mul 0 1], 2⟩
    have hwf : C.WellFormed = true := by decide
    have hc_supp : ∀ t : LabelTree (Fin 2), C.evalNonComm.2 t ≠ 0 →
        t = .node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩) := fun t ht => by
      have hmul : mulNonConst (Finsupp.single (LabelTree.leaf ⟨0, by decide⟩) (1 : ℚ))
          (Finsupp.single (LabelTree.leaf ⟨1, by decide⟩) 1) t ≠ 0 := by
        simpa [C, NonAssocArithCircuit.evalNonComm, evalNonCommGates, NonAssocPoly.var, NonAssocPoly.mul] using ht
      cases t with
      | leaf _ => simp [mulNonConst] at hmul
      | node l r =>
          rw [mulNonConst_apply_node] at hmul
          have hl : l = .leaf ⟨0, by decide⟩ := by
            by_contra hne; exact hmul (by rw [Finsupp.single_eq_of_ne hne, zero_mul])
          have hr : r = .leaf ⟨1, by decide⟩ := by
            by_contra hne; exact hmul (by rw [Finsupp.single_eq_of_ne hne, mul_zero])
          rw [hl, hr]
    have ht0 : C.evalNonComm.2 (.node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩)) = 1 := by
      simp [C, NonAssocArithCircuit.evalNonComm, evalNonCommGates, NonAssocPoly.var, NonAssocPoly.mul,
        mulNonConst_apply_node]
    have hcomm1 : C.evalNonComm.2 (.node (.leaf ⟨1, by decide⟩) (.leaf ⟨0, by decide⟩)) = 0 := by
      simp [C, NonAssocArithCircuit.evalNonComm, evalNonCommGates, NonAssocPoly.var, NonAssocPoly.mul,
        mulNonConst_apply_node]
    have hnz_comm : C.evalComm.2 (Quotient.mk _ (.node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩))) ≠ 0 := by
      let u0 : CommTree (Fin 2) :=
        Quotient.mk (commTreeSetoid (Fin 2)) (.node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩))
      rw [C.evalComm_eq_projToComm]; change (projToComm (0, C.evalNonComm.2)).2 u0 ≠ 0
      rw [projToComm_eq_commProject]
      let targetT : LabelTreeDeg (Fin 2) u0.deg := ⟨.node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩), rfl⟩
      have hrel_cases : ∀ a : LabelTree (Fin 2),
          CommTreeRel a (.node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩)) →
          a = .node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩) ∨
          a = .node (.leaf ⟨1, by decide⟩) (.leaf ⟨0, by decide⟩) := fun a ha => by
        cases ha with
        | node hl hr => cases hl; cases hr; exact Or.inl rfl
        | swap hl hr => cases hl; cases hr; exact Or.inr rfl
      have hpos : ∀ t' ∈ commTreeFiber u0, C.evalNonComm.2 t'.1 = if t' = targetT then 1 else 0 := fun t' ht' => by
        rcases hrel_cases t'.1 (Quotient.exact ((mem_commTreeFiber_iff u0 t').mp ht')) with h1 | h2
        · have heq : t' = targetT := Subtype.ext h1; simp only [heq, ↓reduceIte]; exact ht0
        · have hne : t' ≠ targetT := fun h => by
            have := congrArg Subtype.val h; rw [h2] at this; cases this
          rw [ite_eq_right_iff.mpr fun h => absurd h hne, h2]; exact hcomm1
      unfold commProject
      rw [Finset.sum_congr rfl hpos, Finset.sum_ite_eq']
      simp [show targetT ∈ commTreeFiber u0 by simp [commTreeFiber, u0, targetT]]
    constructor
    · by_contra hne
      obtain ⟨u, hdu, hcnz⟩ := (lemma17_setMultilinearComm_correct (by norm_num) C hwf ⟨2, by decide⟩).2.2.2.2.2.mp hne
      rw [C.evalComm_eq_projToComm] at hcnz; change (projToComm (0, C.evalNonComm.2)).2 u ≠ 0 at hcnz
      rw [projToComm_eq_commProject] at hcnz; obtain ⟨t', _, htnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcnz
      have hdeg_t' := t'.2; rw [hc_supp t'.1 htnz, hdu] at hdeg_t'; cases hdeg_t'
    · exact (lemma17_setMultilinearComm_correct (by norm_num) C hwf ⟨1, by decide⟩).2.2.2.2.2.mpr ⟨_, rfl, hnz_comm⟩

/-- **`[MRS25-E4]` Constant-Elimination / `1`-Indexed Initialization Witness (`mrs25_e4_one_indexed_witness`):**
Every output and internal gate of `setMultilinearComm C kdeg` and `setMultilinearNonComm C kdeg`
has zero constant-term coefficient (`coeff 0 = 0`) for **all** `C : NonAssocArithCircuit F n`,
enabling clean `1`-indexed depth induction (`M_1`..`M_Δ`) without `M_0` or `v_1` collisions. -/
theorem mrs25_e4_one_indexed_witness {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (kdeg : Fin d) :
    (∀ v, ((setMultilinearComm C kdeg).evalGateMv v).coeff 0 = 0) ∧
    (∀ v, ((setMultilinearNonComm C kdeg).evalGateMv v).coeff 0 = 0) :=
  ⟨fun v => evalGateMv_coeff_zero_of_constFree _ (setMultilinearComm_unambiguous C hwf kdeg).2.1 v,
   fun v => evalGateMv_coeff_zero_of_constFree _ (setMultilinearNonComm_unambiguous C hwf kdeg).2.1 v⟩

end PNP.MRS25CommutativePITReductionCore

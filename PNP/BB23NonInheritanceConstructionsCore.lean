/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BB23HomogenizationAndBalasCore

/-!
# Polyhedral Domains and Non-Inheritance Constructions

This module constructs the canonical polyhedral domains and non-inheritance counterexamples of
Steffen Borgwardt and Matthias Brugger, *Circuits in extended formulations*, *Discrete Optimization*
**54** (2024), 100825 (`doi:10.1016/j.disopt.2024.100825`, `arXiv:2208.05467v2`), §§2–5, purely
over `ℚ` and `ℕ`:

1. **Minimal-Description Witness Engine & Standard Domains (`Section 1`):**
   - `isMinimalDesc_of_fullDim_strict_witness` proves `IsMinimalDesc S.poly S` from a strictly
     interior point `xstar` and per-row tight-only witnesses `w i`.
   - Exact minimal descriptions, vertices, and circuits for `orthantCone m`, `hypercube m`, and
     `unitSimplex m`.
2. **Low-Dimensional Non-Inheritance Projections (`Section 2`, Lemmas 3 & 5 part I):**
   - `piNM n m` (`3 ≤ n`, `n + 1 ≤ m`) mapping `orthantCone m` onto `coneR n` (Lemma 3) and
     `unitSimplex m` onto `polyP n` (Lemma 5), showing `stdBasis 2` is a non-edge polyhedral
     circuit missing from the projected circuit images and every `piNMLM n m (stdBasis j)`
     (`j ≤ n`) is an extreme ray of `coneR n`. (Lemma 4 `piCube` and edge-direction
     characterizations continue in `BB23ParametricAndDisjointConstructionsCore`.)
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.BB23NonInheritanceConstructionsCore

open PNP.RationalPolyhedronBitSizeCore PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore

/-! ## Section 1: Minimal-Description Witness Engine and Standard Domains -/

section StandardDomains

/-- Standard basis vector `e_k` in `ℚ^n`. -/
def stdBasis {n : ℕ} (k : Fin n) : Fin n → ℚ := Pi.single k 1

/-- Coordinate evaluation of `stdBasis`. -/
theorem stdBasis_apply {n : ℕ} (k j : Fin n) :
    stdBasis k j = if j = k then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

/-- Dot product on the left with `stdBasis k`. -/
theorem stdBasis_dotProduct {n : ℕ} (k : Fin n) (x : Fin n → ℚ) :
    stdBasis k ⬝ᵥ x = x k := by
  simp only [stdBasis, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Dot product on the right with `stdBasis k`. -/
theorem dotProduct_stdBasis {n : ℕ} (x : Fin n → ℚ) (k : Fin n) :
    x ⬝ᵥ stdBasis k = x k := by
  rw [dotProduct_comm, stdBasis_dotProduct]

/-- Every standard basis vector is nonzero. -/
theorem stdBasis_ne_zero {n : ℕ} (k : Fin n) : stdBasis k ≠ 0 := by
  intro h
  have h1 := congrFun h k
  simp [stdBasis] at h1

/-- Helper: if `S : LinSys 0 q n` admits a strictly interior point `xstar` and per-row witness
points `w i` tight exclusively on row `i`, then `S` is a minimal description of `S.poly` with
`affDir S.poly = ⊤` and `affDim S.poly = n`. -/
theorem isMinimalDesc_of_fullDim_strict_witness {q n : ℕ} (S : LinSys 0 q n)
    (xstar : Fin n → ℚ) (hxstar : ∀ r : Fin q, (S.B *ᵥ xstar) r < S.d r)
    (w : Fin q → Fin n → ℚ)
    (hw : ∀ i : Fin q, (S.B *ᵥ w i) i = S.d i ∧ ∀ j : Fin q, j ≠ i → (S.B *ᵥ w i) j < S.d j) :
    IsMinimalDesc S.poly S ∧ affDir S.poly = ⊤ ∧ affDim S.poly = n := by
  have hA0 : ∀ z : Fin n → ℚ, S.A *ᵥ z = 0 := fun _ => funext fun i => i.elim0
  have hAb : ∀ z : Fin n → ℚ, S.A *ᵥ z = S.b := fun _ => funext fun i => i.elim0
  have hxstar_mem : xstar ∈ S.poly := ⟨hAb xstar, fun r => le_of_lt (hxstar r)⟩
  have hrel := S.exists_relInt_and_affDir_eq_ker ⟨xstar, hxstar_mem⟩
    (fun r => ⟨xstar, hxstar_mem, hxstar r⟩)
  have hker_top : LinearMap.ker S.A.mulVecLin = ⊤ := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_top, iff_true]
    exact hA0 v
  have haff_top : affDir S.poly = ⊤ := hrel.2.trans hker_top
  have hdim_eq : affDim S.poly = n := by
    unfold affDim
    rw [haff_top, finrank_top, Module.finrank_fin_fun]
  have hw_mem : ∀ i : Fin q, w i ∈ S.poly := fun i =>
    ⟨hAb (w i), fun j => by
      by_cases hji : j = i
      · rw [hji]; exact le_of_eq (hw i).1
      · exact le_of_lt ((hw i).2 j hji)⟩
  refine ⟨⟨rfl, hker_top.trans haff_top.symm, fun i => ?_, fun i j hne heq => ?_⟩,
    haff_top, hdim_eq⟩
  · let F := {x ∈ S.poly | (S.B *ᵥ x) i = S.d i}
    have hwi_F : w i ∈ F := ⟨hw_mem i, (hw i).1⟩
    have hF_ne : F.Nonempty := ⟨w i, hwi_F⟩
    have hF_ss : F ⊂ S.poly := by
      rw [Set.ssubset_iff_of_subset fun _ h => h.1]
      exact ⟨xstar, hxstar_mem, fun h => by linarith [h.2, hxstar i]⟩
    have hF_face : IsFace S.poly F :=
      ⟨fun _ h => h.1, Or.inr ⟨S.B i, S.d i, fun x hx => hx.2 i, rfl⟩⟩
    have haff_lt := affDim_lt_of_proper_face hF_ne hF_ss hF_face
    have hker_F : ∀ v ∈ affDir S.poly, S.B i ⬝ᵥ v = 0 → v ∈ affDir F := by
      intro v _ hvi
      let off := Finset.univ.erase i
      obtain ⟨t, ht_pos, hw_poly⟩ : ∃ t : ℚ, 0 < t ∧ w i + t • v ∈ S.poly := by
        by_cases hoff : off.Nonempty
        · let M : ℚ := off.sup' hoff (fun j => |(S.B *ᵥ v) j| / (S.d j - (S.B *ᵥ w i) j)) + 1
          have hM_pos : 0 < M := by
            have hoff_keep : off.Nonempty := hoff
            rcases hoff_keep with ⟨j0, hj0⟩
            have hj0_ne : j0 ≠ i := (Finset.mem_erase.mp hj0).1
            have hden : 0 < S.d j0 - (S.B *ᵥ w i) j0 := sub_pos.mpr ((hw i).2 j0 hj0_ne)
            have hle : |(S.B *ᵥ v) j0| / (S.d j0 - (S.B *ᵥ w i) j0) ≤
                off.sup' hoff (fun j => |(S.B *ᵥ v) j| / (S.d j - (S.B *ᵥ w i) j)) :=
              Finset.le_sup' (fun j => |(S.B *ᵥ v) j| / (S.d j - (S.B *ᵥ w i) j)) hj0
            have hnn : 0 ≤ |(S.B *ᵥ v) j0| / (S.d j0 - (S.B *ᵥ w i) j0) :=
              div_nonneg (abs_nonneg _) (le_of_lt hden)
            linarith
          refine ⟨M⁻¹, inv_pos.mpr hM_pos, hAb _, fun j => ?_⟩
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · rw [hji]
            change (S.B *ᵥ w i) i + M⁻¹ * (S.B i ⬝ᵥ v) ≤ S.d i
            rw [hvi, mul_zero, add_zero]
            exact le_of_eq (hw i).1
          · have hj_mem : j ∈ off := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have hden : 0 < S.d j - (S.B *ᵥ w i) j := sub_pos.mpr ((hw i).2 j hji)
            have hratio : |(S.B *ᵥ v) j| / (S.d j - (S.B *ᵥ w i) j) ≤ M := by
              have hle := Finset.le_sup'
                (fun k => |(S.B *ᵥ v) k| / (S.d k - (S.B *ᵥ w i) k)) hj_mem
              linarith
            have hmul : |(S.B *ᵥ v) j| ≤ M * (S.d j - (S.B *ᵥ w i) j) :=
              (div_le_iff₀ hden).mp hratio
            have hinv : M⁻¹ * (S.B *ᵥ v) j ≤ S.d j - (S.B *ᵥ w i) j := by
              have hle_abs : (S.B *ᵥ v) j ≤ M * (S.d j - (S.B *ᵥ w i) j) :=
                le_trans (le_abs_self _) hmul
              have h1 := mul_le_mul_of_nonneg_left hle_abs (inv_nonneg.mpr (le_of_lt hM_pos))
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hM_pos), one_mul] at h1
              exact h1
            linarith
        · refine ⟨1, zero_lt_one, hAb _, fun j => ?_⟩
          by_cases hji : j = i
          · rw [hji, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            change (S.B *ᵥ w i) i + 1 * (S.B i ⬝ᵥ v) ≤ S.d i
            rw [hvi, mul_zero, add_zero]
            exact le_of_eq (hw i).1
          · exact absurd ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩ hoff
      have hw_eps_F : w i + t • v ∈ F := by
        refine ⟨hw_poly, ?_⟩
        change S.B i ⬝ᵥ (w i + t • v) = S.d i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hvi, mul_zero, add_zero]
        exact (hw i).1
      have hv_eq : v = t⁻¹ • ((w i + t • v) - w i) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w i + t • v, hw_eps_F, w i, hwi_F, rfl⟩)
    have haff_le := affDim_le_face_add_one (S.B i) (S.d i) hker_F
    have hF_eq' : F = {x ∈ S.poly | S.B i ⬝ᵥ x = S.d i} := rfl
    rw [← hF_eq'] at haff_le
    dsimp only [F] at haff_lt haff_le ⊢
    exact ⟨hF_ne, hF_ss, hF_face, by omega⟩
  · have hmem : w i ∈ {x ∈ S.poly | (S.B *ᵥ x) i = S.d i} := ⟨hw_mem i, (hw i).1⟩
    rw [heq] at hmem
    linarith [hmem.2, (hw i).2 j hne.symm]

/-- For a minimal description `S` of `P`, every facet `F` of `P` corresponds to a row `r` of
`S.B` whose row vector vanishes on `affDir F`. -/
theorem minimalDesc_facet_row_vanishes {p q n : ℕ} {P : Set (Fin n → ℚ)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) {F : Set (Fin n → ℚ)} (hF : IsFacet P F) :
    ∃ r : Fin q, F = {x ∈ P | (S.B *ᵥ x) r = S.d r} ∧ ∀ v ∈ affDir F, S.B r ⬝ᵥ v = 0 := by
  obtain ⟨r, hr_eq, _⟩ := every_facet_of_minimalDesc hmin hF
  refine ⟨r, hr_eq, fun v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, ha, b, hb, rfl⟩
    rw [hr_eq] at ha hb
    rw [dotProduct_sub]
    have ha' : S.B r ⬝ᵥ a = S.d r := ha.2
    have hb' : S.B r ⬝ᵥ b = S.d r := hb.2
    linarith
  | zero => simp
  | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]

/-- Linear system for the nonnegative orthant `orthantCone m = {x : Fin m → ℚ | ∀ i, 0 ≤ x i}`. -/
def orthantSys (m : ℕ) : LinSys 0 m m := ⟨0, 0, -1, 0⟩

/-- The nonnegative orthant `ℚ^m_{≥ 0}`. -/
def orthantCone (m : ℕ) : Set (Fin m → ℚ) := {x | ∀ i : Fin m, 0 ≤ x i}

/-- `(orthantSys m).poly = orthantCone m`. -/
theorem orthantSys_poly (m : ℕ) : (orthantSys m).poly = orthantCone m := by
  ext x
  simp only [LinSys.poly, orthantSys, orthantCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hB⟩ i
    have hi := hB i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply] at hi
    linarith
  · intro hx
    refine ⟨funext fun i => i.elim0, fun i => ?_⟩
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply]
    linarith [hx i]

/-- `orthantSys m` is pointed. -/
theorem orthantSys_isPointed (m : ℕ) : IsPointed (orthantSys m) := by
  intro y _ hB
  rw [orthantSys, Matrix.neg_mulVec, Matrix.one_mulVec] at hB
  exact neg_eq_zero.mp hB

/-- `orthantSys m` is a minimal description of `orthantCone m`. -/
theorem orthantSys_isMinimalDesc (m : ℕ) :
    IsMinimalDesc (orthantCone m) (orthantSys m) ∧ affDir (orthantCone m) = ⊤ ∧
      affDim (orthantCone m) = m := by
  have h := isMinimalDesc_of_fullDim_strict_witness (orthantSys m) (fun _ => 1)
    (fun r => by simp [orthantSys, Matrix.neg_mulVec])
    (fun i j => if j = i then 0 else 1)
    (fun i => ⟨by simp [orthantSys, Matrix.neg_mulVec],
      fun j hji => by simp [orthantSys, Matrix.neg_mulVec, hji]⟩)
  rwa [orthantSys_poly] at h

/-- Circuits of `orthantCone m` are precisely nonzero scalar multiples `c • stdBasis i`. -/
theorem orthantCone_circuits (m : ℕ) (g : Fin m → ℚ) :
    IsPolyCircuit (orthantCone m) g ↔ ∃ (i : Fin m) (c : ℚ), c ≠ 0 ∧ g = c • stdBasis i := by
  rw [isPolyCircuit_iff_isCircuit (orthantSys_isMinimalDesc m).1]
  have hsupp_eq : ∀ z : Fin m → ℚ, supp ((orthantSys m).B *ᵥ z) = supp z := by
    intro z; ext i; simp [orthantSys, Matrix.neg_mulVec, mem_supp_iff]
  constructor
  · rintro ⟨_, hg0, hgmin⟩
    have hex : ∃ i : Fin m, g i ≠ 0 := by
      by_contra hno; push Not at hno; exact hg0 (funext hno)
    rcases hex with ⟨i, hi⟩
    have heA : (orthantSys m).A *ᵥ stdBasis i = 0 := funext fun r => r.elim0
    have hsub : supp ((orthantSys m).B *ᵥ stdBasis i) ⊆ supp ((orthantSys m).B *ᵥ g) := by
      rw [hsupp_eq, hsupp_eq]
      intro j hj
      rw [mem_supp_iff, stdBasis_apply] at hj
      split_ifs at hj with hji
      · subst hji; exact mem_supp_iff.mpr hi
      · exact absurd rfl hj
    have heq := hgmin (stdBasis i) heA (stdBasis_ne_zero i) hsub
    rw [hsupp_eq, hsupp_eq] at heq
    refine ⟨i, g i, hi, funext fun j => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    split_ifs with hji
    · subst hji; ring
    · rw [mul_zero]
      by_contra hgj
      have hj_mem : j ∈ supp g := mem_supp_iff.mpr hgj
      rw [← heq, mem_supp_iff, stdBasis_apply] at hj_mem
      simp [hji] at hj_mem
  · rintro ⟨i, c, hc, rfl⟩
    refine ⟨funext fun r => r.elim0, smul_ne_zero hc (stdBasis_ne_zero i), fun y _ hy0 hsub => ?_⟩
    rw [hsupp_eq, hsupp_eq] at hsub ⊢
    rw [supp_smul hc] at hsub ⊢
    have hsub' : ∀ j : Fin m, y j ≠ 0 → j = i := fun j hj => by
      have hm := hsub (mem_supp_iff.mpr hj)
      rw [mem_supp_iff, stdBasis_apply] at hm
      by_contra hji
      simp [hji] at hm
    have hyi : y i ≠ 0 := by
      by_contra hyi0; apply hy0; ext j
      by_cases hji : j = i
      · subst hji; exact hyi0
      · by_contra hne; exact hji (hsub' j hne)
    ext j
    simp only [mem_supp_iff, stdBasis_apply]
    split_ifs with hji
    · subst hji; simp [hyi]
    · simp only [ne_eq, not_true_eq_false, iff_false, not_not]
      by_contra hne; exact hji (hsub' j hne)

/-- Linear system for the unit hypercube `hypercube m = [0, 1]^m`. -/
def hypercubeSys (m : ℕ) : LinSys 0 (m + m) m :=
  ⟨0, 0,
   Matrix.of fun r c =>
     if r.val < m then (if c.val = r.val then -1 else 0)
     else (if c.val = r.val - m then 1 else 0),
   fun r => if r.val < m then 0 else 1⟩

/-- The unit hypercube `[0, 1]^m ⊆ ℚ^m`. -/
def hypercube (m : ℕ) : Set (Fin m → ℚ) := {x | ∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1}

private theorem hypercubeSys_row_lt {m : ℕ} (x : Fin m → ℚ) (i : Fin m) :
    ((hypercubeSys m).B *ᵥ x) ⟨i.val, by omega⟩ = -x i := by
  change (hypercubeSys m).B ⟨i.val, by omega⟩ ⬝ᵥ x = -x i
  simp only [hypercubeSys, Matrix.of_apply, dotProduct, i.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci
    have hcne : c.val ≠ i.val := fun h => hci (Fin.ext h)
    simp [hcne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem hypercubeSys_row_ge {m : ℕ} (x : Fin m → ℚ) (i : Fin m) :
    ((hypercubeSys m).B *ᵥ x) ⟨m + i.val, by omega⟩ = x i := by
  change (hypercubeSys m).B ⟨m + i.val, by omega⟩ ⬝ᵥ x = x i
  have hnot : ¬ (m + i.val < m) := by omega
  simp only [hypercubeSys, Matrix.of_apply, dotProduct, hnot, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · have hsub : m + i.val - m = i.val := by omega
    simp [hsub]
  · intro c _ hci
    have hcne : c.val ≠ i.val := fun h => hci (Fin.ext h)
    simp [hcne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `(hypercubeSys m).poly = hypercube m`. -/
theorem hypercubeSys_poly (m : ℕ) : (hypercubeSys m).poly = hypercube m := by
  ext x
  simp only [LinSys.poly, hypercube, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hB⟩ i
    have h1 := hB ⟨i.val, by omega⟩
    rw [hypercubeSys_row_lt] at h1
    have h1d : (hypercubeSys m).d ⟨i.val, by omega⟩ = 0 := by simp [hypercubeSys, i.isLt]
    have h2 := hB ⟨m + i.val, by omega⟩
    rw [hypercubeSys_row_ge] at h2
    have h2d : (hypercubeSys m).d ⟨m + i.val, by omega⟩ = 1 := by
      have hn : ¬ (m + i.val < m) := by omega
      simp [hypercubeSys, hn]
    exact ⟨by linarith, by linarith⟩
  · intro hx
    refine ⟨funext fun r => r.elim0, fun r => ?_⟩
    by_cases hr : r.val < m
    · let i : Fin m := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hreq, hypercubeSys_row_lt]
      have hd : (hypercubeSys m).d ⟨i.val, by omega⟩ = 0 := by simp [hypercubeSys, i.isLt]
      rw [hd]; linarith [(hx i).1]
    · let i : Fin m := ⟨r.val - m, by omega⟩
      have hreq : r = ⟨m + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hreq, hypercubeSys_row_ge]
      have hd : (hypercubeSys m).d ⟨m + i.val, by omega⟩ = 1 := by
        have hn : ¬ (m + i.val < m) := by omega
        simp [hypercubeSys, hn]
      rw [hd]; exact (hx i).2

/-- `hypercube m` is bounded (`|x i| ≤ 1`) and nonempty (`0 ∈ hypercube m`). -/
theorem hypercube_bounded_nonempty (m : ℕ) :
    IsBounded (hypercube m) ∧ (hypercube m).Nonempty :=
  ⟨⟨1, fun _ hx i => abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩⟩,
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩

/-- `hypercubeSys m` is pointed. -/
theorem hypercubeSys_isPointed (m : ℕ) : IsPointed (hypercubeSys m) := by
  refine (hypercubeSys m).isPointed_of_isBounded ?_ ?_
  · rw [hypercubeSys_poly]; exact (hypercube_bounded_nonempty m).2
  · rw [hypercubeSys_poly]; exact (hypercube_bounded_nonempty m).1

/-- `hypercubeSys m` is a minimal description of `hypercube m`. -/
theorem hypercubeSys_isMinimalDesc (m : ℕ) :
    IsMinimalDesc (hypercube m) (hypercubeSys m) ∧ affDir (hypercube m) = ⊤ ∧
      affDim (hypercube m) = m := by
  let xstar : Fin m → ℚ := fun _ => 1 / 2
  let w : Fin (m + m) → Fin m → ℚ := fun r j =>
    if r.val < m then (if j.val = r.val then 0 else 1 / 2)
    else (if j.val = r.val - m then 1 else 1 / 2)
  have hxstar : ∀ r : Fin (m + m), ((hypercubeSys m).B *ᵥ xstar) r < (hypercubeSys m).d r := by
    intro r
    by_cases hr : r.val < m
    · let i : Fin m := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      have hd : (hypercubeSys m).d r = 0 := by simp [hypercubeSys, hr]
      rw [hd, hreq, hypercubeSys_row_lt]; norm_num [xstar]
    · let i : Fin m := ⟨r.val - m, by omega⟩
      have hreq : r = ⟨m + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hd : (hypercubeSys m).d r = 1 := by simp [hypercubeSys, hr]
      rw [hd, hreq, hypercubeSys_row_ge]; norm_num [xstar]
  have hw : ∀ r : Fin (m + m), ((hypercubeSys m).B *ᵥ w r) r = (hypercubeSys m).d r ∧
      ∀ s : Fin (m + m), s ≠ r → ((hypercubeSys m).B *ᵥ w r) s < (hypercubeSys m).d s := by
    intro r
    by_cases hr : r.val < m
    · let i : Fin m := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      have hri_d : (hypercubeSys m).d r = 0 := by simp [hypercubeSys, hr]
      refine ⟨by rw [hri_d, hreq, hypercubeSys_row_lt]; simp [w, hr, i], fun s hs => ?_⟩
      by_cases hs_lt : s.val < m
      · let j : Fin m := ⟨s.val, hs_lt⟩
        have hseq : s = ⟨j.val, by omega⟩ := Fin.ext rfl
        have hsd : (hypercubeSys m).d s = 0 := by simp [hypercubeSys, hs_lt]
        have hjne : j.val ≠ r.val := fun h => hs (Fin.ext (by dsimp [j] at h; exact h))
        rw [hsd, hseq, hypercubeSys_row_lt]
        simp [w, hr, hjne]
      · let j : Fin m := ⟨s.val - m, by omega⟩
        have hseq : s = ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hsd : (hypercubeSys m).d s = 1 := by simp [hypercubeSys, hs_lt]
        rw [hsd, hseq, hypercubeSys_row_ge]
        dsimp [w, j]; simp only [hr, ↓reduceIte]
        split_ifs <;> norm_num
    · let i : Fin m := ⟨r.val - m, by omega⟩
      have hreq : r = ⟨m + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hri_d : (hypercubeSys m).d r = 1 := by simp [hypercubeSys, hr]
      refine ⟨by rw [hri_d, hreq, hypercubeSys_row_ge]; simp [w, i], fun s hs => ?_⟩
      by_cases hs_lt : s.val < m
      · let j : Fin m := ⟨s.val, hs_lt⟩
        have hseq : s = ⟨j.val, by omega⟩ := Fin.ext rfl
        have hsd : (hypercubeSys m).d s = 0 := by simp [hypercubeSys, hs_lt]
        rw [hsd, hseq, hypercubeSys_row_lt]
        dsimp [w]; simp only [hr, ↓reduceIte]
        split_ifs <;> norm_num
      · let j : Fin m := ⟨s.val - m, by omega⟩
        have hseq : s = ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hsd : (hypercubeSys m).d s = 1 := by simp [hypercubeSys, hs_lt]
        have hjne : j.val ≠ r.val - m := fun h => hs (Fin.ext (by dsimp [j] at h; omega))
        rw [hsd, hseq, hypercubeSys_row_ge]
        simp [w, hr, hjne]; norm_num
  have h := isMinimalDesc_of_fullDim_strict_witness (hypercubeSys m) xstar hxstar w hw
  rwa [hypercubeSys_poly] at h

/-- Vertices of `hypercube m` are precisely the `{0, 1}^m` vectors. -/
theorem hypercube_isVertex_iff (m : ℕ) (v : Fin m → ℚ) :
    IsVertex (hypercube m) v ↔ ∀ i : Fin m, v i = 0 ∨ v i = 1 := by
  rw [← hypercubeSys_poly, isVertex_iff_feasible_basicSol (hypercubeSys m) v, hypercubeSys_poly]
  constructor
  · rintro ⟨_, _, hker⟩ i
    by_contra hno
    push Not at hno
    have he := hker (stdBasis i) (funext fun r => r.elim0) fun r hr => by
      by_cases hrm : r.val < m
      · let j : Fin m := ⟨r.val, hrm⟩
        have hreq : r = ⟨j.val, by omega⟩ := Fin.ext rfl
        have hd : (hypercubeSys m).d r = 0 := by simp [hypercubeSys, hrm]
        rw [hd, hreq, hypercubeSys_row_lt] at hr
        rw [hreq, hypercubeSys_row_lt]
        by_cases hji : j = i
        · rw [hji] at hr; exact absurd (by linarith) hno.1
        · simp [stdBasis_apply, hji]
      · let j : Fin m := ⟨r.val - m, by omega⟩
        have hreq : r = ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hd : (hypercubeSys m).d r = 1 := by simp [hypercubeSys, hrm]
        rw [hd, hreq, hypercubeSys_row_ge] at hr
        rw [hreq, hypercubeSys_row_ge]
        by_cases hji : j = i
        · rw [hji] at hr; exact absurd hr hno.2
        · simp [stdBasis_apply, hji]
    exact stdBasis_ne_zero i he
  · intro hv
    refine ⟨fun i => by rcases hv i with h | h <;> rw [h] <;> norm_num,
      funext fun r => r.elim0, fun y _ hy => funext fun i => ?_⟩
    rcases hv i with h0 | h1
    · have hrow := hy ⟨i.val, by omega⟩ (by
        rw [hypercubeSys_row_lt, show (hypercubeSys m).d ⟨i.val, by omega⟩ = 0 by
          simp [hypercubeSys, i.isLt], h0, neg_zero])
      rw [hypercubeSys_row_lt] at hrow
      exact neg_eq_zero.mp hrow
    · have hrow := hy ⟨m + i.val, by omega⟩ (by
        rw [hypercubeSys_row_ge, show (hypercubeSys m).d ⟨m + i.val, by omega⟩ = 1 by
          have hn : ¬ (m + i.val < m) := by omega
          simp [hypercubeSys, hn], h1])
      rw [hypercubeSys_row_ge] at hrow
      exact hrow

/-- Circuits of `hypercube m` are precisely nonzero scalar multiples `c • stdBasis i`. -/
theorem hypercube_circuits (m : ℕ) (g : Fin m → ℚ) :
    IsPolyCircuit (hypercube m) g ↔ ∃ (i : Fin m) (c : ℚ), c ≠ 0 ∧ g = c • stdBasis i := by
  rw [isPolyCircuit_iff_isCircuit (hypercubeSys_isMinimalDesc m).1]
  have hsupp_sub : ∀ u v : Fin m → ℚ,
      supp ((hypercubeSys m).B *ᵥ u) ⊆ supp ((hypercubeSys m).B *ᵥ v) ↔ supp u ⊆ supp v := by
    intro u v
    constructor
    · intro hsub i hi
      have hmem : (⟨i.val, by omega⟩ : Fin (m + m)) ∈ supp ((hypercubeSys m).B *ᵥ u) := by
        rw [mem_supp_iff, hypercubeSys_row_lt, neg_ne_zero]
        exact mem_supp_iff.mp hi
      have hm := hsub hmem
      rw [mem_supp_iff, hypercubeSys_row_lt, neg_ne_zero] at hm
      exact mem_supp_iff.mpr hm
    · intro hsub r hr
      rw [mem_supp_iff] at hr ⊢
      by_cases hrm : r.val < m
      · let j : Fin m := ⟨r.val, hrm⟩
        have hreq : r = ⟨j.val, by omega⟩ := Fin.ext rfl
        rw [hreq, hypercubeSys_row_lt, neg_ne_zero] at hr ⊢
        exact mem_supp_iff.mp (hsub (mem_supp_iff.mpr hr))
      · let j : Fin m := ⟨r.val - m, by omega⟩
        have hreq : r = ⟨m + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hreq, hypercubeSys_row_ge] at hr ⊢
        exact mem_supp_iff.mp (hsub (mem_supp_iff.mpr hr))
  have hsupp_eq : ∀ u v : Fin m → ℚ,
      supp ((hypercubeSys m).B *ᵥ u) = supp ((hypercubeSys m).B *ᵥ v) ↔ supp u = supp v :=
    fun u v => ⟨fun h => Finset.Subset.antisymm
        ((hsupp_sub u v).mp (h ▸ Finset.Subset.rfl))
        ((hsupp_sub v u).mp (h.symm ▸ Finset.Subset.rfl)),
      fun h => Finset.Subset.antisymm
        ((hsupp_sub u v).mpr (h ▸ Finset.Subset.rfl))
        ((hsupp_sub v u).mpr (h.symm ▸ Finset.Subset.rfl))⟩
  constructor
  · rintro ⟨_, hg0, hgmin⟩
    have hex : ∃ i : Fin m, g i ≠ 0 := by
      by_contra hno; push Not at hno; exact hg0 (funext hno)
    rcases hex with ⟨i, hi⟩
    have hsub : supp (stdBasis i) ⊆ supp g := fun j hj => by
      rw [mem_supp_iff, stdBasis_apply] at hj
      split_ifs at hj with hji
      · subst hji; exact mem_supp_iff.mpr hi
      · exact absurd rfl hj
    have heq := (hsupp_eq (stdBasis i) g).mp
      (hgmin (stdBasis i) (funext fun r => r.elim0) (stdBasis_ne_zero i)
        ((hsupp_sub (stdBasis i) g).mpr hsub))
    refine ⟨i, g i, hi, funext fun j => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    split_ifs with hji
    · subst hji; ring
    · rw [mul_zero]
      by_contra hgj
      have hj := mem_supp_iff.mpr hgj
      rw [← heq, mem_supp_iff, stdBasis_apply] at hj
      simp [hji] at hj
  · rintro ⟨i, c, hc, rfl⟩
    refine ⟨funext fun r => r.elim0, smul_ne_zero hc (stdBasis_ne_zero i), fun y _ hy0 hsub => ?_⟩
    rw [hsupp_sub, supp_smul hc] at hsub
    rw [hsupp_eq, supp_smul hc]
    have hsub' : ∀ j : Fin m, y j ≠ 0 → j = i := fun j hj => by
      have hm := hsub (mem_supp_iff.mpr hj)
      rw [mem_supp_iff, stdBasis_apply] at hm
      by_contra hji
      simp [hji] at hm
    have hyi : y i ≠ 0 := by
      by_contra hyi0; apply hy0; ext j
      by_cases hji : j = i
      · subst hji; exact hyi0
      · by_contra hne; exact hji (hsub' j hne)
    ext j
    simp only [mem_supp_iff, stdBasis_apply]
    split_ifs with hji
    · subst hji; simp [hyi]
    · simp only [ne_eq, not_true_eq_false, iff_false, not_not]
      by_contra hne; exact hji (hsub' j hne)

/-- Every standard basis vector `stdBasis i` is an edge direction of `hypercube m`. -/
theorem stdBasis_isEdgeDir_hypercube {m : ℕ} (i : Fin m) :
    IsEdgeDir (hypercube m) (stdBasis i) := by
  have h0V : IsVertex (hypercube m) 0 := (hypercube_isVertex_iff m 0).mpr fun _ => Or.inl rfl
  have hiV : IsVertex (hypercube m) (stdBasis i) :=
    (hypercube_isVertex_iff m (stdBasis i)).mpr fun j => by
      rw [stdBasis_apply]; split_ifs <;> simp
  let c : Fin m → ℚ := fun j => if j = i then 0 else -1
  have hmem_pair : ∀ y ∈ ({stdBasis i, 0} : Set (Fin m → ℚ)), y ∈ hypercube m := fun y hy => by
    rcases hy with rfl | rfl
    · exact fun j => by rw [stdBasis_apply]; split_ifs <;> norm_num
    · exact fun _ => ⟨le_rfl, zero_le_one⟩
  have hconv : Convex ℚ (hypercube m) := by
    rw [← hypercubeSys_poly]; exact (hypercubeSys m).poly_convex
  have hface : IsFace (hypercube m) (convexHull ℚ {stdBasis i, 0}) := by
    refine ⟨convexHull_min hmem_pair hconv, Or.inr ⟨c, 0, fun x hx => ?_, ?_⟩⟩
    · simp only [c, dotProduct]
      exact Finset.sum_nonpos fun j _ => by
        split_ifs
        · simp
        · linarith [(hx j).1]
    · ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨convexHull_min hmem_pair hconv hx, ?_⟩
        let ψ : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
          { toFun := fun z => c ⬝ᵥ z
            map_add' := fun a b => dotProduct_add c a b
            map_smul' := fun r a => by simp [dotProduct_smul] }
        change x ∈ ψ ⁻¹' {0}
        refine convexHull_min (fun y hy => ?_) ((convex_singleton 0).linear_preimage ψ) hx
        rcases hy with rfl | rfl
        · change c ⬝ᵥ stdBasis i = 0
          rw [dotProduct_stdBasis]; simp [c]
        · change c ⬝ᵥ 0 = 0
          simp
      · rintro ⟨hxP, hcx⟩
        have hzero : ∀ j : Fin m, j ≠ i → x j = 0 := fun j hji => by
          by_contra hj_ne
          have hj_pos : 0 < x j := lt_of_le_of_ne (hxP j).1 (Ne.symm hj_ne)
          have hsum_neg : c ⬝ᵥ x < 0 := by
            simp only [c, dotProduct]
            have hsum_lt : (∑ k : Fin m, (if k = i then (0 : ℚ) else -1) * x k) <
                ∑ _k : Fin m, (0 : ℚ) :=
              Finset.sum_lt_sum (fun k _ => by split_ifs <;> linarith [(hxP k).1])
                ⟨j, Finset.mem_univ j, by simp [hji, hj_pos]⟩
            simpa using hsum_lt
          linarith
        have hx_eq : x = x i • stdBasis i + (1 - x i) • 0 := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero,
            add_zero, stdBasis_apply]
          split_ifs with hji
          · subst hji; ring
          · exact (hzero j hji).trans (mul_zero _).symm
        rw [hx_eq]
        exact (convex_convexHull ℚ _)
          (subset_convexHull ℚ _ (by simp))
          (subset_convexHull ℚ _ (by simp))
          (hxP i).1 (sub_nonneg.mpr (hxP i).2) (by ring)
  exact ⟨stdBasis_ne_zero i, Or.inr ⟨stdBasis i, 0, ⟨stdBasis_ne_zero i, hiV, h0V, hface⟩,
    1, one_ne_zero, by simp⟩⟩

/-- All circuits of `hypercube m` are edge directions. -/
theorem hypercube_isEdgeDir_iff (m : ℕ) (g : Fin m → ℚ) :
    IsEdgeDir (hypercube m) g ↔ IsPolyCircuit (hypercube m) g := by
  constructor
  · intro hg
    rw [isPolyCircuit_iff_isCircuit (hypercubeSys_isMinimalDesc m).1]
    rw [← hypercubeSys_poly] at hg
    exact isEdgeDir_isCircuit hg
  · intro hg
    rw [hypercube_circuits] at hg
    rcases hg with ⟨i, c, hc, rfl⟩
    obtain ⟨_, hray | ⟨u, v, hadj, k, hk, hEq⟩⟩ := stdBasis_isEdgeDir_hypercube i
    · rcases hray with ⟨r, hr, k, hk, hr_eq⟩
      exact ⟨smul_ne_zero hc (stdBasis_ne_zero i),
        Or.inl ⟨r, hr, c * k, mul_ne_zero hc hk, by rw [hr_eq, smul_smul]⟩⟩
    · exact ⟨smul_ne_zero hc (stdBasis_ne_zero i),
        Or.inr ⟨u, v, hadj, c * k, mul_ne_zero hc hk, by rw [hEq, smul_smul]⟩⟩

/-- Linear system for the unit simplex `unitSimplex m = {x ≥ 0 | ∑ x ≤ 1}`. -/
def unitSimplexSys (m : ℕ) : LinSys 0 (m + 1) m :=
  ⟨0, 0,
   Matrix.of fun r c => if r.val < m then (if c.val = r.val then -1 else 0) else 1,
   fun r => if r.val < m then 0 else 1⟩

/-- The unit simplex `{x : Fin m → ℚ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
def unitSimplex (m : ℕ) : Set (Fin m → ℚ) :=
  {x | (∀ i : Fin m, 0 ≤ x i) ∧ (∑ i : Fin m, x i) ≤ 1}

private theorem unitSimplexSys_row_lt {m : ℕ} (x : Fin m → ℚ) (i : Fin m) :
    ((unitSimplexSys m).B *ᵥ x) ⟨i.val, by omega⟩ = -x i := by
  change (unitSimplexSys m).B ⟨i.val, by omega⟩ ⬝ᵥ x = -x i
  simp only [unitSimplexSys, Matrix.of_apply, dotProduct, i.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci
    have hcne : c.val ≠ i.val := fun h => hci (Fin.ext h)
    simp [hcne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem unitSimplexSys_row_last {m : ℕ} (x : Fin m → ℚ) :
    ((unitSimplexSys m).B *ᵥ x) ⟨m, by omega⟩ = ∑ i : Fin m, x i := by
  change (unitSimplexSys m).B ⟨m, by omega⟩ ⬝ᵥ x = ∑ i : Fin m, x i
  have hnot : ¬ (m < m) := by omega
  simp [unitSimplexSys, dotProduct]

/-- `(unitSimplexSys m).poly = unitSimplex m`. -/
theorem unitSimplexSys_poly (m : ℕ) : (unitSimplexSys m).poly = unitSimplex m := by
  ext x
  simp only [LinSys.poly, unitSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hB⟩
    refine ⟨fun i => ?_, ?_⟩
    · have hi := hB ⟨i.val, by omega⟩
      rw [unitSimplexSys_row_lt] at hi
      have hd : (unitSimplexSys m).d ⟨i.val, by omega⟩ = 0 := by simp [unitSimplexSys, i.isLt]
      linarith
    · have hl := hB ⟨m, by omega⟩
      rw [unitSimplexSys_row_last] at hl
      have hd : (unitSimplexSys m).d ⟨m, by omega⟩ = 1 := by simp [unitSimplexSys]
      linarith
  · rintro ⟨hx0, hxsum⟩
    refine ⟨funext fun r => r.elim0, fun r => ?_⟩
    by_cases hr : r.val < m
    · let i : Fin m := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hreq, unitSimplexSys_row_lt]
      have hd : (unitSimplexSys m).d ⟨i.val, by omega⟩ = 0 := by simp [unitSimplexSys, i.isLt]
      rw [hd]; linarith [hx0 i]
    · have hreq : r = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      rw [hreq, unitSimplexSys_row_last]
      have hd : (unitSimplexSys m).d ⟨m, by omega⟩ = 1 := by simp [unitSimplexSys]
      rw [hd]; exact hxsum

/-- `unitSimplex m` is bounded (`|x i| ≤ 1`) and nonempty. -/
theorem unitSimplex_bounded_nonempty (m : ℕ) :
    IsBounded (unitSimplex m) ∧ (unitSimplex m).Nonempty := by
  refine ⟨⟨1, fun x hx i => abs_le.mpr ⟨by linarith [hx.1 i], ?_⟩⟩,
    ⟨0, fun _ => le_rfl, by simp⟩⟩
  have hle : x i ≤ ∑ j : Fin m, x j :=
    Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  linarith [hx.2]

/-- `unitSimplexSys m` is pointed. -/
theorem unitSimplexSys_isPointed (m : ℕ) : IsPointed (unitSimplexSys m) := by
  refine (unitSimplexSys m).isPointed_of_isBounded ?_ ?_
  · rw [unitSimplexSys_poly]; exact (unitSimplex_bounded_nonempty m).2
  · rw [unitSimplexSys_poly]; exact (unitSimplex_bounded_nonempty m).1

/-- `unitSimplexSys m` is a minimal description of `unitSimplex m` for `1 ≤ m`. -/
theorem unitSimplexSys_isMinimalDesc {m : ℕ} (hm : 1 ≤ m) :
    IsMinimalDesc (unitSimplex m) (unitSimplexSys m) ∧ affDir (unitSimplex m) = ⊤ ∧
      affDim (unitSimplex m) = m := by
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  let xstar : Fin m → ℚ := fun _ => 1 / (2 * (m : ℚ))
  let w : Fin (m + 1) → Fin m → ℚ := fun r j =>
    if r.val < m then (if j.val = r.val then 0 else 1 / (m : ℚ))
    else 1 / (m : ℚ)
  have hxstar : ∀ r : Fin (m + 1),
      ((unitSimplexSys m).B *ᵥ xstar) r < (unitSimplexSys m).d r := by
    intro r
    by_cases hr : r.val < m
    · let i : Fin m := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      have hd : (unitSimplexSys m).d r = 0 := by simp [unitSimplexSys, hr]
      rw [hd, hreq, unitSimplexSys_row_lt]
      have hpos : (0 : ℚ) < 1 / (2 * (m : ℚ)) := by positivity
      dsimp only [xstar]; linarith
    · have hreq : r = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      have hd : (unitSimplexSys m).d r = 1 := by simp [unitSimplexSys, hr]
      rw [hd, hreq, unitSimplexSys_row_last]
      have hsum : (∑ _i : Fin m, (1 / (2 * (m : ℚ)))) = 1 / 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hm_pos]
      dsimp only [xstar]; rw [hsum]; norm_num
  have hw : ∀ r : Fin (m + 1), ((unitSimplexSys m).B *ᵥ w r) r = (unitSimplexSys m).d r ∧
      ∀ s : Fin (m + 1), s ≠ r → ((unitSimplexSys m).B *ᵥ w r) s < (unitSimplexSys m).d s := by
    intro r
    by_cases hr : r.val < m
    · let i : Fin m := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      have hdm : (unitSimplexSys m).d r = 0 := by simp [unitSimplexSys, hr]
      refine ⟨by rw [hdm, hreq, unitSimplexSys_row_lt]; simp [w, hr, i], fun s hs => ?_⟩
      by_cases hs_lt : s.val < m
      · let j : Fin m := ⟨s.val, hs_lt⟩
        have hseq : s = ⟨j.val, by omega⟩ := Fin.ext rfl
        have hsd : (unitSimplexSys m).d s = 0 := by simp [unitSimplexSys, hs_lt]
        have hsne : j.val ≠ r.val := fun h => hs (Fin.ext (by dsimp [j] at h; exact h))
        rw [hsd, hseq, unitSimplexSys_row_lt]
        simp only [w, hr, ↓reduceIte, hsne, j]
        have hpos : (0 : ℚ) < 1 / (m : ℚ) := by positivity
        linarith
      · have hseq : s = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := s.isLt; omega)
        have hsd : (unitSimplexSys m).d s = 1 := by simp [unitSimplexSys, hs_lt]
        rw [hsd, hseq, unitSimplexSys_row_last]
        have hsum : (∑ j : Fin m, w r j) = ((m : ℚ) - 1) / (m : ℚ) := by
          rw [← Finset.add_sum_erase _ (fun j => w r j) (Finset.mem_univ i)]
          have hwi0 : w r i = 0 := by simp [w, hr, i]
          have hrest : (∑ j ∈ Finset.univ.erase i, w r j) =
              ((m - 1 : ℕ) : ℚ) * (1 / (m : ℚ)) := by
            have hcongr : ∑ j ∈ Finset.univ.erase i, w r j =
                ∑ _j ∈ Finset.univ.erase i, (1 / (m : ℚ)) :=
              Finset.sum_congr rfl fun j hj => by
                have hjne : j.val ≠ r.val := fun h =>
                  (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [i]; exact h))
                simp [w, hr, hjne]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin, nsmul_eq_mul]
          rw [hwi0, zero_add, hrest]
          have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
            rw [Nat.cast_sub hm, Nat.cast_one]
          rw [hcast]; ring
        rw [hsum]
        exact (div_lt_one hm_pos).mpr (by linarith)
    · have hreq : r = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      have hdm : (unitSimplexSys m).d r = 1 := by simp [unitSimplexSys, hr]
      refine ⟨by
          have hcongr : ∑ j : Fin m, w r j = ∑ _j : Fin m, (1 / (m : ℚ)) :=
            Finset.sum_congr rfl fun j _ => by simp [w, hr]
          rw [hdm, hreq, unitSimplexSys_row_last, ← hreq, hcongr, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hm_pos],
        fun s _ => ?_⟩
      have hs_lt : s.val < m := by
        by_contra hno
        have hs_m : s = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := s.isLt; omega)
        exact absurd (hs_m.trans hreq.symm) (by
          intro heq
          have : s.val = r.val := congrArg Fin.val heq
          omega)
      let j : Fin m := ⟨s.val, hs_lt⟩
      have hseq : s = ⟨j.val, by omega⟩ := Fin.ext rfl
      have hsd : (unitSimplexSys m).d s = 0 := by simp [unitSimplexSys, hs_lt]
      rw [hsd, hseq, unitSimplexSys_row_lt]
      simp only [w, hr, ↓reduceIte]
      have hpos : (0 : ℚ) < 1 / (m : ℚ) := by positivity
      linarith
  have h := isMinimalDesc_of_fullDim_strict_witness (unitSimplexSys m) xstar hxstar w hw
  rwa [unitSimplexSys_poly] at h

/-- Circuits of `unitSimplex m` (`1 ≤ m`) are nonzero multiples of `stdBasis i` or
`stdBasis i - stdBasis j` (`i ≠ j`). -/
theorem unitSimplex_circuits {m : ℕ} (hm : 1 ≤ m) (g : Fin m → ℚ) :
    IsPolyCircuit (unitSimplex m) g ↔
      (∃ (i : Fin m) (c : ℚ), c ≠ 0 ∧ g = c • stdBasis i) ∨
      (∃ (i j : Fin m) (c : ℚ), i ≠ j ∧ c ≠ 0 ∧ g = c • (stdBasis i - stdBasis j)) := by
  rw [isPolyCircuit_iff_isCircuit (unitSimplexSys_isMinimalDesc hm).1]
  have hsupp_mem_lt : ∀ (z : Fin m → ℚ) (i : Fin m),
      (⟨i.val, by omega⟩ : Fin (m + 1)) ∈ supp ((unitSimplexSys m).B *ᵥ z) ↔ z i ≠ 0 := by
    intro z i; rw [mem_supp_iff, unitSimplexSys_row_lt, neg_ne_zero]
  have hsupp_mem_last : ∀ (z : Fin m → ℚ),
      (⟨m, by omega⟩ : Fin (m + 1)) ∈ supp ((unitSimplexSys m).B *ᵥ z) ↔
        (∑ i : Fin m, z i) ≠ 0 := by
    intro z; rw [mem_supp_iff, unitSimplexSys_row_last]
  have hA0 : ∀ z : Fin m → ℚ, (unitSimplexSys m).A *ᵥ z = 0 := fun _ => funext fun r => r.elim0
  constructor
  · rintro ⟨_, hg0, hgmin⟩
    have hex : ∃ i : Fin m, g i ≠ 0 := by
      by_contra hno; push Not at hno; exact hg0 (funext hno)
    rcases hex with ⟨i, hi⟩
    by_cases hsum : (∑ k : Fin m, g k) = 0
    · have hexj : ∃ j : Fin m, j ≠ i ∧ g j ≠ 0 := by
        by_contra hno; push Not at hno
        have hzero : ∑ k : Fin m, g k = g i := by
          rw [← Finset.add_sum_erase _ g (Finset.mem_univ i)]
          have h0 : ∑ k ∈ Finset.univ.erase i, g k = 0 := Finset.sum_eq_zero fun k hk => by
            by_contra hgk; exact hgk (hno k (Finset.mem_erase.mp hk).1)
          rw [h0, add_zero]
        exact hi (hzero.symm.trans hsum)
      rcases hexj with ⟨j, hji, hj⟩
      let y := stdBasis i - stdBasis j
      have hy_ne : y ≠ 0 := fun h => by
        have := congrFun h i; simp [y, stdBasis_apply, hji.symm] at this
      have hsub : supp ((unitSimplexSys m).B *ᵥ y) ⊆ supp ((unitSimplexSys m).B *ᵥ g) := by
        intro r hr
        by_cases hrm : r.val < m
        · let k : Fin m := ⟨r.val, hrm⟩
          have hreq : r = ⟨k.val, by omega⟩ := Fin.ext rfl
          rw [hreq, hsupp_mem_lt] at hr ⊢
          simp only [y, Pi.sub_apply, stdBasis_apply] at hr
          by_cases hki : k = i
          · rw [hki]; exact hi
          · by_cases hkj : k = j
            · rw [hkj]; exact hj
            · simp [hki, hkj] at hr
        · have hreq : r = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
          rw [hreq, hsupp_mem_last] at hr
          exfalso; apply hr
          simp [y, stdBasis_apply, Finset.sum_sub_distrib]
      have heq := hgmin y (hA0 y) hy_ne hsub
      have hgk_zero : ∀ k : Fin m, k ≠ i → k ≠ j → g k = 0 := fun k hki hkj => by
        by_contra hgk
        have hk_mem : (⟨k.val, by omega⟩ : Fin (m + 1)) ∈ supp ((unitSimplexSys m).B *ᵥ g) :=
          (hsupp_mem_lt g k).mpr hgk
        rw [← heq, hsupp_mem_lt] at hk_mem
        simp [y, stdBasis_apply, hki, hkj] at hk_mem
      have hgj_eq : g j = -g i := by
        have hsum_ij : g i + g j = ∑ k : Fin m, g k := by
          rw [← Finset.add_sum_erase _ g (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
          have h0 : ∑ k ∈ (Finset.univ.erase i).erase j, g k = 0 :=
            Finset.sum_eq_zero fun k hk =>
              hgk_zero k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                (Finset.mem_erase.mp hk).1
          rw [h0, add_zero]
        linarith
      refine Or.inr ⟨i, j, g i, hji.symm, hi, funext fun k => ?_⟩
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply]
      by_cases hki : k = i
      · subst hki; simp [hji.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, hgj_eq]
        · simp [hki, hkj, hgk_zero k hki hkj]
    · have hsub : supp ((unitSimplexSys m).B *ᵥ stdBasis i) ⊆
          supp ((unitSimplexSys m).B *ᵥ g) := by
        intro r hr
        by_cases hrm : r.val < m
        · let k : Fin m := ⟨r.val, hrm⟩
          have hreq : r = ⟨k.val, by omega⟩ := Fin.ext rfl
          rw [hreq, hsupp_mem_lt] at hr ⊢
          simp only [stdBasis_apply] at hr
          split_ifs at hr with hri
          · rw [hri]; exact hi
          · exact absurd rfl hr
        · have hreq : r = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
          rw [hreq, hsupp_mem_last]; exact hsum
      have heq := hgmin (stdBasis i) (hA0 _) (stdBasis_ne_zero i) hsub
      refine Or.inl ⟨i, g i, hi, funext fun k => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
      split_ifs with hki
      · subst hki; ring
      · rw [mul_zero]
        by_contra hgk
        have hk_mem : (⟨k.val, by omega⟩ : Fin (m + 1)) ∈ supp ((unitSimplexSys m).B *ᵥ g) :=
          (hsupp_mem_lt g k).mpr hgk
        rw [← heq, hsupp_mem_lt, stdBasis_apply] at hk_mem
        simp [hki] at hk_mem
  · rintro (⟨i, c, hc, rfl⟩ | ⟨i, j, c, hij, hc, rfl⟩)
    · refine ⟨hA0 _, smul_ne_zero hc (stdBasis_ne_zero i), fun y _ hy0 hsub => ?_⟩
      have hsub_supp : supp y ⊆ {i} := fun k hk => by
        rw [Finset.mem_singleton]
        by_contra hki
        have hm := hsub ((hsupp_mem_lt y k).mpr (mem_supp_iff.mp hk))
        rw [hsupp_mem_lt, Pi.smul_apply, smul_eq_mul, stdBasis_apply] at hm
        simp [hki] at hm
      have hyi : y i ≠ 0 := by
        by_contra hyi0; apply hy0; ext k
        by_cases hki : k = i
        · subst hki; exact hyi0
        · by_contra hne
          exact hki (Finset.mem_singleton.mp (hsub_supp (mem_supp_iff.mpr hne)))
      have hysum : (∑ k : Fin m, y k) ≠ 0 := by
        have hsum_i : ∑ k : Fin m, y k = y i := by
          rw [← Finset.add_sum_erase _ y (Finset.mem_univ i)]
          have h0 : ∑ k ∈ Finset.univ.erase i, y k = 0 := Finset.sum_eq_zero fun k hk => by
            by_contra hyk
            exact (Finset.mem_erase.mp hk).1
              (Finset.mem_singleton.mp (hsub_supp (mem_supp_iff.mpr hyk)))
          rw [h0, add_zero]
        rwa [hsum_i]
      ext r
      by_cases hrm : r.val < m
      · let k : Fin m := ⟨r.val, hrm⟩
        have hreq : r = ⟨k.val, by omega⟩ := Fin.ext rfl
        rw [hreq, hsupp_mem_lt, hsupp_mem_lt, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        by_cases hki : k = i
        · simp [hki, hyi, hc]
        · simp only [hki, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false, iff_false, not_not]
          by_contra hne
          exact hki (Finset.mem_singleton.mp (hsub_supp (mem_supp_iff.mpr hne)))
      · have hreq : r = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
        rw [hreq, hsupp_mem_last, hsupp_mem_last]
        have hsum_c : (∑ k : Fin m, (c • stdBasis i) k) = c := by
          simp [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        rw [hsum_c]; simp [hysum, hc]
    · have hne0 : stdBasis i - stdBasis j ≠ 0 := fun h => by
        have := congrFun h i
        simp [stdBasis_apply, hij] at this
      refine ⟨hA0 _, smul_ne_zero hc hne0, fun y _ hy0 hsub => ?_⟩
      have hsub_supp : ∀ k : Fin m, y k ≠ 0 → k = i ∨ k = j := fun k hyk => by
        have hm := hsub ((hsupp_mem_lt y k).mpr hyk)
        rw [hsupp_mem_lt, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply,
          stdBasis_apply] at hm
        by_contra hno; push Not at hno
        simp [hno.1, hno.2] at hm
      have hsum_y : (∑ k : Fin m, y k) = 0 := by
        by_contra hne
        have hm := hsub ((hsupp_mem_last y).mpr hne)
        rw [hsupp_mem_last] at hm
        apply hm
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply, mul_sub]
        simp [Finset.sum_sub_distrib]
      have hy_ij : y i + y j = 0 := by
        have hsum_eq : y i + y j = ∑ k : Fin m, y k := by
          rw [← Finset.add_sum_erase _ y (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ y (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have h0 : ∑ k ∈ (Finset.univ.erase i).erase j, y k = 0 :=
            Finset.sum_eq_zero fun k hk => by
              by_contra hyk
              rcases hsub_supp k hyk with rfl | rfl
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 rfl
              · exact (Finset.mem_erase.mp hk).1 rfl
          rw [h0, add_zero]
        linarith
      have hyi : y i ≠ 0 := by
        by_contra hyi0
        have hyj0 : y j = 0 := by linarith
        apply hy0; ext k
        by_contra hyk
        rcases hsub_supp k hyk with rfl | rfl <;> contradiction
      have hyj : y j ≠ 0 := fun h => hyi (by linarith)
      ext r
      by_cases hrm : r.val < m
      · let k : Fin m := ⟨r.val, hrm⟩
        have hreq : r = ⟨k.val, by omega⟩ := Fin.ext rfl
        rw [hreq, hsupp_mem_lt, hsupp_mem_lt, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          stdBasis_apply, stdBasis_apply]
        by_cases hki : k = i
        · simp [hki, hij, hyi, hc]
        · by_cases hkj : k = j
          · simp [hkj, hij.symm, hyj, hc]
          · simp only [hki, hkj, ↓reduceIte, sub_self, mul_zero, ne_eq, not_true_eq_false,
              iff_false, not_not]
            by_contra hyk
            rcases hsub_supp _ hyk with h1 | h2 <;> contradiction
      · have hreq : r = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
        rw [hreq, hsupp_mem_last, hsupp_mem_last, hsum_y]
        have hsum_c : (∑ k : Fin m, (c • (stdBasis i - stdBasis j)) k) = 0 := by
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply, mul_sub]
          simp [Finset.sum_sub_distrib]
        rw [hsum_c]

end StandardDomains

/-! ## Section 2: `Π_{n,m}`, `R_n`, `P_n`, and `C_m` (Lemmas 3, 4, 5) -/

section LowDimNonInheritance

/-- The projection matrix `Π_{n,m} ∈ ℚ^{n × m}` for `3 ≤ n`, `n + 1 ≤ m`. -/
def piNM (n m : ℕ) : Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun r c =>
    if r.val = 0 then (if c.val = 0 then 2 else if c.val = 1 then 1 else 0)
    else if r.val = 1 then (if c.val = 2 then 2 else if c.val = 3 then 1 else 0)
    else if r.val = 2 then (if c.val = 1 then 1 else if c.val = 3 then 1 else 0)
    else (if c.val = r.val + 1 then 2 else 0)

/-- The linear map `x ↦ Π_{n,m} *ᵥ x`. -/
def piNMLM (n m : ℕ) : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) := (piNM n m).mulVecLin

private theorem piNM_mulVec_zero {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (y : Fin m → ℚ) :
    (piNM n m *ᵥ y) ⟨0, by omega⟩ = 2 * y ⟨0, by omega⟩ + y ⟨1, by omega⟩ := by
  change (piNM n m ⟨0, by omega⟩) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct, ↓reduceIte]
  let f0 : Fin m → ℚ := fun c => if c = ⟨0, by omega⟩ then 2 * y c else 0
  let f1 : Fin m → ℚ := fun c => if c = ⟨1, by omega⟩ then y c else 0
  have hcongr : ∀ c : Fin m, (if c.val = 0 then (2 : ℚ) else if c.val = 1 then 1 else 0) * y c =
      f0 c + f1 c := fun c => by
    dsimp only [f0, f1]
    by_cases h0 : c.val = 0
    · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
      rw [hc0]; dsimp only
      have hc01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hc01, ↓reduceIte, add_zero]
    · by_cases h1 : c.val = 1
      · have hc1 : c = ⟨1, by omega⟩ := Fin.ext h1
        rw [hc1]; dsimp only
        have h10n : (1 : ℕ) ≠ 0 := by omega
        have hc10 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h10n, hc10, ↓reduceIte, zero_add, one_mul]
      · have hc0 : c ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hc1 : c ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h0, h1, hc0, hc1, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hcongr c, Finset.sum_add_distrib]
  simp only [f0, f1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem piNM_mulVec_one {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (y : Fin m → ℚ) :
    (piNM n m *ᵥ y) ⟨1, by omega⟩ = 2 * y ⟨2, by omega⟩ + y ⟨3, by omega⟩ := by
  change (piNM n m ⟨1, by omega⟩) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct]
  have h0ne : ¬ ((1 : ℕ) = 0) := by omega
  simp only [h0ne, ↓reduceIte]
  let f2 : Fin m → ℚ := fun c => if c = ⟨2, by omega⟩ then 2 * y c else 0
  let f3 : Fin m → ℚ := fun c => if c = ⟨3, by omega⟩ then y c else 0
  have hcongr : ∀ c : Fin m, (if c.val = 2 then (2 : ℚ) else if c.val = 3 then 1 else 0) * y c =
      f2 c + f3 c := fun c => by
    dsimp only [f2, f3]
    by_cases h2 : c.val = 2
    · have hc2 : c = ⟨2, by omega⟩ := Fin.ext h2
      rw [hc2]; dsimp only
      have hc23 : (⟨2, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hc23, ↓reduceIte, add_zero]
    · by_cases h3 : c.val = 3
      · have hc3 : c = ⟨3, by omega⟩ := Fin.ext h3
        rw [hc3]; dsimp only
        have h32n : (3 : ℕ) ≠ 2 := by omega
        have hc32 : (⟨3, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h32n, hc32, ↓reduceIte, zero_add, one_mul]
      · have hc2 : c ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hc3 : c ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h2, h3, hc2, hc3, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hcongr c, Finset.sum_add_distrib]
  simp only [f2, f3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem piNM_mulVec_two {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (y : Fin m → ℚ) :
    (piNM n m *ᵥ y) ⟨2, by omega⟩ = y ⟨1, by omega⟩ + y ⟨3, by omega⟩ := by
  change (piNM n m ⟨2, by omega⟩) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct]
  have h0ne : ¬ ((2 : ℕ) = 0) := by omega
  have h1ne : ¬ ((2 : ℕ) = 1) := by omega
  simp only [h0ne, h1ne, ↓reduceIte]
  let f1 : Fin m → ℚ := fun c => if c = ⟨1, by omega⟩ then y c else 0
  let f3 : Fin m → ℚ := fun c => if c = ⟨3, by omega⟩ then y c else 0
  have hcongr : ∀ c : Fin m, (if c.val = 1 then (1 : ℚ) else if c.val = 3 then 1 else 0) * y c =
      f1 c + f3 c := fun c => by
    dsimp only [f1, f3]
    by_cases h1 : c.val = 1
    · have hc1 : c = ⟨1, by omega⟩ := Fin.ext h1
      rw [hc1]; dsimp only
      have hc13 : (⟨1, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hc13, ↓reduceIte, one_mul, add_zero]
    · by_cases h3 : c.val = 3
      · have hc3 : c = ⟨3, by omega⟩ := Fin.ext h3
        rw [hc3]; dsimp only
        have h31n : (3 : ℕ) ≠ 1 := by omega
        have hc31 : (⟨3, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h31n, hc31, ↓reduceIte, zero_add, one_mul]
      · have hc1 : c ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hc3 : c ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h1, h3, hc1, hc3, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hcongr c, Finset.sum_add_distrib]
  simp only [f1, f3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem piNM_mulVec_ge_three {n m : ℕ} (hm : n + 1 ≤ m) (y : Fin m → ℚ)
    {r : Fin n} (hr : 3 ≤ r.val) :
    (piNM n m *ᵥ y) r = 2 * y ⟨r.val + 1, by omega⟩ := by
  change (piNM n m r) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct]
  have h0ne : r.val ≠ 0 := by omega
  have h1ne : r.val ≠ 1 := by omega
  have h2ne : r.val ≠ 2 := by omega
  simp only [h0ne, h1ne, h2ne, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨r.val + 1, by omega⟩]
  · simp
  · intro c _ hne
    have hne' : c.val ≠ r.val + 1 := fun h => hne (Fin.ext h)
    simp [hne']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem piNMLM_dual_eval {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (c : Fin n → ℚ)
    (k : Fin m) :
    dualVec (piNMLM n m) c k =
      if k.val = 0 then 2 * c ⟨0, by omega⟩
      else if k.val = 1 then c ⟨0, by omega⟩ + c ⟨2, by omega⟩
      else if k.val = 2 then 2 * c ⟨1, by omega⟩
      else if k.val = 3 then c ⟨1, by omega⟩ + c ⟨2, by omega⟩
      else if hk : k.val ≤ n then 2 * c ⟨k.val - 1, by omega⟩
      else 0 := by
  rw [dualVec, dotProduct]
  have hsplit : ∀ r : Fin n, c r * piNMLM n m (stdBasis k) r =
      (if r = ⟨0, by omega⟩ then c r * piNMLM n m (stdBasis k) r else 0) +
      (if r = ⟨1, by omega⟩ then c r * piNMLM n m (stdBasis k) r else 0) +
      (if r = ⟨2, by omega⟩ then c r * piNMLM n m (stdBasis k) r else 0) +
      (if 3 ≤ r.val then c r * piNMLM n m (stdBasis k) r else 0) := fun r => by
    by_cases hr0 : r = ⟨0, by omega⟩
    · subst hr0; dsimp only
      have h1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h3 : ¬ (3 ≤ (0 : ℕ)) := by omega
      simp only [h1, h2, h3, ↓reduceIte]; ring
    · by_cases hr1 : r = ⟨1, by omega⟩
      · subst hr1; dsimp only
        have h0 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : ¬ (3 ≤ (1 : ℕ)) := by omega
        simp only [h0, h2, h3, ↓reduceIte]; ring
      · by_cases hr2 : r = ⟨2, by omega⟩
        · subst hr2; dsimp only
          have h0 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h1 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h3 : ¬ (3 ≤ (2 : ℕ)) := by omega
          simp only [h0, h1, h3, ↓reduceIte]; ring
        · have h0v : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
          have h1v : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
          have h2v : r.val ≠ 2 := fun h => hr2 (Fin.ext h)
          have h3 : 3 ≤ r.val := by omega
          simp only [hr0, hr1, hr2, h3, ↓reduceIte]; ring
  change (∑ r : Fin n, c r * piNMLM n m (stdBasis k) r) = _
  rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change _ + (∑ r : Fin n, if 3 ≤ r.val then c r * (piNM n m *ᵥ stdBasis k) r else 0) = _
  have hr0 : (piNM n m *ᵥ stdBasis k) ⟨0, by omega⟩ =
      (if k.val = 0 then 2 else 0) + (if k.val = 1 then 1 else 0) := by
    rw [piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
    by_cases hk0 : k.val = 0
    · have h0 : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [h0]; dsimp only
      have h10 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h01n : (0 : ℕ) ≠ 1 := by omega
      simp only [h10, h01n, ↓reduceIte]; norm_num
    · by_cases hk1 : k.val = 1
      · have h1 : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [h1]; dsimp only
        have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h10n : (1 : ℕ) ≠ 0 := by omega
        simp only [h01, h10n, ↓reduceIte]; norm_num
      · have h0 : (⟨0, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h0, h1, hk0, hk1, ↓reduceIte]; norm_num
  have hr1 : (piNM n m *ᵥ stdBasis k) ⟨1, by omega⟩ =
      (if k.val = 2 then 2 else 0) + (if k.val = 3 then 1 else 0) := by
    rw [piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply]
    by_cases hk2 : k.val = 2
    · have h2 : k = ⟨2, by omega⟩ := Fin.ext hk2
      rw [h2]; dsimp only
      have h32 : (⟨3, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h23n : (2 : ℕ) ≠ 3 := by omega
      simp only [h32, h23n, ↓reduceIte]; norm_num
    · by_cases hk3 : k.val = 3
      · have h3 : k = ⟨3, by omega⟩ := Fin.ext hk3
        rw [h3]; dsimp only
        have h23 : (⟨2, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h32n : (3 : ℕ) ≠ 2 := by omega
        simp only [h23, h32n, ↓reduceIte]; norm_num
      · have h2 : (⟨2, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h2, h3, hk2, hk3, ↓reduceIte]; norm_num
  have hr2 : (piNM n m *ᵥ stdBasis k) ⟨2, by omega⟩ =
      (if k.val = 1 then 1 else 0) + (if k.val = 3 then 1 else 0) := by
    rw [piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
    by_cases hk1 : k.val = 1
    · have h1 : k = ⟨1, by omega⟩ := Fin.ext hk1
      rw [h1]; dsimp only
      have h31 : (⟨3, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h13n : (1 : ℕ) ≠ 3 := by omega
      simp only [h31, h13n, ↓reduceIte]
    · by_cases hk3 : k.val = 3
      · have h3 : k = ⟨3, by omega⟩ := Fin.ext hk3
        rw [h3]; dsimp only
        have h13 : (⟨1, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h31n : (3 : ℕ) ≠ 1 := by omega
        simp only [h13, h31n, ↓reduceIte]
      · have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h1, h3, hk1, hk3, ↓reduceIte]
  have htail : (∑ r : Fin n, if 3 ≤ r.val then c r * (piNM n m *ᵥ stdBasis k) r else 0) =
      if hk : 4 ≤ k.val ∧ k.val ≤ n then 2 * c ⟨k.val - 1, by omega⟩ else 0 := by
    by_cases hkn : 4 ≤ k.val ∧ k.val ≤ n
    · have hcongr : ∀ r : Fin n,
          (if 3 ≤ r.val then c r * (piNM n m *ᵥ stdBasis k) r else 0) =
          if r = ⟨k.val - 1, by omega⟩ then 2 * c r else 0 := fun r => by
        by_cases hr3 : 3 ≤ r.val
        · rw [piNM_mulVec_ge_three hm _ hr3, stdBasis_apply]
          by_cases heq : (⟨r.val + 1, by omega⟩ : Fin m) = k
          · have hreq : r = ⟨k.val - 1, by omega⟩ := Fin.ext (by
              have hv := congrArg Fin.val heq; simp only at hv ⊢; omega)
            simp only [hr3, heq, ↓reduceIte]
            rw [hreq]; simp only [↓reduceIte]; ring
          · have heq_val : r.val + 1 ≠ k.val := fun h => heq (Fin.ext (by
              have hval : (⟨r.val + 1, by omega⟩ : Fin m).val = r.val + 1 := rfl
              omega))
            have hne : r ≠ ⟨k.val - 1, by omega⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; exact heq_val (by omega)
            simp only [hr3, heq, hne, ↓reduceIte, mul_zero]
        · have hne : r ≠ ⟨k.val - 1, by omega⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp only [hr3, hne, ↓reduceIte]
      rw [Finset.sum_congr rfl fun r _ => hcongr r]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hkn, and_self, ↓reduceDIte]
    · have h0 : ∑ r : Fin n, (if 3 ≤ r.val then c r * (piNM n m *ᵥ stdBasis k) r else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          split_ifs with hr3
          · rw [piNM_mulVec_ge_three hm _ hr3, stdBasis_apply]
            have hne : (⟨r.val + 1, by omega⟩ : Fin m) ≠ k := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            simp only [hne, ↓reduceIte, mul_zero]
          · rfl
      rw [h0]; simp only [hkn, ↓reduceDIte]
  change c ⟨0, by omega⟩ * (piNM n m *ᵥ stdBasis k) ⟨0, by omega⟩ +
    c ⟨1, by omega⟩ * (piNM n m *ᵥ stdBasis k) ⟨1, by omega⟩ +
    c ⟨2, by omega⟩ * (piNM n m *ᵥ stdBasis k) ⟨2, by omega⟩ + _ = _
  rw [hr0, hr1, hr2, htail]
  by_cases hk0 : k.val = 0
  · have h1 : k.val ≠ 1 := by omega
    have h2 : k.val ≠ 2 := by omega
    have h3 : k.val ≠ 3 := by omega
    have hnot : ¬ (4 ≤ k.val ∧ k.val ≤ n) := by omega
    simp only [h1, h2, h3, hnot, ↓reduceIte, ↓reduceDIte]
    simp only [hk0, ↓reduceIte]; ring
  · by_cases hk1 : k.val = 1
    · have h2 : k.val ≠ 2 := by omega
      have h3 : k.val ≠ 3 := by omega
      have hnot : ¬ (4 ≤ k.val ∧ k.val ≤ n) := by omega
      simp only [hk0, h2, h3, hnot, ↓reduceIte, ↓reduceDIte]
      simp only [hk1, ↓reduceIte]; ring
    · by_cases hk2 : k.val = 2
      · have h3 : k.val ≠ 3 := by omega
        have hnot : ¬ (4 ≤ k.val ∧ k.val ≤ n) := by omega
        simp only [hk0, hk1, h3, hnot, ↓reduceIte, ↓reduceDIte]
        simp only [hk2, ↓reduceIte]; ring
      · by_cases hk3 : k.val = 3
        · have hnot : ¬ (4 ≤ k.val ∧ k.val ≤ n) := by omega
          simp only [hk0, hk1, hk2, hnot, ↓reduceIte, ↓reduceDIte]
          simp only [hk3, ↓reduceIte]; ring
        · by_cases hkn : k.val ≤ n
          · have hk_ge : 4 ≤ k.val ∧ k.val ≤ n := ⟨by omega, hkn⟩
            simp only [hk0, hk1, hk2, hk3, hk_ge, and_self, ↓reduceIte, ↓reduceDIte]; ring
          · have hnot : ¬ (4 ≤ k.val ∧ k.val ≤ n) := by omega
            simp only [hk0, hk1, hk2, hk3, hnot, ↓reduceIte, ↓reduceDIte]
            have hnle : ¬ (k.val ≤ n) := hkn
            simp only [hnle, ↓reduceDIte]; ring

/-- Projection of `stdBasis k` under `piNMLM n m` for `k > n` is `0`. -/
theorem piNMLM_stdBasis_gt_n {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {k : Fin m}
    (hk : n < k.val) : piNMLM n m (stdBasis k) = 0 := by
  ext r
  change (piNM n m *ᵥ stdBasis k) r = 0
  rcases Nat.lt_trichotomy r.val 2 with hr2 | hr2 | hr2
  · by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hreq, piNM_mulVec_zero hn hm]
      simp [stdBasis_apply, show (⟨0, by omega⟩ : Fin m) ≠ k from fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega,
        show (⟨1, by omega⟩ : Fin m) ≠ k from fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega]
    · have hreq : r = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      rw [hreq, piNM_mulVec_one hn hm]
      simp [stdBasis_apply, show (⟨2, by omega⟩ : Fin m) ≠ k from fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega,
        show (⟨3, by omega⟩ : Fin m) ≠ k from fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega]
  · have hreq : r = ⟨2, by omega⟩ := Fin.ext hr2
    rw [hreq, piNM_mulVec_two hn hm]
    simp [stdBasis_apply, show (⟨1, by omega⟩ : Fin m) ≠ k from fun h => by
      have hv := congrArg Fin.val h; dsimp at hv; omega,
      show (⟨3, by omega⟩ : Fin m) ≠ k from fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega]
  · rw [piNM_mulVec_ge_three hm _ (by omega)]
    have hne : (⟨r.val + 1, by omega⟩ : Fin m) ≠ k := fun h => by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [stdBasis_apply, hne]

/-- Linear system for the `n`-dimensional pointed cone
`R_n = {x ∈ ℚ^n | ∀ i, 0 ≤ x i ∧ x 2 ≤ x 0 + x 1}`. -/
def coneRSys (n : ℕ) : LinSys 0 (n + 1) n :=
  ⟨0, 0,
   Matrix.of fun r c =>
     if r.val < n then (if c.val = r.val then -1 else 0)
     else (if c.val = 0 then -1 else if c.val = 1 then -1 else if c.val = 2 then 1 else 0),
   0⟩

/-- The cone `R_n = (coneRSys n).poly`. -/
def coneR (n : ℕ) : Set (Fin n → ℚ) := (coneRSys n).poly

private theorem coneRSys_row_lt {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    ((coneRSys n).B *ᵥ x) ⟨i.val, by omega⟩ = -x i := by
  change (coneRSys n).B ⟨i.val, by omega⟩ ⬝ᵥ x = -x i
  simp only [coneRSys, Matrix.of_apply, dotProduct, i.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci
    have hcne : c.val ≠ i.val := fun h => hci (Fin.ext h)
    simp [hcne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem coneRSys_row_last {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    ((coneRSys n).B *ᵥ x) ⟨n, by omega⟩ =
      x ⟨2, by omega⟩ - x ⟨0, by omega⟩ - x ⟨1, by omega⟩ := by
  change (coneRSys n).B ⟨n, by omega⟩ ⬝ᵥ x = _
  simp only [coneRSys, Matrix.of_apply, dotProduct]
  have hnot : ¬ (n < n) := by omega
  simp only [hnot, ↓reduceIte]
  let f0 : Fin n → ℚ := fun c => if c = ⟨0, by omega⟩ then -x c else 0
  let f1 : Fin n → ℚ := fun c => if c = ⟨1, by omega⟩ then -x c else 0
  let f2 : Fin n → ℚ := fun c => if c = ⟨2, by omega⟩ then x c else 0
  have hcongr : ∀ c : Fin n,
      (if c.val = 0 then (-1 : ℚ) else if c.val = 1 then -1 else if c.val = 2 then 1 else 0) *
        x c = f0 c + f1 c + f2 c := fun c => by
    dsimp only [f0, f1, f2]
    by_cases h0 : c.val = 0
    · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
      rw [hc0]; dsimp only
      have hc01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hc02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hc01, hc02, ↓reduceIte]; ring
    · by_cases h1 : c.val = 1
      · have hc1 : c = ⟨1, by omega⟩ := Fin.ext h1
        rw [hc1]; dsimp only
        have h10n : (1 : ℕ) ≠ 0 := by omega
        have hc10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hc12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h10n, hc10, hc12, ↓reduceIte]; ring
      · by_cases h2 : c.val = 2
        · have hc2 : c = ⟨2, by omega⟩ := Fin.ext h2
          rw [hc2]; dsimp only
          have h20n : (2 : ℕ) ≠ 0 := by omega
          have h21n : (2 : ℕ) ≠ 1 := by omega
          have hc20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hc21 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [h20n, h21n, hc20, hc21, ↓reduceIte]; ring
        · have hc0 : c ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hc1 : c ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hc2 : c ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [h0, h1, h2, hc0, hc1, hc2, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun c _ => hcongr c, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [f0, f1, f2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Membership characterization for `coneR n` (`3 ≤ n`). -/
theorem mem_coneR_iff {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    x ∈ coneR n ↔ (∀ i : Fin n, 0 ≤ x i) ∧ x ⟨2, by omega⟩ ≤ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
  simp only [coneR, LinSys.poly, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hB⟩
    refine ⟨fun i => ?_, ?_⟩
    · have hi := hB ⟨i.val, by omega⟩
      rw [coneRSys_row_lt] at hi
      have hd : (coneRSys n).d ⟨i.val, by omega⟩ = 0 := rfl
      linarith
    · have hl := hB ⟨n, by omega⟩
      rw [coneRSys_row_last hn] at hl
      have hd : (coneRSys n).d ⟨n, by omega⟩ = 0 := rfl
      linarith
  · rintro ⟨hx0, hx2⟩
    refine ⟨funext fun r => r.elim0, fun r => ?_⟩
    have hd : (coneRSys n).d r = 0 := rfl
    rw [hd]
    by_cases hr : r.val < n
    · let i : Fin n := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hreq, coneRSys_row_lt]; linarith [hx0 i]
    · have hreq : r = ⟨n, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      rw [hreq, coneRSys_row_last hn]; linarith

/-- `coneRSys n` is pointed (`3 ≤ n`). -/
theorem coneRSys_isPointed {n : ℕ} (_hn : 3 ≤ n) : IsPointed (coneRSys n) := by
  intro y _ hB
  ext i
  have hi := congrFun hB ⟨i.val, by omega⟩
  rw [coneRSys_row_lt, Pi.zero_apply] at hi
  exact neg_eq_zero.mp hi

/-- `coneRSys n` is a minimal description of `coneR n` (`3 ≤ n`). -/
theorem coneRSys_isMinimalDesc {n : ℕ} (hn : 3 ≤ n) :
    IsMinimalDesc (coneR n) (coneRSys n) ∧ affDir (coneR n) = ⊤ ∧ affDim (coneR n) = n := by
  let xstar : Fin n → ℚ := fun j => if j.val = 0 then 2 else if j.val = 1 then 2 else 1
  let w : Fin (n + 1) → Fin n → ℚ := fun r j =>
    if r.val < n then
      (if j.val = r.val then 0 else if j.val = 0 then 2 else if j.val = 1 then 2 else 1)
    else (if j.val = 2 then 2 else 1)
  have hxstar : ∀ r : Fin (n + 1), ((coneRSys n).B *ᵥ xstar) r < (coneRSys n).d r := by
    intro r
    have hd : (coneRSys n).d r = 0 := rfl
    rw [hd]
    by_cases hr : r.val < n
    · let i : Fin n := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hreq, coneRSys_row_lt]
      dsimp only [xstar]; split_ifs <;> norm_num
    · have hreq : r = ⟨n, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      rw [hreq, coneRSys_row_last hn]; dsimp only [xstar]; norm_num
  have hw : ∀ r : Fin (n + 1), ((coneRSys n).B *ᵥ w r) r = (coneRSys n).d r ∧
      ∀ s : Fin (n + 1), s ≠ r → ((coneRSys n).B *ᵥ w r) s < (coneRSys n).d s := by
    intro r
    have hdr : (coneRSys n).d r = 0 := rfl
    rw [hdr]
    by_cases hr : r.val < n
    · let i : Fin n := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      refine ⟨by
          have hrr : ((coneRSys n).B *ᵥ w r) r = ((coneRSys n).B *ᵥ w r) ⟨i.val, by omega⟩ := by
            congr 1
          rw [hrr, coneRSys_row_lt]
          dsimp [w, i]; simp only [hr, ↓reduceIte]; rfl,
        fun s hs => ?_⟩
      have hds : (coneRSys n).d s = 0 := rfl
      rw [hds]
      by_cases hs_lt : s.val < n
      · let j : Fin n := ⟨s.val, hs_lt⟩
        have hseq : s = ⟨j.val, by omega⟩ := Fin.ext rfl
        have hsne : j.val ≠ r.val := fun h => hs (Fin.ext (by dsimp [j] at h; exact h))
        rw [hseq, coneRSys_row_lt]
        dsimp [w]; simp only [hr, hsne, ↓reduceIte, j]; split_ifs <;> norm_num
      · have hseq : s = ⟨n, by omega⟩ := Fin.ext (by dsimp; have := s.isLt; omega)
        rw [hseq, coneRSys_row_last hn]
        dsimp [w]; simp only [hr, ↓reduceIte]
        by_cases hr0 : r.val = 0
        · have h0 : (0 : ℕ) = r.val := hr0.symm
          have h1 : (1 : ℕ) ≠ r.val := by omega
          have h2 : (2 : ℕ) ≠ r.val := by omega
          simp only [h0, h1, h2, ↓reduceIte]; norm_num
        · by_cases hr1 : r.val = 1
          · have h0 : (0 : ℕ) ≠ r.val := by omega
            have h1 : (1 : ℕ) = r.val := hr1.symm
            have h2 : (2 : ℕ) ≠ r.val := by omega
            simp only [h0, h1, h2, ↓reduceIte]; norm_num
          · by_cases hr2 : r.val = 2
            · have h0 : (0 : ℕ) ≠ r.val := by omega
              have h1 : (1 : ℕ) ≠ r.val := by omega
              have h2 : (2 : ℕ) = r.val := hr2.symm
              simp only [h0, h1, h2, ↓reduceIte]; norm_num
            · have h0 : (0 : ℕ) ≠ r.val := by omega
              have h1 : (1 : ℕ) ≠ r.val := by omega
              have h2 : (2 : ℕ) ≠ r.val := by omega
              simp only [h0, h1, h2, ↓reduceIte]; norm_num
    · refine ⟨by
          have hrr : ((coneRSys n).B *ᵥ w r) r = ((coneRSys n).B *ᵥ w r) ⟨n, by omega⟩ := by
            congr 1; exact Fin.ext (by dsimp; have := r.isLt; omega)
          rw [hrr, coneRSys_row_last hn]; dsimp [w]; simp only [hr, ↓reduceIte]; norm_num,
        fun s hs => ?_⟩
      have hs_lt : s.val < n := by
        by_contra hno
        exact hs (Fin.ext (by have := r.isLt; have := s.isLt; omega))
      let j : Fin n := ⟨s.val, hs_lt⟩
      have hds : (coneRSys n).d s = 0 := rfl
      have hseq : s = ⟨j.val, by omega⟩ := Fin.ext rfl
      rw [hds, hseq, coneRSys_row_lt]
      dsimp [w]; simp only [hr, ↓reduceIte]; split_ifs <;> norm_num
  exact isMinimalDesc_of_fullDim_strict_witness (coneRSys n) xstar hxstar w hw

/-- Linear system for the bounded polytope
`P_n = {x ∈ R_n | ∑ i, x i ≤ 2}` (`3 ≤ n`). -/
def polyPSys (n : ℕ) : LinSys 0 (n + 2) n :=
  ⟨0, 0,
   Matrix.of fun r c =>
     if h : r.val < n + 1 then (coneRSys n).B ⟨r.val, h⟩ c else 1,
   fun r => if r.val < n + 1 then 0 else 2⟩

/-- The polytope `P_n = (polyPSys n).poly`. -/
def polyP (n : ℕ) : Set (Fin n → ℚ) := (polyPSys n).poly

private theorem polyPSys_row_lt {n : ℕ} (x : Fin n → ℚ) (r : Fin (n + 1)) :
    ((polyPSys n).B *ᵥ x) ⟨r.val, by omega⟩ = ((coneRSys n).B *ᵥ x) r := by
  change (polyPSys n).B ⟨r.val, by omega⟩ ⬝ᵥ x = (coneRSys n).B r ⬝ᵥ x
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [polyPSys, Matrix.of_apply, r.isLt, ↓reduceDIte]

private theorem polyPSys_row_last {n : ℕ} (x : Fin n → ℚ) :
    ((polyPSys n).B *ᵥ x) ⟨n + 1, by omega⟩ = ∑ i : Fin n, x i := by
  change (polyPSys n).B ⟨n + 1, by omega⟩ ⬝ᵥ x = _
  simp [polyPSys, dotProduct]

/-- Membership characterization for `polyP n` (`3 ≤ n`). -/
theorem mem_polyP_iff {n : ℕ} (_hn : 3 ≤ n) (x : Fin n → ℚ) :
    x ∈ polyP n ↔ x ∈ coneR n ∧ (∑ i : Fin n, x i) ≤ 2 := by
  simp only [polyP, LinSys.poly, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hB⟩
    refine ⟨?_, ?_⟩
    · simp only [coneR, LinSys.poly, Set.mem_ofPred_eq]
      refine ⟨funext fun i => i.elim0, fun r => ?_⟩
      have hr := hB ⟨r.val, by omega⟩
      rw [polyPSys_row_lt] at hr
      have hd : (polyPSys n).d ⟨r.val, by omega⟩ = 0 := by
        dsimp [polyPSys]; simp only [r.isLt, ↓reduceIte]
      rw [hd] at hr; exact hr
    · have hl := hB ⟨n + 1, by omega⟩
      rw [polyPSys_row_last] at hl
      have hd : (polyPSys n).d ⟨n + 1, by omega⟩ = 2 := by simp [polyPSys]
      linarith
  · rintro ⟨hxR, hsum⟩
    refine ⟨funext fun i => i.elim0, fun r => ?_⟩
    by_cases hr : r.val < n + 1
    · let i : Fin (n + 1) := ⟨r.val, hr⟩
      have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hreq, polyPSys_row_lt]
      have hd : (polyPSys n).d ⟨i.val, by omega⟩ = 0 := by
        dsimp [polyPSys]; simp only [i.isLt, ↓reduceIte]
      rw [hd]; exact hxR.2 i
    · have hreq : r = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      rw [hreq, polyPSys_row_last]
      have hd : (polyPSys n).d ⟨n + 1, by omega⟩ = 2 := by simp [polyPSys]
      rw [hd]; exact hsum

/-- `polyP n` is bounded and nonempty (`3 ≤ n`). -/
theorem polyP_bounded_nonempty {n : ℕ} (hn : 3 ≤ n) :
    IsBounded (polyP n) ∧ (polyP n).Nonempty := by
  refine ⟨⟨2, fun x hx i => ?_⟩, 0, (mem_polyP_iff hn 0).mpr ⟨(mem_coneR_iff hn 0).mpr
    ⟨fun _ => le_rfl, by simp⟩, by simp⟩⟩
  rw [mem_polyP_iff hn, mem_coneR_iff hn] at hx
  have hle : x i ≤ ∑ j : Fin n, x j :=
    Finset.single_le_sum (fun j _ => hx.1.1 j) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by linarith [hx.1.1 i], by linarith [hx.2]⟩

/-- `polyPSys n` is pointed (`3 ≤ n`). -/
theorem polyPSys_isPointed {n : ℕ} (hn : 3 ≤ n) : IsPointed (polyPSys n) :=
  (polyPSys n).isPointed_of_isBounded (polyP_bounded_nonempty hn).2 (polyP_bounded_nonempty hn).1

/-- `polyPSys n` is a minimal description of `polyP n` (`3 ≤ n`). -/
theorem polyPSys_isMinimalDesc {n : ℕ} (hn : 3 ≤ n) :
    IsMinimalDesc (polyP n) (polyPSys n) ∧ affDir (polyP n) = ⊤ ∧ affDim (polyP n) = n := by
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  let eps : ℚ := 1 / (8 * (n : ℚ))
  have heps_pos : 0 < eps := by positivity
  have heps_sum : ∀ f : Fin n → ℚ, (∀ j : Fin n, 3 ≤ j.val → f j ≤ eps) →
      (∀ j : Fin n, j.val < 3 → f j = 0) → (∑ j : Fin n, f j) ≤ 1 / 8 := by
    intro f hge hlt
    calc ∑ j : Fin n, f j
        ≤ ∑ _j : Fin n, eps := Finset.sum_le_sum fun j _ => by
          by_cases hj : j.val < 3
          · rw [hlt j hj]; exact le_of_lt heps_pos
          · exact hge j (by omega)
      _ = (n : ℚ) * eps := by simp [nsmul_eq_mul]
      _ = 1 / 8 := by dsimp [eps]; field_simp [ne_of_gt hn_pos]
  have heps_le : eps ≤ 1 / 2 := by
    have hn_ge : (3 : ℚ) ≤ n := by exact_mod_cast hn
    dsimp [eps]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let xstar : Fin n → ℚ := fun j =>
    if j.val = 0 then 1 / 2 else if j.val = 1 then 1 / 2 else if j.val = 2 then 1 / 4 else eps
  let w : Fin (n + 2) → Fin n → ℚ := fun r j =>
    if r.val < n then
      (if j.val = r.val then 0
       else if j.val = 0 then 1 / 2
       else if j.val = 1 then 1 / 2
       else if j.val = 2 then 1 / 4
       else eps)
    else if r.val = n then
      (if j.val = 0 then 1 / 4 else if j.val = 1 then 1 / 4 else if j.val = 2 then 1 / 2 else eps)
    else
      if n = 3 then (if j.val = 0 then 3 / 4 else if j.val = 1 then 3 / 4 else 1 / 2)
      else (if j.val = 0 then 3 / 4 else if j.val = 1 then 3 / 4 else if j.val = 2 then 1 / 4
            else 1 / (4 * ((n - 3 : ℕ) : ℚ)))
  have hsum_tail_le : ∀ (f : Fin n → ℚ),
      ∑ j : Fin n, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
        ∑ j : Fin n, (if j.val < 3 then 0 else f j) := by
    intro f
    have h012 : ∀ j : Fin n, f j =
        (if j = ⟨0, by omega⟩ then f j else 0) +
        (if j = ⟨1, by omega⟩ then f j else 0) +
        (if j = ⟨2, by omega⟩ then f j else 0) +
        (if j.val < 3 then 0 else f j) := fun j => by
      by_cases h0 : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj0]; dsimp only
        have hj01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hj02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hj3 : (0 : ℕ) < 3 := by omega
        simp only [hj01, hj02, hj3, ↓reduceIte]; ring
      · by_cases h1 : j.val = 1
        · have hj1 : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [hj1]; dsimp only
          have hj10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hj12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hj3 : (1 : ℕ) < 3 := by omega
          simp only [hj10, hj12, hj3, ↓reduceIte]; ring
        · by_cases h2 : j.val = 2
          · have hj2 : j = ⟨2, by omega⟩ := Fin.ext h2
            rw [hj2]; dsimp only
            have hj20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have hj21 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have hj3 : (2 : ℕ) < 3 := by omega
            simp only [hj20, hj21, hj3, ↓reduceIte]; ring
          · have hj0 : j ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have hj1 : j ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have hj2 : j ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have hj3 : ¬ (j.val < 3) := by omega
            simp only [hj0, hj1, hj2, hj3, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl fun j _ => h012 j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hxstar : ∀ r : Fin (n + 2), ((polyPSys n).B *ᵥ xstar) r < (polyPSys n).d r := by
    intro r
    by_cases hr : r.val < n + 1
    · let r1 : Fin (n + 1) := ⟨r.val, hr⟩
      have hreq : r = ⟨r1.val, by omega⟩ := Fin.ext rfl
      have hd : (polyPSys n).d r = 0 := by dsimp [polyPSys]; simp only [hr, ↓reduceIte]
      rw [hd, hreq, polyPSys_row_lt]
      by_cases hrm : r.val < n
      · let i : Fin n := ⟨r.val, hrm⟩
        have hreq' : r1 = ⟨i.val, by omega⟩ := Fin.ext rfl
        rw [hreq', coneRSys_row_lt]
        dsimp only [xstar]; split_ifs <;> linarith [heps_pos]
      · have hreq' : r1 = ⟨n, by omega⟩ := Fin.ext (by dsimp [r1]; omega)
        rw [hreq', coneRSys_row_last hn]; norm_num [xstar]
    · have hreq : r = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
      have hd : (polyPSys n).d r = 2 := by dsimp [polyPSys]; simp only [hr, ↓reduceIte]
      rw [hd, hreq, polyPSys_row_last]
      rw [hsum_tail_le xstar]
      let tail : Fin n → ℚ := fun j => if j.val < 3 then 0 else xstar j
      have htl : ∑ j : Fin n, tail j ≤ 1 / 8 := heps_sum tail (fun j hj => by
        dsimp [tail, xstar]
        simp only [show ¬ (j.val < 3) by omega, show j.val ≠ 0 by omega,
          show j.val ≠ 1 by omega, show j.val ≠ 2 by omega, ↓reduceIte]
        exact le_rfl) (fun j hj => by simp only [tail, hj, ↓reduceIte])
      have hx0 : xstar ⟨0, by omega⟩ = 1 / 2 := by simp [xstar]
      have hx1 : xstar ⟨1, by omega⟩ = 1 / 2 := by simp [xstar]
      have hx2 : xstar ⟨2, by omega⟩ = 1 / 4 := by simp [xstar]
      dsimp only [tail] at htl; linarith
  have hw : ∀ r : Fin (n + 2), ((polyPSys n).B *ᵥ w r) r = (polyPSys n).d r ∧
      ∀ s : Fin (n + 2), s ≠ r → ((polyPSys n).B *ᵥ w r) s < (polyPSys n).d s := by
    intro r
    have hsum_w_lt : ∀ r' : Fin (n + 2), r'.val < n + 1 → (∑ j : Fin n, w r' j) < 2 := by
      intro r' hr'
      rw [hsum_tail_le (w r')]
      let tail : Fin n → ℚ := fun j => if j.val < 3 then 0 else w r' j
      have htl : ∑ j : Fin n, tail j ≤ 1 / 8 := heps_sum tail (fun j hj => by
        dsimp [tail, w]
        have h3 : ¬ (j.val < 3) := by omega
        have h0 : j.val ≠ 0 := by omega
        have h1 : j.val ≠ 1 := by omega
        have h2 : j.val ≠ 2 := by omega
        rcases (by omega : r'.val < n ∨ r'.val = n) with hrlt | hreq
        · simp only [h3, h0, h1, h2, hrlt, ↓reduceIte]
          split_ifs <;> linarith [heps_pos]
        · have hnlt : ¬ (n < n) := lt_irrefl n
          simp only [h3, h0, h1, h2, hreq, hnlt, ↓reduceIte]
          exact le_rfl) (fun j hj => by simp only [tail, hj, ↓reduceIte])
      rcases (by omega : r'.val < n ∨ r'.val = n) with hr'_lt | hr'_eq
      · have hne012 : ∀ (j : Fin n), j.val = 0 ∨ j.val = 1 ∨ j.val = 2 → w r' j ≤ 1 / 2 :=
          fun j hj => by
            dsimp [w]; simp only [hr'_lt, ↓reduceIte]
            split_ifs <;> linarith [heps_pos, heps_le]
        have hb0 := hne012 ⟨0, by omega⟩ (Or.inl rfl)
        have hb1 := hne012 ⟨1, by omega⟩ (Or.inr (Or.inl rfl))
        have hb2 := hne012 ⟨2, by omega⟩ (Or.inr (Or.inr rfl))
        dsimp only [tail] at htl; linarith
      · have hnot_lt : ¬ (n < n) := lt_irrefl n
        have hb0 : w r' ⟨0, by omega⟩ = 1 / 4 := by
          dsimp [w]; simp only [hr'_eq, hnot_lt, ↓reduceIte]
        have hb1 : w r' ⟨1, by omega⟩ = 1 / 4 := by
          dsimp [w]; simp only [hr'_eq, hnot_lt, ↓reduceIte]
        have hb2 : w r' ⟨2, by omega⟩ = 1 / 2 := by
          dsimp [w]; simp only [hr'_eq, hnot_lt, ↓reduceIte]
        dsimp only [tail] at htl; linarith
    by_cases hrn : r.val < n
    · let r1 : Fin (n + 1) := ⟨r.val, by omega⟩
      let i : Fin n := ⟨r.val, hrn⟩
      have hreq2 : r1 = ⟨i.val, by omega⟩ := Fin.ext rfl
      have hdr : (polyPSys n).d r = 0 := by
        dsimp [polyPSys]; simp only [show r.val < n + 1 by omega, ↓reduceIte]
      refine ⟨by
          have hrr : ((polyPSys n).B *ᵥ w r) r = ((polyPSys n).B *ᵥ w r) ⟨r1.val, by omega⟩ := by
            congr 1
          rw [hdr, hrr, polyPSys_row_lt, hreq2, coneRSys_row_lt]
          dsimp [w, i]; simp only [hrn, ↓reduceIte]; rfl,
        fun s hs => ?_⟩
      by_cases hs_lt : s.val < n + 1
      · let s1 : Fin (n + 1) := ⟨s.val, hs_lt⟩
        have hseq1 : s = ⟨s1.val, by omega⟩ := Fin.ext rfl
        have hds : (polyPSys n).d s = 0 := by dsimp [polyPSys]; simp only [hs_lt, ↓reduceIte]
        rw [hds, hseq1, polyPSys_row_lt]
        by_cases hsn : s.val < n
        · let j : Fin n := ⟨s.val, hsn⟩
          have hseq2 : s1 = ⟨j.val, by omega⟩ := Fin.ext rfl
          have hsne : j.val ≠ r.val := fun h => hs (Fin.ext (by dsimp [j] at h; exact h))
          rw [hseq2, coneRSys_row_lt]
          dsimp [w]; simp only [hrn, hsne, ↓reduceIte, j]
          split_ifs <;> linarith [heps_pos, heps_le]
        · have hseq2 : s1 = ⟨n, by omega⟩ := Fin.ext (by dsimp [s1]; omega)
          rw [hseq2, coneRSys_row_last hn]
          dsimp [w]; simp only [hrn, ↓reduceIte]
          by_cases hr0 : r.val = 0
          · have h0 : (0 : ℕ) = r.val := hr0.symm
            have h1 : (1 : ℕ) ≠ r.val := by omega
            have h2 : (2 : ℕ) ≠ r.val := by omega
            simp only [h0, h1, h2, ↓reduceIte]; norm_num
          · by_cases hr1 : r.val = 1
            · have h0 : (0 : ℕ) ≠ r.val := by omega
              have h1 : (1 : ℕ) = r.val := hr1.symm
              have h2 : (2 : ℕ) ≠ r.val := by omega
              simp only [h0, h1, h2, ↓reduceIte]; norm_num
            · by_cases hr2 : r.val = 2
              · have h0 : (0 : ℕ) ≠ r.val := by omega
                have h1 : (1 : ℕ) ≠ r.val := by omega
                have h2 : (2 : ℕ) = r.val := hr2.symm
                simp only [h0, h1, h2, ↓reduceIte]; norm_num
              · have h0 : (0 : ℕ) ≠ r.val := by omega
                have h1 : (1 : ℕ) ≠ r.val := by omega
                have h2 : (2 : ℕ) ≠ r.val := by omega
                simp only [h0, h1, h2, ↓reduceIte]; norm_num
      · have hseq : s = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; have := s.isLt; omega)
        have hds : (polyPSys n).d s = 2 := by dsimp [polyPSys]; simp only [hs_lt, ↓reduceIte]
        rw [hds, hseq, polyPSys_row_last]
        exact hsum_w_lt r (by omega)
    · by_cases hr_n : r.val = n
      · have hdr : (polyPSys n).d r = 0 := by
          dsimp [polyPSys]; simp only [show r.val < n + 1 by omega, ↓reduceIte]
        refine ⟨by
            have hrr : ((polyPSys n).B *ᵥ w r) r = ((polyPSys n).B *ᵥ w r) ⟨n, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            let rn : Fin (n + 1) := ⟨n, by omega⟩
            have hrw : ((polyPSys n).B *ᵥ w r) ⟨rn.val, by omega⟩ =
                ((coneRSys n).B *ᵥ w r) rn := polyPSys_row_lt (w r) rn
            have hnot_lt : ¬ (n < n) := lt_irrefl n
            rw [hdr, hrr, hrw, coneRSys_row_last hn]
            dsimp [w]; simp only [hr_n, hnot_lt, ↓reduceIte]; norm_num,
          fun s hs => ?_⟩
        by_cases hs_lt : s.val < n + 1
        · have hsn : s.val < n := by by_contra hno; apply hs; ext; omega
          let s1 : Fin (n + 1) := ⟨s.val, hs_lt⟩
          let j : Fin n := ⟨s.val, hsn⟩
          have hseq1 : s = ⟨s1.val, by omega⟩ := Fin.ext rfl
          have hseq2 : s1 = ⟨j.val, by omega⟩ := Fin.ext rfl
          have hds : (polyPSys n).d s = 0 := by
            dsimp [polyPSys]; simp only [hs_lt, ↓reduceIte]
          rw [hds, hseq1, polyPSys_row_lt, hseq2, coneRSys_row_lt]
          have hnot_lt : ¬ (n < n) := lt_irrefl n
          dsimp [w]; simp only [hr_n, hnot_lt, ↓reduceIte]
          split_ifs <;> linarith [heps_pos]
        · have hseq : s = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; have := s.isLt; omega)
          have hds : (polyPSys n).d s = 2 := by
            dsimp [polyPSys]; simp only [hs_lt, ↓reduceIte]
          rw [hds, hseq, polyPSys_row_last]
          exact hsum_w_lt r (by omega)
      · have hdr : (polyPSys n).d r = 2 := by
          have hnot : ¬ (r.val < n + 1) := by omega
          dsimp [polyPSys]; simp only [hnot, ↓reduceIte]
        refine ⟨?_, fun s hs => ?_⟩
        · have hrr : ((polyPSys n).B *ᵥ w r) r = ((polyPSys n).B *ᵥ w r) ⟨n + 1, by omega⟩ := by
            congr 1; exact Fin.ext (by dsimp; have := r.isLt; omega)
          rw [hdr, hrr, polyPSys_row_last, hsum_tail_le (w r)]
          by_cases hn3 : n = 3
          · have h0_tail : (∑ j : Fin n, if j.val < 3 then (0 : ℚ) else w r j) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hj3 : j.val < 3 := by omega
                simp only [hj3, ↓reduceIte]
            rw [h0_tail]
            have hr_lt_n : ¬ (r.val < n) := by omega
            have hr_ne_n : r.val ≠ n := by omega
            dsimp [w]; simp only [hr_lt_n, hr_ne_n, ↓reduceIte]; simp only [hn3, ↓reduceIte]; norm_num
          · have hnot3 : n ≠ 3 := hn3
            have h012_w : w r ⟨0, by omega⟩ = 3 / 4 ∧ w r ⟨1, by omega⟩ = 3 / 4 ∧
                w r ⟨2, by omega⟩ = 1 / 4 := by
              refine ⟨?_, ?_, ?_⟩ <;>
                (dsimp [w]; simp only [hrn, hr_n, hnot3, ↓reduceIte])
            have htail_sum : (∑ j : Fin n, if j.val < 3 then (0 : ℚ) else w r j) = 1 / 4 := by
              let tailSet := Finset.univ.filter fun j : Fin n => 3 ≤ j.val
              have htail_eq : (∑ j : Fin n, if j.val < 3 then (0 : ℚ) else w r j) =
                  ∑ j : Fin n, if 3 ≤ j.val then w r j else 0 :=
                Finset.sum_congr rfl fun j _ => by
                  by_cases hj3 : j.val < 3
                  · have hnot3j : ¬ (3 ≤ j.val) := by omega
                    simp only [hj3, hnot3j, ↓reduceIte]
                  · have hj3_ge : 3 ≤ j.val := by omega
                    simp only [hj3, hj3_ge, ↓reduceIte]
              have hcongr : (∑ j : Fin n, if 3 ≤ j.val then w r j else 0) =
                  ∑ j ∈ tailSet, (1 / (4 * ((n - 3 : ℕ) : ℚ))) := by
                rw [← Finset.sum_filter (p := fun j : Fin n => 3 ≤ j.val)]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hj3 : 3 ≤ j.val := (Finset.mem_filter.mp hj).2
                dsimp [w]; simp only [hrn, hr_n, hnot3, ↓reduceIte]
                have h0n : j.val ≠ 0 := by omega
                have h1n : j.val ≠ 1 := by omega
                have h2n : j.val ≠ 2 := by omega
                simp only [h0n, h1n, h2n, ↓reduceIte]
              have hcard : tailSet.card = n - 3 := by
                have hcomp : Finset.univ = (Finset.univ.filter fun j : Fin n => j.val < 3) ∪ tailSet := by
                  ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
                    tailSet, true_iff]; omega
                have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < 3) tailSet := by
                  rw [Finset.disjoint_left]; intro j h1 h2
                  have := (Finset.mem_filter.mp h1).2
                  have := (Finset.mem_filter.mp h2).2
                  omega
                have hlt3_card : (Finset.univ.filter fun j : Fin n => j.val < 3).card = 3 := by
                  have hinj : (Finset.univ.filter fun j : Fin n => j.val < 3) =
                      Finset.image (fun k : Fin 3 => ⟨k.val, by omega⟩) Finset.univ := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                    exact ⟨fun h => ⟨⟨j.val, h⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ => by
                      have hv := congrArg Fin.val hk; simp only at hv; omega⟩
                  have hinj_fn : Function.Injective (fun k : Fin 3 => (⟨k.val, by omega⟩ : Fin n)) :=
                    fun a b h => Fin.ext (by have hv := congrArg Fin.val h; simp only at hv; exact hv)
                  rw [hinj, Finset.card_image_of_injective _ hinj_fn, Finset.card_fin]
                have hsum_c := congrArg Finset.card hcomp
                rw [Finset.card_fin, Finset.card_union_of_disjoint hdisj, hlt3_card] at hsum_c
                omega
              have hpos_d : (0 : ℚ) < ((n - 3 : ℕ) : ℚ) := by
                exact_mod_cast (by omega : 0 < n - 3)
              rw [htail_eq, hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
              field_simp [ne_of_gt hpos_d]
            rw [htail_sum, h012_w.1, h012_w.2.1, h012_w.2.2]
            norm_num
        · have hs_lt : s.val < n + 1 := by
            by_contra hno
            exact hs (Fin.ext (by have := r.isLt; have := s.isLt; omega))
          let s1 : Fin (n + 1) := ⟨s.val, hs_lt⟩
          have hseq1 : s = ⟨s1.val, by omega⟩ := Fin.ext rfl
          have hds : (polyPSys n).d s = 0 := by dsimp [polyPSys]; simp only [hs_lt, ↓reduceIte]
          rw [hds, hseq1, polyPSys_row_lt]
          by_cases hsn : s.val < n
          · let j : Fin n := ⟨s.val, hsn⟩
            have hseq2 : s1 = ⟨j.val, by omega⟩ := Fin.ext rfl
            rw [hseq2, coneRSys_row_lt]
            have hpos_d : (0 : ℚ) < 1 / (4 * ((n - 3 : ℕ) : ℚ)) ∨ n = 3 := by
              by_cases hn3 : n = 3
              · exact Or.inr hn3
              · left; have : (0 : ℚ) < ((n - 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n - 3)
                positivity
            dsimp [w]; simp only [hrn, hr_n, ↓reduceIte]
            rcases hpos_d with hpos | rfl
            · split_ifs <;> linarith
            · simp only [↓reduceIte]; split_ifs <;> norm_num
          · have hseq2 : s1 = ⟨n, by omega⟩ := Fin.ext (by dsimp [s1]; omega)
            rw [hseq2, coneRSys_row_last hn]
            dsimp [w]; simp only [hrn, hr_n, ↓reduceIte]
            split_ifs <;> norm_num
  exact isMinimalDesc_of_fullDim_strict_witness (polyPSys n) xstar hxstar w hw

/-- Explicit nonnegativity-preserving preimage for `piNMLM n m` on `coneR n` (`3 ≤ n, n + 1 ≤ m`)
whose coordinate sum is half the image's coordinate sum. -/
theorem piNM_preimage_nonneg {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {x : Fin n → ℚ}
    (hx : x ∈ coneR n) :
    ∃ y : Fin m → ℚ, (∀ k : Fin m, 0 ≤ y k) ∧ piNMLM n m y = x ∧
      (∑ k : Fin m, y k) = (∑ i : Fin n, x i) / 2 := by
  rw [mem_coneR_iff hn] at hx
  rcases hx with ⟨hx_nn, hx2⟩
  let x0 := x ⟨0, by omega⟩
  let x1 := x ⟨1, by omega⟩
  let x2 := x ⟨2, by omega⟩
  let y : Fin m → ℚ := fun k =>
    if k.val = 0 then (if x2 ≤ x0 then (x0 - x2) / 2 else 0)
    else if k.val = 1 then (if x2 ≤ x0 then x2 else x0)
    else if k.val = 2 then (if x2 ≤ x0 then x1 / 2 else (x0 + x1 - x2) / 2)
    else if k.val = 3 then (if x2 ≤ x0 then 0 else x2 - x0)
    else if h : k.val ≤ n then x ⟨k.val - 1, by omega⟩ / 2
    else 0
  refine ⟨y, fun k => ?_, ?_, ?_⟩
  · dsimp [y]
    split_ifs <;> first
      | exact le_rfl
      | exact div_nonneg (sub_nonneg.mpr ‹_›) two_pos.le
      | exact div_nonneg (hx_nn _) two_pos.le
      | exact div_nonneg (by linarith) two_pos.le
      | exact hx_nn _
      | linarith
  · ext r
    change (piNM n m *ᵥ y) r = x r
    have hy0 : y ⟨0, by omega⟩ = if x2 ≤ x0 then (x0 - x2) / 2 else 0 := rfl
    have hy1 : y ⟨1, by omega⟩ = if x2 ≤ x0 then x2 else x0 := rfl
    have hy2 : y ⟨2, by omega⟩ = if x2 ≤ x0 then x1 / 2 else (x0 + x1 - x2) / 2 := rfl
    have hy3 : y ⟨3, by omega⟩ = if x2 ≤ x0 then 0 else x2 - x0 := rfl
    rcases Nat.lt_trichotomy r.val 2 with hr2 | hr2 | hr2
    · by_cases hr0 : r.val = 0
      · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hreq, piNM_mulVec_zero hn hm, hy0, hy1]
        dsimp only [x0, x1, x2]; split_ifs <;> linarith
      · have hreq : r = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
        rw [hreq, piNM_mulVec_one hn hm, hy2, hy3]
        dsimp only [x0, x1, x2]; split_ifs <;> linarith
    · have hreq : r = ⟨2, by omega⟩ := Fin.ext hr2
      rw [hreq, piNM_mulVec_two hn hm, hy1, hy3]
      dsimp only [x0, x1, x2]; split_ifs <;> linarith
    · rw [piNM_mulVec_ge_three hm _ (by omega)]
      dsimp only [y]
      have h0 : r.val + 1 ≠ 0 := by omega
      have h1 : r.val + 1 ≠ 1 := by omega
      have h2 : r.val + 1 ≠ 2 := by omega
      have h3 : r.val + 1 ≠ 3 := by omega
      have hle : r.val + 1 ≤ n := by omega
      simp only [h0, h1, h2, h3, hle, ↓reduceIte, ↓reduceDIte]
      have hreq : (⟨r.val + 1 - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp)
      rw [hreq]; ring
  · have hy_split : ∀ k : Fin m, y k =
        (if k = ⟨0, by omega⟩ then y ⟨0, by omega⟩ else 0) +
        (if k = ⟨1, by omega⟩ then y ⟨1, by omega⟩ else 0) +
        (if k = ⟨2, by omega⟩ then y ⟨2, by omega⟩ else 0) +
        (if k = ⟨3, by omega⟩ then y ⟨3, by omega⟩ else 0) +
        (if 4 ≤ k.val ∧ k.val ≤ n then y k else 0) := fun k => by
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0; dsimp only
        have h1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨0, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h4 : ¬ (4 ≤ (0 : ℕ) ∧ 0 ≤ n) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]; ring
      · by_cases hk1 : k = ⟨1, by omega⟩
        · subst hk1; dsimp only
          have h0 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h2 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h3 : (⟨1, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h4 : ¬ (4 ≤ (1 : ℕ) ∧ 1 ≤ n) := by omega
          simp only [h0, h2, h3, h4, ↓reduceIte]; ring
        · by_cases hk2 : k = ⟨2, by omega⟩
          · subst hk2; dsimp only
            have h0 : (⟨2, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have h1 : (⟨2, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have h3 : (⟨2, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have h4 : ¬ (4 ≤ (2 : ℕ) ∧ 2 ≤ n) := by omega
            simp only [h0, h1, h3, h4, ↓reduceIte]; ring
          · by_cases hk3 : k = ⟨3, by omega⟩
            · subst hk3; dsimp only
              have h0 : (⟨3, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              have h1 : (⟨3, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              have h2 : (⟨3, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              have h4 : ¬ (4 ≤ (3 : ℕ) ∧ 3 ≤ n) := by omega
              simp only [h0, h1, h2, h4, ↓reduceIte]; ring
            · have h0v : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
              have h1v : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
              have h2v : k.val ≠ 2 := fun h => hk2 (Fin.ext h)
              have h3v : k.val ≠ 3 := fun h => hk3 (Fin.ext h)
              by_cases hkn : k.val ≤ n
              · have h4 : 4 ≤ k.val ∧ k.val ≤ n := ⟨by omega, hkn⟩
                simp only [hk0, hk1, hk2, hk3, h4, and_self, ↓reduceIte]; ring
              · have h4 : ¬ (4 ≤ k.val ∧ k.val ≤ n) := by omega
                have hy0_zero : y k = 0 := by
                  dsimp [y]; simp only [h0v, h1v, h2v, h3v, hkn, ↓reduceIte, ↓reduceDIte]
                rw [hy0_zero]
                simp only [hk0, hk1, hk2, hk3, h4, ↓reduceIte]; ring
    have hx_split : ∀ i : Fin n, x i =
        (if i = ⟨0, by omega⟩ then x0 else 0) +
        (if i = ⟨1, by omega⟩ then x1 else 0) +
        (if i = ⟨2, by omega⟩ then x2 else 0) +
        (if 3 ≤ i.val then x i else 0) := fun i => by
      dsimp only [x0, x1, x2]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; dsimp only
        have h1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : ¬ (3 ≤ (0 : ℕ)) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring
      · by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1; dsimp only
          have h0 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h2 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h3 : ¬ (3 ≤ (1 : ℕ)) := by omega
          simp only [h0, h2, h3, ↓reduceIte]; ring
        · by_cases hi2 : i = ⟨2, by omega⟩
          · subst hi2; dsimp only
            have h0 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have h1 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have h3 : ¬ (3 ≤ (2 : ℕ)) := by omega
            simp only [h0, h1, h3, ↓reduceIte]; ring
          · have h0v : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1v : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            have h2v : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
            have h3 : 3 ≤ i.val := by omega
            simp only [hi0, hi1, hi2, h3, ↓reduceIte]; ring
    have htail_bij : (∑ k : Fin m, if 4 ≤ k.val ∧ k.val ≤ n then y k else 0) =
        (∑ i : Fin n, if 3 ≤ i.val then x i else 0) / 2 := by
      let S_k := Finset.univ.filter fun k : Fin m => 4 ≤ k.val ∧ k.val ≤ n
      let S_i := Finset.univ.filter fun i : Fin n => 3 ≤ i.val
      have hL : (∑ k : Fin m, if 4 ≤ k.val ∧ k.val ≤ n then y k else 0) =
          ∑ k ∈ S_k, y k :=
        (Finset.sum_filter (p := fun k : Fin m => 4 ≤ k.val ∧ k.val ≤ n) y).symm
      have hR : (∑ i : Fin n, if 3 ≤ i.val then x i else 0) / 2 = ∑ i ∈ S_i, x i / 2 := by
        rw [← Finset.sum_filter (p := fun i : Fin n => 3 ≤ i.val), div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
      rw [hL, hR]
      refine Finset.sum_bij (fun k hk => (⟨k.val - 1, by
        have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin n))
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hk).2; dsimp; omega⟩)
        (fun k1 hk1 k2 hk2 h => by
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          have hv := congrArg Fin.val h; dsimp at hv
          ext; omega)
        (fun i hi => by
          have hi3 := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp)⟩)
        (fun k hk => by
          have h4n := (Finset.mem_filter.mp hk).2
          dsimp [y]
          have ha0 : k.val ≠ 0 := by omega
          have ha1 : k.val ≠ 1 := by omega
          have ha2 : k.val ≠ 2 := by omega
          have ha3 : k.val ≠ 3 := by omega
          simp only [ha0, ha1, ha2, ha3, h4n.2, ↓reduceIte, ↓reduceDIte])
    rw [Finset.sum_congr rfl fun k _ => hy_split k,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ => hx_split i,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [add_div, htail_bij]
    have hy0123 : y ⟨0, by omega⟩ + y ⟨1, by omega⟩ + y ⟨2, by omega⟩ + y ⟨3, by omega⟩ =
        (x0 + x1 + x2) / 2 := by
      have hy0' : y ⟨0, by omega⟩ = if x2 ≤ x0 then (x0 - x2) / 2 else 0 := rfl
      have hy1' : y ⟨1, by omega⟩ = if x2 ≤ x0 then x2 else x0 := rfl
      have hy2' : y ⟨2, by omega⟩ = if x2 ≤ x0 then x1 / 2 else (x0 + x1 - x2) / 2 := rfl
      have hy3' : y ⟨3, by omega⟩ = if x2 ≤ x0 then 0 else x2 - x0 := rfl
      rw [hy0', hy1', hy2', hy3']; split_ifs <;> linarith
    linarith

/-- Image of `orthantCone m` under `piNMLM n m` equals `coneR n` (`3 ≤ n, n + 1 ≤ m`). -/
theorem piNM_orthant_eq {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    piNMLM n m '' orthantCone m = coneR n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_coneR_iff hn]
    refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ (piNM n m *ᵥ y) i
      rcases Nat.lt_trichotomy i.val 2 with hi2 | hi2 | hi2
      · by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [heq, piNM_mulVec_zero hn hm]; linarith [hy ⟨0, by omega⟩, hy ⟨1, by omega⟩]
        · have heq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
          rw [heq, piNM_mulVec_one hn hm]; linarith [hy ⟨2, by omega⟩, hy ⟨3, by omega⟩]
      · have heq : i = ⟨2, by omega⟩ := Fin.ext hi2
        rw [heq, piNM_mulVec_two hn hm]; linarith [hy ⟨1, by omega⟩, hy ⟨3, by omega⟩]
      · rw [piNM_mulVec_ge_three hm _ (by omega)]; linarith [hy ⟨i.val + 1, by omega⟩]
    · change (piNM n m *ᵥ y) ⟨2, by omega⟩ ≤ (piNM n m *ᵥ y) ⟨0, by omega⟩ +
        (piNM n m *ᵥ y) ⟨1, by omega⟩
      rw [piNM_mulVec_zero hn hm, piNM_mulVec_one hn hm, piNM_mulVec_two hn hm]
      linarith [hy ⟨0, by omega⟩, hy ⟨2, by omega⟩]
  · intro hx
    obtain ⟨y, hy, hy_eq, _⟩ := piNM_preimage_nonneg hn hm hx
    exact ⟨y, hy, hy_eq⟩

/-- Image of `unitSimplex m` under `piNMLM n m` equals `polyP n` (`3 ≤ n, n + 1 ≤ m`). -/
theorem piNM_unitSimplex_eq {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    piNMLM n m '' unitSimplex m = polyP n := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy_nn, hy_sum⟩, rfl⟩
    rw [mem_polyP_iff hn]
    refine ⟨piNM_orthant_eq hn hm ▸ ⟨y, hy_nn, rfl⟩, ?_⟩
    change (∑ i : Fin n, (piNM n m *ᵥ y) i) ≤ 2
    have hsplit : ∀ i : Fin n, (piNM n m *ᵥ y) i =
        (if i = ⟨0, by omega⟩ then (piNM n m *ᵥ y) ⟨0, by omega⟩ else 0) +
        (if i = ⟨1, by omega⟩ then (piNM n m *ᵥ y) ⟨1, by omega⟩ else 0) +
        (if i = ⟨2, by omega⟩ then (piNM n m *ᵥ y) ⟨2, by omega⟩ else 0) +
        (if 3 ≤ i.val then (piNM n m *ᵥ y) i else 0) := fun i => by
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; dsimp only
        have h1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : ¬ (3 ≤ (0 : ℕ)) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring
      · by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1; dsimp only
          have h0 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h2 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h3 : ¬ (3 ≤ (1 : ℕ)) := by omega
          simp only [h0, h2, h3, ↓reduceIte]; ring
        · by_cases hi2 : i = ⟨2, by omega⟩
          · subst hi2; dsimp only
            have h0 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have h1 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            have h3 : ¬ (3 ≤ (2 : ℕ)) := by omega
            simp only [h0, h1, h3, ↓reduceIte]; ring
          · have h0v : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1v : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            have h2v : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
            have h3 : 3 ≤ i.val := by omega
            simp only [hi0, hi1, hi2, h3, ↓reduceIte]; ring
    have htail_le : (∑ i : Fin n, if 3 ≤ i.val then (piNM n m *ᵥ y) i else 0) =
        2 * ∑ k ∈ Finset.univ.filter fun k : Fin m => 4 ≤ k.val ∧ k.val ≤ n, y k := by
      let S_i := Finset.univ.filter fun i : Fin n => 3 ≤ i.val
      let S_k := Finset.univ.filter fun k : Fin m => 4 ≤ k.val ∧ k.val ≤ n
      have hL : (∑ i : Fin n, if 3 ≤ i.val then (piNM n m *ᵥ y) i else 0) =
          ∑ i ∈ S_i, 2 * y ⟨i.val + 1, by omega⟩ := by
        rw [← Finset.sum_filter (p := fun i : Fin n => 3 ≤ i.val)]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [piNM_mulVec_ge_three hm _ (Finset.mem_filter.mp hi).2]
      rw [hL, Finset.mul_sum]
      refine Finset.sum_bij (fun i hi => (⟨i.val + 1, by omega⟩ : Fin m))
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩)
        (fun i1 _ i2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun k hk => by
          have hk' := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
        (fun _ _ => rfl)
    have hsum_split : y ⟨0, by omega⟩ + y ⟨1, by omega⟩ + y ⟨2, by omega⟩ + y ⟨3, by omega⟩ +
        (∑ k ∈ Finset.univ.filter fun k : Fin m => 4 ≤ k.val ∧ k.val ≤ n, y k) ≤
        ∑ k : Fin m, y k := by
      let S_front : Finset (Fin m) :=
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
      let S_tail := Finset.univ.filter fun k : Fin m => 4 ≤ k.val ∧ k.val ≤ n
      have hdisj : Disjoint S_front S_tail := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        have hk' := (Finset.mem_filter.mp hk2).2
        simp only [S_front, Finset.mem_insert, Finset.mem_singleton] at hk1
        rcases hk1 with rfl | rfl | rfl | rfl <;> (dsimp at hk'; omega)
      have hfront_sum : ∑ k ∈ S_front, y k =
          y ⟨0, by omega⟩ + y ⟨1, by omega⟩ + y ⟨2, by omega⟩ + y ⟨3, by omega⟩ := by
        have h01 : (⟨0, by omega⟩ : Fin m) ∉ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin m)) := by
          simp [Fin.ext_iff]
        have h12 : (⟨1, by omega⟩ : Fin m) ∉ ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin m)) := by
          simp [Fin.ext_iff]
        have h23 : (⟨2, by omega⟩ : Fin m) ∉ ({⟨3, by omega⟩} : Finset (Fin m)) := by
          simp [Fin.ext_iff]
        simp [S_front, Finset.sum_insert, h01, h12, h23]; ring
      have hle_univ : ∑ k ∈ S_front ∪ S_tail, y k ≤ ∑ k : Fin m, y k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hy_nn k
      rw [Finset.sum_union hdisj, hfront_sum] at hle_univ
      exact hle_univ
    rw [Finset.sum_congr rfl fun i _ => hsplit i,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [piNM_mulVec_zero hn hm, piNM_mulVec_one hn hm, piNM_mulVec_two hn hm, htail_le]
    linarith
  · intro hx
    rw [mem_polyP_iff hn] at hx
    obtain ⟨y, hy_nn, hy_eq, hy_sum⟩ := piNM_preimage_nonneg hn hm hx.1
    exact ⟨y, ⟨hy_nn, by linarith [hx.2]⟩, hy_eq⟩

/-- `stdBasis 2` is a polyhedral circuit of `coneR n` (`3 ≤ n`). -/
theorem e2_isCircuit_coneR {n : ℕ} (hn : 3 ≤ n) :
    IsPolyCircuit (coneR n) (stdBasis ⟨2, by omega⟩) := by
  rw [isPolyCircuit_iff_isCircuit (coneRSys_isMinimalDesc hn).1]
  refine ⟨funext fun r => r.elim0, stdBasis_ne_zero _, fun y _ hy0 hsub => ?_⟩
  have hy_zero : ∀ i : Fin n, i ≠ ⟨2, by omega⟩ → y i = 0 := fun i hi => by
    by_contra hyi
    have hmem : (⟨i.val, by omega⟩ : Fin (n + 1)) ∈ supp ((coneRSys n).B *ᵥ y) := by
      rw [mem_supp_iff, coneRSys_row_lt, neg_ne_zero]; exact hyi
    have hm := hsub hmem
    rw [mem_supp_iff, coneRSys_row_lt, neg_ne_zero, stdBasis_apply] at hm
    simp [hi] at hm
  have hy2 : y ⟨2, by omega⟩ ≠ 0 := by
    by_contra h2; apply hy0; ext i
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; exact h2
    · exact hy_zero i hi
  ext r
  by_cases hr : r.val < n
  · let i : Fin n := ⟨r.val, hr⟩
    have hreq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [hreq, mem_supp_iff, coneRSys_row_lt, neg_ne_zero, mem_supp_iff, coneRSys_row_lt,
      neg_ne_zero, stdBasis_apply]
    by_cases hi2 : i = ⟨2, by omega⟩
    · simp [hi2, hy2]
    · simp [hi2, hy_zero i hi2]
  · have hreq : r = ⟨n, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
    rw [hreq, mem_supp_iff, coneRSys_row_last hn, mem_supp_iff, coneRSys_row_last hn,
      hy_zero ⟨0, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)),
      hy_zero ⟨1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)),
      stdBasis_apply, stdBasis_apply, stdBasis_apply]
    simp [hy2]

/-- `stdBasis 2` is a polyhedral circuit of `polyP n` (`3 ≤ n`). -/
theorem e2_isCircuit_polyP {n : ℕ} (hn : 3 ≤ n) :
    IsPolyCircuit (polyP n) (stdBasis ⟨2, by omega⟩) := by
  rw [isPolyCircuit_iff_isCircuit (polyPSys_isMinimalDesc hn).1]
  refine ⟨funext fun r => r.elim0, stdBasis_ne_zero _, fun y _ hy0 hsub => ?_⟩
  have hy_zero : ∀ i : Fin n, i ≠ ⟨2, by omega⟩ → y i = 0 := fun i hi => by
    by_contra hyi
    have hmem : (⟨i.val, by omega⟩ : Fin (n + 2)) ∈ supp ((polyPSys n).B *ᵥ y) := by
      have hr : (⟨i.val, by omega⟩ : Fin (n + 2)) =
          ⟨(⟨i.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ := Fin.ext rfl
      rw [hr, mem_supp_iff, polyPSys_row_lt, coneRSys_row_lt, neg_ne_zero]; exact hyi
    have hm := hsub hmem
    have hr : (⟨i.val, by omega⟩ : Fin (n + 2)) =
        ⟨(⟨i.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ := Fin.ext rfl
    rw [hr, mem_supp_iff, polyPSys_row_lt, coneRSys_row_lt, neg_ne_zero, stdBasis_apply] at hm
    simp [hi] at hm
  have hy2 : y ⟨2, by omega⟩ ≠ 0 := by
    by_contra h2; apply hy0; ext i
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; exact h2
    · exact hy_zero i hi
  have hsum_y : (∑ i : Fin n, y i) = y ⟨2, by omega⟩ := by
    rw [← Finset.add_sum_erase _ y (Finset.mem_univ ⟨2, by omega⟩)]
    have h0 : ∑ i ∈ Finset.univ.erase ⟨2, by omega⟩, y i = 0 :=
      Finset.sum_eq_zero fun i hi => hy_zero i (Finset.mem_erase.mp hi).1
    rw [h0, add_zero]
  ext r
  by_cases hr : r.val < n + 1
  · let r1 : Fin (n + 1) := ⟨r.val, hr⟩
    have hreq : r = ⟨r1.val, by omega⟩ := Fin.ext rfl
    rw [hreq, mem_supp_iff, polyPSys_row_lt, mem_supp_iff, polyPSys_row_lt]
    by_cases hrn : r.val < n
    · let i : Fin n := ⟨r.val, hrn⟩
      have hreq' : r1 = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hreq', coneRSys_row_lt, coneRSys_row_lt, neg_ne_zero, neg_ne_zero, stdBasis_apply]
      by_cases hi2 : i = ⟨2, by omega⟩
      · simp [hi2, hy2]
      · simp [hi2, hy_zero i hi2]
    · have hreq' : r1 = ⟨n, by omega⟩ := Fin.ext (by dsimp [r1]; omega)
      rw [hreq', coneRSys_row_last hn, coneRSys_row_last hn,
        hy_zero ⟨0, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)),
        hy_zero ⟨1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)),
        stdBasis_apply, stdBasis_apply, stdBasis_apply]
      simp [hy2]
  · have hreq : r = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
    rw [hreq, mem_supp_iff, polyPSys_row_last, mem_supp_iff, polyPSys_row_last, hsum_y]
    have hsum_e : (∑ i : Fin n, stdBasis ⟨2, by omega⟩ i) = 1 := by
      simp [stdBasis_apply]
    rw [hsum_e]; simp [hy2]

/-- Neither `c • stdBasis k` nor `c • (stdBasis k1 - stdBasis k2)` projects under `piNMLM n m`
onto `stdBasis 2` (`3 ≤ n, n + 1 ≤ m`). -/
theorem piNM_stdBasis_or_diff_ne_e2 {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    (∀ (k : Fin m) (c : ℚ), c • piNMLM n m (stdBasis k) ≠ stdBasis ⟨2, by omega⟩) ∧
    (∀ (k1 k2 : Fin m) (c : ℚ), k1 ≠ k2 →
      c • (piNMLM n m (stdBasis k1) - piNMLM n m (stdBasis k2)) ≠ stdBasis ⟨2, by omega⟩) := by
  have hcol0 : ∀ k : Fin m, (piNM n m *ᵥ stdBasis k) ⟨0, by omega⟩ =
      if k.val = 0 then 2 else if k.val = 1 then 1 else 0 := fun k => by
    rw [piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte]
      have h0 : (⟨0, by omega⟩ : Fin m) = k := Fin.ext hk0.symm
      have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [h0, h1, ↓reduceIte]; norm_num
    · by_cases hk1 : k.val = 1
      · simp only [hk1, ↓reduceIte]
        have h0 : (⟨0, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h1 : (⟨1, by omega⟩ : Fin m) = k := Fin.ext hk1.symm
        simp only [h0, h1, ↓reduceIte]; norm_num
      · have h0 : (⟨0, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h0, h1, hk0, hk1, ↓reduceIte]; norm_num
  have hcol1 : ∀ k : Fin m, (piNM n m *ᵥ stdBasis k) ⟨1, by omega⟩ =
      if k.val = 2 then 2 else if k.val = 3 then 1 else 0 := fun k => by
    rw [piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply]
    by_cases hk2 : k.val = 2
    · simp only [hk2, ↓reduceIte]
      have h2 : (⟨2, by omega⟩ : Fin m) = k := Fin.ext hk2.symm
      have h3 : (⟨3, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [h2, h3, ↓reduceIte]; norm_num
    · by_cases hk3 : k.val = 3
      · simp only [hk3, ↓reduceIte]
        have h2 : (⟨2, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨3, by omega⟩ : Fin m) = k := Fin.ext hk3.symm
        simp only [h2, h3, ↓reduceIte]; norm_num
      · have h2 : (⟨2, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h2, h3, hk2, hk3, ↓reduceIte]; norm_num
  have hcol2 : ∀ k : Fin m, (piNM n m *ᵥ stdBasis k) ⟨2, by omega⟩ =
      if k.val = 1 ∨ k.val = 3 then 1 else 0 := fun k => by
    rw [piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
    by_cases hk1 : k.val = 1
    · have h1 : (⟨1, by omega⟩ : Fin m) = k := Fin.ext hk1.symm
      have h3 : (⟨3, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hk1, true_or, ↓reduceIte]
      simp only [h1, h3, ↓reduceIte]; norm_num
    · by_cases hk3 : k.val = 3
      · have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨3, by omega⟩ : Fin m) = k := Fin.ext hk3.symm
        simp only [hk3, or_true, ↓reduceIte]
        simp only [h1, h3, ↓reduceIte]; norm_num
      · have h1 : (⟨1, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ k := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h1, h3, hk1, hk3, or_self, ↓reduceIte]; norm_num
  constructor
  · intro k c h
    have h2 := congrFun h ⟨2, by omega⟩
    have h0 := congrFun h ⟨0, by omega⟩
    have h1 := congrFun h ⟨1, by omega⟩
    change c * (piNM n m *ᵥ stdBasis k) ⟨2, by omega⟩ = stdBasis ⟨2, by omega⟩ ⟨2, by omega⟩ at h2
    change c * (piNM n m *ᵥ stdBasis k) ⟨0, by omega⟩ = stdBasis ⟨2, by omega⟩ ⟨0, by omega⟩ at h0
    change c * (piNM n m *ᵥ stdBasis k) ⟨1, by omega⟩ = stdBasis ⟨2, by omega⟩ ⟨1, by omega⟩ at h1
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    rw [hcol2, stdBasis_apply] at h2
    simp only [↓reduceIte] at h2
    rw [hcol0, stdBasis_apply] at h0
    simp only [h02, ↓reduceIte] at h0
    rw [hcol1, stdBasis_apply] at h1
    simp only [h12, ↓reduceIte] at h1
    split_ifs at h2 with hk13
    · have hc0 : c ≠ 0 := by rintro rfl; simp at h2
      rcases hk13 with hkv | hkv
      · simp [hkv] at h0; exact hc0 h0
      · simp [hkv] at h1; exact hc0 h1
    · simp at h2
  · intro k1 k2 c hne h
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h2 := congrFun h ⟨2, by omega⟩
      simp [stdBasis_apply] at h2
    have h2 := congrFun h ⟨2, by omega⟩
    have h0 := congrFun h ⟨0, by omega⟩
    have h1 := congrFun h ⟨1, by omega⟩
    change c * ((piNM n m *ᵥ stdBasis k1) ⟨2, by omega⟩ -
      (piNM n m *ᵥ stdBasis k2) ⟨2, by omega⟩) = 1 at h2
    change c * ((piNM n m *ᵥ stdBasis k1) ⟨0, by omega⟩ -
      (piNM n m *ᵥ stdBasis k2) ⟨0, by omega⟩) = 0 at h0
    change c * ((piNM n m *ᵥ stdBasis k1) ⟨1, by omega⟩ -
      (piNM n m *ᵥ stdBasis k2) ⟨1, by omega⟩) = 0 at h1
    have h0eq : (piNM n m *ᵥ stdBasis k1) ⟨0, by omega⟩ =
        (piNM n m *ᵥ stdBasis k2) ⟨0, by omega⟩ :=
      sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc0)
    have h1eq : (piNM n m *ᵥ stdBasis k1) ⟨1, by omega⟩ =
        (piNM n m *ᵥ stdBasis k2) ⟨1, by omega⟩ :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc0)
    have h2ne : (piNM n m *ᵥ stdBasis k1) ⟨2, by omega⟩ ≠
        (piNM n m *ᵥ stdBasis k2) ⟨2, by omega⟩ := fun heq => by
      rw [heq, sub_self, mul_zero] at h2; norm_num at h2
    rw [hcol0, hcol0] at h0eq
    rw [hcol1, hcol1] at h1eq
    rw [hcol2, hcol2] at h2ne
    by_cases hk1 : k1.val = 1 ∨ k1.val = 3
    · rcases hk1 with hk1_val | hk1_val
      · have hne1 : k2.val ≠ 1 := fun h => hne (Fin.ext (by omega))
        have h10n : (1 : ℕ) ≠ 0 := by omega
        simp only [hk1_val, h10n, ↓reduceIte] at h0eq
        by_cases h20 : k2.val = 0
        · simp only [h20, ↓reduceIte] at h0eq; norm_num at h0eq
        · simp only [h20, hne1, ↓reduceIte] at h0eq; norm_num at h0eq
      · have hne3 : k2.val ≠ 3 := fun h => hne (Fin.ext (by omega))
        have h32n : (3 : ℕ) ≠ 2 := by omega
        simp only [hk1_val, h32n, ↓reduceIte] at h1eq
        by_cases h22 : k2.val = 2
        · simp only [h22, ↓reduceIte] at h1eq; norm_num at h1eq
        · simp only [h22, hne3, ↓reduceIte] at h1eq; norm_num at h1eq
    · by_cases hk2 : k2.val = 1 ∨ k2.val = 3
      · rcases hk2 with hk2_val | hk2_val
        · have hne1 : k1.val ≠ 1 := fun h => hne (Fin.ext (by omega))
          have h10n : (1 : ℕ) ≠ 0 := by omega
          simp only [hk2_val, h10n, ↓reduceIte] at h0eq
          by_cases h10 : k1.val = 0
          · simp only [h10, ↓reduceIte] at h0eq; norm_num at h0eq
          · simp only [h10, hne1, ↓reduceIte] at h0eq; norm_num at h0eq
        · have hne3 : k1.val ≠ 3 := fun h => hne (Fin.ext (by omega))
          have h32n : (3 : ℕ) ≠ 2 := by omega
          simp only [hk2_val, h32n, ↓reduceIte] at h1eq
          by_cases h12 : k1.val = 2
          · simp only [h12, ↓reduceIte] at h1eq; norm_num at h1eq
          · simp only [h12, hne3, ↓reduceIte] at h1eq; norm_num at h1eq
      · simp only [hk1, hk2, ↓reduceIte] at h2ne
        exact h2ne rfl

/-- `stdBasis 2` is not in `piNMLM n m '' C(orthantCone m)` (`3 ≤ n, n + 1 ≤ m`). -/
theorem e2_not_mem_piNM_orthant_circuits {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    ¬ ∃ g, IsPolyCircuit (orthantCone m) g ∧ piNMLM n m g = stdBasis ⟨2, by omega⟩ := by
  rintro ⟨g, hg, hpi⟩
  rw [orthantCone_circuits] at hg
  rcases hg with ⟨k, c, _, rfl⟩
  rw [map_smul] at hpi
  exact (piNM_stdBasis_or_diff_ne_e2 hn hm).1 k c hpi

/-- `stdBasis 2` is not in `piNMLM n m '' C(hypercube m)` (`3 ≤ n, n + 1 ≤ m`). -/
theorem e2_not_mem_piNM_hypercube_circuits {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    ¬ ∃ g, IsPolyCircuit (hypercube m) g ∧ piNMLM n m g = stdBasis ⟨2, by omega⟩ := by
  rintro ⟨g, hg, hpi⟩
  rw [hypercube_circuits] at hg
  rcases hg with ⟨k, c, _, rfl⟩
  rw [map_smul] at hpi
  exact (piNM_stdBasis_or_diff_ne_e2 hn hm).1 k c hpi

/-- `stdBasis 2` is not in `piNMLM n m '' C(unitSimplex m)` (`3 ≤ n, n + 1 ≤ m`). -/
theorem e2_not_mem_piNM_unitSimplex_circuits {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    ¬ ∃ g, IsPolyCircuit (unitSimplex m) g ∧ piNMLM n m g = stdBasis ⟨2, by omega⟩ := by
  rintro ⟨g, hg, hpi⟩
  rw [unitSimplex_circuits (by omega)] at hg
  rcases hg with ⟨k, c, _, rfl⟩ | ⟨k1, k2, c, hne, _, rfl⟩
  · rw [map_smul] at hpi
    exact (piNM_stdBasis_or_diff_ne_e2 hn hm).1 k c hpi
  · rw [map_smul, map_sub] at hpi
    exact (piNM_stdBasis_or_diff_ne_e2 hn hm).2 k1 k2 c hne hpi

/-- `stdBasis 2` is not an edge direction of `coneR n` (`3 ≤ n`). -/
theorem e2_not_isEdgeDir_coneR {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsEdgeDir (coneR n) (stdBasis ⟨2, by omega⟩) := by
  have hV_only : ∀ v : Fin n → ℚ, IsVertex (coneR n) v → v = 0 := fun v hv => by
    rw [coneR, isVertex_iff_feasible_basicSol] at hv
    refine (hv.2.2 v (funext fun r => r.elim0) fun r hr => ?_)
    have hdr : (coneRSys n).d r = 0 := rfl
    rw [hdr] at hr
    exact hr
  rintro ⟨_, ⟨r, hr, c, hc, hrc⟩ | ⟨u, v, ⟨huv, huV, hvV, _⟩, _, _, _⟩⟩
  · have hr2 : r = c⁻¹ • stdBasis ⟨2, by omega⟩ := by
      rw [hrc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hrec : r ∈ (coneRSys n).recCone := by
      rw [← (coneRSys n).recSet_eq_recCone ⟨0, (mem_coneR_iff hn 0).mpr ⟨fun _ => le_rfl, by simp⟩⟩]
      exact hr.2.1
    change r ∈ coneR n at hrec
    rw [hr2, mem_coneR_iff hn] at hrec
    have h0 := hrec.1 ⟨2, by omega⟩
    have h1 := hrec.2
    simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply] at h0 h1
    have h02 : ¬ (⟨0, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : ¬ (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    simp only [↓reduceIte] at h0
    simp only [h02, h12, ↓reduceIte] at h1
    exact hc (inv_eq_zero.mp (le_antisymm (by linarith) (by linarith)))
  · exact huv ((hV_only u huV).trans (hV_only v hvV).symm)

/-- `stdBasis 2` is not an edge direction of `polyP n` (`3 ≤ n`). -/
theorem e2_not_isEdgeDir_polyP {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsEdgeDir (polyP n) (stdBasis ⟨2, by omega⟩) := by
  have hrec0 : recSet (polyP n) = {0} := by
    rw [polyP, (polyPSys n).recSet_eq_recCone (polyP_bounded_nonempty hn).2,
      ← (polyPSys n).isBounded_iff_recCone_eq_zero (polyP_bounded_nonempty hn).2]
    exact (polyP_bounded_nonempty hn).1
  rintro ⟨_, ⟨r, hr, _, _, _⟩ | ⟨u, v, ⟨huv, huV, hvV, _⟩, c, hc, hdiff⟩⟩
  · exact hr.1 (Set.mem_singleton_iff.mp (hrec0 ▸ hr.2.1))
  · have huv_eq : u - v = c⁻¹ • stdBasis ⟨2, by omega⟩ := by
      rw [hdiff, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hcoord_eq : ∀ k : Fin n, k ≠ ⟨2, by omega⟩ → u k = v k := fun k hk => by
      have hk' := congrFun huv_eq k
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply] at hk'
      simp only [hk, ↓reduceIte, mul_zero] at hk'
      exact sub_eq_zero.mp hk'
    have hu2_ne : u ⟨2, by omega⟩ ≠ v ⟨2, by omega⟩ := fun h => huv (funext fun k => by
      by_cases hk : k = ⟨2, by omega⟩
      · subst hk; exact h
      · exact hcoord_eq k hk)
    have hstep : ∀ w1 w2 : Fin n → ℚ, IsVertex (polyP n) w1 → IsVertex (polyP n) w2 →
        (∀ k : Fin n, k ≠ ⟨2, by omega⟩ → w1 k = w2 k) →
        w1 ⟨2, by omega⟩ < w2 ⟨2, by omega⟩ → False := by
      intro w1 w2 hw1V hw2V hweq hwlt
      rw [polyP, isVertex_iff_feasible_basicSol] at hw1V hw2V
      have hw1P := (mem_polyP_iff hn w1).mp hw1V.1
      have hw2P := (mem_polyP_iff hn w2).mp hw2V.1
      have hw1R := (mem_coneR_iff hn w1).mp hw1P.1
      have hw2R := (mem_coneR_iff hn w2).mp hw2P.1
      have hw1_sum_lt : (∑ i : Fin n, w1 i) < 2 := by
        have hsum1 : ∑ i : Fin n, w1 i =
            w1 ⟨2, by omega⟩ + ∑ i ∈ Finset.univ.erase ⟨2, by omega⟩, w1 i := by
          rw [← Finset.add_sum_erase _ w1 (Finset.mem_univ ⟨2, by omega⟩)]
        have hsum2 : ∑ i : Fin n, w2 i =
            w2 ⟨2, by omega⟩ + ∑ i ∈ Finset.univ.erase ⟨2, by omega⟩, w2 i := by
          rw [← Finset.add_sum_erase _ w2 (Finset.mem_univ ⟨2, by omega⟩)]
        have hrest : ∑ i ∈ Finset.univ.erase ⟨2, by omega⟩, w1 i =
            ∑ i ∈ Finset.univ.erase ⟨2, by omega⟩, w2 i :=
          Finset.sum_congr rfl fun i hi => hweq i (Finset.mem_erase.mp hi).1
        linarith [hw2P.2]
      have hw1_cone_lt : w1 ⟨2, by omega⟩ < w1 ⟨0, by omega⟩ + w1 ⟨1, by omega⟩ := by
        rw [hweq ⟨0, by omega⟩ (Fin.ext_iff.mp.mt (by dsimp; omega)),
          hweq ⟨1, by omega⟩ (Fin.ext_iff.mp.mt (by dsimp; omega))]
        linarith [hw2R.2]
      have hw1_other_zero : ∀ k : Fin n, k ≠ ⟨2, by omega⟩ → w1 k = 0 := fun k hk => by
        by_contra hkne
        have hpos : 0 < w1 k := lt_of_le_of_ne (hw1R.1 k) (Ne.symm hkne)
        have h0 := hw1V.2.2 (stdBasis k) (funext fun r => r.elim0) fun r hr => by
          by_cases hr_lt : r.val < n + 1
          · let r1 : Fin (n + 1) := ⟨r.val, hr_lt⟩
            have hreq : r = ⟨r1.val, by omega⟩ := Fin.ext rfl
            have hd : (polyPSys n).d r = 0 := by dsimp [polyPSys]; simp only [hr_lt, ↓reduceIte]
            rw [hreq, polyPSys_row_lt] at hr ⊢
            rw [hd] at hr
            by_cases hrn : r.val < n
            · let j : Fin n := ⟨r.val, hrn⟩
              have hreq' : r1 = ⟨j.val, by omega⟩ := Fin.ext rfl
              rw [hreq', coneRSys_row_lt] at hr ⊢
              by_cases hjk : j = k
              · rw [hjk] at hr; linarith
              · simp [stdBasis_apply, hjk]
            · have hreq' : r1 = ⟨n, by omega⟩ := Fin.ext (by dsimp [r1]; omega)
              rw [hreq', coneRSys_row_last hn] at hr
              linarith
          · have hreq : r = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
            have hd : (polyPSys n).d r = 2 := by dsimp [polyPSys]; simp only [hr_lt, ↓reduceIte]
            rw [hd, hreq, polyPSys_row_last] at hr
            linarith
        exact stdBasis_ne_zero k h0
      have hw2_0 : w2 ⟨0, by omega⟩ = 0 :=
        (hweq ⟨0, by omega⟩ (Fin.ext_iff.mp.mt (by dsimp; omega))).symm.trans
          (hw1_other_zero ⟨0, by omega⟩ (Fin.ext_iff.mp.mt (by dsimp; omega)))
      have hw2_1 : w2 ⟨1, by omega⟩ = 0 :=
        (hweq ⟨1, by omega⟩ (Fin.ext_iff.mp.mt (by dsimp; omega))).symm.trans
          (hw1_other_zero ⟨1, by omega⟩ (Fin.ext_iff.mp.mt (by dsimp; omega)))
      linarith [hw1R.1 ⟨2, by omega⟩, hw2R.2]
    rcases lt_or_gt_of_ne hu2_ne with hlt | hgt
    · exact hstep u v huV hvV hcoord_eq hlt
    · exact hstep v u hvV huV (fun k hk => (hcoord_eq k hk).symm) hgt

/-- Every column `piNMLM n m (stdBasis j)` for `j ≤ n` is an extreme ray of `coneR n`
(`3 ≤ n, n + 1 ≤ m`). -/
theorem isExtremeRay_piNM_col_coneR {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {j : Fin m}
    (hj : j.val ≤ n) :
    IsExtremeRay (coneR n) (piNMLM n m (stdBasis j)) := by
  have hrec_eq : recSet (coneR n) = coneR n := by
    rw [coneR, (coneRSys n).recSet_eq_recCone ⟨0, (mem_coneR_iff hn 0).mpr
      ⟨fun _ => le_rfl, by simp⟩⟩]
    ext x; simp only [LinSys.recCone, LinSys.poly, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hA, hB⟩ <;> exact ⟨hA, hB⟩
  have hr_mem : piNMLM n m (stdBasis j) ∈ coneR n :=
    piNM_orthant_eq hn hm ▸ ⟨stdBasis j, fun _ => by rw [stdBasis_apply]; split_ifs <;> norm_num, rfl⟩
  have hcol_ne : piNMLM n m (stdBasis j) ≠ 0 := by
    intro h
    by_cases hj0 : j.val = 0
    · have := congrFun h ⟨0, by omega⟩
      change (piNM n m *ᵥ stdBasis j) ⟨0, by omega⟩ = 0 at this
      rw [piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply] at this
      have h0 : (⟨0, by omega⟩ : Fin m) = j := Fin.ext hj0.symm
      have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun hh => by have hv := congrArg Fin.val hh; dsimp at hv; omega
      simp [h0, h1] at this
    · by_cases hj1 : j.val = 1
      · have := congrFun h ⟨2, by omega⟩
        change (piNM n m *ᵥ stdBasis j) ⟨2, by omega⟩ = 0 at this
        rw [piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply] at this
        have h1 : (⟨1, by omega⟩ : Fin m) = j := Fin.ext hj1.symm
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun hh => by have hv := congrArg Fin.val hh; dsimp at hv; omega
        simp [h1, h3] at this
      · by_cases hj2 : j.val = 2
        · have := congrFun h ⟨1, by omega⟩
          change (piNM n m *ᵥ stdBasis j) ⟨1, by omega⟩ = 0 at this
          rw [piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply] at this
          have h2 : (⟨2, by omega⟩ : Fin m) = j := Fin.ext hj2.symm
          have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun hh => by have hv := congrArg Fin.val hh; dsimp at hv; omega
          simp [h2, h3] at this
        · by_cases hj3 : j.val = 3
          · have := congrFun h ⟨2, by omega⟩
            change (piNM n m *ᵥ stdBasis j) ⟨2, by omega⟩ = 0 at this
            rw [piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply] at this
            have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun hh => by have hv := congrArg Fin.val hh; dsimp at hv; omega
            have h3 : (⟨3, by omega⟩ : Fin m) = j := Fin.ext hj3.symm
            simp [h1, h3] at this
          · have hj4 : 3 ≤ j.val - 1 := by omega
            have := congrFun h ⟨j.val - 1, by omega⟩
            change (piNM n m *ᵥ stdBasis j) ⟨j.val - 1, by omega⟩ = 0 at this
            rw [piNM_mulVec_ge_three hm _ hj4, stdBasis_apply] at this
            have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
            simp [hjeq] at this
  refine ⟨hcol_ne, ?_, fun u hu v hv huv => ?_⟩
  · rw [hrec_eq]; exact hr_mem
  rw [hrec_eq, mem_coneR_iff hn] at hu hv
  have hsingle : ∀ (k : Fin n) (a : ℚ), 0 < a →
      (∀ c : Fin n, c ≠ k → piNMLM n m (stdBasis j) c = 0) →
      piNMLM n m (stdBasis j) k = a →
      ∃ b1 b2 : ℚ, 0 ≤ b1 ∧ 0 ≤ b2 ∧
        u = b1 • piNMLM n m (stdBasis j) ∧ v = b2 • piNMLM n m (stdBasis j) := by
    intro k a ha hzero hk
    have ha_ne : a ≠ 0 := ne_of_gt ha
    refine ⟨u k / a, v k / a, div_nonneg (hu.1 k) (le_of_lt ha),
      div_nonneg (hv.1 k) (le_of_lt ha), ?_, ?_⟩
    · ext c
      by_cases hck : c = k
      · subst hck; rw [Pi.smul_apply, smul_eq_mul, hk, div_mul_cancel₀ _ ha_ne]
      · rw [Pi.smul_apply, smul_eq_mul, hzero c hck, mul_zero]
        have hs := congrFun huv c; rw [Pi.add_apply, hzero c hck] at hs
        linarith [hu.1 c, hv.1 c]
    · ext c
      by_cases hck : c = k
      · subst hck; rw [Pi.smul_apply, smul_eq_mul, hk, div_mul_cancel₀ _ ha_ne]
      · rw [Pi.smul_apply, smul_eq_mul, hzero c hck, mul_zero]
        have hs := congrFun huv c; rw [Pi.add_apply, hzero c hck] at hs
        linarith [hu.1 c, hv.1 c]
  have hpair : ∀ (k0 : Fin n), k0.val = 0 ∨ k0.val = 1 →
      (∀ c : Fin n, c ≠ k0 → c ≠ ⟨2, by omega⟩ → piNMLM n m (stdBasis j) c = 0) →
      piNMLM n m (stdBasis j) k0 = 1 →
      piNMLM n m (stdBasis j) ⟨2, by omega⟩ = 1 →
      ∃ b1 b2 : ℚ, 0 ≤ b1 ∧ 0 ≤ b2 ∧
        u = b1 • piNMLM n m (stdBasis j) ∧ v = b2 • piNMLM n m (stdBasis j) := by
    intro k0 hk0 hzero hk0_eq h2_eq
    have huz : ∀ c : Fin n, c ≠ k0 → c ≠ ⟨2, by omega⟩ → u c = 0 := fun c h1 h2 => by
      have hs := congrFun huv c; rw [Pi.add_apply, hzero c h1 h2] at hs
      linarith [hu.1 c, hv.1 c]
    have hvz : ∀ c : Fin n, c ≠ k0 → c ≠ ⟨2, by omega⟩ → v c = 0 := fun c h1 h2 => by
      have hs := congrFun huv c; rw [Pi.add_apply, hzero c h1 h2] at hs
      linarith [hu.1 c, hv.1 c]
    have hu_le : u ⟨2, by omega⟩ ≤ u k0 := by
      rcases hk0 with h0 | h1
      · have hke : k0 = ⟨0, by omega⟩ := Fin.ext h0
        have hu1 : u ⟨1, by omega⟩ = 0 :=
          huz ⟨1, by omega⟩ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
            (Fin.ne_of_val_ne (by dsimp; omega))
        rw [hke]; linarith [hu.2, hu1]
      · have hke : k0 = ⟨1, by omega⟩ := Fin.ext h1
        have hu0 : u ⟨0, by omega⟩ = 0 :=
          huz ⟨0, by omega⟩ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
            (Fin.ne_of_val_ne (by dsimp; omega))
        rw [hke]; linarith [hu.2, hu0]
    have hv_le : v ⟨2, by omega⟩ ≤ v k0 := by
      rcases hk0 with h0 | h1
      · have hke : k0 = ⟨0, by omega⟩ := Fin.ext h0
        have hv1 : v ⟨1, by omega⟩ = 0 :=
          hvz ⟨1, by omega⟩ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
            (Fin.ne_of_val_ne (by dsimp; omega))
        rw [hke]; linarith [hv.2, hv1]
      · have hke : k0 = ⟨1, by omega⟩ := Fin.ext h1
        have hv0 : v ⟨0, by omega⟩ = 0 :=
          hvz ⟨0, by omega⟩ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
            (Fin.ne_of_val_ne (by dsimp; omega))
        rw [hke]; linarith [hv.2, hv0]
    have hs0 := congrFun huv k0; rw [Pi.add_apply, hk0_eq] at hs0
    have hs2 := congrFun huv ⟨2, by omega⟩; rw [Pi.add_apply, h2_eq] at hs2
    have hu_eq : u ⟨2, by omega⟩ = u k0 := by linarith
    have hv_eq : v ⟨2, by omega⟩ = v k0 := by linarith
    refine ⟨u k0, v k0, hu.1 k0, hv.1 k0, ?_, ?_⟩
    · ext c
      by_cases hck : c = k0
      · subst hck; rw [Pi.smul_apply, smul_eq_mul, hk0_eq, mul_one]
      · by_cases hc2 : c = ⟨2, by omega⟩
        · subst hc2; rw [Pi.smul_apply, smul_eq_mul, h2_eq, hu_eq, mul_one]
        · rw [Pi.smul_apply, smul_eq_mul, hzero c hck hc2, huz c hck hc2, mul_zero]
    · ext c
      by_cases hck : c = k0
      · subst hck; rw [Pi.smul_apply, smul_eq_mul, hk0_eq, mul_one]
      · by_cases hc2 : c = ⟨2, by omega⟩
        · subst hc2; rw [Pi.smul_apply, smul_eq_mul, h2_eq, hv_eq, mul_one]
        · rw [Pi.smul_apply, smul_eq_mul, hzero c hck hc2, hvz c hck hc2, mul_zero]
  by_cases hj0 : j.val = 0
  · refine hsingle ⟨0, by omega⟩ 2 (by norm_num) (fun c hc => ?_) ?_
    · change (piNM n m *ᵥ stdBasis j) c = 0
      rcases Nat.lt_trichotomy c.val 2 with hc2 | hc2 | hc2
      · have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
        have hceq : c = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := c.isLt; omega)
        rw [hceq, piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply]
        have h2 : (⟨2, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [h2, h3]
      · have hceq : c = ⟨2, by omega⟩ := Fin.ext hc2
        rw [hceq, piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
        have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [h1, h3]
      · rw [piNM_mulVec_ge_three hm _ (by omega), stdBasis_apply]
        have hne : (⟨c.val + 1, by omega⟩ : Fin m) ≠ j := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hne]
    · change (piNM n m *ᵥ stdBasis j) ⟨0, by omega⟩ = 2
      rw [piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
      have h0 : (⟨0, by omega⟩ : Fin m) = j := Fin.ext hj0.symm
      have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [h0, h1]
  · by_cases hj1 : j.val = 1
    · refine hpair ⟨0, by omega⟩ (Or.inl rfl) (fun c hc0 hc2 => ?_) ?_ ?_
      · change (piNM n m *ᵥ stdBasis j) c = 0
        rcases Nat.lt_trichotomy c.val 2 with hlt | heq2 | hgt
        · have hc0v : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
          have hceq : c = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := c.isLt; omega)
          rw [hceq, piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply]
          have h2 : (⟨2, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
          have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [h2, h3]
        · exact absurd (Fin.ext heq2) hc2
        · rw [piNM_mulVec_ge_three hm _ (by omega), stdBasis_apply]
          have hne : (⟨c.val + 1, by omega⟩ : Fin m) ≠ j := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hne]
      · change (piNM n m *ᵥ stdBasis j) ⟨0, by omega⟩ = 1
        rw [piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
        have h0 : (⟨0, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        have h1 : (⟨1, by omega⟩ : Fin m) = j := Fin.ext hj1.symm
        simp [h0, h1]
      · change (piNM n m *ᵥ stdBasis j) ⟨2, by omega⟩ = 1
        rw [piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
        have h1 : (⟨1, by omega⟩ : Fin m) = j := Fin.ext hj1.symm
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [h1, h3]
    · by_cases hj2 : j.val = 2
      · refine hsingle ⟨1, by omega⟩ 2 (by norm_num) (fun c hc => ?_) ?_
        · change (piNM n m *ᵥ stdBasis j) c = 0
          rcases Nat.lt_trichotomy c.val 2 with hc2 | hc2 | hc2
          · have hc1 : c.val ≠ 1 := fun h => hc (Fin.ext h)
            have hceq : c = ⟨0, by omega⟩ := Fin.ext (by dsimp; have := c.isLt; omega)
            rw [hceq, piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
            have h0 : (⟨0, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [h0, h1]
          · have hceq : c = ⟨2, by omega⟩ := Fin.ext hc2
            rw [hceq, piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
            have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [h1, h3]
          · rw [piNM_mulVec_ge_three hm _ (by omega), stdBasis_apply]
            have hne : (⟨c.val + 1, by omega⟩ : Fin m) ≠ j := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hne]
        · change (piNM n m *ᵥ stdBasis j) ⟨1, by omega⟩ = 2
          rw [piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply]
          have h2 : (⟨2, by omega⟩ : Fin m) = j := Fin.ext hj2.symm
          have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [h2, h3]
      · by_cases hj3 : j.val = 3
        · refine hpair ⟨1, by omega⟩ (Or.inr rfl) (fun c hc1 hc2 => ?_) ?_ ?_
          · change (piNM n m *ᵥ stdBasis j) c = 0
            rcases Nat.lt_trichotomy c.val 2 with hlt | heq2 | hgt
            · have hc1v : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
              have hceq : c = ⟨0, by omega⟩ := Fin.ext (by dsimp; have := c.isLt; omega)
              rw [hceq, piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
              have h0 : (⟨0, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [h0, h1]
            · exact absurd (Fin.ext heq2) hc2
            · rw [piNM_mulVec_ge_three hm _ (by omega), stdBasis_apply]
              have hne : (⟨c.val + 1, by omega⟩ : Fin m) ≠ j := fun h => by
                have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [hne]
          · change (piNM n m *ᵥ stdBasis j) ⟨1, by omega⟩ = 1
            rw [piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply]
            have h2 : (⟨2, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            have h3 : (⟨3, by omega⟩ : Fin m) = j := Fin.ext hj3.symm
            simp [h2, h3]
          · change (piNM n m *ᵥ stdBasis j) ⟨2, by omega⟩ = 1
            rw [piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
            have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            have h3 : (⟨3, by omega⟩ : Fin m) = j := Fin.ext hj3.symm
            simp [h1, h3]
        · have hj4 : 3 ≤ j.val - 1 := by omega
          refine hsingle ⟨j.val - 1, by omega⟩ 2 (by norm_num) (fun c hc => ?_) ?_
          · change (piNM n m *ᵥ stdBasis j) c = 0
            rcases Nat.lt_trichotomy c.val 2 with hc2 | hc2 | hc2
            · by_cases hc0 : c.val = 0
              · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc0
                rw [hceq, piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
                have h0 : (⟨0, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                simp [h0, h1]
              · have hceq : c = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hceq, piNM_mulVec_one hn hm, stdBasis_apply, stdBasis_apply]
                have h2 : (⟨2, by omega⟩ : Fin m) ≠ j := fun h => by
                  have hv := congrArg Fin.val h; dsimp at hv; omega
                have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by
                  have hv := congrArg Fin.val h; dsimp at hv; omega
                simp [h2, h3]
            · have hceq : c = ⟨2, by omega⟩ := Fin.ext (by dsimp; exact hc2)
              rw [hceq, piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
              have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := fun h => by
                have hv := congrArg Fin.val h; dsimp at hv; omega
              have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := fun h => by
                have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [h1, h3]
            · rw [piNM_mulVec_ge_three hm _ (by omega), stdBasis_apply]
              have hne : (⟨c.val + 1, by omega⟩ : Fin m) ≠ j := fun h => by
                apply hc; ext; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
              simp [hne]
          · change (piNM n m *ᵥ stdBasis j) ⟨j.val - 1, by omega⟩ = 2
            rw [piNM_mulVec_ge_three hm _ hj4, stdBasis_apply]
            have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
            simp [hjeq]


/-- `polyP n` is convex (`3 ≤ n`). -/
theorem polyP_convex {n : ℕ} (hn : 3 ≤ n) : Convex ℚ (polyP n) := by
  rw [← (polyPSys_isMinimalDesc hn).1.poly_eq]
  exact (polyPSys n).poly_convex

end LowDimNonInheritance

end PNP.BB23NonInheritanceConstructionsCore

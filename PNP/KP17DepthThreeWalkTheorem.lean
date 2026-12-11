/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP17DepthThreeRandomAndUBCore

/-!
# KP17 Depth-2 Deterministic Lower Bounds via Adversarial Random Walk (Theorems 13–14, Corollary 15)

This module formalizes **Section 5.2 (`Normalization`, `walk(A, s, d)`, `Theorems 13–14`,
`Corollary 15`)** of Alexander S. Kulikov and Vladimir V. Podolskii, *"Computing Majority by
Constant Depth Majority Circuits with Low Fan-in Gates"* (*34th STACS*, 2017, LIPIcs Vol. 66,
pp. 49:1–49:14, `doi:10.4230/LIPIcs.STACS.2017.49`; full proofs in ECCC `TR16-158`; *TOCS* 2019,
`doi:10.1007/s00224-018-9900-3`):

1. **Two-Stage Formula Normalization (`Section 1`, `[KP17-E3]`):**
   - `stage1_normalize`: Eliminates AND-like bottom gates killable to `false` by fixing fewer
     than `n / (120 * k)` variables to `false`, costing at most `n / 120` fixed zeros.
   - `exists_min_var_gate_card_le`: Chooses a least frequent live variable `xStar`, forcing at
     most `k^2 / |S₁|` active gates `G_star` depending on `xStar`, and deriving `n^2 ≤ 125 * k^3`
     whenever `400 * k ≤ n` and `100 ≤ n`.
   - `stage2_normalize`: Iteratively eliminates (1) gates in `G_star` fixable to `true` using
     fewer than `n^2 / (125 * k^2)` ones in `X \ {xStar}`, (2) gates with `varWeight xStar >
     125 * k^3 / n^2`, and (3) variables with total weight `> 125 * k^3 / n^2`, fixing at most
     `3 * n / 100` variables to `true`.
   - Preserves `n' = |X'| ≥ 96 * n / 100`, normalized threshold `c' = t' / n' ∈ [47/100, 25/48]`,
     zero-pool `|Z| ≥ (23/48) * n' > (45/100) * n'`, and walk bound `s * k ≤ (9/40) * n'`.
2. **Walk Stopping & Case 1 Hypergeometric Contradiction (`Section 2`):**
   - `WalkStopsBefore` models early termination of `walk(A, s, d)` on balanced assignments
     `A` (`A(xStar) = false`, `w_{X'}(A) = t' - 1`).
   - Using `lemma5_hypergeom_tail_le` (`t < s`, `|Z₀| ≤ k`, `|Z| ≥ (45/100) * n'`,
     `s * k ≤ (9/40) * n'`, `d = W_eff * d₀`), no balanced input ever halts early.
3. **Zero-Coupling Supermartingale & Case 2.2 (`Section 3`, `[KP17-E2]`):**
   - Evaluates the exact hitting probability `walkHitProb` on the walk tree without a coupling
     product space via potential `Φ(A, hits) = 4^hits * ∏_H (1 + 3 * p(H₀, H))^{rem(H, A)}`.
   - Recovers exact `(k^6 / n^4) * d` concentration (`μ₃ = 93750 * d * k^6 / n^4`) and Case 2.1
     via union bound over `≤ k` high-difference gates (`f = W_eff * M_hits`).
4. **Case 2.1 Antichain Count & Theorems 13–14, Corollary 15 (`Sections 4–5`):**
   - Uses `lemma4_antichain_hypergeom_le` with `ε = 45/100` and support `|S₀| ≥ n^2 / (125 * k^2)`
     to upper-bound `s` by `O(d * (f + d) * k^3 / n^2)`, yielding:
     - `theorem14_majDepth2_boundedWeight_lb`: `k^{10} * W^3 * (log n)^2 ≥ c₁₄ * n^7`,
     - `theorem13_majDepth2_det_lb`: `k^{19} * (log n)^2 ≥ c₁₃ * n^{13}`,
     - `corollary15_majDepth2_unweighted_lb`: `k^{10} * (log n)^2 ≥ c₁₄ * n^7` (`W = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KP17DepthThreeWalkTheorem

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17HypergeometricBoundsCore
open PNP.KP17DepthTwoMajorityBoundsCore
open PNP.KP17DepthTwoRandomizedBoundsCore
open PNP.KP17DepthThreeRandomAndUBCore

/-! ## Section 1: Two-Stage Normalization & Cube Threshold Bounds (`[KP17-E3]`) -/

section Normalization

/-- Assignment supported on `fixedOne ∪ B` (equal to `true` iff coordinate lies in `fixedOne ∪ B`). -/
private def assignOfUnion {n : Nat} (fixedOne B : Finset (Fin n)) : Assign n :=
  fun i => decide (i ∈ fixedOne ∪ B)

private lemma assignOfUnion_mono {n : Nat} (fixedOne : Finset (Fin n)) {B₁ B₂ : Finset (Fin n)}
    (h : B₁ ⊆ B₂) : leAssign (assignOfUnion fixedOne B₁) (assignOfUnion fixedOne B₂) := by
  intro i hi
  simp only [assignOfUnion, decide_eq_true_eq, Finset.mem_union] at hi ⊢
  rcases hi with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (h h2)

/-- Validity of `A : Assign n` on a partition `(X', fixedOne, fixedZero)`: `A` is `true` on
`fixedOne` and `false` outside `X' ∪ fixedOne`. -/
def IsValidOn {n : Nat} (X' fixedOne : Finset (Fin n)) (A : Assign n) : Prop :=
  (∀ i ∈ fixedOne, A i = true) ∧ (∀ i : Fin n, i ∉ X' → i ∉ fixedOne → A i = false)

private lemma leAssign_of_assignOfUnion_valid {n : Nat} {X' fixedOne B : Finset (Fin n)}
    {A : Assign n} (hval : IsValidOn X' fixedOne A) (hB : ∀ i ∈ B, A i = true) :
    leAssign (assignOfUnion fixedOne B) A := by
  intro i hi
  simp only [assignOfUnion, decide_eq_true_eq, Finset.mem_union] at hi
  rcases hi with h1 | h2
  · exact hval.1 i h1
  · exact hB i h2

private lemma valid_leAssign_assignOfUnion {n : Nat} {X' fixedOne B : Finset (Fin n)}
    {A : Assign n} (hval : IsValidOn X' fixedOne A) (hsub : ∀ i ∈ X', A i = true → i ∈ B) :
    leAssign A (assignOfUnion fixedOne B) := by
  intro i hi
  simp only [assignOfUnion, decide_eq_true_eq, Finset.mem_union]
  by_cases h1 : i ∈ fixedOne
  · exact Or.inl h1
  · by_cases hx : i ∈ X'
    · exact Or.inr (hsub i hx hi)
    · have hf := hval.2 i hx h1
      rw [hf] at hi
      cases hi

private lemma hammingWeight_of_isValidOn {n : Nat} {X' fixedOne : Finset (Fin n)}
    (hdisj : Disjoint X' fixedOne) {A : Assign n} (hval : IsValidOn X' fixedOne A) :
    hammingWeight A = fixedOne.card + weightOn X' A := by
  unfold hammingWeight weightOn
  have hunion : (Finset.univ.filter fun i : Fin n => A i = true) =
      fixedOne ∪ (X'.filter fun i : Fin n => A i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hi
      by_cases h1 : i ∈ fixedOne
      · exact Or.inl h1
      · by_cases hx : i ∈ X'
        · exact Or.inr ⟨hx, hi⟩
        · have hf := hval.2 i hx h1
          rw [hf] at hi; cases hi
    · rintro (h1 | ⟨_, hi⟩)
      · exact hval.1 i h1
      · exact hi
  have hdisj' : Disjoint fixedOne (X'.filter fun i : Fin n => A i = true) :=
    Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.disjoint_right.mp hdisj h1) (Finset.mem_filter.mp h2).1
  rw [hunion, Finset.card_union_of_disjoint hdisj']

private lemma isValidOn_flipCoord_of_mem {n : Nat} {X' fixedOne : Finset (Fin n)}
    {A : Assign n} (hval : IsValidOn X' fixedOne A) {x : Fin n} (hx : x ∈ X')
    (hdisj : Disjoint X' fixedOne) : IsValidOn X' fixedOne (flipCoord A x) := by
  refine ⟨fun i hi => ?_, fun i hiX hiF => ?_⟩
  · have hne : i ≠ x := fun h => (Finset.disjoint_left.mp hdisj) (h ▸ hx) hi
    rw [flipCoord_ne A hne]
    exact hval.1 i hi
  · have hne : i ≠ x := fun h => hiX (h ▸ hx)
    rw [flipCoord_ne A hne]
    exact hval.2 i hiX hiF

private theorem stage1_exists {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (C : MajDepth2 n k) :
    ∃ (S₁ : Finset (Fin n)) (G₁ : Finset (PosThrGate n)),
      G₁ ⊆ C.bottom.toFinset ∧
      (Finset.univ \ S₁).card ≤ (C.bottom.toFinset.card - G₁.card) * ((n - 1) / (120 * k)) ∧
      (∀ A : Assign n, (∀ i ∉ S₁, A i = false) →
        ∀ g ∈ C.bottom.toFinset \ G₁, g.eval A = false) ∧
      (∀ g ∈ G₁, ∀ F ⊆ S₁, F.card * (120 * k) < n →
        g.eval (fun i => decide (i ∈ S₁ \ F)) = true) := by
  have hstep_rec : ∀ m : Nat, ∀ (S : Finset (Fin n)) (G : Finset (PosThrGate n)),
      G.card = m →
      G ⊆ C.bottom.toFinset →
      (Finset.univ \ S).card ≤ (C.bottom.toFinset.card - G.card) * ((n - 1) / (120 * k)) →
      (∀ A : Assign n, (∀ i ∉ S, A i = false) →
        ∀ g ∈ C.bottom.toFinset \ G, g.eval A = false) →
      ∃ (S₁ : Finset (Fin n)) (G₁ : Finset (PosThrGate n)),
        G₁ ⊆ C.bottom.toFinset ∧
        (Finset.univ \ S₁).card ≤ (C.bottom.toFinset.card - G₁.card) * ((n - 1) / (120 * k)) ∧
        (∀ A : Assign n, (∀ i ∉ S₁, A i = false) →
          ∀ g ∈ C.bottom.toFinset \ G₁, g.eval A = false) ∧
        (∀ g ∈ G₁, ∀ F ⊆ S₁, F.card * (120 * k) < n →
          g.eval (fun i => decide (i ∈ S₁ \ F)) = true) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro S G hm hGsub hcard hkill
        by_cases hbad : ∃ g ∈ G, ∃ F ⊆ S, F.card * (120 * k) < n ∧
            g.eval (fun i => decide (i ∈ S \ F)) = false
        · rcases hbad with ⟨g, hgG, F, hFS, hFsz, hgeval⟩
          let S' := S \ F
          let G' := G.erase g
          have hG'_sub : G' ⊆ C.bottom.toFinset := Finset.Subset.trans (Finset.erase_subset _ _) hGsub
          have hG'_card : G'.card + 1 = G.card := Finset.card_erase_add_one hgG
          have hm' : G'.card < m := by omega
          have hF_le : F.card ≤ (n - 1) / (120 * k) := by
            have h120 : 0 < 120 * k := by omega
            exact (Nat.le_div_iff_mul_le h120).mpr (by omega)
          have hdiff_sub : Finset.univ \ S' ⊆ (Finset.univ \ S) ∪ F := by
            intro i hi
            rw [Finset.mem_sdiff] at hi
            rw [Finset.mem_union, Finset.mem_sdiff]
            by_cases hiS : i ∈ S
            · refine Or.inr ?_
              by_contra hiF
              exact hi.2 (Finset.mem_sdiff.mpr ⟨hiS, hiF⟩)
            · exact Or.inl ⟨Finset.mem_univ _, hiS⟩
          have hcard' :
              (Finset.univ \ S').card ≤ (C.bottom.toFinset.card - G'.card) * ((n - 1) / (120 * k)) := by
            have hc1 := Finset.card_le_card hdiff_sub
            have hc2 := Finset.card_union_le (Finset.univ \ S) F
            have hG_le_top : G.card ≤ C.bottom.toFinset.card := Finset.card_le_card hGsub
            have hmul : (C.bottom.toFinset.card - G'.card) * ((n - 1) / (120 * k)) =
                (C.bottom.toFinset.card - G.card) * ((n - 1) / (120 * k)) + (n - 1) / (120 * k) := by
              rw [show C.bottom.toFinset.card - G'.card = (C.bottom.toFinset.card - G.card) + 1 by omega,
                Nat.add_mul, Nat.one_mul]
            omega
          have hkill' : ∀ A : Assign n, (∀ i ∉ S', A i = false) →
              ∀ h ∈ C.bottom.toFinset \ G', h.eval A = false := by
            intro A hA h hh
            rw [Finset.mem_sdiff] at hh
            by_cases hhg : h = g
            · subst hhg
              by_contra htrue
              have hAt : h.eval A = true := Bool.eq_true_of_not_eq_false htrue
              have hle : leAssign A (fun i => decide (i ∈ S \ F)) := by
                intro i hi
                simp only [decide_eq_true_eq]
                by_contra hi'
                have hf := hA i hi'
                rw [hf] at hi; cases hi
              have ht := h.eval_monotone hle hAt
              rw [ht] at hgeval
              cases hgeval
            · have hhG : h ∉ G := fun hmem => hh.2 (Finset.mem_erase.mpr ⟨hhg, hmem⟩)
              exact hkill A (fun i hiS => hA i (fun hiS' => hiS (Finset.mem_sdiff.mp hiS').1))
                h (Finset.mem_sdiff.mpr ⟨hh.1, hhG⟩)
          exact ih G'.card hm' S' G' rfl hG'_sub hcard' hkill'
        · push Not at hbad
          refine ⟨S, G, hGsub, hcard, hkill, ?_⟩
          intro g hg F hFS hFsz
          exact Bool.eq_true_of_not_eq_false (hbad g hg F hFS hFsz)
  exact hstep_rec C.bottom.toFinset.card Finset.univ C.bottom.toFinset rfl Finset.Subset.rfl
    (by simp) (fun _ _ g hg => by simp only [Finset.sdiff_self, Finset.notMem_empty] at hg)

private theorem k_pos_of_computes_majN {n k : Nat} (hn : 1 ≤ n) (C : MajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) : 1 ≤ k := by
  by_contra hk0
  have hk_zero : k = 0 := by omega
  have hbot : C.bottom = [] := List.eq_nil_of_length_eq_zero (by have := C.bottom_len; omega)
  have heq : C.eval (fun _ => false) = C.eval (fun _ => true) := by
    unfold MajDepth2.eval
    congr 1; funext j
    exfalso
    have hlt := j.isLt
    have hlen0 : C.bottom.length = 0 := by rw [hbot]; simp
    omega
  rw [hC, hC] at heq
  have h0 : majN n (fun _ => false) = false := by
    rw [majN, decide_eq_false_iff_not, not_le]
    have hw : hammingWeight (fun _ : Fin n => false) = 0 := by
      unfold hammingWeight; simp
    omega
  have h1 : majN n (fun _ => true) = true := by
    rw [majN_eq_true_iff]
    have hw : hammingWeight (fun _ : Fin n => true) = n := by
      unfold hammingWeight; simp
    omega
  rw [h0, h1] at heq
  cases heq

private theorem stage1_card_bound {n k : Nat} (_hn : 1 ≤ n) (hk : 1 ≤ k) (C : MajDepth2 n k)
    {S₁ : Finset (Fin n)} {G₁ : Finset (PosThrGate n)} (_hGsub : G₁ ⊆ C.bottom.toFinset)
    (hcard : (Finset.univ \ S₁).card ≤ (C.bottom.toFinset.card - G₁.card) * ((n - 1) / (120 * k))) :
    (Finset.univ \ S₁).card ≤ n / 120 ∧ 119 * n ≤ 120 * S₁.card := by
  have hcb_le : C.bottom.toFinset.card ≤ k :=
    le_trans (List.toFinset_card_le _) C.bottom_len
  have hdiv_le : (C.bottom.toFinset.card - G₁.card) * ((n - 1) / (120 * k)) ≤ n / 120 := by
    calc (C.bottom.toFinset.card - G₁.card) * ((n - 1) / (120 * k))
        ≤ k * ((n - 1) / (120 * k)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ k * (n / (120 * k)) := Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
      _ ≤ (120 * k) * (n / (120 * k)) / 120 := by
            rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      _ ≤ n / 120 := Nat.div_le_div_right (Nat.mul_div_le n (120 * k))
  have hf0 : (Finset.univ \ S₁).card ≤ n / 120 := le_trans hcard hdiv_le
  have hs_sum : S₁.card + (Finset.univ \ S₁).card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    have := Finset.card_le_univ S₁
    rw [Fintype.card_fin] at this; omega
  have h119 : 119 * n ≤ 120 * S₁.card := by omega
  exact ⟨hf0, h119⟩

private theorem choose_xStar_gate_bounds {n k : Nat} (_hn : 100 ≤ n) (_hk : 1 ≤ k)
    (_hk400 : 400 * k ≤ n) (C : MajDepth2 n k)
    {S₁ : Finset (Fin n)} {G₁ : Finset (PosThrGate n)}
    (h119 : 119 * n ≤ 120 * S₁.card) (hGsub : G₁ ⊆ C.bottom.toFinset) :
    ∃ xStar ∈ S₁, S₁.card * (∑ g ∈ G₁, g.varWeight xStar) ≤ k ^ 2 := by
  have hS_pos : 0 < S₁.card := by omega
  have hS_ne : S₁.Nonempty := Finset.card_pos.mp hS_pos
  have hsum_tot : ∑ x ∈ S₁, (∑ g ∈ G₁, g.varWeight x) ≤ k ^ 2 := by
    rw [Finset.sum_comm]
    have hgate : ∀ g ∈ G₁, ∑ x ∈ S₁, g.varWeight x ≤ k := by
      intro g hg
      have hg_cb : g ∈ C.bottom := List.mem_toFinset.mp (hGsub hg)
      calc ∑ x ∈ S₁, g.varWeight x
          ≤ ∑ x : Fin n, g.varWeight x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = g.totalWeight := g.totalWeight_eq_sum.symm
        _ ≤ k := C.bottom_fanIn g hg_cb
    calc ∑ g ∈ G₁, ∑ x ∈ S₁, g.varWeight x
        ≤ ∑ _g ∈ G₁, k := Finset.sum_le_sum hgate
      _ = G₁.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * k := Nat.mul_le_mul_right k
            (le_trans (Finset.card_le_card hGsub) (le_trans (List.toFinset_card_le _) C.bottom_len))
      _ = k ^ 2 := by ring
  obtain ⟨xStar, hxStar, hmin⟩ := Finset.exists_min_image S₁ (fun x => ∑ g ∈ G₁, g.varWeight x) hS_ne
  refine ⟨xStar, hxStar, ?_⟩
  calc S₁.card * (∑ g ∈ G₁, g.varWeight xStar)
      = ∑ _x ∈ S₁, (∑ g ∈ G₁, g.varWeight xStar) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S₁, (∑ g ∈ G₁, g.varWeight x) := Finset.sum_le_sum fun x hx => hmin x hx
    _ ≤ k ^ 2 := hsum_tot

private theorem balanced_contradiction_if_all_killed {n k : Nat} (hn : 100 ≤ n)
    (C : MajDepth2 n k) (hC : ∀ A : Assign n, C.eval A = majN n A)
    {X' fixedOne : Finset (Fin n)} (hdisj : Disjoint X' fixedOne)
    {xStar : Fin n} (hxStar : xStar ∈ X')
    (h95 : 95 * n ≤ 100 * X'.card) (hf1 : 100 * fixedOne.card ≤ 3 * n)
    (hG_stab : ∀ A : Assign n, IsValidOn X' fixedOne A → A xStar = false →
      ∀ g ∈ C.bottom, g.eval A = g.eval (flipCoord A xStar)) : False := by
  let t' : Nat := (n + 1) / 2 - fixedOne.card
  have hf1_le_half : fixedOne.card < (n + 1) / 2 := by omega
  have ht'_ge1 : 1 ≤ t' := by omega
  have ht'_le : t' - 1 ≤ (X'.erase xStar).card := by
    have hec : (X'.erase xStar).card = X'.card - 1 := Finset.card_erase_of_mem hxStar
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq ht'_le
  let A : Assign n := assignOfUnion fixedOne B
  have hB_X' : B ⊆ X' := Finset.Subset.trans hBsub (Finset.erase_subset _ _)
  have hx_not_B : xStar ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
  have hx_not_F1 : xStar ∉ fixedOne := Finset.disjoint_left.mp hdisj hxStar
  have hval : IsValidOn X' fixedOne A := by
    refine ⟨fun i hi => by simp [A, assignOfUnion, hi], fun i hiX hiF => ?_⟩
    simp only [A, assignOfUnion, decide_eq_false_iff_not, Finset.mem_union]
    rintro (h1 | h2)
    · exact hiF h1
    · exact hiX (hB_X' h2)
  have hAx : A xStar = false := by
    simp only [A, assignOfUnion, decide_eq_false_iff_not, Finset.mem_union]
    rintro (h | h) <;> [exact hx_not_F1 h; exact hx_not_B h]
  have hw_X' : weightOn X' A = t' - 1 := by
    unfold weightOn
    have hf_eq : (X'.filter fun i : Fin n => A i = true) = B := by
      ext i
      simp only [Finset.mem_filter, A, assignOfUnion, decide_eq_true_eq, Finset.mem_union]
      constructor
      · rintro ⟨hiX, h1 | h2⟩
        · exact absurd h1 (Finset.disjoint_left.mp hdisj hiX)
        · exact h2
      · intro h2; exact ⟨hB_X' h2, Or.inr h2⟩
    rw [hf_eq, hBcard]
  have hwA : hammingWeight A = (n + 1) / 2 - 1 := by
    rw [hammingWeight_of_isValidOn hdisj hval, hw_X']; omega
  have hwFlip : hammingWeight (flipCoord A xStar) = (n + 1) / 2 := by
    rw [hammingWeight_flipCoord, hAx]
    simp [hwA]; omega
  have hmaj0 : majN n A = false := by
    rw [majN, decide_eq_false_iff_not, not_le, hwA]; omega
  have hmaj1 : majN n (flipCoord A xStar) = true := by
    rw [majN_eq_true_iff, hwFlip]
  have hC_eq : C.eval A = C.eval (flipCoord A xStar) := by
    unfold MajDepth2.eval
    congr 1; funext j
    exact hG_stab A hval hAx C.bottom[j] (List.getElem_mem j.isLt)
  rw [hC A, hC (flipCoord A xStar), hmaj0, hmaj1] at hC_eq
  cases hC_eq

private theorem n_sq_le_125_k_cube {n k : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k) (hk400 : 400 * k ≤ n)
    (C : MajDepth2 n k) (hC : ∀ A : Assign n, C.eval A = majN n A) :
    n ^ 2 ≤ 125 * k ^ 3 := by
  by_contra hlt
  have hlt_k : 125 * k ^ 3 < n ^ 2 := by omega
  obtain ⟨S₁, G₁, hGsub, hcard, hkill, hstage1⟩ := stage1_exists (by omega) hk C
  obtain ⟨hf0, h119⟩ := stage1_card_bound (by omega) hk C hGsub hcard
  obtain ⟨xStar, hxStar, hxmin⟩ := choose_xStar_gate_bounds hn hk hk400 C h119 hGsub
  let Gstar := G₁.filter fun g => 0 < g.varWeight xStar
  have hGs_sub : Gstar ⊆ G₁ := Finset.filter_subset _ _
  have hGs_card : Gstar.card ≤ ∑ g ∈ G₁, g.varWeight xStar := by
    calc Gstar.card
        = ∑ _g ∈ Gstar, 1 := by simp
      _ ≤ ∑ g ∈ Gstar, g.varWeight xStar := Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2
      _ ≤ ∑ g ∈ G₁, g.varWeight xStar := Finset.sum_le_sum_of_subset hGs_sub
  let fixedOne : Finset (Fin n) := (Gstar.biUnion fun g => g.supportFinset ∩ S₁).erase xStar
  have hf1_sub_S1 : fixedOne ⊆ S₁.erase xStar := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hbi⟩
    rcases Finset.mem_biUnion.mp hbi with ⟨g, _, hg⟩
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hg).2⟩
  have hf1_card : 100 * fixedOne.card ≤ 3 * n := by
    have hbi_le : fixedOne.card ≤ Gstar.card * k := by
      calc fixedOne.card
          ≤ (Gstar.biUnion fun g => g.supportFinset ∩ S₁).card := Finset.card_le_card (Finset.erase_subset _ _)
        _ ≤ ∑ g ∈ Gstar, (g.supportFinset ∩ S₁).card := Finset.card_biUnion_le
        _ ≤ ∑ g ∈ Gstar, k := Finset.sum_le_sum fun g hg => by
              have hg_cb : g ∈ C.bottom := List.mem_toFinset.mp (hGsub (hGs_sub hg))
              exact le_trans (Finset.card_le_card Finset.inter_subset_left)
                (le_trans g.supportFinset_card_le_totalWeight (C.bottom_fanIn g hg_cb))
        _ = Gstar.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hmul_S : S₁.card * Gstar.card ≤ k ^ 2 :=
      le_trans (Nat.mul_le_mul_left _ hGs_card) hxmin
    have h1 : 119 * n * Gstar.card ≤ 120 * k ^ 2 := by nlinarith only [h119, hmul_S]
    have h2 : 119 * n * fixedOne.card ≤ 120 * k ^ 3 := by nlinarith only [hbi_le, h1, hk]
    have h3 : 119 * 125 * n * fixedOne.card < 120 * n ^ 2 := by nlinarith only [h2, hlt_k]
    nlinarith only [h3, hn]
  let X' := S₁ \ fixedOne
  have hxStar_X' : xStar ∈ X' :=
    Finset.mem_sdiff.mpr ⟨hxStar, Finset.notMem_erase _ _⟩
  have hdisj : Disjoint X' fixedOne :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
  have hX'_card : 95 * n ≤ 100 * X'.card := by
    have hs1 : (Finset.univ \ S₁).card + S₁.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
      simpa [Finset.card_fin] using this
    have hdiff : X'.card = S₁.card - fixedOne.card := by
      apply Finset.card_sdiff_of_subset
      intro i hi; exact (Finset.mem_erase.mp (hf1_sub_S1 hi)).2
    omega
  refine balanced_contradiction_if_all_killed hn C hC hdisj hxStar_X' hX'_card hf1_card ?_
  intro A hval hAx g hg
  have hg_cb : g ∈ C.bottom.toFinset := List.mem_toFinset.mpr hg
  by_cases hg1 : g ∈ G₁
  · by_cases hgs : g ∈ Gstar
    · have ht1 : g.eval A = true := by
        have hst1 := hstage1 g hg1 {xStar} (Finset.singleton_subset_iff.mpr hxStar)
          (by simp only [Finset.card_singleton, one_mul]; omega)
        have hcon : g.eval A = g.eval (fun i => decide (i ∈ S₁ \ {xStar})) := by
          refine g.eval_congr_support fun i hi => ?_
          by_cases hiS : i ∈ S₁
          · by_cases hix : i = xStar
            · subst hix; simp [hAx]
            · have hi_f1 : i ∈ fixedOne := Finset.mem_erase.mpr
                ⟨hix, Finset.mem_biUnion.mpr ⟨g, hgs, Finset.mem_inter.mpr ⟨hi, hiS⟩⟩⟩
              rw [hval.1 i hi_f1]
              simp [hiS, hix]
          · have hf : A i = false := hval.2 i
              (fun h => hiS (Finset.mem_sdiff.mp h).1)
              (fun h => hiS (Finset.mem_erase.mp (hf1_sub_S1 h)).2)
            rw [hf]; simp [hiS]
        rw [hcon]; exact hst1
      have hle : leAssign A (flipCoord A xStar) := by
        intro i hi
        by_cases hix : i = xStar
        · subst hix; rw [hAx] at hi; cases hi
        · rw [flipCoord_ne A hix]; exact hi
      rw [ht1, g.eval_monotone hle ht1]
    · have hw0 : g.varWeight xStar = 0 := by
        simp only [Gstar, Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hgs
        exact hgs hg1
      refine g.eval_congr_support fun i hi => ?_
      have hne : i ≠ xStar := fun h => by
        subst h
        have hp : 0 < g.varWeight i := (Finset.mem_filter.mp hi).2
        omega
      rw [flipCoord_ne A hne]
  · have hA_out : ∀ i ∉ S₁, A i = false := fun i hi =>
      hval.2 i (fun h => hi (Finset.mem_sdiff.mp h).1)
        (fun h => hi (Finset.mem_erase.mp (hf1_sub_S1 h)).2)
    have hF_out : ∀ i ∉ S₁, flipCoord A xStar i = false := fun i hi => by
      have hne : i ≠ xStar := fun h => hi (h ▸ hxStar)
      rw [flipCoord_ne A hne]; exact hA_out i hi
    rw [hkill A hA_out g (Finset.mem_sdiff.mpr ⟨hg_cb, hg1⟩),
        hkill (flipCoord A xStar) hF_out g (Finset.mem_sdiff.mpr ⟨hg_cb, hg1⟩)]

/-- Normalized subcube and residual formula state produced by KP17's two-stage normalization. -/
structure NormalizedFormula (n k : Nat) (C : MajDepth2 n k) where
  -- Surviving active variables `X'` containing `xStar`.
  X' : Finset (Fin n)
  -- Variables fixed to `true` during Stage 2.
  fixedOne : Finset (Fin n)
  -- Variables fixed to `false` during Stage 1.
  fixedZero : Finset (Fin n)
  -- Canonical least-frequent variable `x* ∈ X'`.
  xStar : Fin n
  -- Surviving active bottom gates depending on `x*`.
  Gcurr : Finset (PosThrGate n)
  -- Stage-1 gates before `x*`-filtering.
  G1 : Finset (PosThrGate n)
  -- Stage-2 gates depending on `x*` before Rules 1–2.
  Gstar : Finset (PosThrGate n)
  -- Effective normalized variable-weight cap `min W (125 * k^3 / n^2)`.
  W_eff : Nat
  -- Normalized majority threshold `t' = (n + 1) / 2 - fixedOne.card`.
  t' : Nat
  -- `xStar` lies in `X'`.
  hxStar_mem : xStar ∈ X'
  -- `X'` and `fixedOne` are disjoint.
  hdisj_XF1 : Disjoint X' fixedOne
  -- `X'` and `fixedZero` are disjoint.
  hdisj_XF0 : Disjoint X' fixedZero
  -- `fixedOne` and `fixedZero` are disjoint.
  hdisj_F10 : Disjoint fixedOne fixedZero
  -- `X' ∪ fixedOne ∪ fixedZero = Finset.univ`.
  hpart_univ : X' ∪ fixedOne ∪ fixedZero = Finset.univ
  -- Stage-1 zero budget: `fixedZero.card ≤ n / 120`.
  hf0_le : fixedZero.card ≤ n / 120
  -- Stage-2 one budget: `100 * fixedOne.card ≤ 3 * n`.
  hf1_le : 100 * fixedOne.card ≤ 3 * n
  -- Normalized variable count `[KP17-E3]`: `96 * n ≤ 100 * X'.card`.
  hn'_ge : 96 * n ≤ 100 * X'.card
  -- Normalized threshold identity.
  ht'_eq : t' = (n + 1) / 2 - fixedOne.card
  -- `1 ≤ t'`.
  ht'_ge1 : 1 ≤ t'
  -- Normalized threshold lower ratio `[KP17-E3]`: `47 / 100 ≤ t' / n'`.
  ht'_lo : 47 * X'.card ≤ 100 * t'
  -- Normalized threshold upper ratio `[KP17-E3]`: `t' / n' ≤ 25 / 48`.
  ht'_hi : 48 * t' ≤ 25 * X'.card
  -- Effective weight positivity `1 ≤ W_eff`.
  hWeff_ge1 : 1 ≤ W_eff
  -- Effective weight upper bound `W_eff ≤ 125 * k^3 / n^2`.
  hWeff_le_bound : W_eff ≤ 125 * k ^ 3 / n ^ 2
  -- `Gcurr ⊆ Gstar ⊆ G1 ⊆ C.bottom.toFinset`.
  hG_sub : Gcurr ⊆ Gstar ∧ Gstar ⊆ G1 ∧ G1 ⊆ C.bottom.toFinset
  -- Gate count bound `119 * n * Gcurr.card ≤ 120 * k ^ 2`.
  hG_card_le : 119 * n * Gcurr.card ≤ 120 * k ^ 2
  -- Stage-1 invariant: fixing `{xStar}` to `false` on `X' ∪ fixedOne` leaves `g ∈ Gcurr` true.
  hG_stage1 : ∀ g ∈ Gcurr, g.eval (fun i => decide (i ∈ (X' ∪ fixedOne).erase xStar)) = true
  -- Stage-2 Rule 1 invariant: `< n^2 / (125 * k^2)` ones in `X' \ {xStar}` cannot force `g`.
  hG_rule1 : ∀ g ∈ Gcurr, ∀ F ⊆ X'.erase xStar, F.card * (125 * k ^ 2) < n ^ 2 →
    g.eval (assignOfUnion fixedOne F) = false
  -- Stage-2 Rule 2 invariant: every `g ∈ Gcurr` has `g.varWeight xStar ≤ W_eff`.
  hG_rule2 : ∀ g ∈ Gcurr, g.varWeight xStar ≤ W_eff
  -- Stage-2 Rule 3 invariant: every `v ∈ X' \ {xStar}` has total weight `≤ 125 * k^3 / n^2` in `Gcurr`.
  hG_rule3 : ∀ v ∈ X'.erase xStar, (∑ g ∈ Gcurr, g.varWeight v) ≤ 125 * k ^ 3 / n ^ 2
  -- Local per-variable weight cap in `Gcurr` on `X'`.
  hG_var_le_Weff : ∀ g ∈ Gcurr, ∀ v ∈ X', g.varWeight v ≤ W_eff
  -- Inactive gates outside `Gcurr` do not change value when `xStar` flips from `false`.
  hOutside_stable : ∀ A : Assign n, IsValidOn X' fixedOne A → A xStar = false →
    ∀ g ∈ C.bottom, g ∉ Gcurr → g.eval (flipCoord A xStar) = g.eval A

private lemma stage2_exists {n k : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k) (_hk400 : 400 * k ≤ n)
    (_hnk3 : n ^ 2 ≤ 125 * k ^ 3) (C : MajDepth2 n k)
    {S₁ : Finset (Fin n)} {G₁ : Finset (PosThrGate n)}
    (h119 : 119 * n ≤ 120 * S₁.card) (hGsub : G₁ ⊆ C.bottom.toFinset)
    (hstage1 : ∀ g ∈ G₁, ∀ F ⊆ S₁, F.card * (120 * k) < n →
      g.eval (fun i => decide (i ∈ S₁ \ F)) = true)
    {xStar : Fin n} (hxStar : xStar ∈ S₁)
    (hxmin : S₁.card * (∑ g ∈ G₁, g.varWeight xStar) ≤ k ^ 2) :
    let Bw : Nat := 125 * k ^ 3 / n ^ 2
    let Gstar := G₁.filter fun g => 0 < g.varWeight xStar
    ∃ (X' : Finset (Fin n)) (Gcurr : Finset (PosThrGate n)),
      X' ⊆ S₁ ∧ xStar ∈ X' ∧ Gcurr ⊆ Gstar ∧
      100 * (S₁ \ X').card ≤ 3 * n ∧
      (∀ g ∈ Gstar \ Gcurr, ∀ A : Assign n, IsValidOn X' (S₁ \ X') A → g.eval A = true) ∧
      (∀ g ∈ Gcurr, ∀ F ⊆ X'.erase xStar, F.card * (125 * k ^ 2) < n ^ 2 →
        g.eval (assignOfUnion (S₁ \ X') F) = false) ∧
      (∀ g ∈ Gcurr, g.varWeight xStar ≤ Bw) ∧
      (∀ v ∈ X'.erase xStar, (∑ g ∈ Gcurr, g.varWeight v) ≤ Bw) := by
  intro Bw Gstar
  have hS1_sum_w : ∑ g ∈ Gstar, g.varWeight xStar ≤ ∑ g ∈ G₁, g.varWeight xStar :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hGs_card_le_sum : Gstar.card ≤ ∑ g ∈ Gstar, g.varWeight xStar := by
    calc Gstar.card
        = ∑ _g ∈ Gstar, 1 := by simp
      _ ≤ ∑ g ∈ Gstar, g.varWeight xStar := Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2
  have htot_star_weight : ∑ v ∈ S₁, (∑ g ∈ Gstar, g.varWeight v) ≤ Gstar.card * k := by
    rw [Finset.sum_comm]
    calc ∑ g ∈ Gstar, ∑ v ∈ S₁, g.varWeight v
        ≤ ∑ g ∈ Gstar, g.totalWeight := Finset.sum_le_sum fun g _ => by
            rw [g.totalWeight_eq_sum]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ ∑ _g ∈ Gstar, k := Finset.sum_le_sum fun g hg =>
            C.bottom_fanIn g (List.mem_toFinset.mp (hGsub (Finset.filter_subset _ _ hg)))
      _ = Gstar.card * k := by rw [Finset.sum_const, smul_eq_mul]
  have hstep : ∀ pot : Nat, ∀ (X U1 U2 U3 : Finset (Fin n)) (G Gr1 Gr2 : Finset (PosThrGate n)),
      2 * G.card + X.card = pot →
      X ⊆ S₁ → xStar ∈ X → G ⊆ Gstar →
      U1 ⊆ S₁.erase xStar → U2 ⊆ S₁.erase xStar → U3 ⊆ S₁.erase xStar →
      X = S₁ \ (U1 ∪ U2 ∪ U3) →
      Gr1 ⊆ Gstar → Gr2 ⊆ Gstar → Disjoint Gr1 Gr2 → Gr1 ∪ Gr2 = Gstar \ G →
      U1.card ≤ Gr1.card * ((n ^ 2 - 1) / (125 * k ^ 2)) →
      (Bw + 1) * U2.card ≤ k * (∑ g ∈ Gr2, g.varWeight xStar) →
      (Bw + 1) * U3.card ≤ ∑ v ∈ U3, (∑ g ∈ Gstar, g.varWeight v) →
      (∀ g ∈ Gstar \ G, ∀ A : Assign n, IsValidOn X (S₁ \ X) A → g.eval A = true) →
      ∃ (X' : Finset (Fin n)) (Gcurr : Finset (PosThrGate n)),
        X' ⊆ S₁ ∧ xStar ∈ X' ∧ Gcurr ⊆ Gstar ∧
        100 * (S₁ \ X').card ≤ 3 * n ∧
        (∀ g ∈ Gstar \ Gcurr, ∀ A : Assign n, IsValidOn X' (S₁ \ X') A → g.eval A = true) ∧
        (∀ g ∈ Gcurr, ∀ F ⊆ X'.erase xStar, F.card * (125 * k ^ 2) < n ^ 2 →
          g.eval (assignOfUnion (S₁ \ X') F) = false) ∧
        (∀ g ∈ Gcurr, g.varWeight xStar ≤ Bw) ∧
        (∀ v ∈ X'.erase xStar, (∑ g ∈ Gcurr, g.varWeight v) ≤ Bw) := by
    intro pot
    induction pot using Nat.strong_induction_on with
    | h pot ih =>
        intro X U1 U2 U3 G Gr1 Gr2 hpot hXS hxX hGG hU1 hU2 hU3 hXeq hGr1 hGr2 hGrd hGru
          hc1 hc2 hc3 hkill
        by_cases hr1 : ∃ g ∈ G, ∃ F ⊆ X.erase xStar, F.card * (125 * k ^ 2) < n ^ 2 ∧
            g.eval (assignOfUnion (S₁ \ X) F) = true
        · rcases hr1 with ⟨g, hgG, F, hFX, hFsz, hge⟩
          let X' := X \ F
          let U1' := U1 ∪ F
          let G' := G.erase g
          let Gr1' := insert g Gr1
          have hgGs : g ∈ Gstar := hGG hgG
          have hg_not_Gr12 : g ∉ Gr1 ∪ Gr2 := by rw [hGru, Finset.mem_sdiff]; exact fun h => h.2 hgG
          have hg_not_Gr1 : g ∉ Gr1 := fun h => hg_not_Gr12 (Finset.mem_union_left _ h)
          have hg_not_Gr2 : g ∉ Gr2 := fun h => hg_not_Gr12 (Finset.mem_union_right _ h)
          have hxX' : xStar ∈ X' := Finset.mem_sdiff.mpr ⟨hxX, fun h => (Finset.mem_erase.mp (hFX h)).1 rfl⟩
          have hpot' : 2 * G'.card + X'.card < pot := by
            have hg_c := Finset.card_erase_add_one hgG
            have hx_c : (X \ F).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
            dsimp only [G', X']
            omega
          have hX'_sub : X' ⊆ S₁ := Finset.Subset.trans Finset.sdiff_subset hXS
          have hU1' : U1' ⊆ S₁.erase xStar := Finset.union_subset hU1 fun i hi =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hFX hi)).1, hXS (Finset.mem_erase.mp (hFX hi)).2⟩
          have hXeq' : X' = S₁ \ (U1' ∪ U2 ∪ U3) := by
            dsimp only [X', U1']
            rw [hXeq]; ext i; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
          have hGr1' : Gr1' ⊆ Gstar := Finset.insert_subset_iff.mpr ⟨hgGs, hGr1⟩
          have hGrd' : Disjoint Gr1' Gr2 := Finset.disjoint_insert_left.mpr ⟨hg_not_Gr2, hGrd⟩
          have hGru' : Gr1' ∪ Gr2 = Gstar \ G' := by
            ext h; simp only [Gr1', G', Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
            have hu := Finset.ext_iff.mp hGru h
            simp only [Finset.mem_union, Finset.mem_sdiff] at hu
            constructor
            · rintro ((rfl | h1) | h2)
              · exact ⟨hgGs, fun h => h.1 rfl⟩
              · rcases hu.mp (Or.inl h1) with ⟨hs, hnG⟩
                exact ⟨hs, fun h => hnG h.2⟩
              · rcases hu.mp (Or.inr h2) with ⟨hs, hnG⟩
                exact ⟨hs, fun h => hnG h.2⟩
            · rintro ⟨hs, hnG⟩
              by_cases hhg : h = g
              · exact Or.inl (Or.inl hhg)
              · have hnot : h ∉ G := fun hm => hnG ⟨hhg, hm⟩
                rcases hu.mpr ⟨hs, hnot⟩ with h1 | h2
                · exact Or.inl (Or.inr h1)
                · exact Or.inr h2
          have hc1' : U1'.card ≤ Gr1'.card * ((n ^ 2 - 1) / (125 * k ^ 2)) := by
            have hF_le : F.card ≤ (n ^ 2 - 1) / (125 * k ^ 2) :=
              (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
            calc U1'.card
                ≤ U1.card + F.card := Finset.card_union_le _ _
              _ ≤ Gr1.card * ((n ^ 2 - 1) / (125 * k ^ 2)) + (n ^ 2 - 1) / (125 * k ^ 2) :=
                    Nat.add_le_add hc1 hF_le
              _ = (Gr1.card + 1) * ((n ^ 2 - 1) / (125 * k ^ 2)) := by ring
              _ = Gr1'.card * ((n ^ 2 - 1) / (125 * k ^ 2)) := by
                    rw [Finset.card_insert_of_notMem hg_not_Gr1]
          have hkill' : ∀ h ∈ Gstar \ G', ∀ A : Assign n, IsValidOn X' (S₁ \ X') A → h.eval A = true := by
            intro h hh A hval
            have hval_old : IsValidOn X (S₁ \ X) A := by
              refine ⟨fun i hi => hval.1 i ?_, fun i hiX hiF => hval.2 i (fun hm => hiX ?_) ?_⟩
              · have hsd := Finset.mem_sdiff.mp hi
                exact Finset.mem_sdiff.mpr ⟨hsd.1, fun hm => hsd.2 (Finset.mem_sdiff.mp hm).1⟩
              · exact (Finset.mem_sdiff.mp hm).1
              · intro hm; exact hiF (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1, fun hX =>
                  hiX hX⟩)
            by_cases hhg : h = g
            · subst hhg
              have hle : leAssign (assignOfUnion (S₁ \ X) F) A := by
                refine leAssign_of_assignOfUnion_valid hval_old fun i hiF => hval.1 i ?_
                exact Finset.mem_sdiff.mpr ⟨hXS (Finset.mem_erase.mp (hFX hiF)).2,
                  fun hX' => (Finset.mem_sdiff.mp hX').2 hiF⟩
              exact h.eval_monotone hle hge
            · have hh_old : h ∈ Gstar \ G := by
                rw [Finset.mem_sdiff] at hh ⊢
                exact ⟨hh.1, fun hm => hh.2 (Finset.mem_erase.mpr ⟨hhg, hm⟩)⟩
              exact hkill h hh_old A hval_old
          exact ih (2 * G'.card + X'.card) hpot' X' U1' U2 U3 G' Gr1' Gr2 rfl hX'_sub hxX'
            (Finset.Subset.trans (Finset.erase_subset _ _) hGG) hU1' hU2 hU3 hXeq' hGr1' hGr2
            hGrd' hGru' hc1' hc2 hc3 hkill'
        · push Not at hr1
          by_cases hr2 : ∃ g ∈ G, Bw < g.varWeight xStar
          · rcases hr2 with ⟨g, hgG, hgw⟩
            let F := (g.supportFinset ∩ X).erase xStar
            let X' := X \ F
            let U2' := U2 ∪ F
            let G' := G.erase g
            let Gr2' := insert g Gr2
            have hgGs : g ∈ Gstar := hGG hgG
            have hg_not_Gr12 : g ∉ Gr1 ∪ Gr2 := by rw [hGru, Finset.mem_sdiff]; exact fun h => h.2 hgG
            have hg_not_Gr1 : g ∉ Gr1 := fun h => hg_not_Gr12 (Finset.mem_union_left _ h)
            have hg_not_Gr2 : g ∉ Gr2 := fun h => hg_not_Gr12 (Finset.mem_union_right _ h)
            have hxX' : xStar ∈ X' :=
              Finset.mem_sdiff.mpr ⟨hxX, Finset.notMem_erase _ _⟩
            have hpot' : 2 * G'.card + X'.card < pot := by
              have hg_c := Finset.card_erase_add_one hgG
              have hx_c : (X \ F).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
              dsimp only [G', X']
              omega
            have hX'_sub : X' ⊆ S₁ := Finset.Subset.trans Finset.sdiff_subset hXS
            have hU2' : U2' ⊆ S₁.erase xStar := Finset.union_subset hU2 fun i hi =>
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
                hXS (Finset.mem_inter.mp (Finset.mem_erase.mp hi).2).2⟩
            have hXeq' : X' = S₁ \ (U1 ∪ U2' ∪ U3) := by
              dsimp only [X', U2']
              rw [hXeq]; ext i; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
            have hGr2' : Gr2' ⊆ Gstar := Finset.insert_subset_iff.mpr ⟨hgGs, hGr2⟩
            have hGrd' : Disjoint Gr1 Gr2' := Finset.disjoint_insert_right.mpr ⟨hg_not_Gr1, hGrd⟩
            have hGru' : Gr1 ∪ Gr2' = Gstar \ G' := by
              ext h; simp only [Gr2', G', Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
              have hu := Finset.ext_iff.mp hGru h
              simp only [Finset.mem_union, Finset.mem_sdiff] at hu
              constructor
              · rintro (h1 | (rfl | h2))
                · rcases hu.mp (Or.inl h1) with ⟨hs, hnG⟩; exact ⟨hs, fun h => hnG h.2⟩
                · exact ⟨hgGs, fun h => h.1 rfl⟩
                · rcases hu.mp (Or.inr h2) with ⟨hs, hnG⟩; exact ⟨hs, fun h => hnG h.2⟩
              · rintro ⟨hs, hnG⟩
                by_cases hhg : h = g
                · exact Or.inr (Or.inl hhg)
                · have hnot : h ∉ G := fun hm => hnG ⟨hhg, hm⟩
                  rcases hu.mpr ⟨hs, hnot⟩ with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr h2)
            have hF_le : F.card ≤ k := by
              have hcb : g ∈ C.bottom := List.mem_toFinset.mp (hGsub (Finset.filter_subset _ _ hgGs))
              exact le_trans (Finset.card_le_card (Finset.Subset.trans (Finset.erase_subset _ _)
                Finset.inter_subset_left)) (le_trans g.supportFinset_card_le_totalWeight (C.bottom_fanIn g hcb))
            have hc2' : (Bw + 1) * U2'.card ≤ k * (∑ h ∈ Gr2', h.varWeight xStar) := by
              rw [Finset.sum_insert hg_not_Gr2, Nat.mul_add]
              have hc_u : U2'.card ≤ U2.card + F.card := Finset.card_union_le _ _
              have hmul1 : (Bw + 1) * U2'.card ≤ (Bw + 1) * U2.card + (Bw + 1) * F.card := by
                nlinarith only [hc_u]
              have hmul2 : (Bw + 1) * F.card ≤ k * g.varWeight xStar := by nlinarith only [hF_le, hgw]
              omega
            have hkill' : ∀ h ∈ Gstar \ G', ∀ A : Assign n, IsValidOn X' (S₁ \ X') A → h.eval A = true := by
              intro h hh A hval
              have hval_old : IsValidOn X (S₁ \ X) A := by
                refine ⟨fun i hi => hval.1 i ?_, fun i hiX hiF => hval.2 i (fun hm => hiX ?_) ?_⟩
                · have hsd := Finset.mem_sdiff.mp hi
                  exact Finset.mem_sdiff.mpr ⟨hsd.1, fun hm => hsd.2 (Finset.mem_sdiff.mp hm).1⟩
                · exact (Finset.mem_sdiff.mp hm).1
                · intro hm; exact hiF (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1, fun hX => hiX hX⟩)
              by_cases hhg : h = g
              · subst hhg
                have hg_G1 : h ∈ G₁ := (Finset.filter_subset _ _) hgGs
                have hst1 := hstage1 h hg_G1 {xStar} (Finset.singleton_subset_iff.mpr hxStar)
                  (by simp only [Finset.card_singleton, one_mul]; omega)
                let Bs := (S₁ \ {xStar}) ∩ h.supportFinset
                have hcon : h.eval (fun i => decide (i ∈ S₁ \ {xStar})) =
                    h.eval (fun i => decide (i ∈ Bs)) := by
                  refine h.eval_congr_support fun i hi => ?_
                  simp only [Bs, Finset.mem_inter, hi, and_true]
                have hle : leAssign (fun i => decide (i ∈ Bs)) A := by
                  intro i hi
                  simp only [Bs, decide_eq_true_eq, Finset.mem_inter, Finset.mem_sdiff,
                    Finset.mem_singleton] at hi
                  by_cases hiX : i ∈ X
                  · have hiF : i ∈ F := Finset.mem_erase.mpr ⟨hi.1.2, Finset.mem_inter.mpr ⟨hi.2, hiX⟩⟩
                    exact hval.1 i (Finset.mem_sdiff.mpr ⟨hi.1.1, fun hm => (Finset.mem_sdiff.mp hm).2 hiF⟩)
                  · exact hval_old.1 i (Finset.mem_sdiff.mpr ⟨hi.1.1, hiX⟩)
                rw [hcon] at hst1
                exact h.eval_monotone hle hst1
              · have hh_old : h ∈ Gstar \ G := by
                  rw [Finset.mem_sdiff] at hh ⊢
                  exact ⟨hh.1, fun hm => hh.2 (Finset.mem_erase.mpr ⟨hhg, hm⟩)⟩
                exact hkill h hh_old A hval_old
            exact ih (2 * G'.card + X'.card) hpot' X' U1 U2' U3 G' Gr1 Gr2' rfl hX'_sub hxX'
              (Finset.Subset.trans (Finset.erase_subset _ _) hGG) hU1 hU2' hU3 hXeq' hGr1 hGr2'
              hGrd' hGru' hc1 hc2' hc3 hkill'
          · push Not at hr2
            by_cases hr3 : ∃ v ∈ X.erase xStar, Bw < ∑ g ∈ G, g.varWeight v
            · rcases hr3 with ⟨v, hvX, hvw⟩
              let X' := X.erase v
              let U3' := insert v U3
              have hv_S1 : v ∈ S₁ := hXS (Finset.mem_erase.mp hvX).2
              have hv_ne : v ≠ xStar := (Finset.mem_erase.mp hvX).1
              have hv_not_U3 : v ∉ U3 := fun hm => by
                have hv_mem := (Finset.mem_erase.mp hvX).2
                rw [hXeq] at hv_mem
                exact (Finset.mem_sdiff.mp hv_mem).2 (Finset.mem_union_right _ hm)
              have hxX' : xStar ∈ X' := Finset.mem_erase.mpr ⟨Ne.symm hv_ne, hxX⟩
              have hpot' : 2 * G.card + X'.card < pot := by
                have hx_c := Finset.card_erase_add_one (Finset.mem_erase.mp hvX).2
                dsimp only [X']
                omega
              have hX'_sub : X' ⊆ S₁ := Finset.Subset.trans (Finset.erase_subset _ _) hXS
              have hU3' : U3' ⊆ S₁.erase xStar :=
                Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne, hv_S1⟩, hU3⟩
              have hXeq' : X' = S₁ \ (U1 ∪ U2 ∪ U3') := by
                dsimp only [X', U3']
                rw [hXeq]; ext i
                simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
                tauto
              have hvw_star : Bw + 1 ≤ ∑ g ∈ Gstar, g.varWeight v := by
                have hle_sum : ∑ g ∈ G, g.varWeight v ≤ ∑ g ∈ Gstar, g.varWeight v :=
                  Finset.sum_le_sum_of_subset hGG
                omega
              have hc3' : (Bw + 1) * U3'.card ≤ ∑ u ∈ U3', (∑ g ∈ Gstar, g.varWeight u) := by
                rw [Finset.card_insert_of_notMem hv_not_U3, Finset.sum_insert hv_not_U3, Nat.mul_add,
                  Nat.mul_one]
                have hadd := Nat.add_le_add hc3 hvw_star
                omega
              have hkill' : ∀ h ∈ Gstar \ G, ∀ A : Assign n, IsValidOn X' (S₁ \ X') A → h.eval A = true := by
                intro h hh A hval
                have hval_old : IsValidOn X (S₁ \ X) A := by
                  refine ⟨fun i hi => hval.1 i ?_, fun i hiX hiF => hval.2 i (fun hm => hiX ?_) ?_⟩
                  · have hsd := Finset.mem_sdiff.mp hi
                    exact Finset.mem_sdiff.mpr ⟨hsd.1, fun hm => hsd.2 (Finset.mem_erase.mp hm).2⟩
                  · exact (Finset.mem_erase.mp hm).2
                  · intro hm; exact hiF (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1, fun hX => hiX hX⟩)
                exact hkill h hh A hval_old
              exact ih (2 * G.card + X'.card) hpot' X' U1 U2 U3' G Gr1 Gr2 rfl hX'_sub hxX' hGG
                hU1 hU2 hU3' hXeq' hGr1 hGr2 hGrd hGru hc1 hc2 hc3' hkill'
            · push Not at hr3
              have hU_card_bound : 100 * (S₁ \ X).card ≤ 3 * n := by
                have hX_sdiff : S₁ \ X = U1 ∪ U2 ∪ U3 := by
                  rw [hXeq]
                  exact Finset.sdiff_sdiff_eq_self (Finset.union_subset (Finset.union_subset
                    (Finset.Subset.trans hU1 (Finset.erase_subset _ _))
                    (Finset.Subset.trans hU2 (Finset.erase_subset _ _)))
                    (Finset.Subset.trans hU3 (Finset.erase_subset _ _)))
                have hU_sum : (S₁ \ X).card ≤ U1.card + U2.card + U3.card := by
                  rw [hX_sdiff]
                  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
                let Sw : Nat := ∑ g ∈ Gstar, g.varWeight xStar
                have hSw_bound : 119 * n * Sw ≤ 120 * k ^ 2 := by
                  have hm : S₁.card * Sw ≤ k ^ 2 := le_trans (Nat.mul_le_mul_left _ hS1_sum_w) hxmin
                  nlinarith only [h119, hm]
                have hGs_bound : 119 * n * Gstar.card ≤ 120 * k ^ 2 := by
                  have h1 : Gstar.card ≤ Sw := hGs_card_le_sum
                  nlinarith only [hSw_bound, h1]
                have hBw_lt : 125 * k ^ 3 < (Bw + 1) * n ^ 2 := by
                  have hd : Bw * n ^ 2 + (125 * k ^ 3) % n ^ 2 = 125 * k ^ 3 := by
                    dsimp only [Bw]; rw [Nat.div_add_mod']
                  have hm : (125 * k ^ 3) % n ^ 2 < n ^ 2 := Nat.mod_lt _ (by positivity)
                  nlinarith only [hd, hm]
                have hU1_b : 14875 * U1.card ≤ 120 * n := by
                  have hk2_pos : 0 < 125 * k ^ 2 := by positivity
                  have hc1_w : 125 * k ^ 2 * U1.card ≤ Gr1.card * n ^ 2 := by
                    have hd := Nat.div_mul_le_self (n ^ 2 - 1) (125 * k ^ 2)
                    have hmul : 125 * k ^ 2 * U1.card ≤
                        Gr1.card * (125 * k ^ 2 * ((n ^ 2 - 1) / (125 * k ^ 2))) := by
                      calc 125 * k ^ 2 * U1.card
                          ≤ 125 * k ^ 2 * (Gr1.card * ((n ^ 2 - 1) / (125 * k ^ 2))) :=
                              Nat.mul_le_mul_left _ hc1
                        _ = Gr1.card * (125 * k ^ 2 * ((n ^ 2 - 1) / (125 * k ^ 2))) := by ring
                    have hn2_ge1 : 1 ≤ n ^ 2 := by nlinarith only [hn]
                    have hd2 : 125 * k ^ 2 * ((n ^ 2 - 1) / (125 * k ^ 2)) ≤ n ^ 2 := by
                      rw [Nat.mul_comm] at hd; omega
                    exact le_trans hmul (Nat.mul_le_mul_left _ hd2)
                  have hGr1_le : Gr1.card ≤ Gstar.card := Finset.card_le_card hGr1
                  have hmul1 : 119 * n * (125 * k ^ 2 * U1.card) ≤ 119 * n * (Gstar.card * n ^ 2) :=
                    Nat.mul_le_mul_left _ (le_trans hc1_w (Nat.mul_le_mul_right _ hGr1_le))
                  have hmul2 : 14875 * (n * k ^ 2) * U1.card ≤ 120 * (n * k ^ 2) * n := by
                    nlinarith only [hmul1, hGs_bound]
                  have hnk2_pos : 0 < n * k ^ 2 := by positivity
                  exact Nat.le_of_mul_le_mul_left (by nlinarith only [hmul2]) hnk2_pos
                have hU2_b : 14875 * U2.card ≤ 120 * n := by
                  have hGr2_sw : (∑ g ∈ Gr2, g.varWeight xStar) ≤ Sw :=
                    Finset.sum_le_sum_of_subset hGr2
                  have h1 : 119 * n * ((Bw + 1) * U2.card) ≤ 119 * n * (k * Sw) :=
                    Nat.mul_le_mul_left _ (le_trans hc2 (Nat.mul_le_mul_left _ hGr2_sw))
                  have h2 : 119 * n * (Bw + 1) * U2.card ≤ 120 * k ^ 3 := by
                    have h3 : 119 * n * (k * Sw) = k * (119 * n * Sw) := by ring
                    rw [h3] at h1
                    have h4 : k * (119 * n * Sw) ≤ k * (120 * k ^ 2) := Nat.mul_le_mul_left _ hSw_bound
                    have h5 : k * (120 * k ^ 2) = 120 * k ^ 3 := by ring
                    nlinarith only [h1, h4, h5]
                  have h3 : 14875 * n * (Bw + 1) * U2.card ≤ 120 * (125 * k ^ 3) := by
                    nlinarith only [h2]
                  have h4 : 14875 * n * (Bw + 1) * U2.card ≤ 120 * ((Bw + 1) * n ^ 2) :=
                    le_trans h3 (Nat.mul_le_mul_left 120 hBw_lt.le)
                  have hfac_pos : 0 < n * (Bw + 1) := by positivity
                  exact Nat.le_of_mul_le_mul_left (by nlinarith only [h4]) hfac_pos
                have hU3_b : 14875 * U3.card ≤ 120 * n := by
                  have hU3_S1 : U3 ⊆ S₁ := Finset.Subset.trans hU3 (Finset.erase_subset _ _)
                  have hsum_le : ∑ v ∈ U3, (∑ g ∈ Gstar, g.varWeight v) ≤
                      ∑ v ∈ S₁, (∑ g ∈ Gstar, g.varWeight v) :=
                    Finset.sum_le_sum_of_subset hU3_S1
                  have h1 : (Bw + 1) * U3.card ≤ Gstar.card * k :=
                    le_trans hc3 (le_trans hsum_le htot_star_weight)
                  have h2 : 119 * n * (Bw + 1) * U3.card ≤ 120 * k ^ 3 := by
                    have h3 : 119 * n * ((Bw + 1) * U3.card) ≤ 119 * n * (Gstar.card * k) :=
                      Nat.mul_le_mul_left _ h1
                    have h4 : 119 * n * (Gstar.card * k) = k * (119 * n * Gstar.card) := by ring
                    rw [h4] at h3
                    have h5 : k * (119 * n * Gstar.card) ≤ k * (120 * k ^ 2) := Nat.mul_le_mul_left _ hGs_bound
                    nlinarith only [h3, h5]
                  have h3 : 14875 * n * (Bw + 1) * U3.card ≤ 120 * ((Bw + 1) * n ^ 2) := by
                    have h3a : 14875 * n * (Bw + 1) * U3.card ≤ 120 * (125 * k ^ 3) := by
                      nlinarith only [h2]
                    exact le_trans h3a (Nat.mul_le_mul_left 120 hBw_lt.le)
                  have hfac_pos : 0 < n * (Bw + 1) := by positivity
                  exact Nat.le_of_mul_le_mul_left (by nlinarith only [h3]) hfac_pos
                omega
              refine ⟨X, G, hXS, hxX, hGG, hU_card_bound, hkill, ?_, hr2, hr3⟩
              intro g hg F hFX hFsz
              exact Bool.eq_false_of_ne_true (hr1 g hg F hFX hFsz)
  exact hstep (2 * Gstar.card + S₁.card) S₁ ∅ ∅ ∅ Gstar ∅ ∅ rfl Finset.Subset.rfl hxStar
    Finset.Subset.rfl (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
    (by simp) (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    (by simp) (by simp) (by simp) (by simp)
    (fun g hg => by simp only [Finset.sdiff_self, Finset.notMem_empty] at hg)

/-- Constructive two-stage normalization theorem (`[KP17-E3]`): for `n ≥ 100`, `400 * k ≤ n`,
and any `C : MajDepth2 n k` computing `majN n` with bottom variable weight bound `W ≥ 1`,
constructs a `NormalizedFormula n k C` satisfying `n' ≥ 96 n / 100`, `c' ∈ [47/100, 25/48]`,
and both Stage-1 and Stage-2 invariance properties. -/
noncomputable def normalizeFormula {n k W : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k) (hk400 : 400 * k ≤ n)
    (hW1 : 1 ≤ W) (C : MajDepth2 n k) (hC : ∀ A : Assign n, C.eval A = majN n A)
    (hW : C.maxBottomWeight ≤ W) : NormalizedFormula n k C :=
  let S₁_G₁ := stage1_exists (by omega) hk C
  let S₁ : Finset (Fin n) := S₁_G₁.choose
  let G₁ : Finset (PosThrGate n) := S₁_G₁.choose_spec.choose
  have hS₁G₁ : G₁ ⊆ C.bottom.toFinset ∧
      (Finset.univ \ S₁).card ≤ (C.bottom.toFinset.card - G₁.card) * ((n - 1) / (120 * k)) ∧
      (∀ A : Assign n, (∀ i ∉ S₁, A i = false) → ∀ g ∈ C.bottom.toFinset \ G₁, g.eval A = false) ∧
      (∀ g ∈ G₁, ∀ F ⊆ S₁, F.card * (120 * k) < n →
        g.eval (fun i => decide (i ∈ S₁ \ F)) = true) :=
    S₁_G₁.choose_spec.choose_spec
  have h120 := stage1_card_bound (by omega) hk C hS₁G₁.1 hS₁G₁.2.1
  have hxmin_ex := choose_xStar_gate_bounds hn hk hk400 C h120.2 hS₁G₁.1
  let xStar : Fin n := hxmin_ex.choose
  have hxStar_S1 : xStar ∈ S₁ := hxmin_ex.choose_spec.1
  have hxmin : S₁.card * (∑ g ∈ G₁, g.varWeight xStar) ≤ k ^ 2 := hxmin_ex.choose_spec.2
  have hnk3 : n ^ 2 ≤ 125 * k ^ 3 := n_sq_le_125_k_cube hn hk hk400 C hC
  have hst2_ex := stage2_exists hn hk hk400 hnk3 C h120.2 hS₁G₁.1 hS₁G₁.2.2.2 hxStar_S1 hxmin
  let X' : Finset (Fin n) := hst2_ex.choose
  let Gcurr : Finset (PosThrGate n) := hst2_ex.choose_spec.choose
  have hst2 := hst2_ex.choose_spec.choose_spec
  let fixedOne : Finset (Fin n) := S₁ \ X'
  let fixedZero : Finset (Fin n) := Finset.univ \ S₁
  have hX'_sub : X' ⊆ S₁ := hst2.1
  have hxStar_X' : xStar ∈ X' := hst2.2.1
  have hGc_sub : Gcurr ⊆ G₁.filter (fun g => 0 < g.varWeight xStar) := hst2.2.2.1
  have hf1_le : 100 * fixedOne.card ≤ 3 * n := hst2.2.2.2.1
  have hdisj_XF1 : Disjoint X' fixedOne :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
  have hdisj_XF0 : Disjoint X' fixedZero :=
    Finset.disjoint_left.mpr fun i hiX hi0 => (Finset.mem_sdiff.mp hi0).2 (hX'_sub hiX)
  have hdisj_F10 : Disjoint fixedOne fixedZero :=
    Finset.disjoint_left.mpr fun i hi1 hi0 => (Finset.mem_sdiff.mp hi0).2 (Finset.mem_sdiff.mp hi1).1
  have hpart_univ : X' ∪ fixedOne ∪ fixedZero = Finset.univ := by
    have hu1 : X' ∪ fixedOne = S₁ := Finset.union_sdiff_of_subset hX'_sub
    rw [hu1]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hf0_le : fixedZero.card ≤ n / 120 := h120.1
  have hn'_ge : 96 * n ≤ 100 * X'.card := by
    have hs_sum : fixedZero.card + S₁.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
      simpa [fixedZero, Finset.card_fin] using this
    have hx_sum : fixedOne.card + X'.card = S₁.card := Finset.card_sdiff_add_card_eq_card hX'_sub
    omega
  let t' : Nat := (n + 1) / 2 - fixedOne.card
  have hf1_half : fixedOne.card < (n + 1) / 2 := by omega
  have ht'_ge1 : 1 ≤ t' := by omega
  have hx'_sum_all : X'.card + fixedOne.card + fixedZero.card = n := by
    have hx_sum : fixedOne.card + X'.card = S₁.card := Finset.card_sdiff_add_card_eq_card hX'_sub
    have hs_sum : fixedZero.card + S₁.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
      simpa [fixedZero, Finset.card_fin] using this
    omega
  have ht'_lo : 47 * X'.card ≤ 100 * t' := by
    dsimp only [t']
    omega
  have ht'_hi : 48 * t' ≤ 25 * X'.card := by
    dsimp only [t']
    omega
  let W_eff : Nat := min W (125 * k ^ 3 / n ^ 2)
  have hBw_ge1 : 1 ≤ 125 * k ^ 3 / n ^ 2 := Nat.div_pos hnk3 (by positivity)
  have hWeff_ge1 : 1 ≤ W_eff := le_min hW1 hBw_ge1
  have hGstar_sub : G₁.filter (fun g => 0 < g.varWeight xStar) ⊆ G₁ := Finset.filter_subset _ _
  have hGcard_le : 119 * n * Gcurr.card ≤ 120 * k ^ 2 := by
    have hc1 : Gcurr.card ≤ (G₁.filter fun g => 0 < g.varWeight xStar).card :=
      Finset.card_le_card hGc_sub
    have hc2 : (G₁.filter fun g => 0 < g.varWeight xStar).card ≤ ∑ g ∈ G₁, g.varWeight xStar := by
      calc (G₁.filter fun g => 0 < g.varWeight xStar).card
          = ∑ _g ∈ G₁.filter (fun g => 0 < g.varWeight xStar), 1 := by simp
        _ ≤ ∑ g ∈ G₁.filter (fun g => 0 < g.varWeight xStar), g.varWeight xStar :=
              Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2
        _ ≤ ∑ g ∈ G₁, g.varWeight xStar := Finset.sum_le_sum_of_subset hGstar_sub
    have hm : S₁.card * Gcurr.card ≤ k ^ 2 := le_trans (Nat.mul_le_mul_left _ (le_trans hc1 hc2)) hxmin
    nlinarith only [h120.2, hm]
  { X' := X'
    fixedOne := fixedOne
    fixedZero := fixedZero
    xStar := xStar
    Gcurr := Gcurr
    G1 := G₁
    Gstar := G₁.filter fun g => 0 < g.varWeight xStar
    W_eff := W_eff
    t' := t'
    hxStar_mem := hxStar_X'
    hdisj_XF1 := hdisj_XF1
    hdisj_XF0 := hdisj_XF0
    hdisj_F10 := hdisj_F10
    hpart_univ := hpart_univ
    hf0_le := h120.1
    hf1_le := hf1_le
    hn'_ge := hn'_ge
    ht'_eq := rfl
    ht'_ge1 := ht'_ge1
    ht'_lo := ht'_lo
    ht'_hi := ht'_hi
    hWeff_ge1 := hWeff_ge1
    hWeff_le_bound := min_le_right _ _
    hG_sub := ⟨hGc_sub, hGstar_sub, hS₁G₁.1⟩
    hG_card_le := hGcard_le
    hG_stage1 := fun g hg => by
      have hu : X' ∪ fixedOne = S₁ := Finset.union_sdiff_of_subset hX'_sub
      rw [hu]
      simpa only [Finset.sdiff_singleton_eq_erase] using hS₁G₁.2.2.2 g (hGstar_sub (hGc_sub hg))
        {xStar} (Finset.singleton_subset_iff.mpr hxStar_S1)
        (by simp only [Finset.card_singleton, one_mul]; omega)
    hG_rule1 := hst2.2.2.2.2.2.1
    hG_rule2 := fun g hg => le_min
      ((C.maxBottomWeight_le_iff W).mp hW g (List.mem_toFinset.mp (hS₁G₁.1 (hGstar_sub (hGc_sub hg)))) xStar)
      (hst2.2.2.2.2.2.2.1 g hg)
    hG_rule3 := hst2.2.2.2.2.2.2.2
    hG_var_le_Weff := fun g hg v hv => by
      have hg_cb : g ∈ C.bottom := List.mem_toFinset.mp (hS₁G₁.1 (hGstar_sub (hGc_sub hg)))
      have h1 : g.varWeight v ≤ W := (C.maxBottomWeight_le_iff W).mp hW g hg_cb v
      have h2 : g.varWeight v ≤ 125 * k ^ 3 / n ^ 2 := by
        by_cases hvx : v = xStar
        · subst hvx; exact hst2.2.2.2.2.2.2.1 g hg
        · have hv_er : v ∈ X'.erase xStar := Finset.mem_erase.mpr ⟨hvx, hv⟩
          have hs := hst2.2.2.2.2.2.2.2 v hv_er
          exact le_trans (Finset.single_le_sum (f := fun h : PosThrGate n => h.varWeight v)
            (fun _ _ => Nat.zero_le _) hg) hs
      exact le_min h1 h2
    hOutside_stable := fun A hval hAx g hg_cb hg_not => by
      have hg_mem : g ∈ C.bottom.toFinset := List.mem_toFinset.mpr hg_cb
      by_cases hg1 : g ∈ G₁
      · by_cases hgs : g ∈ G₁.filter fun g => 0 < g.varWeight xStar
        · have hflip_val : IsValidOn X' fixedOne (flipCoord A xStar) :=
            isValidOn_flipCoord_of_mem hval hxStar_X' hdisj_XF1
          have ht1 := hst2.2.2.2.2.1 g (Finset.mem_sdiff.mpr ⟨hgs, hg_not⟩) A hval
          have ht2 := hst2.2.2.2.2.1 g (Finset.mem_sdiff.mpr ⟨hgs, hg_not⟩) (flipCoord A xStar) hflip_val
          rw [ht1, ht2]
        · have hw0 : g.varWeight xStar = 0 := by
            simp only [Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hgs
            exact hgs hg1
          refine g.eval_congr_support fun i hi => ?_
          have hne : i ≠ xStar := fun h => by
            subst h; have hp : 0 < g.varWeight xStar := (Finset.mem_filter.mp hi).2; omega
          rw [flipCoord_ne A hne]
      · have hA_out : ∀ i ∉ S₁, A i = false := fun i hi =>
          hval.2 i (fun hm => hi (hX'_sub hm)) (fun hm => hi (Finset.mem_sdiff.mp hm).1)
        have hF_out : ∀ i ∉ S₁, flipCoord A xStar i = false := fun i hi => by
          have hne : i ≠ xStar := fun h => hi (h ▸ hxStar_S1)
          rw [flipCoord_ne A hne]; exact hA_out i hi
        rw [hS₁G₁.2.2.1 A hA_out g (Finset.mem_sdiff.mpr ⟨hg_mem, hg1⟩),
            hS₁G₁.2.2.1 (flipCoord A xStar) hF_out g (Finset.mem_sdiff.mpr ⟨hg_mem, hg1⟩)] }

/-- Zero pool size lower bound `[KP17-E3]`: on `X'`, `n' - t' ≥ (23 / 48) * n' > (45 / 100) * n'`. -/
theorem normalized_zero_pool_ge {n k : Nat} {C : MajDepth2 n k} (nd : NormalizedFormula n k C) :
    48 * (nd.X'.card - nd.t') ≥ 23 * nd.X'.card ∧ 100 * (nd.X'.card - nd.t') > 45 * nd.X'.card := by
  have h1 := nd.ht'_hi
  have hx1 : 1 ≤ nd.X'.card := Finset.card_pos.mpr ⟨nd.xStar, nd.hxStar_mem⟩
  omega

/-- Key normalized gate-window lemma: any balanced valid assignment `A` with `A x* = false` and
`weightOn X' A = t' - 1` must put at least one `g ∈ Gcurr` inside `[-W_eff, -1]`. -/
theorem exists_gate_in_window_of_balanced {n k : Nat} {C : MajDepth2 n k}
    (nd : NormalizedFormula n k C) (hC : ∀ A : Assign n, C.eval A = majN n A)
    {A : Assign n} (hval : IsValidOn nd.X' nd.fixedOne A) (hAx : A nd.xStar = false)
    (hwX : weightOn nd.X' A = nd.t' - 1) :
    ∃ g ∈ nd.Gcurr, -(nd.W_eff : Int) ≤ g.diff A ∧ g.diff A < 0 := by
  have hwA : hammingWeight A = (n + 1) / 2 - 1 := by
    rw [hammingWeight_of_isValidOn nd.hdisj_XF1 hval, hwX]
    have := nd.ht'_eq
    have := nd.ht'_ge1
    omega
  have hwF : hammingWeight (flipCoord A nd.xStar) = (n + 1) / 2 := by
    rw [hammingWeight_flipCoord, hAx, hwA]
    have : 1 ≤ (n + 1) / 2 := by
      have := nd.ht'_eq; have := nd.ht'_ge1; omega
    simp; omega
  have hmaj0 : majN n A = false := by
    rw [majN, decide_eq_false_iff_not, not_le, hwA]
    have : 1 ≤ (n + 1) / 2 := by
      have := nd.ht'_eq; have := nd.ht'_ge1; omega
    omega
  have hmaj1 : majN n (flipCoord A nd.xStar) = true := by
    rw [majN_eq_true_iff, hwF]
  have hne : C.eval A ≠ C.eval (flipCoord A nd.xStar) := by
    rw [hC A, hC (flipCoord A nd.xStar), hmaj0, hmaj1]; decide
  by_contra hnone
  push Not at hnone
  have hbot_eq : ∀ j : Fin C.bottom.length,
      C.bottom[j].eval (flipCoord A nd.xStar) = C.bottom[j].eval A := by
    intro j
    let g := C.bottom[j]
    by_cases hg : g ∈ nd.Gcurr
    · have hnd := hnone g hg
      by_cases hneg : g.diff A < 0
      · have hlt : g.diff A < -(nd.W_eff : Int) := by
          by_contra hge; exact absurd hneg (not_lt.mpr (hnd (by omega)))
        have hfw : g.diff (flipCoord A nd.xStar) = g.diff A + (g.varWeight nd.xStar : Int) := by
          rw [g.diff_flipCoord, hAx]; simp
        have hwr := nd.hG_rule2 g hg
        have hf1 : g.diff (flipCoord A nd.xStar) < 0 := by omega
        have he0 : g.eval A = false :=
          Bool.eq_false_iff.mpr fun h => absurd (g.zero_le_diff_iff A |>.mpr h) (not_le.mpr hneg)
        have he1 : g.eval (flipCoord A nd.xStar) = false :=
          Bool.eq_false_iff.mpr fun h => absurd (g.zero_le_diff_iff _ |>.mpr h) (not_le.mpr hf1)
        rw [he0, he1]
      · have hge0 : 0 ≤ g.diff A := by omega
        have he0 : g.eval A = true := (g.zero_le_diff_iff A).mp hge0
        have hle : leAssign A (flipCoord A nd.xStar) := fun i hi => by
          by_cases hix : i = nd.xStar
          · subst hix; rw [hAx] at hi; cases hi
          · rw [flipCoord_ne A hix]; exact hi
        rw [he0, g.eval_monotone hle he0]
    · exact nd.hOutside_stable A hval hAx g (List.getElem_mem j.isLt) hg
  have hCeq : C.eval (flipCoord A nd.xStar) = C.eval A := by
    unfold MajDepth2.eval
    congr 1; funext j; exact hbot_eq j
  exact hne hCeq.symm

/-- Every surviving gate `g ∈ Gcurr` has support of size at least `n^2 / (125 * k^2)` inside
`X' \ {x*}`. -/
theorem support_inter_Xno_card_ge {n k : Nat} {C : MajDepth2 n k}
    (nd : NormalizedFormula n k C) {g : PosThrGate n} (hg : g ∈ nd.Gcurr) :
    n ^ 2 ≤ (g.supportFinset ∩ nd.X'.erase nd.xStar).card * (125 * k ^ 2) := by
  let S_g := g.supportFinset ∩ nd.X'.erase nd.xStar
  change n ^ 2 ≤ S_g.card * (125 * k ^ 2)
  by_contra hlt
  have hlt' : S_g.card * (125 * k ^ 2) < n ^ 2 := by omega
  have hr1 := nd.hG_rule1 g hg S_g Finset.inter_subset_right hlt'
  have hst1 := nd.hG_stage1 g hg
  have hcon : g.eval (fun i => decide (i ∈ (nd.X' ∪ nd.fixedOne).erase nd.xStar)) =
      g.eval (assignOfUnion nd.fixedOne S_g) := by
    refine g.eval_congr_support fun i hi => ?_
    simp only [assignOfUnion, S_g, Finset.mem_union, Finset.mem_inter, Finset.mem_erase, hi,
      true_and]
    have hiff : i ≠ nd.xStar ∧ (i ∈ nd.X' ∨ i ∈ nd.fixedOne) ↔
        i ∈ nd.fixedOne ∨ i ≠ nd.xStar ∧ i ∈ nd.X' := by
      constructor
      · rintro ⟨hne, hx | hf⟩
        · exact Or.inr ⟨hne, hx⟩
        · exact Or.inl hf
      · rintro (hf | ⟨hne, hx⟩)
        · have hne' : i ≠ nd.xStar := fun h =>
            Finset.disjoint_right.mp nd.hdisj_XF1 hf (h ▸ nd.hxStar_mem)
          exact ⟨hne', Or.inr hf⟩
        · exact ⟨hne, Or.inl hx⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Finset.mem_erase, Finset.mem_union]
    exact hiff
  rw [hcon, hr1] at hst1
  cases hst1

/-- Active `1`-variable count lower bound from Stage 2 Rule 1: if `-(d : Int) ≤ g.diff A` on a
valid assignment `A` with `A x* = false`, then `n^2 ≤ (activeOnes.card + d) * (125 * k^2)`. -/
theorem active_support_card_add_ge {n k : Nat} {C : MajDepth2 n k}
    (nd : NormalizedFormula n k C) (d : Nat) {g : PosThrGate n} (hg : g ∈ nd.Gcurr)
    {A : Assign n} (hval : IsValidOn nd.X' nd.fixedOne A) (hAx : A nd.xStar = false)
    (hdiff : -(d : Int) ≤ g.diff A) :
    n ^ 2 ≤ (((g.supportFinset ∩ nd.X'.erase nd.xStar).filter fun v => A v = true).card + d) *
      (125 * k ^ 2) := by
  let Xno := nd.X'.erase nd.xStar
  let S_g := g.supportFinset ∩ Xno
  let X_A := S_g.filter fun v => A v = true
  let Z_g := S_g.filter fun v => A v = false
  have hpart_S : X_A ∪ Z_g = S_g := by
    ext v; simp only [X_A, Z_g, Finset.mem_union, Finset.mem_filter]
    cases A v <;> tauto
  have hdisj_XZ : Disjoint X_A Z_g := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2; rw [h1] at h2; cases h2
  have hSg_rule1 : n ^ 2 ≤ S_g.card * (125 * k ^ 2) := support_inter_Xno_card_ge nd hg
  by_cases hzd : Z_g.card ≤ d
  · have hc : S_g.card ≤ X_A.card + d := by
      rw [← hpart_S, Finset.card_union_of_disjoint hdisj_XZ]; omega
    exact le_trans hSg_rule1 (Nat.mul_le_mul_right _ hc)
  · have hd_lt : d ≤ Z_g.card := by omega
    obtain ⟨D, hDZ, hDc⟩ := Finset.exists_subset_card_eq hd_lt
    let F := X_A ∪ D
    have hF_sub : F ⊆ Xno := Finset.union_subset
      (Finset.Subset.trans (Finset.filter_subset _ _) Finset.inter_subset_right)
      (Finset.Subset.trans hDZ (Finset.Subset.trans (Finset.filter_subset _ _)
        Finset.inter_subset_right))
    let A' := assignOfUnion nd.fixedOne F
    have hew_ge : g.evalWeight A + d ≤ g.evalWeight A' := by
      let TA := g.supportFinset.filter fun i => A i = true
      let TA' := g.supportFinset.filter fun i => A' i = true
      have hsum_supp : ∀ (B : Assign n),
          g.evalWeight B = ∑ i ∈ g.supportFinset.filter (fun i => B i = true), g.varWeight i := by
        intro B
        rw [g.evalWeight_eq_sum, Finset.sum_filter]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
        by_cases hB : B i = true
        · simp only [Finset.mem_filter, hB, and_true, PosThrGate.supportFinset,
            Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
          simp [hB, hnot]
        · simp [hB]
      have hew_A : g.evalWeight A = ∑ i ∈ TA, g.varWeight i := hsum_supp A
      have hew_A' : g.evalWeight A' = ∑ i ∈ TA', g.varWeight i := hsum_supp A'
      have hdisj_TD : Disjoint TA D := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hA1 := (Finset.mem_filter.mp h1).2
        have hAf := (Finset.mem_filter.mp (hDZ h2)).2
        rw [hA1] at hAf; cases hAf
      have hsub_TA : TA ∪ D ⊆ TA' := by
        intro i hi
        rw [Finset.mem_union] at hi
        rcases hi with h1 | h2
        · have h1f := Finset.mem_filter.mp h1
          refine Finset.mem_filter.mpr ⟨h1f.1, ?_⟩
          simp only [A', assignOfUnion, decide_eq_true_eq, Finset.mem_union]
          by_cases hfix : i ∈ nd.fixedOne
          · exact Or.inl hfix
          · by_cases hx : i ∈ nd.X'
            · have hne : i ≠ nd.xStar := fun h => by subst h; rw [hAx] at h1f; cases h1f.2
              exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_inter.mpr ⟨h1f.1, Finset.mem_erase.mpr ⟨hne, hx⟩⟩, h1f.2⟩))
            · have hf := hval.2 i hx hfix; rw [hf] at h1f; cases h1f.2
        · have hD := hDZ h2
          have hDs := (Finset.mem_inter.mp (Finset.mem_filter.mp hD).1).1
          refine Finset.mem_filter.mpr ⟨hDs, ?_⟩
          simp only [A', assignOfUnion, decide_eq_true_eq, Finset.mem_union, F]
          exact Or.inr (Or.inr h2)
      have hsum_D : d ≤ ∑ i ∈ D, g.varWeight i := by
        calc d
            = D.card := hDc.symm
          _ = ∑ _i ∈ D, 1 := by simp
          _ ≤ ∑ i ∈ D, g.varWeight i := Finset.sum_le_sum fun i hi =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp
                  (Finset.mem_filter.mp (hDZ hi)).1).1).2
      rw [hew_A, hew_A']
      calc (∑ i ∈ TA, g.varWeight i) + d
          ≤ (∑ i ∈ TA, g.varWeight i) + ∑ i ∈ D, g.varWeight i := Nat.add_le_add_left hsum_D _
        _ = ∑ i ∈ TA ∪ D, g.varWeight i := (Finset.sum_union hdisj_TD).symm
        _ ≤ ∑ i ∈ TA', g.varWeight i := Finset.sum_le_sum_of_subset hsub_TA
    have hge_true : g.eval A' = true := by
      unfold PosThrGate.eval; rw [decide_eq_true_eq]
      unfold PosThrGate.diff at hdiff
      omega
    change n ^ 2 ≤ (X_A.card + d) * (125 * k ^ 2)
    by_contra hlt
    have hlt' : (X_A.card + d) * (125 * k ^ 2) < n ^ 2 := by omega
    have hF_card : F.card * (125 * k ^ 2) < n ^ 2 := by
      have hc : F.card ≤ X_A.card + d := by
        rw [← hDc]; exact Finset.card_union_le X_A D
      nlinarith only [hc, hlt']
    have hr1 := nd.hG_rule1 g hg F hF_sub hF_card
    change g.eval A' = false at hr1
    rw [hr1] at hge_true
    cases hge_true

end Normalization

/-! ## Section 2: Adversarial Walk & Case 1 Hypergeometric Tail (`lemma5_hypergeom_tail_le`) -/

section WalkAndCase1

/-- Canonical choice of active bottom gate `g ∈ Glist` with `-d ≤ g.diff A < 0`. -/
def pickGate {n : Nat} (Glist : List (PosThrGate n)) (d : Nat) (A : Assign n) :
    Option (PosThrGate n) :=
  Glist.find? fun g => decide (-(d : Int) ≤ g.diff A ∧ g.diff A < 0)

private lemma pickGate_eq_some_iff {n : Nat} (Glist : List (PosThrGate n)) (d : Nat)
    (A : Assign n) {g : PosThrGate n} (h : pickGate Glist d A = some g) :
    g ∈ Glist ∧ -(d : Int) ≤ g.diff A ∧ g.diff A < 0 := by
  unfold pickGate at h
  induction Glist with
  | nil => simp at h
  | cons a rest ih =>
      simp only [List.find?_cons] at h
      split at h
      · injection h with h_eq
        subst h_eq
        rename_i hp
        rw [decide_eq_true_eq] at hp
        exact ⟨List.mem_cons_self, hp⟩
      · obtain ⟨hm, hd1, hd2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, hd1, hd2⟩

private lemma pickGate_eq_none_iff {n : Nat} (Glist : List (PosThrGate n)) (d : Nat)
    (A : Assign n) (h : pickGate Glist d A = none) :
    ∀ g ∈ Glist, g.diff A < -(d : Int) ∨ 0 ≤ g.diff A := by
  unfold pickGate at h
  induction Glist with
  | nil => intro g hg; cases hg
  | cons a rest ih =>
      simp only [List.find?_cons] at h
      split at h
      · cases h
      · rename_i hp
        rw [decide_eq_false_iff_not] at hp
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hmem
        · omega
        · exact ih h g hmem

/-- Active `1`-variables of gate `g` inside `Xno = X' \ {x*}`. -/
def activeOnes {n : Nat} (Xno : Finset (Fin n)) (g : PosThrGate n) (A : Assign n) :
    Finset (Fin n) :=
  (g.supportFinset ∩ Xno).filter fun v => A v = true

/-- Early termination trace of KP17's `walk(A, s, d)` reaching `A_end` in `t < s` bit-flips. -/
inductive WalkStopsBefore {n : Nat} (Glist : List (PosThrGate n)) (Xno : Finset (Fin n))
    (d : Nat) : Nat → Assign n → Assign n → Nat → Prop where
  | stop (s : Nat) (A : Assign n) :
      pickGate Glist d A = none → WalkStopsBefore Glist Xno d (s + 1) A A 0
  | step {s t : Nat} {A A_end : Assign n} {g : PosThrGate n} {y : Fin n} :
      pickGate Glist d A = some g →
      y ∈ activeOnes Xno g A →
      WalkStopsBefore Glist Xno d s (flipCoord A y) A_end t →
      WalkStopsBefore Glist Xno d (s + 1) A A_end (t + 1)

private lemma weightOn_flipCoord_sub_one {n : Nat} {Xno : Finset (Fin n)} {A : Assign n}
    {y : Fin n} (hyX : y ∈ Xno) (hyA : A y = true) :
    weightOn Xno (flipCoord A y) + 1 = weightOn Xno A := by
  unfold weightOn
  have hfilt : (Xno.filter fun v => flipCoord A y v = true) =
      (Xno.filter fun v => A v = true).erase y := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    by_cases hv : v = y
    · subst hv; simp [hyA]
    · simp [hv, flipCoord_ne A hv]
  rw [hfilt]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hyX, hyA⟩)

private lemma walkStopsBefore_invariants {n k : Nat} {C : MajDepth2 n k}
    (nd : NormalizedFormula n k C) {Glist : List (PosThrGate n)}
    (_hGlist : ∀ g, g ∈ Glist ↔ g ∈ nd.Gcurr) {d s : Nat} {A_start A_end : Assign n} {t : Nat}
    (hval : IsValidOn nd.X' nd.fixedOne A_start) (hAx : A_start nd.xStar = false)
    (hw : WalkStopsBefore Glist (nd.X'.erase nd.xStar) d s A_start A_end t) :
    t < s ∧ pickGate Glist d A_end = none ∧ IsValidOn nd.X' nd.fixedOne A_end ∧
      A_end nd.xStar = false ∧ leAssign A_end A_start ∧
      weightOn (nd.X'.erase nd.xStar) A_end + t = weightOn (nd.X'.erase nd.xStar) A_start := by
  induction hw with
  | stop s A hnone =>
      exact ⟨Nat.zero_lt_succ s, hnone, hval, hAx, fun _ h => h, Nat.add_zero _⟩
  | @step s t A A_end g y hsome hy _ ih =>
      have hyX : y ∈ nd.X'.erase nd.xStar :=
        (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).2
      have hy_X' : y ∈ nd.X' := (Finset.mem_erase.mp hyX).2
      have hy_ne : y ≠ nd.xStar := (Finset.mem_erase.mp hyX).1
      have hyA : A y = true := (Finset.mem_filter.mp hy).2
      have hval' : IsValidOn nd.X' nd.fixedOne (flipCoord A y) :=
        isValidOn_flipCoord_of_mem hval hy_X' nd.hdisj_XF1
      have hAx' : flipCoord A y nd.xStar = false := by
        rw [flipCoord_ne A (Ne.symm hy_ne), hAx]
      obtain ⟨hts, hnone, hval_e, hAx_e, hle, hw_eq⟩ := ih hval' hAx'
      have hle' : leAssign A_end A := fun i hi => by
        have h1 := hle i hi
        by_cases hiy : i = y
        · subst hiy; exact hyA
        · rwa [flipCoord_ne A hiy] at h1
      have hw_step := weightOn_flipCoord_sub_one hyX hyA
      refine ⟨Nat.succ_lt_succ hts, hnone, hval_e, hAx_e, hle', ?_⟩
      omega

/-- **Case 1 Hypergeometric Non-Termination (`[KP17-E3]`):** For `100 ≤ n`, `400 * k ≤ n`,
`s = 9 * n' / (40 * k)`, `d₀ = ⌈3 log n⌉ + 2`, `d = W_eff * d₀`, and any balanced valid starting
assignment `A_start` with `A_start x* = false` and `weightOn X' A_start = t' - 1`, the process
`walk(A_start, s, d)` never terminates in fewer than `s` steps. -/
theorem case1_no_early_stop {n k : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k) (hk400 : 400 * k ≤ n)
    {C : MajDepth2 n k} (nd : NormalizedFormula n k C) (hC : ∀ A : Assign n, C.eval A = majN n A)
    {A_start A_end : Assign n} {t : Nat}
    (hval : IsValidOn nd.X' nd.fixedOne A_start) (hAx : A_start nd.xStar = false)
    (hwX : weightOn nd.X' A_start = nd.t' - 1) :
    let d₀ : Nat := Nat.ceil (3 * Real.log (n : ℝ)) + 2
    let d : Nat := nd.W_eff * d₀
    let s : Nat := 9 * nd.X'.card / (40 * k)
    ¬ WalkStopsBefore nd.Gcurr.toList (nd.X'.erase nd.xStar) d s A_start A_end t := by
  intro d₀ d s hw
  have hGlist : ∀ g, g ∈ nd.Gcurr.toList ↔ g ∈ nd.Gcurr := fun _ => Finset.mem_toList
  obtain ⟨hts, hnone, hval_t, hAx_t, _, hw_eq⟩ := walkStopsBefore_invariants nd hGlist hval hAx hw
  let Xno := nd.X'.erase nd.xStar
  have hwt_start : weightOn Xno A_start = nd.t' - 1 := by
    rw [← hwX]
    unfold weightOn
    congr 1; ext i
    simp only [Finset.mem_filter, Xno, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨⟨_, hiX⟩, hA⟩; exact ⟨hiX, hA⟩
    · rintro ⟨hiX, hA⟩; refine ⟨⟨(fun h => by subst h; rw [hAx] at hA; cases hA), hiX⟩, hA⟩
  have hwt_end : weightOn Xno A_end + t = nd.t' - 1 := hwt_start ▸ hw_eq
  let Z := Xno.filter fun v => A_end v = false
  have hZ_sum : weightOn Xno A_end + Z.card = Xno.card := by
    unfold weightOn Z
    have hdisj : Disjoint (Xno.filter fun v => A_end v = true)
        (Xno.filter fun v => A_end v = false) := by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; rw [h1] at h2; cases h2
    have hu : (Xno.filter fun v => A_end v = true) ∪
        (Xno.filter fun v => A_end v = false) = Xno := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter]; cases A_end v <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hXno_card : Xno.card + 1 = nd.X'.card := Finset.card_erase_add_one nd.hxStar_mem
  have hZ_eq : Z.card = (nd.X'.card - nd.t') + t := by
    have := nd.ht'_ge1; have := nd.ht'_hi; omega
  have hZ_pool := (normalized_zero_pool_ge nd).1
  have hZ_ge : 23 * nd.X'.card ≤ 48 * Z.card := by omega
  have hZ_pos : 1 ≤ Z.card := by
    have : 96 * n ≤ 100 * nd.X'.card := nd.hn'_ge
    omega
  have htm : t ≤ Z.card := by omega
  let mZ := Z.card
  let eZ : Fin mZ ≃ ↥Z := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let embZ : Fin mZ ↪ Fin n := ⟨fun u => (eZ u).1, fun a b h => eZ.injective (Subtype.ext h)⟩
  have hT_bad : ∀ T : SubsetCard mZ t, ∃ g ∈ nd.Gcurr,
      d₀ ≤ (T.1 ∩ (Finset.univ.filter fun u : Fin mZ => embZ u ∈ g.supportFinset)).card := by
    intro T
    let Tset : Finset (Fin n) := T.1.map embZ
    have hTset_sub : Tset ⊆ Z := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨u, _, rfl⟩
      exact (eZ u).2
    have hTset_card : Tset.card = t := by
      dsimp only [Tset]; rw [Finset.card_map, T.2]
    let A_T : Assign n := fun i => if i ∈ Tset then true else A_end i
    have hval_T : IsValidOn nd.X' nd.fixedOne A_T := by
      refine ⟨fun i hi => ?_, fun i hiX hiF => ?_⟩
      · have hi_not_Z : i ∉ Z := fun hm =>
          Finset.disjoint_left.mp nd.hdisj_XF1 (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2 hi
        have hi_not_T : i ∉ Tset := fun hm => hi_not_Z (hTset_sub hm)
        simp [A_T, hi_not_T, hval_t.1 i hi]
      · have hi_not_T : i ∉ Tset := fun hm =>
          hiX (Finset.mem_erase.mp (Finset.mem_filter.mp (hTset_sub hm)).1).2
        simp [A_T, hi_not_T, hval_t.2 i hiX hiF]
    have hAx_T : A_T nd.xStar = false := by
      have hx_not_Z : nd.xStar ∉ Z := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
      have hx_not_T : nd.xStar ∉ Tset := fun hm => hx_not_Z (hTset_sub hm)
      simp [A_T, hx_not_T, hAx_t]
    have hwX_T : weightOn nd.X' A_T = nd.t' - 1 := by
      have hwXno_T : weightOn Xno A_T = weightOn Xno A_end + t := by
        unfold weightOn
        have hdisj_TA : Disjoint (Xno.filter fun v => A_end v = true) Tset := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 := (Finset.mem_filter.mp hv1).2
          have h2 := (Finset.mem_filter.mp (hTset_sub hv2)).2
          rw [h1] at h2; cases h2
        have hunion_TA : (Xno.filter fun v => A_T v = true) =
            (Xno.filter fun v => A_end v = true) ∪ Tset := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_union, A_T]
          constructor
          · rintro ⟨hvX, hvT⟩
            by_cases hv : v ∈ Tset
            · exact Or.inr hv
            · simp only [hv, ↓reduceIte] at hvT
              exact Or.inl ⟨hvX, hvT⟩
          · rintro (⟨hvX, hvA⟩ | hvT)
            · refine ⟨hvX, ?_⟩; split_ifs <;> [rfl; exact hvA]
            · refine ⟨(Finset.mem_filter.mp (hTset_sub hvT)).1, ?_⟩
              simp [hvT]
        rw [hunion_TA, Finset.card_union_of_disjoint hdisj_TA, hTset_card]
      have hsame : weightOn nd.X' A_T = weightOn Xno A_T := by
        unfold weightOn; congr 1; ext i
        simp only [Finset.mem_filter, Xno, Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨hiX, hA⟩
          exact ⟨⟨(fun h => by subst h; rw [hAx_T] at hA; cases hA), hiX⟩, hA⟩
        · rintro ⟨⟨_, hiX⟩, hA⟩; exact ⟨hiX, hA⟩
      rw [hsame, hwXno_T]; omega
    obtain ⟨g, hg, hdiff_lo, hdiff_lt⟩ :=
      exists_gate_in_window_of_balanced nd hC hval_T hAx_T hwX_T
    have hnone_g := pickGate_eq_none_iff nd.Gcurr.toList d A_end hnone g ((hGlist g).mpr hg)
    have hg_lt_d : g.diff A_end < -(d : Int) := by
      rcases hnone_g with hlt | hge0
      · exact hlt
      · exfalso
        have hle : leAssign A_end A_T := fun i hi => by
          simp only [A_T]; split_ifs <;> [rfl; exact hi]
        have hmono : g.evalWeight A_end ≤ g.evalWeight A_T := g.evalWeight_mono hle
        unfold PosThrGate.diff at hdiff_lt hge0
        omega
    have hdiff_gap : (d : Int) - (nd.W_eff : Int) + 1 ≤
        (g.evalWeight A_T : Int) - (g.evalWeight A_end : Int) := by
      unfold PosThrGate.diff at hdiff_lo hg_lt_d
      omega
    let S_g := g.supportFinset ∩ Tset
    have hew_gap : g.evalWeight A_T - g.evalWeight A_end ≤ S_g.card * nd.W_eff := by
      rw [g.evalWeight_eq_sum, g.evalWeight_eq_sum]
      have hdiff_sum : (∑ i : Fin n, if A_T i = true then g.varWeight i else 0) ≤
          (∑ i : Fin n, if A_end i = true then g.varWeight i else 0) +
            ∑ i ∈ S_g, g.varWeight i := by
        have hpt : ∀ i : Fin n,
            (if A_T i = true then g.varWeight i else 0) ≤
              (if A_end i = true then g.varWeight i else 0) +
                if i ∈ S_g then g.varWeight i else 0 := by
          intro i
          by_cases hiT : i ∈ Tset
          · by_cases his : i ∈ g.supportFinset
            · have hiSg : i ∈ S_g := Finset.mem_inter.mpr ⟨his, hiT⟩
              simp [A_T, hiT, hiSg]
            · have hw0 : g.varWeight i = 0 := by
                simp only [PosThrGate.supportFinset, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_lt, Nat.le_zero] at his
                exact his
              simp [hw0]
          · have hnotSg : i ∉ S_g := fun hm => hiT (Finset.mem_inter.mp hm).2
            simp [A_T, hiT, hnotSg]
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
        rw [Finset.sum_add_distrib] at hsum_le
        have hSg_sum : (∑ i : Fin n, if i ∈ S_g then g.varWeight i else 0) =
            ∑ i ∈ S_g, g.varWeight i := by
          rw [← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter]
        rw [hSg_sum] at hsum_le
        exact hsum_le
      have hSg_w : ∑ i ∈ S_g, g.varWeight i ≤ S_g.card * nd.W_eff := by
        calc ∑ i ∈ S_g, g.varWeight i
            ≤ ∑ _i ∈ S_g, nd.W_eff := Finset.sum_le_sum fun i hi =>
                nd.hG_var_le_Weff g hg i (Finset.mem_erase.mp
                  (Finset.mem_filter.mp (hTset_sub (Finset.mem_inter.mp hi).2)).1).2
          _ = S_g.card * nd.W_eff := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have hSg_ge_d0 : d₀ ≤ S_g.card := by
      have hmul : (d : Int) - (nd.W_eff : Int) + 1 ≤ (S_g.card : Int) * (nd.W_eff : Int) := by
        omega
      have hm_eq : nd.W_eff * d₀ = nd.W_eff * (d₀ - 1) + nd.W_eff := by
        have hm_d0 : d₀ = (d₀ - 1) + 1 := by dsimp only [d₀]; omega
        conv_lhs => rw [hm_d0, Nat.mul_add, Nat.mul_one]
      have hd_i : (d : Int) = ((nd.W_eff * (d₀ - 1) : Nat) : Int) + (nd.W_eff : Int) := by
        change ((nd.W_eff * d₀ : Nat) : Int) = _
        exact_mod_cast hm_eq
      have hd_nat : nd.W_eff * (d₀ - 1) + 1 ≤ S_g.card * nd.W_eff := by omega
      by_contra hlt
      have hle : S_g.card ≤ d₀ - 1 := by omega
      have hmul_le := Nat.mul_le_mul_right nd.W_eff hle
      rw [Nat.mul_comm (d₀ - 1) nd.W_eff] at hmul_le
      omega
    let S₀ : Finset (Fin mZ) := Finset.univ.filter fun u : Fin mZ => embZ u ∈ g.supportFinset
    have hSg_eq : (T.1 ∩ S₀).card = S_g.card := by
      refine Finset.card_bij (fun u _ => embZ u) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huT, huS⟩
        have hus := (Finset.mem_filter.mp huS).2
        exact Finset.mem_inter.mpr ⟨hus, Finset.mem_map.mpr ⟨u, huT, rfl⟩⟩
      · intro a _ b _ hab; exact embZ.injective hab
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxs, hxT⟩
        rcases Finset.mem_map.mp hxT with ⟨u, huT, rfl⟩
        exact ⟨u, Finset.mem_inter.mpr ⟨huT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩⟩, rfl⟩
    exact ⟨g, hg, hSg_eq ▸ hSg_ge_d0⟩
  have hG_nonempty : nd.Gcurr.Nonempty := by
    let T0 : SubsetCard mZ t :=
      let s0 := (Finset.univ : Finset (Fin mZ)).exists_subset_card_eq (by simpa using htm)
      ⟨s0.choose, s0.choose_spec.2⟩
    obtain ⟨g, hg, _⟩ := hT_bad T0
    exact ⟨g, hg⟩
  have hcov_card : Nat.choose mZ t ≤ ∑ g ∈ nd.Gcurr,
      (Finset.univ.filter fun T : SubsetCard mZ t =>
        d₀ ≤ (T.1 ∩ Finset.univ.filter (fun u : Fin mZ => embZ u ∈ g.supportFinset)).card).card := by
    rw [← card_subsetCard mZ t]
    have hsub : (Finset.univ : Finset (SubsetCard mZ t)) ⊆ nd.Gcurr.biUnion fun g =>
        Finset.univ.filter fun T : SubsetCard mZ t =>
          d₀ ≤ (T.1 ∩ Finset.univ.filter (fun u : Fin mZ => embZ u ∈ g.supportFinset)).card := by
      intro T _
      obtain ⟨g, hg, hdg⟩ := hT_bad T
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdg⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hprob_sum : (1 : ℝ) ≤ ∑ g ∈ nd.Gcurr,
      probEvent (subsetCardDist htm) (fun T =>
        d₀ ≤ (T.1 ∩ Finset.univ.filter (fun u : Fin mZ => embZ u ∈ g.supportFinset)).card) := by
    have hch_pos : (0 : ℝ) < (Nat.choose mZ t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htm)
    have hcov_r : (Nat.choose mZ t : ℝ) ≤ ∑ g ∈ nd.Gcurr,
        ((Finset.univ.filter fun T : SubsetCard mZ t =>
          d₀ ≤ (T.1 ∩ Finset.univ.filter (fun u : Fin mZ => embZ u ∈ g.supportFinset)).card).card : ℝ) := by
      exact_mod_cast hcov_card
    have hdiv := div_le_div_of_nonneg_right hcov_r hch_pos.le
    rw [div_self hch_pos.ne', Finset.sum_div] at hdiv
    refine le_trans hdiv (Finset.sum_le_sum fun g _ => ?_)
    unfold probEvent subsetCardDist unifProbDist
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_subsetCard, div_eq_mul_inv]
    dsimp only [mZ]; exact le_rfl
  have hterm_le : ∀ g ∈ nd.Gcurr,
      probEvent (subsetCardDist htm) (fun T =>
        d₀ ≤ (T.1 ∩ Finset.univ.filter (fun u : Fin mZ => embZ u ∈ g.supportFinset)).card) ≤
      1 / (2 * (n : ℝ)) := by
    intro g hg
    let S₀ := Finset.univ.filter fun u : Fin mZ => embZ u ∈ g.supportFinset
    have hlem5 := lemma5_hypergeom_tail_le (l := d₀) hZ_pos htm S₀
    have hS0_le : S₀.card ≤ k := by
      have hinj : S₀.card ≤ g.supportFinset.card := by
        refine Finset.card_le_card_of_injOn (fun u => embZ u)
          (fun u hu => (Finset.mem_filter.mp hu).2) (fun a _ b _ h => embZ.injective h)
      have hg_cb : g ∈ C.bottom :=
        List.mem_toFinset.mp (nd.hG_sub.2.2 (nd.hG_sub.2.1 (nd.hG_sub.1 hg)))
      exact le_trans hinj (le_trans g.supportFinset_card_le_totalWeight (C.bottom_fanIn g hg_cb))
    have hts_mul : t * S₀.card ≤ s * k := Nat.mul_le_mul hts.le hS0_le
    have hsk_le : 40 * (s * k) ≤ 9 * nd.X'.card := by
      have hdiv := Nat.div_mul_le_self (9 * nd.X'.card) (40 * k)
      dsimp only [s] at *; nlinarith only [hdiv]
    have hrat_le : (t : ℝ) * (S₀.card : ℝ) / (mZ : ℝ) ≤ 54 / 115 := by
      have hmZ_pos : (0 : ℝ) < (mZ : ℝ) := Nat.cast_pos.mpr hZ_pos
      rw [div_le_iff₀ hmZ_pos]
      have hnat : 115 * (t * S₀.card) ≤ 54 * mZ := by
        have h1 : 40 * (t * S₀.card) ≤ 9 * nd.X'.card := le_trans (Nat.mul_le_mul_left 40 hts_mul) hsk_le
        have h2 : 23 * nd.X'.card ≤ 48 * mZ := hZ_ge
        nlinarith only [h1, h2]
      have hnat_r : (115 : ℝ) * ((t : ℝ) * (S₀.card : ℝ)) ≤ 54 * (mZ : ℝ) := by exact_mod_cast hnat
      linarith only [hnat_r]
    have hpow_le : ((t : ℝ) * (S₀.card : ℝ) / (mZ : ℝ)) ^ d₀ ≤ (54 / 115 : ℝ) ^ d₀ :=
      pow_le_pow_left₀ (by positivity) hrat_le d₀
    have hexp_half : (54 / 115 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have ha := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith only [ha]
    have hpow_exp : (54 / 115 : ℝ) ^ d₀ ≤ 1 / (2 * (n : ℝ)) := by
      have h1 : (54 / 115 : ℝ) ^ d₀ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ d₀ :=
        pow_le_pow_left₀ (by norm_num) hexp_half d₀
      have h2 : (Real.exp (-(1 / 2 : ℝ))) ^ d₀ = Real.exp (-(d₀ : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlogn_ge : 4 ≤ Real.log (n : ℝ) := by
        have h64 : (64 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge100]
        have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have hl64 : Real.log 64 = 6 * Real.log 2 := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]; ring
        have hle := Real.log_le_log (by norm_num) h64
        linarith only [hle, hl64, hlog2]
      have hd0_ge : 3 * Real.log (n : ℝ) + 2 ≤ (d₀ : ℝ) := by
        have hceil := Nat.le_ceil (3 * Real.log (n : ℝ))
        dsimp only [d₀]; push_cast; linarith only [hceil]
      have hlog2_le : Real.log 2 ≤ 1 := by
        have : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        linarith only [this]
      have hexp_arg : -(d₀ : ℝ) / 2 ≤ -Real.log (2 * (n : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        linarith only [hd0_ge, hlogn_ge, hlog2_le]
      have h3 : Real.exp (-(d₀ : ℝ) / 2) ≤ Real.exp (-Real.log (2 * (n : ℝ))) :=
        Real.exp_le_exp.mpr hexp_arg
      have h4 : Real.exp (-Real.log (2 * (n : ℝ))) = 1 / (2 * (n : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      linarith only [h1, h2, h3, h4]
    exact le_trans hlem5 (le_trans hpow_le hpow_exp)
  have hsum_le : ∑ g ∈ nd.Gcurr, probEvent (subsetCardDist htm) (fun T =>
      d₀ ≤ (T.1 ∩ Finset.univ.filter (fun u : Fin mZ => embZ u ∈ g.supportFinset)).card) ≤
      (nd.Gcurr.card : ℝ) / (2 * (n : ℝ)) := by
    calc ∑ g ∈ nd.Gcurr, _
        ≤ ∑ _g ∈ nd.Gcurr, (1 / (2 * (n : ℝ))) := Finset.sum_le_sum hterm_le
      _ = (nd.Gcurr.card : ℝ) / (2 * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hGc_le_n : nd.Gcurr.card ≤ n := by
    have hc := Finset.card_le_card (Finset.Subset.trans nd.hG_sub.1
      (Finset.Subset.trans nd.hG_sub.2.1 nd.hG_sub.2.2))
    have hc2 := le_trans hc (le_trans (List.toFinset_card_le _) C.bottom_len)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hGc_r : (nd.Gcurr.card : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (nd.Gcurr.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hGc_le_n
    linarith only [this]
  linarith only [hprob_sum, hsum_le, hGc_r]

end WalkAndCase1

/-! ## Section 3: Zero-Coupling Supermartingale & Case 2.2 (`[KP17-E2]`) -/

section SupermartingaleCase22

/-- Remaining walk-eligibility budget `rem(d, g, A) ∈ [0, d]` for gate `g` at assignment `A`. -/
def remBudget {n : Nat} (d : Nat) (g : PosThrGate n) (A : Assign n) : Nat :=
  if 0 ≤ g.diff A then d
  else if -(d : Int) ≤ g.diff A then Int.toNat (g.diff A + (d : Int) + 1)
  else 0

private lemma remBudget_le {n : Nat} (d : Nat) (g : PosThrGate n) (A : Assign n) :
    remBudget d g A ≤ d := by
  unfold remBudget
  split_ifs with h1 h2 <;> omega

private lemma remBudget_mono {n : Nat} (d : Nat) (g : PosThrGate n) {A₁ A₂ : Assign n}
    (hle : leAssign A₁ A₂) : remBudget d g A₁ ≤ remBudget d g A₂ := by
  have hm : g.diff A₁ ≤ g.diff A₂ := by
    unfold PosThrGate.diff; have := g.evalWeight_mono hle; omega
  unfold remBudget
  split_ifs <;> omega

private lemma remBudget_step_drop {n : Nat} (d : Nat) (g : PosThrGate n) {A : Assign n}
    {y : Fin n} (hlo : -(d : Int) ≤ g.diff A) (hhi : g.diff A < 0)
    (hys : y ∈ g.supportFinset) (hyA : A y = true) :
    1 + remBudget d g (flipCoord A y) ≤ remBudget d g A := by
  have hwy : 1 ≤ g.varWeight y := (Finset.mem_filter.mp hys).2
  have hdf : g.diff (flipCoord A y) = g.diff A - (g.varWeight y : Int) := by
    rw [g.diff_flipCoord, hyA]; simp
  unfold remBudget
  split_ifs <;> omega

/-- Exact probability that `walk(A, rem, d)` hits `H₀.supportFinset` at least `target` times
(starting from `hits` already accumulated). -/
noncomputable def walkHitProb {n : Nat} (Glist : List (PosThrGate n)) (Xno : Finset (Fin n))
    (d : Nat) (H₀ : PosThrGate n) (target : Nat) : Nat → Assign n → Nat → ℝ
  | 0, _, hits => if target ≤ hits then 1 else 0
  | rem + 1, A, hits =>
      match pickGate Glist d A with
      | none => if target ≤ hits then 1 else 0
      | some g =>
          let act := activeOnes Xno g A
          if act.card = 0 then if target ≤ hits then 1 else 0
          else (∑ y ∈ act, walkHitProb Glist Xno d H₀ target rem (flipCoord A y)
            (hits + if y ∈ H₀.supportFinset then 1 else 0)) / (act.card : ℝ)

private lemma walkHitProb_nonneg {n : Nat} (Glist : List (PosThrGate n)) (Xno : Finset (Fin n))
    (d : Nat) (H₀ : PosThrGate n) (target : Nat) :
    ∀ rem : Nat, ∀ A hits, 0 ≤ walkHitProb Glist Xno d H₀ target rem A hits
  | 0, _, hits => by unfold walkHitProb; split_ifs <;> norm_num
  | rem + 1, A, hits => by
      unfold walkHitProb
      cases pickGate Glist d A with
      | none => simp only; split_ifs <;> norm_num
      | some g =>
          simp only
          by_cases h0 : (activeOnes Xno g A).card = 0
          · simp only [h0, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [h0, ↓reduceIte]
            exact div_nonneg (Finset.sum_nonneg fun y _ =>
              walkHitProb_nonneg Glist Xno d H₀ target rem _ _) (Nat.cast_nonneg _)

private lemma walkHitProb_eq_one_of_le {n : Nat} (Glist : List (PosThrGate n)) (Xno : Finset (Fin n))
    (d : Nat) (H₀ : PosThrGate n) (target : Nat) :
    ∀ rem : Nat, ∀ A hits, target ≤ hits → walkHitProb Glist Xno d H₀ target rem A hits = 1
  | 0, _, hits, hle => by unfold walkHitProb; simp [hle]
  | rem + 1, A, hits, hle => by
      unfold walkHitProb
      cases pickGate Glist d A with
      | none => simp [hle]
      | some g =>
          simp only
          split_ifs with h0
          · simp [hle]
          · have hih : ∀ y ∈ activeOnes Xno g A,
                walkHitProb Glist Xno d H₀ target rem (flipCoord A y)
                  (hits + if y ∈ H₀.supportFinset then 1 else 0) = 1 := fun y _ =>
              walkHitProb_eq_one_of_le Glist Xno d H₀ target rem _ _ (by omega)
            rw [Finset.sum_congr rfl hih, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact div_self (Nat.cast_ne_zero.mpr h0)

/-- Per-gate conditional step probability bound `|X(H₀) ∩ X(g) ∩ Xno| / (n^2 / (250 * k^2))`. -/
noncomputable def stepEdgeProb {n k : Nat} {C : MajDepth2 n k} (nd : NormalizedFormula n k C)
    (H₀ g : PosThrGate n) : ℝ :=
  ((H₀.supportFinset ∩ g.supportFinset ∩ nd.X'.erase nd.xStar).card : ℝ) /
    ((n : ℝ) ^ 2 / (250 * (k : ℝ) ^ 2))

/-- Exponential supermartingale potential `Φ(A, hits) = 4^hits * ∏_g (1 + 3 p(H₀, g))^{rem(g, A)}`. -/
noncomputable def superPhi {n k : Nat} {C : MajDepth2 n k} (nd : NormalizedFormula n k C)
    (d : Nat) (H₀ : PosThrGate n) (A : Assign n) (hits : Nat) : ℝ :=
  (4 : ℝ) ^ hits * ∏ g ∈ nd.Gcurr, (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A

private lemma one_le_prod_superPhi {n k : Nat} {C : MajDepth2 n k} (nd : NormalizedFormula n k C)
    (d : Nat) (H₀ : PosThrGate n) (A : Assign n) :
    1 ≤ ∏ g ∈ nd.Gcurr, (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A := by
  refine Finset.one_le_prod₀ fun g _ => ?_
  have hp : 0 ≤ stepEdgeProb nd H₀ g := by unfold stepEdgeProb; positivity
  exact one_le_pow₀ (by linarith only [hp])

private lemma walkHitProb_mul_le_superPhi {n k : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k)
    {C : MajDepth2 n k} (nd : NormalizedFormula n k C)
    {d : Nat} (hd_le : 250 * k ^ 2 * d ≤ n ^ 2)
    (H₀ : PosThrGate n) (target : Nat) :
    ∀ rem : Nat, ∀ (A : Assign n) (hits : Nat),
      IsValidOn nd.X' nd.fixedOne A → A nd.xStar = false →
      walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ target rem A hits *
          (4 : ℝ) ^ target ≤
        superPhi nd d H₀ A hits := by
  intro rem
  induction rem with
  | zero =>
      intro A hits _ _
      unfold walkHitProb superPhi
      have hprod := one_le_prod_superPhi nd d H₀ A
      split_ifs with hle
      · rw [one_mul]
        calc (4 : ℝ) ^ target ≤ (4 : ℝ) ^ hits :=
              pow_le_pow_right₀ (by norm_num) hle
          _ = (4 : ℝ) ^ hits * 1 := (mul_one _).symm
          _ ≤ (4 : ℝ) ^ hits * ∏ g ∈ nd.Gcurr, (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
      · rw [zero_mul]
        exact mul_nonneg (by positivity) (le_trans zero_le_one hprod)
  | succ rem ih =>
      intro A hits hval hAx
      unfold walkHitProb
      cases hpick : pickGate nd.Gcurr.toList d A with
      | none =>
          simp only
          unfold superPhi
          have hprod := one_le_prod_superPhi nd d H₀ A
          split_ifs with hle
          · rw [one_mul]
            calc (4 : ℝ) ^ target ≤ (4 : ℝ) ^ hits := pow_le_pow_right₀ (by norm_num) hle
              _ = (4 : ℝ) ^ hits * 1 := (mul_one _).symm
              _ ≤ (4 : ℝ) ^ hits * ∏ g ∈ nd.Gcurr, _ :=
                  mul_le_mul_of_nonneg_left hprod (by positivity)
          · rw [zero_mul]; exact mul_nonneg (by positivity) (le_trans zero_le_one hprod)
      | some g =>
          obtain ⟨hg_list, hd_lo, hd_lt⟩ := pickGate_eq_some_iff nd.Gcurr.toList d A hpick
          have hg : g ∈ nd.Gcurr := Finset.mem_toList.mp hg_list
          let act := activeOnes (nd.X'.erase nd.xStar) g A
          have hact_lb := active_support_card_add_ge nd d hg hval hAx hd_lo
          have hact_half : n ^ 2 ≤ 2 * act.card * (125 * k ^ 2) := by
            have h2d : 2 * (d * (125 * k ^ 2)) ≤ n ^ 2 := by linarith only [hd_le]
            have hact_m : act.card * (125 * k ^ 2) + d * (125 * k ^ 2) ≥ n ^ 2 := by
              change (act.card + d) * (125 * k ^ 2) ≥ n ^ 2 at hact_lb
              linarith only [hact_lb]
            have h2a : n ^ 2 ≤ 2 * (act.card * (125 * k ^ 2)) := by omega
            linarith only [h2a]
          have hact_pos : 0 < act.card := by
            by_contra h0; have : act.card = 0 := by omega
            rw [this] at hact_half; nlinarith only [hn, hact_half]
          have hact_ne : act.card ≠ 0 := hact_pos.ne'
          dsimp only
          have hact_ne' : (activeOnes (nd.X'.erase nd.xStar) g A).card ≠ 0 := hact_ne
          simp only [hact_ne', ↓reduceIte]
          change ((∑ y ∈ act, walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ target rem
              (flipCoord A y) (hits + if y ∈ H₀.supportFinset then 1 else 0)) /
            (act.card : ℝ)) * (4 : ℝ) ^ target ≤ superPhi nd d H₀ A hits
          have hih_sum :
              (∑ y ∈ act, walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ target rem
                  (flipCoord A y) (hits + if y ∈ H₀.supportFinset then 1 else 0)) * (4 : ℝ) ^ target ≤
                ∑ y ∈ act, superPhi nd d H₀ (flipCoord A y)
                  (hits + if y ∈ H₀.supportFinset then 1 else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun y hy => ?_
            have hyX : y ∈ nd.X'.erase nd.xStar :=
              (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).2
            have hval' := isValidOn_flipCoord_of_mem hval (Finset.mem_erase.mp hyX).2 nd.hdisj_XF1
            have hAx' : flipCoord A y nd.xStar = false := by
              rw [flipCoord_ne A (Ne.symm (Finset.mem_erase.mp hyX).1), hAx]
            exact ih (flipCoord A y) _ hval' hAx'
          have hrem_g_pos : 1 ≤ remBudget d g A := by
            unfold remBudget
            have hnot0 : ¬ (0 ≤ g.diff A) := not_le.mpr hd_lt
            simp only [hnot0, ↓reduceIte, hd_lo]
            omega
          have hphi_step : ∀ y ∈ act,
              superPhi nd d H₀ (flipCoord A y) (hits + if y ∈ H₀.supportFinset then 1 else 0) ≤
                ((4 : ℝ) ^ hits * (if y ∈ H₀.supportFinset then (4 : ℝ) else 1)) *
                  ((∏ h ∈ nd.Gcurr.erase g, (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) *
                    (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1)) := by
            intro y hy
            unfold superPhi
            have hyS : y ∈ g.supportFinset := (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1
            have hyA : A y = true := (Finset.mem_filter.mp hy).2
            have h4 : (4 : ℝ) ^ (hits + if y ∈ H₀.supportFinset then 1 else 0) =
                (4 : ℝ) ^ hits * (if y ∈ H₀.supportFinset then (4 : ℝ) else 1) := by
              split_ifs <;> ring
            rw [h4]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.mul_prod_erase nd.Gcurr _ hg]
            have hcomm :
                (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g (flipCoord A y) *
                  (∏ h ∈ nd.Gcurr.erase g,
                    (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h (flipCoord A y)) ≤
                (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1) *
                  (∏ h ∈ nd.Gcurr.erase g, (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) := by
              have hdrop := remBudget_step_drop d g hd_lo hd_lt hyS hyA
              have hp_g : 0 ≤ stepEdgeProb nd H₀ g := by unfold stepEdgeProb; positivity
              have hbg : 1 ≤ 1 + 3 * stepEdgeProb nd H₀ g := by linarith only [hp_g]
              have hg_pow : (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g (flipCoord A y) ≤
                  (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1) :=
                pow_le_pow_right₀ hbg (by omega)
              have hprod_rest :
                  ∏ h ∈ nd.Gcurr.erase g,
                    (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h (flipCoord A y) ≤
                  ∏ h ∈ nd.Gcurr.erase g, (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A := by
                refine Finset.prod_le_prod₀ (fun h _ => pow_nonneg (by
                  have hh : 0 ≤ stepEdgeProb nd H₀ h := by unfold stepEdgeProb; positivity
                  linarith only [hh]) _) fun h _ => ?_
                have hh : 0 ≤ stepEdgeProb nd H₀ h := by unfold stepEdgeProb; positivity
                have hbh : 1 ≤ 1 + 3 * stepEdgeProb nd H₀ h := by linarith only [hh]
                have hle_A : leAssign (flipCoord A y) A := fun i hi => by
                  by_cases hiy : i = y
                  · subst hiy; exact hyA
                  · rwa [flipCoord_ne A hiy] at hi
                exact pow_le_pow_right₀ hbh (remBudget_mono d h hle_A)
              have hr_nn : 0 ≤ ∏ h ∈ nd.Gcurr.erase g,
                  (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h (flipCoord A y) :=
                Finset.prod_nonneg fun h _ => pow_nonneg (by
                  have hh : 0 ≤ stepEdgeProb nd H₀ h := by unfold stepEdgeProb; positivity
                  linarith only [hh]) _
              have hb_nn : 0 ≤ (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1) :=
                pow_nonneg (by linarith only [hp_g]) _
              exact mul_le_mul hg_pow hprod_rest hr_nn hb_nn
            rw [mul_comm (∏ h ∈ nd.Gcurr.erase g, _)]; exact hcomm
          have havg : (∑ y ∈ act, (if y ∈ H₀.supportFinset then (4 : ℝ) else 1)) / (act.card : ℝ) ≤
              1 + 3 * stepEdgeProb nd H₀ g := by
            let Hset := act.filter fun y => y ∈ H₀.supportFinset
            have hsum_eq : (∑ y ∈ act, (if y ∈ H₀.supportFinset then (4 : ℝ) else 1)) =
                (act.card : ℝ) + 3 * (Hset.card : ℝ) := by
              have hpt : ∀ y ∈ act, (if y ∈ H₀.supportFinset then (4 : ℝ) else (1 : ℝ)) =
                  1 + if y ∈ H₀.supportFinset then 3 else 0 := fun y _ => by split_ifs <;> norm_num
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                mul_one, ← Finset.sum_filter]
              change _ = (act.card : ℝ) + 3 * (Hset.card : ℝ)
              rw [Finset.sum_const, nsmul_eq_mul]; ring
            have hact_r : (n : ℝ) ^ 2 / (250 * (k : ℝ) ^ 2) ≤ (act.card : ℝ) := by
              have hact_r' : (n : ℝ) ^ 2 ≤ 2 * (act.card : ℝ) * (125 * (k : ℝ) ^ 2) := by
                exact_mod_cast hact_half
              rw [div_le_iff₀ (by positivity)]; linarith only [hact_r']
            have hH_le : Hset.card ≤ (H₀.supportFinset ∩ g.supportFinset ∩ nd.X'.erase nd.xStar).card := by
              refine Finset.card_le_card fun y hy => ?_
              have hyf := Finset.mem_filter.mp hy
              have hya := Finset.mem_inter.mp (Finset.mem_filter.mp hyf.1).1
              exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hyf.2, hya.1⟩, hya.2⟩
            rw [hsum_eq, add_div, div_self (Nat.cast_ne_zero.mpr hact_ne)]
            have hrat : 3 * (Hset.card : ℝ) / (act.card : ℝ) ≤ 3 * stepEdgeProb nd H₀ g := by
              unfold stepEdgeProb
              rw [mul_div_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact div_le_div₀ (by positivity) (by exact_mod_cast hH_le) (by positivity) hact_r
            linarith only [hrat]
          have hact_pos_r : (0 : ℝ) < (act.card : ℝ) := Nat.cast_pos.mpr hact_pos
          calc (∑ y ∈ act, walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ target rem
                  (flipCoord A y) (hits + if y ∈ H₀.supportFinset then 1 else 0)) /
                (act.card : ℝ) * (4 : ℝ) ^ target
              = ((∑ y ∈ act, walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ target rem
                    (flipCoord A y) (hits + if y ∈ H₀.supportFinset then 1 else 0)) *
                  (4 : ℝ) ^ target) / (act.card : ℝ) := by ring
            _ ≤ (∑ y ∈ act, superPhi nd d H₀ (flipCoord A y)
                    (hits + if y ∈ H₀.supportFinset then 1 else 0)) / (act.card : ℝ) :=
                  div_le_div_of_nonneg_right hih_sum hact_pos_r.le
            _ ≤ (∑ y ∈ act, ((4 : ℝ) ^ hits * (if y ∈ H₀.supportFinset then (4 : ℝ) else 1)) *
                    ((∏ h ∈ nd.Gcurr.erase g, (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) *
                      (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1))) /
                  (act.card : ℝ) :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum hphi_step) hact_pos_r.le
            _ = (4 : ℝ) ^ hits *
                  ((∑ y ∈ act, (if y ∈ H₀.supportFinset then (4 : ℝ) else 1)) / (act.card : ℝ)) *
                  ((∏ h ∈ nd.Gcurr.erase g, (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) *
                    (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1)) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
            _ ≤ (4 : ℝ) ^ hits * (1 + 3 * stepEdgeProb nd H₀ g) *
                  ((∏ h ∈ nd.Gcurr.erase g, (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) *
                    (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1)) := by
                  have hr_nn : 0 ≤ (∏ h ∈ nd.Gcurr.erase g,
                        (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) *
                      (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1) :=
                    mul_nonneg (Finset.prod_nonneg fun h _ => pow_nonneg (by
                      have hh : 0 ≤ stepEdgeProb nd H₀ h := by unfold stepEdgeProb; positivity
                      linarith only [hh]) _)
                      (pow_nonneg (by
                        have hg0 : 0 ≤ stepEdgeProb nd H₀ g := by unfold stepEdgeProb; positivity
                        linarith only [hg0]) _)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left havg (by positivity)) hr_nn
            _ = (4 : ℝ) ^ hits *
                  ((1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A *
                    ∏ h ∈ nd.Gcurr.erase g, (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) := by
                  have hp_eq : (1 + 3 * stepEdgeProb nd H₀ g) *
                      (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1) =
                      (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A := by
                    have hsplit : remBudget d g A = 1 + (remBudget d g A - 1) := by omega
                    conv_rhs => rw [hsplit, pow_add, pow_one]
                  calc (4 : ℝ) ^ hits * (1 + 3 * stepEdgeProb nd H₀ g) *
                        ((∏ h ∈ nd.Gcurr.erase g, _) *
                          (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1))
                      = (4 : ℝ) ^ hits * (((1 + 3 * stepEdgeProb nd H₀ g) *
                          (1 + 3 * stepEdgeProb nd H₀ g) ^ (remBudget d g A - 1)) *
                          ∏ h ∈ nd.Gcurr.erase g, _) := by ring
                    _ = _ := by rw [hp_eq]
            _ = superPhi nd d H₀ A hits := by
                  unfold superPhi
                  rw [Finset.mul_prod_erase nd.Gcurr
                    (fun h => (1 + 3 * stepEdgeProb nd H₀ h) ^ remBudget d h A) hg]

private lemma superPhi_zero_le_exp {n k : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k)
    (C : MajDepth2 n k) (nd : NormalizedFormula n k C) (d : Nat)
    {H₀ : PosThrGate n} (hH₀ : H₀ ∈ nd.Gcurr) (A : Assign n) :
    superPhi nd d H₀ A 0 ≤ Real.exp (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4) := by
  unfold superPhi
  rw [pow_zero, one_mul]
  have hexp_fac : ∀ g ∈ nd.Gcurr,
      (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A ≤ Real.exp (3 * (d : ℝ) * stepEdgeProb nd H₀ g) := by
    intro g _
    have hp : 0 ≤ stepEdgeProb nd H₀ g := by unfold stepEdgeProb; positivity
    have hbase1 : 1 ≤ 1 + 3 * stepEdgeProb nd H₀ g := by linarith only [hp]
    have h1 := pow_le_pow_right₀ hbase1 (remBudget_le d g A)
    have h2 := pow_le_pow_left₀ (by linarith only [hp])
      (Real.add_one_le_exp (3 * stepEdgeProb nd H₀ g)) d
    rw [add_comm (3 * stepEdgeProb nd H₀ g) 1, ← Real.exp_nat_mul] at h2
    refine le_trans h1 (le_trans h2 ?_)
    exact Real.exp_le_exp.mpr (by ring_nf; rfl)
  have hprod_le : ∏ g ∈ nd.Gcurr, (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A ≤
      Real.exp (3 * (d : ℝ) * ∑ g ∈ nd.Gcurr, stepEdgeProb nd H₀ g) := by
    calc ∏ g ∈ nd.Gcurr, (1 + 3 * stepEdgeProb nd H₀ g) ^ remBudget d g A
        ≤ ∏ g ∈ nd.Gcurr, Real.exp (3 * (d : ℝ) * stepEdgeProb nd H₀ g) :=
            Finset.prod_le_prod₀ (fun g _ => pow_nonneg (by
              have hh : 0 ≤ stepEdgeProb nd H₀ g := by unfold stepEdgeProb; positivity
              linarith only [hh]) _) hexp_fac
      _ = Real.exp (∑ g ∈ nd.Gcurr, 3 * (d : ℝ) * stepEdgeProb nd H₀ g) :=
            (Real.exp_sum _ _).symm
      _ = Real.exp (3 * (d : ℝ) * ∑ g ∈ nd.Gcurr, stepEdgeProb nd H₀ g) := by
            rw [← Finset.mul_sum]
  refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
  let Xno := nd.X'.erase nd.xStar
  let S_H := H₀.supportFinset ∩ Xno
  have hsum_card : ∑ g ∈ nd.Gcurr,
      (H₀.supportFinset ∩ g.supportFinset ∩ Xno).card ≤ k * (125 * k ^ 3 / n ^ 2) := by
    have hpt : ∀ g ∈ nd.Gcurr, (H₀.supportFinset ∩ g.supportFinset ∩ Xno).card =
        ∑ v ∈ S_H, if v ∈ g.supportFinset then 1 else 0 := by
      intro g _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp only [S_H, Finset.mem_filter, Finset.mem_inter]; tauto
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    have hv_le : ∀ v ∈ S_H, (∑ g ∈ nd.Gcurr, if v ∈ g.supportFinset then 1 else 0) ≤
        125 * k ^ 3 / n ^ 2 := by
      intro v hv
      have hvX : v ∈ Xno := (Finset.mem_inter.mp hv).2
      calc ∑ g ∈ nd.Gcurr, (if v ∈ g.supportFinset then 1 else 0)
          ≤ ∑ g ∈ nd.Gcurr, g.varWeight v := Finset.sum_le_sum fun g _ => by
              split_ifs with h
              · exact (Finset.mem_filter.mp h).2
              · exact Nat.zero_le _
        _ ≤ 125 * k ^ 3 / n ^ 2 := nd.hG_rule3 v hvX
    have hSH_le : S_H.card ≤ k := by
      have hH₀_cb : H₀ ∈ C.bottom :=
        List.mem_toFinset.mp (nd.hG_sub.2.2 (nd.hG_sub.2.1 (nd.hG_sub.1 hH₀)))
      exact le_trans (Finset.card_le_card Finset.inter_subset_left)
        (le_trans H₀.supportFinset_card_le_totalWeight (C.bottom_fanIn H₀ hH₀_cb))
    calc ∑ v ∈ S_H, ∑ g ∈ nd.Gcurr, (if v ∈ g.supportFinset then 1 else 0)
        ≤ ∑ _v ∈ S_H, (125 * k ^ 3 / n ^ 2) := Finset.sum_le_sum hv_le
      _ = S_H.card * (125 * k ^ 3 / n ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * (125 * k ^ 3 / n ^ 2) := Nat.mul_le_mul_right _ hSH_le
  have hsum_prob : ∑ g ∈ nd.Gcurr, stepEdgeProb nd H₀ g ≤
      31250 * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 := by
    unfold stepEdgeProb
    rw [← Finset.sum_div]
    have hnum_r : (∑ g ∈ nd.Gcurr, ((H₀.supportFinset ∩ g.supportFinset ∩ Xno).card : ℝ)) ≤
        125 * (k : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
      have h1 : ((∑ g ∈ nd.Gcurr, (H₀.supportFinset ∩ g.supportFinset ∩ Xno).card : Nat) : ℝ) ≤
          ((k * (125 * k ^ 3 / n ^ 2) : Nat) : ℝ) := by exact_mod_cast hsum_card
      push_cast at h1
      have h2 : ((125 * k ^ 3 / n ^ 2 : Nat) : ℝ) ≤ 125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
        have hm := Nat.div_mul_le_self (125 * k ^ 3) (n ^ 2)
        have hm_r : ((125 * k ^ 3 / n ^ 2 : Nat) : ℝ) * (n : ℝ) ^ 2 ≤ 125 * (k : ℝ) ^ 3 := by
          exact_mod_cast hm
        rw [le_div_iff₀ (by positivity)]; exact hm_r
      calc ∑ g ∈ nd.Gcurr, ((H₀.supportFinset ∩ g.supportFinset ∩ Xno).card : ℝ)
          ≤ (k : ℝ) * ((125 * k ^ 3 / n ^ 2 : Nat) : ℝ) := h1
        _ ≤ (k : ℝ) * (125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 125 * (k : ℝ) ^ 4 / (n : ℝ) ^ 2 := by ring
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 / (250 * (k : ℝ) ^ 2) := by positivity
    calc (∑ g ∈ nd.Gcurr, ((H₀.supportFinset ∩ g.supportFinset ∩ Xno).card : ℝ)) /
          ((n : ℝ) ^ 2 / (250 * (k : ℝ) ^ 2))
        ≤ (125 * (k : ℝ) ^ 4 / (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 / (250 * (k : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_right hnum_r hden_pos.le
      _ = 31250 * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 := by field_simp; ring
  calc 3 * (d : ℝ) * ∑ g ∈ nd.Gcurr, stepEdgeProb nd H₀ g
      ≤ 3 * (d : ℝ) * (31250 * (k : ℝ) ^ 6 / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_prob (by positivity)
    _ = 93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 := by ring

/-- **Case 2.2 Hitting-Probability Upper Bound (`[KP17-E2]`):**
With `M_hits = ⌈93750 * d * k^6 / n^4 + log(2k) + 2⌉`, any `H₀ ∈ nd.Gcurr` satisfies
`walkHitProb ... M_hits s A_start 0 < 1 / (2k)`. -/
theorem walkHitProb_lt_inv_two_k {n k : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k)
    {C : MajDepth2 n k} (nd : NormalizedFormula n k C)
    {d : Nat} (hd_le : 250 * k ^ 2 * d ≤ n ^ 2)
    {H₀ : PosThrGate n} (hH₀ : H₀ ∈ nd.Gcurr) {s : Nat}
    {A_start : Assign n} (hval : IsValidOn nd.X' nd.fixedOne A_start) (hAx : A_start nd.xStar = false) :
    let M_hits : Nat := Nat.ceil
      (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) + 2)
    walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ M_hits s A_start 0 <
      1 / (2 * (k : ℝ)) := by
  intro M_hits
  have h1 := walkHitProb_mul_le_superPhi hn hk nd hd_le H₀ M_hits s A_start 0 hval hAx
  have h2 := superPhi_zero_le_exp hn hk C nd d hH₀ A_start
  have hcomb : walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ M_hits s A_start 0 *
      (4 : ℝ) ^ M_hits ≤ Real.exp (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4) :=
    le_trans h1 h2
  have hexp_lt : Real.exp (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4) * (2 * (k : ℝ)) <
      (4 : ℝ) ^ M_hits := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2k_pos : (1 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [this]
    have hlog2k_nn : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg h2k_pos
    have hmu_nn : 0 ≤ 93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 := by positivity
    have hM_ge : 93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) + 1 <
        (M_hits : ℝ) := by
      have hceil := Nat.le_ceil
        (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) + 2)
      dsimp only [M_hits] at hceil ⊢
      linarith only [hceil]
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
    have hpow4 : (4 : ℝ) ^ M_hits = Real.exp ((M_hits : ℝ) * Real.log 4) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
    have hM_nn : (0 : ℝ) ≤ (M_hits : ℝ) := Nat.cast_nonneg _
    have hmul_lt : 93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) <
        (M_hits : ℝ) * Real.log 4 := by
      have hmul1 : (M_hits : ℝ) * 1 ≤ (M_hits : ℝ) * Real.log 4 :=
        mul_le_mul_of_nonneg_left hlog4.le hM_nn
      linarith only [hM_ge, hmul1]
    rw [hpow4, ← Real.exp_log (show (0 : ℝ) < 2 * (k : ℝ) by positivity), ← Real.exp_add]
    exact Real.exp_lt_exp.mpr hmul_lt
  have h4M_pos : (0 : ℝ) < (4 : ℝ) ^ M_hits := by positivity
  have hw_nn : 0 ≤ walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ M_hits s A_start 0 :=
    walkHitProb_nonneg _ _ _ _ _ _ _ _
  have hdiv : walkHitProb nd.Gcurr.toList (nd.X'.erase nd.xStar) d H₀ M_hits s A_start 0 ≤
      Real.exp (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4) / (4 : ℝ) ^ M_hits :=
    (le_div_iff₀ h4M_pos).mpr hcomb
  have hlt : Real.exp (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4) / (4 : ℝ) ^ M_hits <
      1 / (2 * (k : ℝ)) := by
    rw [div_lt_div_iff₀ h4M_pos (by positivity)]
    linarith only [hexp_lt]
  exact lt_of_le_of_lt hdiv hlt

/-- Walk trajectory predicate: `GoodWalk Glist Xno d A_start f rem A` means there is a `rem`-step
continuation from `A` picking only gates `g` with `g.diff A_start ≤ f`. -/
def GoodWalk {n : Nat} (Glist : List (PosThrGate n)) (Xno : Finset (Fin n)) (d : Nat)
    (A_start : Assign n) (f : Nat) : Nat → Assign n → Prop
  | 0, _ => True
  | rem + 1, A => ∃ g, pickGate Glist d A = some g ∧ g.diff A_start ≤ (f : Int) ∧
      ∃ y ∈ activeOnes Xno g A, GoodWalk Glist Xno d A_start f rem (flipCoord A y)

/-- **Case 2.1 Window Count Bound:** Every valid balanced starting assignment `A_start` admits
a `GoodWalk` of length `s`, forcing `s ≤ d * |{ g ∈ Gcurr | -d ≤ g.diff A_start ≤ f }|`. -/
theorem case2_goodWalk_gate_count {n k : Nat} (hn : 100 ≤ n) (hk : 1 ≤ k) (hk400 : 400 * k ≤ n)
    {C : MajDepth2 n k} (nd : NormalizedFormula n k C) (hC : ∀ A : Assign n, C.eval A = majN n A)
    {d₀ M_hits : Nat} (hd_le : 250 * k ^ 2 * (nd.W_eff * d₀) ≤ n ^ 2)
    (hM_hits : M_hits = Nat.ceil
      (93750 * ((nd.W_eff * d₀ : Nat) : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 +
        Real.log (2 * (k : ℝ)) + 2))
    (hd0_eq : d₀ = Nat.ceil (3 * Real.log (n : ℝ)) + 2)
    {A_start : Assign n} (hval : IsValidOn nd.X' nd.fixedOne A_start) (hAx : A_start nd.xStar = false)
    (hwX : weightOn nd.X' A_start = nd.t' - 1) :
    let d : Nat := nd.W_eff * d₀
    let f : Nat := nd.W_eff * M_hits
    let s : Nat := 9 * nd.X'.card / (40 * k)
    s ≤ d * (nd.Gcurr.filter fun g => -(d : Int) ≤ g.diff A_start ∧ g.diff A_start ≤ (f : Int)).card := by
  intro d f s
  let Glist := nd.Gcurr.toList
  let Xno := nd.X'.erase nd.xStar
  let High := nd.Gcurr.filter fun h => (f : Int) < h.diff A_start
  have hno_stop : ∀ rem ≤ s, ∀ (A : Assign n) (A_end : Assign n) (t : Nat),
      (∀ t', WalkStopsBefore Glist Xno d t' A A_end t → False) →
      True := fun _ _ _ _ _ _ => trivial
  have hsum_ge_one : ∀ rem : Nat, ∀ (A : Assign n) (hitsMap : PosThrGate n → Nat),
      (∀ t A_end, ¬ WalkStopsBefore Glist Xno d rem A A_end t) →
      IsValidOn nd.X' nd.fixedOne A → A nd.xStar = false →
      (∀ H₀ ∈ High, H₀.diff A_start - H₀.diff A ≤ (hitsMap H₀ : Int) * (nd.W_eff : Int)) →
      ¬ GoodWalk Glist Xno d A_start f rem A →
      (1 : ℝ) ≤ ∑ H₀ ∈ High, walkHitProb Glist Xno d H₀ M_hits rem A (hitsMap H₀) := by
    intro rem
    induction rem with
    | zero => intro A _ _ _ _ _ hng; exfalso; exact hng trivial
    | succ rem ih =>
        intro A hitsMap hnostop hval_A hAx_A hdiff_inv hng
        cases hpick : pickGate Glist d A with
        | none =>
            exfalso
            exact hnostop 0 A (WalkStopsBefore.stop rem A hpick)
        | some g =>
            obtain ⟨hg_list, hd_lo, hd_lt⟩ := pickGate_eq_some_iff Glist d A hpick
            have hg : g ∈ nd.Gcurr := Finset.mem_toList.mp hg_list
            by_cases hhigh : (f : Int) < g.diff A_start
            · have hgH : g ∈ High := Finset.mem_filter.mpr ⟨hg, hhigh⟩
              have hinv_g := hdiff_inv g hgH
              have hM_le : M_hits ≤ hitsMap g := by
                have hgap : (f : Int) + 2 ≤ (hitsMap g : Int) * (nd.W_eff : Int) := by
                  have := hd_lt; omega
                have hf_eq : (f : Int) = (nd.W_eff : Int) * (M_hits : Int) := by
                  dsimp only [f]; push_cast; ring
                have hW_pos : (1 : Int) ≤ (nd.W_eff : Int) := by exact_mod_cast nd.hWeff_ge1
                by_contra hlt
                have hle : (hitsMap g : Int) ≤ (M_hits : Int) - 1 := by omega
                have hmul : (hitsMap g : Int) * (nd.W_eff : Int) ≤
                    ((M_hits : Int) - 1) * (nd.W_eff : Int) :=
                  mul_le_mul_of_nonneg_right hle (by omega)
                nlinarith only [hgap, hf_eq, hmul, hW_pos]
              have hprob1 : walkHitProb Glist Xno d g M_hits (rem + 1) A (hitsMap g) = 1 :=
                walkHitProb_eq_one_of_le Glist Xno d g M_hits (rem + 1) A (hitsMap g) hM_le
              calc (1 : ℝ)
                  = walkHitProb Glist Xno d g M_hits (rem + 1) A (hitsMap g) := hprob1.symm
                _ ≤ ∑ H₀ ∈ High, walkHitProb Glist Xno d H₀ M_hits (rem + 1) A (hitsMap H₀) :=
                    Finset.single_le_sum (f := fun H₀ =>
                        walkHitProb Glist Xno d H₀ M_hits (rem + 1) A (hitsMap H₀))
                      (fun H₀ _ => walkHitProb_nonneg Glist Xno d H₀ M_hits (rem + 1) A _) hgH
            · have hg_le_f : g.diff A_start ≤ (f : Int) := by omega
              let act := activeOnes Xno g A
              have hact_lb := active_support_card_add_ge nd d hg hval_A hAx_A hd_lo
              have hact_half : n ^ 2 ≤ 2 * act.card * (125 * k ^ 2) := by
                have h2d : 2 * (d * (125 * k ^ 2)) ≤ n ^ 2 := by
                  change 2 * (nd.W_eff * d₀ * (125 * k ^ 2)) ≤ n ^ 2
                  linarith only [hd_le]
                have hact_m : act.card * (125 * k ^ 2) + d * (125 * k ^ 2) ≥ n ^ 2 := by
                  change (act.card + d) * (125 * k ^ 2) ≥ n ^ 2 at hact_lb
                  linarith only [hact_lb]
                have h2a : n ^ 2 ≤ 2 * (act.card * (125 * k ^ 2)) := by omega
                linarith only [h2a]
              have hact_pos : 0 < act.card := by
                by_contra h0; have : act.card = 0 := by omega
                rw [this] at hact_half; nlinarith only [hn, hact_half]
              have hact_ne : act.card ≠ 0 := hact_pos.ne'
              have hng_y : ∀ y ∈ act, ¬ GoodWalk Glist Xno d A_start f rem (flipCoord A y) := by
                intro y hy hgood
                exact hng ⟨g, hpick, hg_le_f, y, hy, hgood⟩
              have hstep_sum : ∀ y ∈ act, (1 : ℝ) ≤ ∑ H₀ ∈ High,
                  walkHitProb Glist Xno d H₀ M_hits rem (flipCoord A y)
                    (hitsMap H₀ + if y ∈ H₀.supportFinset then 1 else 0) := by
                intro y hy
                have hyX : y ∈ Xno := (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).2
                have hy_X' : y ∈ nd.X' := (Finset.mem_erase.mp hyX).2
                have hy_ne : y ≠ nd.xStar := (Finset.mem_erase.mp hyX).1
                have hval' := isValidOn_flipCoord_of_mem hval_A hy_X' nd.hdisj_XF1
                have hAx' : flipCoord A y nd.xStar = false := by
                  rw [flipCoord_ne A (Ne.symm hy_ne), hAx_A]
                have hno' : ∀ t' A_end', ¬ WalkStopsBefore Glist Xno d rem (flipCoord A y) A_end' t' :=
                  fun t' A_end' hs => hnostop (t' + 1) A_end' (WalkStopsBefore.step hpick hy hs)
                have hinv' : ∀ H₀ ∈ High, H₀.diff A_start - H₀.diff (flipCoord A y) ≤
                    ((hitsMap H₀ + if y ∈ H₀.supportFinset then 1 else 0 : Nat) : Int) *
                      (nd.W_eff : Int) := by
                  intro H₀ hH₀
                  have hH₀_g := (Finset.mem_filter.mp hH₀).1
                  have hinv_old := hdiff_inv H₀ hH₀
                  have hyA : A y = true := (Finset.mem_filter.mp hy).2
                  rw [H₀.diff_flipCoord A y]; simp only [hyA, ↓reduceIte]
                  by_cases hyH : y ∈ H₀.supportFinset
                  · have hw_le : H₀.varWeight y ≤ nd.W_eff := nd.hG_var_le_Weff H₀ hH₀_g y hy_X'
                    simp only [hyH, ↓reduceIte]; push_cast; nlinarith only [hinv_old, hw_le]
                  · have hw0 : H₀.varWeight y = 0 := by
                      simp only [PosThrGate.supportFinset, Finset.mem_filter, Finset.mem_univ,
                        true_and, not_lt, Nat.le_zero] at hyH
                      exact hyH
                    simp only [hyH, Bool.false_eq_true, ↓reduceIte, hw0, Nat.cast_zero, sub_zero,
                      add_zero]
                    exact hinv_old
                exact ih (flipCoord A y) _ hno' hval' hAx' hinv' (hng_y y hy)
              have hprob_step : ∀ H₀ ∈ High,
                  walkHitProb Glist Xno d H₀ M_hits (rem + 1) A (hitsMap H₀) =
                  (∑ y ∈ act, walkHitProb Glist Xno d H₀ M_hits rem (flipCoord A y)
                    (hitsMap H₀ + if y ∈ H₀.supportFinset then 1 else 0)) / (act.card : ℝ) := by
                intro H₀ _
                conv_lhs => unfold walkHitProb
                simp only [hpick, act, hact_ne, ↓reduceIte]
              rw [Finset.sum_congr rfl hprob_step, ← Finset.sum_div, Finset.sum_comm]
              rw [le_div_iff₀ (Nat.cast_pos.mpr hact_pos), one_mul]
              calc (act.card : ℝ)
                  = ∑ _y ∈ act, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ ∑ y ∈ act, ∑ H₀ ∈ High, walkHitProb Glist Xno d H₀ M_hits rem (flipCoord A y)
                      (hitsMap H₀ + if y ∈ H₀.supportFinset then 1 else 0) :=
                    Finset.sum_le_sum hstep_sum
  have hno_stop_start : ∀ t A_end, ¬ WalkStopsBefore Glist Xno d s A_start A_end t := by
    intro t A_end hw
    exact (hd0_eq ▸ case1_no_early_stop hn hk hk400 nd hC hval hAx hwX) hw
  have hgood_start : GoodWalk Glist Xno d A_start f s A_start := by
    by_contra hng
    have hge1 := hsum_ge_one s A_start (fun _ => 0) hno_stop_start hval hAx
      (fun H₀ _ => by simp) hng
    have hlt_sum : ∑ H₀ ∈ High, walkHitProb Glist Xno d H₀ M_hits s A_start 0 < 1 := by
      have hHigh_le : High.card ≤ k := by
        have hc := Finset.card_le_card (Finset.Subset.trans
          (Finset.filter_subset (fun h => (f : Int) < h.diff A_start) nd.Gcurr)
          (Finset.Subset.trans nd.hG_sub.1 (Finset.Subset.trans nd.hG_sub.2.1 nd.hG_sub.2.2)))
        exact le_trans hc (le_trans (List.toFinset_card_le _) C.bottom_len)
      have hterm : ∀ H₀ ∈ High,
          walkHitProb Glist Xno d H₀ M_hits s A_start 0 < 1 / (2 * (k : ℝ)) := by
        intro H₀ hH₀
        have hH₀_g : H₀ ∈ nd.Gcurr := (Finset.mem_filter.mp hH₀).1
        have hl := walkHitProb_lt_inv_two_k hn hk nd hd_le hH₀_g (s := s) hval hAx
        rwa [← hM_hits] at hl
      have hne_High : High.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        simp [he] at hge1
        linarith only [hge1]
      calc ∑ H₀ ∈ High, walkHitProb Glist Xno d H₀ M_hits s A_start 0
          < ∑ _H₀ ∈ High, (1 / (2 * (k : ℝ))) := Finset.sum_lt_sum_of_nonempty hne_High hterm
        _ = (High.card : ℝ) / (2 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (k : ℝ) / (2 * (k : ℝ)) := by
              refine div_le_div_of_nonneg_right (by exact_mod_cast hHigh_le) (by positivity)
        _ = 1 / 2 := by
              have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hk_pos]
        _ < 1 := by norm_num
    linarith only [hge1, hlt_sum]
  let Window := nd.Gcurr.filter fun g => -(d : Int) ≤ g.diff A_start ∧ g.diff A_start ≤ (f : Int)
  have hcount : ∀ rem : Nat, ∀ A : Assign n, leAssign A A_start →
      GoodWalk Glist Xno d A_start f rem A → rem ≤ ∑ g ∈ Window, remBudget d g A := by
    intro rem
    induction rem with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ rem ih =>
        intro A hle hgood
        rcases hgood with ⟨g, hpick, hg_le_f, y, hy, hgood'⟩
        obtain ⟨hg_list, hd_lo, hd_lt⟩ := pickGate_eq_some_iff Glist d A hpick
        have hg : g ∈ nd.Gcurr := Finset.mem_toList.mp hg_list
        have hdiff_le_start : g.diff A ≤ g.diff A_start := by
          unfold PosThrGate.diff; have := g.evalWeight_mono hle; omega
        have hgW : g ∈ Window := Finset.mem_filter.mpr ⟨hg, le_trans hd_lo hdiff_le_start, hg_le_f⟩
        have hyS : y ∈ g.supportFinset := (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1
        have hyA : A y = true := (Finset.mem_filter.mp hy).2
        have hle' : leAssign (flipCoord A y) A_start := fun i hi => by
          apply hle i
          by_cases hiy : i = y
          · subst hiy; exact hyA
          · rwa [flipCoord_ne A hiy] at hi
        have hih := ih (flipCoord A y) hle' hgood'
        have hdrop_g := remBudget_step_drop d g hd_lo hd_lt hyS hyA
        have hmono_rest : ∑ h ∈ Window.erase g, remBudget d h (flipCoord A y) ≤
            ∑ h ∈ Window.erase g, remBudget d h A := by
          refine Finset.sum_le_sum fun h _ => remBudget_mono d h fun i hi => ?_
          by_cases hiy : i = y
          · subst hiy; exact hyA
          · rwa [flipCoord_ne A hiy] at hi
        rw [← Finset.add_sum_erase _ _ hgW] at hih ⊢
        omega
  have hs_le := hcount s A_start (fun _ h => h) hgood_start
  calc s
      ≤ ∑ g ∈ Window, remBudget d g A_start := hs_le
    _ ≤ ∑ _g ∈ Window, d := Finset.sum_le_sum fun g _ => remBudget_le d g A_start
    _ = Window.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ = d * Window.card := mul_comm _ _

end SupermartingaleCase22

/-! ## Section 4: Case 2.1 Antichain Expectation & Unified Walk Contradiction -/

section Case21Antichain

/-- **Unified Walk Expectation Contradiction (`Case 2.1`, `[KP17-E2, E3]`):**
If `10000 ≤ n`, `400 * k ≤ n`, `250 * k^2 * d ≤ n^2`, then averaging `case2_goodWalk_gate_count`
against `lemma4_antichain_hypergeom_le` forces `(n : ℝ)^3 ≤ 1800 * k^4 * d * (f + d + 1)`. -/
theorem walk_antichain_expectation_lb {n k W : Nat} (hn : 10000 ≤ n) (hk : 1 ≤ k)
    (hk400 : 400 * k ≤ n) (hW1 : 1 ≤ W) (C : MajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) (hW : C.maxBottomWeight ≤ W) :
    let nd := normalizeFormula (by omega) hk hk400 hW1 C hC hW
    let d₀ := Nat.ceil (3 * Real.log (n : ℝ)) + 2
    let d := nd.W_eff * d₀
    let M_hits := Nat.ceil
      (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) + 2)
    let f := nd.W_eff * M_hits
    250 * k ^ 2 * d ≤ n ^ 2 →
    (n : ℝ) ^ 3 ≤ 1800 * (k : ℝ) ^ 4 * (d : ℝ) * ((f : ℝ) + (d : ℝ) + 1) := by
  intro nd d₀ d M_hits f hd_le
  let s : Nat := 9 * nd.X'.card / (40 * k)
  let Xno := nd.X'.erase nd.xStar
  let m' := Xno.card
  let t0 := nd.t' - 1
  have hXno_card : m' + 1 = nd.X'.card := Finset.card_erase_add_one nd.hxStar_mem
  have hm'_ge : 95 ≤ m' := by
    have := nd.hn'_ge; omega
  have htm' : t0 ≤ m' := by
    have := nd.ht'_hi; have := nd.ht'_ge1; omega
  let eX : Fin m' ≃ ↥Xno := (Fintype.equivFinOfCardEq (Fintype.card_coe Xno)).symm
  let embX : Fin m' ↪ Fin n := ⟨fun u => (eX u).1, fun a b h => eX.injective (Subtype.ext h)⟩
  let assignOfT (T : SubsetCard m' t0) : Assign n := assignOfUnion nd.fixedOne (T.1.map embX)
  have hT_valid : ∀ T : SubsetCard m' t0,
      IsValidOn nd.X' nd.fixedOne (assignOfT T) ∧
      assignOfT T nd.xStar = false ∧
      weightOn nd.X' (assignOfT T) = nd.t' - 1 := by
    intro T
    have hmap_sub : T.1.map embX ⊆ Xno := by
      intro i hi; rcases Finset.mem_map.mp hi with ⟨u, _, rfl⟩; exact (eX u).2
    have hval : IsValidOn nd.X' nd.fixedOne (assignOfT T) := by
      refine ⟨fun i hi => by simp [assignOfT, assignOfUnion, hi], fun i hiX hiF => ?_⟩
      simp only [assignOfT, assignOfUnion, decide_eq_false_iff_not, Finset.mem_union]
      rintro (h1 | h2)
      · exact hiF h1
      · exact hiX (Finset.mem_erase.mp (hmap_sub h2)).2
    have hAx : assignOfT T nd.xStar = false := by
      simp only [assignOfT, assignOfUnion, decide_eq_false_iff_not, Finset.mem_union]
      rintro (h1 | h2)
      · exact Finset.disjoint_left.mp nd.hdisj_XF1 nd.hxStar_mem h1
      · exact (Finset.mem_erase.mp (hmap_sub h2)).1 rfl
    have hwX : weightOn nd.X' (assignOfT T) = nd.t' - 1 := by
      unfold weightOn
      have hf_eq : (nd.X'.filter fun i => assignOfT T i = true) = T.1.map embX := by
        ext i
        simp only [Finset.mem_filter, assignOfT, assignOfUnion, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hiX, h1 | h2⟩
          · exact absurd h1 (Finset.disjoint_left.mp nd.hdisj_XF1 hiX)
          · exact h2
        · intro h2; exact ⟨(Finset.mem_erase.mp (hmap_sub h2)).2, Or.inr h2⟩
      rw [hf_eq, Finset.card_map, T.2]
    exact ⟨hval, hAx, hwX⟩
  let Iwin : Finset Int := Finset.Icc (-(d : Int)) (f : Int)
  have hpoint : ∀ T : SubsetCard m' t0, s ≤ d * (∑ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
      if g.diff (assignOfT T) = v then 1 else 0) := by
    intro T
    obtain ⟨hval, hAx, hwX⟩ := hT_valid T
    have hsT := case2_goodWalk_gate_count (by omega) hk hk400 nd hC hd_le rfl rfl hval hAx hwX
    change s ≤ d * (nd.Gcurr.filter fun g => -(d : Int) ≤ g.diff (assignOfT T) ∧
        g.diff (assignOfT T) ≤ (f : Int)).card at hsT
    refine le_trans hsT (Nat.mul_le_mul_left d ?_)
    rw [Finset.card_eq_sum_ones]
    have hfilter : (nd.Gcurr.filter fun g => -(d : Int) ≤ g.diff (assignOfT T) ∧
          g.diff (assignOfT T) ≤ (f : Int)).sum (fun _ => 1) =
        ∑ g ∈ nd.Gcurr, if -(d : Int) ≤ g.diff (assignOfT T) ∧
          g.diff (assignOfT T) ≤ (f : Int) then 1 else 0 := by
      rw [Finset.sum_filter]
    rw [hfilter]
    refine Finset.sum_le_sum fun g _ => ?_
    split_ifs with h
    · have hm : g.diff (assignOfT T) ∈ Iwin := Finset.mem_Icc.mpr h
      rw [Finset.sum_ite_eq]
      simp [hm]
    · exact Nat.zero_le _
  have hsum_T : Nat.choose m' t0 * s ≤ d * ∑ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
      (Finset.univ.filter fun T : SubsetCard m' t0 => g.diff (assignOfT T) = v).card := by
    have hs1 : ∑ _T : SubsetCard m' t0, s ≤
        ∑ T : SubsetCard m' t0, d * (∑ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
          if g.diff (assignOfT T) = v then 1 else 0) :=
      Finset.sum_le_sum fun T _ => hpoint T
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, card_subsetCard, ← Finset.mul_sum] at hs1
    refine le_trans hs1 (Nat.mul_le_mul_left d ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hprob_bound : (s : ℝ) ≤ (d : ℝ) * ∑ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
      probEvent (subsetCardDist htm') (fun T => g.diff (assignOfT T) = v) := by
    have hch_pos : (0 : ℝ) < (Nat.choose m' t0 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htm')
    have hr : (Nat.choose m' t0 : ℝ) * (s : ℝ) ≤ (d : ℝ) * ∑ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
        ((Finset.univ.filter fun T : SubsetCard m' t0 => g.diff (assignOfT T) = v).card : ℝ) := by
      exact_mod_cast hsum_T
    have hdiv := div_le_div_of_nonneg_right hr hch_pos.le
    rw [mul_div_cancel_left₀ _ hch_pos.ne', mul_div_assoc, Finset.sum_div] at hdiv
    refine le_trans hdiv (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) (by positivity))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold probEvent subsetCardDist unifProbDist
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_subsetCard, div_eq_mul_inv,
      le_rfl]
  have hlem4_each : ∀ g ∈ nd.Gcurr, ∀ v : Int,
      probEvent (subsetCardDist htm') (fun T => g.diff (assignOfT T) = v) ≤
      180 * (k : ℝ) / (n : ℝ) := by
    intro g hg v
    let S_g := g.supportFinset ∩ Xno
    let S₀ : Finset (Fin m') := Finset.univ.filter fun u : Fin m' => embX u ∈ S_g
    have hS0_card : S₀.card = S_g.card := by
      refine Finset.card_bij (fun u _ => embX u)
        (fun u hu => (Finset.mem_filter.mp hu).2) (fun a _ b _ h => embX.injective h) ?_
      intro x hx
      let sx : ↥Xno := ⟨x, (Finset.mem_inter.mp hx).2⟩
      refine ⟨eX.symm sx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : embX (eX.symm sx) = x := by change (eX (eX.symm sx)).1 = x; simp [sx]
        rwa [heq]
      · change (eX (eX.symm sx)).1 = x; simp [sx]
    have hSg_ge : n ^ 2 ≤ S_g.card * (125 * k ^ 2) := support_inter_Xno_card_ge nd hg
    have hk1_S0 : 1 ≤ S₀.card := by
      rw [hS0_card]; by_contra h0; have : S_g.card = 0 := by omega
      rw [this] at hSg_ge; nlinarith only [hn, hSg_ge]
    have hg_cb : g ∈ C.bottom := List.mem_toFinset.mp (nd.hG_sub.2.2 (nd.hG_sub.2.1 (nd.hG_sub.1 hg)))
    have hS0_le_k : S₀.card ≤ k := by
      rw [hS0_card]
      exact le_trans (Finset.card_le_card Finset.inter_subset_left)
        (le_trans g.supportFinset_card_le_totalWeight (C.bottom_fanIn g hg_cb))
    have hS0_half : S₀.card ≤ m' / 2 := by
      have hm'_big : 2 * k ≤ m' := by have := nd.hn'_ge; omega
      omega
    have hε_lo : (45 / 100 : ℝ) * (m' : ℝ) ≤ (t0 : ℝ) := by
      have h1 : 45 * m' ≤ 100 * t0 := by
        have := nd.ht'_lo; have := nd.ht'_ge1; have := nd.hn'_ge; omega
      have h1r : (45 : ℝ) * (m' : ℝ) ≤ 100 * (t0 : ℝ) := by exact_mod_cast h1
      linarith only [h1r]
    have hε_hi : (t0 : ℝ) ≤ (1 - 45 / 100 : ℝ) * (m' : ℝ) := by
      have h1 : 100 * t0 ≤ 55 * m' := by
        have := nd.ht'_hi; have := nd.ht'_ge1; omega
      have h1r : (100 : ℝ) * (t0 : ℝ) ≤ 55 * (m' : ℝ) := by exact_mod_cast h1
      linarith only [h1r]
    let 𝒜 : Finset (Finset (Fin m')) :=
      S₀.powerset.filter fun R => g.diff (assignOfUnion nd.fixedOne (R.map embX)) = v
    have hanti : IsAntichainOn S₀ 𝒜 := by
      refine ⟨fun R hR => Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1, ?_⟩
      intro R₁ hR₁ R₂ hR₂ hsub
      by_contra hne
      have hssub : R₁ ⊂ R₂ := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      obtain ⟨u, hu2, hu1⟩ := Finset.exists_of_ssubset hssub
      have huS0 : u ∈ S₀ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hR₂).1) hu2
      have huSg : embX u ∈ S_g := (Finset.mem_filter.mp huS0).2
      have hw_u : 1 ≤ g.varWeight (embX u) :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp huSg).1).2
      let A₁ := assignOfUnion nd.fixedOne (R₁.map embX)
      let A₂ := assignOfUnion nd.fixedOne (R₂.map embX)
      have hev1 : g.diff A₁ = v := (Finset.mem_filter.mp hR₁).2
      have hev2 : g.diff A₂ = v := (Finset.mem_filter.mp hR₂).2
      have hle12 : leAssign A₁ A₂ := assignOfUnion_mono nd.fixedOne (Finset.map_subset_map.mpr hsub)
      have hA1_u : A₁ (embX u) = false := by
        simp only [A₁, assignOfUnion, decide_eq_false_iff_not, Finset.mem_union, Finset.mem_map]
        rintro (hf | ⟨u', hu', heq⟩)
        · exact Finset.disjoint_left.mp nd.hdisj_XF1
            (Finset.mem_erase.mp (Finset.mem_inter.mp huSg).2).2 hf
        · exact hu1 ((embX.injective heq) ▸ hu')
      have hA2_u : A₂ (embX u) = true := by
        simp only [A₂, assignOfUnion, decide_eq_true_eq, Finset.mem_union, Finset.mem_map]
        exact Or.inr ⟨u, hu2, rfl⟩
      have hflip_le : leAssign (flipCoord A₁ (embX u)) A₂ := fun i hi => by
        by_cases hiu : i = embX u
        · subst hiu; exact hA2_u
        · rw [flipCoord_ne A₁ hiu] at hi; exact hle12 i hi
      have hew_lt : g.evalWeight A₁ + 1 ≤ g.evalWeight A₂ := by
        have h1 : g.evalWeight (flipCoord A₁ (embX u)) = g.evalWeight A₁ + g.varWeight (embX u) := by
          rw [g.evalWeight_flipCoord, hA1_u]; simp
        have h2 : g.evalWeight (flipCoord A₁ (embX u)) ≤ g.evalWeight A₂ := g.evalWeight_mono hflip_le
        omega
      unfold PosThrGate.diff at hev1 hev2; omega
    have hiff_T : ∀ T : SubsetCard m' t0,
        (g.diff (assignOfT T) = v) ↔ (T.1 ∩ S₀ ∈ 𝒜) := by
      intro T
      have hcon : g.evalWeight (assignOfT T) =
          g.evalWeight (assignOfUnion nd.fixedOne ((T.1 ∩ S₀).map embX)) := by
        refine g.evalWeight_congr_support fun i hi => ?_
        simp only [assignOfT, assignOfUnion, Finset.mem_union, Finset.mem_map, Finset.mem_inter]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro (hf | ⟨u, huT, rfl⟩)
          · exact Or.inl hf
          · refine Or.inr ⟨u, ⟨huT, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_inter.mpr ⟨hi, (eX u).2⟩⟩⟩, rfl⟩
        · rintro (hf | ⟨u, ⟨huT, _⟩, rfl⟩)
          · exact Or.inl hf
          · exact Or.inr ⟨u, huT, rfl⟩
      simp only [𝒜, Finset.mem_filter, Finset.mem_powerset, Finset.inter_subset_right, true_and]
      unfold PosThrGate.diff; rw [hcon]
    have hpeq : probEvent (subsetCardDist htm') (fun T => g.diff (assignOfT T) = v) =
        probEvent (subsetCardDist htm') (fun T => T.1 ∩ S₀ ∈ 𝒜) := by
      unfold probEvent; congr 1; ext T; simp [hiff_T T]
    rw [hpeq]
    have hlem4 := lemma4_antichain_hypergeom_le (ε := (45 / 100 : ℝ)) (by norm_num)
      htm' S₀ hk1_S0 hS0_half hε_lo hε_hi hanti
    have hsqrt_lb : (n : ℝ) / (12 * (k : ℝ)) ≤ Real.sqrt (S₀.card : ℝ) := by
      have hnat_sq : n ^ 2 ≤ 144 * k ^ 2 * S₀.card := by
        rw [hS0_card]; nlinarith only [hSg_ge]
      have hreal_sq : ((n : ℝ) / (12 * (k : ℝ))) ^ 2 ≤ (S₀.card : ℝ) := by
        have hnr : (n : ℝ) ^ 2 ≤ 144 * (k : ℝ) ^ 2 * (S₀.card : ℝ) := by exact_mod_cast hnat_sq
        rw [div_pow, div_le_iff₀ (by positivity)]; linarith only [hnr]
      exact Real.le_sqrt_of_sq_le hreal_sq
    refine le_trans hlem4 ?_
    have hsq_pos : 0 < Real.sqrt (S₀.card : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hdn_pos : 0 < (n : ℝ) / (12 * (k : ℝ)) := by positivity
    calc (3 / (45 / 100 : ℝ) ^ 2) / Real.sqrt (S₀.card : ℝ)
        ≤ (3 / (45 / 100 : ℝ) ^ 2) / ((n : ℝ) / (12 * (k : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) hdn_pos hsqrt_lb
      _ = (400 / 27 : ℝ) * (12 * (k : ℝ) / (n : ℝ)) := by field_simp; ring
      _ ≤ 180 * (k : ℝ) / (n : ℝ) := by
            have hk_n_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
            have hr1 : (400 / 27 : ℝ) * (12 * (k : ℝ) / (n : ℝ)) =
                (1600 / 9 : ℝ) * ((k : ℝ) / (n : ℝ)) := by ring
            have hr2 : 180 * (k : ℝ) / (n : ℝ) = 180 * ((k : ℝ) / (n : ℝ)) := by ring
            linarith only [hk_n_nn, hr1, hr2]
  have hIwin_card_nat : Iwin.card = f + d + 1 := by
    rw [← Fintype.card_fin (f + d + 1), ← Finset.card_univ]
    refine Finset.card_bij
        (fun x hx => ⟨Int.toNat (x + (d : Int)), by have := Finset.mem_Icc.mp hx; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have hv : Int.toNat (a + (d : Int)) = Int.toNat (b + (d : Int)) := congrArg Fin.val hab
      omega
    · intro u _
      refine ⟨(u.val : Int) - (d : Int), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · have := u.isLt; omega
      · exact Fin.ext (by simp)
  have hIwin_card : (Iwin.card : ℝ) = (f : ℝ) + (d : ℝ) + 1 := by
    exact_mod_cast hIwin_card_nat
  have hs_nat : n ≤ 5 * k * s := by
    have hmod := Nat.div_add_mod (9 * nd.X'.card) (40 * k)
    have hrem := Nat.mod_lt (9 * nd.X'.card) (show 0 < 40 * k by omega)
    have hs_eq : (9 * nd.X'.card) / (40 * k) = s := rfl
    rw [hs_eq] at hmod
    have h1 : 9 * nd.X'.card < 40 * k * s + 40 * k := by omega
    have h2 : 100 * (9 * nd.X'.card) < 4000 * k * s + 4000 * k := by nlinarith only [h1]
    have h3 : 900 * nd.X'.card ≥ 864 * n := by
      have := nd.hn'_ge; omega
    have h4 : 4000 * k ≤ 10 * n := by omega
    nlinarith only [h2, h3, h4]
  have hs_real : (n : ℝ) / (5 * (k : ℝ)) ≤ (s : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 5 * (k : ℝ) * (s : ℝ) := by exact_mod_cast hs_nat
    linarith only [this]
  have hGc_real : (nd.Gcurr.card : ℝ) ≤ 2 * (k : ℝ) ^ 2 / (n : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : nd.Gcurr.card * n ≤ 2 * k ^ 2 := by
      have := nd.hG_card_le; nlinarith only [this]
    exact_mod_cast hnat
  have hprob_sum_ub : (s : ℝ) ≤
      (d : ℝ) * (2 * (k : ℝ) ^ 2 / (n : ℝ)) * (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ))) := by
    have hinner : ∀ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
        probEvent (subsetCardDist htm') (fun T => g.diff (assignOfT T) = v) ≤
        ((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ)) := by
      intro g hg
      calc ∑ v ∈ Iwin, probEvent (subsetCardDist htm') (fun T => g.diff (assignOfT T) = v)
          ≤ ∑ _v ∈ Iwin, (180 * (k : ℝ) / (n : ℝ)) :=
              Finset.sum_le_sum fun v _ => hlem4_each g hg v
        _ = (Iwin.card : ℝ) * (180 * (k : ℝ) / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ)) := by rw [hIwin_card]
    have houter : ∑ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
          probEvent (subsetCardDist htm') (fun T => g.diff (assignOfT T) = v) ≤
        (nd.Gcurr.card : ℝ) * (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ))) := by
      calc ∑ g ∈ nd.Gcurr, _
          ≤ ∑ _g ∈ nd.Gcurr, (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ))) :=
              Finset.sum_le_sum hinner
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have houter2 : (nd.Gcurr.card : ℝ) * (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ))) ≤
        (2 * (k : ℝ) ^ 2 / (n : ℝ)) * (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hGc_real (by positivity)
    calc (s : ℝ)
        ≤ (d : ℝ) * ∑ g ∈ nd.Gcurr, ∑ v ∈ Iwin,
            probEvent (subsetCardDist htm') (fun T => g.diff (assignOfT T) = v) := hprob_bound
      _ ≤ (d : ℝ) * ((2 * (k : ℝ) ^ 2 / (n : ℝ)) *
            (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (le_trans houter houter2) (by positivity)
      _ = _ := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hcomb : (n : ℝ) / (5 * (k : ℝ)) ≤
      (d : ℝ) * (2 * (k : ℝ) ^ 2 / (n : ℝ)) * (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ))) :=
    le_trans hs_real hprob_sum_ub
  have hmul : (n : ℝ) / (5 * (k : ℝ)) * (5 * (k : ℝ) * (n : ℝ) ^ 2) ≤
      ((d : ℝ) * (2 * (k : ℝ) ^ 2 / (n : ℝ)) * (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ)))) *
        (5 * (k : ℝ) * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hcomb (by positivity)
  have hsimp_lhs : (n : ℝ) / (5 * (k : ℝ)) * (5 * (k : ℝ) * (n : ℝ) ^ 2) = (n : ℝ) ^ 3 := by
    field_simp [hn_pos.ne', hk_pos.ne']
  have hsimp_rhs : ((d : ℝ) * (2 * (k : ℝ) ^ 2 / (n : ℝ)) *
      (((f : ℝ) + (d : ℝ) + 1) * (180 * (k : ℝ) / (n : ℝ)))) * (5 * (k : ℝ) * (n : ℝ) ^ 2) =
      1800 * (k : ℝ) ^ 4 * (d : ℝ) * ((f : ℝ) + (d : ℝ) + 1) := by
    field_simp [hn_pos.ne', hk_pos.ne']; ring
  linarith only [hmul, hsimp_lhs, hsimp_rhs]

end Case21Antichain

/-! ## Section 5: Parameter Tuning & Main Deterministic Lower Bounds (`Theorems 13–14`, `Corollary 15`) -/

section MainLowerBounds

/-- Explicit constant `1 / 10^30` for KP17 `Theorem 14` & `Corollary 15` (`k^{10} W^3 log^2 n ≥ c n^7`). -/
noncomputable def kp17WalkConst14 : ℝ := (1 : ℝ) / 10 ^ 30

/-- Explicit constant `1 / 10^3` for the `rpow` form of KP17 `Theorem 14` & `Corollary 15`. -/
noncomputable def kp17WalkConst14Rpow : ℝ := (1 : ℝ) / 10 ^ 3

/-- Explicit constant `1 / 10^60` for KP17 `Theorem 13` (`k^{19} log^2 n ≥ c n^{13}`). -/
noncomputable def kp17WalkConst13 : ℝ := (1 : ℝ) / 10 ^ 60

/-- Explicit constant `1 / 10^4` for the `rpow` form of KP17 `Theorem 13`. -/
noncomputable def kp17WalkConst13Rpow : ℝ := (1 : ℝ) / 10 ^ 4

private lemma log_pow6_le {n : Nat} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 6 ≤ 6 ^ 6 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy6 : y ^ 6 = (n : ℝ) := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hlog_eq : Real.log (n : ℝ) = 6 * Real.log y := by
    rw [← hy6, Real.log_pow]; norm_num
  have hlog_y : Real.log y ≤ y := by
    linarith only [Real.log_le_sub_one_of_pos hy_pos]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h1 : Real.log (n : ℝ) ≤ 6 * y := by linarith only [hlog_eq, hlog_y]
  calc (Real.log (n : ℝ)) ^ 6
      ≤ (6 * y) ^ 6 := pow_le_pow_left₀ hlog_nn h1 6
    _ = 6 ^ 6 * y ^ 6 := by ring
    _ = 6 ^ 6 * (n : ℝ) := by rw [hy6]

private lemma log_pow2_le {n : Nat} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy2 : y ^ 2 = (n : ℝ) := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hlog_eq : Real.log (n : ℝ) = 2 * Real.log y := by
    rw [← hy2, Real.log_pow]; norm_num
  have hlog_y : Real.log y ≤ y := by
    linarith only [Real.log_le_sub_one_of_pos hy_pos]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h1 : Real.log (n : ℝ) ≤ 2 * y := by linarith only [hlog_eq, hlog_y]
  calc (Real.log (n : ℝ)) ^ 2
      ≤ (2 * y) ^ 2 := pow_le_pow_left₀ hlog_nn h1 2
    _ = 4 * y ^ 2 := by ring
    _ = 4 * (n : ℝ) := by rw [hy2]

private lemma log_two_ge_half {n : Nat} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl2 : (0.5 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hle := Real.log_le_log (by norm_num) h2
  linarith only [hle, hl2]

private lemma theorem14_effective_lb {n k W : Nat} (hn : 10000 ≤ n) (hk : 1 ≤ k)
    (hk400 : 400 * k ≤ n) (hW1 : 1 ≤ W) (C : MajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) (hW : C.maxBottomWeight ≤ W) :
    let nd := normalizeFormula (by omega) hk hk400 hW1 C hC hW
    kp17WalkConst14 * (n : ℝ) ^ 7 ≤
      (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 ∧
    kp17WalkConst14 * (n : ℝ) ^ 7 ≤
      (k : ℝ) ^ 10 * (W : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 := by
  intro nd
  have hW_le_W : (nd.W_eff : ℝ) ≤ (W : ℝ) := by
    have hnat : nd.W_eff ≤ W := min_le_left _ _
    exact_mod_cast hnat
  have hW_pos : (1 : ℝ) ≤ (nd.W_eff : ℝ) := by exact_mod_cast nd.hWeff_ge1
  have hnk3 : n ^ 2 ≤ 125 * k ^ 3 := n_sq_le_125_k_cube (by omega) hk hk400 C hC
  have hWeff_k3 : (nd.W_eff : ℝ) ≤ 125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
    have hm := Nat.div_mul_le_self (125 * k ^ 3) (n ^ 2)
    have hnat : nd.W_eff * n ^ 2 ≤ 125 * k ^ 3 := by
      have := nd.hWeff_le_bound
      nlinarith only [this, hm]
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
  have hlog_ge6 : (6 : ℝ) ≤ Real.log (n : ℝ) := by
    have h8192 : (8192 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8192 ≤ n)
    have hlog2 : (0.6 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hl8 : Real.log 8192 = 13 * Real.log 2 := by
      rw [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num, Real.log_pow]; ring
    have hle := Real.log_le_log (by norm_num) h8192
    linarith only [hle, hl8, hlog2]
  let d₀ : Nat := Nat.ceil (3 * Real.log (n : ℝ)) + 2
  let d : Nat := nd.W_eff * d₀
  have hd0_le : (d₀ : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.log (n : ℝ) by linarith only [hlog_ge6])
    dsimp only [d₀]; push_cast; linarith only [hceil, hlog_ge6]
  have hd_le_real : (d : ℝ) ≤ 4 * (nd.W_eff : ℝ) * Real.log (n : ℝ) := by
    dsimp only [d]; push_cast
    exact le_trans (mul_le_mul_of_nonneg_left hd0_le (by positivity)) (by ring_nf; rfl)
  suffices hmain : kp17WalkConst14 * (n : ℝ) ^ 7 ≤
      (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 by
    refine ⟨hmain, le_trans hmain ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hW_le_W 3) (by positivity)) (by positivity)
  by_cases hd_small : 250 * k ^ 2 * d ≤ n ^ 2
  · have hwalk := walk_antichain_expectation_lb hn hk hk400 hW1 C hC hW hd_small
    let M_hits : Nat := Nat.ceil
      (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) + 2)
    let f : Nat := nd.W_eff * M_hits
    have hM_le : (M_hits : ℝ) ≤
        93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) + 3 := by
      have h2k : (1 : ℝ) ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith only [this]
      have hnn : 0 ≤ 93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (2 * (k : ℝ)) + 2 := by
        have := Real.log_nonneg h2k; positivity
      have hc := Nat.ceil_lt_add_one hnn
      dsimp only [M_hits] at hc ⊢; linarith only [hc]
    have hlog2k_le : Real.log (2 * (k : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ n))
    have hf_d_le : (f : ℝ) + (d : ℝ) + 1 ≤
        (nd.W_eff : ℝ) * (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + 6 * Real.log (n : ℝ)) := by
      have hf_eq : (f : ℝ) = (nd.W_eff : ℝ) * (M_hits : ℝ) := by dsimp only [f]; push_cast; ring
      have h1_le_W : (1 : ℝ) ≤ (nd.W_eff : ℝ) * (Real.log (n : ℝ) / 6) := by
        have : 1 ≤ Real.log (n : ℝ) / 6 := by linarith only [hlog_ge6]
        nlinarith only [this, hW_pos]
      calc (f : ℝ) + (d : ℝ) + 1
          ≤ (nd.W_eff : ℝ) * (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 +
              Real.log (n : ℝ) + 3) + 4 * (nd.W_eff : ℝ) * Real.log (n : ℝ) + 1 := by
                have hM_le2 : (M_hits : ℝ) ≤
                    93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + Real.log (n : ℝ) + 3 := by
                  linarith only [hM_le, hlog2k_le]
                have hmW := mul_le_mul_of_nonneg_left hM_le2 (by positivity : 0 ≤ (nd.W_eff : ℝ))
                rw [hf_eq]
                linarith only [hmW, hd_le_real]
        _ ≤ (nd.W_eff : ℝ) * (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 +
              Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ)) +
              4 * (nd.W_eff : ℝ) * Real.log (n : ℝ) + (nd.W_eff : ℝ) * (Real.log (n : ℝ) / 6) := by
                have h3 : (3 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by linarith only [hlog_ge6]
                have hm3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (nd.W_eff : ℝ))
                linarith only [hm3, h1_le_W]
        _ ≤ (nd.W_eff : ℝ) * (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + 6 * Real.log (n : ℝ)) := by
                have : 0 ≤ (nd.W_eff : ℝ) * Real.log (n : ℝ) := by positivity
                nlinarith only [this]
    have hsplit : (n : ℝ) ^ 3 ≤
        1800 * 93750 * (k : ℝ) ^ 4 * (d : ℝ) ^ 2 * (nd.W_eff : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 +
        1800 * 24 * (k : ℝ) ^ 4 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : 1800 * (k : ℝ) ^ 4 * (d : ℝ) * ((f : ℝ) + (d : ℝ) + 1) ≤
          1800 * (k : ℝ) ^ 4 * (d : ℝ) *
            ((nd.W_eff : ℝ) * (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + 6 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hf_d_le (by positivity)
      have h2 : 1800 * (k : ℝ) ^ 4 * (d : ℝ) * ((nd.W_eff : ℝ) * (6 * Real.log (n : ℝ))) ≤
          1800 * (k : ℝ) ^ 4 * (4 * (nd.W_eff : ℝ) * Real.log (n : ℝ)) *
            ((nd.W_eff : ℝ) * (6 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_real (by positivity))
          (by positivity)
      have hwalk' : (n : ℝ) ^ 3 ≤ 1800 * (k : ℝ) ^ 4 * (d : ℝ) * ((f : ℝ) + (d : ℝ) + 1) := hwalk
      have hr1 : 1800 * (k : ℝ) ^ 4 * (d : ℝ) *
          ((nd.W_eff : ℝ) * (93750 * (d : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 + 6 * Real.log (n : ℝ))) =
          1800 * 93750 * (k : ℝ) ^ 4 * (d : ℝ) ^ 2 * (nd.W_eff : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4 +
          1800 * (k : ℝ) ^ 4 * (d : ℝ) * ((nd.W_eff : ℝ) * (6 * Real.log (n : ℝ))) := by ring
      have hr2 : 1800 * (k : ℝ) ^ 4 * (4 * (nd.W_eff : ℝ) * Real.log (n : ℝ)) *
            ((nd.W_eff : ℝ) * (6 * Real.log (n : ℝ))) =
          1800 * 24 * (k : ℝ) ^ 4 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
      linarith only [hwalk', h1, h2, hr1, hr2]
    rcases le_or_gt ((n : ℝ) ^ 3 / 2)
        (1800 * 93750 * (k : ℝ) ^ 4 * (d : ℝ) ^ 2 * (nd.W_eff : ℝ) * (k : ℝ) ^ 6 / (n : ℝ) ^ 4) with
        ht1 | ht1
    · have hd_sq : (d : ℝ) ^ 2 ≤ 16 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hd_le_real 2
        linarith only [hsq, show (4 * (nd.W_eff : ℝ) * Real.log (n : ℝ)) ^ 2 =
          16 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 by ring]
      have hterm1 : (n : ℝ) ^ 3 / 2 ≤
          2700000000 * (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 4 := by
        have hnum := mul_le_mul_of_nonneg_left hd_sq (show 0 ≤ 1800 * 93750 * (k : ℝ) ^ 4 *
          (nd.W_eff : ℝ) * (k : ℝ) ^ 6 by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ (n : ℝ) ^ 4 by positivity)
        have hrel : 1800 * 93750 * (k : ℝ) ^ 4 * (16 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) *
            (nd.W_eff : ℝ) * (k : ℝ) ^ 6 =
            2700000000 * (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 := by ring
        calc (n : ℝ) ^ 3 / 2
            ≤ _ := ht1
          _ = (1800 * 93750 * (k : ℝ) ^ 4 * (nd.W_eff : ℝ) * (k : ℝ) ^ 6 * (d : ℝ) ^ 2) /
                (n : ℝ) ^ 4 := by ring
          _ ≤ (1800 * 93750 * (k : ℝ) ^ 4 * (nd.W_eff : ℝ) * (k : ℝ) ^ 6 *
                (16 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) / (n : ℝ) ^ 4 := hdiv
          _ = _ := by ring
      rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hterm1
      have hfin : (n : ℝ) ^ 7 ≤
          5400000000 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) := by
        linarith only [hterm1]
      dsimp only [kp17WalkConst14]
      rw [one_div, inv_mul_le_iff₀ (by norm_num)]
      linarith only [hfin, show (0 : ℝ) ≤ (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 by
        positivity]
    · have ht2 : (n : ℝ) ^ 3 / 2 ≤
          1800 * 24 * (k : ℝ) ^ 4 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        linarith only [hsplit, ht1]
      have hn3_b : (n : ℝ) ^ 3 ≤ 86400 * ((k : ℝ) ^ 4 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
        linarith only [ht2]
      have hpow9 := pow_le_pow_left₀ (by positivity) hn3_b 9
      have hnk3_r : (n : ℝ) ^ 2 / 125 ≤ (k : ℝ) ^ 3 := by
        rw [div_le_iff₀ (by norm_num)]
        have : (n : ℝ) ^ 2 ≤ 125 * (k : ℝ) ^ 3 := by exact_mod_cast hnk3
        linarith only [this]
      have hpow8 : ((n : ℝ) ^ 2 / 125) ^ 8 ≤ ((k : ℝ) ^ 3) ^ 8 :=
        pow_le_pow_left₀ (by positivity) hnk3_r 8
      have hmul89 : ((n : ℝ) ^ 3) ^ 9 * ((n : ℝ) ^ 2 / 125) ^ 8 ≤
          (86400 * ((k : ℝ) ^ 4 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) ^ 9 * ((k : ℝ) ^ 3) ^ 8 :=
        mul_le_mul hpow9 hpow8 (by positivity) (by positivity)
      have hl6 := log_pow6_le (show 1 ≤ n by omega)
      have hident_lhs : ((n : ℝ) ^ 3) ^ 9 * ((n : ℝ) ^ 2 / 125) ^ 8 = (n : ℝ) ^ 43 / 125 ^ 8 := by
        ring
      have hident_rhs : (86400 * ((k : ℝ) ^ 4 * (nd.W_eff : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) ^ 9 *
            ((k : ℝ) ^ 3) ^ 8 =
          86400 ^ 9 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 *
            (Real.log (n : ℝ)) ^ 6 := by
        ring
      rw [hident_lhs, hident_rhs] at hmul89
      have hrhs_le : 86400 ^ 9 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 *
            (Real.log (n : ℝ)) ^ 6 ≤
          86400 ^ 9 * 6 ^ 6 * (n : ℝ) *
            ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 := by
        have hm := mul_le_mul_of_nonneg_left hl6 (show 0 ≤ 86400 ^ 9 *
          ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 by positivity)
        linarith only [hm]
      have hcomb42 : (n : ℝ) ^ 43 / 125 ^ 8 ≤
          86400 ^ 9 * 6 ^ 6 * (n : ℝ) *
            ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 :=
        le_trans hmul89 hrhs_le
      have hn42 : ((n : ℝ) ^ 7) ^ 6 ≤
          (125 ^ 8 * 86400 ^ 9 * 6 ^ 6) *
            ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 := by
        have hmul_n : (n : ℝ) * ((n : ℝ) ^ 7) ^ 6 = (n : ℝ) ^ 43 := by ring
        have hc : (n : ℝ) * (((n : ℝ) ^ 7) ^ 6) ≤ (n : ℝ) * ((125 ^ 8 * 86400 ^ 9 * 6 ^ 6) *
            ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6) := by
          rw [hmul_n]
          rw [div_le_iff₀ (by norm_num)] at hcomb42
          linarith only [hcomb42]
        exact le_of_mul_le_mul_left hc hn_pos
      have hpow6_le : (kp17WalkConst14 * (n : ℝ) ^ 7) ^ 6 ≤
          ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 := by
        dsimp only [kp17WalkConst14]
        calc ((1 / 10 ^ 30 : ℝ) * (n : ℝ) ^ 7) ^ 6
            = (1 / 10 ^ 180 : ℝ) * ((n : ℝ) ^ 7) ^ 6 := by ring
          _ ≤ (1 / 10 ^ 180 : ℝ) * ((125 ^ 8 * 86400 ^ 9 * 6 ^ 6) *
                ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6) :=
                mul_le_mul_of_nonneg_left hn42 (by norm_num)
          _ ≤ 1 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 := by
                have hc : (1 / 10 ^ 180 : ℝ) * (125 ^ 8 * 86400 ^ 9 * 6 ^ 6) ≤ 1 := by norm_num
                have hr_nn : 0 ≤ ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 := by
                  positivity
                calc (1 / 10 ^ 180 : ℝ) * ((125 ^ 8 * 86400 ^ 9 * 6 ^ 6) *
                        ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6)
                    = ((1 / 10 ^ 180 : ℝ) * (125 ^ 8 * 86400 ^ 9 * 6 ^ 6)) *
                        ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 := by ring
                  _ ≤ 1 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ^ 6 :=
                        mul_le_mul_of_nonneg_right hc hr_nn
          _ = _ := one_mul _
      exact (pow_le_pow_iff_left₀ (by dsimp only [kp17WalkConst14]; positivity) (by positivity)
        (by norm_num)).mp hpow6_le
  · have hd_big : n ^ 2 < 250 * k ^ 2 * d := by omega
    have hbig_r : (n : ℝ) ^ 2 < 250 * (k : ℝ) ^ 2 * (d : ℝ) := by exact_mod_cast hd_big
    have hk2W : (n : ℝ) ^ 2 < 1000 * (k : ℝ) ^ 2 * (nd.W_eff : ℝ) * Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hd_le_real (show 0 ≤ 250 * (k : ℝ) ^ 2 by positivity)
      linarith only [hbig_r, hm]
    have hk5 : (n : ℝ) ^ 4 < 125000 * (k : ℝ) ^ 5 * Real.log (n : ℝ) := by
      have hm : 1000 * (k : ℝ) ^ 2 * (nd.W_eff : ℝ) * Real.log (n : ℝ) ≤
          1000 * (k : ℝ) ^ 2 * (125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) * Real.log (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hWeff_k3 (by positivity))
          (by linarith only [hlog_ge6])
      calc (n : ℝ) ^ 4
          = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
        _ < (n : ℝ) ^ 2 * (1000 * (k : ℝ) ^ 2 * (nd.W_eff : ℝ) * Real.log (n : ℝ)) :=
              mul_lt_mul_of_pos_left hk2W (by positivity)
        _ ≤ (n : ℝ) ^ 2 * (1000 * (k : ℝ) ^ 2 * (125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) *
              Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 125000 * (k : ℝ) ^ 5 * Real.log (n : ℝ) := by field_simp [hn_pos.ne']; norm_num
    have hk4 : (n : ℝ) ^ 3 < 125000 * (k : ℝ) ^ 4 * Real.log (n : ℝ) := by
      have hmul : (k : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        have : (k : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hk_le_n (by positivity)
        linarith only [this]
      have h1 : (k : ℝ) * (n : ℝ) ^ 3 < (k : ℝ) * (125000 * (k : ℝ) ^ 4 * Real.log (n : ℝ)) := by
        have hk5' : (n : ℝ) ^ 4 < (k : ℝ) * (125000 * (k : ℝ) ^ 4 * Real.log (n : ℝ)) := by
          linarith only [hk5]
        linarith only [hmul, hk5']
      exact lt_of_mul_lt_mul_left h1 hk_pos.le
    have hcube : ((n : ℝ) ^ 2) ^ 3 < (1000 * (k : ℝ) ^ 2 * (nd.W_eff : ℝ) * Real.log (n : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hk2W (by positivity) (by norm_num)
    have hprod9 := mul_lt_mul' hcube.le hk4 (by positivity) (by positivity)
    have hhl2 := log_pow2_le (show 1 ≤ n by omega)
    have hn9 : (n : ℝ) ^ 9 <
        5 * 10 ^ 14 * (n : ℝ) * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) := by
      have h9a : (n : ℝ) ^ 9 <
          125000 * 1000 ^ 3 * (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 4 := by
        linarith only [hprod9]
      have h9b : 125000 * 1000 ^ 3 * (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 4 ≤
          125000 * 1000 ^ 3 * 4 * (n : ℝ) *
            ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hhl2 (show 0 ≤ 125000 * 1000 ^ 3 *
          (k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 by positivity)
        linarith only [hm]
      linarith only [h9a, h9b]
    have hn8 : (n : ℝ) ^ 8 ≤
        5 * 10 ^ 14 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) := by
      have hc : (n : ℝ) * (n : ℝ) ^ 8 <
          (n : ℝ) * (5 * 10 ^ 14 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2)) := by
        linarith only [hn9]
      exact (lt_of_mul_lt_mul_left hc hn_pos.le).le
    have hn7_le_8 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 8 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact pow_le_pow_right₀ hn1 (by omega)
    dsimp only [kp17WalkConst14]
    rw [one_div, inv_mul_le_iff₀ (by norm_num)]
    have : 5 * 10 ^ 14 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) ≤
        10 ^ 30 * ((k : ℝ) ^ 10 * (nd.W_eff : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hn7_le_8, hn8, this]

/-- **KP17 Theorem 14 (Bounded-Weight Deterministic Depth-2 Lower Bound):**
For every `2 ≤ n`, `1 ≤ W`, and every `MajDepth2 n k` circuit `C` computing `majN n` on all
inputs with bottom variable weights at most `W`,
`kp17WalkConst14 * n^7 ≤ k^{10} * W^3 * (log n)^2`. -/
theorem theorem14_majDepth2_boundedWeight_lb {n k W : Nat} (hn : 2 ≤ n) (hW1 : 1 ≤ W)
    (C : MajDepth2 n k) (hC : ∀ A : Assign n, C.eval A = majN n A)
    (hW : C.maxBottomWeight ≤ W) :
    kp17WalkConst14 * (n : ℝ) ^ 7 ≤ (k : ℝ) ^ 10 * (W : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 := by
  have hk : 1 ≤ k := k_pos_of_computes_majN (by omega) C hC
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hW_r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hlog2 := log_two_ge_half hn
  by_cases hn_sm : n < 10000
  · have hn_r : (n : ℝ) ≤ 10000 := by exact_mod_cast (by omega : n ≤ 10000)
    have hn7 : (n : ℝ) ^ 7 ≤ 10000 ^ 7 := pow_le_pow_left₀ (by positivity) hn_r 7
    have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog2]
    have hkw : (1 : ℝ) ≤ (k : ℝ) ^ 10 * (W : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 10 := one_le_pow₀ hk_r
      have h2 : (1 : ℝ) ≤ (W : ℝ) ^ 3 := one_le_pow₀ hW_r
      nlinarith only [h1, h2]
    dsimp only [kp17WalkConst14]
    calc (1 / 10 ^ 30 : ℝ) * (n : ℝ) ^ 7
        ≤ (1 / 10 ^ 30 : ℝ) * 10000 ^ 7 := mul_le_mul_of_nonneg_left hn7 (by norm_num)
      _ ≤ 1 * (1 / 4 : ℝ) := by norm_num
      _ ≤ ((k : ℝ) ^ 10 * (W : ℝ) ^ 3) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul hkw hlog_sq (by positivity) (by positivity)
      _ = _ := by ring
  · have hn_big : 10000 ≤ n := by omega
    by_cases hk400 : 400 * k ≤ n
    · exact (theorem14_effective_lb hn_big hk hk400 hW1 C hC hW).2
    · have hk_gt : n ≤ 400 * k := by omega
      have hn_r : (n : ℝ) ≤ 400 * (k : ℝ) := by exact_mod_cast hk_gt
      have hn7 : (n : ℝ) ^ 7 ≤ (400 * (k : ℝ)) ^ 7 := pow_le_pow_left₀ (by positivity) hn_r 7
      have hk7_10 : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ hk_r (by omega)
      have hW3 : (1 : ℝ) ≤ (W : ℝ) ^ 3 := one_le_pow₀ hW_r
      have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog2]
      dsimp only [kp17WalkConst14]
      calc (1 / 10 ^ 30 : ℝ) * (n : ℝ) ^ 7
          ≤ (1 / 10 ^ 30 : ℝ) * (400 * (k : ℝ)) ^ 7 := mul_le_mul_of_nonneg_left hn7 (by norm_num)
        _ = (400 ^ 7 / 10 ^ 30 : ℝ) * (k : ℝ) ^ 7 := by ring
        _ ≤ (1 / 4 : ℝ) * (k : ℝ) ^ 10 := mul_le_mul (by norm_num) hk7_10 (by positivity) (by norm_num)
        _ = (1 / 4 : ℝ) * ((k : ℝ) ^ 10 * 1) := by ring
        _ ≤ (Real.log (n : ℝ)) ^ 2 * ((k : ℝ) ^ 10 * (W : ℝ) ^ 3) :=
              mul_le_mul hlog_sq (mul_le_mul_of_nonneg_left hW3 (by positivity))
                (by positivity) (by positivity)
        _ = _ := by ring

/-- **KP17 Theorem 14 (`rpow` Form):** Under the same hypotheses (`2 ≤ n`, `1 ≤ W`),
`k ≥ kp17WalkConst14Rpow * n^{7/10} * (log n)^{-1/5} * W^{-3/10}`. -/
theorem theorem14_majDepth2_boundedWeight_rpow_lb {n k W : Nat} (hn : 2 ≤ n) (hW1 : 1 ≤ W)
    (C : MajDepth2 n k) (hC : ∀ A : Assign n, C.eval A = majN n A)
    (hW : C.maxBottomWeight ≤ W) :
    kp17WalkConst14Rpow * (n : ℝ) ^ ((7 : ℝ) / 10) * (Real.log (n : ℝ)) ^ (-(1 : ℝ) / 5) *
      (W : ℝ) ^ (-(3 : ℝ) / 10) ≤ (k : ℝ) := by
  have h14 := theorem14_majDepth2_boundedWeight_lb hn hW1 C hC hW
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hl_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (log_two_ge_half hn)
  have hdiv : kp17WalkConst14 * (n : ℝ) ^ 7 * (Real.log (n : ℝ)) ^ (-2 : ℝ) *
      (W : ℝ) ^ (-3 : ℝ) ≤ (k : ℝ) ^ 10 := by
    rw [Real.rpow_neg hl_pos.le, Real.rpow_neg hW_pos.le, Real.rpow_ofNat, Real.rpow_ofNat]
    have hpos : 0 < (W : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 := by positivity
    have hdiv' := div_le_div_of_nonneg_right h14 hpos.le
    calc kp17WalkConst14 * (n : ℝ) ^ 7 * ((Real.log (n : ℝ)) ^ 2)⁻¹ * ((W : ℝ) ^ 3)⁻¹
        = (kp17WalkConst14 * (n : ℝ) ^ 7) / ((W : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) := by
            field_simp [hl_pos.ne', hW_pos.ne']
      _ ≤ ((k : ℝ) ^ 10 * (W : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) /
            ((W : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2) := hdiv'
      _ = (k : ℝ) ^ 10 := by field_simp [hl_pos.ne', hW_pos.ne']
  have hrpow := Real.rpow_le_rpow (by dsimp only [kp17WalkConst14]; positivity) hdiv
    (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have hr_lhs : (kp17WalkConst14 * (n : ℝ) ^ 7 * (Real.log (n : ℝ)) ^ (-2 : ℝ) *
      (W : ℝ) ^ (-3 : ℝ)) ^ ((1 : ℝ) / 10) =
      kp17WalkConst14Rpow * (n : ℝ) ^ ((7 : ℝ) / 10) * (Real.log (n : ℝ)) ^ (-(1 : ℝ) / 5) *
        (W : ℝ) ^ (-(3 : ℝ) / 10) := by
    rw [Real.mul_rpow (by dsimp only [kp17WalkConst14]; positivity) (by positivity),
        Real.mul_rpow (by dsimp only [kp17WalkConst14]; positivity) (by positivity),
        Real.mul_rpow (by dsimp only [kp17WalkConst14]; positivity) (by positivity),
        ← Real.rpow_natCast (n : ℝ) 7, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul hl_pos.le, ← Real.rpow_mul hW_pos.le]
    have hc : kp17WalkConst14 ^ ((1 : ℝ) / 10) = kp17WalkConst14Rpow := by
      dsimp only [kp17WalkConst14, kp17WalkConst14Rpow]
      rw [show (1 / 10 ^ 30 : ℝ) = (1 / 10 ^ 3 : ℝ) ^ (10 : Nat) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hc]; norm_num
  have hr_rhs : ((k : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  linarith only [hrpow, hr_lhs, hr_rhs]

/-- **KP17 Theorem 13 (General Unbounded-Weight Depth-2 Lower Bound):**
For every `2 ≤ n` and every `MajDepth2 n k` circuit `C` computing `majN n` on all inputs
(without any restriction on gate weights), `kp17WalkConst13 * n^{13} ≤ k^{19} * (log n)^2`. -/
theorem theorem13_majDepth2_det_lb {n k : Nat} (hn : 2 ≤ n) (C : MajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) :
    kp17WalkConst13 * (n : ℝ) ^ 13 ≤ (k : ℝ) ^ 19 * (Real.log (n : ℝ)) ^ 2 := by
  have hk : 1 ≤ k := k_pos_of_computes_majN (by omega) C hC
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2 := log_two_ge_half hn
  by_cases hn_sm : n < 10000
  · have hn_r : (n : ℝ) ≤ 10000 := by exact_mod_cast (by omega : n ≤ 10000)
    have hn13 : (n : ℝ) ^ 13 ≤ 10000 ^ 13 := pow_le_pow_left₀ (by positivity) hn_r 13
    have hk19 : (1 : ℝ) ≤ (k : ℝ) ^ 19 := one_le_pow₀ hk_r
    have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog2]
    dsimp only [kp17WalkConst13]
    calc (1 / 10 ^ 60 : ℝ) * (n : ℝ) ^ 13
        ≤ (1 / 10 ^ 60 : ℝ) * 10000 ^ 13 := mul_le_mul_of_nonneg_left hn13 (by norm_num)
      _ ≤ 1 * (1 / 4 : ℝ) := by norm_num
      _ ≤ (k : ℝ) ^ 19 * (Real.log (n : ℝ)) ^ 2 := mul_le_mul hk19 hlog_sq (by positivity) (by positivity)
  · have hn_big : 10000 ≤ n := by omega
    by_cases hk400 : 400 * k ≤ n
    · let W := max C.maxBottomWeight 1
      have hW1 : 1 ≤ W := le_max_right _ _
      have hW : C.maxBottomWeight ≤ W := le_max_left _ _
      have heff := (theorem14_effective_lb hn_big hk hk400 hW1 C hC hW).1
      let nd := normalizeFormula (by omega) hk hk400 hW1 C hC hW
      have hWeff_b : (nd.W_eff : ℝ) ≤ 125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
        have hm := Nat.div_mul_le_self (125 * k ^ 3) (n ^ 2)
        have hnat : nd.W_eff * n ^ 2 ≤ 125 * k ^ 3 := by
          have := nd.hWeff_le_bound; nlinarith only [this, hm]
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast hnat
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have heff' : kp17WalkConst14 * (n : ℝ) ^ 7 ≤
          (k : ℝ) ^ 10 * (125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) ^ 3 * (Real.log (n : ℝ)) ^ 2 :=
        le_trans heff (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hWeff_b 3) (by positivity)) (by positivity))
      have hmul_n6 := mul_le_mul_of_nonneg_right heff' (show 0 ≤ (n : ℝ) ^ 6 by positivity)
      have hsimp_r : ((k : ℝ) ^ 10 * (125 * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) ^ 3 * (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ 6 = 125 ^ 3 * ((k : ℝ) ^ 19 * (Real.log (n : ℝ)) ^ 2) := by
        field_simp [hn_pos.ne']
      have hn13 : kp17WalkConst14 * (n : ℝ) ^ 13 ≤
          125 ^ 3 * ((k : ℝ) ^ 19 * (Real.log (n : ℝ)) ^ 2) := by
        linarith only [hmul_n6, hsimp_r]
      dsimp only [kp17WalkConst13, kp17WalkConst14] at hn13 ⊢
      have hc : (1 / 10 ^ 60 : ℝ) ≤ (1 / 125 ^ 3 : ℝ) * (1 / 10 ^ 30 : ℝ) := by norm_num
      have hd : (1 / 10 ^ 60 : ℝ) * (n : ℝ) ^ 13 ≤
          (1 / 125 ^ 3 : ℝ) * ((1 / 10 ^ 30 : ℝ) * (n : ℝ) ^ 13) := by
        calc (1 / 10 ^ 60 : ℝ) * (n : ℝ) ^ 13
            ≤ ((1 / 125 ^ 3 : ℝ) * (1 / 10 ^ 30 : ℝ)) * (n : ℝ) ^ 13 :=
                mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring
      linarith only [hd, hn13]
    · have hk_gt : n ≤ 400 * k := by omega
      have hn_r : (n : ℝ) ≤ 400 * (k : ℝ) := by exact_mod_cast hk_gt
      have hn13 : (n : ℝ) ^ 13 ≤ (400 * (k : ℝ)) ^ 13 := pow_le_pow_left₀ (by positivity) hn_r 13
      have hk13_19 : (k : ℝ) ^ 13 ≤ (k : ℝ) ^ 19 := pow_le_pow_right₀ hk_r (by omega)
      have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog2]
      dsimp only [kp17WalkConst13]
      calc (1 / 10 ^ 60 : ℝ) * (n : ℝ) ^ 13
          ≤ (1 / 10 ^ 60 : ℝ) * (400 * (k : ℝ)) ^ 13 :=
              mul_le_mul_of_nonneg_left hn13 (by norm_num)
        _ = (400 ^ 13 / 10 ^ 60 : ℝ) * (k : ℝ) ^ 13 := by ring
        _ ≤ (1 / 4 : ℝ) * (k : ℝ) ^ 19 :=
              mul_le_mul (by norm_num) hk13_19 (by positivity) (by norm_num)
        _ ≤ (Real.log (n : ℝ)) ^ 2 * (k : ℝ) ^ 19 :=
              mul_le_mul_of_nonneg_right hlog_sq (by positivity)
        _ = _ := by ring

/-- **KP17 Theorem 13 (`rpow` Form):** For every `2 ≤ n` and every `MajDepth2 n k` circuit `C`
computing `majN n` on all inputs, `k ≥ kp17WalkConst13Rpow * n^{13/19} * (log n)^{-2/19}`. -/
theorem theorem13_majDepth2_det_rpow_lb {n k : Nat} (hn : 2 ≤ n) (C : MajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) :
    kp17WalkConst13Rpow * (n : ℝ) ^ ((13 : ℝ) / 19) * (Real.log (n : ℝ)) ^ (-(2 : ℝ) / 19) ≤
      (k : ℝ) := by
  have h13 := theorem13_majDepth2_det_lb hn C hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hl_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (log_two_ge_half hn)
  have hdiv : kp17WalkConst13 * (n : ℝ) ^ 13 * (Real.log (n : ℝ)) ^ (-2 : ℝ) ≤ (k : ℝ) ^ 19 := by
    rw [Real.rpow_neg hl_pos.le, Real.rpow_ofNat]
    have hpos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
    have hdiv' := div_le_div_of_nonneg_right h13 hpos.le
    calc kp17WalkConst13 * (n : ℝ) ^ 13 * ((Real.log (n : ℝ)) ^ 2)⁻¹
        = (kp17WalkConst13 * (n : ℝ) ^ 13) / (Real.log (n : ℝ)) ^ 2 := by
            field_simp [hl_pos.ne']
      _ ≤ ((k : ℝ) ^ 19 * (Real.log (n : ℝ)) ^ 2) / (Real.log (n : ℝ)) ^ 2 := hdiv'
      _ = (k : ℝ) ^ 19 := by field_simp [hl_pos.ne']
  have hrpow := Real.rpow_le_rpow (by dsimp only [kp17WalkConst13]; positivity) hdiv
    (show (0 : ℝ) ≤ 1 / 19 by norm_num)
  have hkc_le : kp17WalkConst13Rpow ^ (19 : Nat) ≤ kp17WalkConst13 := by
    dsimp only [kp17WalkConst13Rpow, kp17WalkConst13]; norm_num
  have hpow19_r : kp17WalkConst13Rpow ≤ kp17WalkConst13 ^ ((1 : ℝ) / 19) := by
    have h1 := Real.rpow_le_rpow (by dsimp only [kp17WalkConst13Rpow]; positivity) hkc_le
      (show (0 : ℝ) ≤ 1 / 19 by norm_num)
    have h2 : (kp17WalkConst13Rpow ^ (19 : Nat)) ^ ((1 : ℝ) / 19) = kp17WalkConst13Rpow := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by dsimp only [kp17WalkConst13Rpow]; positivity)]
      norm_num
    linarith only [h1, h2]
  have hr_lhs : kp17WalkConst13Rpow * (n : ℝ) ^ ((13 : ℝ) / 19) *
      (Real.log (n : ℝ)) ^ (-(2 : ℝ) / 19) ≤
      (kp17WalkConst13 * (n : ℝ) ^ 13 * (Real.log (n : ℝ)) ^ (-2 : ℝ)) ^ ((1 : ℝ) / 19) := by
    rw [Real.mul_rpow (by dsimp only [kp17WalkConst13]; positivity) (by positivity),
        Real.mul_rpow (by dsimp only [kp17WalkConst13]; positivity) (by positivity),
        ← Real.rpow_natCast (n : ℝ) 13, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hl_pos.le]
    have hmul := mul_le_mul_of_nonneg_right hpow19_r
      (show 0 ≤ (n : ℝ) ^ ((13 : ℝ) / 19) * (Real.log (n : ℝ)) ^ (-(2 : ℝ) / 19) by positivity)
    linarith only [hmul, show ((13 : ℝ) * (1 / 19)) = (13 : ℝ) / 19 by ring,
      show ((-2 : ℝ) * (1 / 19)) = -(2 : ℝ) / 19 by ring]
  have hr_rhs : ((k : ℝ) ^ 19) ^ ((1 : ℝ) / 19) = (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  linarith only [hrpow, hr_lhs, hr_rhs]

/-- **KP17 Corollary 15 (Unweighted Deterministic Depth-2 Lower Bound):**
For every `2 ≤ n` and every `MajDepth2 n k` circuit `C` computing `majN n` on all inputs where
each input variable occurs in each bottom gate with weight at most `1` (`C.maxBottomWeight ≤ 1`),
`kp17WalkConst14 * n^7 ≤ k^{10} * (log n)^2`. -/
theorem corollary15_majDepth2_unweighted_lb {n k : Nat} (hn : 2 ≤ n) (C : MajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) (hUnw : C.maxBottomWeight ≤ 1) :
    kp17WalkConst14 * (n : ℝ) ^ 7 ≤ (k : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 2 := by
  have h14 := theorem14_majDepth2_boundedWeight_lb hn (by omega : 1 ≤ 1) C hC hUnw
  simpa using h14

/-- **KP17 Corollary 15 (`rpow` Form):** Under the same hypotheses (`2 ≤ n`, `C.maxBottomWeight ≤ 1`),
`k ≥ kp17WalkConst14Rpow * n^{7/10} * (log n)^{-1/5}`. -/
theorem corollary15_majDepth2_unweighted_rpow_lb {n k : Nat} (hn : 2 ≤ n) (C : MajDepth2 n k)
    (hC : ∀ A : Assign n, C.eval A = majN n A) (hUnw : C.maxBottomWeight ≤ 1) :
    kp17WalkConst14Rpow * (n : ℝ) ^ ((7 : ℝ) / 10) * (Real.log (n : ℝ)) ^ (-(1 : ℝ) / 5) ≤
      (k : ℝ) := by
  have h14 := theorem14_majDepth2_boundedWeight_rpow_lb hn (by omega : 1 ≤ 1) C hC hUnw
  simpa using h14

end MainLowerBounds

end PNP.KP17DepthThreeWalkTheorem



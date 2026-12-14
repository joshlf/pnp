/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import PNP.IOO21ShiftResPrelimCore
import PNP.Urquhart87TseitinExpResLBTheorem

/-!
# Itsykson-Okhotin-Oparin (2021) Exponential Lower Bounds, Separation, and Theorem 24

Formalizes Dmitry Itsykson, Alexander Okhotin, and Vsevolod Oparin, *Computational and proof
complexity of partial string avoidability* (MFCS 2016 `doi:10.4230/LIPIcs.MFCS.2016.51`; ECCC
TR20-067 `https://eccc.weizmann.ac.il/report/2020/067/`; ACM Trans. Comput. Theory 13(1):1-25,
2021, `doi:10.1145/3442365`), strictly scoped to Sections 4.1, 4.2, and 5.1 (Theorem 24 only;
no Corollaries 25-26):

1. **Section 1 (Lemmas 19 & 20):** `ioo21_lemma19_single_clause` with the `[IOO21-P1-1]` carry
   repair (bit `i + 1`, `n - k - 2`, plus negative control `ioo21_p1_1_carry_next_bit_necessary`),
   and `ioo21_lemma20_wn_sep_linear_refutation` (`<= 480 * n + 639`).
2. **Section 2 (Claim 23 & Theorem 21 UB):** `psiShiftCNF`, `ioo21_claim23_sep_doubling`
   (`4 + 20 * n`), and `ioo21_theorem21_shift_res_poly_ub` (`O(n^2)`, `[IOO21-E3, E4]`).
3. **Section 3 (Lemma 22 & Theorem 21 LB):** `ioo21_lemma22_small_subset_sat` (`[LEM22-N4]`),
   `ioo21_theorem21_classical_res_exp_lb`, and `ioo21_theorem21_exponential_separation`.
4. **Section 4 (Weakening-Elimination & Corollary 18):** `wResProof_to_urquhart_resProof`
   (`size_no_weak <= size_weak`) and `ioo21_corollary18_urquhart87_shift_res_exp_lb` via
   `PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_infinite_hard_cnf_family`.
5. **Section 5 (Theorem 24):** `RefutCalculus`, `PiProof`, `ShiftPiProof`,
   `ioo21_theorem24_general_shift_pi_lb`, `ioo21_lemma22_general_calculus_lb`, and the
   non-vacuity instantiation `resRefutCalculus` + `ioo21_theorem24_res_urquhart_instance`.
-/

set_option autoImplicit false

namespace PNP.IOO21ShiftResLowerBoundTheorem

open PNP.IOO21ShiftResPrelimCore

private theorem bool_ne_trans_eq (x y z : Bool) : x ≠ y → y ≠ z → x = z := by
  cases x <;> cases y <;> cases z <;> decide

private theorem bool_carry_group2 (x1 y1 z1 x0 y0 z0 : Bool) :
    x1 ≠ y1 → y1 ≠ z1 →
    (x0 ≠ y0 ↔ x1 = true ∧ y1 = false) →
    (y0 ≠ z0 ↔ y1 = true ∧ z1 = false) →
    x0 ≠ z0 := by
  cases x1 <;> cases y1 <;> cases z1 <;> cases x0 <;> cases y0 <;> cases z0 <;> decide

private theorem bool_carry_group3 (xj yj zj xp yp zp : Bool) :
    ¬ (xj ≠ yj ∧ yj ≠ zj) →
    (xp ≠ yp ↔ xj = true ∧ yj = false) →
    (yp ≠ zp ↔ yj = true ∧ zj = false) →
    (xp ≠ zp ↔ xj = true ∧ zj = false) := by
  cases xj <;> cases yj <;> cases zj <;> cases xp <;> cases yp <;> cases zp <;> decide

private theorem shiftClause_insert (d : ℤ) (l : SLit ℤ) (C : SClause ℤ) :
    shiftClause d (insert l C) = insert ⟨l.var + d, l.pol⟩ (shiftClause d C) := by
  ext x; simp only [shiftClause, mem_mapClause, Finset.mem_insert]
  exact ⟨fun ⟨a, ha, h⟩ => ha.elim (fun h1 => Or.inl (by subst h1; exact h.symm))
      (fun h2 => Or.inr ⟨a, h2, h⟩),
    fun h => h.elim (fun h1 => ⟨l, Or.inl rfl, h1.symm⟩) (fun ⟨a, ha, h2⟩ => ⟨a, Or.inr ha, h2⟩)⟩

private theorem shiftClause_singleton (d : ℤ) (l : SLit ℤ) :
    shiftClause d ({l} : SClause ℤ) = {⟨l.var + d, l.pol⟩} := by
  ext x; simp only [shiftClause, mem_mapClause, Finset.mem_singleton]
  exact ⟨fun ⟨a, ha, h⟩ => by subst ha; exact h.symm, fun h => ⟨l, rfl, h.symm⟩⟩

private theorem resolve_peel_pos {α : Type} [DecidableEq α] (P Q : SClause α) (v : α)
    (hp : ∀ b : Bool, (⟨v, b⟩ : SLit α) ∉ P) (hq : ∀ b : Bool, (⟨v, b⟩ : SLit α) ∉ Q) :
    P ∪ Q = ((insert ⟨v, true⟩ Q).erase ⟨v, true⟩) ∪ ((P ∪ {⟨v, false⟩}).erase ⟨v, false⟩) := by
  ext l
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inr ⟨fun heq => hp false (heq ▸ h), Or.inl h⟩
    · exact Or.inl ⟨fun heq => hq true (heq ▸ h), Or.inr h⟩
  · rintro (⟨hne, rfl | h⟩ | ⟨hne, h | rfl⟩)
    · exact absurd rfl hne
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd rfl hne

private theorem resolve_peel_neg {α : Type} [DecidableEq α] (P Q : SClause α) (v : α)
    (hp : ∀ b : Bool, (⟨v, b⟩ : SLit α) ∉ P) (hq : ∀ b : Bool, (⟨v, b⟩ : SLit α) ∉ Q) :
    P ∪ Q = ((P ∪ {⟨v, true⟩}).erase ⟨v, true⟩) ∪ ((insert ⟨v, false⟩ Q).erase ⟨v, false⟩) := by
  ext l
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨fun heq => hp true (heq ▸ h), Or.inl h⟩
    · exact Or.inr ⟨fun heq => hq false (heq ▸ h), Or.inr h⟩
  · rintro (⟨hne, h | rfl⟩ | ⟨hne, rfl | h⟩)
    · exact Or.inl h
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr h

/-! ## Section 1: Lemma 19 (`[IOO21-P1-1]`) and Lemma 20 (`Shifts(W_n /\ D_$)`) -/

/-- Combined variable support of three `n`-tuples `x, y, z : Fin n -> alpha`. -/
def varsOf3 {α : Type} [DecidableEq α] (n : ℕ) (x y z : Fin n → α) : Finset α :=
  (Finset.univ.image x) ∪ (Finset.univ.image y) ∪ (Finset.univ.image z)

/-- Helper: every clause of `eqClauses u v` is non-tautological when `u != v`. -/
private theorem eqClauses_not_isTaut {α : Type} [DecidableEq α] {u v : α} (hne : u ≠ v)
    {C : SClause α} (hC : C ∈ eqClauses u v) : ¬ C.IsTaut := by
  simp only [eqClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl <;>
    (rintro ⟨w, h1, h2⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2;
     rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all)

/-- Helper: every clause of `neClauses u v` is non-tautological when `u != v`. -/
private theorem neClauses_not_isTaut {α : Type} [DecidableEq α] {u v : α} (hne : u ≠ v)
    {C : SClause α} (hC : C ∈ neClauses u v) : ¬ C.IsTaut := by
  simp only [neClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl <;>
    (rintro ⟨w, h1, h2⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2;
     rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all)

/-- Helper: every clause of `carryStepClauses u v u' v'` is non-tautological when `u, v, u', v'`
are pairwise distinct. -/
private theorem carryStepClauses_not_isTaut {α : Type} [DecidableEq α] {u v u' v' : α}
    (h12 : u ≠ v) (h13 : u ≠ u') (h14 : u ≠ v') (h23 : v ≠ u') (h24 : v ≠ v') (h34 : u' ≠ v')
    {C : SClause α} (hC : C ∈ carryStepClauses u v u' v') : ¬ C.IsTaut := by
  simp only [carryStepClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rintro ⟨w, ht, hf⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at ht hf;
     rcases ht with h | h | h | h <;> rcases hf with g | g | g | g <;> simp_all)

/-- Helper: `vars` of any clause in `eqClauses u v` equals `{u, v}`. -/
private theorem eqClauses_vars_eq {α : Type} [DecidableEq α] {u v : α}
    {C : SClause α} (hC : C ∈ eqClauses u v) : C.vars = {u, v} := by
  simp only [eqClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl <;> (ext w; simp [SClause.vars])

/-- Helper: `vars` of any clause in `neClauses u v` equals `{u, v}`. -/
private theorem neClauses_vars_eq {α : Type} [DecidableEq α] {u v : α}
    {C : SClause α} (hC : C ∈ neClauses u v) : C.vars = {u, v} := by
  simp only [neClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl <;> (ext w; simp [SClause.vars])

/-- Helper: `vars` of any clause in `carryStepClauses u v u' v'` equals `{u, v, u', v'}`. -/
private theorem carryStepClauses_vars_eq {α : Type} [DecidableEq α] {u v u' v' : α}
    {C : SClause α} (hC : C ∈ carryStepClauses u v u' v') : C.vars = {u, v, u', v'} := by
  simp only [carryStepClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (ext w; simp [SClause.vars])

/-- Helper: every clause of `stepClauses n k hk x y` uses only variables from `x` and `y`. -/
private theorem stepClauses_vars_subset {α : Type} [DecidableEq α] (n k : ℕ) (hk : k < n)
    (x y : Fin n → α) {C : SClause α} (hC : C ∈ stepClauses n k hk x y) :
    C.vars ⊆ Finset.univ.image x ∪ Finset.univ.image y := by
  unfold stepClauses at hC
  rcases Finset.mem_union.mp hC with ha | hb
  · rcases Finset.mem_union.mp ha with ha1 | ha2
    · obtain ⟨j, _, hCe⟩ := Finset.mem_biUnion.mp ha1
      rw [eqClauses_vars_eq hCe]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rw [neClauses_vars_eq ha2]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · obtain ⟨j, _, hCc⟩ := Finset.mem_biUnion.mp hb
    rw [carryStepClauses_vars_eq hCc]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- **`[IOO21-P1-1]` Negative Control:** local `carryStepClauses` at bit `j -> j - 1` for
`(x, y)` and `(y, z)` alone does NOT entail `carryStepClauses` for `(x, z)`: at
`(x_j, y_j, z_j) = (0, 1, 0)` and `(x_{j-1}, y_{j-1}, z_{j-1}) = (0, 0, 1)`, both premises hold
while the target fails, proving that carry propagation from bit `j + 1` (1-based `i + 1`, rather
than the paper's printed `i - 1`) is essential in Lemma 19 item 3. -/
theorem ioo21_p1_1_carry_next_bit_necessary :
    let a : Fin 6 → Bool := fun v => v.val = 1 ∨ v.val = 5
    (∀ C ∈ carryStepClauses (0 : Fin 6) 1 3 4, C.eval a) ∧
    (∀ C ∈ carryStepClauses (1 : Fin 6) 2 4 5, C.eval a) ∧
    ¬ (∀ C ∈ carryStepClauses (0 : Fin 6) 2 3 5, C.eval a) := by
  decide

/-- **IOO21 Lemma 19 (Per-Clause Derivation with `[IOO21-P1-1]` Repair):**
for `k + 1 < n` and pairwise-disjoint injective variable tuples `x, y, z : Fin n -> alpha`,
every clause `C in stepClauses n (k + 1) hk x z` has a Resolution derivation from
`stepClauses n k _ x y \/ stepClauses n k _ y z` of length at most `95` (`3 * 2^5 - 1`) using
only pivots in `varsOf3 n x y z`. -/
theorem ioo21_lemma19_single_clause {α : Type} [DecidableEq α] (n k : ℕ) (hk : k + 1 < n)
    (x y z : Fin n → α)
    (hx : Function.Injective x) (hz : Function.Injective z)
    (hxz : ∀ i j, x i ≠ z j)
    {C : SClause α} (hC : C ∈ stepClauses n (k + 1) hk x z) :
    ∃ d : WResDeriv (↑(stepClauses n k (by omega) x y ∪ stepClauses n k (by omega) y z) :
        Set (SClause α)),
      d.conclusion = C ∧ d.size ≤ 95 ∧ PivotsIn (varsOf3 n x y z) d.steps := by
  let F : Set (SClause α) := ↑(stepClauses n k (by omega) x y ∪ stepClauses n k (by omega) y z)
  have hmem_xy : ∀ A ∈ stepClauses n k (by omega) x y, A ∈ F := fun A hA =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ hA)
  have hmem_yz : ∀ A ∈ stepClauses n k (by omega) y z, A ∈ F := fun A hA =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ hA)
  have hvar_x : ∀ j : Fin n, x j ∈ varsOf3 n x y z := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ j)))
  have hvar_y : ∀ j : Fin n, y j ∈ varsOf3 n x y z := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ j)))
  have hvar_z : ∀ j : Fin n, z j ∈ varsOf3 n x y z := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem z (Finset.mem_univ j))
  -- Helper lifting `PivotsIn S` to `PivotsIn (varsOf3 n x y z)`.
  have lift_piv : ∀ {S : Finset α} (hS : S ⊆ varsOf3 n x y z) (hcard : S.card ≤ 5),
      ¬ C.IsTaut →
      (∀ a : α → Bool, ¬ C.eval a → ∃ A ∈ F, A.vars ⊆ S ∪ C.vars ∧ ¬ A.eval a) →
      ∃ d : WResDeriv F, d.conclusion = C ∧ d.size ≤ 95 ∧ PivotsIn (varsOf3 n x y z) d.steps := by
    intro S hS hcard hnt hent
    obtain ⟨d, hconc, hsz, hpiv⟩ := wResDeriv_of_semantic_entails S C hnt hent
    refine ⟨d, hconc, ?_, fun s hs => ?_⟩
    · have hpow : 2 ^ S.card ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hcard
      omega
    · have hp := hpiv s hs
      cases s with
      | axiom_ _ => trivial
      | weaken _ _ => trivial
      | resolve _ _ v _ => exact hS hp
  have hcex : ∀ {a : α → Bool} {S₀ : Finset (SClause α)} {P : Prop},
      ((∀ A ∈ S₀, A.eval a) ↔ P) → ¬ P → ∃ A ∈ S₀, ¬ A.eval a := by
    intro a S₀ P hiff hnp; by_contra hall; push Not at hall; exact hnp (hiff.mp hall)
  unfold stepClauses at hC
  rcases Finset.mem_union.mp hC with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨j, hjf, hCeq⟩ := Finset.mem_biUnion.mp h1
      have hj : n - (k + 1) ≤ j.val := (Finset.mem_filter.mp hjf).2
      have hnt : ¬ C.IsTaut := eqClauses_not_isTaut (hxz j j) hCeq
      have hCv : C.vars = {x j, z j} := eqClauses_vars_eq hCeq
      refine lift_piv (S := {y j}) (by simp [hvar_y]) (by simp) hnt ?_
      intro a hCf
      have hneq : a (x j) ≠ a (z j) := fun heq =>
        hCf ((eqClauses_eval_iff (x j) (z j) a).mpr heq C hCeq)
      by_cases hjk : n - k ≤ j.val
      · by_cases hxy : a (x j) = a (y j)
        · obtain ⟨A, hA, hAf⟩ := hcex (eqClauses_eval_iff (y j) (z j) a) (fun h => hneq (hxy.trans h))
          refine ⟨A, hmem_yz A (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩, hA⟩))), ?_, hAf⟩
          rw [eqClauses_vars_eq hA, hCv]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
        · obtain ⟨A, hA, hAf⟩ := hcex (eqClauses_eval_iff (x j) (y j) a) hxy
          refine ⟨A, hmem_xy A (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩, hA⟩))), ?_, hAf⟩
          rw [eqClauses_vars_eq hA, hCv]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · have hjeq : j = ⟨n - 1 - k, by omega⟩ := Fin.ext (by dsimp only; omega)
        by_cases hxy : a (x ⟨n - 1 - k, by omega⟩) ≠ a (y ⟨n - 1 - k, by omega⟩)
        · obtain ⟨A, hA, hAf⟩ := hcex (neClauses_eval_iff (y ⟨n - 1 - k, by omega⟩) (z ⟨n - 1 - k, by omega⟩) a)
            (fun h => (hjeq ▸ hneq) (bool_ne_trans_eq _ _ _ hxy h))
          refine ⟨A, hmem_yz A (Finset.mem_union_left _ (Finset.mem_union_right _ hA)), ?_, hAf⟩
          rw [neClauses_vars_eq hA, hCv, hjeq]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
        · obtain ⟨A, hA, hAf⟩ := hcex (neClauses_eval_iff (x ⟨n - 1 - k, by omega⟩) (y ⟨n - 1 - k, by omega⟩) a) hxy
          refine ⟨A, hmem_xy A (Finset.mem_union_left _ (Finset.mem_union_right _ hA)), ?_, hAf⟩
          rw [neClauses_vars_eq hA, hCv, hjeq]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
    · let j₀ : Fin n := ⟨n - 1 - (k + 1), by omega⟩
      let j₁ : Fin n := ⟨n - 1 - k, by omega⟩
      have hnt : ¬ C.IsTaut := neClauses_not_isTaut (hxz j₀ j₀) h2
      have hCv : C.vars = {x j₀, z j₀} := neClauses_vars_eq h2
      let S : Finset α := {y j₀, x j₁, y j₁, z j₁}
      have hSsub : S ⊆ varsOf3 n x y z := by
        intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;>
          first | exact hvar_y j₀ | exact hvar_x j₁ | exact hvar_y j₁ | exact hvar_z j₁
      have hScard : S.card ≤ 5 := by
        dsimp only [S]; repeat (refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
        exact (Finset.card_singleton _).le.trans (by omega)
      refine lift_piv hSsub hScard hnt ?_
      intro a hCf
      have hzeq : a (x j₀) = a (z j₀) := by
        by_contra hne; exact hCf ((neClauses_eval_iff (x j₀) (z j₀) a).mpr hne C h2)
      have hj1_prev : (⟨j₁.val - 1, by omega⟩ : Fin n) = j₀ := Fin.ext (by dsimp [j₀, j₁]; omega)
      have hj1_filt : j₁ ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k) := by
        simp [j₁]; omega
      by_cases hne1 : a (x j₁) ≠ a (y j₁)
      · by_cases hne2 : a (y j₁) ≠ a (z j₁)
        · by_cases hc1 : a (x j₀) ≠ a (y j₀) ↔ a (x j₁) = true ∧ a (y j₁) = false
          · by_cases hc2 : a (y j₀) ≠ a (z j₀) ↔ a (y j₁) = true ∧ a (z j₁) = false
            · exact absurd hzeq (bool_carry_group2 _ _ _ _ _ _ hne1 hne2 hc1 hc2)
            · obtain ⟨A, hA, hAf⟩ := hcex (carryStepClauses_eval_iff (y j₁) (z j₁) (y j₀) (z j₀) a) hc2
              refine ⟨A, hmem_yz A (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨j₁, hj1_filt, by simpa [hj1_prev] using hA⟩)), ?_, hAf⟩
              rw [carryStepClauses_vars_eq hA, hCv]; intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl <;> simp [S]
          · obtain ⟨A, hA, hAf⟩ := hcex (carryStepClauses_eval_iff (x j₁) (y j₁) (x j₀) (y j₀) a) hc1
            refine ⟨A, hmem_xy A (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j₁, hj1_filt, by simpa [hj1_prev] using hA⟩)), ?_, hAf⟩
            rw [carryStepClauses_vars_eq hA, hCv]; intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> simp [S]
        · obtain ⟨A, hA, hAf⟩ := hcex (neClauses_eval_iff (y j₁) (z j₁) a) hne2
          refine ⟨A, hmem_yz A (Finset.mem_union_left _ (Finset.mem_union_right _ hA)), ?_, hAf⟩
          rw [neClauses_vars_eq hA, hCv]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp [S]
      · obtain ⟨A, hA, hAf⟩ := hcex (neClauses_eval_iff (x j₁) (y j₁) a) hne1
        refine ⟨A, hmem_xy A (Finset.mem_union_left _ (Finset.mem_union_right _ hA)), ?_, hAf⟩
        rw [neClauses_vars_eq hA, hCv]; intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp [S]
  · obtain ⟨j, hjf, hCc⟩ := Finset.mem_biUnion.mp h3
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hjf).2
    let j' : Fin n := ⟨j.val - 1, by omega⟩; let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    have hj_ne : j ≠ j' := fun h => by have := congrArg Fin.val h; dsimp [j'] at this; omega
    have hnt : ¬ C.IsTaut := carryStepClauses_not_isTaut (hxz j j) (fun h => hj_ne (hx h))
      (hxz j j') (fun h => hxz j' j h.symm) (fun h => hj_ne (hz h)) (hxz j' j') hCc
    have hCv : C.vars = {x j, z j, x j', z j'} := carryStepClauses_vars_eq hCc
    let S : Finset α := {y j, y j', x j₁, y j₁, z j₁}
    have hSsub : S ⊆ varsOf3 n x y z := by
      intro w hw; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hvar_y j | exact hvar_y j' | exact hvar_x j₁ | exact hvar_y j₁ | exact hvar_z j₁
    have hScard : S.card ≤ 5 := by
      dsimp only [S]; repeat (refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
      exact (Finset.card_singleton _).le
    refine lift_piv hSsub hScard hnt ?_
    intro a hCf
    have hfail : ¬ (a (x j') ≠ a (z j') ↔ a (x j) = true ∧ a (z j) = false) := fun h =>
      hCf ((carryStepClauses_eval_iff (x j) (z j) (x j') (z j') a).mpr h C hCc)
    have hj_filt : j ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ n - 1 - k) := by simp; omega
    have hj1_filt : j₁ ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ n - 1 - k) := by simp [j₁]; omega
    have hj1_prev : (⟨j₁.val - 1, by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
    by_cases h1 : a (x j') ≠ a (y j') ↔ a (x j) = true ∧ a (y j) = false
    · by_cases h2 : a (y j') ≠ a (z j') ↔ a (y j) = true ∧ a (z j) = false
      · by_cases h3 : a (x j) ≠ a (y j) ↔ a (x j₁) = true ∧ a (y j₁) = false
        · by_cases h4 : a (y j) ≠ a (z j) ↔ a (y j₁) = true ∧ a (z j₁) = false
          · exfalso
            have hnot_both : ¬ (a (x j) ≠ a (y j) ∧ a (y j) ≠ a (z j)) := by
              rintro ⟨ha, hb⟩; have ha' := h3.mp ha; have hb' := h4.mp hb
              rw [ha'.2] at hb'; exact Bool.noConfusion hb'.1
            exact hfail (bool_carry_group3 _ _ _ _ _ _ hnot_both h1 h2)
          · obtain ⟨A, hA, hAf⟩ := hcex (carryStepClauses_eval_iff (y j₁) (z j₁) (y j) (z j) a) h4
            refine ⟨A, hmem_yz A (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j₁, hj1_filt, by simpa [hj1_prev] using hA⟩)), ?_, hAf⟩
            rw [carryStepClauses_vars_eq hA, hCv]; intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> simp [S]
        · obtain ⟨A, hA, hAf⟩ := hcex (carryStepClauses_eval_iff (x j₁) (y j₁) (x j) (y j) a) h3
          refine ⟨A, hmem_xy A (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j₁, hj1_filt, by simpa [hj1_prev] using hA⟩)), ?_, hAf⟩
          rw [carryStepClauses_vars_eq hA, hCv]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> simp [S]
      · obtain ⟨A, hA, hAf⟩ := hcex (carryStepClauses_eval_iff (y j) (z j) (y j') (z j') a) h2
        refine ⟨A, hmem_yz A (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_filt, hA⟩)), ?_, hAf⟩
        rw [carryStepClauses_vars_eq hA, hCv]; intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> simp [S]
    · obtain ⟨A, hA, hAf⟩ := hcex (carryStepClauses_eval_iff (x j) (y j) (x j') (y j') a) h1
      refine ⟨A, hmem_xy A (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_filt, hA⟩)), ?_, hAf⟩
      rw [carryStepClauses_vars_eq hA, hCv]; intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> simp [S]

/-- Helper: append a single resolution step onto a valid `WResStep` list. -/
private theorem wRes_append_resolve {α : Type} [DecidableEq α] {F : Set (SClause α)}
    {steps : List (WResStep α)} (hval : ∀ p (hp : p < steps.length), WResStepValid F steps p hp)
    {i j : ℕ} (hi : i < steps.length) (hj : j < steps.length) (v : α) (R : SClause α)
    (h1 : (⟨v, true⟩ : SLit α) ∈ (steps[i]'hi).clause)
    (h2 : (⟨v, false⟩ : SLit α) ∈ (steps[j]'hj).clause)
    (hR : R = ((steps[i]'hi).clause.erase ⟨v, true⟩) ∪ ((steps[j]'hj).clause.erase ⟨v, false⟩)) :
    ∀ p (hp : p < (steps ++ [WResStep.resolve i j v R]).length),
      WResStepValid F (steps ++ [WResStep.resolve i j v R]) p hp := by
  intro p hp
  by_cases hp0 : p < steps.length; · exact wResStepValid_append_left hp0 (hval p hp0)
  · have hpeq : p = steps.length := by simp at hp; omega
    subst hpeq; unfold WResStepValid
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hi, hj, by simpa [List.getElem_append_left hi] using h1,
      by simpa [List.getElem_append_left hj] using h2,
      by simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hR⟩

/-- Helper: append a single axiom step onto a valid `WResStep` list. -/
private theorem wRes_append_axiom {α : Type} [DecidableEq α] {F : Set (SClause α)}
    {steps : List (WResStep α)} (hval : ∀ p (hp : p < steps.length), WResStepValid F steps p hp)
    {A : SClause α} (hA : A ∈ F) :
    ∀ p (hp : p < (steps ++ [WResStep.axiom_ A]).length),
      WResStepValid F (steps ++ [WResStep.axiom_ A]) p hp := by
  intro p hp
  by_cases hp0 : p < steps.length; · exact wResStepValid_append_left hp0 (hval p hp0)
  · have hpeq : p = steps.length := by simp at hp; omega
    subst hpeq; unfold WResStepValid
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]; exact hA

/-- Helper: shift every clause and pivot of a `WResDeriv` by `d : Int` on a shift-closed formula. -/
private theorem wResDeriv_shift {F : Set (SClause ℤ)} (hclosed : IsShiftClosed F)
    (d : ℤ) (deriv : WResDeriv F) :
    ∃ deriv' : WResDeriv F,
      deriv'.conclusion = shiftClause d deriv.conclusion ∧ deriv'.size = deriv.size := by
  let mapStep : WResStep ℤ → WResStep ℤ
    | .axiom_ C => .axiom_ (shiftClause d C)
    | .weaken i C => .weaken i (shiftClause d C)
    | .resolve i j v C => .resolve i j (v + d) (shiftClause d C)
  have hcl : ∀ s : WResStep ℤ, (mapStep s).clause = shiftClause d s.clause := by
    intro s; cases s <;> rfl
  let out := deriv.steps.map mapStep
  have hne : out ≠ [] := by simp [out, deriv.nonempty]
  have hval : ∀ k (hk : k < out.length), WResStepValid F out k hk := by
    intro k hk
    have hk0 : k < deriv.steps.length := by simpa [out] using hk
    have hv := deriv.valid k hk0
    unfold WResStepValid at hv ⊢
    rw [List.getElem_map]
    cases hsk : deriv.steps[k]'hk0 with
    | axiom_ C =>
        rw [hsk] at hv
        exact hclosed C hv d
    | weaken i C =>
        rw [hsk] at hv
        obtain ⟨hi, hsub⟩ := hv
        refine ⟨hi, ?_⟩
        rw [List.getElem_map, hcl]
        exact mapClause_mono _ hsub
    | resolve i j v C =>
        rw [hsk] at hv
        obtain ⟨hi, hj, h1, h2, hCeq⟩ := hv
        refine ⟨hi, hj, ?_, ?_, ?_⟩
        · rw [List.getElem_map, hcl, shiftClause, mem_mapClause]
          exact ⟨⟨v, true⟩, h1, rfl⟩
        · rw [List.getElem_map, hcl, shiftClause, mem_mapClause]
          exact ⟨⟨v, false⟩, h2, rfl⟩
        · rw [List.getElem_map, List.getElem_map, hcl, hcl, hCeq, shiftClause_union,
            shiftClause_erase, shiftClause_erase]
  refine ⟨⟨out, hne, hval⟩, ?_, by simp [WResDeriv.size, out]⟩
  rw [WResDeriv.conclusion, WResDeriv.conclusion, List.getLast_eq_getElem hne,
    List.getLast_eq_getElem deriv.nonempty]
  have hlen : out.length = deriv.steps.length := List.length_map _
  simp only [out, hlen, List.getElem_map, hcl]

/-- Helper for Lemma 20: derive the 2-literal clause `{<0, true>, <1, false>}` (`x_0 \/ ~x_1`,
forbidding `01` at position `0`) from `Shifts(W_n \/ {D_$})` in at most `15 * n + 15` classical
Resolution steps. -/
private theorem derive_forbid01_from_wn_sep (n : ℕ) :
    let F := Shifts (↑(wnClauses n ∪ {sepClause}) : Set (SClause ℤ))
    ∃ d : WResDeriv F,
      d.conclusion = ({⟨0, true⟩, ⟨1, false⟩} : SClause ℤ) ∧ d.size ≤ 15 * n + 15 := by
  intro F
  let P : SClause ℤ := {⟨0, true⟩, ⟨1, false⟩}
  have hP_not : ∀ (v : ℤ) (b : Bool), 2 ≤ v → (⟨v, b⟩ : SLit ℤ) ∉ P := by
    intro v b hv hm
    simp only [P, Finset.mem_insert, Finset.mem_singleton, SLit.mk.injEq] at hm
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hsepF : ∀ d : ℤ, shiftClause d sepClause ∈ F := fun d =>
    shiftClause_mem_shifts (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self _))) d
  have hwnF : ∀ C ∈ wnClauses n, ∀ d : ℤ, shiftClause d C ∈ F := fun C hC d =>
    shiftClause_mem_shifts (Finset.mem_coe.mpr (Finset.mem_union_left _ hC)) d
  have hctrl1F : ∀ d : ℤ, shiftClause d (forbidPattern patCtrl1) ∈ F := fun d => hwnF _ (by simp [wnClauses]) d
  have hctrl00F : ∀ d : ℤ, shiftClause d (forbidPattern patCtrl00) ∈ F := fun d => hwnF _ (by simp [wnClauses]) d
  have h0101F : ∀ d : ℤ, shiftClause d (forbidPattern patNo0101) ∈ F := fun d => hwnF _ (by simp [wnClauses]) d
  have hnorunF : forbidPattern (patNoRun n) ∈ F := by simpa [shiftClause_zero] using hwnF _ (by simp [wnClauses]) 0
  have hctrl1_eq : forbidPattern patCtrl1 = ({⟨0, true⟩, ⟨1, false⟩, ⟨4, false⟩} : SClause ℤ) := by decide
  have hctrl00_eq : forbidPattern patCtrl00 = ({⟨0, true⟩, ⟨1, false⟩, ⟨4, true⟩, ⟨5, true⟩} : SClause ℤ) := by decide
  have h0101_eq : forbidPattern patNo0101 = ({⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩} : SClause ℤ) := by decide
  -- Reusable 2-step gadget: resolve `ic` (`{<d, true>, <d+1, false>} \/ Q`) against `ia`
  -- (`P \/ {<d, false>}`) and `ib` (`P \/ {<d+1, true>}`) to derive `P \/ Q` (`4 <= d`).
  have helim2 : ∀ (d : ℤ) (hd4 : 4 ≤ d) (Q : SClause ℤ)
      (hQ : ∀ (r : ℤ) (b : Bool), 0 ≤ r → r ≤ 1 → (⟨d + r, b⟩ : SLit ℤ) ∉ Q)
      (xs : List (WResStep ℤ)) (hval : ∀ p (hp : p < xs.length), WResStepValid F xs p hp)
      (ia ib ic : ℕ) (hia : ia < xs.length) (hib : ib < xs.length) (hic : ic < xs.length)
      (hca : (xs[ia]'hia).clause = P ∪ {⟨d, false⟩})
      (hcb : (xs[ib]'hib).clause = P ∪ {⟨d + 1, true⟩})
      (hcc : (xs[ic]'hic).clause = insert ⟨d, true⟩ (insert ⟨d + 1, false⟩ Q)),
      ∃ ys : List (WResStep ℤ),
        ys.length = xs.length + 2 ∧
        (∀ p (hp : p < ys.length), WResStepValid F ys p hp) ∧
        (∀ p (hp : p < xs.length) (hp' : p < ys.length), (ys[p]'hp').clause = (xs[p]'hp).clause) ∧
        (∀ (hl : xs.length + 1 < ys.length), (ys[xs.length + 1]'hl).clause = P ∪ Q) := by
    intro d hd4 Q hQ xs hval ia ib ic hia hib hic hca hcb hcc
    let M1 : SClause ℤ := insert ⟨d + 1, false⟩ (P ∪ Q)
    have hR1 : M1 = ((xs[ic]'hic).clause.erase ⟨d, true⟩) ∪ ((xs[ia]'hia).clause.erase ⟨d, false⟩) := by
      rw [hcc, hca]
      have hpeel := resolve_peel_pos P (insert ⟨d + 1, false⟩ Q) d (fun b => hP_not d b (by omega))
        (fun b hm => by
          rcases Finset.mem_insert.mp hm with h1 | h2
          · simp only [SLit.mk.injEq] at h1; omega
          · exact hQ 0 b (by omega) (by omega) (by simpa using h2))
      simpa [M1, Finset.union_insert] using hpeel
    let s1 := xs ++ [WResStep.resolve ic ia d M1]
    have hv1 := wRes_append_resolve hval hic hia d M1
      (by rw [hcc]; exact Finset.mem_insert_self _ _)
      (by rw [hca]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR1
    have hib1 : ib < s1.length := Nat.lt_trans hib (by simp [s1])
    have hm1 : xs.length < s1.length := by simp [s1]
    have hR2 : P ∪ Q = ((s1[ib]'hib1).clause.erase ⟨d + 1, true⟩) ∪
        ((s1[xs.length]'hm1).clause.erase ⟨d + 1, false⟩) := by
      rw [List.getElem_append_left hib, hcb, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, WResStep.clause, M1]
      have hpeel := resolve_peel_neg P (P ∪ Q) (d + 1) (fun b => hP_not (d + 1) b (by omega))
        (fun b hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hP_not (d + 1) b (by omega) h1
          · exact hQ 1 b (by omega) (by omega) h2)
      rw [← Finset.union_assoc, Finset.union_idempotent] at hpeel
      exact hpeel
    let ys := s1 ++ [WResStep.resolve ib xs.length (d + 1) (P ∪ Q)]
    have hv2 := wRes_append_resolve hv1 hib1 hm1 (d + 1) (P ∪ Q)
      (by rw [List.getElem_append_left hib, hcb]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
      (by simp [s1, WResStep.clause, M1]) hR2
    refine ⟨ys, by simp [ys, s1], hv2, ?_, ?_⟩
    · intro p hp hp'
      have hp1 : p < s1.length := by simp [s1]; omega
      simp only [ys, List.getElem_append_left hp1, s1, List.getElem_append_left hp]
    · intro hl
      have hs1l : s1.length = xs.length + 1 := by simp [s1]
      simp [ys, List.getElem_append_right (by omega : s1.length ≤ xs.length + 1), hs1l, WResStep.clause]
  -- For any shift `d`, derive `{<d, true>, <d+1, false>, <d+2, true>}` from `sepClause` & `patNo0101` (3 steps).
  have hblock2 : ∀ (d : ℤ) (xs : List (WResStep ℤ)),
      (∀ p (hp : p < xs.length), WResStepValid F xs p hp) →
      ∃ ys : List (WResStep ℤ),
        ys.length = xs.length + 3 ∧
        (∀ p (hp : p < ys.length), WResStepValid F ys p hp) ∧
        (∀ p (hp : p < xs.length) (hp' : p < ys.length), (ys[p]'hp').clause = (xs[p]'hp).clause) ∧
        (∀ (hl : xs.length + 2 < ys.length),
          (ys[xs.length + 2]'hl).clause = ({⟨d, true⟩, ⟨d + 1, false⟩, ⟨d + 2, true⟩} : SClause ℤ)) := by
    intro d xs hxs
    let A1 := shiftClause d sepClause
    let A2 := shiftClause d (forbidPattern patNo0101)
    let C3 : SClause ℤ := {⟨d, true⟩, ⟨d + 1, false⟩, ⟨d + 2, true⟩}
    have hA1 : A1 = insert ⟨d + 3, true⟩ C3 := by
      dsimp only [A1, C3]; rw [sepClause_eq]
      simp only [shiftClause_insert, shiftClause_singleton, zero_add, add_comm (1 : ℤ) d,
        add_comm (2 : ℤ) d, add_comm (3 : ℤ) d]
      ext l; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hA2 : A2 = C3 ∪ {⟨d + 3, false⟩} := by
      dsimp only [A2, C3]; rw [h0101_eq]
      simp only [shiftClause_insert, shiftClause_singleton, zero_add, add_comm (1 : ℤ) d,
        add_comm (2 : ℤ) d, add_comm (3 : ℤ) d]
      ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    let xs1 := xs ++ [WResStep.axiom_ A1]; have h1 := wRes_append_axiom hxs (hsepF d)
    let xs2 := xs1 ++ [WResStep.axiom_ A2]; have h2 := wRes_append_axiom h1 (h0101F d)
    have hi1 : xs.length < xs2.length := by simp [xs2, xs1]
    have hi2 : xs.length + 1 < xs2.length := by simp [xs2, xs1]
    have hc1 : (xs2[xs.length]'hi1).clause = A1 := by
      rw [List.getElem_append_left (by simp [xs1]), List.getElem_append_right (le_refl _)]; simp [WResStep.clause]
    have hc2 : (xs2[xs.length + 1]'hi2).clause = A2 := by
      have hl1 : xs1.length = xs.length + 1 := by simp [xs1]
      simp [xs2, List.getElem_append_right (by omega : xs1.length ≤ xs.length + 1), hl1, WResStep.clause]
    have hC3_not : ∀ b : Bool, (⟨d + 3, b⟩ : SLit ℤ) ∉ C3 := by
      intro b hm; simp only [C3, Finset.mem_insert, Finset.mem_singleton, SLit.mk.injEq] at hm
      rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hR : C3 = ((xs2[xs.length]'hi1).clause.erase ⟨d + 3, true⟩) ∪
        ((xs2[xs.length + 1]'hi2).clause.erase ⟨d + 3, false⟩) := by
      rw [hc1, hc2, hA1, hA2]; simpa [Finset.union_idempotent] using resolve_peel_pos C3 C3 (d + 3) hC3_not hC3_not
    let ys := xs2 ++ [WResStep.resolve xs.length (xs.length + 1) (d + 3) C3]
    refine ⟨ys, by simp [ys, xs2, xs1],
      wRes_append_resolve h2 hi1 hi2 (d + 3) C3
        (by rw [hc1, hA1]; exact Finset.mem_insert_self _ _)
        (by rw [hc2, hA2]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR,
      fun p hp hp' => by
        have hp1 : p < xs1.length := by simp [xs1]; omega
        have hp2 : p < xs2.length := by simp [xs2, xs1]; omega
        simp only [ys, List.getElem_append_left hp2, xs2, List.getElem_append_left hp1,
          xs1, List.getElem_append_left hp],
      fun hl => by
        have hl2 : xs2.length = xs.length + 2 := by simp [xs2, xs1]
        simp [ys, List.getElem_append_right (by omega : xs2.length ≤ xs.length + 2), hl2, WResStep.clause, C3]⟩
  -- Build by induction on `m <= n` a derivation containing `P \/ {<2, true>}` and for every
  -- `1 <= k <= m`: `P \/ {<4k, false>}`, `P \/ {<4k+1, true>}`, `P \/ {<4k+2, true>}`, length `<= 12*m + 3`.
  have hloop : ∀ m (hm : m ≤ n),
      ∃ xs : List (WResStep ℤ),
        xs.length ≤ 12 * m + 3 ∧
        (∀ p (hp : p < xs.length), WResStepValid F xs p hp) ∧
        (∃ (i0 : ℕ) (hi0 : i0 < xs.length), (xs[i0]'hi0).clause = P ∪ {⟨2, true⟩}) ∧
        (∀ k, 1 ≤ k → k ≤ m →
          (∃ (ia : ℕ) (hia : ia < xs.length), (xs[ia]'hia).clause = P ∪ {⟨4 * (k : ℤ), false⟩}) ∧
          (∃ (ib : ℕ) (hib : ib < xs.length), (xs[ib]'hib).clause = P ∪ {⟨4 * (k : ℤ) + 1, true⟩}) ∧
          (∃ (ic : ℕ) (hic : ic < xs.length), (xs[ic]'hic).clause = P ∪ {⟨4 * (k : ℤ) + 2, true⟩})) := by
    intro m
    induction m with
    | zero =>
        intro _
        obtain ⟨ys, hlen, hval, _, hcl⟩ := hblock2 0 [] (fun p hp => False.elim (Nat.not_lt_zero p hp))
        have hlt2 : 2 < ys.length := by simp at hlen; omega
        refine ⟨ys, by simp at hlen; omega, hval, ⟨2, hlt2, ?_⟩, fun k h1 h0 => by omega⟩
        have hcl' : (ys[2]'hlt2).clause = ({⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩} : SClause ℤ) := by
          simpa using hcl hlt2
        rw [hcl']; ext l; simp [P]
    | succ m ih =>
        intro hm
        obtain ⟨xs, hlen, hval, ⟨i0, hi0, hcl0⟩, hprev⟩ := ih (Nat.le_of_succ_le hm)
        let d : ℤ := 4 * (m : ℤ)
        have hstep_ab : ∃ ys : List (WResStep ℤ),
            xs.length ≤ ys.length ∧ ys.length ≤ xs.length + 7 ∧
            (∀ p (hp : p < ys.length), WResStepValid F ys p hp) ∧
            (∀ p (hp : p < xs.length) (hp' : p < ys.length), (ys[p]'hp').clause = (xs[p]'hp).clause) ∧
            (∃ (ia : ℕ) (hia : ia < ys.length), (ys[ia]'hia).clause = P ∪ {⟨d + 4, false⟩}) ∧
            (∃ (ib : ℕ) (hib : ib < ys.length), (ys[ib]'hib).clause = P ∪ {⟨d + 5, true⟩}) := by
          cases m with
          | zero =>
              let A1 := shiftClause 0 (forbidPattern patCtrl1); let A2 := shiftClause 0 (forbidPattern patCtrl00)
              have hA1 : A1 = P ∪ {⟨4, false⟩} := by
                dsimp only [A1]; rw [shiftClause_zero, hctrl1_eq]; ext l; simp [P]
              have hA2 : A2 = insert ⟨4, true⟩ (P ∪ {⟨5, true⟩}) := by
                dsimp only [A2]; rw [shiftClause_zero, hctrl00_eq]
                ext l; simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
              let ys1 := xs ++ [WResStep.axiom_ A1]; have hv1 := wRes_append_axiom hval (hctrl1F 0)
              let ys2 := ys1 ++ [WResStep.axiom_ A2]; have hv2 := wRes_append_axiom hv1 (hctrl00F 0)
              have hi1 : xs.length < ys2.length := by simp [ys2, ys1]
              have hi2 : xs.length + 1 < ys2.length := by simp [ys2, ys1]
              have hc1 : (ys2[xs.length]'hi1).clause = P ∪ {⟨4, false⟩} := by
                rw [List.getElem_append_left (by simp [ys1]), List.getElem_append_right (le_refl _)]
                simp [WResStep.clause, hA1]
              have hc2 : (ys2[xs.length + 1]'hi2).clause = insert ⟨4, true⟩ (P ∪ {⟨5, true⟩}) := by
                have hl1 : ys1.length = xs.length + 1 := by simp [ys1]
                simp [ys2, List.getElem_append_right (by omega : ys1.length ≤ xs.length + 1), hl1, WResStep.clause, hA2]
              have hR : P ∪ {⟨5, true⟩} = ((ys2[xs.length + 1]'hi2).clause.erase ⟨4, true⟩) ∪
                  ((ys2[xs.length]'hi1).clause.erase ⟨4, false⟩) := by
                rw [hc1, hc2]
                have hp := resolve_peel_pos P (P ∪ {⟨5, true⟩}) 4 (fun b => hP_not 4 b (by omega))
                  (fun b hm => (Finset.mem_union.mp hm).elim (fun h1 => hP_not 4 b (by omega) h1)
                    (fun h2 => by simp only [Finset.mem_singleton, SLit.mk.injEq] at h2; omega))
                rwa [← Finset.union_assoc, Finset.union_idempotent] at hp
              let ys := ys2 ++ [WResStep.resolve (xs.length + 1) xs.length 4 (P ∪ {⟨5, true⟩})]
              have hv3 := wRes_append_resolve hv2 hi2 hi1 4 (P ∪ {⟨5, true⟩})
                (by rw [hc2]; exact Finset.mem_insert_self _ _)
                (by rw [hc1]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR
              refine ⟨ys, by simp [ys, ys2, ys1], by simp [ys, ys2, ys1], hv3, ?_,
                ⟨xs.length, by simp [ys, ys2, ys1], by rw [List.getElem_append_left hi1, hc1]; simp [d]⟩,
                ⟨xs.length + 2, by simp [ys, ys2, ys1], by
                  have hl2 : ys2.length = xs.length + 2 := by simp [ys2, ys1]
                  simp [ys, List.getElem_append_right (by omega : ys2.length ≤ xs.length + 2),
                    hl2, WResStep.clause, d]⟩⟩
              intro p hp hp'
              have hp1 : p < ys1.length := by simp [ys1]; omega
              have hp2 : p < ys2.length := by simp [ys2, ys1]; omega
              simp only [ys, List.getElem_append_left hp2, ys2, List.getElem_append_left hp1,
                ys1, List.getElem_append_left hp]
          | succ m' =>
              obtain ⟨⟨ia, hia, hcla⟩, ⟨ib, hib, hclb⟩, _⟩ := hprev (m' + 1) (by omega) (le_refl _)
              have hd4 : 4 ≤ d := by dsimp [d]; omega
              let A1 := shiftClause d (forbidPattern patCtrl1)
              have hA1 : A1 = insert ⟨d, true⟩ (insert ⟨d + 1, false⟩ {⟨d + 4, false⟩}) := by
                dsimp only [A1]; rw [hctrl1_eq]
                simp only [shiftClause_insert, shiftClause_singleton, zero_add, add_comm (1 : ℤ) d,
                  add_comm (4 : ℤ) d]
              let s1 := xs ++ [WResStep.axiom_ A1]; have hv1 := wRes_append_axiom hval (hctrl1F d)
              obtain ⟨s3, hs3l, hv3, hs3old, hs3last⟩ := helim2 d hd4 {⟨d + 4, false⟩}
                (fun r b hr1 hr2 hm => by simp only [Finset.mem_singleton, SLit.mk.injEq] at hm; omega)
                s1 hv1 ia ib xs.length (by simp [s1]; omega) (by simp [s1]; omega) (by simp [s1])
                (by rw [List.getElem_append_left hia, hcla]) (by rw [List.getElem_append_left hib, hclb])
                (by rw [List.getElem_append_right (le_refl _)]; simp [WResStep.clause, hA1])
              let A2 := shiftClause d (forbidPattern patCtrl00)
              have hA2 : A2 = insert ⟨d, true⟩ (insert ⟨d + 1, false⟩ {⟨d + 4, true⟩, ⟨d + 5, true⟩}) := by
                dsimp only [A2]; rw [hctrl00_eq]
                simp only [shiftClause_insert, shiftClause_singleton, zero_add, add_comm (1 : ℤ) d,
                  add_comm (4 : ℤ) d, add_comm (5 : ℤ) d]
              let s4 := s3 ++ [WResStep.axiom_ A2]; have hv4 := wRes_append_axiom hv3 (hctrl00F d)
              have hs3_eq : s3.length = xs.length + 3 := by simp [s1] at hs3l; omega
              obtain ⟨s6, hs6l, hv6, hs6old, hs6last⟩ := helim2 d hd4 {⟨d + 4, true⟩, ⟨d + 5, true⟩}
                (fun r b hr1 hr2 hm => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, SLit.mk.injEq] at hm
                  rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
                s4 hv4 ia ib s3.length (by simp [s4]; omega) (by simp [s4]; omega) (by simp [s4])
                (by rw [List.getElem_append_left (by omega : ia < s3.length), hs3old ia (by simp [s1]; omega),
                  List.getElem_append_left hia, hcla])
                (by rw [List.getElem_append_left (by omega : ib < s3.length), hs3old ib (by simp [s1]; omega),
                  List.getElem_append_left hib, hclb])
                (by rw [List.getElem_append_right (le_refl _)]; simp [WResStep.clause, hA2])
              have hs6_eq : s6.length = xs.length + 6 := by simp [s4] at hs6l; omega
              have hidx_a : xs.length + 2 < s6.length := by omega
              have hidx_b : xs.length + 5 < s6.length := by omega
              have hcl_a : (s6[xs.length + 2]'hidx_a).clause = P ∪ {⟨d + 4, false⟩} := by
                rw [hs6old _ (by simp [s4]; omega), List.getElem_append_left (by omega : xs.length + 2 < s3.length)]
                have heq : xs.length + 2 = s1.length + 1 := by simp [s1]
                simpa [heq] using hs3last (by omega)
              have hcl_b : (s6[xs.length + 5]'hidx_b).clause = insert ⟨d + 4, true⟩ (P ∪ {⟨d + 5, true⟩}) := by
                have heq : xs.length + 5 = s4.length + 1 := by simp [s4, hs3_eq]
                have hb := hs6last (by simp [s4, hs3_eq] at hs6l ⊢; omega)
                rw [show s6[xs.length + 5]'hidx_b = s6[s4.length + 1]'(by omega) by congr 1, hb]
                ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
              have hR7 : P ∪ {⟨d + 5, true⟩} = ((s6[xs.length + 5]'hidx_b).clause.erase ⟨d + 4, true⟩) ∪
                  ((s6[xs.length + 2]'hidx_a).clause.erase ⟨d + 4, false⟩) := by
                rw [hcl_a, hcl_b]
                have hp := resolve_peel_pos P (P ∪ {⟨d + 5, true⟩}) (d + 4) (fun b => hP_not (d + 4) b (by omega))
                  (fun b hm => (Finset.mem_union.mp hm).elim (fun h1 => hP_not (d + 4) b (by omega) h1)
                    (fun h2 => by simp only [Finset.mem_singleton, SLit.mk.injEq] at h2; omega))
                rwa [← Finset.union_assoc, Finset.union_idempotent] at hp
              let ys := s6 ++ [WResStep.resolve (xs.length + 5) (xs.length + 2) (d + 4) (P ∪ {⟨d + 5, true⟩})]
              have hv7 := wRes_append_resolve hv6 hidx_b hidx_a (d + 4) (P ∪ {⟨d + 5, true⟩})
                (by rw [hcl_b]; exact Finset.mem_insert_self _ _)
                (by rw [hcl_a]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR7
              refine ⟨ys, by simp [ys, hs6_eq]; omega, by simp [ys, hs6_eq], hv7,
                fun p hp hp' => by
                  rw [List.getElem_append_left (by omega : p < s6.length), hs6old p (by simp [s4]; omega),
                    List.getElem_append_left (by omega : p < s3.length), hs3old p (by simp [s1]; omega),
                    List.getElem_append_left hp],
                ⟨xs.length + 2, by simp [ys, hs6_eq], by rw [List.getElem_append_left hidx_a, hcl_a]⟩,
                ⟨xs.length + 6, by simp [ys, hs6_eq], by
                  simp [ys, List.getElem_append_right (by omega : s6.length ≤ xs.length + 6),
                    hs6_eq, WResStep.clause]⟩⟩
        obtain ⟨ys, hyge, hylen, hyval, hyold, ⟨ia', hia', hcla'⟩, ⟨ib', hib', hclb'⟩⟩ := hstep_ab
        obtain ⟨zs, hzlen, hzval, hzold, hzc⟩ := hblock2 (d + 4) ys hyval
        have hzd4 : 4 ≤ d + 4 := by dsimp [d]; omega
        obtain ⟨zs2, hzs2l, hzv2, hzs2old, hzs2last⟩ := helim2 (d + 4) hzd4 {⟨d + 6, true⟩}
          (fun r b hr1 hr2 hm => by simp only [Finset.mem_singleton, SLit.mk.injEq] at hm; omega)
          zs hzval ia' ib' (ys.length + 2) (by omega) (by omega) (by omega)
          (by rw [hzold ia' hia', hcla'])
          (by rw [hzold ib' hib', hclb', show d + 5 = d + 4 + 1 by omega])
          (by rw [hzc (by omega)]; ext l; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hkeep_xs : ∀ p (hp : p < xs.length) (hp' : p < zs2.length),
            (zs2[p]'hp').clause = (xs[p]'hp).clause := fun p hp hp' => by
          rw [hzs2old p (by omega), hzold p (by omega), hyold p hp]
        refine ⟨zs2, by omega, hzv2,
          ⟨i0, by omega, by rw [hkeep_xs i0 hi0 (by omega), hcl0]⟩, ?_⟩
        intro k hk1 hkm
        by_cases hkl : k ≤ m
        · obtain ⟨⟨ja, hja, hca⟩, ⟨jb, hjb, hcb⟩, ⟨jc, hjc, hcc⟩⟩ := hprev k hk1 hkl
          exact ⟨⟨ja, by omega, by rw [hkeep_xs ja hja (by omega), hca]⟩,
            ⟨jb, by omega, by rw [hkeep_xs jb hjb (by omega), hcb]⟩,
            ⟨jc, by omega, by rw [hkeep_xs jc hjc (by omega), hcc]⟩⟩
        · have hkeq : k = m + 1 := by omega
          subst hkeq
          have hd_eq : 4 * ((m + 1 : ℕ) : ℤ) = d + 4 := by dsimp [d]; ring
          exact ⟨⟨ia', by omega, by rw [hzs2old ia' (by omega), hzold ia' hia', hcla', hd_eq]⟩,
            ⟨ib', by omega, by
              rw [hzs2old ib' (by omega), hzold ib' hib', hclb', show 4 * ((m + 1 : ℕ) : ℤ) + 1 = d + 5 by omega]⟩,
            ⟨zs.length + 1, by omega, by
              rw [hzs2last (by omega), show 4 * ((m + 1 : ℕ) : ℤ) + 2 = d + 6 by omega]⟩⟩
  obtain ⟨xs, hlen, hval, ⟨i0, hi0, hcl0⟩, hprev⟩ := hloop n (le_refl n)
  let tailCl (r : ℕ) : SClause ℤ :=
    P ∪ (Finset.Icc r n).biUnion fun k =>
      {⟨4 * (k : ℤ), true⟩, ⟨4 * (k : ℤ) + 1, false⟩, ⟨4 * (k : ℤ) + 2, false⟩}
  have hnorun_eq : forbidPattern (patNoRun n) = insert ⟨2, false⟩ (tailCl 1) := by
    have hpatlen := patNoRun_length n
    have hget : ∀ (q : ℕ) (hq : q < n + 1) (r : ℕ) (hr : r < 4),
        (patNoRun n)[4 * q + r]'(by omega) =
          match r with | 0 => some false | 1 => some true | 2 => some true | _ => none := by
      intro q hq r hr; unfold patNoRun
      have hflat : ∀ (m q' : ℕ) (hq' : q' < m) (r' : ℕ) (hr' : r' < 4),
          ((List.replicate m ([some false, some true, some true, none] : PartialStr)).flatten)[4 * q' + r']'(by
            simp; omega) =
            ([some false, some true, some true, none] : PartialStr)[r']'hr' := by
        intro m; induction m with
        | zero => intro _ hq'; omega
        | succ m ih =>
            intro q' hq' r' hr'
            simp only [List.replicate_succ, List.flatten_cons]
            cases q' with
            | zero => simp only [Nat.mul_zero, Nat.zero_add]; rw [List.getElem_append_left (by simp; omega)]
            | succ q'' =>
                rw [List.getElem_append_right (by simp; omega)]
                simpa [show 4 * (q'' + 1) + r' - 4 = 4 * q'' + r' by omega] using ih q'' (by omega) r' hr'
      rw [hflat (n + 1) q hq r hr]; interval_cases r <;> rfl
    ext l
    rw [mem_forbidPattern]
    simp only [tailCl, P, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, b, hp, rfl⟩
      have hq : j / 4 < n + 1 := by omega
      have hr : j % 4 < 4 := Nat.mod_lt j (by omega)
      have hj_eq : 4 * (j / 4) + j % 4 = j := Nat.div_add_mod j 4
      have hpg := hget (j / 4) hq (j % 4) hr
      simp only [hj_eq, hp] at hpg
      interval_cases hrm : j % 4
      · simp at hpg; subst hpg
        by_cases hq0 : j / 4 = 0
        · right; left; left; congr 1; omega
        · right; right; exact ⟨j / 4, ⟨by omega, by omega⟩, Or.inl (by congr 1; omega)⟩
      · simp at hpg; subst hpg
        by_cases hq0 : j / 4 = 0
        · right; left; right; congr 1; omega
        · right; right; exact ⟨j / 4, ⟨by omega, by omega⟩, Or.inr (Or.inl (by congr 1; omega))⟩
      · simp at hpg; subst hpg
        by_cases hq0 : j / 4 = 0
        · left; congr 1; omega
        · right; right; exact ⟨j / 4, ⟨by omega, by omega⟩, Or.inr (Or.inr (by congr 1; omega))⟩
      · simp at hpg
    · rintro (rfl | (rfl | rfl) | ⟨k, ⟨hk1, hkn⟩, rfl | rfl | rfl⟩)
      · exact ⟨2, by omega, true, hget 0 (by omega) 2 (by omega), rfl⟩
      · exact ⟨0, by omega, false, hget 0 (by omega) 0 (by omega), rfl⟩
      · exact ⟨1, by omega, true, hget 0 (by omega) 1 (by omega), rfl⟩
      · exact ⟨4 * k, by omega, false, hget k (by omega) 0 (by omega), by congr 1⟩
      · exact ⟨4 * k + 1, by omega, true, hget k (by omega) 1 (by omega), by congr 1⟩
      · exact ⟨4 * k + 2, by omega, true, hget k (by omega) 2 (by omega), by congr 1⟩
  have hnot_in_tail : ∀ (r : ℕ) (v : ℤ) (b : Bool), 2 ≤ v → v < 4 * (r : ℤ) →
      (⟨v, b⟩ : SLit ℤ) ∉ tailCl r := by
    intro r v b hv1 hv2 hm
    simp only [tailCl, P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_Icc, SLit.mk.injEq] at hm
    rcases hm with (⟨h, _⟩ | ⟨h, _⟩) | ⟨j, ⟨hj1, _⟩, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
  let base1 := xs ++ [WResStep.axiom_ (forbidPattern (patNoRun n))]
  have hbv1 := wRes_append_axiom hval hnorunF
  have hi0_b : i0 < base1.length := Nat.lt_trans hi0 (by simp [base1])
  have hnr_b : xs.length < base1.length := by simp [base1]
  have hR0 : tailCl 1 = ((base1[i0]'hi0_b).clause.erase ⟨2, true⟩) ∪
      ((base1[xs.length]'hnr_b).clause.erase ⟨2, false⟩) := by
    rw [List.getElem_append_left hi0, hcl0, List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, WResStep.clause, hnorun_eq]
    have hp := resolve_peel_neg P (tailCl 1) 2 (fun b => hP_not 2 b (by omega))
      (fun b => hnot_in_tail 1 2 b (by omega) (by omega))
    have hPu : P ∪ tailCl 1 = tailCl 1 := by
      dsimp only [tailCl]; rw [← Finset.union_assoc, Finset.union_idempotent]
    rwa [hPu] at hp
  let base2 := base1 ++ [WResStep.resolve i0 xs.length 2 (tailCl 1)]
  have hbv2 := wRes_append_resolve hbv1 hi0_b hnr_b 2 (tailCl 1)
    (by rw [List.getElem_append_left hi0, hcl0]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    (by rw [List.getElem_append_right (le_refl _)]; simp [WResStep.clause, hnorun_eq]) hR0
  have hpeel : ∀ r (hr : r ≤ n),
      ∃ out : List (WResStep ℤ),
        out.length = base2.length + 3 * r ∧
        (∀ p (hp : p < out.length), WResStepValid F out p hp) ∧
        (∀ p (hp : p < xs.length) (hp' : p < out.length), (out[p]'hp').clause = (xs[p]'hp).clause) ∧
        (∀ (hl : out.length - 1 < out.length), (out[out.length - 1]'hl).clause = tailCl (r + 1)) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨base2, by simp, hbv2, ?_, ?_⟩
        · intro p hp hp'
          simp only [base2, List.getElem_append_left (by simp [base1]; omega : p < base1.length),
            base1, List.getElem_append_left hp]
        · intro hl
          have hl1 : base1.length = xs.length + 1 := by simp [base1]
          simp [base2, List.getElem_append_right (by omega : base1.length ≤ xs.length + 1),
            hl1, WResStep.clause]
    | succ r ih =>
        intro hr
        obtain ⟨out, hol, hoval, hoold, holast⟩ := ih (Nat.le_of_succ_le hr)
        let k := r + 1
        obtain ⟨⟨ia, hia, hca⟩, ⟨ib, hib, hcb⟩, ⟨ic, hic, hcc⟩⟩ := hprev k (by omega) hr
        have hpos : 0 < out.length := by simp [base2, base1] at hol; omega
        have hsplit : tailCl k = insert ⟨4 * (k : ℤ), true⟩
            (insert ⟨4 * (k : ℤ) + 1, false⟩ (insert ⟨4 * (k : ℤ) + 2, false⟩ (tailCl (k + 1)))) := by
          ext l
          simp only [tailCl, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hP | ⟨j, ⟨hj1, hjn⟩, hlit⟩)
            · right; right; right; left; exact hP
            · by_cases hjk : j = k
              · subst hjk; rcases hlit with rfl | rfl | rfl <;> simp
              · right; right; right; right; exact ⟨j, ⟨by omega, hjn⟩, hlit⟩
          · rintro (rfl | rfl | rfl | (hP | ⟨j, ⟨hj1, hjn⟩, hlit⟩))
            · exact Or.inr ⟨k, ⟨le_refl k, hr⟩, Or.inl rfl⟩
            · exact Or.inr ⟨k, ⟨le_refl k, hr⟩, Or.inr (Or.inl rfl)⟩
            · exact Or.inr ⟨k, ⟨le_refl k, hr⟩, Or.inr (Or.inr rfl)⟩
            · exact Or.inl hP
            · exact Or.inr ⟨j, ⟨by omega, hjn⟩, hlit⟩
        let M2 := insert ⟨4 * (k : ℤ) + 2, false⟩ (tailCl (k + 1))
        obtain ⟨o2, ho2l, ho2v, ho2old, ho2last⟩ := helim2 (4 * (k : ℤ)) (by dsimp [k]; omega) M2
          (fun off b ho1 ho2 hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · simp only [SLit.mk.injEq] at h1; omega
            · exact hnot_in_tail (k + 1) _ b (by dsimp [k]; omega) (by dsimp [k]; omega) h2)
          out hoval ia ib (out.length - 1)
          (by simp [base2, base1] at hol; omega) (by simp [base2, base1] at hol; omega) (by omega)
          (by rw [hoold ia hia (by simp [base2, base1] at hol; omega), hca])
          (by rw [hoold ib hib (by simp [base2, base1] at hol; omega), hcb])
          (by rw [holast (by omega), hsplit])
        have hPM2 : P ∪ M2 = M2 :=
          Finset.union_eq_right.mpr (fun l hl => Finset.mem_insert_of_mem (Finset.mem_union_left _ hl))
        have hic2 : ic < o2.length := by simp [base2, base1] at hol; omega
        have hm2_idx : out.length + 1 < o2.length := by omega
        have hcl_m2 : (o2[out.length + 1]'hm2_idx).clause = M2 := by rw [ho2last hm2_idx, hPM2]
        have hcl_ic : (o2[ic]'hic2).clause = P ∪ {⟨4 * (k : ℤ) + 2, true⟩} := by
          rw [ho2old ic (by simp [base2, base1] at hol; omega),
            hoold ic hic (by simp [base2, base1] at hol; omega), hcc]
        have hR3 : tailCl (k + 1) = ((o2[ic]'hic2).clause.erase ⟨4 * (k : ℤ) + 2, true⟩) ∪
            ((o2[out.length + 1]'hm2_idx).clause.erase ⟨4 * (k : ℤ) + 2, false⟩) := by
          rw [hcl_ic, hcl_m2]
          have hp := resolve_peel_neg P (tailCl (k + 1)) (4 * (k : ℤ) + 2)
            (fun b => hP_not _ b (by dsimp [k]; omega))
            (fun b => hnot_in_tail (k + 1) _ b (by dsimp [k]; omega) (by dsimp [k]; omega))
          have hPt : P ∪ tailCl (k + 1) = tailCl (k + 1) := by
            dsimp only [tailCl]; rw [← Finset.union_assoc, Finset.union_idempotent]
          rwa [hPt] at hp
        let o3 := o2 ++ [WResStep.resolve ic (out.length + 1) (4 * (k : ℤ) + 2) (tailCl (k + 1))]
        have hv3 := wRes_append_resolve ho2v hic2 hm2_idx (4 * (k : ℤ) + 2) (tailCl (k + 1))
          (by rw [hcl_ic]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
          (by rw [hcl_m2]; exact Finset.mem_insert_self _ _) hR3
        refine ⟨o3, by simp [o3, ho2l, hol]; omega, hv3, ?_, ?_⟩
        · intro p hp hp'
          rw [List.getElem_append_left (by simp [base2, base1] at hol; omega),
            ho2old p (by simp [base2, base1] at hol; omega),
            hoold p hp (by simp [base2, base1] at hol; omega)]
        · intro hl
          simp [o3, List.getElem_append_right (le_refl _), WResStep.clause, k]
  obtain ⟨out, hol, hoval, _, holast⟩ := hpeel n (le_refl n)
  have hne : out ≠ [] := by intro h; simp [h, base2, base1] at hol; omega
  have htail_empty : tailCl (n + 1) = P := by ext l; simp [tailCl]
  refine ⟨⟨out, hne, hoval⟩, ?_, ?_⟩
  · rw [WResDeriv.conclusion, List.getLast_eq_getElem hne,
      holast (Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega)), htail_empty]
  · change out.length ≤ 15 * n + 15
    have : base2.length = xs.length + 2 := by simp [base2, base1]
    omega

/-- **IOO21 Lemma 20:** `Shifts(W_n /\ D_$)` admits a classical DAG Resolution refutation of
linear length `O(n)` (`<= 480 * n + 639`). -/
theorem ioo21_lemma20_wn_sep_linear_refutation (n : ℕ) :
    ∃ π : WResProof (Shifts (↑(wnClauses n ∪ {sepClause}) : Set (SClause ℤ))),
      π.size ≤ 480 * n + 639 := by
  let F := Shifts (↑(wnClauses n ∪ {sepClause}) : Set (SClause ℤ))
  have hclosed : IsShiftClosed F := isShiftClosed_shifts _
  have hleaf : ∀ bs : List Bool, bs.length = 5 →
      ∃ π : WResProof (restrictList (([0, 1, 2, 3, 4] : List ℤ).zip bs) F),
        π.size ≤ 15 * n + 19 := by
    intro bs hbs
    match bs with
    | [b0, b1, b2, b3, b4] =>
        let ρ : Subst ℤ ℤ := fun v =>
          if v = 0 then Sum.inr b0 else if v = 1 then Sum.inr b1
          else if v = 2 then Sum.inr b2 else if v = 3 then Sum.inr b3
          else if v = 4 then Sum.inr b4 else Sum.inl v
        have hstep_r : ∀ (v : ℤ) (b : Bool) (g : Subst ℤ ℤ) {G : Set (SClause ℤ)},
            (∀ A ∈ F, ∀ E, substClause g A = some E → E ∈ G) →
            ∀ A ∈ F, ∀ E, substClause (Subst.comp (substConst v b) g) A = some E →
              E ∈ restrictFormula v b G := by
          intro v b g G hg A hAF E hAE
          have hc := substExtClause_comp (substConst v b) g A
          rw [hAE] at hc
          cases hga : substClause g A with
          | none => rw [hga] at hc; cases hc
          | some D0 => rw [hga] at hc; exact ⟨D0, hg A hAF D0 hga, hc⟩
        have hρ_sub : ∀ C ∈ F, ∀ D : SClause ℤ, substClause ρ C = some D →
            D ∈ restrictList (([0, 1, 2, 3, 4] : List ℤ).zip [b0, b1, b2, b3, b4]) F := by
          have hcomp_eq : ρ = Subst.comp (substConst 4 b4)
              (Subst.comp (substConst 3 b3)
                (Subst.comp (substConst 2 b2)
                  (Subst.comp (substConst 1 b1) (substConst 0 b0)))) := by
            funext v; unfold ρ Subst.comp substConst
            by_cases h0 : v = 0; · simp [h0]
            · by_cases h1 : v = 1; · simp [h1]
              · by_cases h2 : v = 2; · simp [h2]
                · by_cases h3 : v = 3; · simp [h3]
                  · by_cases h4 : v = 4 <;> simp [h0, h1, h2, h3, h4]
          rw [hcomp_eq]
          refine hstep_r 4 b4 _ (hstep_r 3 b3 _ (hstep_r 2 b2 _ (hstep_r 1 b1 _ ?_)))
          intro A hAF E hAE; exact ⟨A, hAF, hAE⟩
        have h01_case : ∀ (a : ℤ), ρ a = Sum.inr false → ρ (a + 1) = Sum.inr true →
            ∃ π : WResProof (restrictList (([0, 1, 2, 3, 4] : List ℤ).zip [b0, b1, b2, b3, b4]) F),
              π.size ≤ 15 * n + 19 := by
          intro a ha0 ha1
          obtain ⟨d0, hc0, hsz0⟩ := derive_forbid01_from_wn_sep n
          obtain ⟨da, hca, hsza⟩ := wResDeriv_shift hclosed a d0
          have hca_eq : da.conclusion = ({⟨a, true⟩, ⟨a + 1, false⟩} : SClause ℤ) := by
            rw [hca, hc0]; simp [shiftClause_insert, shiftClause_singleton, add_comm (1 : ℤ) a]
          let F' : Set (SClause ℤ) := F ∪ {{⟨a, false⟩}, {⟨a + 1, true⟩}}
          have hv0 : ∀ p (hp : p < da.steps.length), WResStepValid F' da.steps p hp :=
            fun p hp => wResStepValid_mono Set.subset_union_left hp (da.valid p hp)
          let s1 := da.steps ++ [WResStep.axiom_ {⟨a, false⟩}]
          have hv1 := wRes_append_axiom hv0 (Or.inr (Or.inl rfl))
          have hpos : 0 < da.steps.length := List.length_pos_of_ne_nil da.nonempty
          have hl1 : da.steps.length - 1 < s1.length := by simp [s1]
          have hl2 : da.steps.length < s1.length := by simp [s1]
          have hlast_cl : (s1[da.steps.length - 1]'hl1).clause = insert ⟨a, true⟩ {⟨a + 1, false⟩} := by
            rw [List.getElem_append_left (by omega : da.steps.length - 1 < da.steps.length),
              ← List.getLast_eq_getElem da.nonempty]; exact hca_eq
          have hR1 : ({⟨a + 1, false⟩} : SClause ℤ) = ((s1[da.steps.length - 1]'hl1).clause.erase ⟨a, true⟩) ∪
              ((s1[da.steps.length]'hl2).clause.erase ⟨a, false⟩) := by
            rw [hlast_cl, List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero, WResStep.clause]
            have hp := resolve_peel_pos (∅ : SClause ℤ) {⟨a + 1, false⟩} a (fun _ => Finset.notMem_empty _)
              (fun b hm => by simp only [Finset.mem_singleton, SLit.mk.injEq] at hm; omega)
            simp only [Finset.empty_union] at hp; exact hp
          let s2 := s1 ++ [WResStep.resolve (da.steps.length - 1) da.steps.length a {⟨a + 1, false⟩}]
          have hv2 := wRes_append_resolve hv1 hl1 hl2 a _ (by rw [hlast_cl]; exact Finset.mem_insert_self _ _)
            (by rw [List.getElem_append_right (le_refl _)]; simp [WResStep.clause]) hR1
          let s3 := s2 ++ [WResStep.axiom_ {⟨a + 1, true⟩}]
          have hv3 := wRes_append_axiom hv2 (Or.inr (Or.inr rfl))
          have h3a : da.steps.length + 2 < s3.length := by simp [s3, s2, s1]
          have h3b : da.steps.length + 1 < s3.length := by simp [s3, s2, s1]
          have hs3b : (s3[da.steps.length + 1]'h3b).clause = {⟨a + 1, false⟩} := by
            have hs1l : s1.length = da.steps.length + 1 := by simp [s1]
            rw [List.getElem_append_left (by simp [s2, hs1l] : da.steps.length + 1 < s2.length)]
            simp [s2, List.getElem_append_right (by omega : s1.length ≤ da.steps.length + 1), hs1l, WResStep.clause]
          have hs3a : (s3[da.steps.length + 2]'h3a).clause = {⟨a + 1, true⟩} := by
            have hs2l : s2.length = da.steps.length + 2 := by simp [s2, s1]
            simp [s3, List.getElem_append_right (by omega : s2.length ≤ da.steps.length + 2), hs2l, WResStep.clause]
          have hR2 : (∅ : SClause ℤ) = ((s3[da.steps.length + 2]'h3a).clause.erase ⟨a + 1, true⟩) ∪
              ((s3[da.steps.length + 1]'h3b).clause.erase ⟨a + 1, false⟩) := by rw [hs3a, hs3b]; simp
          let s4 := s3 ++ [WResStep.resolve (da.steps.length + 2) (da.steps.length + 1) (a + 1) ∅]
          have hv4 := wRes_append_resolve hv3 h3a h3b (a + 1) ∅ (by rw [hs3a]; exact Finset.mem_singleton_self _)
            (by rw [hs3b]; exact Finset.mem_singleton_self _) hR2
          let πF' : WResProof F' := ⟨⟨s4, by simp [s4], hv4⟩, by simp [s4, WResStep.clause]⟩
          obtain ⟨πρ, _, hszρ⟩ := wResProof_subst_subclause ρ πF'
          have hsub : substFormula ρ F' ⊆
              restrictList (([0, 1, 2, 3, 4] : List ℤ).zip [b0, b1, b2, b3, b4]) F := by
            rintro D ⟨C, hCF', hCD, _⟩
            rcases hCF' with hC | (rfl | rfl)
            · exact hρ_sub C hC D hCD
            · rw [(substClause_eq_none_iff _ _).mpr ⟨⟨a, false⟩, Finset.mem_singleton_self _, ha0⟩] at hCD; cases hCD
            · rw [(substClause_eq_none_iff _ _).mpr ⟨⟨a + 1, true⟩, Finset.mem_singleton_self _, ha1⟩] at hCD; cases hCD
          refine ⟨⟨⟨πρ.steps, πρ.nonempty, fun k hk => wResStepValid_mono hsub hk (πρ.valid k hk)⟩, πρ.refutes⟩, ?_⟩
          have hlen4 : πF'.size = da.size + 4 := by
            simp only [WResProof.size, WResDeriv.size, πF', s4, s3, s2, s1, List.length_append, List.length_singleton]
          change πρ.size ≤ 15 * n + 19; omega
        have hno01_case :
            [some b0, some b1, some b2, some b3, some b4] ∈ no01Patterns →
            ∃ π : WResProof (restrictList (([0, 1, 2, 3, 4] : List ℤ).zip [b0, b1, b2, b3, b4]) F),
              π.size ≤ 15 * n + 19 := by
          intro hmem
          let pat : PartialStr := [some b0, some b1, some b2, some b3, some b4]
          have hpatF : forbidPattern pat ∈ F :=
            mem_shifts_self (Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                (List.mem_toFinset.mpr (List.mem_map_of_mem hmem))))))
          have hsub_empty : substClause ρ (forbidPattern pat) = some ∅ := by
            rw [substClause_eq_some_iff]
            refine ⟨?_, fun l' => ?_⟩
            · intro l hl hbad
              obtain ⟨j, hj, b, hp, rfl⟩ := mem_forbidPattern.mp hl
              have hj5 : j < 5 := hj
              interval_cases j <;> (simp [pat] at hp; subst hp; simp [ρ] at hbad)
            · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
              intro l hl hτ _
              obtain ⟨j, hj, b, hp, rfl⟩ := mem_forbidPattern.mp hl
              have hj5 : j < 5 := hj
              interval_cases j <;> simp [ρ] at hτ
          have hempty_mem : (∅ : SClause ℤ) ∈
              restrictList (([0, 1, 2, 3, 4] : List ℤ).zip [b0, b1, b2, b3, b4]) F :=
            hρ_sub (forbidPattern pat) hpatF ∅ hsub_empty
          refine ⟨⟨⟨[.axiom_ ∅], List.cons_ne_nil _ _, fun k hk => ?_⟩, rfl⟩, by
            simp [WResProof.size]⟩
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact hempty_mem
        by_cases h01 : b0 = false ∧ b1 = true
        · exact h01_case 0 (by simp [ρ, h01.1]) (by simp [ρ, h01.2])
        · by_cases h12 : b1 = false ∧ b2 = true
          · exact h01_case 1 (by simp [ρ, h12.1]) (by simp [ρ, h12.2])
          · by_cases h23 : b2 = false ∧ b3 = true
            · exact h01_case 2 (by simp [ρ, h23.1]) (by simp [ρ, h23.2])
            · by_cases h34 : b3 = false ∧ b4 = true
              · exact h01_case 3 (by simp [ρ, h34.1]) (by simp [ρ, h34.2])
              · exact hno01_case (by
                  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
                    simp_all [no01Patterns])
  obtain ⟨π, hsz⟩ := wResProof_case_split_list ([0, 1, 2, 3, 4] : List ℤ) F (15 * n + 19) hleaf
  refine ⟨π, ?_⟩
  have hcalc : 2 ^ ([0, 1, 2, 3, 4] : List ℤ).length * (15 * n + 19 + 1) - 1 = 480 * n + 639 := by
    simp; omega
  omega

/-! ## Section 2: Separating Formula `Psi_n`, Claim 23, and `O(n^2)` Shift-Res UB (`[IOO21-E3, E4]`) -/

/-- Variable indices of the `n` counter data bits inside block `b : Int`:
bit `j : Fin n` sits at `b * 4(n+1) + 4*j + 7` (matching 1-based `8, 12, ..., 4n+4` for `b = 0`). -/
def blockVars (n : ℕ) (b : ℤ) : Fin n → ℤ :=
  fun j => b * (blockMod n : ℤ) + 4 * (j.val : ℤ) + 7

/-- `blockVars n b` is injective for every `b : Int`. -/
theorem blockVars_injective (n : ℕ) (b : ℤ) : Function.Injective (blockVars n b) := by
  intro i j h
  unfold blockVars at h
  exact Fin.ext (by omega)

/-- Distinct blocks `b1 != b2` have pairwise-disjoint `blockVars` ranges. -/
theorem blockVars_disjoint (n : ℕ) {b₁ b₂ : ℤ} (hne : b₁ ≠ b₂) (i j : Fin n) :
    blockVars n b₁ i ≠ blockVars n b₂ j := by
  unfold blockVars blockMod; have hi := i.isLt; have hj := j.isLt; intro h
  have hdiff : (b₁ - b₂) * (4 * ((n + 1 : ℕ) : ℤ)) = 4 * (j.val : ℤ) - 4 * (i.val : ℤ) := by push_cast at h ⊢; linarith
  have hbound1 : -(4 * ((n + 1 : ℕ) : ℤ)) < 4 * (j.val : ℤ) - 4 * (i.val : ℤ) := by push_cast; omega
  have hbound2 : 4 * (j.val : ℤ) - 4 * (i.val : ℤ) < 4 * ((n + 1 : ℕ) : ℤ) := by push_cast; omega
  have hmpos : (0 : ℤ) < 4 * ((n + 1 : ℕ) : ℤ) := by push_cast; omega
  have : b₁ - b₂ = 0 := by
    by_contra hb
    rcases lt_or_gt_of_ne hb with hlt | hgt <;> nlinarith
  exact hne (sub_eq_zero.mp this)

/-- The 4 clauses of `V_n` asserting that `$` at `0..3` implies `$` at `m..m+3` (`m = 4*(n+1)`). -/
def vnClauses (n : ℕ) : Finset (SClause ℤ) :=
  let m : ℤ := (blockMod n : ℤ)
  { sepClause ∪ {⟨m, false⟩}, sepClause ∪ {⟨m + 1, true⟩}, sepClause ∪ {⟨m + 2, false⟩}, sepClause ∪ {⟨m + 3, false⟩} }

/-- Finite base clause set for the separating formula `Psi_n` (`1 <= n`). -/
def psiBase (n : ℕ) (hn : 1 ≤ n) : Finset (SClause ℤ) :=
  wnClauses n ∪
  (stepClauses n 0 (by omega) (blockVars n 0) (blockVars n 1)).image (fun C => sepClause ∪ C) ∪
  vnClauses n ∪
  {sepClause ∪ {⟨7, false⟩}}

/-- The infinite separating Shift-CNF formula `Psi_n = Shifts(psiBase n hn)` of Section 4.2. -/
def psiShiftCNF (n : ℕ) (hn : 1 ≤ n) : Set (SClause ℤ) :=
  Shifts (↑(psiBase n hn) : Set (SClause ℤ))

/-- Helper: preserving `ShiftResStepValid` when enlarging the axiom set `F <= G`. -/
theorem shiftResStepValid_mono {F G : Set (SClause ℤ)} (hsub : F ⊆ G)
    {steps : List ShiftResStep} {k : ℕ} (hk : k < steps.length)
    (hv : ShiftResStepValid F steps k hk) : ShiftResStepValid G steps k hk := by
  unfold ShiftResStepValid at hv ⊢
  cases hsk : steps[k]'hk with
  | axiom_ C => rw [hsk] at hv; exact hsub hv
  | weaken i C => rw [hsk] at hv; exact hv
  | resolve i j v C => rw [hsk] at hv; exact hv
  | shift i d C => rw [hsk] at hv; exact hv

/-- Helper: preserving `ShiftResStepValid` when appending steps on the right. -/
theorem shiftResStepValid_append_left {F : Set (SClause ℤ)} {xs ys : List ShiftResStep}
    {k : ℕ} (hk : k < xs.length) (hv : ShiftResStepValid F xs k hk) :
    ShiftResStepValid F (xs ++ ys) k (Nat.lt_of_lt_of_le hk (by simp)) := by
  unfold ShiftResStepValid at hv ⊢
  rw [List.getElem_append_left hk]
  cases hsk : xs[k]'hk with
  | axiom_ C => rw [hsk] at hv; exact hv
  | weaken i C =>
      rw [hsk] at hv; obtain ⟨hi, hsub⟩ := hv
      exact ⟨hi, by simpa [List.getElem_append_left (Nat.lt_trans hi hk)] using hsub⟩
  | resolve i j v C =>
      rw [hsk] at hv; obtain ⟨hi, hj, h1, h2, hC⟩ := hv
      refine ⟨hi, hj, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_left (Nat.lt_trans hi hk)] using h1
      · simpa [List.getElem_append_left (Nat.lt_trans hj hk)] using h2
      · simpa [List.getElem_append_left (Nat.lt_trans hi hk),
          List.getElem_append_left (Nat.lt_trans hj hk)] using hC
  | shift i d C =>
      rw [hsk] at hv; obtain ⟨hi, hC⟩ := hv
      exact ⟨hi, by simpa [List.getElem_append_left (Nat.lt_trans hi hk)] using hC⟩

/-- Helper: append an axiom step to a valid `ShiftResStep` list. -/
private theorem shiftRes_append_axiom {F : Set (SClause ℤ)} {xs : List ShiftResStep}
    (hv : ∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp) {A : SClause ℤ} (hA : A ∈ F) :
    ∀ p (hp : p < (xs ++ [ShiftResStep.axiom_ A]).length),
      ShiftResStepValid F (xs ++ [ShiftResStep.axiom_ A]) p hp := by
  intro p hp
  by_cases hp0 : p < xs.length; · exact shiftResStepValid_append_left hp0 (hv p hp0)
  · have hpeq : p = xs.length := by simp at hp; omega
    subst hpeq; unfold ShiftResStepValid
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]; exact hA

/-- Helper: append a resolution step to a valid `ShiftResStep` list. -/
private theorem shiftRes_append_resolve {F : Set (SClause ℤ)} {xs : List ShiftResStep}
    (hv : ∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp)
    {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) (v : ℤ) (R : SClause ℤ)
    (h1 : (⟨v, true⟩ : SLit ℤ) ∈ (xs[i]'hi).clause)
    (h2 : (⟨v, false⟩ : SLit ℤ) ∈ (xs[j]'hj).clause)
    (hR : R = ((xs[i]'hi).clause.erase ⟨v, true⟩) ∪ ((xs[j]'hj).clause.erase ⟨v, false⟩)) :
    ∀ p (hp : p < (xs ++ [ShiftResStep.resolve i j v R]).length),
      ShiftResStepValid F (xs ++ [ShiftResStep.resolve i j v R]) p hp := by
  intro p hp
  by_cases hp0 : p < xs.length; · exact shiftResStepValid_append_left hp0 (hv p hp0)
  · have hpeq : p = xs.length := by simp at hp; omega
    subst hpeq; unfold ShiftResStepValid
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hi, hj, by simpa [List.getElem_append_left hi] using h1,
      by simpa [List.getElem_append_left hj] using h2,
      by simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hR⟩

/-- Helper: append a shift step to a valid `ShiftResStep` list. -/
private theorem shiftRes_append_shift {F : Set (SClause ℤ)} {xs : List ShiftResStep}
    (hv : ∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp)
    {i : ℕ} (hi : i < xs.length) (d : ℤ) :
    ∀ p (hp : p < (xs ++ [ShiftResStep.shift i d (shiftClause d (xs[i]'hi).clause)]).length),
      ShiftResStepValid F (xs ++ [ShiftResStep.shift i d (shiftClause d (xs[i]'hi).clause)]) p hp := by
  intro p hp
  by_cases hp0 : p < xs.length; · exact shiftResStepValid_append_left hp0 (hv p hp0)
  · have hpeq : p = xs.length := by simp at hp; omega
    subst hpeq; unfold ShiftResStepValid
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hi, by simp [List.getElem_append_left hi]⟩

/-- Core 4-step resolution gadget: given a valid `ShiftResStep` list containing
`D_$ \/ shiftClause d D_$ \/ C` (or `shiftClause d D_$ \/ C`) together with the four clauses
`D_$ \/ ~x_d`, `D_$ \/ x_{d+1}`, `D_$ \/ ~x_{d+2}`, `D_$ \/ ~x_{d+3}` (`4 <= d`, `{d..d+3}`
disjoint from `C.vars`), appends 4 resolution steps deriving `D_$ \/ C`. -/
private theorem shiftRes_elim_shifted_sep {F : Set (SClause ℤ)} {xs : List ShiftResStep}
    (hv : ∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp)
    {d : ℤ} (hd4 : 4 ≤ d) {C : SClause ℤ}
    (hCdisj : ∀ r : ℤ, 0 ≤ r → r < 4 → (d + r) ∉ C.vars)
    {idxC i0 i1 i2 i3 : ℕ}
    (hC : idxC < xs.length) (hi0 : i0 < xs.length) (hi1 : i1 < xs.length)
    (hi2 : i2 < xs.length) (hi3 : i3 < xs.length)
    (hclC : (xs[idxC]'hC).clause = shiftClause d sepClause ∪ C ∨
      (xs[idxC]'hC).clause = sepClause ∪ shiftClause d sepClause ∪ C)
    (hcl0 : (xs[i0]'hi0).clause = sepClause ∪ {⟨d, false⟩})
    (hcl1 : (xs[i1]'hi1).clause = sepClause ∪ {⟨d + 1, true⟩})
    (hcl2 : (xs[i2]'hi2).clause = sepClause ∪ {⟨d + 2, false⟩})
    (hcl3 : (xs[i3]'hi3).clause = sepClause ∪ {⟨d + 3, false⟩}) :
    ∃ ys : List ShiftResStep,
      ys.length = xs.length + 4 ∧
      (∀ p (hp : p < ys.length), ShiftResStepValid F ys p hp) ∧
      (∀ p (hp : p < xs.length) (hp' : p < ys.length), (ys[p]'hp').clause = (xs[p]'hp).clause) ∧
      (∀ (hl : xs.length + 3 < ys.length), (ys[xs.length + 3]'hl).clause = sepClause ∪ C) := by
  have hsepD : shiftClause d sepClause =
      ({⟨d, true⟩, ⟨d + 1, false⟩, ⟨d + 2, true⟩, ⟨d + 3, true⟩} : SClause ℤ) := by
    rw [sepClause_eq]
    simp [shiftClause_insert, shiftClause_singleton, add_comm (1 : ℤ) d, add_comm (2 : ℤ) d,
      add_comm (3 : ℤ) d]
  have hsep_not : ∀ (r : ℤ) (b : Bool), 0 ≤ r → r < 4 → (⟨d + r, b⟩ : SLit ℤ) ∉ sepClause := by
    intro r b hr1 hr2 hm
    rw [sepClause_eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, SLit.mk.injEq] at hm
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hC_not : ∀ (r : ℤ) (b : Bool), 0 ≤ r → r < 4 → (⟨d + r, b⟩ : SLit ℤ) ∉ C := fun r b h1 h2 hm =>
    hCdisj r h1 h2 (Finset.mem_image.mpr ⟨⟨d + r, b⟩, hm, rfl⟩)
  let M3 : SClause ℤ := insert ⟨d + 3, true⟩ (sepClause ∪ C)
  let M2 : SClause ℤ := insert ⟨d + 2, true⟩ M3
  let M1 : SClause ℤ := insert ⟨d + 1, false⟩ M2
  have hnot_sc : ∀ (r : ℤ) (b : Bool), 0 ≤ r → r < 4 → (⟨d + r, b⟩ : SLit ℤ) ∉ sepClause ∪ C := by
    intro r b h1 h2 hm
    rcases Finset.mem_union.mp hm with hS | hCm
    · exact hsep_not r b h1 h2 hS
    · exact hC_not r b h1 h2 hCm
  have hR1 : M1 = ((xs[idxC]'hC).clause.erase ⟨d, true⟩) ∪ ((xs[i0]'hi0).clause.erase ⟨d, false⟩) := by
    rw [hcl0]
    rcases hclC with hEq | hEq
    · let Q1 : SClause ℤ := {⟨d + 1, false⟩, ⟨d + 2, true⟩, ⟨d + 3, true⟩} ∪ C
      have hCeq : (xs[idxC]'hC).clause = insert ⟨d, true⟩ Q1 := by
        rw [hEq, hsepD]; ext l; simp only [Q1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hM1 : M1 = sepClause ∪ Q1 := by
        ext l; simp only [M1, M2, M3, Q1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hCeq, hM1]
      exact resolve_peel_pos sepClause Q1 d (fun b => by simpa using hsep_not 0 b (by omega) (by omega))
        (fun b hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · simp only [Finset.mem_insert, Finset.mem_singleton, SLit.mk.injEq] at h1
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          · exact hC_not 0 b (by omega) (by omega) (by simpa using h2))
    · have hCeq : (xs[idxC]'hC).clause = insert ⟨d, true⟩ M1 := by
        rw [hEq, hsepD]; ext l
        simp only [M1, M2, M3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hPM1 : sepClause ∪ M1 = M1 := by
        ext l; simp only [M1, M2, M3, Finset.mem_union, Finset.mem_insert]; tauto
      rw [hCeq]
      have hp := resolve_peel_pos sepClause M1 d (fun b => by simpa using hsep_not 0 b (by omega) (by omega))
        (fun b hm => by
          simp only [M1, M2, M3, Finset.mem_insert, SLit.mk.injEq] at hm
          rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hsc
          · omega
          · omega
          · omega
          · exact hnot_sc 0 b (by omega) (by omega) (by simpa using hsc))
      rwa [hPM1] at hp
  have hmemC0 : (⟨d, true⟩ : SLit ℤ) ∈ (xs[idxC]'hC).clause := by
    rcases hclC with hEq | hEq <;> rw [hEq, hsepD] <;> simp
  let s1 := xs ++ [ShiftResStep.resolve idxC i0 d M1]
  have hv1 := shiftRes_append_resolve hv hC hi0 d M1 hmemC0
    (by rw [hcl0]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR1
  have hi1_1 : i1 < s1.length := Nat.lt_trans hi1 (by simp [s1])
  have hm1_1 : xs.length < s1.length := by simp [s1]
  have hR2 : M2 = ((s1[i1]'hi1_1).clause.erase ⟨d + 1, true⟩) ∪
      ((s1[xs.length]'hm1_1).clause.erase ⟨d + 1, false⟩) := by
    rw [List.getElem_append_left hi1, hcl1, List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, ShiftResStep.clause, M1]
    have hPM2 : sepClause ∪ M2 = M2 := by ext l; simp only [M2, M3, Finset.mem_union, Finset.mem_insert]; tauto
    have hp := resolve_peel_neg sepClause M2 (d + 1) (fun b => hsep_not 1 b (by omega) (by omega))
      (fun b hm => by
        simp only [M2, M3, Finset.mem_insert, SLit.mk.injEq] at hm
        rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | hsc
        · omega
        · omega
        · exact hnot_sc 1 b (by omega) (by omega) hsc)
    rwa [hPM2] at hp
  let s2 := s1 ++ [ShiftResStep.resolve i1 xs.length (d + 1) M2]
  have hv2 := shiftRes_append_resolve hv1 hi1_1 hm1_1 (d + 1) M2
    (by rw [List.getElem_append_left hi1, hcl1]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    (by rw [List.getElem_append_right (le_refl _)]; simp [ShiftResStep.clause, M1]) hR2
  have hm2_2 : xs.length + 1 < s2.length := by simp [s2, s1]
  have hi2_2 : i2 < s2.length := Nat.lt_trans hi2 (by simp [s2, s1])
  have hs1l : s1.length = xs.length + 1 := by simp [s1]
  have hcl_m2 : (s2[xs.length + 1]'hm2_2).clause = M2 := by
    simp [s2, List.getElem_append_right (by omega : s1.length ≤ xs.length + 1), hs1l, ShiftResStep.clause]
  have hcl_i2 : (s2[i2]'hi2_2).clause = sepClause ∪ {⟨d + 2, false⟩} := by
    rw [List.getElem_append_left (Nat.lt_trans hi2 (by simp [s1])), List.getElem_append_left hi2, hcl2]
  have hR3 : M3 = ((s2[xs.length + 1]'hm2_2).clause.erase ⟨d + 2, true⟩) ∪
      ((s2[i2]'hi2_2).clause.erase ⟨d + 2, false⟩) := by
    rw [hcl_m2, hcl_i2]
    have hPM3 : sepClause ∪ M3 = M3 := by ext l; simp only [M3, Finset.mem_union, Finset.mem_insert]; tauto
    have hp := resolve_peel_pos sepClause M3 (d + 2) (fun b => hsep_not 2 b (by omega) (by omega))
      (fun b hm => by
        simp only [M3, Finset.mem_insert, SLit.mk.injEq] at hm
        rcases hm with ⟨h, _⟩ | hsc
        · omega
        · exact hnot_sc 2 b (by omega) (by omega) hsc)
    rwa [hPM3] at hp
  let s3 := s2 ++ [ShiftResStep.resolve (xs.length + 1) i2 (d + 2) M3]
  have hv3 := shiftRes_append_resolve hv2 hm2_2 hi2_2 (d + 2) M3
    (by rw [hcl_m2]; exact Finset.mem_insert_self _ _)
    (by rw [hcl_i2]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR3
  have hm3_3 : xs.length + 2 < s3.length := by simp [s3, s2, s1]
  have hi3_3 : i3 < s3.length := Nat.lt_trans hi3 (by simp [s3, s2, s1])
  have hs2l : s2.length = xs.length + 2 := by simp [s2, hs1l]
  have hcl_m3 : (s3[xs.length + 2]'hm3_3).clause = M3 := by
    simp [s3, List.getElem_append_right (by omega : s2.length ≤ xs.length + 2), hs2l, ShiftResStep.clause]
  have hcl_i3 : (s3[i3]'hi3_3).clause = sepClause ∪ {⟨d + 3, false⟩} := by
    rw [List.getElem_append_left (Nat.lt_trans hi3 (by omega)),
      List.getElem_append_left (Nat.lt_trans hi3 (by simp [s1])), List.getElem_append_left hi3, hcl3]
  have hR4 : sepClause ∪ C = ((s3[xs.length + 2]'hm3_3).clause.erase ⟨d + 3, true⟩) ∪
      ((s3[i3]'hi3_3).clause.erase ⟨d + 3, false⟩) := by
    rw [hcl_m3, hcl_i3]
    have hp := resolve_peel_pos sepClause (sepClause ∪ C) (d + 3)
      (fun b => hsep_not 3 b (by omega) (by omega)) (fun b => hnot_sc 3 b (by omega) (by omega))
    rwa [← Finset.union_assoc, Finset.union_idempotent] at hp
  let ys := s3 ++ [ShiftResStep.resolve (xs.length + 2) i3 (d + 3) (sepClause ∪ C)]
  have hv4 := shiftRes_append_resolve hv3 hm3_3 hi3_3 (d + 3) (sepClause ∪ C)
    (by rw [hcl_m3]; exact Finset.mem_insert_self _ _)
    (by rw [hcl_i3]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR4
  have hs3l : s3.length = xs.length + 3 := by simp [s3, hs2l]
  refine ⟨ys, by simp [ys, hs3l], hv4,
    fun p hp hp' => by
      have h1 : p < s1.length := by omega
      have h2 : p < s2.length := by omega
      have h3 : p < s3.length := by omega
      simp only [ys, List.getElem_append_left h3, s3, List.getElem_append_left h2,
        s2, List.getElem_append_left h1, s1, List.getElem_append_left hp],
    fun hl => by simp [ys, List.getElem_append_right (by omega : s3.length ≤ xs.length + 3), hs3l, ShiftResStep.clause]⟩

/-- Helper: embed a `WResDeriv H` into an existing valid `ShiftResStep` list `xs` whenever every
axiom `A in H` is already present at some index in `xs`, adding exact length `d.size`. -/
private theorem shiftRes_embed_wResDeriv {F H : Set (SClause ℤ)} {xs : List ShiftResStep}
    (hv : ∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp)
    (d : WResDeriv H)
    (hax : ∀ A ∈ H, ∃ (idx : ℕ) (hidx : idx < xs.length), (xs[idx]'hidx).clause = A) :
    ∃ ys : List ShiftResStep,
      ys.length = xs.length + d.size ∧
      (∀ p (hp : p < ys.length), ShiftResStepValid F ys p hp) ∧
      (∀ p (hp : p < xs.length) (hp' : p < ys.length), (ys[p]'hp').clause = (xs[p]'hp).clause) ∧
      (∀ (hl : xs.length + d.size - 1 < ys.length),
        (ys[xs.length + d.size - 1]'hl).clause = d.conclusion) := by
  classical
  let mapS : WResStep ℤ → ShiftResStep
    | .axiom_ A =>
        if h : A ∈ H then .weaken (Classical.choose (hax A h)) A else .axiom_ A
    | .weaken i C => .weaken (i + xs.length) C
    | .resolve i j v C => .resolve (i + xs.length) (j + xs.length) v C
  have hcl : ∀ s : WResStep ℤ, (mapS s).clause = s.clause := by
    intro s; cases s with
    | axiom_ A => dsimp only [mapS]; split_ifs <;> rfl
    | weaken _ _ => rfl
    | resolve _ _ _ _ => rfl
  let ys := xs ++ d.steps.map mapS
  have hlen : ys.length = xs.length + d.size := by simp [ys, WResDeriv.size]
  have hval : ∀ p (hp : p < ys.length), ShiftResStepValid F ys p hp := by
    intro p hp
    by_cases hp0 : p < xs.length
    · exact shiftResStepValid_append_left hp0 (hv p hp0)
    · have hge : xs.length ≤ p := by omega
      have hkd : p - xs.length < d.steps.length := by simp [ys] at hp; omega
      have hdv := d.valid (p - xs.length) hkd
      unfold ShiftResStepValid
      rw [List.getElem_append_right hge, List.getElem_map]
      unfold WResStepValid at hdv
      cases hsd : d.steps[p - xs.length]'hkd with
      | axiom_ A =>
          rw [hsd] at hdv
          dsimp only [mapS]
          simp only [hdv, ↓reduceDIte]
          obtain ⟨hidx, hclA⟩ := Classical.choose_spec (hax A hdv)
          refine ⟨by omega, ?_⟩
          rw [List.getElem_append_left hidx, hclA]
      | weaken i C =>
          rw [hsd] at hdv; obtain ⟨hi, hsub⟩ := hdv
          exact ⟨by omega, by
            rw [List.getElem_append_right (by omega : xs.length ≤ i + xs.length)]
            simpa only [Nat.add_sub_cancel, List.getElem_map, hcl] using hsub⟩
      | resolve i j v C =>
          rw [hsd] at hdv; obtain ⟨hi, hj, h1, h2, hC⟩ := hdv
          exact ⟨by omega, by omega,
            by rw [List.getElem_append_right (by omega : xs.length ≤ i + xs.length)]
               simpa only [Nat.add_sub_cancel, List.getElem_map, hcl] using h1,
            by rw [List.getElem_append_right (by omega : xs.length ≤ j + xs.length)]
               simpa only [Nat.add_sub_cancel, List.getElem_map, hcl] using h2,
            by rw [List.getElem_append_right (by omega : xs.length ≤ i + xs.length),
                 List.getElem_append_right (by omega : xs.length ≤ j + xs.length)]
               simpa only [Nat.add_sub_cancel, List.getElem_map, hcl] using hC⟩
  refine ⟨ys, hlen, hval, fun p hp hp' => by simp [ys, List.getElem_append_left hp], fun hl => ?_⟩
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  have hge : xs.length ≤ xs.length + d.size - 1 := by unfold WResDeriv.size; omega
  rw [List.getElem_append_right hge]
  have hsub : xs.length + d.size - 1 - xs.length = d.steps.length - 1 := by
    unfold WResDeriv.size; omega
  simp only [List.getElem_map, hcl, hsub, ← List.getLast_eq_getElem d.nonempty]
  rfl

/-- **IOO21 Claim 23:** from `Shifts(V_n)`, a single `Shift-Resolution` derivation of length
`4 + 20 * n` derives all four separator-propagation clauses
`D_$ \/ ~x_{2^l m}`, `D_$ \/ x_{2^l m + 1}`, `D_$ \/ ~x_{2^l m + 2}`, `D_$ \/ ~x_{2^l m + 3}`
for every `0 <= l <= n` (`m = 4 * (n + 1)`). -/
theorem ioo21_claim23_sep_doubling (n : ℕ) :
    let m : ℤ := (blockMod n : ℤ)
    ∃ d : ShiftResDeriv (Shifts (↑(vnClauses n) : Set (SClause ℤ))),
      d.size = 4 + 20 * n ∧
      ∀ ℓ : ℕ, ℓ ≤ n →
        (∃ (i0 : ℕ) (h0 : i0 < d.steps.length),
          (d.steps[i0]'h0).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m, false⟩}) ∧
        (∃ (i1 : ℕ) (h1 : i1 < d.steps.length),
          (d.steps[i1]'h1).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m + 1, true⟩}) ∧
        (∃ (i2 : ℕ) (h2 : i2 < d.steps.length),
          (d.steps[i2]'h2).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m + 2, false⟩}) ∧
        (∃ (i3 : ℕ) (h3 : i3 < d.steps.length),
          (d.steps[i3]'h3).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m + 3, false⟩}) := by
  intro m
  let F := Shifts (↑(vnClauses n) : Set (SClause ℤ))
  have hm4 : 4 ≤ m := by dsimp [m]; unfold blockMod; omega
  have hbuild : ∀ L : ℕ,
      ∃ xs : List ShiftResStep,
        xs.length = 4 + 20 * L ∧
        (∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp) ∧
        ∀ ℓ : ℕ, ℓ ≤ L →
          (∃ (i0 : ℕ) (h0 : i0 < xs.length), (xs[i0]'h0).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m, false⟩}) ∧
          (∃ (i1 : ℕ) (h1 : i1 < xs.length), (xs[i1]'h1).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m + 1, true⟩}) ∧
          (∃ (i2 : ℕ) (h2 : i2 < xs.length), (xs[i2]'h2).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m + 2, false⟩}) ∧
          (∃ (i3 : ℕ) (h3 : i3 < xs.length), (xs[i3]'h3).clause = sepClause ∪ {⟨(2 ^ ℓ : ℤ) * m + 3, false⟩}) := by
    intro L
    induction L with
    | zero =>
        let xs : List ShiftResStep :=
          [ .axiom_ (sepClause ∪ {⟨m, false⟩}), .axiom_ (sepClause ∪ {⟨m + 1, true⟩}),
            .axiom_ (sepClause ∪ {⟨m + 2, false⟩}), .axiom_ (sepClause ∪ {⟨m + 3, false⟩}) ]
        have hval : ∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp := by
          intro p hp; have hp4 : p < 4 := hp
          interval_cases p <;> exact mem_shifts_self (Finset.mem_coe.mpr (by simp [vnClauses, m]))
        refine ⟨xs, rfl, hval, fun ℓ hℓ => ?_⟩
        have hℓ0 : ℓ = 0 := by omega
        subst hℓ0
        exact ⟨⟨0, by simp [xs], by simp [xs, ShiftResStep.clause]⟩,
          ⟨1, by simp [xs], by simp [xs, ShiftResStep.clause]⟩,
          ⟨2, by simp [xs], by simp [xs, ShiftResStep.clause]⟩,
          ⟨3, by simp [xs], by simp [xs, ShiftResStep.clause]⟩⟩
    | succ L ih =>
        obtain ⟨xs, hlen, hval, hinv⟩ := ih
        obtain ⟨⟨i0, h0, hc0⟩, ⟨i1, h1, hc1⟩, ⟨i2, h2, hc2⟩, ⟨i3, h3, hc3⟩⟩ := hinv L (le_refl L)
        let d : ℤ := (2 ^ L : ℤ) * m
        have hd4 : 4 ≤ d := by
          have hp : (1 : ℤ) ≤ (2 ^ L : ℤ) := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        have h2d : (2 ^ (L + 1) : ℤ) * m = d + d := by dsimp [d]; rw [pow_succ]; ring
        -- Shift one clause `sepClause \/ {<d + off, b>}` by `d` and eliminate `shiftClause d sepClause` (5 steps).
        have hstep1 : ∀ (off : ℤ) (b : Bool) (hbo : 0 ≤ off ∧ off < 4)
            (cur : List ShiftResStep) (hcv : ∀ p (hp : p < cur.length), ShiftResStepValid F cur p hp)
            (hlen_c : xs.length ≤ cur.length)
            (hold : ∀ p (hp : p < xs.length) (hp' : p < cur.length), (cur[p]'hp').clause = (xs[p]'hp).clause)
            (isrc : ℕ) (hisrc : isrc < xs.length)
            (hcsrc : (xs[isrc]'hisrc).clause = sepClause ∪ {⟨d + off, b⟩}),
            ∃ nxt : List ShiftResStep,
              nxt.length = cur.length + 5 ∧
              (∀ p (hp : p < nxt.length), ShiftResStepValid F nxt p hp) ∧
              (∀ p (hp : p < cur.length) (hp' : p < nxt.length), (nxt[p]'hp').clause = (cur[p]'hp).clause) ∧
              (∀ (hl : cur.length + 4 < nxt.length),
                (nxt[cur.length + 4]'hl).clause = sepClause ∪ {⟨(2 ^ (L + 1) : ℤ) * m + off, b⟩}) := by
          intro off b ⟨ho1, ho2⟩ cur hcv hlen_c hold isrc hisrc hcsrc
          have hisrc_c : isrc < cur.length := by omega
          let c1 := cur ++ [ShiftResStep.shift isrc d (shiftClause d (cur[isrc]'hisrc_c).clause)]
          have hc1v := shiftRes_append_shift hcv hisrc_c d
          have hsh_eq : (c1[cur.length]'(by simp [c1])).clause =
              shiftClause d sepClause ∪ {⟨(2 ^ (L + 1) : ℤ) * m + off, b⟩} := by
            have hget : (c1[cur.length]'(by simp [c1])).clause = shiftClause d (cur[isrc]'hisrc_c).clause := by
              rw [List.getElem_append_right (le_refl _)]; simp [ShiftResStep.clause]
            rw [hget, hold isrc hisrc hisrc_c, hcsrc, shiftClause_union, shiftClause_singleton,
              show d + off + d = (2 ^ (L + 1) : ℤ) * m + off by omega]
          have hdisj : ∀ r : ℤ, 0 ≤ r → r < 4 →
              (d + r) ∉ ({⟨(2 ^ (L + 1) : ℤ) * m + off, b⟩} : SClause ℤ).vars := fun r hr1 hr2 hm => by
            simp only [SClause.vars, Finset.image_singleton, Finset.mem_singleton] at hm; omega
          have hc1l : c1.length = cur.length + 1 := by simp [c1]
          obtain ⟨nxt, hnlen, hnv, hnold, hnlast⟩ := shiftRes_elim_shifted_sep hc1v hd4 hdisj
            (idxC := cur.length) (i0 := i0) (i1 := i1) (i2 := i2) (i3 := i3)
            (by rw [hc1l]; omega) (by rw [hc1l]; omega) (by rw [hc1l]; omega)
            (by rw [hc1l]; omega) (by rw [hc1l]; omega) (Or.inl hsh_eq)
            (by rw [List.getElem_append_left (by omega : i0 < cur.length), hold i0 h0 (by omega), hc0])
            (by rw [List.getElem_append_left (by omega : i1 < cur.length), hold i1 h1 (by omega), hc1])
            (by rw [List.getElem_append_left (by omega : i2 < cur.length), hold i2 h2 (by omega), hc2])
            (by rw [List.getElem_append_left (by omega : i3 < cur.length), hold i3 h3 (by omega), hc3])
          refine ⟨nxt, by rw [hnlen, hc1l], hnv,
            fun p hp hp' => by rw [hnold p (by rw [hc1l]; omega) hp', List.getElem_append_left hp],
            fun hl => by simpa [show cur.length + 4 = c1.length + 3 by rw [hc1l]] using hnlast (by rw [hnlen]; omega)⟩
        obtain ⟨n1, hl1, hv1, ho1, hc_n1⟩ := hstep1 0 false ⟨by omega, by omega⟩ xs hval
          (le_refl _) (fun _ _ _ => rfl) i0 h0 (by simpa [d] using hc0)
        obtain ⟨n2, hl2, hv2, ho2, hc_n2⟩ := hstep1 1 true ⟨by omega, by omega⟩ n1 hv1
          (by omega) (fun p hp hp' => ho1 p hp hp') i1 h1 hc1
        obtain ⟨n3, hl3, hv3, ho3, hc_n3⟩ := hstep1 2 false ⟨by omega, by omega⟩ n2 hv2
          (by omega) (fun p hp hp' => (ho2 p (by omega) hp').trans (ho1 p hp (by omega))) i2 h2 hc2
        obtain ⟨n4, hl4, hv4, ho4, hc_n4⟩ := hstep1 3 false ⟨by omega, by omega⟩ n3 hv3
          (by omega)
          (fun p hp hp' => (ho3 p (by omega) hp').trans ((ho2 p (by omega) (by omega)).trans (ho1 p hp (by omega))))
          i3 h3 hc3
        have hkeep : ∀ p (hp : p < xs.length) (hp' : p < n4.length), (n4[p]'hp').clause = (xs[p]'hp).clause :=
          fun p hp hp' => (ho4 p (by omega) hp').trans ((ho3 p (by omega) (by omega)).trans
            ((ho2 p (by omega) (by omega)).trans (ho1 p hp (by omega))))
        refine ⟨n4, by omega, hv4, fun ℓ hℓ => ?_⟩
        by_cases hle : ℓ ≤ L
        · obtain ⟨⟨j0, hj0, hcj0⟩, ⟨j1, hj1, hcj1⟩, ⟨j2, hj2, hcj2⟩, ⟨j3, hj3, hcj3⟩⟩ := hinv ℓ hle
          exact ⟨⟨j0, by omega, by rw [hkeep j0 hj0 (by omega), hcj0]⟩,
            ⟨j1, by omega, by rw [hkeep j1 hj1 (by omega), hcj1]⟩,
            ⟨j2, by omega, by rw [hkeep j2 hj2 (by omega), hcj2]⟩,
            ⟨j3, by omega, by rw [hkeep j3 hj3 (by omega), hcj3]⟩⟩
        · have hℓeq : ℓ = L + 1 := by omega
          subst hℓeq
          refine ⟨⟨xs.length + 4, by omega, ?_⟩, ⟨xs.length + 9, by omega, ?_⟩,
            ⟨xs.length + 14, by omega, ?_⟩, ⟨xs.length + 19, by omega, ?_⟩⟩
          · rw [ho4 _ (by omega) (by omega), ho3 _ (by omega) (by omega), ho2 _ (by omega) (by omega),
              hc_n1 (by omega)]; simp
          · rw [ho4 _ (by omega) (by omega), ho3 _ (by omega) (by omega)]
            simpa [show xs.length + 9 = n1.length + 4 by omega] using hc_n2 (by omega)
          · rw [ho4 _ (by omega) (by omega)]
            simpa [show xs.length + 14 = n2.length + 4 by omega] using hc_n3 (by omega)
          · simpa [show xs.length + 19 = n3.length + 4 by omega] using hc_n4 (by omega)
  obtain ⟨xs, hlen, hval, hinv⟩ := hbuild n
  have hne : xs ≠ [] := by intro h; simp [h] at hlen; omega
  exact ⟨⟨xs, hne, hval⟩, hlen, hinv⟩

/-- **IOO21 Theorem 21 (Polynomial `Shift-Resolution` Upper Bound, `[IOO21-E3, E4]`):**
for every `n >= 1`, `psiShiftCNF n hn` admits a `Shift-Resolution` refutation of quadratic length
`O(n^2)` (`<= 1600 * n^2 + 600 * n + 700`), repairing `[IOO21-E3]` (`O(n)` per doubling level
instead of printed `O(2^l n)`) and `[IOO21-E4]` (`~x_{2^(n-1) m}`). -/
theorem ioo21_theorem21_shift_res_poly_ub (n : ℕ) (hn : 1 ≤ n) :
    ∃ π : ShiftResProof (psiShiftCNF n hn), π.size ≤ 1600 * n ^ 2 + 600 * n + 700 := by
  let F := psiShiftCNF n hn
  let m : ℤ := (blockMod n : ℤ)
  have hm4 : 4 ≤ m := by dsimp [m]; unfold blockMod; omega
  have hvn_sub : Shifts (↑(vnClauses n) : Set (SClause ℤ)) ⊆ F := by
    rintro _ ⟨C, hC, d, rfl⟩
    exact shiftClause_mem_shifts (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_right _ hC))) d
  obtain ⟨dc23, hdc23_sz, hdc23_inv⟩ := ioo21_claim23_sep_doubling n
  have hdc23_val : ∀ p (hp : p < dc23.steps.length), ShiftResStepValid F dc23.steps p hp :=
    fun p hp => shiftResStepValid_mono hvn_sub hp (dc23.valid p hp)
  -- Derive `sepClause \/ C` for `C in Step_L(0; 2^L)` by induction on `L <= n - 1` (`[IOO21-E3]`).
  have hdouble : ∀ L (hL : L ≤ n - 1),
      ∃ xs : List ShiftResStep,
        dc23.steps.length ≤ xs.length ∧
        xs.length ≤ dc23.steps.length + 8 * n + 1600 * n * L ∧
        (∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp) ∧
        (∀ p (hp : p < dc23.steps.length) (hp' : p < xs.length),
          (xs[p]'hp').clause = (dc23.steps[p]'hp).clause) ∧
        ∀ C ∈ stepClauses n L (by omega) (blockVars n 0) (blockVars n (2 ^ L : ℤ)),
          ∃ (idx : ℕ) (hidx : idx < xs.length), (xs[idx]'hidx).clause = sepClause ∪ C := by
    intro L
    induction L with
    | zero =>
        intro _
        let cs := (stepClauses n 0 (by omega) (blockVars n 0) (blockVars n 1)).toList
        have hcs_len : cs.length ≤ 8 * n := by
          rw [Finset.length_toList]; exact stepClauses_card_le n 0 (by omega) _ _
        let xs := dc23.steps ++ cs.map fun C => ShiftResStep.axiom_ (sepClause ∪ C)
        have hval : ∀ p (hp : p < xs.length), ShiftResStepValid F xs p hp := by
          intro p hp
          by_cases hp0 : p < dc23.steps.length
          · exact shiftResStepValid_append_left hp0 (hdc23_val p hp0)
          · have hge : dc23.steps.length ≤ p := by omega
            have hkc : p - dc23.steps.length < cs.length := by simp [xs] at hp; omega
            unfold ShiftResStepValid
            rw [List.getElem_append_right hge, List.getElem_map]
            have hmem : cs[p - dc23.steps.length]'hkc ∈
                stepClauses n 0 (by omega) (blockVars n 0) (blockVars n 1) :=
              Finset.mem_toList.mp (List.getElem_mem hkc)
            exact mem_shifts_self (Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ hmem)))))
        refine ⟨xs, by simp [xs], by simp [xs]; omega, hval,
          fun p hp hp' => by simp [xs, List.getElem_append_left hp], ?_⟩
        intro C hC
        have hmem_l : C ∈ cs := Finset.mem_toList.mpr (by simpa using hC)
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_l
        refine ⟨dc23.steps.length + k, by simp [xs]; omega, ?_⟩
        rw [List.getElem_append_right (by omega : dc23.steps.length ≤ dc23.steps.length + k)]
        simp [hget, ShiftResStep.clause]
    | succ L ih =>
        intro hL
        obtain ⟨xs, hge_dc, hlen, hval, hold, hinv⟩ := ih (by omega)
        let d : ℤ := (2 ^ L : ℤ) * m
        have hd4 : 4 ≤ d := by
          have hp : (1 : ℤ) ≤ (2 ^ L : ℤ) := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        have h2L_pos : (0 : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast Nat.two_pow_pos L
        have h2d : (2 ^ (L + 1) : ℤ) = (2 ^ L : ℤ) + (2 ^ L : ℤ) := by rw [pow_succ]; ring
        let srcList := (stepClauses n L (by omega) (blockVars n 0) (blockVars n (2 ^ L : ℤ))).toList
        have hsrc_len : srcList.length ≤ 8 * n := by
          rw [Finset.length_toList]; exact stepClauses_card_le n L (by omega) _ _
        let shSteps : List ShiftResStep := srcList.map fun C =>
          if h : C ∈ stepClauses n L (by omega) (blockVars n 0) (blockVars n (2 ^ L : ℤ)) then
            ShiftResStep.shift (Classical.choose (hinv C h)) d (shiftClause d (sepClause ∪ C))
          else ShiftResStep.axiom_ ∅
        let xs1 := xs ++ shSteps
        have hval1 : ∀ p (hp : p < xs1.length), ShiftResStepValid F xs1 p hp := by
          intro p hp
          by_cases hp0 : p < xs.length
          · exact shiftResStepValid_append_left hp0 (hval p hp0)
          · have hge : xs.length ≤ p := by omega
            have hks : p - xs.length < srcList.length := by simp [xs1, shSteps] at hp; omega
            have hmem : srcList[p - xs.length]'hks ∈
                stepClauses n L (by omega) (blockVars n 0) (blockVars n (2 ^ L : ℤ)) :=
              Finset.mem_toList.mp (List.getElem_mem hks)
            unfold ShiftResStepValid; rw [List.getElem_append_right hge]; dsimp only [shSteps]
            rw [List.getElem_map]; simp only [hmem, ↓reduceDIte]
            obtain ⟨hidx, hcl⟩ := Classical.choose_spec (hinv _ hmem)
            exact ⟨by omega, by rw [List.getElem_append_left hidx, hcl]⟩
        have hsh_step : ∀ C ∈ stepClauses n L (by omega) (blockVars n (2 ^ L : ℤ)) (blockVars n (2 ^ (L + 1) : ℤ)),
            ∃ (idx : ℕ) (hidx : idx < xs1.length), (xs1[idx]'hidx).clause = shiftClause d sepClause ∪ C := by
          have hsh_map : ∀ A ∈ stepClauses n L (by omega) (blockVars n 0) (blockVars n (2 ^ L : ℤ)),
              ∃ (idx : ℕ) (hidx : idx < xs1.length),
                (xs1[idx]'hidx).clause = shiftClause d sepClause ∪ shiftClause d A := by
            intro A hA
            have hmem : A ∈ srcList := Finset.mem_toList.mpr hA
            obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
            refine ⟨xs.length + k, by simp [xs1, shSteps]; omega, ?_⟩
            rw [List.getElem_append_right (by omega : xs.length ≤ xs.length + k)]; dsimp only [shSteps]
            rw [List.getElem_map]
            simp only [Nat.add_sub_cancel_left, hget, hA, ↓reduceDIte, ShiftResStep.clause, shiftClause_union]
          have hsh_bv : ∀ (b : ℤ) (j : Fin n), blockVars n b j + d = blockVars n (b + 2 ^ L) j := by
            intro b j; unfold blockVars; dsimp [d]; ring
          have hsh2 : ∀ (u v : ℤ) (p1 p2 : Bool),
              ({⟨u + d, p1⟩, ⟨v + d, p2⟩} : SClause ℤ) = shiftClause d {⟨u, p1⟩, ⟨v, p2⟩} := by
            intro u v p1 p2; simp [shiftClause_insert, shiftClause_singleton]
          have hsh4 : ∀ (a b c e : ℤ) (p1 p2 p3 p4 : Bool),
              ({⟨a + d, p1⟩, ⟨b + d, p2⟩, ⟨c + d, p3⟩, ⟨e + d, p4⟩} : SClause ℤ) =
                shiftClause d {⟨a, p1⟩, ⟨b, p2⟩, ⟨c, p3⟩, ⟨e, p4⟩} := by
            intro a b c e p1 p2 p3 p4; simp [shiftClause_insert, shiftClause_singleton]
          have hsh_eq : ∀ u v : ℤ, ∀ C ∈ eqClauses (u + d) (v + d), ∃ A ∈ eqClauses u v, C = shiftClause d A := by
            intro u v C hC; simp only [eqClauses, Finset.mem_insert, Finset.mem_singleton] at hC
            rcases hC with rfl | rfl <;> exact ⟨_, by simp [eqClauses], hsh2 _ _ _ _⟩
          have hsh_ne : ∀ u v : ℤ, ∀ C ∈ neClauses (u + d) (v + d), ∃ A ∈ neClauses u v, C = shiftClause d A := by
            intro u v C hC; simp only [neClauses, Finset.mem_insert, Finset.mem_singleton] at hC
            rcases hC with rfl | rfl <;> exact ⟨_, by simp [neClauses], hsh2 _ _ _ _⟩
          have hsh_car : ∀ u v u' v' : ℤ, ∀ C ∈ carryStepClauses (u + d) (v + d) (u' + d) (v' + d),
              ∃ A ∈ carryStepClauses u v u' v', C = shiftClause d A := by
            intro u v u' v' C hC; simp only [carryStepClauses, Finset.mem_insert, Finset.mem_singleton] at hC
            rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨_, by simp [carryStepClauses], hsh4 _ _ _ _ _ _ _ _⟩
          intro C hC
          have hpre : ∃ A ∈ stepClauses n L (by omega) (blockVars n 0) (blockVars n (2 ^ L : ℤ)),
              C = shiftClause d A := by
            unfold stepClauses at hC ⊢
            rcases Finset.mem_union.mp hC with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · obtain ⟨j, hjf, hCe⟩ := Finset.mem_biUnion.mp h1
                have hCe' : C ∈ eqClauses (blockVars n 0 j + d) (blockVars n (2 ^ L : ℤ) j + d) := by
                  simpa [hsh_bv, h2d] using hCe
                obtain ⟨A, hA, rfl⟩ := hsh_eq _ _ C hCe'
                exact ⟨A, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hjf, hA⟩)), rfl⟩
              · have h2' : C ∈ neClauses (blockVars n 0 ⟨n - 1 - L, by omega⟩ + d)
                    (blockVars n (2 ^ L : ℤ) ⟨n - 1 - L, by omega⟩ + d) := by
                  simpa [hsh_bv, h2d] using h2
                obtain ⟨A, hA, rfl⟩ := hsh_ne _ _ C h2'
                exact ⟨A, Finset.mem_union_left _ (Finset.mem_union_right _ hA), rfl⟩
            · obtain ⟨j, hjf, hCc⟩ := Finset.mem_biUnion.mp h3
              have hCc' : C ∈ carryStepClauses (blockVars n 0 j + d) (blockVars n (2 ^ L : ℤ) j + d)
                  (blockVars n 0 ⟨j.val - 1, by omega⟩ + d)
                  (blockVars n (2 ^ L : ℤ) ⟨j.val - 1, by omega⟩ + d) := by
                simpa [hsh_bv, h2d] using hCc
              obtain ⟨A, hA, rfl⟩ := hsh_car _ _ _ _ C hCc'
              exact ⟨A, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjf, hA⟩), rfl⟩
          obtain ⟨A, hA, rfl⟩ := hpre
          exact hsh_map A hA
        -- For each `C in Step_{L+1}(0; 2^(L+1))` (`<= 8*n` clauses), derive `sepClause \/ C`
        -- in `<= 194` steps via Lemma 19 (`<= 95`), `wResDeriv_lift_disj` (`<= 190`), and Claim 23 (`4`).
        let dstList := (stepClauses n (L + 1) (by omega) (blockVars n 0) (blockVars n (2 ^ (L + 1) : ℤ))).toList
        have hdst_len : dstList.length ≤ 8 * n := by
          rw [Finset.length_toList]; exact stepClauses_card_le n (L + 1) (by omega) _ _
        let D : SClause ℤ := sepClause ∪ shiftClause d sepClause
        have hDvars_disj : ∀ v ∈ varsOf3 n (blockVars n 0) (blockVars n (2 ^ L : ℤ))
            (blockVars n (2 ^ (L + 1) : ℤ)), v ∉ D.vars := by
          intro v hv hmem
          have hv_mod : ∃ b : ℤ, ∃ j : Fin n, v = b * m + 4 * (j.val : ℤ) + 7 := by
            simp only [varsOf3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
            rcases hv with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
            · exact ⟨0, j, rfl⟩
            · exact ⟨2 ^ L, j, rfl⟩
            · exact ⟨2 ^ (L + 1), j, rfl⟩
          obtain ⟨b, j, rfl⟩ := hv_mod
          have hmem' : b * m + 4 * (j.val : ℤ) + 7 ∈ sepClause.vars ∨
              b * m + 4 * (j.val : ℤ) + 7 ∈ (shiftClause d sepClause).vars := by
            simpa [D, SClause.vars, Finset.image_union] using hmem
          have hm_pos : 0 < m := by omega
          have hj_lt : 4 * (j.val : ℤ) + 7 < m := by dsimp [m]; unfold blockMod; have := j.isLt; omega
          have hv_modM : (b * m + 4 * (j.val : ℤ) + 7) % m = 4 * (j.val : ℤ) + 7 := by
            rw [add_assoc, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) hj_lt]
          have hd_modM : ∀ r : ℤ, 0 ≤ r → r < 4 → (r + d) % m = r := fun r hr1 hr2 => by
            rw [add_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt hr1 (by omega)]
          rcases hmem' with hs1 | hs2
          · rw [SClause.vars, sepClause_eq] at hs1
            simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hs1
            rcases hs1 with h | h | h | h <;> (rw [h, Int.emod_eq_of_lt (by omega) (by omega)] at hv_modM; omega)
          · rw [SClause.vars, sepClause_eq] at hs2
            simp only [shiftClause_insert, shiftClause_singleton, zero_add,
              Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hs2
            rcases hs2 with h | h | h | h
            · have : d % m = 0 := by simpa using hd_modM 0 (by omega) (by omega)
              rw [h, this] at hv_modM; omega
            · rw [h, hd_modM 1 (by omega) (by omega)] at hv_modM; omega
            · rw [h, hd_modM 2 (by omega) (by omega)] at hv_modM; omega
            · rw [h, hd_modM 3 (by omega) (by omega)] at hv_modM; omega
        obtain ⟨⟨c0, hc0_lt, hc0_eq⟩, ⟨c1, hc1_lt, hc1_eq⟩, ⟨c2, hc2_lt, hc2_eq⟩, ⟨c3, hc3_lt, hc3_eq⟩⟩ :=
          hdc23_inv L (by omega)
        have hxs1_keep : ∀ p (hp : p < dc23.steps.length) (hp' : p < xs1.length),
            (xs1[p]'hp').clause = (dc23.steps[p]'hp).clause := by
          intro p hp hp'
          rw [List.getElem_append_left (by omega : p < xs.length), hold p hp (by omega)]
        have hdst_loop : ∀ (l : List (SClause ℤ)),
            (∀ C ∈ l, C ∈ stepClauses n (L + 1) (by omega) (blockVars n 0) (blockVars n (2 ^ (L + 1) : ℤ))) →
            ∃ out : List ShiftResStep,
              xs1.length ≤ out.length ∧
              out.length ≤ xs1.length + 194 * l.length ∧
              (∀ p (hp : p < out.length), ShiftResStepValid F out p hp) ∧
              (∀ p (hp : p < xs1.length) (hp' : p < out.length), (out[p]'hp').clause = (xs1[p]'hp).clause) ∧
              ∀ C ∈ l, ∃ (idx : ℕ) (hidx : idx < out.length), (out[idx]'hidx).clause = sepClause ∪ C := by
          intro l
          induction l with
          | nil =>
              intro _
              exact ⟨xs1, le_refl _, by simp, hval1, fun _ _ _ => rfl,
                fun _ h => False.elim (List.not_mem_nil h)⟩
          | cons C rest ihr =>
              intro hl
              obtain ⟨out, hge_out, hol, hoval, hoold, hoinv⟩ :=
                ihr fun A hA => hl A (List.mem_cons_of_mem C hA)
              have hCmem := hl C List.mem_cons_self
              obtain ⟨d19, hd19_c, hd19_sz, hd19_piv⟩ := ioo21_lemma19_single_clause n L (by omega)
                (blockVars n 0) (blockVars n (2 ^ L : ℤ)) (blockVars n (2 ^ (L + 1) : ℤ))
                (blockVars_injective n 0) (blockVars_injective n _)
                (blockVars_disjoint n (by omega)) hCmem
              let H_out : Set (SClause ℤ) :=
                { B | ∃ (idx : ℕ) (hidx : idx < out.length), (out[idx]'hidx).clause = B }
              let F_L : Set (SClause ℤ) :=
                ↑(stepClauses n L (by omega) (blockVars n 0) (blockVars n (2 ^ L : ℤ)) ∪
                  stepClauses n L (by omega) (blockVars n (2 ^ L : ℤ)) (blockVars n (2 ^ (L + 1) : ℤ)))
              have hcov : ∀ A ∈ F_L, ∃ B ∈ H_out, B ⊆ D ∪ A := by
                intro A hA
                rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with hA1 | hA2
                · obtain ⟨idx, hidx, hcl⟩ := hinv A hA1
                  refine ⟨sepClause ∪ A, ⟨idx, by simp [xs1] at hge_out ⊢; omega, ?_⟩, ?_⟩
                  · rw [hoold idx (by simp [xs1]; omega) (by simp [xs1] at hge_out ⊢; omega),
                      List.getElem_append_left hidx, hcl]
                  · intro x hx; simp only [D, Finset.mem_union] at hx ⊢; tauto
                · obtain ⟨idx, hidx, hcl⟩ := hsh_step A hA2
                  refine ⟨shiftClause d sepClause ∪ A, ⟨idx, by omega, ?_⟩, ?_⟩
                  · rw [hoold idx hidx (by omega), hcl]
                  · intro x hx; simp only [D, Finset.mem_union] at hx ⊢; tauto
              obtain ⟨dlift, hdlift_c, hdlift_sz⟩ := wResDeriv_lift_disj D d19 hcov
                (fun s hs => by
                  have hp := hd19_piv s hs
                  cases s with
                  | axiom_ _ => trivial
                  | weaken _ _ => trivial
                  | resolve _ _ v _ => exact hDvars_disj v hp)
              obtain ⟨out1, hol1, hoval1, hoold1, holast1⟩ :=
                shiftRes_embed_wResDeriv hoval dlift (fun A hA => hA)
              have hCdisj : ∀ r : ℤ, 0 ≤ r → r < 4 → (d + r) ∉ C.vars := by
                intro r hr1 hr2 hm
                have hmem2 := stepClauses_vars_subset n (L + 1) (by omega) _ _ hCmem hm
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem2
                have hm_pos : 0 < m := by omega
                have hrem : (d + r) % m = r := by rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hr1 (by omega)]
                have hbm : ∀ (b : ℤ) (j : Fin n), (blockVars n b j) % m = 4 * (j.val : ℤ) + 7 := by
                  intro b j
                  have hj_lt : 4 * (j.val : ℤ) + 7 < m := by dsimp [m]; unfold blockMod; have := j.isLt; omega
                  unfold blockVars; rw [add_assoc, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) hj_lt]
                rcases hmem2 with ⟨j, hj⟩ | ⟨j, hj⟩
                · have h0 := hbm 0 j; rw [hj, hrem] at h0; omega
                · have h0 := hbm (2 ^ (L + 1) : ℤ) j; rw [hj, hrem] at h0; omega
              have hpos_dl : 0 < dlift.size := List.length_pos_of_ne_nil dlift.nonempty
              have hkeep_c23 : ∀ p (hp : p < dc23.steps.length) (hp' : p < out1.length),
                  (out1[p]'hp').clause = (dc23.steps[p]'hp).clause := by
                intro p hp hp'
                have hp_xs1 : p < xs1.length := by simp [xs1]; omega
                rw [hoold1 p (by omega) hp', hoold p hp_xs1 (by omega), hxs1_keep p hp hp_xs1]
              obtain ⟨out2, hol2, hoval2, hoold2, holast2⟩ := shiftRes_elim_shifted_sep hoval1 hd4 hCdisj
                (idxC := out.length + dlift.size - 1) (i0 := c0) (i1 := c1) (i2 := c2) (i3 := c3)
                (by omega) (by simp [xs1] at hge_out; omega) (by simp [xs1] at hge_out; omega)
                (by simp [xs1] at hge_out; omega) (by simp [xs1] at hge_out; omega)
                (Or.inr (by rw [holast1 (by omega), hdlift_c, hd19_c]))
                (by rw [hkeep_c23 c0 hc0_lt (by simp [xs1] at hge_out; omega), hc0_eq])
                (by rw [hkeep_c23 c1 hc1_lt (by simp [xs1] at hge_out; omega), hc1_eq])
                (by rw [hkeep_c23 c2 hc2_lt (by simp [xs1] at hge_out; omega), hc2_eq])
                (by rw [hkeep_c23 c3 hc3_lt (by simp [xs1] at hge_out; omega), hc3_eq])
              refine ⟨out2, by omega, ?_, hoval2, ?_, ?_⟩
              · simp only [List.length_cons]; omega
              · intro p hp hp'
                rw [hoold2 p (by omega) hp', hoold1 p (by omega) (by omega), hoold p hp (by omega)]
              · intro A hA
                rcases List.mem_cons.mp hA with rfl | hrest
                · exact ⟨out1.length + 3, by omega, holast2 (by omega)⟩
                · obtain ⟨idx, hidx, hcl⟩ := hoinv A hrest
                  exact ⟨idx, by omega, by rw [hoold2 idx (by omega) (by omega), hoold1 idx hidx (by omega), hcl]⟩
        obtain ⟨out, hge_out, hol, hoval, hoold, hoinv⟩ :=
          hdst_loop dstList (fun C hC => Finset.mem_toList.mp hC)
        refine ⟨out, by simp [xs1] at hge_out; omega, ?_, hoval, ?_,
          fun C hC => hoinv C (Finset.mem_toList.mpr hC)⟩
        · have hxs1l : xs1.length = xs.length + srcList.length := by simp [xs1, shSteps]
          have hmul : 1600 * n * (L + 1) = 1600 * n * L + 1600 * n := by ring
          omega
        · intro p hp hp'
          have hp1 : p < xs1.length := by simp [xs1]; omega
          rw [hoold p hp1 hp', hxs1_keep p hp hp1]
  obtain ⟨xs, hge_dc, hlen, hval, hold, hinv⟩ := hdouble (n - 1) (le_refl _)
  let dTop : ℤ := (2 ^ (n - 1) : ℤ) * m
  have hdTop4 : 4 ≤ dTop := by
    have hp : (1 : ℤ) ≤ (2 ^ (n - 1) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  have hcond2_mem : ({⟨blockVars n 0 ⟨0, by omega⟩, true⟩,
      ⟨blockVars n (2 ^ (n - 1) : ℤ) ⟨0, by omega⟩, true⟩} : SClause ℤ) ∈
      stepClauses n (n - 1) (by omega) (blockVars n 0) (blockVars n (2 ^ (n - 1) : ℤ)) := by
    unfold stepClauses
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    have hidx0 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx0]; simp [neClauses]
  obtain ⟨idx_ne, hidx_ne, hcl_ne⟩ := hinv _ hcond2_mem
  have hbv0 : blockVars n 0 ⟨0, by omega⟩ = 7 := by simp [blockVars]
  have hbvTop : blockVars n (2 ^ (n - 1) : ℤ) ⟨0, by omega⟩ = dTop + 7 := by
    dsimp [blockVars, dTop, m]; ring
  rw [hbv0, hbvTop] at hcl_ne
  have hax7 : sepClause ∪ {⟨7, false⟩} ∈ F :=
    mem_shifts_self (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  let s1 := xs ++ [ShiftResStep.axiom_ (sepClause ∪ {⟨7, false⟩})]
  have hv1 := shiftRes_append_axiom hval hax7
  let s2 := s1 ++ [ShiftResStep.shift xs.length dTop (shiftClause dTop (s1[xs.length]'(by simp [s1])).clause)]
  have hv2 := shiftRes_append_shift hv1 (by simp [s1] : xs.length < s1.length) dTop
  have hs1l : s1.length = xs.length + 1 := by simp [s1]
  have hs2_sh : (s2[xs.length + 1]'(by simp [s2, hs1l])).clause =
      shiftClause dTop sepClause ∪ {⟨dTop + 7, false⟩} := by
    rw [List.getElem_append_right (by omega : s1.length ≤ xs.length + 1)]
    simp only [hs1l, Nat.sub_self, List.getElem_cons_zero, ShiftResStep.clause, s1,
      List.getElem_append_right (le_refl _), shiftClause_union, shiftClause_singleton]
    congr 1; congr 1; congr 1; omega
  obtain ⟨⟨c0, hc0_lt, hc0_eq⟩, ⟨c1, hc1_lt, hc1_eq⟩, ⟨c2, hc2_lt, hc2_eq⟩, ⟨c3, hc3_lt, hc3_eq⟩⟩ :=
    hdc23_inv (n - 1) (by omega)
  have hs2_c23 : ∀ p (hp : p < dc23.steps.length) (hp' : p < s2.length),
      (s2[p]'hp').clause = (dc23.steps[p]'hp).clause := by
    intro p hp hp'
    rw [List.getElem_append_left (by omega : p < s1.length),
      List.getElem_append_left (by omega : p < xs.length), hold p hp (by omega)]
  have hs2l : s2.length = xs.length + 2 := by simp [s2, hs1l]
  have hv2' : ∀ p (hp : p < s2.length), ShiftResStepValid F s2 p hp := hv2
  have hdisj7 : ∀ r : ℤ, 0 ≤ r → r < 4 → (dTop + r) ∉ ({⟨dTop + 7, false⟩} : SClause ℤ).vars := by
    intro r hr1 hr2 hm; simp only [SClause.vars, Finset.image_singleton, Finset.mem_singleton] at hm; omega
  obtain ⟨s3, hs3l, hv3, hs3old, hs3last⟩ := shiftRes_elim_shifted_sep hv2' hdTop4 hdisj7
    (idxC := xs.length + 1) (i0 := c0) (i1 := c1) (i2 := c2) (i3 := c3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hs2_sh)
    (by rw [hs2_c23 c0 hc0_lt (by omega), hc0_eq])
    (by rw [hs2_c23 c1 hc1_lt (by omega), hc1_eq])
    (by rw [hs2_c23 c2 hc2_lt (by omega), hc2_eq])
    (by rw [hs2_c23 c3 hc3_lt (by omega), hc3_eq])
  have hs3_ne : (s3[idx_ne]'(by omega)).clause = insert ⟨7, true⟩ (sepClause ∪ {⟨dTop + 7, true⟩}) := by
    rw [hs3old idx_ne (by omega) (by omega), List.getElem_append_left (by omega : idx_ne < s1.length),
      List.getElem_append_left hidx_ne, hcl_ne]
    ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs3_ax7 : (s3[xs.length]'(by omega)).clause = sepClause ∪ {⟨7, false⟩} := by
    rw [hs3old xs.length (by omega) (by omega), List.getElem_append_left (by omega : xs.length < s1.length)]
    simp [s1, ShiftResStep.clause]
  have h7_not_sep : ∀ b : Bool, (⟨7, b⟩ : SLit ℤ) ∉ sepClause := by
    intro b hm; rw [sepClause_eq] at hm; simp at hm
  have htop_not_sep : ∀ b : Bool, (⟨dTop + 7, b⟩ : SLit ℤ) ∉ sepClause := by
    intro b hm; rw [sepClause_eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, SLit.mk.injEq] at hm
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hR_top1 : sepClause ∪ {⟨dTop + 7, true⟩} =
      ((s3[idx_ne]'(by omega)).clause.erase ⟨7, true⟩) ∪ ((s3[xs.length]'(by omega)).clause.erase ⟨7, false⟩) := by
    rw [hs3_ne, hs3_ax7]
    have hp := resolve_peel_pos sepClause (sepClause ∪ {⟨dTop + 7, true⟩}) 7 h7_not_sep
      (fun b hm => by
        rcases Finset.mem_union.mp hm with hS | hsing
        · exact h7_not_sep b hS
        · simp only [Finset.mem_singleton, SLit.mk.injEq] at hsing; omega)
    rwa [← Finset.union_assoc, Finset.union_idempotent] at hp
  let s4 := s3 ++ [ShiftResStep.resolve idx_ne xs.length 7 (sepClause ∪ {⟨dTop + 7, true⟩})]
  have hv4 := shiftRes_append_resolve hv3 (by omega) (by omega) 7 _
    (by rw [hs3_ne]; exact Finset.mem_insert_self _ _)
    (by rw [hs3_ax7]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR_top1
  have hidx_top1 : s3.length < s4.length := by simp [s4]
  have hidx_top2 : s2.length + 3 < s4.length := by simp [s4, hs3l]
  have hs4_top1 : (s4[s3.length]'hidx_top1).clause = insert ⟨dTop + 7, true⟩ sepClause := by
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, ShiftResStep.clause]
    ext l; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs4_top2 : (s4[s2.length + 3]'hidx_top2).clause = sepClause ∪ {⟨dTop + 7, false⟩} := by
    rw [List.getElem_append_left (by rw [hs3l]; omega : s2.length + 3 < s3.length), hs3last (by rw [hs3l]; omega)]
  have hR_sep : sepClause =
      ((s4[s3.length]'hidx_top1).clause.erase ⟨dTop + 7, true⟩) ∪
      ((s4[s2.length + 3]'hidx_top2).clause.erase ⟨dTop + 7, false⟩) := by
    rw [hs4_top1, hs4_top2]
    simpa [Finset.union_idempotent] using resolve_peel_pos sepClause sepClause (dTop + 7)
      htop_not_sep htop_not_sep
  let s5 := s4 ++ [ShiftResStep.resolve s3.length (s2.length + 3) (dTop + 7) sepClause]
  have hv5 := shiftRes_append_resolve hv4 hidx_top1 hidx_top2 (dTop + 7) sepClause
    (by rw [hs4_top1]; exact Finset.mem_insert_self _ _)
    (by rw [hs4_top2]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)) hR_sep
  let idxSep := s4.length
  have hidxSep_lt : idxSep < s5.length := by simp [s5, idxSep]
  have hidxSep_cl : (s5[idxSep]'hidxSep_lt).clause = sepClause := by simp [s5, idxSep, ShiftResStep.clause]
  obtain ⟨π20, hsz20⟩ := ioo21_lemma20_wn_sep_linear_refutation n
  open Classical in
  let map20 : WResStep ℤ → ShiftResStep
    | .axiom_ A =>
        if h : ∃ d : ℤ, A = shiftClause d sepClause then .shift idxSep (Classical.choose h) A else .axiom_ A
    | .weaken i C => .weaken (i + s5.length) C
    | .resolve i j v C => .resolve (i + s5.length) (j + s5.length) v C
  have hcl20 : ∀ s : WResStep ℤ, (map20 s).clause = s.clause := by
    intro s; cases s with
    | axiom_ A => dsimp only [map20]; split_ifs <;> rfl
    | weaken _ _ => rfl
    | resolve _ _ _ _ => rfl
  let finalSteps := s5 ++ π20.steps.map map20
  have hfinal_ne : finalSteps ≠ [] := by simp [finalSteps, s5]
  have hfinal_val : ∀ p (hp : p < finalSteps.length), ShiftResStepValid F finalSteps p hp := by
    intro p hp
    by_cases hp0 : p < s5.length
    · exact shiftResStepValid_append_left hp0 (hv5 p hp0)
    · have hge : s5.length ≤ p := by omega
      have hkp : p - s5.length < π20.steps.length := by simp [finalSteps] at hp; omega
      have hdv := π20.valid (p - s5.length) hkp
      unfold ShiftResStepValid
      rw [List.getElem_append_right hge, List.getElem_map]
      unfold WResStepValid at hdv
      cases hsp : π20.steps[p - s5.length]'hkp with
      | axiom_ A =>
          rw [hsp] at hdv
          dsimp only [map20]
          split_ifs with hsh
          · refine ⟨by omega, ?_⟩
            rw [List.getElem_append_left hidxSep_lt, hidxSep_cl]
            exact Classical.choose_spec hsh
          · obtain ⟨B, hB, d, rfl⟩ := hdv
            have hB' : B ∈ wnClauses n ∪ {sepClause} := hB
            rcases Finset.mem_union.mp hB' with hW | hS
            · exact shiftClause_mem_shifts (Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ hW)))) d
            · exact absurd ⟨d, congrArg (shiftClause d) (Finset.mem_singleton.mp hS)⟩ hsh
      | weaken i C =>
          rw [hsp] at hdv; obtain ⟨hi, hsub⟩ := hdv
          refine ⟨by omega, ?_⟩
          rw [List.getElem_append_right (by omega : s5.length ≤ i + s5.length)]
          simp only [Nat.add_sub_cancel, List.getElem_map, hcl20]; exact hsub
      | resolve i j v C =>
          rw [hsp] at hdv; obtain ⟨hi, hj, h1, h2, hC⟩ := hdv
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · rw [List.getElem_append_right (by omega : s5.length ≤ i + s5.length)]
            simp only [Nat.add_sub_cancel, List.getElem_map, hcl20]; exact h1
          · rw [List.getElem_append_right (by omega : s5.length ≤ j + s5.length)]
            simp only [Nat.add_sub_cancel, List.getElem_map, hcl20]; exact h2
          · rw [List.getElem_append_right (by omega : s5.length ≤ i + s5.length),
              List.getElem_append_right (by omega : s5.length ≤ j + s5.length)]
            simp only [Nat.add_sub_cancel, List.getElem_map, hcl20]; exact hC
  have hfinal_ref : (finalSteps.getLast hfinal_ne).clause = ∅ := by
    have hmap_ne : π20.steps.map map20 ≠ [] := by simp [π20.nonempty]
    rw [List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne, hcl20]
    exact π20.refutes
  refine ⟨⟨⟨finalSteps, hfinal_ne, hfinal_val⟩, hfinal_ref⟩, ?_⟩
  change finalSteps.length ≤ 1600 * n ^ 2 + 600 * n + 700
  have hs5l : s5.length = xs.length + 8 := by simp [s5, s4, hs3l, hs2l]
  have hfl : finalSteps.length = s5.length + π20.size := by simp [finalSteps, WResProof.size]
  have hdc : dc23.steps.length = 4 + 20 * n := hdc23_sz
  have hquad : 1600 * n * (n - 1) ≤ 1600 * n ^ 2 := by
    rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  omega

/-! ## Section 3: Lemma 22 (`[LEM22-N4]`) and Exponential Lower Bound for `Psi_n` -/

/-- Helper: `binVal n` of the big-endian `Nat.testBit` encoding of `v < 2 ^ n` equals `v`. -/
theorem binVal_testBit (n v : ℕ) (hv : v < 2 ^ n) :
    binVal n (fun j : Fin n => Nat.testBit v (n - 1 - j.val)) = v := by
  have hsuf : ∀ t (ht : t ≤ n),
      suffixVal n t (fun j : Fin n => Nat.testBit v (n - 1 - j.val)) = v % 2 ^ t := by
    intro t
    induction t with
    | zero => intro _; simp [suffixVal_zero, Nat.mod_one]
    | succ t ih =>
        intro ht
        rw [suffixVal_succ n t (by omega), ih (by omega)]
        have hexp : n - 1 - (n - 1 - t) = t := by omega
        simp only [hexp]
        have hbit : (if v.testBit t = true then 2 ^ t else 0) = (v / 2 ^ t % 2) * 2 ^ t := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hmod2 : v / 2 ^ t % 2 = 0 ∨ v / 2 ^ t % 2 = 1 := by omega
          rcases hmod2 with h | h <;> simp [h]
        rw [hbit, Nat.pow_succ]
        have h1 := Nat.div_add_mod v (2 ^ t)
        have h2 := Nat.div_add_mod (v / 2 ^ t) 2
        have h3 := Nat.div_add_mod v (2 ^ t * 2)
        rw [← Nat.div_div_eq_div_mul] at h3
        have heq : 2 ^ t * (2 * (v / 2 ^ t / 2)) + ((v / 2 ^ t % 2) * 2 ^ t + v % 2 ^ t) =
            (2 ^ t * 2) * (v / 2 ^ t / 2) + v % (2 ^ t * 2) := by
          calc 2 ^ t * (2 * (v / 2 ^ t / 2)) + ((v / 2 ^ t % 2) * 2 ^ t + v % 2 ^ t)
              = 2 ^ t * (2 * (v / 2 ^ t / 2) + v / 2 ^ t % 2) + v % 2 ^ t := by ring
            _ = 2 ^ t * (v / 2 ^ t) + v % 2 ^ t := by rw [h2]
            _ = v := h1
            _ = (2 ^ t * 2) * (v / 2 ^ t / 2) + v % (2 ^ t * 2) := h3.symm
        have hmul : 2 ^ t * (2 * (v / 2 ^ t / 2)) = (2 ^ t * 2) * (v / 2 ^ t / 2) := by ring
        omega
  rw [← suffixVal_full, hsuf n (le_refl n), Nat.mod_eq_of_lt hv]

/-- Explicit periodic counter assignment `counterAssign n j : Int -> Bool` starting at index `j`:
each block `b = (i - j) / m` (`m = 4 * (n + 1)`) stores `$` (`0100`) followed by the `n`-bit
big-endian binary representation of `b mod 2^n` wrapped in `011_` nibbles. -/
def counterAssign (n : ℕ) (j : ℤ) : ℤ → Bool :=
  fun i =>
    let m : ℤ := (blockMod n : ℤ)
    let b : ℤ := (i - j) / m
    match tauMod n (i - j) with
    | Sum.inr c => c
    | Sum.inl k => Nat.testBit (b % ((2 ^ n : ℕ) : ℤ)).toNat (n - 1 - k.val)

/-- `counterAssign n j` satisfies every clause of `Shifts(W_n)` across all of `Int`. -/
theorem counterAssign_sat_wn (n : ℕ) (j : ℤ) {C : SClause ℤ} (hC : C ∈ wnClauses n) (d : ℤ) :
    (shiftClause d C).eval (counterAssign n j) := by
  have hnone := substClause_tauMod_wn_none n hC (d - j)
  obtain ⟨l, hl, hτ⟩ := (substClause_eq_none_iff _ _).mp hnone
  rw [shiftClause, mem_mapClause] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  refine ⟨⟨l₀.var + d, l₀.pol⟩, by rw [shiftClause, mem_mapClause]; exact ⟨l₀, hl₀, rfl⟩, ?_⟩
  unfold SLit.eval counterAssign
  have hsub : l₀.var + d - j = l₀.var + (d - j) := by ring
  dsimp only at hτ ⊢; rw [hsub, hτ]

/-- `counterAssign n j` satisfies `shiftClause d sepClause` whenever `(d - j) % blockMod n != 0`. -/
theorem counterAssign_sat_sep_off (n : ℕ) (j d : ℤ) (hne : (d - j) % (blockMod n : ℤ) ≠ 0) :
    (shiftClause d sepClause).eval (counterAssign n j) := by
  have hnone := substClause_tauMod_sep_off n (d - j) hne
  obtain ⟨l, hl, hτ⟩ := (substClause_eq_none_iff _ _).mp hnone
  rw [shiftClause, mem_mapClause] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  refine ⟨⟨l₀.var + d, l₀.pol⟩, by rw [shiftClause, mem_mapClause]; exact ⟨l₀, hl₀, rfl⟩, ?_⟩
  unfold SLit.eval counterAssign
  have hsub : l₀.var + d - j = l₀.var + (d - j) := by ring
  dsimp only at hτ ⊢; rw [hsub, hτ]

/-- `counterAssign n j` satisfies every clause of `Shifts(V_n)` across all of `Int`. -/
theorem counterAssign_sat_vn (n : ℕ) (j : ℤ) {C : SClause ℤ} (hC : C ∈ vnClauses n) (d : ℤ) :
    (shiftClause d C).eval (counterAssign n j) := by
  by_cases hdm : (d - j) % (blockMod n : ℤ) = 0
  · let m : ℤ := (blockMod n : ℤ)
    have h4 : 4 ≤ m := by dsimp [m]; unfold blockMod; omega
    have hdiv4 : (4 : ℤ) ∣ m := ⟨(n + 1 : ℤ), by dsimp [m]; unfold blockMod; push_cast; ring⟩
    have hd4 : (d - j) % 4 = 0 := by
      have := Int.emod_emod_of_dvd (d - j) hdiv4; rw [hdm] at this; omega
    have hm4 : m % 4 = 0 := Int.emod_eq_zero_of_dvd hdiv4
    simp only [vnClauses, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · refine ⟨⟨m + d, false⟩,
        by rw [shiftClause_union]; apply Finset.mem_union_right; dsimp only [m]; simp [shiftClause_singleton], ?_⟩
      unfold SLit.eval counterAssign
      have h40 : (m + d - j) % 4 = 0 := by
        rw [show m + d - j = m + (d - j) by ring, Int.add_emod, hm4, hd4]; rfl
      rw [tauMod_mod4_zero n _ h40]
    · refine ⟨⟨m + 1 + d, true⟩,
        by rw [shiftClause_union]; apply Finset.mem_union_right; dsimp only [m]; simp [shiftClause_singleton], ?_⟩
      unfold SLit.eval counterAssign
      have h41 : (m + 1 + d - j) % 4 = 1 := by
        rw [show m + 1 + d - j = (m + (d - j)) + 1 by ring, Int.add_emod,
          Int.add_emod m (d - j), hm4, hd4]; rfl
      rw [tauMod_mod4_one n _ h41]
    · refine ⟨⟨m + 2 + d, false⟩,
        by rw [shiftClause_union]; apply Finset.mem_union_right; dsimp only [m]; simp [shiftClause_singleton], ?_⟩
      unfold SLit.eval counterAssign
      have h2 : tauMod n (m + 2 + d - j) = Sum.inr false := by
        apply tauMod_modM_two n (m + 2 + d - j)
        have heq : m + 2 + d - j = m + (2 + (d - j)) := by ring
        rw [heq, Int.add_emod, Int.emod_self, zero_add, Int.emod_emod, Int.add_emod, hdm, add_zero,
          Int.emod_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [h2]
    · refine ⟨⟨m + 3 + d, false⟩,
        by rw [shiftClause_union]; apply Finset.mem_union_right; dsimp only [m]; simp [shiftClause_singleton], ?_⟩
      unfold SLit.eval counterAssign
      have h3 : tauMod n (m + 3 + d - j) = Sum.inr false := by
        apply tauMod_modM_three n (m + 3 + d - j)
        have heq : m + 3 + d - j = m + (3 + (d - j)) := by ring
        rw [heq, Int.add_emod, Int.emod_self, zero_add, Int.emod_emod, Int.add_emod, hdm, add_zero,
          Int.emod_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [h3]
  · have hsep_sub : sepClause ⊆ C := by
      simp only [vnClauses, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl <;> exact Finset.subset_union_left
    exact SClause.eval_mono (mapClause_mono _ hsep_sub) (counterAssign_sat_sep_off n j d hdm)

/-- Reading `blockVars n b` at shift `d = j + q * m` under `counterAssign n j` yields the exact
`Nat.testBit` representation of `(q + b) mod 2^n`. -/
private theorem counterAssign_blockVars_eq (n : ℕ) (j d : ℤ) (b : ℤ)
    (hdm : (d - j) % (blockMod n : ℤ) = 0) (k : Fin n) :
    counterAssign n j (blockVars n b k + d) =
      Nat.testBit (((d - j) / (blockMod n : ℤ) + b) % ((2 ^ n : ℕ) : ℤ)).toNat (n - 1 - k.val) := by
  let m : ℤ := (blockMod n : ℤ)
  have hm_pos : 0 < m := by dsimp [m]; unfold blockMod; omega
  have hlt_z : ((4 * k.val + 7 : ℕ) : ℤ) < m := by
    dsimp [m]; unfold blockMod; have := k.isLt; omega
  have hdj : d - j = ((d - j) / m) * m := by
    have := Int.mul_ediv_add_emod (d - j) m; rw [hdm, add_zero] at this; linarith
  have hoff : blockVars n b k + d - j = ((d - j) / m + b) * m + ((4 * k.val + 7 : ℕ) : ℤ) := by
    unfold blockVars; dsimp [m] at hdj ⊢; linarith
  have hdiv : (blockVars n b k + d - j) / m = (d - j) / m + b := by
    have hdm2 := Int.mul_ediv_add_emod (blockVars n b k + d - j) m
    have hr1 : 0 ≤ (blockVars n b k + d - j) % m := Int.emod_nonneg _ (by omega)
    have hr2 : (blockVars n b k + d - j) % m < m := Int.emod_lt_of_pos _ hm_pos
    nlinarith
  have hmod : (blockVars n b k + d - j) % m = ((4 * k.val + 7 : ℕ) : ℤ) := by
    have hdm2 := Int.mul_ediv_add_emod (blockVars n b k + d - j) m
    rw [hdiv] at hdm2; nlinarith
  have hτ : tauMod n (blockVars n b k + d - j) = Sum.inl k := by
    unfold tauMod tauSubst
    have hval := modM_val_int (blockMod n) (blockMod_pos n) (blockVars n b k + d - j)
    have hv : (modM (blockMod n) (blockMod_pos n) (blockVars n b k + d - j)).val = 4 * k.val + 7 := by
      dsimp [m] at hmod; omega
    have hmod4 : (4 * k.val + 7) % 4 = 3 := by omega
    have hne3 : 4 * k.val + 7 ≠ 3 := by omega
    simp only [hv, hmod4, OfNat.ofNat_ne_zero, ↓reduceDIte, Nat.reduceEqDiff, hne3]
    congr 1; apply Fin.ext; dsimp only; omega
  unfold counterAssign; dsimp only; rw [hτ, hdiv]

/-- `counterAssign n j` satisfies every clause of `Shifts(D_$ \/ Step_0^n(blockVars 0; blockVars 1))`
across all of `Int`. -/
theorem counterAssign_sat_step0 (n : ℕ) (hn : 1 ≤ n) (j d : ℤ)
    {C : SClause ℤ} (hC : C ∈ stepClauses n 0 (by omega) (blockVars n 0) (blockVars n 1)) :
    (shiftClause d (sepClause ∪ C)).eval (counterAssign n j) := by
  by_cases hdm : (d - j) % (blockMod n : ℤ) = 0
  · rw [shiftClause_union]
    apply SClause.eval_mono Finset.subset_union_right
    rw [shiftClause_eval_iff]
    let q : ℤ := (d - j) / (blockMod n : ℤ)
    have hfun0 : (fun v => counterAssign n j (v + d)) ∘ blockVars n 0 =
        fun k : Fin n => Nat.testBit (q % ((2 ^ n : ℕ) : ℤ)).toNat (n - 1 - k.val) := by
      funext k; simp only [Function.comp_apply, counterAssign_blockVars_eq n j d 0 hdm k, add_zero]; rfl
    have hfun1 : (fun v => counterAssign n j (v + d)) ∘ blockVars n 1 =
        fun k : Fin n => Nat.testBit ((q + 1) % ((2 ^ n : ℕ) : ℤ)).toNat (n - 1 - k.val) := by
      funext k; simp only [Function.comp_apply, counterAssign_blockVars_eq n j d 1 hdm k]; rfl
    have hpow_pos : (0 : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos n
    have hlt0 : (q % ((2 ^ n : ℕ) : ℤ)).toNat < 2 ^ n := by
      have := Int.emod_nonneg q (by omega : ((2 ^ n : ℕ) : ℤ) ≠ 0); have := Int.emod_lt_of_pos q hpow_pos; omega
    have hlt1 : ((q + 1) % ((2 ^ n : ℕ) : ℤ)).toNat < 2 ^ n := by
      have := Int.emod_nonneg (q + 1) (by omega : ((2 ^ n : ℕ) : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (q + 1) hpow_pos; omega
    refine (stepClauses_eval_iff n 0 (by omega) (blockVars n 0) (blockVars n 1) _).mpr ?_ C hC
    rw [hfun0, hfun1, binVal_testBit n _ hlt0, binVal_testBit n _ hlt1, pow_zero]
    have hmod_int : (q + 1) % ((2 ^ n : ℕ) : ℤ) = (q % ((2 ^ n : ℕ) : ℤ) + 1) % ((2 ^ n : ℕ) : ℤ) := by
      simp only [Int.add_emod, Int.emod_emod]
    have hcast0 : ((q % ((2 ^ n : ℕ) : ℤ)).toNat : ℤ) = q % ((2 ^ n : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg q (by omega))
    have hcast1 : (((q + 1) % ((2 ^ n : ℕ) : ℤ)).toNat : ℤ) = (q + 1) % ((2 ^ n : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q + 1) (by omega))
    have hmod_nat : ((((q % ((2 ^ n : ℕ) : ℤ)).toNat + 1) % 2 ^ n : ℕ) : ℤ) =
        (q % ((2 ^ n : ℕ) : ℤ) + 1) % ((2 ^ n : ℕ) : ℤ) := by rw [← hcast0]; norm_cast
    omega
  · rw [shiftClause_union]
    exact SClause.eval_mono Finset.subset_union_left (counterAssign_sat_sep_off n j d hdm)

/-- Every clause of `psiShiftCNF n hn` is nonempty and has variable span strictly less than
`2 * blockMod n` (so it touches at most `3` consecutive blocks of length `blockMod n`). -/
theorem psiShiftCNF_nonempty_and_span (n : ℕ) (hn : 1 ≤ n)
    {C : SClause ℤ} (hC : C ∈ psiShiftCNF n hn) :
    C.vars.Nonempty ∧ ∀ u ∈ C.vars, ∀ v ∈ C.vars, v - u < 2 * (blockMod n : ℤ) := by
  obtain ⟨B, hB, d, rfl⟩ := hC
  have hvars_shift : ∀ w : ℤ, w ∈ (shiftClause d B).vars ↔ w - d ∈ B.vars := by
    intro w; simp only [SClause.vars, shiftClause, Finset.mem_image, mem_mapClause]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, by dsimp; ring⟩
    · rintro ⟨l, hl, h⟩; exact ⟨⟨l.var + d, l.pol⟩, ⟨l, hl, rfl⟩, by dsimp; omega⟩
  have hB_prop : B.vars.Nonempty ∧ ∀ u ∈ B.vars, 0 ≤ u ∧ u < 2 * (blockMod n : ℤ) := by
    have hB' : B ∈ psiBase n hn := hB
    unfold psiBase at hB'
    have hm8 : 8 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
    rcases Finset.mem_union.mp hB' with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with hW | hSt
        · have hpat_bd : ∀ (p : PartialStr), p.length ≤ blockMod n →
              (∃ (j : ℕ) (hj : j < p.length) (b : Bool), p[j] = some b) →
              (forbidPattern p).vars.Nonempty ∧
              ∀ u ∈ (forbidPattern p).vars, 0 ≤ u ∧ u < 2 * (blockMod n : ℤ) := by
            intro p hplen ⟨j0, hj0, b0, hp0⟩
            refine ⟨⟨(j0 : ℤ), Finset.mem_image.mpr
              ⟨⟨(j0 : ℤ), !b0⟩, mem_forbidPattern.mpr ⟨j0, hj0, b0, hp0, rfl⟩, rfl⟩⟩, ?_⟩
            intro u hu
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨j, hj, b, _, rfl⟩ := mem_forbidPattern.mp hl
            dsimp only; omega
          unfold wnClauses at hW
          rcases Finset.mem_union.mp hW with hW12 | hW3
          · rcases Finset.mem_union.mp hW12 with hW1 | hW2
            · simp only [List.mem_toFinset, List.mem_map, no01Patterns, List.mem_cons,
                List.not_mem_nil, or_false] at hW1
              obtain ⟨p, hp, rfl⟩ := hW1
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact hpat_bd _ (by unfold blockMod; simp; omega) ⟨0, by decide, _, rfl⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hW2
              rcases hW2 with rfl | rfl | rfl | rfl
              · exact hpat_bd _ (by unfold blockMod patCtrl1; simp; omega) ⟨0, by decide, false, rfl⟩
              · exact hpat_bd _ (by unfold blockMod patCtrl00; simp; omega) ⟨0, by decide, false, rfl⟩
              · exact hpat_bd _ (by unfold blockMod patNo0101; simp) ⟨0, by decide, false, rfl⟩
              · refine hpat_bd _ (by rw [patNoRun_length]; unfold blockMod; omega)
                  ⟨0, by rw [patNoRun_length]; omega, false, ?_⟩
                unfold patNoRun; simp only [List.replicate_succ, List.flatten_cons]; rfl
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hW3
            have hk_lt : k < n := Finset.mem_range.mp hk
            refine hpat_bd _ (by rw [patSepGap_length]; unfold blockMod; omega)
              ⟨0, by rw [patSepGap_length]; omega, false, ?_⟩
            simp [patSepGap]
        · obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp hSt
          refine ⟨⟨0, Finset.mem_image.mpr ⟨⟨0, true⟩, Finset.mem_union_left _
            (by rw [sepClause_eq]; simp), rfl⟩⟩, ?_⟩
          intro u hu
          rw [SClause.vars, Finset.image_union] at hu
          rcases Finset.mem_union.mp hu with hs | hc
          · rw [sepClause_eq] at hs; simp only [Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl | rfl <;> omega
          · have hmem := stepClauses_vars_subset n 0 (by omega) _ _ hC₀ hc
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
              (unfold blockVars blockMod; have := j.isLt; omega)
      · simp only [vnClauses, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl | rfl <;>
          refine ⟨⟨0, Finset.mem_image.mpr ⟨⟨0, true⟩, Finset.mem_union_left _
            (by rw [sepClause_eq]; simp), rfl⟩⟩, fun u hu => ?_⟩ <;>
          (rw [SClause.vars, Finset.image_union, sepClause_eq] at hu;
           simp only [Finset.mem_union, Finset.image_insert, Finset.image_singleton,
             Finset.mem_insert, Finset.mem_singleton] at hu;
           rcases hu with (rfl | rfl | rfl | rfl) | rfl <;> omega)
    · rw [Finset.mem_singleton.mp h4]
      refine ⟨⟨0, Finset.mem_image.mpr ⟨⟨0, true⟩, Finset.mem_union_left _
        (by rw [sepClause_eq]; simp), rfl⟩⟩, fun u hu => ?_⟩
      rw [SClause.vars, Finset.image_union, sepClause_eq] at hu
      simp only [Finset.mem_union, Finset.image_insert, Finset.image_singleton,
        Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl) | rfl <;> omega
  obtain ⟨⟨u0, hu0⟩, hbd⟩ := hB_prop
  refine ⟨⟨u0 + d, (hvars_shift _).mpr (by simpa using hu0)⟩, fun u hu v hv => ?_⟩
  have h1 := hbd (u - d) ((hvars_shift u).mp hu)
  have h2 := hbd (v - d) ((hvars_shift v).mp hv)
  omega

/-- **IOO21 Lemma 22 (`[LEM22-N4]`):** for every `n >= 1`, any finite set `S` of clauses from
`psiShiftCNF n hn` with `3 * S.card <= 2 ^ (n - 2)` is satisfiable.
(For `n <= 3`, `2^(n-2) / 3 = 0` so `S = empty`; for `n >= 4`, up to `2^(n-2)` adjacent blocks
encode `0 .. 2^(n-2) - 1 < 2^(n-1)`, satisfying `D_$ \/ ~x_7` throughout.) -/
theorem ioo21_lemma22_small_subset_sat (n : ℕ) (hn : 1 ≤ n) :
    ∀ (S : Finset (SClause ℤ)),
      (∀ C ∈ S, C ∈ psiShiftCNF n hn) →
      3 * S.card ≤ 2 ^ (n - 2) →
      ∃ a : ℤ → Bool, ∀ C ∈ S, C.eval a := by
  classical
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
      intro hS hle
      by_cases hEmpty : S = ∅
      · subst hEmpty; exact ⟨fun _ => false, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
        have hn4 : 4 ≤ n := by
          by_contra hlt
          have hpow : 2 ^ (n - 2) ≤ 2 :=
            (Nat.pow_le_pow_right (by omega) (show n - 2 ≤ 1 by omega)).trans (by norm_num)
          omega
        let m : ℤ := (blockMod n : ℤ)
        have hm_pos : 0 < m := by dsimp [m]; unfold blockMod; omega
        let allVars : Finset ℤ := S.biUnion SClause.vars
        have hall_ne : allVars.Nonempty := by
          obtain ⟨C0, hC0⟩ := hSne
          obtain ⟨v0, hv0⟩ := (psiShiftCNF_nonempty_and_span n hn (hS C0 hC0)).1
          exact ⟨v0, Finset.mem_biUnion.mpr ⟨C0, hC0, hv0⟩⟩
        let j : ℤ := allVars.min' hall_ne
        have hj_mem : j ∈ allVars := Finset.min'_mem allVars hall_ne
        have hj_le : ∀ C ∈ S, ∀ v ∈ C.vars, j ≤ v := fun C hC v hv =>
          Finset.min'_le allVars v (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩)
        let bMin (C : SClause ℤ) : ℕ :=
          if h : C.vars.Nonempty then ((C.vars.min' h - j) / m).toNat else 0
        let bMax (C : SClause ℤ) : ℕ :=
          if h : C.vars.Nonempty then ((C.vars.max' h - j) / m).toNat else 0
        let touched (C : SClause ℤ) : Finset ℕ := Finset.Icc (bMin C) (bMax C)
        have hbMin_le_bMax : ∀ C ∈ S, bMin C ≤ bMax C := by
          intro C hC
          have hne := (psiShiftCNF_nonempty_and_span n hn (hS C hC)).1
          dsimp only [bMin, bMax]; simp only [hne, ↓reduceDIte]
          have hle_v : C.vars.min' hne ≤ C.vars.max' hne := Finset.min'_le _ _ (Finset.max'_mem _ hne)
          have hdiv := Int.ediv_le_ediv hm_pos (show C.vars.min' hne - j ≤ C.vars.max' hne - j by omega)
          omega
        have htouch_le3 : ∀ C ∈ S, (touched C).card ≤ 3 := by
          intro C hC
          obtain ⟨hne, hspan⟩ := psiShiftCNF_nonempty_and_span n hn (hS C hC)
          set t := C.vars.min' hne
          set T := C.vars.max' hne
          have ht_le : j ≤ t := hj_le C hC t (Finset.min'_mem C.vars hne)
          have hT_le : j ≤ T := hj_le C hC T (Finset.max'_mem C.vars hne)
          have hT_span : T - t < 2 * m := hspan t (Finset.min'_mem _ hne) T (Finset.max'_mem _ hne)
          have hdiv_le : (T - j) / m ≤ (t - j) / m + 2 := by
            have := Int.mul_ediv_add_emod (t - j) m; have := Int.emod_lt_of_pos (t - j) hm_pos
            have := Int.mul_ediv_add_emod (T - j) m
            have : 0 ≤ (T - j) % m := Int.emod_nonneg _ (by omega); nlinarith
          have hnn1 : 0 ≤ (t - j) / m := Int.ediv_nonneg (by omega) (by omega)
          have hnn2 : 0 ≤ (T - j) / m := Int.ediv_nonneg (by omega) (by omega)
          have hb_le : bMax C ≤ bMin C + 2 := by
            dsimp only [bMin, bMax]; simp only [hne, ↓reduceDIte]
            change ((T - j) / m).toNat ≤ ((t - j) / m).toNat + 2; omega
          simp only [touched, Nat.card_Icc]; omega
        let B : Finset ℕ := S.biUnion touched
        have hB_card : B.card ≤ 2 ^ (n - 2) := by
          calc B.card ≤ ∑ C ∈ S, (touched C).card := Finset.card_biUnion_le
            _ ≤ ∑ _C ∈ S, 3 := Finset.sum_le_sum fun C hC => htouch_le3 C hC
            _ = S.card * 3 := by simp
            _ ≤ 2 ^ (n - 2) := by omega
        have hex_b0 : ∃ C0 ∈ S, bMin C0 = 0 := by
          obtain ⟨C0, hC0, hjC0⟩ := Finset.mem_biUnion.mp hj_mem
          have hne := (psiShiftCNF_nonempty_and_span n hn (hS C0 hC0)).1
          have hmin_eq : C0.vars.min' hne = j :=
            le_antisymm (Finset.min'_le _ j hjC0) (hj_le C0 hC0 _ (Finset.min'_mem _ hne))
          exact ⟨C0, hC0, by dsimp only [bMin]; simp only [hne, ↓reduceDIte, hmin_eq, sub_self]; simp⟩
        by_cases hgap : ∃ g : ℕ, g ∉ B ∧ ∃ bR ∈ B, g < bR
        · obtain ⟨g, hg_not, bR, hbR_mem, hgbR⟩ := hgap
          let SL := S.filter fun C => bMax C < g; let SR := S.filter fun C => g < bMin C
          have hpart : ∀ C ∈ S, C ∈ SL ∨ C ∈ SR := fun C hC => by
            have hle_mm := hbMin_le_bMax C hC
            by_cases h1 : bMax C < g; · exact Or.inl (Finset.mem_filter.mpr ⟨hC, h1⟩)
            · by_cases h2 : g < bMin C; · exact Or.inr (Finset.mem_filter.mpr ⟨hC, h2⟩)
              · exact False.elim (hg_not (Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
          have hSL_ne : SL.Nonempty := by
            obtain ⟨C0, hC0, hb0⟩ := hex_b0
            exact ⟨C0, Finset.mem_filter.mpr ⟨hC0, by
              by_contra hge
              exact hg_not (Finset.mem_biUnion.mpr ⟨C0, hC0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)⟩⟩
          have hSR_ne : SR.Nonempty := by
            obtain ⟨CR, hCR, hbR⟩ := Finset.mem_biUnion.mp hbR_mem
            have hbR_le : bR ≤ bMax CR := (Finset.mem_Icc.mp hbR).2
            exact ⟨CR, Finset.mem_filter.mpr ⟨hCR, by
              by_contra hle'
              exact hg_not (Finset.mem_biUnion.mpr ⟨CR, hCR, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)⟩⟩
          have hdisj_LR : Disjoint SL SR := Finset.disjoint_left.mpr fun C hL hR => by
            have h1 := (Finset.mem_filter.mp hL).2; have h2 := (Finset.mem_filter.mp hR).2
            have hle_mm := hbMin_le_bMax C (Finset.mem_filter.mp hL).1; omega
          have hunion_LR : SL ∪ SR = S := by
            ext C; simp only [Finset.mem_union]
            exact ⟨fun h => h.elim (fun hL => (Finset.mem_filter.mp hL).1) (fun hR => (Finset.mem_filter.mp hR).1),
              hpart C⟩
          have hcard_sum : SL.card + SR.card = S.card := by rw [← Finset.card_union_of_disjoint hdisj_LR, hunion_LR]
          have hSL_lt : SL.card < k := by have := Finset.card_pos.mpr hSR_ne; omega
          have hSR_lt : SR.card < k := by have := Finset.card_pos.mpr hSL_ne; omega
          obtain ⟨aL, haL⟩ := ih SL.card hSL_lt SL rfl (fun C hC => hS C (Finset.mem_filter.mp hC).1) (by omega)
          obtain ⟨aR, haR⟩ := ih SR.card hSR_lt SR rfl (fun C hC => hS C (Finset.mem_filter.mp hC).1) (by omega)
          let a : ℤ → Bool := fun v => if v < j + (g : ℤ) * m then aL v else aR v
          refine ⟨a, fun C hC => ?_⟩
          rcases hpart C hC with hL | hR
          · have hlt_g : bMax C < g := (Finset.mem_filter.mp hL).2
            have hne := (psiShiftCNF_nonempty_and_span n hn (hS C hC)).1
            rw [SClause.eval_congr (b := aL)]; · exact haL C hL
            · intro v hv; have hv_le : v ≤ C.vars.max' hne := Finset.le_max' C.vars v hv
              have hnn : 0 ≤ (C.vars.max' hne - j) / m :=
                Int.ediv_nonneg (by have := hj_le C hC _ (Finset.max'_mem _ hne); omega) (by omega)
              have hdiv_lt : (C.vars.max' hne - j) / m < (g : ℤ) := by
                dsimp only [bMax] at hlt_g; simp only [hne, ↓reduceDIte] at hlt_g; omega
              have h1 := Int.mul_ediv_add_emod (C.vars.max' hne - j) m
              have hrem := Int.emod_lt_of_pos (C.vars.max' hne - j) hm_pos
              have hv_lt : v < j + (g : ℤ) * m := by nlinarith
              simp [a, hv_lt]
          · have hgt_g : g < bMin C := (Finset.mem_filter.mp hR).2
            have hne := (psiShiftCNF_nonempty_and_span n hn (hS C hC)).1
            rw [SClause.eval_congr (b := aR)]; · exact haR C hR
            · intro v hv; have hv_ge : C.vars.min' hne ≤ v := Finset.min'_le C.vars v hv
              have hnn : 0 ≤ (C.vars.min' hne - j) / m :=
                Int.ediv_nonneg (by have := hj_le C hC _ (Finset.min'_mem _ hne); omega) (by omega)
              have hdiv_gt : (g : ℤ) + 1 ≤ (C.vars.min' hne - j) / m := by
                dsimp only [bMin] at hgt_g; simp only [hne, ↓reduceDIte] at hgt_g; omega
              have h1 := Int.mul_ediv_add_emod (C.vars.min' hne - j) m
              have hrem_nn : 0 ≤ (C.vars.min' hne - j) % m := Int.emod_nonneg _ (by omega)
              have hv_ge' : ¬ (v < j + (g : ℤ) * m) := by nlinarith
              simp [a, hv_ge']
        · push Not at hgap
          have hB_lt : ∀ b ∈ B, b < 2 ^ (n - 2) := fun b hb => by
            have hsub : Finset.range (b + 1) ⊆ B := fun r hr => by
              have hrb : r < b + 1 := Finset.mem_range.mp hr
              by_cases hreq : r = b; · exact hreq ▸ hb
              · by_contra hrn; have := hgap r hrn b hb; omega
            have hle_card : b + 1 ≤ B.card := by simpa using Finset.card_le_card hsub
            omega
          refine ⟨counterAssign n j, fun C hC => ?_⟩
          obtain ⟨A, hA, d, rfl⟩ := hS C hC
          have hA' : A ∈ psiBase n hn := hA; unfold psiBase at hA'
          rcases Finset.mem_union.mp hA' with h123 | h4
          · rcases Finset.mem_union.mp h123 with h12 | h3
            · rcases Finset.mem_union.mp h12 with hW | hSt
              · exact counterAssign_sat_wn n j hW d
              · obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp hSt; exact counterAssign_sat_step0 n hn j d hC₀
            · exact counterAssign_sat_vn n j h3 d
          · have hAeq : A = sepClause ∪ {⟨7, false⟩} := Finset.mem_singleton.mp h4; subst hAeq
            by_cases hdm : (d - j) % (blockMod n : ℤ) = 0
            · set C₀ : SClause ℤ := shiftClause d (sepClause ∪ {⟨7, false⟩})
              have hd_in_vars : d ∈ C₀.vars := Finset.mem_image.mpr ⟨⟨d, true⟩, by
                dsimp only [C₀]; rw [shiftClause_union, sepClause_eq]; apply Finset.mem_union_left
                simp [shiftClause_insert, shiftClause_singleton], rfl⟩
              have hj_le_d : j ≤ d := hj_le C₀ hC d hd_in_vars
              have hne : C₀.vars.Nonempty := (psiShiftCNF_nonempty_and_span n hn (hS C₀ hC)).1
              have hd_le_max : d ≤ C₀.vars.max' hne := Finset.le_max' C₀.vars d hd_in_vars
              let q : ℤ := (d - j) / m; have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
              have hq_le_bmax : q.toNat ≤ bMax C₀ := by
                dsimp only [bMax]; simp only [hne, ↓reduceDIte]
                have := Int.ediv_le_ediv hm_pos (show d - j ≤ C₀.vars.max' hne - j by omega); omega
              have hbmax_mem : bMax C₀ ∈ B :=
                Finset.mem_biUnion.mpr ⟨C₀, hC, Finset.mem_Icc.mpr ⟨hbMin_le_bMax C₀ hC, le_refl _⟩⟩
              have hq_lt_2n2 : q.toNat < 2 ^ (n - 2) := lt_of_le_of_lt hq_le_bmax (hB_lt _ hbmax_mem)
              have hq_lt_2n1 : q.toNat < 2 ^ (n - 1) := lt_trans hq_lt_2n2 (Nat.pow_lt_pow_right (by omega) (by omega))
              have hq_lt_2n : q.toNat < 2 ^ n := lt_trans hq_lt_2n1 (Nat.pow_lt_pow_right (by omega) (by omega))
              dsimp only [C₀]; rw [shiftClause_union]; apply SClause.eval_mono Finset.subset_union_right
              refine ⟨⟨7 + d, false⟩, by simp [shiftClause_singleton], ?_⟩
              unfold SLit.eval
              have hbv7 : blockVars n 0 ⟨0, by omega⟩ = 7 := by simp [blockVars]
              rw [← hbv7, counterAssign_blockVars_eq n j d 0 hdm ⟨0, by omega⟩, add_zero]
              have hq_mod : (q % ((2 ^ n : ℕ) : ℤ)).toNat = q.toNat := by
                rw [Int.emod_eq_of_lt hq_nn (show q < ((2 ^ n : ℕ) : ℤ) by omega)]
              change Nat.testBit (q % ((2 ^ n : ℕ) : ℤ)).toNat (n - 1 - 0) = false
              rw [hq_mod, Nat.sub_zero, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hq_lt_2n1]; rfl
            · rw [shiftClause_union]
              exact SClause.eval_mono Finset.subset_union_left (counterAssign_sat_sep_off n j d hdm)

/-- **`[LEM22-N4]` Boundary Witness:** confirms `(1/3) * 2^(n-2) < 1` for `n <= 3` (where Lemma 22
is trivial `S_Res >= 1`) vs `>= 1` for `n >= 4` (where `<= 2^(n-2)` blocks encode
`0 .. 2^(n-2) - 1 < 2^(n-1)`). -/
theorem ioo21_lem22_n4_boundary_control :
    (2 ^ (1 - 2) / 3 = 0 ∧ 2 ^ (2 - 2) / 3 = 0 ∧ 2 ^ (3 - 2) / 3 = 0 ∧ 2 ^ (4 - 2) / 3 = 1) ∧
    (∀ n : ℕ, 4 ≤ n → 1 ≤ 2 ^ (n - 2) / 3 ∧ 2 ^ (n - 2) < 2 ^ (n - 1)) := by
  refine ⟨by decide, fun n hn => ⟨?_, Nat.pow_lt_pow_right (by omega) (by omega)⟩⟩
  have h4 : 2 ^ 2 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **IOO21 Theorem 21 (Classical Resolution Exponential Lower Bound on `Psi_n`):**
for EVERY `n >= 1`, every classical DAG Resolution refutation `pi` of `psiShiftCNF n hn`
satisfies `2 ^ (n - 2) < 3 * pi.size` (hence `Omega(2^n)`). -/
theorem ioo21_theorem21_classical_res_exp_lb (n : ℕ) (hn : 1 ≤ n)
    (π : WResProof (psiShiftCNF n hn)) :
    2 ^ (n - 2) < 3 * π.size := by
  classical
  let usedAxioms : Finset (SClause ℤ) :=
    (π.steps.filterMap fun | .axiom_ C => some C | _ => none).toFinset
  have hcard_le : usedAxioms.card ≤ π.size := by
    calc usedAxioms.card ≤ (π.steps.filterMap fun | .axiom_ C => some C | _ => none).length :=
          List.toFinset_card_le _
      _ ≤ π.steps.length := List.length_filterMap_le _ _
  have hsub : ∀ C ∈ usedAxioms, C ∈ psiShiftCNF n hn := by
    intro C hC
    have hmem := List.mem_toFinset.mp hC
    obtain ⟨s, hs, hopt⟩ := List.mem_filterMap.mp hmem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have hv := π.valid k hk
    unfold WResStepValid at hv
    cases hsk : π.steps[k]'hk with
    | axiom_ A =>
        rw [hsk] at hv hopt
        have hAC : A = C := Option.some.inj hopt
        exact hAC ▸ hv
    | weaken _ _ => rw [hsk] at hopt; cases hopt
    | resolve _ _ _ _ => rw [hsk] at hopt; cases hopt
  have hvalid_sub : ∀ k (hk : k < π.steps.length),
      WResStepValid (↑usedAxioms : Set (SClause ℤ)) π.steps k hk := by
    intro k hk
    have hv := π.valid k hk
    unfold WResStepValid at hv ⊢
    cases hsk : π.steps[k]'hk with
    | axiom_ A =>
        refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filterMap.mpr ?_))
        exact ⟨.axiom_ A, hsk ▸ List.getElem_mem hk, rfl⟩
    | weaken i C => rw [hsk] at hv; exact hv
    | resolve i j v C => rw [hsk] at hv; exact hv
  let π_sub : WResProof (↑usedAxioms : Set (SClause ℤ)) :=
    ⟨⟨π.steps, π.nonempty, hvalid_sub⟩, π.refutes⟩
  have hunsat : FormulaUnsat (↑usedAxioms : Set (SClause ℤ)) := wResProof_sound π_sub
  by_contra hle
  push Not at hle
  obtain ⟨a, hsat⟩ := ioo21_lemma22_small_subset_sat n hn usedAxioms hsub (by omega)
  exact hunsat a fun C hC => hsat C hC

/-- **IOO21 Theorem 21 (Complete Exponential Separation between Classical Resolution and
Shift-Resolution):** for every `n >= 1`, `psiShiftCNF n hn` simultaneously requires
`2 ^ (n - 2) < 3 * pi.size` (`Omega(2^n)`) in classical DAG Resolution while admitting a
`Shift-Resolution` refutation of length `<= 1600 * n^2 + 600 * n + 700` (`O(n^2)`). -/
theorem ioo21_theorem21_exponential_separation (n : ℕ) (hn : 1 ≤ n) :
    (∀ π : WResProof (psiShiftCNF n hn), 2 ^ (n - 2) < 3 * π.size) ∧
    (∃ π : ShiftResProof (psiShiftCNF n hn), π.size ≤ 1600 * n ^ 2 + 600 * n + 700) :=
  ⟨ioo21_theorem21_classical_res_exp_lb n hn, ioo21_theorem21_shift_res_poly_ub n hn⟩

/-! ## Section 4: Weakening-Elimination Bridge (`size_no_weak <= size_weak`) and Corollary 18 -/

/-- Translate an `Urquhart87` `ZMod 2` literal (`0` = false, `1` = true) to `SLit (Fin m)`. -/
def urqLitToSLit {m : ℕ} (l : PNP.Urquhart87ExpanderTseitinCore.Lit m) : SLit (Fin m) :=
  ⟨l.var, decide (l.val = 1)⟩

/-- Translate an `SLit (Fin m)` back to an `Urquhart87` `ZMod 2` literal. -/
def sLitToUrqLit {m : ℕ} (l : SLit (Fin m)) : PNP.Urquhart87ExpanderTseitinCore.Lit m :=
  ⟨l.var, if l.pol then 1 else 0⟩

/-- Round-trip identity `sLitToUrqLit (urqLitToSLit l) = l`. -/
@[simp]
theorem sLitToUrqLit_urqLitToSLit {m : ℕ} (l : PNP.Urquhart87ExpanderTseitinCore.Lit m) :
    sLitToUrqLit (urqLitToSLit l) = l := by
  cases l with
  | mk v b =>
      unfold sLitToUrqLit urqLitToSLit
      rcases PNP.Urquhart87ExpanderTseitinCore.zmod2_eq_zero_or_one b with rfl | rfl <;> rfl

/-- Round-trip identity `urqLitToSLit (sLitToUrqLit l) = l`. -/
@[simp]
theorem urqLitToSLit_sLitToUrqLit {m : ℕ} (l : SLit (Fin m)) :
    urqLitToSLit (sLitToUrqLit l) = l := by
  cases l with
  | mk v p => cases p <;> rfl

/-- Translate an `Urquhart87` clause to `SClause (Fin m)`. -/
def urqClauseToSClause {m : ℕ} (C : PNP.Urquhart87ExpanderTseitinCore.Clause m) :
    SClause (Fin m) :=
  C.image urqLitToSLit

/-- Translate an `SClause (Fin m)` to an `Urquhart87` clause. -/
def sClauseToUrqClause {m : ℕ} (C : SClause (Fin m)) :
    PNP.Urquhart87ExpanderTseitinCore.Clause m :=
  C.image sLitToUrqLit

/-- Translate an `Urquhart87` CNF formula to `Finset (SClause (Fin m))`. -/
def urqCNFToFinset {m : ℕ} (F : PNP.Urquhart87ExpanderTseitinCore.CNF m) :
    Finset (SClause (Fin m)) :=
  F.image urqClauseToSClause

/-- `sClauseToUrqClause` is the exact inverse of `urqClauseToSClause`. -/
@[simp]
theorem sClauseToUrqClause_urqClauseToSClause {m : ℕ}
    (C : PNP.Urquhart87ExpanderTseitinCore.Clause m) :
    sClauseToUrqClause (urqClauseToSClause C) = C := by
  ext l
  simp only [sClauseToUrqClause, urqClauseToSClause, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨l₀, hl₀, rfl⟩, rfl⟩; simpa using hl₀
  · intro hl; exact ⟨urqLitToSLit l, ⟨l, hl, rfl⟩, sLitToUrqLit_urqLitToSLit l⟩

/-- `sClauseToUrqClause` preserves `Finset.erase` since `sLitToUrqLit` is injective. -/
theorem sClauseToUrqClause_erase {m : ℕ} (C : SClause (Fin m)) (l : SLit (Fin m)) :
    sClauseToUrqClause (C.erase l) = (sClauseToUrqClause C).erase (sLitToUrqLit l) := by
  ext x
  simp only [sClauseToUrqClause, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    exact ⟨fun heq => hne (by have := congrArg urqLitToSLit heq; simpa using this), ⟨y, hy, rfl⟩⟩
  · rintro ⟨hne, ⟨y, hy, rfl⟩⟩
    exact ⟨y, ⟨fun h => hne (h ▸ rfl), hy⟩, rfl⟩

/-- **Weakening-Elimination Bridge (`size_no_weak <= size_weak`):**
given any weakening-allowed `WResProof` of `urqCNFToFinset F`, constructs a weakening-free
`PNP.Urquhart87ResolutionClauseWidthCore.ResProof F` of size at most `pi.size`. -/
theorem wResProof_to_urquhart_resProof {m : ℕ}
    {F : PNP.Urquhart87ExpanderTseitinCore.CNF m}
    (π : WResProof (↑(urqCNFToFinset F) : Set (SClause (Fin m)))) :
    ∃ π' : PNP.Urquhart87ResolutionClauseWidthCore.ResProof F, π'.size ≤ π.size := by
  obtain ⟨π₀, hnw, hsz₀⟩ := ioo21_lemma17_elim_const_true π
  let mapU : WResStep (Fin m) → PNP.Urquhart87ResolutionClauseWidthCore.ResStep m
    | .axiom_ C => .axiom_ (sClauseToUrqClause C)
    | .weaken _ C => .axiom_ (sClauseToUrqClause C)
    | .resolve i j v C => .resolve i j v (sClauseToUrqClause C)
  have hcl : ∀ s, (mapU s).clause = sClauseToUrqClause s.clause := by
    intro s; cases s <;> rfl
  let steps' := π₀.steps.map mapU
  have hne' : steps' ≠ [] := by simp [steps', π₀.nonempty]
  have hval' : ∀ k (hk : k < steps'.length),
      PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid F steps' k hk := by
    intro k hk
    have hk0 : k < π₀.steps.length := by simpa [steps'] using hk
    have hv := π₀.valid k hk0
    have hs_nw := hnw (π₀.steps[k]'hk0) (List.getElem_mem hk0)
    unfold PNP.Urquhart87ResolutionClauseWidthCore.ResStepValid
    rw [List.getElem_map]
    unfold WResStepValid at hv
    cases hsk : π₀.steps[k]'hk0 with
    | axiom_ C =>
        rw [hsk] at hv; dsimp only at hv
        obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv.1)
        simpa [mapU] using hAF
    | weaken _ _ => rw [hsk] at hs_nw; exact False.elim hs_nw
    | resolve i j v C =>
        rw [hsk] at hv; dsimp only at hv
        obtain ⟨hi, hj, h1, h2, hCeq⟩ := hv
        refine ⟨hi, hj, ?_, ?_, ?_⟩
        · rw [List.getElem_map, hcl]; exact Finset.mem_image.mpr ⟨⟨v, true⟩, h1, rfl⟩
        · rw [List.getElem_map, hcl]; exact Finset.mem_image.mpr ⟨⟨v, false⟩, h2, rfl⟩
        · rw [List.getElem_map, List.getElem_map, hcl, hcl, hCeq]
          unfold sClauseToUrqClause
          rw [Finset.image_union,
            show Finset.image sLitToUrqLit ((π₀.steps[i]'(Nat.lt_trans hi hk0)).clause.erase ⟨v, true⟩) =
              (sClauseToUrqClause _).erase ⟨v, 1⟩ from sClauseToUrqClause_erase _ ⟨v, true⟩,
            show Finset.image sLitToUrqLit ((π₀.steps[j]'(Nat.lt_trans hj hk0)).clause.erase ⟨v, false⟩) =
              (sClauseToUrqClause _).erase ⟨v, 0⟩ from sClauseToUrqClause_erase _ ⟨v, false⟩]
          rfl
  have href' : (steps'.getLast hne').clause = ∅ := by
    rw [List.getLast_map hne', hcl, π₀.refutes]; simp [sClauseToUrqClause]
  refine ⟨⟨⟨steps', hne', hval'⟩, href'⟩, ?_⟩
  change steps'.length ≤ π.size
  simpa [steps', WResProof.size] using hsz₀

/-- Helper numeric bound: for every `k >= 36`, `33 * 14745600 * (k + 1) <= 2 ^ k`. -/
private theorem linear_le_two_pow_of_ge_36 :
    ∀ k : ℕ, 36 ≤ k → 33 * 14745600 * (k + 1) ≤ 2 ^ k := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [Nat.pow_succ]; have : 33 * 14745600 * (k + 1 + 1) ≤ 2 * (33 * 14745600 * (k + 1)) := by omega
                    omega

/-- Helper: for `m >= 530841600` (`N = 8*m`), absorb `4*(N + 1)` into `2^(2m / 14745600)`. -/
private theorem urq_exp_absorb_denom (m N s : ℕ) (hm : 530841600 ≤ m) (hN : N = 8 * m)
    (hmain : (2 : ℝ) ^ ((2 * m : ℝ) / 14745600) ≤ (4 * ((N + 1 : ℕ) : ℝ)) * (s : ℝ)) :
    (2 : ℝ) ^ ((N : ℝ) / 117964800) ≤ (s : ℝ) := by
  set k : ℕ := m / 14745600; have hk36 : 36 ≤ k := by omega
  have hden_nat : 4 * (N + 1) ≤ 2 ^ k := by
    have h1 : 4 * (N + 1) ≤ 33 * m := by omega
    have h2 : m ≤ 14745600 * (k + 1) := by
      have := Nat.div_add_mod m 14745600; have := Nat.mod_lt m (by omega : 0 < 14745600); omega
    exact (h1.trans (by nlinarith)).trans (linear_le_two_pow_of_ge_36 k hk36)
  have hden_real : (4 * ((N + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((m : ℝ) / 14745600) := by
    have hnat_r : (4 * ((N + 1 : ℕ) : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hden_nat
    have hk_le : (k : ℝ) ≤ (m : ℝ) / 14745600 := by
      have : (k : ℝ) * 14745600 ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m 14745600
      linarith
    have hpow_le : ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 14745600) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
    exact hnat_r.trans hpow_le
  have hexp_eq : (N : ℝ) / 117964800 = (m : ℝ) / 14745600 := by
    have hNr : (N : ℝ) = 8 * (m : ℝ) := by exact_mod_cast hN
    rw [hNr]; ring
  rw [hexp_eq]
  have hpos_den : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 14745600) := Real.rpow_pos_of_pos (by norm_num) _
  have hadd : (2 : ℝ) ^ ((2 * m : ℝ) / 14745600) = (2 : ℝ) ^ ((m : ℝ) / 14745600) * (2 : ℝ) ^ ((m : ℝ) / 14745600) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  exact le_of_mul_le_mul_left
    (by rw [← hadd]; exact hmain.trans (mul_le_mul_of_nonneg_right hden_real (Nat.cast_nonneg _))) hpos_den

/-- **IOO21 Corollary 18 (Exponential Shift-Resolution Lower Bound via Urquhart 1987):**
combining Theorem 16, the weakening-elimination bridge, and
`PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_infinite_hard_cnf_family`:
1. For every `m >= 7372800` (`N = 8 * m` variables), there exists an unsatisfiable width-`<= 8`,
   linear-size (`<= 256 * m` clauses) CNF `phi` over `Fin N` such that every `ShiftResProof` `pi`
   of `phiShiftCNF N phi` satisfies
   `(2 : Real) ^ ((2 * m : Real) / 14745600) <= (4 * (N + 1 : Real)) * (pi.size : Real)`.
2. For every `m >= 530841600` (`N = 8 * m`), the `4 * (N + 1)` denominator is absorbed into the
   exponent, yielding the pure exponential bound
   `(2 : Real) ^ ((N : Real) / 117964800) <= (pi.size : Real)`. -/
theorem ioo21_corollary18_urquhart87_shift_res_exp_lb (m : ℕ) (hm : 7372800 ≤ m) :
    ∃ (G : PNP.Urquhart87ExpanderTseitinCore.UrqGraph)
      (σ : PNP.Urquhart87ExpanderTseitinCore.VertexCharge G.numV),
      G.numV = 2 * m ∧
      G.numE = 8 * m ∧
      (∀ C ∈ PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ, C.width ≤ 8) ∧
      (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ).card ≤ 256 * m ∧
      (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ).Unsat ∧
      ∀ π : ShiftResProof (phiShiftCNF G.numE
          (urqCNFToFinset (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ))),
        (2 : ℝ) ^ ((2 * m : ℝ) / 14745600) ≤ (4 * ((G.numE + 1 : ℕ) : ℝ)) * (π.size : ℝ) ∧
        (530841600 ≤ m → (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ)) := by
  obtain ⟨G, σ, hV, hE, _, hwid, hcard, hunsat, hres⟩ :=
    PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_infinite_hard_cnf_family m hm
  refine ⟨G, σ, hV, hE, hwid, by omega, hunsat, fun π => ?_⟩
  obtain ⟨π_w, _, hsz_w⟩ := ioo21_theorem16_shift_res_lb G.numE _ π
  obtain ⟨π_u, hsz_u⟩ := wResProof_to_urquhart_resProof π_w
  have hlb := (hres π_u).2
  have hle_nat : π_u.size ≤ 4 * (G.numE + 1) * π.size := hsz_u.trans hsz_w
  have hle_real : (π_u.size : ℝ) ≤ (4 * ((G.numE + 1 : ℕ) : ℝ)) * (π.size : ℝ) := by
    have h : ((π_u.size : ℕ) : ℝ) ≤ ((4 * (G.numE + 1) * π.size : ℕ) : ℝ) := by exact_mod_cast hle_nat
    simpa [Nat.cast_mul, Nat.cast_add, mul_assoc] using h
  have hmain : (2 : ℝ) ^ ((2 * m : ℝ) / 14745600) ≤ (4 * ((G.numE + 1 : ℕ) : ℝ)) * (π.size : ℝ) := by
    have hVr : (G.numV : ℝ) = (2 * m : ℝ) := by exact_mod_cast hV
    rw [hVr] at hlb; exact hlb.trans hle_real
  exact ⟨hmain, fun hm_big => urq_exp_absorb_denom m G.numE π.size hm_big hE hmain⟩

/-! ## Section 5: General Refutational Calculus `Pi` and Theorem 24 (`Sec 5.1`, `0` Cor 25/26) -/

/-- A single step in a `Pi`-refutation over variable type `alpha`: either an axiom clause (translated
via `encodeClause`), a constant-true line (allowed prior to elimination), or an inference rule
applied to a list of earlier step indices. -/
inductive PiStep (Line : Type) where
  -- Introduce a proof line representing an input axiom clause.
  | axiom_ (L : Line) : PiStep Line
  -- Derive `L` from earlier step indices `prems` by an admissible inference rule of `Pi`.
  | infer (prems : List ℕ) (L : Line) : PiStep Line

/-- Extract the proof line derived by a `PiStep`. -/
def PiStep.line {Line : Type} : PiStep Line → Line
  | .axiom_ L => L
  | .infer _ L => L

/-- A single step in a `Shift-Pi` refutation over `Int`-indexed variables, adding the shifting rule. -/
inductive ShiftPiStep (Line : Type) where
  | axiom_ (L : Line) : ShiftPiStep Line
  | infer (prems : List ℕ) (L : Line) : ShiftPiStep Line
  | shift (i : ℕ) (d : ℤ) (L : Line) : ShiftPiStep Line

/-- Extract the proof line derived by a `ShiftPiStep`. -/
def ShiftPiStep.line {Line : Type} : ShiftPiStep Line → Line
  | .axiom_ L => L
  | .infer _ L => L
  | .shift _ _ L => L

/-- **General Refutational Calculus `Pi` (IOO21 Section 5 & Theorem 24):**
polymorphic proof-line family `Line : Type -> Type` equipped with clause translation `encodeClause`,
constant-false contradiction `bot`, sound semantics `eval`, functorial variable/constant
substitution `subst` preserving inference rules (`rule_subst`), and constant-true axiom elimination
with additive overhead `elimOverhead n`. -/
structure RefutCalculus where
  -- Proof lines over variable index type `alpha`.
  Line : Type → Type
  -- Translate a CNF clause into a proof line of `Pi`.
  encodeClause : {α : Type} → [DecidableEq α] → SClause α → Line α
  -- Constant-false contradiction line.
  bot : {α : Type} → Line α
  -- Semantics of a proof line under a Boolean assignment.
  eval : {α : Type} → (α → Bool) → Line α → Prop
  -- `encodeClause` is semantically faithful to `SClause.eval`.
  eval_encodeClause : ∀ {α : Type} [DecidableEq α] (a : α → Bool) (C : SClause α),
    eval a (encodeClause C) ↔ C.eval a
  -- `bot` is never satisfied.
  eval_bot : ∀ {α : Type} (a : α → Bool), ¬ eval a (bot (α := α))
  -- Admissible inference rules of `Pi`: `Rule prems concl`.
  Rule : {α : Type} → [DecidableEq α] → List (Line α) → Line α → Prop
  -- Every inference rule of `Pi` is sound.
  rule_sound : ∀ {α : Type} [DecidableEq α] {prems : List (Line α)} {concl : Line α},
    Rule prems concl → ∀ a : α → Bool, (∀ P ∈ prems, eval a P) → eval a concl
  -- Simultaneous substitution of variables by variables or constants.
  subst : {α β : Type} → [DecidableEq α] → [DecidableEq β] → Subst α β → Line α → Line β
  -- Substitution preserves `bot`.
  subst_bot : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (τ : Subst α β),
    subst τ (bot (α := α)) = bot (α := β)
  -- Substitution is functorial under `Subst.comp`.
  subst_comp : ∀ {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : Subst β γ) (f : Subst α β) (L : Line α),
    subst g (subst f L) = subst (Subst.comp g f) L
  -- Substitution acts on encoded clauses consistently with `substClause`:
  -- surviving clauses map to `encodeClause D`, while satisfied clauses map to constant-true lines.
  subst_encodeClause_some : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
    (τ : Subst α β) (C : SClause α) (D : SClause β),
    substClause τ C = some D → subst τ (encodeClause C) = encodeClause D
  subst_encodeClause_none : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
    (τ : Subst α β) (C : SClause α),
    substClause τ C = none → ∀ a : β → Bool, eval a (subst τ (encodeClause C))
  -- **Theorem 24 Property 1:** inference rules are closed under variable/constant substitutions.
  rule_subst : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (τ : Subst α β)
    {prems : List (Line α)} {concl : Line α},
    Rule prems concl → Rule (prems.map (subst τ)) (subst τ concl)

/-- Validity of step `k` in a `Pi`-refutation using axiom lines from `Ax : Set (K.Line alpha)`. -/
def PiStepValid (K : RefutCalculus) {α : Type} [DecidableEq α] (Ax : Set (K.Line α))
    (steps : List (PiStep (K.Line α))) (k : ℕ) (hk : k < steps.length) : Prop :=
  match steps[k] with
  | .axiom_ L => L ∈ Ax
  | .infer prems L =>
      ∃ hlt : ∀ i ∈ prems, i < k,
        K.Rule (prems.attach.map fun ⟨i, hi⟩ => (steps[i]'(Nat.lt_trans (hlt i hi) hk)).line) L

/-- A complete `Pi`-refutation of axiom line set `Ax`. -/
structure PiLineProof (K : RefutCalculus) {α : Type} [DecidableEq α] (Ax : Set (K.Line α)) where
  steps : List (PiStep (K.Line α))
  nonempty : steps ≠ []
  valid : ∀ k (hk : k < steps.length), PiStepValid K Ax steps k hk
  refutes : (steps.getLast nonempty).line = K.bot

/-- Length of a `PiLineProof`. -/
def PiLineProof.size {K : RefutCalculus} {α : Type} [DecidableEq α] {Ax : Set (K.Line α)}
    (π : PiLineProof K Ax) : ℕ :=
  π.steps.length

/-- A `Pi`-refutation of a CNF formula `F : Set (SClause alpha)`. -/
abbrev PiProof (K : RefutCalculus) {α : Type} [DecidableEq α] (F : Set (SClause α)) :=
  PiLineProof K { L | ∃ C ∈ F, L = K.encodeClause C }

/-- Soundness of every `PiLineProof`: if `Ax` is satisfiable, no `PiLineProof K Ax` exists. -/
theorem piLineProof_sound (K : RefutCalculus) {α : Type} [DecidableEq α] {Ax : Set (K.Line α)}
    (π : PiLineProof K Ax) : ∀ a : α → Bool, ¬ (∀ L ∈ Ax, K.eval a L) := by
  intro a hsat
  have hstep : ∀ k (hk : k < π.steps.length), K.eval a (π.steps[k]'hk).line := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hv := π.valid k hk
        unfold PiStepValid at hv
        cases hsk : π.steps[k]'hk with
        | axiom_ L => rw [hsk] at hv; exact hsat L hv
        | infer prems L =>
            rw [hsk] at hv; obtain ⟨hlt, hrule⟩ := hv
            apply K.rule_sound hrule a
            intro P hP; obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hP
            exact ih i (hlt i hi) (Nat.lt_trans (hlt i hi) hk)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := hstep (π.steps.length - 1) (Nat.sub_lt hpos (by omega))
  rw [← List.getLast_eq_getElem π.nonempty, π.refutes] at hlast
  exact K.eval_bot a hlast

/-- Validity of step `k` in a `Shift-Pi` refutation of `F : Set (SClause Int)`. -/
def ShiftPiStepValid (K : RefutCalculus) (F : Set (SClause ℤ))
    (steps : List (ShiftPiStep (K.Line ℤ))) (k : ℕ) (hk : k < steps.length) : Prop :=
  match steps[k] with
  | .axiom_ L => ∃ C ∈ F, L = K.encodeClause C
  | .infer prems L =>
      ∃ hlt : ∀ i ∈ prems, i < k,
        K.Rule (prems.attach.map fun ⟨i, hi⟩ => (steps[i]'(Nat.lt_trans (hlt i hi) hk)).line) L
  | .shift i d L =>
      ∃ hi : i < k,
        L = K.subst (fun v : ℤ => (Sum.inl (v + d) : Sum ℤ Bool))
          (steps[i]'(Nat.lt_trans hi hk)).line

/-- A complete `Shift-Pi` refutation of `F : Set (SClause Int)`. -/
structure ShiftPiProof (K : RefutCalculus) (F : Set (SClause ℤ)) where
  steps : List (ShiftPiStep (K.Line ℤ))
  nonempty : steps ≠ []
  valid : ∀ k (hk : k < steps.length), ShiftPiStepValid K F steps k hk
  refutes : (steps.getLast nonempty).line = K.bot

/-- Length of a `ShiftPiProof`. -/
def ShiftPiProof.size {K : RefutCalculus} {F : Set (SClause ℤ)} (π : ShiftPiProof K F) : ℕ :=
  π.steps.length

/-- **Theorem 24 Property 2 (Constant-True Axiom Elimination):**
any `PiLineProof` over `Fin n` using `F` together with constant-true lines `T` can be transformed
into a `PiProof` using only `F` at additive length cost at most `overhead n`. -/
def HasConstTrueElim (K : RefutCalculus) (overhead : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : Set (SClause (Fin n))) (Ax : Set (K.Line (Fin n))),
    (∀ L ∈ Ax, (∃ C ∈ F, L = K.encodeClause C) ∨ (∀ a : Fin n → Bool, K.eval a L)) →
    ∀ π : PiLineProof K Ax,
      ∃ π' : PiProof K F, π'.size ≤ π.size + overhead n

/-- **IOO21 Theorem 24 (General `Shift-Pi` Lower Bound Translation, Section 5.1):**
for ANY refutational calculus `K` satisfying Property 1 (`RefutCalculus.rule_subst`) and Property 2
(`HasConstTrueElim K overhead`), every `ShiftPiProof K (phiShiftCNF n phi)` of length `s` yields
a classical `PiProof K (phi)` of length at most `4 * (n + 1) * s + overhead n`.
(Consequently, `S_K(phi) <= 4 * (n + 1) * S_{Shift-K}(Shifts(W_n /\ H_n(phi))) + overhead n`.) -/
theorem ioo21_theorem24_general_shift_pi_lb (K : RefutCalculus) (overhead : ℕ → ℕ)
    (helim : HasConstTrueElim K overhead) (n : ℕ) (φ : Finset (SClause (Fin n)))
    (π : ShiftPiProof K (phiShiftCNF n φ)) :
    ∃ π' : PiProof K (↑φ : Set (SClause (Fin n))),
      π'.size ≤ 4 * (n + 1) * π.size + overhead n := by
  let m := blockMod n
  have hm : 0 < m := blockMod_pos n
  let σ (r : Fin m) : Subst ℤ (Fin n) :=
    Subst.comp (tauSubst n) (fun i => Sum.inl (cycAdd m hm (modM m hm i) r))
  have hσ_shift : ∀ (r : Fin m) (d : ℤ),
      Subst.comp (σ r) (fun v : ℤ => (Sum.inl (v + d) : Sum ℤ Bool)) =
        σ (cycAdd m hm (modM m hm d) r) := by
    intro r d; funext v; simp only [σ, Subst.comp, modM_add m hm v d, cycAdd_assoc m hm]
  let Ax : Set (K.Line (Fin n)) :=
    { L | (∃ C ∈ φ, L = K.encodeClause C) ∨ (∀ a : Fin n → Bool, K.eval a L) }
  have hσ_ax : ∀ (r : Fin m) {C : SClause ℤ}, C ∈ phiShiftCNF n φ →
      K.subst (σ r) (K.encodeClause C) ∈ Ax := by
    intro r C hC
    have hσ_eq : σ r = Subst.comp (tauMod n) (fun v : ℤ => (Sum.inl (v + (r.val : ℤ)) : Sum ℤ Bool)) := by
      funext v; simp only [σ, tauMod, Subst.comp]; congr 1
      rw [modM_add m hm v (r.val : ℤ)]; congr 1; apply Fin.ext
      have hval := modM_val_int m hm (r.val : ℤ)
      have hlt : (r.val : ℤ) < (m : ℤ) := by exact_mod_cast r.isLt
      rw [Int.emod_eq_of_lt (by omega) hlt] at hval; omega
    have hcomp : substClause (σ r) C = substClause (tauMod n) (shiftClause (r.val : ℤ) C) := by
      rw [hσ_eq, ← substExtClause_comp, substClause_inl]; rfl
    obtain ⟨B, hB, d, rfl⟩ := hC
    rw [shiftClause_shiftClause] at hcomp
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hB) with hW | hH
    · right; rw [substClause_tauMod_wn_none n hW (d + (r.val : ℤ))] at hcomp
      exact K.subst_encodeClause_none (σ r) _ hcomp
    · obtain ⟨A, hAφ, rfl⟩ := Finset.mem_image.mp hH
      by_cases hdm : (d + (r.val : ℤ)) % (blockMod n : ℤ) = 0
      · left; rw [(substClause_tauMod_hn_cases n A (d + (r.val : ℤ))).2 hdm] at hcomp
        exact ⟨A, hAφ, K.subst_encodeClause_some (σ r) _ A hcomp⟩
      · right; rw [(substClause_tauMod_hn_cases n A (d + (r.val : ℤ))).1 hdm] at hcomp
        exact K.subst_encodeClause_none (σ r) _ hcomp
  have hbuild : ∀ t (ht : t ≤ π.steps.length),
      ∃ out : List (PiStep (K.Line (Fin n))),
        out.length ≤ t * m ∧
        (∀ p (hp : p < out.length), PiStepValid K Ax out p hp) ∧
        (∀ k (hk : k < t) (r : Fin m),
          ∃ (idx : ℕ) (hidx : idx < out.length),
            (out[idx]'hidx).line = K.subst (σ r) (π.steps[k]'(Nat.lt_of_lt_of_le hk ht)).line) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨[], by simp,
        fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ t ih =>
        intro ht
        obtain ⟨out₀, hlen₀, hval₀, hinv₀⟩ := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < π.steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
        have hstep_append : ∀ {xs : List (PiStep (K.Line (Fin n)))} {s : PiStep (K.Line (Fin n))}
            {p : ℕ} (hp : p < xs.length),
            PiStepValid K Ax xs p hp →
            PiStepValid K Ax (xs ++ [s]) p (Nat.lt_trans hp (by simp)) := by
          intro xs s p hp hv; unfold PiStepValid at hv ⊢; rw [List.getElem_append_left hp]
          cases hsp : xs[p]'hp with
          | axiom_ L => rw [hsp] at hv; exact hv
          | infer prems L =>
              rw [hsp] at hv; obtain ⟨hlt, hrule⟩ := hv; refine ⟨hlt, ?_⟩
              have hmap : prems.attach.map
                  (fun x => ((xs ++ [s])[x.1]'(Nat.lt_trans (hlt x.1 x.2) (Nat.lt_trans hp (by simp)))).line) =
                  prems.attach.map (fun x => (xs[x.1]'(Nat.lt_trans (hlt x.1 x.2) hp)).line) :=
                List.map_congr_left fun ⟨i, hi⟩ _ => by simp [List.getElem_append_left (Nat.lt_trans (hlt i hi) hp)]
              rwa [hmap]
        have hinner : ∀ u (hu : u ≤ m),
            ∃ out : List (PiStep (K.Line (Fin n))),
              out.length ≤ out₀.length + u ∧
              (∀ p (hp : p < out.length), PiStepValid K Ax out p hp) ∧
              (∀ k (hk : k < t) (r : Fin m),
                ∃ (idx : ℕ) (hidx : idx < out.length),
                  (out[idx]'hidx).line = K.subst (σ r) (π.steps[k]'(Nat.lt_trans hk ht_lt)).line) ∧
              (∀ r : Fin m, r.val < u →
                ∃ (idx : ℕ) (hidx : idx < out.length),
                  (out[idx]'hidx).line = K.subst (σ r) (π.steps[t]'ht_lt).line) := by
          intro u
          induction u with
          | zero => intro _; exact ⟨out₀, by omega, hval₀, hinv₀, fun _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
          | succ u ihu =>
              intro hu
              obtain ⟨out, hlen, hval, hinv_old, hinv_cur⟩ := ihu (Nat.le_of_succ_le hu)
              let r₀ : Fin m := ⟨u, Nat.lt_of_lt_of_le (Nat.lt_succ_self u) hu⟩
              have hpush : ∀ (s : PiStep (K.Line (Fin n))),
                  PiStepValid K Ax (out ++ [s]) out.length (by simp) →
                  s.line = K.subst (σ r₀) (π.steps[t]'ht_lt).line →
                  ∃ out' : List (PiStep (K.Line (Fin n))),
                    out'.length ≤ out₀.length + (u + 1) ∧
                    (∀ p (hp : p < out'.length), PiStepValid K Ax out' p hp) ∧
                    (∀ k (hk : k < t) (r : Fin m), ∃ (idx : ℕ) (hidx : idx < out'.length),
                      (out'[idx]'hidx).line = K.subst (σ r) (π.steps[k]'(Nat.lt_trans hk ht_lt)).line) ∧
                    (∀ r : Fin m, r.val < u + 1 → ∃ (idx : ℕ) (hidx : idx < out'.length),
                      (out'[idx]'hidx).line = K.subst (σ r) (π.steps[t]'ht_lt).line) := by
                intro s hvs hsline
                let out' := out ++ [s]
                refine ⟨out', by simp [out']; omega, ?_, ?_, ?_⟩
                · intro p hp
                  by_cases hp0 : p < out.length
                  · exact hstep_append hp0 (hval p hp0)
                  · have hpeq : p = out.length := by simp [out'] at hp; omega
                    subst hpeq; exact hvs
                · intro k hk r; obtain ⟨idx, hidx, hcl⟩ := hinv_old k hk r
                  exact ⟨idx, Nat.lt_trans hidx (by simp [out']),
                    by simpa [out', List.getElem_append_left hidx] using hcl⟩
                · intro r hr
                  by_cases hru : r.val < u
                  · obtain ⟨idx, hidx, hcl⟩ := hinv_cur r hru
                    exact ⟨idx, Nat.lt_trans hidx (by simp [out']),
                      by simpa [out', List.getElem_append_left hidx] using hcl⟩
                  · have hreq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
                    subst hreq
                    exact ⟨out.length, by simp [out'], by simp [out', hsline]⟩
              have hv := π.valid t ht_lt
              unfold ShiftPiStepValid at hv
              obtain ⟨st, hst⟩ : ∃ st, π.steps[t]'ht_lt = st := ⟨_, rfl⟩
              rw [hst] at hv
              cases st with
              | axiom_ L =>
                  obtain ⟨C, hCF, rfl⟩ := hv
                  refine hpush (.axiom_ (K.subst (σ r₀) (K.encodeClause C))) ?_ ?_
                  · unfold PiStepValid; simp [hσ_ax r₀ hCF]
                  · simp [PiStep.line, hst, ShiftPiStep.line]
              | shift i d L =>
                  obtain ⟨hi, hLeq⟩ := hv
                  obtain ⟨idx, hidx, hcl⟩ := hinv_old i hi (cycAdd m hm (modM m hm d) r₀)
                  refine ⟨out, by omega, hval, hinv_old, fun r hr => ?_⟩
                  by_cases hru : r.val < u
                  · exact hinv_cur r hru
                  · have hreq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
                    subst hreq; refine ⟨idx, hidx, ?_⟩
                    rw [hcl, hst]; simp only [ShiftPiStep.line, hLeq, K.subst_comp, hσ_shift]
              | infer prems L =>
                  obtain ⟨hlt, hrule⟩ := hv
                  let prems' : List ℕ := prems.attach.map fun ⟨i, hi⟩ =>
                    Classical.choose (hinv_old i (hlt i hi) r₀)
                  refine hpush (.infer prems' (K.subst (σ r₀) L)) ?_ ?_
                  · unfold PiStepValid
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                    have hlt' : ∀ j ∈ prems', j < out.length := by
                      intro j hj; obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hj
                      exact (Classical.choose_spec (hinv_old i (hlt i hi) r₀)).1
                    refine ⟨hlt', ?_⟩
                    have hmap_eq :
                        prems'.attach.map (fun x => ((out ++ [PiStep.infer prems' (K.subst (σ r₀) L)])[x.1]'
                          (Nat.lt_trans (hlt' x.1 x.2) (by simp))).line) =
                        (prems.attach.map fun x => (π.steps[x.1]'(Nat.lt_trans (hlt x.1 x.2) ht_lt)).line).map
                          (K.subst (σ r₀)) := by
                      apply List.ext_getElem
                      · simp [prems']
                      · intro q hq1 hq2
                        have hqp : q < prems.length := by simpa [prems'] using hq1
                        simp only [List.getElem_map, List.getElem_attach]; dsimp only [prems']
                        simp only [List.getElem_map, List.getElem_attach]
                        have hmem_q : prems[q]'hqp ∈ prems := List.getElem_mem hqp
                        obtain ⟨hidx_q, hcl_q⟩ := Classical.choose_spec (hinv_old (prems[q]'hqp) (hlt _ hmem_q) r₀)
                        rw [List.getElem_append_left hidx_q, hcl_q]
                    rw [hmap_eq]; exact K.rule_subst (σ r₀) hrule
                  · simp [PiStep.line, hst, ShiftPiStep.line]
        obtain ⟨out, hlen, hval, hinv_old, hinv_cur⟩ := hinner m (le_refl m)
        refine ⟨out, ?_, hval, fun k hk r => ?_⟩
        · have : (t + 1) * m = t * m + m := by ring
          omega
        · by_cases hkt : k < t
          · exact hinv_old k hkt r
          · have hkeq : k = t := by omega
            subst hkeq; exact hinv_cur r r.isLt
  obtain ⟨out, hlen, hval, hinv⟩ := hbuild π.steps.length (le_refl _)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  obtain ⟨idx, hidx, hcl⟩ := hinv (π.steps.length - 1) (Nat.sub_lt hpos (by omega)) ⟨0, hm⟩
  have hlast_bot : (π.steps[π.steps.length - 1]'(Nat.sub_lt hpos (by omega))).line = K.bot := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.refutes
  rw [hlast_bot, K.subst_bot] at hcl
  let out' := out.take (idx + 1)
  have hout'_len : out'.length = idx + 1 := List.length_take_of_le (by omega)
  have hout'_ne : out' ≠ [] := by intro h; simp [h] at hout'_len
  have hout'_val : ∀ k (hk : k < out'.length), PiStepValid K Ax out' k hk := by
    intro k hk
    have hk_s : k < out.length := by simp only [out', List.length_take] at hk; omega
    have hv := hval k hk_s; unfold PiStepValid at hv ⊢; rw [List.getElem_take]
    cases hsk : out[k]'hk_s with
    | axiom_ L => rw [hsk] at hv; exact hv
    | infer prems L =>
        rw [hsk] at hv; obtain ⟨hlt, hrule⟩ := hv; refine ⟨hlt, ?_⟩
        have hmap : prems.attach.map (fun x => (out'[x.1]'(Nat.lt_trans (hlt x.1 x.2) hk)).line) =
            prems.attach.map (fun x => (out[x.1]'(Nat.lt_trans (hlt x.1 x.2) hk_s)).line) :=
          List.map_congr_left fun ⟨i, hi⟩ _ => by simp [out', List.getElem_take]
        rwa [hmap]
  have hout'_ref : (out'.getLast hout'_ne).line = K.bot := by
    rw [List.getLast_eq_getElem hout'_ne]
    have hidx' : out'.length - 1 = idx := by omega
    simp only [out', List.getElem_take]; convert hcl
  let π_ax : PiLineProof K Ax := ⟨out', hout'_ne, hout'_val, hout'_ref⟩
  obtain ⟨π_fin, hsz_fin⟩ := helim n (↑φ) Ax (fun _ h => h) π_ax
  refine ⟨π_fin, ?_⟩
  have hle_m : π_ax.size ≤ 4 * (n + 1) * π.size := by
    change out'.length ≤ blockMod n * π.steps.length
    have hmul : π.steps.length * m = m * π.steps.length := mul_comm _ _
    dsimp only [m] at hmul hlen; omega
  omega

/-- **IOO21 Section 5.1 General-Calculus Hardness of `Psi_n`:**
for EVERY sound refutational calculus `K`, every `PiProof K (psiShiftCNF n hn)` requires
`2 ^ (n - 2) < 3 * pi.size` (`Omega(2^n)`). -/
theorem ioo21_lemma22_general_calculus_lb (K : RefutCalculus) (n : ℕ) (hn : 1 ≤ n)
    (π : PiProof K (psiShiftCNF n hn)) :
    2 ^ (n - 2) < 3 * π.size := by
  let usedLines : List (K.Line ℤ) :=
    π.steps.filterMap fun | .axiom_ L => some L | _ => none
  have hpick : ∀ L ∈ usedLines, ∃ C ∈ psiShiftCNF n hn, L = K.encodeClause C := by
    intro L hL
    obtain ⟨s, hs, hopt⟩ := List.mem_filterMap.mp hL
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have hv := π.valid k hk; unfold PiStepValid at hv
    cases hsk : π.steps[k]'hk with
    | axiom_ L₀ => rw [hsk] at hv hopt; exact Option.some.inj hopt ▸ hv
    | infer _ _ => rw [hsk] at hopt; cases hopt
  let usedClauses : Finset (SClause ℤ) :=
    (usedLines.attach.map fun ⟨L, hL⟩ => Classical.choose (hpick L hL)).toFinset
  have hcard_le : usedClauses.card ≤ π.size := by
    calc usedClauses.card ≤ (usedLines.attach.map _).length := List.toFinset_card_le _
      _ = usedLines.length := by simp
      _ ≤ π.steps.length := List.length_filterMap_le _ _
  have hsub : ∀ C ∈ usedClauses, C ∈ psiShiftCNF n hn := by
    intro C hC
    obtain ⟨⟨L, hL⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
    exact (Classical.choose_spec (hpick L hL)).1
  by_contra hle; push Not at hle
  obtain ⟨a, hsat⟩ := ioo21_lemma22_small_subset_sat n hn usedClauses hsub (by omega)
  let Ax_used : Set (K.Line ℤ) := { L | ∃ C ∈ usedClauses, L = K.encodeClause C }
  have hval_used : ∀ k (hk : k < π.steps.length), PiStepValid K Ax_used π.steps k hk := by
    intro k hk; have hv := π.valid k hk; unfold PiStepValid at hv ⊢
    cases hsk : π.steps[k]'hk with
    | axiom_ L =>
        have hL_in : L ∈ usedLines := List.mem_filterMap.mpr ⟨.axiom_ L, hsk ▸ List.getElem_mem hk, rfl⟩
        refine ⟨Classical.choose (hpick L hL_in), ?_, (Classical.choose_spec (hpick L hL_in)).2⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨L, hL_in⟩, List.mem_attach _ _, rfl⟩)
    | infer prems L => rw [hsk] at hv; exact hv
  apply piLineProof_sound K ⟨π.steps, π.nonempty, hval_used, π.refutes⟩ a
  rintro L ⟨C, hC, rfl⟩; exact (K.eval_encodeClause a C).mpr (hsat C hC)

/-- **Non-Vacuity Instantiation (`resRefutCalculus`):** Resolution with weakening on extended
clauses `ExtClause alpha` (`none` = constant true, `some C` = clause `C`) is a `RefutCalculus`
satisfying both Theorem 24 hypotheses with `elimOverhead = 0`. -/
def resRefutCalculus : RefutCalculus where
  Line := ExtClause
  encodeClause := fun C => some C
  bot := some ∅
  eval := fun a E => match E with | none => True | some C => C.eval a
  eval_encodeClause := fun _ _ => Iff.rfl
  eval_bot := fun a h => SClause.eval_empty a h
  Rule := fun prems concl =>
    match concl with
    | none => True
    | some D =>
        (∃ C, some C ∈ prems ∧ C ⊆ D) ∨
        (∃ (C₁ C₂ : SClause _) (v : _),
          some C₁ ∈ prems ∧ some C₂ ∈ prems ∧
          (⟨v, true⟩ : SLit _) ∈ C₁ ∧ (⟨v, false⟩ : SLit _) ∈ C₂ ∧
          (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩) ⊆ D)
  rule_sound := by
    intro α _ prems concl hrule a hsat
    cases concl with
    | none => trivial
    | some D =>
        rcases hrule with ⟨C, hC, hsub⟩ | ⟨C₁, C₂, v, h1, h2, _, _, hsub⟩
        · exact SClause.eval_mono hsub (hsat (some C) hC)
        · exact SClause.eval_mono hsub (sclause_resolve_sound (hsat (some C₁) h1) (hsat (some C₂) h2))
  subst := fun τ E => substExtClause τ E
  subst_bot := fun τ => by simp [substExtClause, substClause]
  subst_comp := fun g f E => by
    cases E with
    | none => rfl
    | some C => exact substExtClause_comp g f C
  subst_encodeClause_some := fun τ C D h => h
  subst_encodeClause_none := fun τ C h a => by
    change (match substClause τ C with | none => True | some D => D.eval a); rw [h]; trivial
  rule_subst := by
    intro α β _ _ τ prems concl hrule
    cases concl with
    | none => trivial
    | some D =>
        dsimp only [substExtClause]
        cases hD : substClause τ D with
        | none => trivial
        | some D' =>
            rcases hrule with ⟨C, hC, hsub⟩ | ⟨C₁, C₂, v, h1, h2, hv1, hv2, hsub⟩
            · left
              obtain ⟨C', hC', hsub'⟩ := substClause_mono τ hsub hD
              exact ⟨C', List.mem_map.mpr ⟨some C, hC, hC'⟩, hsub'⟩
            · obtain ⟨R', hR', hRsub⟩ := substClause_mono τ hsub hD
              rcases (ioo21_lemma17_subst_step τ).2 C₁ C₂ v hv1 hv2 R' hR' with
                ⟨D₁, hD₁, h1sub⟩ | ⟨D₂, hD₂, h2sub⟩ | ⟨D₁, D₂, w, hD₁, hD₂, hw1, hw2, hwsub⟩
              · left; exact ⟨D₁, List.mem_map.mpr ⟨some C₁, h1, hD₁⟩, h1sub.trans hRsub⟩
              · left; exact ⟨D₂, List.mem_map.mpr ⟨some C₂, h2, hD₂⟩, h2sub.trans hRsub⟩
              · right
                exact ⟨D₁, D₂, w, List.mem_map.mpr ⟨some C₁, h1, hD₁⟩,
                  List.mem_map.mpr ⟨some C₂, h2, hD₂⟩, hw1, hw2, hwsub.trans hRsub⟩

/-- Core shared subclause-extraction translation: converts any `PiLineProof resRefutCalculus Ax`
whose axioms come from `F` plus constant-true lines into a weakening-free `WResProof F` of at
most the same size (`<= pi.size`). -/
private theorem resPiLineProof_to_wResProof {n : ℕ} {F : Set (SClause (Fin n))}
    {Ax : Set (ExtClause (Fin n))}
    (hAx : ∀ L ∈ Ax, (∃ C ∈ F, L = some C) ∨ (∀ a : Fin n → Bool, resRefutCalculus.eval a L))
    (π : PiLineProof resRefutCalculus Ax) :
    ∃ π' : WResProof F, NoWeakening π'.steps ∧ π'.size ≤ π.size := by
  classical
  have hbuild : ∀ t (ht : t ≤ π.steps.length),
      ∃ out : List (WResStep (Fin n)),
        out.length ≤ t ∧ NoWeakening out ∧
        (∀ p (hp : p < out.length), WResStepValid F out p hp) ∧
        (∀ k (hk : k < t) (D : SClause (Fin n)),
          (π.steps[k]'(Nat.lt_of_lt_of_le hk ht)).line = some D → ¬ D.IsTaut →
          ∃ (idx : ℕ) (hidx : idx < out.length), (out[idx]'hidx).clause ⊆ D) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨[], le_refl 0, fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ t ih =>
        intro ht
        obtain ⟨out, hlen, hnw, hval, hinv⟩ := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < π.steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
        by_cases hct : ∃ D : SClause (Fin n), (π.steps[t]'ht_lt).line = some D ∧ ¬ D.IsTaut
        · obtain ⟨D, hCD, hnt⟩ := hct
          have keep_out :
              (∃ (idx : ℕ) (hidx : idx < out.length), (out[idx]'hidx).clause ⊆ D) →
              ∃ out' : List (WResStep (Fin n)), out'.length ≤ t + 1 ∧ NoWeakening out' ∧
                (∀ p (hp : p < out'.length), WResStepValid F out' p hp) ∧
                (∀ k (hk : k < t + 1) (D' : SClause (Fin n)),
                  (π.steps[k]'(Nat.lt_of_lt_of_le hk ht)).line = some D' → ¬ D'.IsTaut →
                  ∃ (idx : ℕ) (hidx : idx < out'.length), (out'[idx]'hidx).clause ⊆ D') := by
            rintro ⟨idx, hidx, hsub⟩
            refine ⟨out, by omega, hnw, hval, fun k hk D' hD' hnt' => ?_⟩
            by_cases hkt : k < t
            · exact hinv k hkt D' hD' hnt'
            · have hkeq : k = t := by omega
              subst hkeq; have hDD' : D = D' := Option.some.inj (hCD.symm.trans hD'); subst hDD'
              exact ⟨idx, hidx, hsub⟩
          have push_step : ∀ (s : WResStep (Fin n)), NoWeakening [s] →
              (∀ p (hp : p < (out ++ [s]).length), WResStepValid F (out ++ [s]) p hp) →
              s.clause ⊆ D →
              ∃ out' : List (WResStep (Fin n)), out'.length ≤ t + 1 ∧ NoWeakening out' ∧
                (∀ p (hp : p < out'.length), WResStepValid F out' p hp) ∧
                (∀ k (hk : k < t + 1) (D' : SClause (Fin n)),
                  (π.steps[k]'(Nat.lt_of_lt_of_le hk ht)).line = some D' → ¬ D'.IsTaut →
                  ∃ (idx : ℕ) (hidx : idx < out'.length), (out'[idx]'hidx).clause ⊆ D') := by
            intro s hsnw hsv hssub
            refine ⟨out ++ [s], by simp; omega,
              fun x hx => (List.mem_append.mp hx).elim (hnw x) (hsnw x), hsv, fun k hk D' hD' hnt' => ?_⟩
            by_cases hkt : k < t
            · obtain ⟨idx, hidx, hsub⟩ := hinv k hkt D' hD' hnt'
              exact ⟨idx, Nat.lt_trans hidx (by simp), by simpa [List.getElem_append_left hidx] using hsub⟩
            · have hkeq : k = t := by omega
              subst hkeq; have hDD' : D = D' := Option.some.inj (hCD.symm.trans hD'); subst hDD'
              exact ⟨out.length, by simp, by simpa using hssub⟩
          have hv := π.valid t ht_lt
          unfold PiStepValid at hv
          cases hst : π.steps[t]'ht_lt with
          | axiom_ L =>
              rw [hst] at hv
              have hLD : L = some D := by simpa [hst, PiStep.line] using hCD
              subst hLD
              rcases hAx (some D) hv with ⟨C, hCF, hEq⟩ | hall_sat
              · have hCD' : C = D := Option.some.inj hEq.symm; subst hCD'
                exact push_step (WResStep.axiom_ C)
                  (fun x hx => by rw [List.mem_singleton.mp hx]; trivial)
                  (wRes_append_axiom hval hCF) subset_rfl
              · exfalso
                let a : Fin n → Bool := fun v => if (⟨v, false⟩ : SLit (Fin n)) ∈ D then true else false
                obtain ⟨⟨v, p⟩, hm, hev⟩ := hall_sat a; dsimp only [SLit.eval, a] at hev
                cases p with
                | false => simp [hm] at hev
                | true =>
                    have hnf : (⟨v, false⟩ : SLit (Fin n)) ∉ D := fun hf => hnt ⟨v, hm, hf⟩
                    simp [hnf] at hev
          | infer prems L =>
              rw [hst] at hv
              have hLD : L = some D := by simpa [hst, PiStep.line] using hCD
              subst hLD
              obtain ⟨hlt, hrule⟩ := hv
              rcases hrule with ⟨C, hCmem, hCsub⟩ | ⟨C₁, C₂, v, h1m, h2m, hv1, hv2, hRsub⟩
              · obtain ⟨⟨i, hi⟩, _, hline⟩ := List.mem_map.mp hCmem
                obtain ⟨idx, hidx, hEsub⟩ := hinv i (hlt i hi) C hline (fun ⟨w, h1, h2⟩ => hnt ⟨w, hCsub h1, hCsub h2⟩)
                exact keep_out ⟨idx, hidx, hEsub.trans hCsub⟩
              · obtain ⟨⟨i, hi⟩, _, hline1⟩ := List.mem_map.mp h1m
                obtain ⟨⟨j, hj⟩, _, hline2⟩ := List.mem_map.mp h2m
                have hC₁_ins : C₁ ⊆ insert ⟨v, true⟩ D := fun l hl => by
                  by_cases hlv : l = ⟨v, true⟩
                  · exact hlv ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hRsub (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlv, hl⟩)))
                have hC₂_ins : C₂ ⊆ insert ⟨v, false⟩ D := fun l hl => by
                  by_cases hlv : l = ⟨v, false⟩
                  · exact hlv ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hRsub (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlv, hl⟩)))
                have htaut_opp : ∀ {A : SClause (Fin n)} {p : Bool},
                    A.IsTaut → A ⊆ insert ⟨v, p⟩ D → (⟨v, !p⟩ : SLit (Fin n)) ∈ D := by
                  rintro A p ⟨u, hu1, hu2⟩ hAsub
                  cases p
                  · rcases Finset.mem_insert.mp (hAsub hu2) with h2 | h2
                    · have huv : u = v := congrArg SLit.var h2; subst huv
                      exact (Finset.mem_insert.mp (hAsub hu1)).elim (by simp) id
                    · exact (Finset.mem_insert.mp (hAsub hu1)).elim (by simp) (fun h1 => False.elim (hnt ⟨u, h1, h2⟩))
                  · rcases Finset.mem_insert.mp (hAsub hu1) with h1 | h1
                    · have huv : u = v := congrArg SLit.var h1; subst huv
                      exact (Finset.mem_insert.mp (hAsub hu2)).elim (by simp) id
                    · exact (Finset.mem_insert.mp (hAsub hu2)).elim (by simp) (fun h2 => False.elim (hnt ⟨u, h1, h2⟩))
                by_cases h1t : C₁.IsTaut
                · have hvf : (⟨v, false⟩ : SLit (Fin n)) ∈ D := htaut_opp h1t hC₁_ins
                  have h2sub : C₂ ⊆ D := fun l hl => (Finset.mem_insert.mp (hC₂_ins hl)).elim (fun h => h ▸ hvf) id
                  obtain ⟨idx, hidx, hEsub⟩ :=
                    hinv j (hlt j hj) C₂ hline2 (fun ⟨u, h1, h2⟩ => hnt ⟨u, h2sub h1, h2sub h2⟩)
                  exact keep_out ⟨idx, hidx, hEsub.trans h2sub⟩
                · by_cases h2t : C₂.IsTaut
                  · have hvt : (⟨v, true⟩ : SLit (Fin n)) ∈ D := htaut_opp h2t hC₂_ins
                    have h1sub : C₁ ⊆ D := fun l hl => (Finset.mem_insert.mp (hC₁_ins hl)).elim (fun h => h ▸ hvt) id
                    obtain ⟨idx, hidx, hEsub⟩ := hinv i (hlt i hi) C₁ hline1 h1t
                    exact keep_out ⟨idx, hidx, hEsub.trans h1sub⟩
                  · obtain ⟨idx₁, hidx₁, hE₁⟩ := hinv i (hlt i hi) C₁ hline1 h1t
                    obtain ⟨idx₂, hidx₂, hE₂⟩ := hinv j (hlt j hj) C₂ hline2 h2t
                    let E₁ := (out[idx₁]'hidx₁).clause
                    let E₂ := (out[idx₂]'hidx₂).clause
                    by_cases hm₁ : (⟨v, true⟩ : SLit (Fin n)) ∈ E₁
                    · by_cases hm₂ : (⟨v, false⟩ : SLit (Fin n)) ∈ E₂
                      · let R := (E₁.erase ⟨v, true⟩) ∪ (E₂.erase ⟨v, false⟩)
                        have hRsub' : R ⊆ D := fun l hl => by
                          rcases Finset.mem_union.mp hl with ha | hb
                          · exact (Finset.mem_insert.mp (hC₁_ins (hE₁ (Finset.mem_of_mem_erase ha)))).elim
                              (fun h => absurd h (Finset.ne_of_mem_erase ha)) id
                          · exact (Finset.mem_insert.mp (hC₂_ins (hE₂ (Finset.mem_of_mem_erase hb)))).elim
                              (fun h => absurd h (Finset.ne_of_mem_erase hb)) id
                        exact push_step (WResStep.resolve idx₁ idx₂ v R)
                          (fun x hx => by rw [List.mem_singleton.mp hx]; trivial)
                          (wRes_append_resolve hval hidx₁ hidx₂ v R hm₁ hm₂ rfl) hRsub'
                      · exact keep_out ⟨idx₂, hidx₂, fun l hl =>
                          (Finset.mem_insert.mp (hC₂_ins (hE₂ hl))).elim (fun h => absurd (h ▸ hl) hm₂) id⟩
                    · exact keep_out ⟨idx₁, hidx₁, fun l hl =>
                        (Finset.mem_insert.mp (hC₁_ins (hE₁ hl))).elim (fun h => absurd (h ▸ hl) hm₁) id⟩
        · refine ⟨out, by omega, hnw, hval, fun k hk D' hD' hnt' => ?_⟩
          by_cases hkt : k < t
          · exact hinv k hkt D' hD' hnt'
          · have hkeq : k = t := by omega
            subst hkeq; exact False.elim (hct ⟨D', hD', hnt'⟩)
  obtain ⟨out, hlen, hnw, hval, hinv⟩ := hbuild π.steps.length (le_refl _)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_eq : (π.steps[π.steps.length - 1]'(Nat.sub_lt hpos (by omega))).line = some ∅ := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.refutes
  obtain ⟨idx, hidx, hEempty⟩ :=
    hinv (π.steps.length - 1) (Nat.sub_lt hpos (by omega)) ∅ hlast_eq SClause.not_isTaut_empty
  have hEeq : (out[idx]'hidx).clause = ∅ := Finset.subset_empty.mp hEempty
  let out' := out.take (idx + 1)
  have hout'_len : out'.length = idx + 1 := List.length_take_of_le (by omega)
  have hout'_ne : out' ≠ [] := by intro h; simp [h] at hout'_len
  have hout'_nw : NoWeakening out' := fun s hs => hnw s (List.mem_of_mem_take hs)
  have hout'_ref : (out'.getLast hout'_ne).clause = ∅ := by
    rw [List.getLast_eq_getElem hout'_ne]
    have hidx' : out'.length - 1 = idx := by omega
    simp only [out', List.getElem_take]; convert hEeq
  exact ⟨⟨⟨out', hout'_ne, fun k hk => wResStepValid_take hval (idx + 1) k hk⟩, hout'_ref⟩,
    hout'_nw, by change out'.length ≤ π.steps.length; omega⟩

/-- `resRefutCalculus` satisfies `HasConstTrueElim` with zero additive overhead (`overhead = 0`). -/
theorem resRefutCalculus_hasConstTrueElim :
    HasConstTrueElim resRefutCalculus (fun _ => 0) := by
  intro n F Ax hAx π
  obtain ⟨π_w, _, hsz_w⟩ := resPiLineProof_to_wResProof hAx π
  let mapPi : WResStep (Fin n) → PiStep (resRefutCalculus.Line (Fin n))
    | .axiom_ C => .axiom_ (some C)
    | .weaken i C => .infer [i] (some C)
    | .resolve i j _ C => .infer [i, j] (some C)
  have hcl : ∀ s, (mapPi s).line = some s.clause := fun s => by cases s <;> rfl
  let steps' := π_w.steps.map mapPi
  have hne' : steps' ≠ [] := by simp [steps', π_w.nonempty]
  have hval' : ∀ k (hk : k < steps'.length),
      PiStepValid resRefutCalculus { L | ∃ C ∈ F, L = some C } steps' k hk := by
    intro k hk
    have hk0 : k < π_w.steps.length := by simpa [steps'] using hk
    have hv := π_w.valid k hk0
    unfold PiStepValid; unfold WResStepValid at hv
    cases hsk : π_w.steps[k]'hk0 with
    | axiom_ C =>
        rw [hsk] at hv
        have hstep : steps'[k]'hk = PiStep.axiom_ (some C) := by
          rw [show steps'[k]'hk = mapPi (π_w.steps[k]'hk0) from List.getElem_map .., hsk]; rfl
        rw [hstep]; exact ⟨C, hv, rfl⟩
    | weaken i C =>
        rw [hsk] at hv; obtain ⟨hi, hsub⟩ := hv
        have hstep : steps'[k]'hk = PiStep.infer [i] (some C) := by
          rw [show steps'[k]'hk = mapPi (π_w.steps[k]'hk0) from List.getElem_map .., hsk]; rfl
        rw [hstep]
        refine ⟨fun u hu => by simp only [List.mem_singleton] at hu; omega, Or.inl ?_⟩
        exact ⟨(π_w.steps[i]'(Nat.lt_trans hi hk0)).clause,
          List.mem_map.mpr ⟨⟨i, by simp⟩, List.mem_attach _ _, by simp [steps', hcl]⟩, hsub⟩
    | resolve i j v C =>
        rw [hsk] at hv; obtain ⟨hi, hj, h1, h2, hCeq⟩ := hv
        have hstep : steps'[k]'hk = PiStep.infer [i, j] (some C) := by
          rw [show steps'[k]'hk = mapPi (π_w.steps[k]'hk0) from List.getElem_map .., hsk]; rfl
        rw [hstep]
        refine ⟨fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> omega, Or.inr ?_⟩
        exact ⟨(π_w.steps[i]'(Nat.lt_trans hi hk0)).clause, (π_w.steps[j]'(Nat.lt_trans hj hk0)).clause, v,
          List.mem_map.mpr ⟨⟨i, by simp⟩, List.mem_attach _ _, by simp [steps', hcl]⟩,
          List.mem_map.mpr ⟨⟨j, by simp⟩, List.mem_attach _ _, by simp [steps', hcl]⟩,
          h1, h2, hCeq ▸ subset_rfl⟩
  have href' : (steps'.getLast hne').line = resRefutCalculus.bot := by
    rw [List.getLast_map hne', hcl, π_w.refutes]; rfl
  refine ⟨⟨steps', hne', hval', href'⟩, ?_⟩
  change steps'.length ≤ π.size + 0
  simpa [steps', WResProof.size] using hsz_w

/-- Convert any `PiProof resRefutCalculus F` back into a `WResProof F` of at most the same size. -/
theorem resRefutCalculus_piProof_to_wResProof {n : ℕ} {F : Set (SClause (Fin n))}
    (π : PiProof resRefutCalculus F) :
    ∃ π' : WResProof F, π'.size ≤ π.size := by
  obtain ⟨π', _, hsz⟩ := resPiLineProof_to_wResProof (fun L hL => Or.inl hL) π
  exact ⟨π', hsz⟩

/-- **Four-Way Simultaneous Witness on the Exact Same Urquhart-1987 Expander Tseitin Family:**
for every `m >= 530841600`, produces a single 8-regular connected expander graph `G`
(`G.numV = 2 * m`, `G.numE = 8 * m`) and odd charge `sigma` such that:
1. classical DAG Resolution requires width `>= G.numV / 240` and size `>= 2^(G.numV / 14745600)`,
2. `Shift-Resolution` on `phiShiftCNF` (IOO21 Corollary 18) requires `>= 2^(G.numE / 117964800)`,
3. `Shift-Pi` on `resRefutCalculus` (IOO21 Theorem 24) requires `>= 2^(G.numE / 117964800)`, and
4. `Res(xor)` / `LinearResProof` (Gaussian elimination) refutes `tseitinCNF G sigma` in `2 * G.numV - 1`. -/
theorem ioo21_urquhart87_four_way_witness (m : ℕ) (hm : 530841600 ≤ m) :
    ∃ (G : PNP.Urquhart87ExpanderTseitinCore.UrqGraph)
      (σ : PNP.Urquhart87ExpanderTseitinCore.VertexCharge G.numV),
      G.numV = 2 * m ∧ G.numE = 8 * m ∧
      (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ).Unsat ∧
      (∀ π : PNP.Urquhart87ResolutionClauseWidthCore.ResProof
          (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ),
        (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧ (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) ∧
      (∀ π : ShiftResProof (phiShiftCNF G.numE
          (urqCNFToFinset (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ))),
        (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ)) ∧
      (∀ π : ShiftPiProof resRefutCalculus (phiShiftCNF G.numE
          (urqCNFToFinset (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ))),
        (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ)) ∧
      (∃ π_lin : PNP.Urquhart87TseitinExpResLBTheorem.LinearResProof G σ,
        π_lin.size = 2 * G.numV - 1) := by
  obtain ⟨G, hV, hE, hreg, hconn, hexp⟩ :=
    PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family m (by omega)
  have hnpos : 0 < G.numV := by omega
  let σ := PNP.Urquhart87TseitinExpResLBTheorem.canonicalOddCharge G.numV hnpos
  have hodd := PNP.Urquhart87TseitinExpResLBTheorem.canonicalOddCharge_isOdd G hnpos
  have hres : ∀ π : PNP.Urquhart87ResolutionClauseWidthCore.ResProof
      (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ),
      (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧ (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ) := by
    intro π
    have hmain := PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_expander_tseitin_exp_res_lb
      G hconn (by omega) (d := 8) (by omega) hreg.isBoundedDeg (α := (1 / 80 : ℝ)) (by norm_num)
      hexp σ hodd π
    have hVr : (14745600 : ℝ) ≤ (G.numV : ℝ) := by exact_mod_cast (show 14745600 ≤ G.numV by omega)
    refine ⟨by linarith [hmain.1], ?_⟩
    have h2 := hmain.2 (by norm_num; linarith) (by norm_num; linarith)
    have hexp_eq : ((1 / 80 : ℝ) ^ 2 / (288 * ((8 : ℕ) : ℝ))) * (G.numV : ℝ) = (G.numV : ℝ) / 14745600 := by
      norm_num; ring
    rwa [hexp_eq] at h2
  have hlift : ∀ {s : ℕ} (π_u : PNP.Urquhart87ResolutionClauseWidthCore.ResProof
      (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ)),
      π_u.size ≤ 4 * (G.numE + 1) * s → (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (s : ℝ) := by
    intro s π_u hsz
    have hle_real : (π_u.size : ℝ) ≤ (4 * ((G.numE + 1 : ℕ) : ℝ)) * (s : ℝ) := by
      have h : ((π_u.size : ℕ) : ℝ) ≤ ((4 * (G.numE + 1) * s : ℕ) : ℝ) := by exact_mod_cast hsz
      simpa [Nat.cast_mul, Nat.cast_add, mul_assoc] using h
    have hVr : (G.numV : ℝ) = (2 * m : ℝ) := by exact_mod_cast hV
    exact urq_exp_absorb_denom m G.numE s hm hE ((hVr ▸ (hres π_u).2).trans hle_real)
  refine ⟨G, σ, hV, hE, PNP.Urquhart87ExpanderTseitinCore.tseitin_unsat_of_odd_charge G σ hodd,
    hres, fun π => ?_, fun π => ?_,
    PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_gaussian_elim_linear_refutation G hnpos σ hodd⟩
  · obtain ⟨π_w, _, hsz_w⟩ := ioo21_theorem16_shift_res_lb G.numE _ π
    obtain ⟨π_u, hsz_u⟩ := wResProof_to_urquhart_resProof π_w
    exact hlift π_u (hsz_u.trans hsz_w)
  · obtain ⟨π_pi, hsz_pi⟩ :=
      ioo21_theorem24_general_shift_pi_lb resRefutCalculus (fun _ => 0)
        resRefutCalculus_hasConstTrueElim G.numE _ π
    obtain ⟨π_w, hsz_w⟩ := resRefutCalculus_piProof_to_wResProof π_pi
    obtain ⟨π_u, hsz_u⟩ := wResProof_to_urquhart_resProof π_w
    exact hlift π_u (by omega)

/-- **Theorem 24 Instantiated on Resolution (`resRefutCalculus`) and `Urquhart87`:**
proves end-to-end via the general `Shift-Pi` theorem (`ioo21_theorem24_general_shift_pi_lb`)
that every `ShiftPiProof resRefutCalculus (phiShiftCNF G.numE (urqCNFToFinset (tseitinCNF G sigma)))`
satisfies the exact exponential lower bound `(2 : Real) ^ ((G.numE : Real) / 117964800) <= pi.size`
for all `m >= 530841600`. -/
theorem ioo21_theorem24_res_urquhart_instance (m : ℕ) (hm : 530841600 ≤ m) :
    ∃ (G : PNP.Urquhart87ExpanderTseitinCore.UrqGraph)
      (σ : PNP.Urquhart87ExpanderTseitinCore.VertexCharge G.numV),
      G.numV = 2 * m ∧ G.numE = 8 * m ∧
      (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ).Unsat ∧
      ∀ π : ShiftPiProof resRefutCalculus (phiShiftCNF G.numE
          (urqCNFToFinset (PNP.Urquhart87ExpanderTseitinCore.tseitinCNF G σ))),
        (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ) := by
  obtain ⟨G, σ, hV, hE, hunsat, _, _, hpi, _⟩ := ioo21_urquhart87_four_way_witness m hm
  exact ⟨G, σ, hV, hE, hunsat, hpi⟩

end PNP.IOO21ShiftResLowerBoundTheorem

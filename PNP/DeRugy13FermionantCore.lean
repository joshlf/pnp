/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlgebraicNaturalProofsCore
import PNP.CaiChenLiCharNe2HessianCore
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Quotient

/-!
# De Rugy-Altherre (2013) Fermionant Core, `VP` Inclusion for `k ∈ {0, 1}`, and `0`-BB `VNP` Membership

This module develops the algebraic and circuit-complexity foundations for Nicolas de Rugy-Altherre's
*"Determinant versus Permanent: salvation via generalization? The algebraic complexity of the
Fermionant and the Immanant"* (*CiE 2013*, LNCS 7921, pp. 87–96, `arXiv:1309.2156`,
`doi:10.1007/978-3-642-39053-1_10`), strictly scoped to **Section 3 + Appendix A + inline
zero-black-box `VNP` membership**:

1. **Total Permutation Cycle Count (`numCycles`, Section 1):**
   - Defines `numCycles π` as the cardinality of the orbit quotient `Quotient (SameCycle.setoid π)`
     (counting all cycles including fixed points / `1`-cycles).
   - Proves invariance under conjugation/bijection (`numCycles_permCongr`), inversion
     (`numCycles_inv`), disjoint union (`numCycles_sumCongr`), exact transposition merge/split
     identities (`numCycles_mul_swap_of_not_sameCycle`, `numCycles_mul_swap_of_sameCycle`),
     the sign-parity identity `(-1)^|α| * (-1)^(numCycles π) = sign π`, and equality with the
     number of minimal cycle leaders on `Fin n`.
2. **Fermionant Polynomials & Boundary Specializations (`Section 2`):**
   - Defines `rawFermionant`, `weightedRawFermionant`, `fermionant`, `fermionantPoly`,
     `fermionantFlatPoly`, cycle-cover strata `cycleCoverCoeff`, and the Hamiltonian polynomial
     `hamPoly = cycleCoverCoeff R n 1` over arbitrary commutative rings `R`.
   - Proves `Ferm_0 = 0` (for `n ≥ 1`), `Ferm_1 = det`, and `Ferm_{-1} = (-1)^n perm`, plus
     exact `VP` membership (`HasAlgCircuitSize`) for `k = 0` (size `1`, degree `0`) and `k = 1`
     wired directly to `PNP.AlgebraicNaturalProofsCore.birdDetDAG` (size `≤ 4 n^4 + 5 n^3 + n^2 + 2`,
     degree `≤ n`).
3. **Characteristic-Free Zero-Black-Box `Ferm_k ∈ VNP` (`Section 3`):**
   - Formalizes Valiant's `VNP` class (`HasVNPWitness`) directly over `ArithDAG` from
     `PNP.AlgebraicNaturalProofsCore`.
   - Constructs the unique canonical cycle-leader / distance / root witness
     `(P, L, D, R) ∈ {0, 1}^{3 n^2 + n}` for every permutation `π ∈ S_n` and compiles a
     characteristic-free `{0, 1}`-valued arithmetic verifier formula `fermVnpVerifierCirc` of size
     `O(n^3)` and degree `O(n^2)` over **every** commutative ring `R`, proving
     `fermionantFlatPoly_in_VNP` with zero external black boxes.
   - Includes a negative-control theorem demonstrating that omitting the root-leader consistency
     condition breaks witness uniqueness already on `n = 2`.
-/

set_option autoImplicit false

namespace PNP.DeRugy13FermionantCore

open scoped BigOperators Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.CaiChenLiCharNe2HessianCore

/-! ## Section 1: Permutation Cycle Count `numCycles` and Fundamental Identities -/

/-- Total number of cycles (including fixed points / `1`-cycles) of a permutation `π` on a finite
type `α`, defined as the cardinality of the orbit quotient `Quotient (SameCycle.setoid π)`. -/
noncomputable def numCycles {α : Type*} [Fintype α] (π : Equiv.Perm α) : ℕ :=
  letI := Equiv.Perm.SameCycle.setoid π
  letI := Classical.decRel (Equiv.Perm.SameCycle π)
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid π))

/-- On a finite type, two points lie in the same cycle of `π` iff one is reached by a natural
power `π ^ k`. -/
theorem sameCycle_iff_exists_nat {α : Type*} [Fintype α] {π : Equiv.Perm α} {x y : α} :
    π.SameCycle x y ↔ ∃ k : ℕ, (π ^ k) x = y := by
  constructor
  · rintro ⟨i, rfl⟩
    have hfin : IsOfFinOrder π := isOfFinOrder_of_finite π
    have hpos : 0 < orderOf π := hfin.orderOf_pos
    have hm_pos : (0 : ℤ) < (orderOf π : ℤ) := Int.natCast_pos.mpr hpos
    let r : ℕ := (i % (orderOf π : ℤ)).toNat
    have hr_cast : (r : ℤ) = i % (orderOf π : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg i (ne_of_gt hm_pos))
    refine ⟨r, ?_⟩
    have hpow : π ^ i = π ^ (r : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv i (orderOf π : ℤ)
      calc
        π ^ i = π ^ (i % (orderOf π : ℤ) + (orderOf π : ℤ) * (i / (orderOf π : ℤ))) := by
          rw [hdiv]
        _ = π ^ (r : ℤ) * (π ^ (orderOf π : ℤ)) ^ (i / (orderOf π : ℤ)) := by
          rw [zpow_add, zpow_mul, hr_cast]
        _ = π ^ (r : ℤ) := by
          rw [show π ^ (orderOf π : ℤ) = π ^ orderOf π from zpow_natCast π (orderOf π),
            pow_orderOf_eq_one, one_zpow, mul_one]
    rw [← zpow_natCast, ← hpow]
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by simpa using hk⟩

/-- The identity permutation has `Fintype.card α` cycles (every element is a `1`-cycle). -/
@[simp] theorem numCycles_one {α : Type*} [Fintype α] :
    numCycles (1 : Equiv.Perm α) = Fintype.card α := by
  classical
  let _ := Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm α)
  unfold numCycles
  apply Fintype.card_congr
  refine
    { toFun := Quotient.lift id (fun a b h => (Equiv.Perm.sameCycle_one.mp h))
      invFun := Quotient.mk (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm α))
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }

/-- Inversion preserves the total number of cycles: `numCycles π⁻¹ = numCycles π`. -/
@[simp] theorem numCycles_inv {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    numCycles π⁻¹ = numCycles π := by
  classical
  unfold numCycles
  apply Fintype.card_congr
  refine
    { toFun := Quotient.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid π))
        (fun a b h => Quotient.sound (Equiv.Perm.sameCycle_inv.mp h))
      invFun := Quotient.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid π⁻¹))
        (fun a b h => Quotient.sound (Equiv.Perm.sameCycle_inv.mpr h))
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

/-- Reindexing a permutation along a bijection `e : α ≃ β` preserves `numCycles`. -/
theorem numCycles_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (π : Equiv.Perm α) :
    numCycles (e.permCongr π) = numCycles π := by
  classical
  unfold numCycles
  have hinv : (e.permCongr π)⁻¹ = e.permCongr π⁻¹ := by
    ext y
    apply (e.permCongr π).injective
    simp [Equiv.permCongr_apply]
  have hpow : ∀ n : ℤ, (e.permCongr π) ^ n = e.permCongr (π ^ n) := by
    intro n
    induction n using Int.induction_on with
    | zero => ext y; simp [Equiv.permCongr_apply]
    | succ k ih =>
        rw [zpow_add_one, ih, zpow_add_one]
        ext y; simp [Equiv.permCongr_apply]
    | pred k ih =>
        rw [zpow_sub_one, ih, hinv, zpow_sub_one]
        ext y; simp [Equiv.permCongr_apply]
  have hiff : ∀ x y : α, (e.permCongr π).SameCycle (e x) (e y) ↔ π.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, e.injective ?_⟩
      rw [hpow i, Equiv.permCongr_apply] at hi
      simpa using hi
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [hpow i, Equiv.permCongr_apply]
      simpa using congrArg e hi
  apply Fintype.card_congr
  refine
    { toFun := Quotient.lift
        (fun y : β => Quotient.mk (Equiv.Perm.SameCycle.setoid π) (e.symm y))
        (fun y₁ y₂ h => Quotient.sound <| by
          change (e.permCongr π).SameCycle y₁ y₂ at h
          have h' : (e.permCongr π).SameCycle (e (e.symm y₁)) (e (e.symm y₂)) := by simpa using h
          exact (hiff _ _).mp h')
      invFun := Quotient.lift
        (fun x : α => Quotient.mk (Equiv.Perm.SameCycle.setoid (e.permCongr π)) (e x))
        (fun x₁ x₂ h => Quotient.sound ((hiff x₁ x₂).mpr h))
      left_inv := fun q => Quotient.inductionOn q (fun y => by simp)
      right_inv := fun q => Quotient.inductionOn q (fun x => by simp) }

/-- The cycle count of a disjoint union `Equiv.Perm.sumCongr π₁ π₂` is the sum of cycle counts. -/
theorem numCycles_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) :
    numCycles (Equiv.Perm.sumCongr π₁ π₂) = numCycles π₁ + numCycles π₂ := by
  classical
  let s := Equiv.Perm.SameCycle.setoid (Equiv.Perm.sumCongr π₁ π₂)
  let s₁ := Equiv.Perm.SameCycle.setoid π₁
  let s₂ := Equiv.Perm.SameCycle.setoid π₂
  have hpow : ∀ (i : ℤ),
      (Equiv.Perm.sumCongr π₁ π₂) ^ i = Equiv.Perm.sumCongr (π₁ ^ i) (π₂ ^ i) := by
    intro i
    induction i using Int.induction_on with
    | zero => ext x; cases x <;> rfl
    | succ n ih =>
        rw [zpow_add_one, ih, zpow_add_one, zpow_add_one]
        ext x; cases x <;> rfl
    | pred n ih =>
        rw [zpow_sub_one, ih, zpow_sub_one, zpow_sub_one]
        ext x; cases x <;> rfl
  have hsc_inl_inl : ∀ a₁ a₂ : α,
      (Equiv.Perm.sumCongr π₁ π₂).SameCycle (.inl a₁) (.inl a₂) ↔ π₁.SameCycle a₁ a₂ := by
    intro a₁ a₂
    constructor
    · rintro ⟨i, hi⟩
      rw [hpow i] at hi
      exact ⟨i, Sum.inl.inj hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [hpow i]; exact congrArg Sum.inl hi⟩
  have hsc_inr_inr : ∀ b₁ b₂ : β,
      (Equiv.Perm.sumCongr π₁ π₂).SameCycle (.inr b₁) (.inr b₂) ↔ π₂.SameCycle b₁ b₂ := by
    intro b₁ b₂
    constructor
    · rintro ⟨i, hi⟩
      rw [hpow i] at hi
      exact ⟨i, Sum.inr.inj hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [hpow i]; exact congrArg Sum.inr hi⟩
  have hsc_inl_inr : ∀ (a : α) (b : β),
      ¬ (Equiv.Perm.sumCongr π₁ π₂).SameCycle (.inl a) (.inr b) := by
    intro a b ⟨i, hi⟩
    rw [hpow i] at hi
    exact Sum.inl_ne_inr hi
  unfold numCycles
  rw [← Fintype.card_sum]
  apply Fintype.card_congr
  refine
    { toFun := Quotient.lift
        (fun x : α ⊕ β => match x with
          | .inl a => Sum.inl (Quotient.mk s₁ a)
          | .inr b => Sum.inr (Quotient.mk s₂ b))
        (fun x y h => by
          cases x with
          | inl a =>
              cases y with
              | inl a' => exact congrArg Sum.inl (Quotient.sound ((hsc_inl_inl a a').mp h))
              | inr b' => exact absurd h (hsc_inl_inr a b')
          | inr b =>
              cases y with
              | inl a' => exact absurd h.symm (hsc_inl_inr a' b)
              | inr b' => exact congrArg Sum.inr (Quotient.sound ((hsc_inr_inr b b').mp h)))
      invFun := fun z => match z with
        | .inl q₁ => Quotient.lift (fun a => Quotient.mk s (.inl a))
            (fun a₁ a₂ h => Quotient.sound ((hsc_inl_inl a₁ a₂).mpr h)) q₁
        | .inr q₂ => Quotient.lift (fun b => Quotient.mk s (.inr b))
            (fun b₁ b₂ h => Quotient.sound ((hsc_inr_inr b₁ b₂).mpr h)) q₂
      left_inv := fun q => Quotient.inductionOn q (fun x => by cases x <;> rfl)
      right_inv := fun z => by
        cases z with
        | inl q₁ => exact Quotient.inductionOn q₁ (fun _ => rfl)
        | inr q₂ => exact Quotient.inductionOn q₂ (fun _ => rfl) }

/-- Every permutation on a nonempty finite type has at least `1` cycle. -/
theorem numCycles_pos {α : Type*} [Fintype α] [Nonempty α] (π : Equiv.Perm α) :
    1 ≤ numCycles π := by
  classical
  unfold numCycles
  obtain ⟨x⟩ := ‹Nonempty α›
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid π)) :=
    ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) x⟩
  exact Fintype.card_pos

/-- Every permutation on a finite type `α` has at most `Fintype.card α` cycles. -/
theorem numCycles_le_card {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    numCycles π ≤ Fintype.card α := by
  classical
  unfold numCycles
  exact Fintype.card_le_of_surjective
    (Quotient.mk (Equiv.Perm.SameCycle.setoid π)) Quotient.mk_surjective

private theorem sameCycle_mul_swap_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hnot : ¬ π.SameCycle a b) (x y : α) :
    (π * Equiv.swap a b).SameCycle x y ↔
      π.SameCycle x y ∨
        ((π.SameCycle x a ∨ π.SameCycle x b) ∧ (π.SameCycle y a ∨ π.SameCycle y b)) := by
  let σ : Equiv.Perm α := π * Equiv.swap a b
  let R : α → α → Prop := fun u v =>
    π.SameCycle u v ∨ ((π.SameCycle u a ∨ π.SameCycle u b) ∧ (π.SameCycle v a ∨ π.SameCycle v b))
  have hR_refl : ∀ u, R u u := fun u => Or.inl (Equiv.Perm.SameCycle.refl π u)
  have hR_trans : ∀ {u v w}, R u v → R v w → R u w := by
    intro u v w huv hvw
    rcases huv with huv | ⟨hu, hv⟩
    · rcases hvw with hvw | ⟨hv', hw⟩
      · exact Or.inl (huv.trans hvw)
      · exact Or.inr ⟨hv'.imp (fun h => huv.trans h) (fun h => huv.trans h), hw⟩
    · rcases hvw with hvw | ⟨_, hw⟩
      · exact Or.inr ⟨hu, hv.imp (fun h => hvw.symm.trans h) (fun h => hvw.symm.trans h)⟩
      · exact Or.inr ⟨hu, hw⟩
  have hR_step : ∀ u, R u (σ u) := by
    intro u
    by_cases hua : u = a
    · subst hua
      refine Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl π u), Or.inr ?_⟩
      change π.SameCycle (π (Equiv.swap u b u)) b
      rw [Equiv.swap_apply_left]
      exact (Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl π b)
    · by_cases hub : u = b
      · subst hub
        refine Or.inr ⟨Or.inr (Equiv.Perm.SameCycle.refl π u), Or.inl ?_⟩
        change π.SameCycle (π (Equiv.swap a u u)) a
        rw [Equiv.swap_apply_right]
        exact (Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl π a)
      · left
        have hsu : σ u = π u := by simp [σ, Equiv.swap_apply_of_ne_of_ne hua hub]
        rw [hsu]
        exact (Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.refl π u)
  constructor
  · intro hsc
    obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat.mp hsc
    clear hsc
    induction k with
    | zero => exact hR_refl x
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hR_trans ih (hR_step ((σ ^ k) x))
  · intro hRxy
    -- First show `σ.SameCycle a b` by tracing `π^t b` until its first return to `b`.
    have hex : ∃ m : ℕ, 0 < m ∧ (π ^ m) b = b :=
      ⟨orderOf π, (isOfFinOrder_of_finite π).orderOf_pos, by simp [pow_orderOf_eq_one]⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_spec : 0 < m ∧ (π ^ m) b = b := Nat.find_spec hex
    have hm_min : ∀ t, 0 < t → t < m → (π ^ t) b ≠ b := by
      intro t ht hlt hEq
      exact Nat.find_min hex hlt ⟨ht, hEq⟩
    have htrace : ∀ t, 1 ≤ t → t ≤ m → (σ ^ t) a = (π ^ t) b := by
      intro t ht1 htm
      induction t with
      | zero => omega
      | succ t ih =>
          by_cases ht0 : t = 0
          · subst ht0
            simp [σ]
          · have ht1' : 1 ≤ t := Nat.pos_of_ne_zero ht0
            have htlt : t < m := by omega
            have hne_b : (π ^ t) b ≠ b := hm_min t ht1' htlt
            have hne_a : (π ^ t) b ≠ a := by
              intro hEq
              apply hnot
              exact (sameCycle_iff_exists_nat.mpr ⟨t, hEq⟩).symm
            rw [pow_succ', Equiv.Perm.mul_apply, ih ht1' (le_of_lt htlt)]
            simp [σ, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, pow_succ']
    have hab : σ.SameCycle a b :=
      sameCycle_iff_exists_nat.mpr ⟨m, by rw [htrace m hm_spec.1 (le_refl m), hm_spec.2]⟩
    -- Next show `σ.SameCycle z (π z)` for every `z : α`.
    have hstep_π : ∀ z : α, σ.SameCycle z (π z) := by
      intro z
      by_cases hza : z = a
      · subst hza
        have hsb : σ b = π z := by simp [σ]
        exact hab.trans (hsb ▸ (Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.refl σ b))
      · by_cases hzb : z = b
        · subst hzb
          have hsa : σ a = π z := by simp [σ]
          exact hab.symm.trans (hsa ▸ (Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.refl σ a))
        · have hsz : σ z = π z := by simp [σ, Equiv.swap_apply_of_ne_of_ne hza hzb]
          rw [← hsz]
          exact (Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.refl σ z)
    have hπ_imp_σ : ∀ {u v : α}, π.SameCycle u v → σ.SameCycle u v := by
      intro u v huv
      obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat.mp huv
      clear huv
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl σ u
      | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih.trans (hstep_π ((π ^ k) u))
    rcases hRxy with hxy | ⟨hx, hy⟩
    · exact hπ_imp_σ hxy
    · rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact (hπ_imp_σ hxa).trans (hπ_imp_σ hya).symm
      · exact ((hπ_imp_σ hxa).trans hab).trans (hπ_imp_σ hyb).symm
      · exact ((hπ_imp_σ hxb).trans hab.symm).trans (hπ_imp_σ hya).symm
      · exact (hπ_imp_σ hxb).trans (hπ_imp_σ hyb).symm

/-- Multiplying a permutation `π` on the right by a transposition `Equiv.swap a b` whose endpoints
lie in distinct cycles merges those two cycles, reducing `numCycles` by exactly `1`. -/
theorem numCycles_mul_swap_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hnot : ¬ π.SameCycle a b) :
    numCycles (π * Equiv.swap a b) + 1 = numCycles π := by
  classical
  let σ : Equiv.Perm α := π * Equiv.swap a b
  let sπ := Equiv.Perm.SameCycle.setoid π
  let sσ := Equiv.Perm.SameCycle.setoid σ
  let qa : Quotient sπ := Quotient.mk sπ a
  let qb : Quotient sπ := Quotient.mk sπ b
  have hqne : qa ≠ qb := fun h => hnot (Quotient.exact h)
  have hchar := fun x y => sameCycle_mul_swap_of_not_sameCycle π hnot x y
  -- Build a bijection between `{ q : Quotient sπ // q ≠ qb }` and `Quotient sσ`.
  let toF : { q : Quotient sπ // q ≠ qb } → Quotient sσ :=
    fun ⟨q, _⟩ => Quotient.lift (Quotient.mk sσ)
      (fun x y h => by
        have h' : π.SameCycle x y := h
        exact Quotient.sound (s := sσ) ((hchar x y).mpr (Or.inl h'))) q
  let invF : Quotient sσ → { q : Quotient sπ // q ≠ qb } :=
    Quotient.lift
      (fun x => if hx : π.SameCycle x b then ⟨qa, hqne⟩
                else ⟨Quotient.mk sπ x, fun h => hx (Quotient.exact h)⟩)
      (fun x y h => by
        have h' := (hchar x y).mp h
        by_cases hxb : π.SameCycle x b
        · by_cases hyb : π.SameCycle y b
          · simp [hxb, hyb]
          · simp only [hxb, hyb, ↓reduceDIte, Subtype.mk.injEq]
            rcases h' with hxy | ⟨_, hya | hyb'⟩
            · exact absurd (hxy.symm.trans hxb) hyb
            · exact Quotient.sound hya.symm
            · exact absurd hyb' hyb
        · by_cases hyb : π.SameCycle y b
          · simp only [hxb, hyb, ↓reduceDIte, Subtype.mk.injEq]
            rcases h' with hxy | ⟨hxa | hxb', _⟩
            · exact absurd (hxy.trans hyb) hxb
            · exact Quotient.sound hxa
            · exact absurd hxb' hxb
          · simp only [hxb, hyb, ↓reduceDIte, Subtype.mk.injEq]
            rcases h' with hxy | ⟨hxa | hxb', hya | hyb'⟩
            · exact Quotient.sound hxy
            · exact Quotient.sound (hxa.trans hya.symm)
            · exact absurd hyb' hyb
            · exact absurd hxb' hxb
            · exact absurd hxb' hxb)
  have hleft : Function.LeftInverse invF toF := by
    rintro ⟨q, hq⟩
    refine Quotient.inductionOn q (fun x hx => ?_) hq
    have hxb : ¬ π.SameCycle x b := fun h => hx (Quotient.sound h)
    simp [toF, invF, hxb]
  have hright : Function.RightInverse invF toF := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    by_cases hxb : π.SameCycle x b
    · simp only [invF, toF, qa, Quotient.lift_mk, hxb, ↓reduceDIte]
      exact Quotient.sound (show σ.SameCycle a x from
        (hchar a x).mpr (Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl π a), Or.inr hxb⟩))
    · simp [invF, toF, hxb]
  have hcard : Fintype.card { q : Quotient sπ // q ≠ qb } = Fintype.card (Quotient sσ) :=
    Fintype.card_congr ⟨toF, invF, hleft, hright⟩
  have hsub : Fintype.card { q : Quotient sπ // q ≠ qb } + 1 = Fintype.card (Quotient sπ) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card (Quotient sπ) := by
      have : Nonempty (Quotient sπ) := ⟨qb⟩
      exact Fintype.card_pos
    omega
  unfold numCycles
  have hEq : Fintype.card (Quotient sσ) + 1 = Fintype.card (Quotient sπ) := by
    rw [← hcard, hsub]
  convert hEq

/-- Multiplying a permutation `π` on the right by a transposition `Equiv.swap a b` whose distinct
endpoints lie in the same cycle splits that cycle in two, increasing `numCycles` by exactly `1`. -/
theorem numCycles_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hne : a ≠ b) (hsame : π.SameCycle a b) :
    numCycles (π * Equiv.swap a b) = numCycles π + 1 := by
  let σ : Equiv.Perm α := π * Equiv.swap a b
  have hnot : ¬ σ.SameCycle a b := by
    have hex : ∃ m : ℕ, 0 < m ∧ (π ^ m) b = a := by
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat.mp hsame.symm
      cases k with
      | zero => exact absurd hk.symm hne
      | succ k' => exact ⟨k' + 1, Nat.succ_pos _, hk⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_spec : 0 < m ∧ (π ^ m) b = a := Nat.find_spec hex
    have hm_min : ∀ t, 0 < t → t < m → (π ^ t) b ≠ a := by
      intro t ht hlt hEq
      exact Nat.find_min hex hlt ⟨ht, hEq⟩
    let S : Set α := { z | ∃ t, 1 ≤ t ∧ t ≤ m ∧ (π ^ t) b = z }
    have haS : a ∈ S := ⟨m, hm_spec.1, le_refl m, hm_spec.2⟩
    have hbS : b ∉ S := by
      rintro ⟨t, ht1, htm, htb⟩
      by_cases hteq : t = m
      · subst hteq
        exact hne (hm_spec.2.symm.trans htb)
      · have hlt : t < m := lt_of_le_of_ne htm hteq
        have hpos : 0 < m - t := by omega
        have hlt' : m - t < m := by omega
        have hEq : (π ^ (m - t)) b = a := by
          calc
            (π ^ (m - t)) b = (π ^ (m - t)) ((π ^ t) b) := by rw [htb]
            _ = (π ^ (m - t + t)) b := by rw [pow_add]; rfl
            _ = (π ^ m) b := by rw [Nat.sub_add_cancel htm]
            _ = a := hm_spec.2
        exact hm_min (m - t) hpos hlt' hEq
    have hclosed : ∀ z ∈ S, σ z ∈ S := by
      rintro z ⟨t, ht1, htm, rfl⟩
      by_cases hteq : t = m
      · subst hteq
        rw [hm_spec.2]
        refine ⟨1, le_refl 1, hm_spec.1, ?_⟩
        simp [σ]
      · have hlt : t < m := lt_of_le_of_ne htm hteq
        have hne_a : (π ^ t) b ≠ a := hm_min t ht1 hlt
        have hne_b : (π ^ t) b ≠ b := fun hEq => hbS ⟨t, ht1, htm, hEq⟩
        refine ⟨t + 1, by omega, by omega, ?_⟩
        simp [σ, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, pow_succ']
    intro hsc
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat.mp hsc
    have hmem : ∀ j : ℕ, (σ ^ j) a ∈ S := by
      intro j
      induction j with
      | zero => exact haS
      | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hclosed _ ih
    exact hbS (hk ▸ hmem k)
  have hback := numCycles_mul_swap_of_not_sameCycle σ hnot
  have hcancel : σ * Equiv.swap a b = π := by
    simp [σ, mul_assoc]
  rw [hcancel] at hback
  exact hback.symm

/-- Fundamental sign-parity identity: over every commutative ring `R`,
`(-1)^|α| * (-1)^(numCycles π) = (Equiv.Perm.sign π : R)`. -/
theorem neg_one_pow_card_mul_neg_one_pow_numCycles {α R : Type*}
    [Fintype α] [DecidableEq α] [CommRing R] (π : Equiv.Perm α) :
    (-1 : R) ^ (Fintype.card α) * (-1 : R) ^ (numCycles π) = (Equiv.Perm.sign π : R) := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one =>
      rw [numCycles_one, ← pow_add, ← two_mul, pow_mul]
      simp
  | mul_swap π a b hne ih =>
      rw [map_mul, Equiv.Perm.sign_swap hne]
      push_cast
      rw [← ih]
      by_cases hsc : π.SameCycle a b
      · rw [numCycles_mul_swap_of_sameCycle π hne hsc, pow_succ]
        ring
      · have hm := numCycles_mul_swap_of_not_sameCycle π hsc
        rw [← hm, pow_succ]
        ring

/-- Canonical minimal cycle leader of `i : Fin n` under `π : Equiv.Perm (Fin n)`: the smallest
element in the cycle of `i`. -/
noncomputable def cycleLeader {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (fun j : Fin n => π.SameCycle i j)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩⟩

/-- `cycleLeader π i` lies in the same cycle as `i`. -/
theorem cycleLeader_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    π.SameCycle i (cycleLeader π i) := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter (fun j : Fin n => π.SameCycle i j))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- `cycleLeader π i ≤ j` for every `j` in the same cycle as `i`. -/
theorem cycleLeader_le_of_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : π.SameCycle i j) : cycleLeader π i ≤ j := by
  classical
  exact Finset.min'_le (Finset.univ.filter (fun k : Fin n => π.SameCycle i k)) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

/-- `cycleLeader π i ≤ i` for every `i : Fin n`. -/
theorem cycleLeader_le_self {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleLeader π i ≤ i :=
  cycleLeader_le_of_sameCycle π (Equiv.Perm.SameCycle.refl π i)

/-- Two elements in the same cycle share the same `cycleLeader`. -/
theorem cycleLeader_eq_of_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : π.SameCycle i j) : cycleLeader π i = cycleLeader π j := by
  apply le_antisymm
  · exact cycleLeader_le_of_sameCycle π (h.trans (cycleLeader_sameCycle π j))
  · exact cycleLeader_le_of_sameCycle π (h.symm.trans (cycleLeader_sameCycle π i))

/-- `cycleLeader` is idempotent: `cycleLeader π (cycleLeader π i) = cycleLeader π i`. -/
theorem cycleLeader_idem {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleLeader π (cycleLeader π i) = cycleLeader π i :=
  (cycleLeader_eq_of_sameCycle π (cycleLeader_sameCycle π i)).symm

/-- The number of canonical cycle roots `{ i : Fin n | cycleLeader π i = i }` equals
`numCycles π`. -/
theorem card_cycleRoots_eq_numCycles {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun i : Fin n => cycleLeader π i = i)).card = numCycles π := by
  classical
  let s := Equiv.Perm.SameCycle.setoid π
  rw [← Fintype.card_coe]
  unfold numCycles
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨i, _⟩ => Quotient.mk s i
      invFun := Quotient.lift
        (fun i => ⟨cycleLeader π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycleLeader_idem π i⟩⟩)
        (fun i j h => Subtype.ext (cycleLeader_eq_of_sameCycle π h))
      left_inv := fun ⟨i, hi⟩ => by
        have hEq : cycleLeader π i = i := (Finset.mem_filter.mp hi).2
        exact Subtype.ext hEq
      right_inv := fun q => Quotient.inductionOn q (fun i =>
        Quotient.sound (cycleLeader_sameCycle π i).symm) }

/-! ## Section 2: Fermionant Definitions, Boundary Identities, and `VP` Circuits for `k ∈ {0, 1}` -/

/-- The unsigned (raw) cycle-cover fermionant sum
`∑ π ∈ S_α, (-k)^{numCycles π} * ∏ i, A i (π i)`. -/
noncomputable def rawFermionant {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (k : R) (A : Matrix α α R) : R :=
  ∑ π : Equiv.Perm α, (-k) ^ (numCycles π) * ∏ i : α, A i (π i)

/-- Weighted raw fermionant sum `∑ π ∈ S_α, f π * (-k)^{numCycles π} * ∏ i, A i (π i)`,
supporting compositional multi-gadget collapsing. -/
noncomputable def weightedRawFermionant {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (k : R) (A : Matrix α α R) (f : Equiv.Perm α → R) : R :=
  ∑ π : Equiv.Perm α, f π * (-k) ^ (numCycles π) * ∏ i : α, A i (π i)

/-- With constant weight `1`, `weightedRawFermionant` reduces to `rawFermionant`. -/
@[simp] theorem weightedRawFermionant_one {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (k : R) (A : Matrix α α R) :
    weightedRawFermionant k A (fun _ => 1) = rawFermionant k A := by
  simp [weightedRawFermionant, rawFermionant]

/-- Reindexing rows and columns of `A` along a bijection `e : α ≃ β` preserves `rawFermionant`. -/
theorem rawFermionant_reindex {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (e : α ≃ β) (k : R) (A : Matrix α α R) :
    rawFermionant k (A.submatrix e.symm e.symm) = rawFermionant k A := by
  unfold rawFermionant
  refine Fintype.sum_equiv (Equiv.permCongr e).symm _ _ fun σ => ?_
  have hcyc : numCycles ((Equiv.permCongr e).symm σ) = numCycles σ := by
    simpa [Equiv.permCongr_symm] using numCycles_permCongr e.symm σ
  rw [hcyc]
  congr 1
  refine Fintype.prod_equiv e.symm _ _ fun b => ?_
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

/-- The fermionant of an `α × α` matrix `A` with parameter `k`:
`Ferm_k(A) = (-1)^{|α|} * ∑ π ∈ S_α, (-k)^{numCycles π} * ∏ i, A i (π i)`. -/
noncomputable def fermionant {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (k : R) (A : Matrix α α R) : R :=
  (-1 : R) ^ (Fintype.card α) * rawFermionant k A

/-- Reindexing rows and columns of `A` along a bijection `e : α ≃ β` preserves `fermionant`. -/
theorem fermionant_reindex {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (e : α ≃ β) (k : R) (A : Matrix α α R) :
    fermionant k (A.submatrix e.symm e.symm) = fermionant k A := by
  simp [fermionant, Fintype.card_congr e, rawFermionant_reindex]

/-- Ring-homomorphism naturality of `rawFermionant`: `φ (rawFermionant k A) = rawFermionant (φ k) (A.map φ)`. -/
theorem map_rawFermionant {α R S : Type*} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]
    (φ : R →+* S) (k : R) (A : Matrix α α R) :
    φ (rawFermionant k A) = rawFermionant (φ k) (A.map φ) := by
  simp [rawFermionant, map_sum, map_mul, map_pow, map_neg, map_prod]

/-- Ring-homomorphism naturality of `fermionant`: `φ (fermionant k A) = fermionant (φ k) (A.map φ)`. -/
theorem map_fermionant {α R S : Type*} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]
    (φ : R →+* S) (k : R) (A : Matrix α α R) :
    φ (fermionant k A) = fermionant (φ k) (A.map φ) := by
  simp [fermionant, map_rawFermionant, map_mul, map_pow, map_neg, map_one]

/-- Block-diagonal (`Matrix.fromBlocks A 0 0 B`) multiplicative splitting of `weightedRawFermionant`
for factorizable weights `f (sumCongr π₁ π₂) = f₁ π₁ * f₂ π₂`. -/
theorem weightedRawFermionant_fromBlocks_zero {α β R : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]
    (k : R) (A : Matrix α α R) (B : Matrix β β R)
    (f : Equiv.Perm (α ⊕ β) → R) :
    weightedRawFermionant k (Matrix.fromBlocks A 0 0 B) f =
      ∑ π₁ : Equiv.Perm α, ∑ π₂ : Equiv.Perm β,
        f (Equiv.Perm.sumCongr π₁ π₂) *
          (-k) ^ (numCycles π₁ + numCycles π₂) *
          ((∏ i : α, A i (π₁ i)) * (∏ j : β, B j (π₂ j))) := by
  classical
  let M : Matrix (α ⊕ β) (α ⊕ β) R := Matrix.fromBlocks A 0 0 B
  let P : Equiv.Perm (α ⊕ β) → Prop := fun σ =>
    (∀ a : α, ∃ a' : α, σ (.inl a) = .inl a') ∧ (∀ b : β, ∃ b' : β, σ (.inr b) = .inr b')
  have hzero : ∀ σ : Equiv.Perm (α ⊕ β), ¬ P σ →
      f σ * (-k) ^ (numCycles σ) * ∏ x : α ⊕ β, M x (σ x) = 0 := by
    intro σ hnot
    suffices hprod : ∏ x : α ⊕ β, M x (σ x) = 0 by simp [hprod]
    by_cases h1 : ∀ a : α, ∃ a' : α, σ (.inl a) = .inl a'
    · have h2 : ¬ ∀ b : β, ∃ b' : β, σ (.inr b) = .inr b' := fun h2 => hnot ⟨h1, h2⟩
      push Not at h2
      obtain ⟨b, hb⟩ := h2
      cases hsb : σ (.inr b) with
      | inr b' => exact absurd hsb (hb b')
      | inl a' =>
          exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr b)) (by simp [M, hsb])
    · push Not at h1
      obtain ⟨a, ha⟩ := h1
      cases hsa : σ (.inl a) with
      | inl a' => exact absurd hsa (ha a')
      | inr b' =>
          exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) (by simp [M, hsa])
  unfold weightedRawFermionant
  rw [← Finset.sum_filter_of_ne (p := P) (fun σ _ hne => by
    by_contra hnot
    exact hne (hzero σ hnot))]
  let emb : Equiv.Perm α × Equiv.Perm β → Equiv.Perm (α ⊕ β) :=
    fun p => Equiv.Perm.sumCongr p.1 p.2
  have hemb_inj : Function.Injective emb := by
    rintro ⟨π₁, π₂⟩ ⟨τ₁, τ₂⟩ h
    ext a
    · exact Sum.inl.inj (Equiv.Perm.congr_fun h (.inl a))
    · exact Sum.inr.inj (Equiv.Perm.congr_fun h (.inr a))
  have hfilt : Finset.univ.filter P = Finset.univ.image emb := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    constructor
    · rintro ⟨h1, h2⟩
      -- Construct `π₁` and `π₂` directly from `σ` preserving the two summands.
      let f₁ : α → α := fun a => Classical.choose (h1 a)
      have hf₁ : ∀ a, σ (.inl a) = .inl (f₁ a) := fun a => Classical.choose_spec (h1 a)
      have hf₁_inj : Function.Injective f₁ := fun a₁ a₂ h =>
        Sum.inl.inj (σ.injective (by rw [hf₁ a₁, hf₁ a₂, h]))
      let π₁ : Equiv.Perm α := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
      let f₂ : β → β := fun b => Classical.choose (h2 b)
      have hf₂ : ∀ b, σ (.inr b) = .inr (f₂ b) := fun b => Classical.choose_spec (h2 b)
      have hf₂_inj : Function.Injective f₂ := fun b₁ b₂ h =>
        Sum.inr.inj (σ.injective (by rw [hf₂ b₁, hf₂ b₂, h]))
      let π₂ : Equiv.Perm β := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
      refine ⟨(π₁, π₂), ?_⟩
      ext x
      cases x with
      | inl a => exact (hf₁ a).symm
      | inr b => exact (hf₂ b).symm
    · rintro ⟨⟨π₁, π₂⟩, rfl⟩
      exact ⟨fun a => ⟨π₁ a, rfl⟩, fun b => ⟨π₂ b, rfl⟩⟩
  rw [hfilt, Finset.sum_image (fun p₁ _ p₂ _ h => hemb_inj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_congr rfl fun π₂ _ => ?_
  simp only [emb, numCycles_sumCongr, Fintype.prod_sum_type]
  rfl

/-- At `k = 0`, `fermionant 0 A = 0` for every matrix on a nonempty finite type `α`. -/
theorem fermionant_zero {α R : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [CommRing R]
    (A : Matrix α α R) :
    fermionant (0 : R) A = 0 := by
  simp only [fermionant, rawFermionant, neg_zero]
  suffices h : ∑ π : Equiv.Perm α, (0 : R) ^ (numCycles π) * ∏ i : α, A i (π i) = 0 by
    rw [h, mul_zero]
  refine Finset.sum_eq_zero fun π _ => ?_
  have hpos : numCycles π ≠ 0 := Nat.pos_iff_ne_zero.mp (numCycles_pos π)
  rw [zero_pow hpos, zero_mul]

/-- At `k = 1`, `fermionant 1 A = Matrix.det A` over every commutative ring `R`. -/
theorem fermionant_one {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) :
    fermionant (1 : R) A = Matrix.det A := by
  rw [fermionant, rawFermionant, Finset.mul_sum, Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm α)) _ _ fun π => ?_
  rw [← mul_assoc, neg_one_pow_card_mul_neg_one_pow_numCycles]
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
  congr 1
  refine Fintype.prod_equiv π _ _ fun i => ?_
  simp

/-- At `k = -1`, `fermionant (-1) A = (-1)^|α| * Matrix.permanent A` over every commutative ring `R`. -/
theorem fermionant_neg_one {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) :
    fermionant (-1 : R) A = (-1 : R) ^ (Fintype.card α) * Matrix.permanent A := by
  rw [fermionant, rawFermionant, Matrix.permanent]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm α)) _ _ fun π => ?_
  simp only [neg_neg, one_pow, one_mul, Equiv.inv_apply]
  refine Fintype.prod_equiv π _ _ fun i => ?_
  simp

/-- Formal raw fermionant polynomial `rawFermionant (C k) (genericMatrix R n)`. -/
noncomputable def rawFermionantPoly (R : Type*) [CommRing R] (k : R) (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  rawFermionant (MvPolynomial.C k) (genericMatrix R n)

/-- Formal fermionant polynomial `Ferm_k(X)` in `MvPolynomial (Fin n × Fin n) R`. -/
noncomputable def fermionantPoly (R : Type*) [CommRing R] (k : R) (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  fermionant (MvPolynomial.C k) (genericMatrix R n)

/-- Flattened generic `n × n` matrix of indeterminates `X (flatMatIdx i j)`. -/
noncomputable def genericFlatMatrix (R : Type) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) R) :=
  Matrix.of fun i j => MvPolynomial.X (flatMatIdx i j)

/-- Flattened formal fermionant polynomial `Ferm_k(X)` in `MvPolynomial (Fin (n * n)) R`. -/
noncomputable def fermionantFlatPoly (R : Type) [CommRing R] (k : R) (n : ℕ) :
    MvPolynomial (Fin (n * n)) R :=
  fermionant (MvPolynomial.C k) (genericFlatMatrix R n)

/-- Flattened formal determinant polynomial `det_n(X)` in `MvPolynomial (Fin (n * n)) R`. -/
noncomputable def detFlatPoly (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n * n)) R :=
  Matrix.det (genericFlatMatrix R n)

/-- Flattened formal permanent polynomial `perm_n(X)` in `MvPolynomial (Fin (n * n)) R`. -/
noncomputable def permFlatPoly (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n * n)) R :=
  Matrix.permanent (genericFlatMatrix R n)

/-- Cycle-cover stratum polynomial `c_m(X) = ∑_{π ∈ S_n, numCycles π = m} ∏ i, X_{i, π(i)}`. -/
noncomputable def cycleCoverCoeff (R : Type*) [CommRing R] (n m : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => numCycles π = m),
    ∏ i : Fin n, MvPolynomial.X (i, π i)

/-- Flattened cycle-cover stratum polynomial `c_m(X)` in `MvPolynomial (Fin (n * n)) R`. -/
noncomputable def cycleCoverFlatPoly (R : Type) [CommRing R] (n m : ℕ) :
    MvPolynomial (Fin (n * n)) R :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => numCycles π = m),
    ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (π i))

/-- Formal Hamiltonian cycle polynomial `Ham_n(X) = c_1(X)` in `MvPolynomial (Fin n × Fin n) R`. -/
noncomputable def hamPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  cycleCoverCoeff R n 1

/-- Flattened Hamiltonian cycle polynomial `Ham_n(X)` in `MvPolynomial (Fin (n * n)) R`. -/
noncomputable def hamFlatPoly (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n * n)) R :=
  cycleCoverFlatPoly R n 1

/-- Evaluating `fermionantPoly R k n` at a matrix `M` recovers `fermionant k M`. -/
theorem eval_fermionantPoly {R : Type*} [CommRing R] (k : R) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (Function.uncurry M) (fermionantPoly R k n) = fermionant k M := by
  unfold fermionantPoly
  rw [map_fermionant, MvPolynomial.eval_C]
  congr 1
  ext i j
  simp [genericMatrix, Function.uncurry]

/-- Evaluating `fermionantFlatPoly R k n` at `flatMat M` recovers `fermionant k M`. -/
theorem eval_fermionantFlatPoly {R : Type} [CommRing R] (k : R) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (flatMat M) (fermionantFlatPoly R k n) = fermionant k M := by
  unfold fermionantFlatPoly
  rw [map_fermionant, MvPolynomial.eval_C]
  congr 1
  ext i j
  simp [genericFlatMatrix]

/-- Formal polynomial identity `fermionantPoly R 0 n = 0` for `n ≥ 1`. -/
theorem fermionantPoly_zero (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    fermionantPoly R 0 n = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [fermionantPoly] using fermionant_zero (genericMatrix R n)

/-- Formal polynomial identity `fermionantFlatPoly R 0 n = 0` for `n ≥ 1`. -/
theorem fermionantFlatPoly_zero (R : Type) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    fermionantFlatPoly R 0 n = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [fermionantFlatPoly] using fermionant_zero (genericFlatMatrix R n)

/-- Formal polynomial identity `fermionantPoly R 1 n = detPoly R n`. -/
theorem fermionantPoly_one (R : Type*) [CommRing R] (n : ℕ) :
    fermionantPoly R 1 n = detPoly R n := by
  simpa [fermionantPoly, detPoly] using fermionant_one (genericMatrix R n)

/-- Formal polynomial identity `fermionantFlatPoly R 1 n = detFlatPoly R n`. -/
theorem fermionantFlatPoly_one (R : Type) [CommRing R] (n : ℕ) :
    fermionantFlatPoly R 1 n = detFlatPoly R n := by
  simpa [fermionantFlatPoly, detFlatPoly] using fermionant_one (genericFlatMatrix R n)

/-- Formal polynomial identity `fermionantPoly R (-1) n = (-1)^n * permPoly R n`. -/
theorem fermionantPoly_neg_one (R : Type*) [CommRing R] (n : ℕ) :
    fermionantPoly R (-1) n = (-1 : MvPolynomial (Fin n × Fin n) R) ^ n * permPoly R n := by
  simpa [fermionantPoly, permPoly] using fermionant_neg_one (genericMatrix R n)

/-- Formal polynomial identity `fermionantFlatPoly R (-1) n = (-1)^n * permFlatPoly R n`. -/
theorem fermionantFlatPoly_neg_one (R : Type) [CommRing R] (n : ℕ) :
    fermionantFlatPoly R (-1) n = (-1 : MvPolynomial (Fin (n * n)) R) ^ n * permFlatPoly R n := by
  simpa [fermionantFlatPoly, permFlatPoly] using fermionant_neg_one (genericFlatMatrix R n)

/-- Decomposition of `fermionantPoly R k n` into cycle-cover strata `c_m` (`m = 1, ..., n`) for
`n ≥ 1`. -/
theorem fermionantPoly_eq_sum_cycleCoverCoeff (R : Type*) [CommRing R] (k : R) {n : ℕ}
    (hn : 1 ≤ n) :
    fermionantPoly R k n =
      (-1 : MvPolynomial (Fin n × Fin n) R) ^ n *
        ∑ m : Fin n, (-MvPolynomial.C k) ^ (m.val + 1) * cycleCoverCoeff R n (m.val + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold fermionantPoly fermionant rawFermionant cycleCoverCoeff
  simp only [Fintype.card_fin]
  congr 1
  let f : Equiv.Perm (Fin n) → Fin n := fun π =>
    ⟨numCycles π - 1, by
      have hpos := numCycles_pos π
      have hle := numCycles_le_card π
      simp only [Fintype.card_fin] at hle
      omega⟩
  have hfiber : ∀ m : Fin n,
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => f π = m) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin n) => numCycles π = m.val + 1) := by
    intro m
    ext π
    have hpos := numCycles_pos π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hfiber m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hc : numCycles π = m.val + 1 := (Finset.mem_filter.mp hπ).2
  simp [hc, genericMatrix]

/-- Decomposition of `permPoly R n` as the sum of all cycle-cover strata `∑_{m=1}^n c_m` for
`n ≥ 1`. -/
theorem permPoly_eq_sum_cycleCoverCoeff (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    permPoly R n = ∑ m : Fin n, cycleCoverCoeff R n (m.val + 1) := by
  have h := fermionantPoly_eq_sum_cycleCoverCoeff R (-1) hn
  rw [fermionantPoly_neg_one] at h
  have hmul := congrArg (fun p => (-1 : MvPolynomial (Fin n × Fin n) R) ^ n * p) h
  have hsq : (-1 : MvPolynomial (Fin n × Fin n) R) ^ n *
      (-1 : MvPolynomial (Fin n × Fin n) R) ^ n = 1 := by
    rw [← mul_pow]
    simp
  simp only [← mul_assoc, hsq, one_mul, map_neg, map_one, neg_neg, one_pow] at hmul
  exact hmul

/-- Decomposition of `permFlatPoly R n` as the sum of flattened cycle-cover strata
`∑_{m=1}^n cycleCoverFlatPoly R n m` for `n ≥ 1`. -/
theorem permFlatPoly_eq_sum_cycleCoverFlatPoly (R : Type) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    permFlatPoly R n = ∑ m : Fin n, cycleCoverFlatPoly R n (m.val + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold permFlatPoly Matrix.permanent cycleCoverFlatPoly
  let f : Equiv.Perm (Fin n) → Fin n := fun π =>
    ⟨numCycles π - 1, by
      have hpos := numCycles_pos π
      have hle := numCycles_le_card π
      simp only [Fintype.card_fin] at hle
      omega⟩
  have hrev : ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, genericFlatMatrix R n (σ i) i =
      ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (π i)) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π => ?_
    refine Fintype.prod_equiv π _ _ fun i => ?_
    simp [genericFlatMatrix]
  rw [hrev, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfiber : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => f π = m) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => numCycles π = m.val + 1) := by
    ext π
    have hpos := numCycles_pos π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
    omega
  rw [hfiber]

/-- `Ferm_0 ∈ VP`: for `n ≥ 1`, `fermionantFlatPoly R 0 n` is computed by a single-gate constant
circuit of degree `0`. -/
theorem fermionant_zero_hasAlgCircuitSize (R : Type) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    HasAlgCircuitSize R (n * n) (fermionantFlatPoly R 0 n) 1 0 := by
  rw [fermionantFlatPoly_zero R hn]
  have h := (ArithCirc.const (F := R) (n := n * n) 0).hasAlgCircuitSize
  simpa [ArithCirc.toMvPoly, ArithCirc.evalRing, ArithCirc.size, ArithCirc.degree] using h

/-- `Ferm_1 ∈ VP`: over every commutative ring `R`, `fermionantFlatPoly R 1 n` is computed by
Bird's division-free determinant DAG `birdDetDAG R n` of gate size
`≤ 4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2` and syntactic degree `≤ n`. -/
theorem fermionant_one_hasAlgCircuitSize (R : Type) [CommRing R] (n : ℕ) :
    HasAlgCircuitSize R (n * n) (fermionantFlatPoly R 1 n)
      (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) n := by
  rw [fermionantFlatPoly_one R n]
  obtain ⟨hwf, hsz, hdeg, _⟩ := birdDetDAG_spec R n
  refine ⟨birdDetDAG R n, hwf, hsz, hdeg, ?_⟩
  exact birdDetDAG_toMvPoly R n

/-! ## Section 3: Characteristic-Free Zero-Black-Box `Ferm_k ∈ VNP` via Unique `(P, L, D, R)` Witness -/

/-- Concatenate an input variable vector `x : Fin m → S` and a `{0, 1}` witness assignment
`e : Fin w → Bool` into `Fin (m + w) → S`. -/
def vnpInputVec {S : Type*} [CommSemiring S] {m w : ℕ}
    (x : Fin m → S) (e : Fin w → Bool) : Fin (m + w) → S :=
  Fin.append x (fun j => if e j then 1 else 0)

/-- Evaluating `vnpInputVec` on a left index `Fin.castAdd w i` returns `x i`. -/
@[simp] theorem vnpInputVec_castAdd {S : Type*} [CommSemiring S] {m w : ℕ}
    (x : Fin m → S) (e : Fin w → Bool) (i : Fin m) :
    vnpInputVec x e (Fin.castAdd w i) = x i := by
  simp [vnpInputVec]

/-- Evaluating `vnpInputVec` on a right witness index `Fin.natAdd m j` returns `1` or `0`. -/
@[simp] theorem vnpInputVec_natAdd {S : Type*} [CommSemiring S] {m w : ℕ}
    (x : Fin m → S) (e : Fin w → Bool) (j : Fin w) :
    vnpInputVec x e (Fin.natAdd m j) = if e j then 1 else 0 := by
  simp [vnpInputVec]

/-- Valiant's `VNP` membership predicate (`HasVNPWitness`): `P ∈ MvPolynomial (Fin m) R` equals
the Boolean hypercube sum `∑ e : Fin w → Bool, C(x, e)` of a well-formed `ArithDAG R (m + w)`
of gate size `≤ S` and syntactic degree `≤ D`. -/
def HasVNPWitness (R : Type) [CommSemiring R] (m : ℕ)
    (P : MvPolynomial (Fin m) R) (w S D : ℕ) : Prop :=
  ∃ C : ArithDAG R (m + w),
    C.WellFormed ∧ C.size ≤ S ∧ C.degree ≤ D ∧
      (∑ e : Fin w → Bool, C.evalRing MvPolynomial.C (vnpInputVec MvPolynomial.X e)) = P

/-- Any `ArithCirc` witness immediately yields a `HasVNPWitness` certificate via `ArithCirc.toDAG`. -/
theorem hasVNPWitness_of_arithCirc {R : Type} [CommSemiring R] {m w S D : ℕ}
    {P : MvPolynomial (Fin m) R} (C : ArithCirc R (m + w))
    (hsz : C.size ≤ S) (hdeg : C.degree ≤ D)
    (hsum : (∑ e : Fin w → Bool, C.evalRing MvPolynomial.C (vnpInputVec MvPolynomial.X e)) = P) :
    HasVNPWitness R m P w S D := by
  obtain ⟨hwf, hdag_sz, hdag_deg, hpoly⟩ := C.toDAG_spec
  refine ⟨C.toDAG, hwf, hdag_sz ▸ hsz, hdag_deg ▸ hdeg, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let ev : MvPolynomial (Fin (m + w)) R →+* MvPolynomial (Fin m) R :=
    MvPolynomial.eval₂Hom MvPolynomial.C (vnpInputVec (MvPolynomial.X (R := R) (σ := Fin m)) e)
  have hmap := ArithDAG.map_evalRing C.toDAG ev MvPolynomial.C MvPolynomial.X
  have hcomp : ev.comp MvPolynomial.C = MvPolynomial.C := by
    ext c; simp [ev]
  have hx : (ev ∘ MvPolynomial.X) = vnpInputVec (MvPolynomial.X (R := R) (σ := Fin m)) e := by
    funext i; simp [ev]
  have hdag_ev : C.toDAG.evalRing MvPolynomial.C (vnpInputVec MvPolynomial.X e) =
      ev C.toDAG.toMvPoly := by
    simpa [ArithDAG.toMvPoly, hcomp, hx] using hmap.symm
  rw [hdag_ev, hpoly]
  clear hwf hdag_sz hdag_deg hpoly hmap hcomp hx hdag_ev hsum hsz hdeg
  induction C with
  | const c => simp [ArithCirc.toMvPoly, ArithCirc.evalRing, ev]
  | var i => simp [ArithCirc.toMvPoly, ArithCirc.evalRing, ev]
  | add a b iha ihb =>
      simp only [ArithCirc.toMvPoly, ArithCirc.evalRing, map_add] at iha ihb ⊢
      rw [iha, ihb]
  | mul a b iha ihb =>
      simp only [ArithCirc.toMvPoly, ArithCirc.evalRing, map_mul] at iha ihb ⊢
      rw [iha, ihb]

/-! ### Combinatorial Uniqueness of the `(P, L, D, R)` Cycle-Decomposition Witness -/

/-- The `(P, L, D, R)` witness predicate on `n × n` boolean matrices `P, L, D` and vector `R`:
`P` encodes a permutation `π`, `L` encodes canonical cycle leaders `ℓ(i) ≤ i`, `D` encodes
cycle step distances `d(i)` from `ℓ(i)`, and `R` marks exact cycle roots (`d(i) = 0 ∧ ℓ(i) = i`). -/
structure ValidPLDR (n : ℕ) (P L D : Fin n → Fin n → Bool) (R : Fin n → Bool) : Prop where
  rowP_oneHot : ∀ i : Fin n, ∃! j : Fin n, P i j = true
  colP_oneHot : ∀ j : Fin n, ∃! i : Fin n, P i j = true
  rowL_oneHot : ∀ i : Fin n, ∃! a : Fin n, L i a = true
  rowL_le : ∀ i a : Fin n, i < a → L i a = false
  rowD_oneHot : ∀ i : Fin n, ∃! r : Fin n, D i r = true
  root_eq_dist0 : ∀ i : Fin n, R i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  root_eq_selfL : ∀ i : Fin n, R i = L i i
  edge_leader : ∀ i j : Fin n, P i j = true → ∀ a : Fin n, L i a = L j a
  edge_dist : ∀ i j : Fin n, P i j = true → R j = false →
    ∃ r : Fin (n - 1), D i ⟨r.val, by omega⟩ = true ∧ D j ⟨r.val + 1, by omega⟩ = true

/-- Step distance from `cycleLeader π i` to `i` along the cycle of `π`: the least `t : ℕ` with
`(π ^ t) (cycleLeader π i) = i`. -/
noncomputable def cycleDist {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := by
  classical
  exact Nat.find (sameCycle_iff_exists_nat.mp (cycleLeader_sameCycle π i).symm)

/-- `(π ^ (cycleDist π i)) (cycleLeader π i) = i`. -/
theorem pow_cycleDist_cycleLeader {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (π ^ (cycleDist π i)) (cycleLeader π i) = i := by
  classical
  exact Nat.find_spec (sameCycle_iff_exists_nat.mp (cycleLeader_sameCycle π i).symm)

/-- `cycleDist π i` is strictly less than `n` whenever `i : Fin n`. -/
theorem cycleDist_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleDist π i < n := by
  classical
  set d := cycleDist π i
  set a := cycleLeader π i
  by_contra hge
  have hle : n ≤ d := Nat.le_of_not_lt hge
  let f : Fin (n + 1) → Fin n := fun t => (π ^ t.val) a
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨t₁, t₂, hfeq, hne⟩ := hnotinj
  wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
  · exact this t₂ t₁ hfeq.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h => hne (Fin.ext h.symm)))
  have hdiff_pos : 0 < t₂.val - t₁.val := by omega
  have hdiff_le : t₂.val - t₁.val ≤ d := by omega
  have hper : (π ^ (t₂.val - t₁.val)) a = a := by
    apply (π ^ t₁.val).injective
    calc
      (π ^ t₁.val) ((π ^ (t₂.val - t₁.val)) a) = (π ^ (t₁.val + (t₂.val - t₁.val))) a := by
        rw [pow_add]; rfl
      _ = (π ^ t₂.val) a := by rw [Nat.add_sub_of_le (le_of_lt hlt)]
      _ = (π ^ t₁.val) a := hfeq.symm
  have hsmaller : (π ^ (d - (t₂.val - t₁.val))) a = i := by
    calc
      (π ^ (d - (t₂.val - t₁.val))) a
          = (π ^ (d - (t₂.val - t₁.val))) ((π ^ (t₂.val - t₁.val)) a) := by rw [hper]
      _ = (π ^ (d - (t₂.val - t₁.val) + (t₂.val - t₁.val))) a := by rw [pow_add]; rfl
      _ = (π ^ d) a := by rw [Nat.sub_add_cancel hdiff_le]
      _ = i := pow_cycleDist_cycleLeader π i
  exact Nat.find_min (sameCycle_iff_exists_nat.mp (cycleLeader_sameCycle π i).symm)
    (show d - (t₂.val - t₁.val) < d by omega) hsmaller

/-- `cycleDist π i = 0` iff `cycleLeader π i = i`. -/
theorem cycleDist_eq_zero_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleDist π i = 0 ↔ cycleLeader π i = i := by
  classical
  constructor
  · intro h
    have hs := pow_cycleDist_cycleLeader π i
    rw [h, pow_zero] at hs
    exact hs
  · intro h
    have hle : cycleDist π i ≤ 0 :=
      Nat.find_min' (sameCycle_iff_exists_nat.mp (cycleLeader_sameCycle π i).symm) (by simpa using h)
    omega

/-- When `π i` is not its own cycle leader, `cycleDist π (π i) = cycleDist π i + 1`. -/
theorem cycleDist_apply_of_ne_leader {n : ℕ} (π : Equiv.Perm (Fin n)) {i : Fin n}
    (h : cycleLeader π (π i) ≠ π i) :
    cycleDist π (π i) = cycleDist π i + 1 := by
  classical
  have hlead : cycleLeader π (π i) = cycleLeader π i :=
    cycleLeader_eq_of_sameCycle π ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl π i))
  have hne0 : cycleDist π (π i) ≠ 0 := by
    intro hz
    exact h ((cycleDist_eq_zero_iff π (π i)).mp hz)
  have hle1 : cycleDist π (π i) ≤ cycleDist π i + 1 := by
    refine Nat.find_min' (sameCycle_iff_exists_nat.mp (cycleLeader_sameCycle π (π i)).symm) ?_
    rw [hlead, pow_succ', Equiv.Perm.mul_apply, pow_cycleDist_cycleLeader π i]
  have hle2 : cycleDist π i ≤ cycleDist π (π i) - 1 := by
    refine Nat.find_min' (sameCycle_iff_exists_nat.mp (cycleLeader_sameCycle π i).symm) ?_
    apply π.injective
    have hs := pow_cycleDist_cycleLeader π (π i)
    rw [hlead] at hs
    have hpos : 1 ≤ cycleDist π (π i) := Nat.pos_of_ne_zero hne0
    calc
      π ((π ^ (cycleDist π (π i) - 1)) (cycleLeader π i))
          = (π ^ (cycleDist π (π i) - 1 + 1)) (cycleLeader π i) := by rw [pow_succ']; rfl
      _ = (π ^ (cycleDist π (π i))) (cycleLeader π i) := by rw [Nat.sub_add_cancel hpos]
      _ = π i := hs
  omega

/-- Canonical `P` array of a permutation `π : Equiv.Perm (Fin n)`. -/
def canonP {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Bool := decide (π i = j)

/-- Canonical `L` array of a permutation `π : Equiv.Perm (Fin n)`. -/
noncomputable def canonL {n : ℕ} (π : Equiv.Perm (Fin n)) (i a : Fin n) : Bool :=
  letI := Classical.decEq (Fin n)
  decide (cycleLeader π i = a)

/-- Canonical `D` array of a permutation `π : Equiv.Perm (Fin n)`. -/
noncomputable def canonD {n : ℕ} (π : Equiv.Perm (Fin n)) (i r : Fin n) : Bool :=
  decide (cycleDist π i = r.val)

/-- Canonical `R` vector of a permutation `π : Equiv.Perm (Fin n)`. -/
noncomputable def canonR {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Bool :=
  decide (cycleLeader π i = i)

/-- Every permutation `π : Equiv.Perm (Fin n)` satisfies `ValidPLDR` via its canonical
`(canonP π, canonL π, canonD π, canonR π)` tuple. -/
theorem validPLDR_canon {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ValidPLDR n (canonP π) (canonL π) (canonD π) (canonR π) where
  rowP_oneHot i := ⟨π i, by simp [canonP], fun j hj => by
    have h : π i = j := by simpa [canonP] using hj
    exact h.symm⟩
  colP_oneHot j := ⟨π.symm j, by simp [canonP], fun i hi => by
    have h : π i = j := by simpa [canonP] using hi
    exact (Equiv.eq_symm_apply π).mpr h⟩
  rowL_oneHot i := ⟨cycleLeader π i, by simp [canonL], fun a ha => by
    have h : cycleLeader π i = a := by simpa [canonL] using ha
    exact h.symm⟩
  rowL_le i a hlt := by
    simp only [canonL, decide_eq_false_iff_not]
    exact ne_of_lt (lt_of_le_of_lt (cycleLeader_le_self π i) hlt)
  rowD_oneHot i := ⟨⟨cycleDist π i, cycleDist_lt π i⟩, by simp [canonD], fun r hr => by
    have h : cycleDist π i = r.val := by simpa [canonD] using hr
    exact Fin.ext h.symm⟩
  root_eq_dist0 i := by
    simp only [canonR, canonD, decide_eq_decide]
    exact (cycleDist_eq_zero_iff π i).symm
  root_eq_selfL i := by simp [canonR, canonL]
  edge_leader i j hij a := by
    have hj : π i = j := by simpa [canonP] using hij
    subst hj
    have hlead : cycleLeader π (π i) = cycleLeader π i :=
      cycleLeader_eq_of_sameCycle π ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl π i))
    simp [canonL, hlead]
  edge_dist i j hij hRj := by
    have hj : π i = j := by simpa [canonP] using hij
    subst hj
    have hne : cycleLeader π (π i) ≠ π i := by simpa [canonR] using hRj
    have hstep := cycleDist_apply_of_ne_leader π hne
    have hlt := cycleDist_lt π (π i)
    refine ⟨⟨cycleDist π i, by omega⟩, by simp [canonD], by simp [canonD, hstep]⟩

/-- **Witness Uniqueness Theorem:** every tuple `(P, L, D, R)` satisfying `ValidPLDR n` is the
canonical tuple of a unique permutation `π : Equiv.Perm (Fin n)`. -/
theorem validPLDR_unique {n : ℕ} {P L D : Fin n → Fin n → Bool} {R : Fin n → Bool}
    (h : ValidPLDR n P L D R) :
    ∃! π : Equiv.Perm (Fin n),
      P = canonP π ∧ L = canonL π ∧ D = canonD π ∧ R = canonR π := by
  classical
  -- Extract the bijection `π` from `P`.
  let f : Fin n → Fin n := fun i => Classical.choose (h.rowP_oneHot i)
  have hf_true : ∀ i, P i (f i) = true := fun i => (Classical.choose_spec (h.rowP_oneHot i)).1
  have hf_uniq : ∀ i j, P i j = true → j = f i :=
    fun i j hij => (Classical.choose_spec (h.rowP_oneHot i)).2 j hij
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    obtain ⟨u, _, hu⟩ := h.colP_oneHot (f i₁)
    have h1 := hu i₁ (hf_true i₁)
    have h2 := hu i₂ (heq ▸ hf_true i₂)
    exact h1.trans h2.symm
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hP : P = canonP π := by
    funext i j
    simp only [canonP]
    change P i j = decide (f i = j)
    by_cases hij : f i = j
    · subst hij; simp [hf_true i]
    · simp only [hij, decide_false]
      cases hPij : P i j with
      | false => rfl
      | true => exact absurd (hf_uniq i j hPij).symm hij
  -- Extract the leader function `ℓ` and distance function `d`.
  let ℓ : Fin n → Fin n := fun i => Classical.choose (h.rowL_oneHot i)
  have hℓ_true : ∀ i, L i (ℓ i) = true := fun i => (Classical.choose_spec (h.rowL_oneHot i)).1
  have hℓ_uniq : ∀ i a, L i a = true → a = ℓ i :=
    fun i a hia => (Classical.choose_spec (h.rowL_oneHot i)).2 a hia
  have hℓ_le : ∀ i, ℓ i ≤ i := by
    intro i
    by_contra hgt
    have hlt : i < ℓ i := lt_of_not_ge hgt
    have hf := h.rowL_le i (ℓ i) hlt
    rw [hℓ_true i] at hf
    cases hf
  have hℓ_step : ∀ i, ℓ (π i) = ℓ i := by
    intro i
    have hPii : P i (π i) = true := by rw [hP]; simp [canonP]
    have heq := h.edge_leader i (π i) hPii (ℓ i)
    rw [hℓ_true i] at heq
    exact (hℓ_uniq (π i) (ℓ i) heq.symm).symm
  have hℓ_same : ∀ {i j}, π.SameCycle i j → ℓ j = ℓ i := by
    intro i j hsc
    obtain ⟨k, rfl⟩ := sameCycle_iff_exists_nat.mp hsc
    clear hsc
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hℓ_step, ih]
  let d : Fin n → Fin n := fun i => Classical.choose (h.rowD_oneHot i)
  have hd_true : ∀ i, D i (d i) = true := fun i => (Classical.choose_spec (h.rowD_oneHot i)).1
  have hd_uniq : ∀ i r, D i r = true → r = d i :=
    fun i r hir => (Classical.choose_spec (h.rowD_oneHot i)).2 r hir
  have hR_iff_d0 : ∀ i, R i = true ↔ (d i).val = 0 := by
    intro i
    rw [h.root_eq_dist0 i]
    constructor
    · intro h0
      exact congrArg Fin.val (hd_uniq i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ h0).symm
    · intro h0
      have hEq : d i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := Fin.ext h0
      rw [← hEq]
      exact hd_true i
  have hR_iff_selfL : ∀ i, R i = true ↔ ℓ i = i := by
    intro i
    rw [h.root_eq_selfL i]
    constructor
    · intro hEq; exact (hℓ_uniq i i hEq).symm
    · intro hEq; simpa [hEq] using hℓ_true i
  have hd_step : ∀ i, R (π i) = false → (d (π i)).val = (d i).val + 1 := by
    intro i hRfalse
    have hPii : P i (π i) = true := by rw [hP]; simp [canonP]
    obtain ⟨r, hr1, hr2⟩ := h.edge_dist i (π i) hPii hRfalse
    have h1 := congrArg Fin.val (hd_uniq i _ hr1)
    have h2 := congrArg Fin.val (hd_uniq (π i) _ hr2)
    dsimp only at h1 h2
    omega
  -- Every cycle contains at least one root (otherwise take a vertex maximizing `d`).
  have hex_root : ∀ i : Fin n, ∃ r : Fin n, π.SameCycle i r ∧ R r = true := by
    intro i
    let C : Finset (Fin n) := Finset.univ.filter (fun j => π.SameCycle i j)
    have hCne : C.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩⟩
    obtain ⟨x, hxC, hxmax⟩ := C.exists_max_image (fun j => (d j).val) hCne
    have hxsc : π.SameCycle i x := (Finset.mem_filter.mp hxC).2
    have hπxC : π x ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Equiv.Perm.sameCycle_apply_right).mpr hxsc⟩
    refine ⟨π x, (Equiv.Perm.sameCycle_apply_right).mpr hxsc, ?_⟩
    cases hRx : R (π x) with
    | true => rfl
    | false =>
        have hinc := hd_step x hRx
        have hle := hxmax (π x) hπxC
        omega
  -- Any root `r` in the cycle of `i` must equal `cycleLeader π i`, pinning `ℓ`, `R`, and `d`!
  have hℓ_eq : ∀ i, ℓ i = cycleLeader π i := by
    intro i
    obtain ⟨r, hir, hRr⟩ := hex_root i
    have hℓr : ℓ r = r := (hR_iff_selfL r).mp hRr
    have hr_ge : cycleLeader π i ≤ r := cycleLeader_le_of_sameCycle π hir
    have hr_le : r ≤ cycleLeader π i := by
      have h1 : ℓ (cycleLeader π i) = ℓ r := hℓ_same (hir.symm.trans (cycleLeader_sameCycle π i))
      rw [hℓr] at h1
      rw [← h1]
      exact hℓ_le (cycleLeader π i)
    have hr_eq : r = cycleLeader π i := le_antisymm hr_le hr_ge
    calc
      ℓ i = ℓ r := (hℓ_same hir).symm
      _ = r := hℓr
      _ = cycleLeader π i := hr_eq
  have hL : L = canonL π := by
    funext i a
    simp only [canonL]
    rw [← hℓ_eq i]
    by_cases hia : ℓ i = a
    · subst hia; simp [hℓ_true i]
    · simp only [hia, decide_false]
      cases hLia : L i a with
      | false => rfl
      | true => exact absurd (hℓ_uniq i a hLia).symm hia
  have hR : R = canonR π := by
    funext i
    simp only [canonR, ← hℓ_eq i]
    cases hRi : R i with
    | true => simp [(hR_iff_selfL i).mp hRi]
    | false =>
        simp only [Bool.false_eq, decide_eq_false_iff_not]
        intro hEq
        have hT := (hR_iff_selfL i).mpr hEq
        rw [hRi] at hT
        cases hT
  -- Now prove `(d i).val = cycleDist π i` by induction on `cycleDist π i`.
  have hd_eq : ∀ i, (d i).val = cycleDist π i := by
    have hgen : ∀ t : ℕ, ∀ i : Fin n, cycleDist π i = t → (d i).val = t := by
      intro t
      induction t with
      | zero =>
          intro i h0
          have hlead : cycleLeader π i = i := (cycleDist_eq_zero_iff π i).mp h0
          have hRi : R i = true := by rw [hR]; simpa [canonR] using hlead
          exact (hR_iff_d0 i).mp hRi
      | succ t ih =>
          intro i ht
          have hne : cycleLeader π i ≠ i := by
            intro hlead
            have hz := (cycleDist_eq_zero_iff π i).mpr hlead
            omega
          let prev : Fin n := π.symm i
          have hprev_apply : π prev = i := Equiv.apply_symm_apply π i
          have hstep_cd : cycleDist π (π prev) = cycleDist π prev + 1 :=
            cycleDist_apply_of_ne_leader π (by simpa [hprev_apply] using hne)
          rw [hprev_apply] at hstep_cd
          have hprev_cd : cycleDist π prev = t := by omega
          have hRfalse : R (π prev) = false := by
            rw [hprev_apply, hR]
            simpa [canonR] using hne
          have hstep_d := hd_step prev hRfalse
          rw [hprev_apply] at hstep_d
          rw [hstep_d, ih prev hprev_cd]
    intro i
    exact hgen (cycleDist π i) i rfl
  have hD : D = canonD π := by
    funext i r
    simp only [canonD, ← hd_eq i]
    by_cases hir : (d i).val = r.val
    · have hEq : d i = r := Fin.ext hir
      subst hEq
      simp [hd_true i]
    · simp only [hir, decide_false]
      cases hDir : D i r with
      | false => rfl
      | true => exact absurd (congrArg Fin.val (hd_uniq i r hDir).symm) hir
  refine ⟨π, ⟨hP, hL, hD, hR⟩, ?_⟩
  rintro τ ⟨hPτ, _, _, _⟩
  apply Equiv.ext
  intro i
  have h1 : P i (τ i) = true := by rw [hPτ]; simp [canonP]
  rw [hP] at h1
  exact (by simpa [canonP] using h1 : π i = τ i).symm

/-! ### Explicit `ArithCirc` Verifier Compilation for `(P, L, D, R)` -/

/-- Sum a list of arithmetic formulas. -/
def circSumList {R : Type} [CommRing R] {N : ℕ} : List (ArithCirc R N) → ArithCirc R N
  | [] => .const 0
  | [c] => c
  | c :: cs => .add c (circSumList cs)

/-- Product of a list of arithmetic formulas. -/
def circProdList {R : Type} [CommRing R] {N : ℕ} : List (ArithCirc R N) → ArithCirc R N
  | [] => .const 1
  | [c] => c
  | c :: cs => .mul c (circProdList cs)

/-- `circSumList` evaluates to the sum of evaluations of its elements. -/
theorem evalRing_circSumList {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (x : Fin N → S) (cs : List (ArithCirc R N)) :
    (circSumList cs).evalRing φ x = (cs.map (fun c => c.evalRing φ x)).sum := by
  induction cs with
  | nil => simp [circSumList, ArithCirc.evalRing]
  | cons c cs ih =>
      cases cs with
      | nil => simp [circSumList]
      | cons c' cs' =>
          simp only [circSumList, ArithCirc.evalRing, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]

/-- `circProdList` evaluates to the product of evaluations of its elements. -/
theorem evalRing_circProdList {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (x : Fin N → S) (cs : List (ArithCirc R N)) :
    (circProdList cs).evalRing φ x = (cs.map (fun c => c.evalRing φ x)).prod := by
  induction cs with
  | nil => simp [circProdList, ArithCirc.evalRing]
  | cons c cs ih =>
      cases cs with
      | nil => simp [circProdList]
      | cons c' cs' =>
          simp only [circProdList, ArithCirc.evalRing, List.map_cons, List.prod_cons] at ih ⊢
          rw [ih]

/-- Size bound for `circSumList`: `(circSumList cs).size ≤ (cs.map ArithCirc.size).sum + cs.length + 1`. -/
theorem size_circSumList_le {R : Type} [CommRing R] {N : ℕ} (cs : List (ArithCirc R N)) :
    (circSumList cs).size ≤ (cs.map ArithCirc.size).sum + cs.length + 1 := by
  induction cs with
  | nil => simp [circSumList, ArithCirc.size]
  | cons c cs ih =>
      cases cs with
      | nil => simp [circSumList]; omega
      | cons c' cs' =>
          simp only [circSumList, ArithCirc.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
          omega

/-- Size bound for `circProdList`: `(circProdList cs).size ≤ (cs.map ArithCirc.size).sum + cs.length + 1`. -/
theorem size_circProdList_le {R : Type} [CommRing R] {N : ℕ} (cs : List (ArithCirc R N)) :
    (circProdList cs).size ≤ (cs.map ArithCirc.size).sum + cs.length + 1 := by
  induction cs with
  | nil => simp [circProdList, ArithCirc.size]
  | cons c cs ih =>
      cases cs with
      | nil => simp [circProdList]; omega
      | cons c' cs' =>
          simp only [circProdList, ArithCirc.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
          omega

/-- Degree bound for `circSumList`: if every element has degree `≤ d`, so does `circSumList cs`. -/
theorem degree_circSumList_le {R : Type} [CommRing R] {N : ℕ} {cs : List (ArithCirc R N)} {d : ℕ}
    (h : ∀ c ∈ cs, c.degree ≤ d) : (circSumList cs).degree ≤ d := by
  induction cs with
  | nil => simp [circSumList, ArithCirc.degree]
  | cons c cs ih =>
      cases cs with
      | nil => exact h c (List.mem_cons_self ..)
      | cons c' cs' =>
          simp only [circSumList, ArithCirc.degree]
          exact max_le (h c (List.mem_cons_self ..))
            (ih (fun x hx => h x (List.mem_cons_of_mem c hx)))

/-- Degree bound for `circProdList`: `(circProdList cs).degree ≤ (cs.map ArithCirc.degree).sum`. -/
theorem degree_circProdList_le {R : Type} [CommRing R] {N : ℕ} (cs : List (ArithCirc R N)) :
    (circProdList cs).degree ≤ (cs.map ArithCirc.degree).sum := by
  induction cs with
  | nil => simp [circProdList, ArithCirc.degree]
  | cons c cs ih =>
      cases cs with
      | nil => simp [circProdList]
      | cons c' cs' =>
          simp only [circProdList, ArithCirc.degree, List.map_cons, List.sum_cons] at ih ⊢
          omega

/-- Helper upper bound on list sum of bounded natural numbers. -/
private theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      have hm : (l.length + 1) * B = l.length * B + B := by ring
      omega

/-- Arithmetic formula computing `1 - c` over a commutative ring `R`. -/
def circNot {R : Type} [CommRing R] {N : ℕ} (c : ArithCirc R N) : ArithCirc R N :=
  .add (.const 1) (.mul (.const (-1)) c)

/-- Evaluation of `circNot c` equals `1 - c.evalRing φ x`. -/
@[simp] theorem evalRing_circNot {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (x : Fin N → S) (c : ArithCirc R N) :
    (circNot c).evalRing φ x = 1 - c.evalRing φ x := by
  simp [circNot, ArithCirc.evalRing, sub_eq_add_neg]

/-- Syntactic size of `circNot c`. -/
@[simp] theorem size_circNot {R : Type} [CommRing R] {N : ℕ} (c : ArithCirc R N) :
    (circNot c).size = c.size + 4 := by
  simp [circNot, ArithCirc.size]; omega

/-- Syntactic degree of `circNot c`. -/
@[simp] theorem degree_circNot {R : Type} [CommRing R] {N : ℕ} (c : ArithCirc R N) :
    (circNot c).degree = c.degree := by
  simp [circNot, ArithCirc.degree]

/-- Characteristic-free equality indicator `a * b + (1 - a) * (1 - b)` for `{0, 1}` variables. -/
def circEqBool {R : Type} [CommRing R] {N : ℕ} (a b : ArithCirc R N) : ArithCirc R N :=
  .add (.mul a b) (.mul (circNot a) (circNot b))

/-- On `{0, 1}` inputs, `circEqBool` evaluates to `1` iff the two booleans are equal, else `0`. -/
theorem evalRing_circEqBool_bool {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (φ : R →+* S) (x : Fin N → S) (a b : ArithCirc R N) (ba bb : Bool)
    (ha : a.evalRing φ x = if ba then 1 else 0)
    (hb : b.evalRing φ x = if bb then 1 else 0) :
    (circEqBool a b).evalRing φ x = if ba = bb then 1 else 0 := by
  simp only [circEqBool, ArithCirc.evalRing, evalRing_circNot, ha, hb]
  cases ba <;> cases bb <;> simp

/-- Characteristic-free `OneHot` formula `∑ j, v j * ∏_{j' ≠ j} (1 - v j')` over `Fin n`. -/
def circOneHot {R : Type} [CommRing R] {N n : ℕ} (v : Fin n → ArithCirc R N) : ArithCirc R N :=
  circSumList ((List.finRange n).map fun j =>
    .mul (v j) (circProdList (((List.finRange n).filter (fun j' => decide (j' ≠ j))).map
      fun j' => circNot (v j'))))

/-- On `{0, 1}` boolean vectors, `circOneHot` evaluates to `1` iff `∃! j, b j = true`, else `0`,
over **every** commutative ring `R`. -/
theorem evalRing_circOneHot_bool {R S : Type} [CommRing R] [CommRing S] {N n : ℕ}
    (φ : R →+* S) (x : Fin N → S) (v : Fin n → ArithCirc R N) (b : Fin n → Bool)
    (hv : ∀ j, (v j).evalRing φ x = if b j then 1 else 0) :
    (circOneHot v).evalRing φ x =
      letI := Classical.dec (∃! j : Fin n, b j = true)
      if ∃! j : Fin n, b j = true then 1 else 0 := by
  classical
  unfold circOneHot
  rw [evalRing_circSumList, List.map_map]
  have hsum : (List.map ((fun c => ArithCirc.evalRing φ x c) ∘ fun j =>
        ArithCirc.mul (v j) (circProdList (((List.finRange n).filter (fun j' => decide (j' ≠ j))).map
          fun j' => circNot (v j')))) (List.finRange n)).sum =
      ∑ j : Fin n,
        (if b j then (1 : S) else 0) *
          ∏ j' ∈ Finset.univ.filter (fun j' => j' ≠ j), (1 - if b j' then (1 : S) else 0) := by
    rw [← Fin.sum_univ_def]
    congr 1
    funext j
    simp only [Function.comp_apply, ArithCirc.evalRing, hv j, evalRing_circProdList,
      List.map_map]
    congr 1
    have hnodup : ((List.finRange n).filter (fun j' => decide (j' ≠ j))).Nodup :=
      (List.nodup_finRange n).filter _
    have htoFinset : ((List.finRange n).filter (fun j' => decide (j' ≠ j))).toFinset =
        Finset.univ.filter (fun j' => j' ≠ j) := by
      ext j'
      simp
    rw [← htoFinset, ← List.prod_toFinset _ hnodup]
    simp [evalRing_circNot, hv]
  rw [hsum]
  by_cases h1 : ∃! j : Fin n, b j = true
  · simp only [h1, ↓reduceIte]
    obtain ⟨j₀, hj₀, huniq⟩ := h1
    rw [Finset.sum_eq_single j₀]
    · simp only [hj₀, ↓reduceIte, one_mul]
      refine Finset.prod_eq_one fun j' hj' => ?_
      have hne : j' ≠ j₀ := (Finset.mem_filter.mp hj').2
      have hf : b j' = false := by
        cases hbj' : b j' with
        | false => rfl
        | true => exact absurd (huniq j' hbj') hne
      simp [hf]
    · intro j _ hne
      have hf : b j = false := by
        cases hbj : b j with
        | false => rfl
        | true => exact absurd (huniq j hbj) hne
      simp [hf]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  · simp only [h1, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    cases hbj : b j with
    | false => simp
    | true =>
        have hex : ∃ j', j' ≠ j ∧ b j' = true := by
          by_contra hno
          push Not at hno
          apply h1
          refine ⟨j, hbj, fun j' hj' => ?_⟩
          by_contra hne
          have hf := hno j' hne
          rw [hj'] at hf
          exact hf rfl
        obtain ⟨j', hne, hbj'⟩ := hex
        simp only [↓reduceIte, one_mul]
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hne⟩) ?_
        simp [hbj']

/-- Size bound for `circOneHot` when every variable formula has size `1`. -/
theorem size_circOneHot_var_le {R : Type} [CommRing R] {N n : ℕ} (v : Fin n → ArithCirc R N)
    (hv : ∀ j, (v j).size = 1) :
    (circOneHot v).size ≤ 6 * n * n + 4 * n + 1 := by
  unfold circOneHot
  have h1 := size_circSumList_le ((List.finRange n).map fun j =>
    ArithCirc.mul (v j) (circProdList (((List.finRange n).filter (fun j' => decide (j' ≠ j))).map
      fun j' => circNot (v j'))))
  have hlen : ((List.finRange n).map fun j =>
      ArithCirc.mul (v j) (circProdList (((List.finRange n).filter (fun j' => decide (j' ≠ j))).map
        fun j' => circNot (v j')))).length = n := by simp
  have hterm : ∀ c ∈ ((List.finRange n).map fun j =>
      ArithCirc.mul (v j) (circProdList (((List.finRange n).filter (fun j' => decide (j' ≠ j))).map
        fun j' => circNot (v j')))),
      c.size ≤ 6 * n + 3 := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨j, _, rfl⟩ := hc
    simp only [ArithCirc.size, hv j]
    set fl := (List.finRange n).filter (fun j' => decide (j' ≠ j))
    have hfl_le : fl.length ≤ n := by
      have h := List.length_filter_le (fun j' : Fin n => decide (j' ≠ j)) (List.finRange n)
      rw [List.length_finRange] at h
      exact h
    have hp := size_circProdList_le (fl.map fun j' => circNot (v j'))
    have hsum_fl : ((fl.map fun j' => circNot (v j')).map ArithCirc.size).sum ≤ fl.length * 5 := by
      have hm := list_sum_map_le (fl.map fun j' => circNot (v j')) ArithCirc.size 5 (by
        intro d hd
        rw [List.mem_map] at hd
        obtain ⟨j', _, rfl⟩ := hd
        simp [hv j'])
      simpa using hm
    simp only [List.length_map] at hp
    omega
  have hsum_all := list_sum_map_le _ ArithCirc.size (6 * n + 3) hterm
  rw [hlen] at h1 hsum_all
  have hexp : n * (6 * n + 3) + n + 1 = 6 * n * n + 4 * n + 1 := by ring
  omega

/-- Degree bound for `circOneHot` when every variable formula has degree `1`. -/
theorem degree_circOneHot_var_le {R : Type} [CommRing R] {N n : ℕ} (v : Fin n → ArithCirc R N)
    (hv : ∀ j, (v j).degree = 1) :
    (circOneHot v).degree ≤ n + 1 := by
  unfold circOneHot
  apply degree_circSumList_le
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨j, _, rfl⟩ := hc
  simp only [ArithCirc.degree, hv j]
  set fl := (List.finRange n).filter (fun j' => decide (j' ≠ j))
  have hfl_le : fl.length ≤ n := by
    have h := List.length_filter_le (fun j' : Fin n => decide (j' ≠ j)) (List.finRange n)
    rw [List.length_finRange] at h
    exact h
  have hp := degree_circProdList_le (fl.map fun j' => circNot (v j'))
  have hsum_fl : ((fl.map fun j' => circNot (v j')).map ArithCirc.degree).sum ≤ fl.length * 1 := by
    have hm := list_sum_map_le (fl.map fun j' => circNot (v j')) ArithCirc.degree 1 (by
      intro d hd
      rw [List.mem_map] at hd
      obtain ⟨j', _, rfl⟩ := hd
      simp [hv j'])
    simpa using hm
  omega

/-- Witness bit-length `3 * n^2 + n` for `(P, L, D, R)`. -/
def fermVnpWitnessLen (n : ℕ) : ℕ := 3 * (n * n) + n

/-- Witness index for `P_{i, j}` inside `Fin (fermVnpWitnessLen n)`. -/
def idxP {n : ℕ} (i j : Fin n) : Fin (fermVnpWitnessLen n) :=
  ⟨i.val * n + j.val, by
    have h1 := (flatMatIdx i j).isLt
    dsimp only [flatMatIdx] at h1
    unfold fermVnpWitnessLen
    omega⟩

/-- Witness index for `L_{i, a}` inside `Fin (fermVnpWitnessLen n)`. -/
def idxL {n : ℕ} (i a : Fin n) : Fin (fermVnpWitnessLen n) :=
  ⟨n * n + (i.val * n + a.val), by
    have h1 := (flatMatIdx i a).isLt
    dsimp only [flatMatIdx] at h1
    unfold fermVnpWitnessLen
    omega⟩

/-- Witness index for `D_{i, r}` inside `Fin (fermVnpWitnessLen n)`. -/
def idxD {n : ℕ} (i r : Fin n) : Fin (fermVnpWitnessLen n) :=
  ⟨2 * (n * n) + (i.val * n + r.val), by
    have h1 := (flatMatIdx i r).isLt
    dsimp only [flatMatIdx] at h1
    unfold fermVnpWitnessLen
    omega⟩

/-- Witness index for `R_i` inside `Fin (fermVnpWitnessLen n)`. -/
def idxR {n : ℕ} (i : Fin n) : Fin (fermVnpWitnessLen n) :=
  ⟨3 * (n * n) + i.val, by
    have hi := i.isLt
    unfold fermVnpWitnessLen
    omega⟩

/-- Decode a flat witness assignment `e : Fin (fermVnpWitnessLen n) → Bool` into `(P, L, D, R)`. -/
def decodePLDR {n : ℕ} (e : Fin (fermVnpWitnessLen n) → Bool) :
    (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) × (Fin n → Bool) :=
  (fun i j => e (idxP i j), fun i a => e (idxL i a), fun i r => e (idxD i r), fun i => e (idxR i))

/-- Encode `(P, L, D, R)` into a flat witness assignment `Fin (fermVnpWitnessLen n) → Bool`. -/
def encodePLDR {n : ℕ} (P L D : Fin n → Fin n → Bool) (R : Fin n → Bool) :
    Fin (fermVnpWitnessLen n) → Bool :=
  match n with
  | 0 => fun idx => False.elim (by have := idx.isLt; unfold fermVnpWitnessLen at this; omega)
  | k + 1 => fun idx =>
      if h1 : idx.val < (k + 1) * (k + 1) then
        P ⟨idx.val / (k + 1), Nat.div_lt_of_lt_mul h1⟩
          ⟨idx.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      else if h2 : idx.val < 2 * ((k + 1) * (k + 1)) then
        let off := idx.val - (k + 1) * (k + 1)
        L ⟨off / (k + 1), Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨off % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      else if h3 : idx.val < 3 * ((k + 1) * (k + 1)) then
        let off := idx.val - 2 * ((k + 1) * (k + 1))
        D ⟨off / (k + 1), Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨off % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      else
        R ⟨idx.val - 3 * ((k + 1) * (k + 1)), by
          have := idx.isLt; unfold fermVnpWitnessLen at this; omega⟩

/-- `decodePLDR` is a left inverse of `encodePLDR`. -/
theorem decodePLDR_encodePLDR {n : ℕ} (P L D : Fin n → Fin n → Bool) (R : Fin n → Bool) :
    decodePLDR (encodePLDR P L D R) = (P, L, D, R) := by
  have hdiv : ∀ {k : ℕ} (i j : Fin (k + 1)), (i.val * (k + 1) + j.val) / (k + 1) = i.val := by
    intro k i j
    rw [Nat.mul_comm i.val (k + 1), Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt j.isLt,
      Nat.add_zero]
  have hmod : ∀ {k : ℕ} (i j : Fin (k + 1)), (i.val * (k + 1) + j.val) % (k + 1) = j.val := by
    intro k i j
    rw [Nat.mul_comm i.val (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  cases n with
  | zero =>
      refine Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (funext fun i => Fin.elim0 i)
        (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)))
  | succ k =>
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext i j
        have hlt : i.val * (k + 1) + j.val < (k + 1) * (k + 1) := (flatMatIdx i j).isLt
        simp only [decodePLDR, encodePLDR, idxP, hlt, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by first | exact hdiv i j | exact hmod i j)
      · funext i a
        have hlt0 : i.val * (k + 1) + a.val < (k + 1) * (k + 1) := (flatMatIdx i a).isLt
        have hlt1 : ¬ (k + 1) * (k + 1) + (i.val * (k + 1) + a.val) < (k + 1) * (k + 1) := by omega
        have hlt2 : (k + 1) * (k + 1) + (i.val * (k + 1) + a.val) < 2 * ((k + 1) * (k + 1)) := by omega
        simp only [decodePLDR, encodePLDR, idxL, hlt1, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
        congr 1 <;> exact Fin.ext (by first | exact hdiv i a | exact hmod i a)
      · funext i r
        have hlt0 : i.val * (k + 1) + r.val < (k + 1) * (k + 1) := (flatMatIdx i r).isLt
        have hlt1 : ¬ 2 * ((k + 1) * (k + 1)) + (i.val * (k + 1) + r.val) < (k + 1) * (k + 1) := by omega
        have hlt2 : ¬ 2 * ((k + 1) * (k + 1)) + (i.val * (k + 1) + r.val) < 2 * ((k + 1) * (k + 1)) := by omega
        have hlt3 : 2 * ((k + 1) * (k + 1)) + (i.val * (k + 1) + r.val) < 3 * ((k + 1) * (k + 1)) := by omega
        simp only [decodePLDR, encodePLDR, idxD, hlt1, hlt2, hlt3, ↓reduceDIte, Nat.add_sub_cancel_left]
        congr 1 <;> exact Fin.ext (by first | exact hdiv i r | exact hmod i r)
      · funext i
        have h1 : ¬ 3 * ((k + 1) * (k + 1)) + i.val < (k + 1) * (k + 1) := by omega
        have h2 : ¬ 3 * ((k + 1) * (k + 1)) + i.val < 2 * ((k + 1) * (k + 1)) := by omega
        have h3 : ¬ 3 * ((k + 1) * (k + 1)) + i.val < 3 * ((k + 1) * (k + 1)) := by omega
        simp only [decodePLDR, encodePLDR, idxR, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- `encodePLDR` is a left inverse of `decodePLDR`. -/
theorem encodePLDR_decodePLDR {n : ℕ} (e : Fin (fermVnpWitnessLen n) → Bool) :
    encodePLDR (decodePLDR e).1 (decodePLDR e).2.1 (decodePLDR e).2.2.1 (decodePLDR e).2.2.2 = e := by
  cases n with
  | zero =>
      funext idx
      exact False.elim (by have := idx.isLt; unfold fermVnpWitnessLen at this; omega)
  | succ k =>
      funext idx
      simp only [encodePLDR, decodePLDR]
      split_ifs with h1 h2 h3
      · congr 1; apply Fin.ext; dsimp only [idxP]
        have := Nat.div_add_mod idx.val (k + 1); rw [Nat.mul_comm] at this; exact this
      · congr 1; apply Fin.ext; dsimp only [idxL]
        have hdm := Nat.div_add_mod (idx.val - (k + 1) * (k + 1)) (k + 1)
        rw [Nat.mul_comm] at hdm; omega
      · congr 1; apply Fin.ext; dsimp only [idxD]
        have hdm := Nat.div_add_mod (idx.val - 2 * ((k + 1) * (k + 1))) (k + 1)
        rw [Nat.mul_comm] at hdm; omega
      · congr 1; apply Fin.ext; dsimp only [idxR]; omega

/-- Variable leaf referencing matrix entry `X_{i, j}` inside the VNP verifier circuit. -/
def varX {R : Type} {n : ℕ} (i j : Fin n) : ArithCirc R (n * n + fermVnpWitnessLen n) :=
  .var (Fin.castAdd (fermVnpWitnessLen n) (flatMatIdx i j))

/-- Variable leaf referencing witness bit `P_{i, j}`. -/
def varP {R : Type} {n : ℕ} (i j : Fin n) : ArithCirc R (n * n + fermVnpWitnessLen n) :=
  .var (Fin.natAdd (n * n) (idxP i j))

/-- Variable leaf referencing witness bit `L_{i, a}`. -/
def varL {R : Type} {n : ℕ} (i a : Fin n) : ArithCirc R (n * n + fermVnpWitnessLen n) :=
  .var (Fin.natAdd (n * n) (idxL i a))

/-- Variable leaf referencing witness bit `D_{i, r}`. -/
def varD {R : Type} {n : ℕ} (i r : Fin n) : ArithCirc R (n * n + fermVnpWitnessLen n) :=
  .var (Fin.natAdd (n * n) (idxD i r))

/-- Variable leaf referencing witness bit `R_i`. -/
def varR {R : Type} {n : ℕ} (i : Fin n) : ArithCirc R (n * n + fermVnpWitnessLen n) :=
  .var (Fin.natAdd (n * n) (idxR i))

/-- Edge consistency formula `EdgeOK(i, j)` enforcing leader preservation and distance increment
whenever `P_{i, j} = 1`, characteristic-free and `{0, 1}`-valued on one-hot rows. -/
def edgeOkCirc {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    ArithCirc R (n * n + fermVnpWitnessLen n) :=
  let leaderEq := circSumList ((List.finRange n).map fun a => .mul (varL i a) (varL j a))
  let distInc := circSumList ((List.finRange (n - 1)).map fun r =>
    .mul (varD i ⟨r.val, by omega⟩) (varD j ⟨r.val + 1, by omega⟩))
  let stepOk := .add (varR j) (.mul (circNot (varR j)) distInc)
  .add (circNot (varP i j)) (.mul (varP i j) (.mul leaderEq stepOk))

/-- Complete characteristic-free `(P, L, D, R)` VNP verifier arithmetic formula for `Ferm_k` of
size `O(n^3)` and degree `O(n^2)` over any commutative ring `R`. -/
def fermVnpVerifierCirc {R : Type} [CommRing R] (k : R) (n : ℕ) :
    ArithCirc R (n * n + fermVnpWitnessLen n) :=
  let oneHotP_rows := circProdList ((List.finRange n).map fun i => circOneHot (fun j => varP i j))
  let oneHotP_cols := circProdList ((List.finRange n).map fun j => circOneHot (fun i => varP i j))
  let oneHotL_rows := circProdList ((List.finRange n).map fun i => circOneHot (fun a => varL i a))
  let oneHotD_rows := circProdList ((List.finRange n).map fun i => circOneHot (fun r => varD i r))
  let leaderBound := circProdList ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun a => decide (i < a))).map fun a => circNot (varL i a))
  let rootChecks := circProdList ((List.finRange n).map fun i =>
    .mul (circEqBool (varR i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
         (circEqBool (varR i) (varL i i)))
  let edgeChecks := circProdList ((List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => edgeOkCirc i j)
  let validIndicator :=
    .mul (.mul (.mul oneHotP_rows oneHotP_cols) (.mul oneHotL_rows oneHotD_rows))
         (.mul (.mul leaderBound rootChecks) edgeChecks)
  let cycleWeight := circProdList ((List.finRange n).map fun i =>
    .add (.const 1) (.mul (.const (-k - 1)) (varR i)))
  let edgeWeight := circProdList ((List.finRange n).map fun i =>
    circSumList ((List.finRange n).map fun j => .mul (varP i j) (varX i j)))
  .mul (.const ((-1 : R) ^ n)) (.mul validIndicator (.mul cycleWeight edgeWeight))

/-- Explicit polynomial size bound `36 * n ^ 3 + 50 * n ^ 2 + 52 * n + 30` for
`fermVnpVerifierCirc`. -/
def fermVnpSizeBound (n : ℕ) : ℕ := 36 * n ^ 3 + 50 * n ^ 2 + 52 * n + 30

/-- Explicit polynomial degree bound `11 * n ^ 2 + 12 * n` for `fermVnpVerifierCirc`. -/
def fermVnpDegBound (n : ℕ) : ℕ := 11 * n ^ 2 + 12 * n

private theorem size_edgeOkCirc_le {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    (edgeOkCirc (R := R) i j).size ≤ 8 * n + 20 := by
  unfold edgeOkCirc
  have hs1 := size_circSumList_le ((List.finRange n).map fun a =>
    ArithCirc.mul (varL (R := R) i a) (varL j a))
  have hm1 := list_sum_map_le ((List.finRange n).map fun a =>
    ArithCirc.mul (varL (R := R) i a) (varL j a)) ArithCirc.size 3 (by
    intro c hc; rw [List.mem_map] at hc; obtain ⟨a, _, rfl⟩ := hc
    simp [ArithCirc.size, varL])
  have hs2 := size_circSumList_le ((List.finRange (n - 1)).map fun r =>
    ArithCirc.mul (varD (R := R) i ⟨r.val, by omega⟩) (varD j ⟨r.val + 1, by omega⟩))
  have hm2 := list_sum_map_le ((List.finRange (n - 1)).map fun r =>
    ArithCirc.mul (varD (R := R) i ⟨r.val, by omega⟩) (varD j ⟨r.val + 1, by omega⟩))
    ArithCirc.size 3 (by
    intro c hc; rw [List.mem_map] at hc; obtain ⟨r, _, rfl⟩ := hc
    simp [ArithCirc.size, varD])
  simp only [List.length_map, List.length_finRange] at hs1 hm1 hs2 hm2
  simp only [ArithCirc.size, size_circNot, varP, varR]
  omega

private theorem degree_edgeOkCirc_le {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    (edgeOkCirc (R := R) i j).degree ≤ 6 := by
  unfold edgeOkCirc
  have hd1 : (circSumList ((List.finRange n).map fun a =>
      ArithCirc.mul (varL (R := R) i a) (varL j a))).degree ≤ 2 := by
    apply degree_circSumList_le
    intro c hc; rw [List.mem_map] at hc; obtain ⟨a, _, rfl⟩ := hc
    simp [ArithCirc.degree, varL]
  have hd2 : (circSumList ((List.finRange (n - 1)).map fun r =>
      ArithCirc.mul (varD (R := R) i ⟨r.val, by omega⟩) (varD j ⟨r.val + 1, by omega⟩))).degree ≤ 2 := by
    apply degree_circSumList_le
    intro c hc; rw [List.mem_map] at hc; obtain ⟨r, _, rfl⟩ := hc
    simp [ArithCirc.degree, varD]
  simp only [ArithCirc.degree, degree_circNot, varP, varR]
  omega

/-- Exact cubic size bound `(fermVnpVerifierCirc k n).size ≤ fermVnpSizeBound n`. -/
theorem size_fermVnpVerifierCirc_le {R : Type} [CommRing R] (k : R) (n : ℕ) :
    (fermVnpVerifierCirc k n).size ≤ fermVnpSizeBound n := by
  unfold fermVnpVerifierCirc fermVnpSizeBound
  have hOH : ∀ (f : Fin n → Fin n → ArithCirc R (n * n + fermVnpWitnessLen n)),
      (∀ i j, (f i j).size = 1) →
      (circProdList ((List.finRange n).map fun i => circOneHot (fun j => f i j))).size ≤
        6 * n ^ 3 + 4 * n ^ 2 + 2 * n + 1 := by
    intro f hf
    have hp := size_circProdList_le ((List.finRange n).map fun i => circOneHot (fun j => f i j))
    have hm := list_sum_map_le ((List.finRange n).map fun i => circOneHot (fun j => f i j))
      ArithCirc.size (6 * n * n + 4 * n + 1) (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      exact size_circOneHot_var_le _ (fun j => hf i j))
    simp only [List.length_map, List.length_finRange] at hp hm
    have hexp : n * (6 * n * n + 4 * n + 1) + n + 1 = 6 * n ^ 3 + 4 * n ^ 2 + 2 * n + 1 := by ring
    omega
  have hP1 := hOH (fun i j => varP i j) (fun _ _ => rfl)
  have hP2 := hOH (fun j i => varP i j) (fun _ _ => rfl)
  have hL1 := hOH (fun i a => varL i a) (fun _ _ => rfl)
  have hD1 := hOH (fun i r => varD i r) (fun _ _ => rfl)
  -- Leader bound `a > i`.
  set lbList := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun a => decide (i < a))).map fun a => circNot (varL (R := R) i a)
  have hlb_len : lbList.length ≤ n * n := by
    have h1 : lbList.length = ((List.finRange n).map fun i =>
        (((List.finRange n).filter (fun a => decide (i < a))).map
          fun a => circNot (varL (R := R) i a)).length).sum := by
      simp [lbList, List.length_flatMap]
    rw [h1]
    have h2 := list_sum_map_le (List.finRange n)
      (fun i => (((List.finRange n).filter (fun a => decide (i < a))).map
        fun a => circNot (varL (R := R) i a)).length) n (by
      intro i _
      simp only [List.length_map]
      simpa using List.length_filter_le (fun a : Fin n => decide (i < a)) (List.finRange n))
    simpa using h2
  have hlb_sz : (circProdList lbList).size ≤ 6 * n ^ 2 + 1 := by
    have hp := size_circProdList_le lbList
    have hm := list_sum_map_le lbList ArithCirc.size 5 (by
      intro c hc
      simp only [lbList, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨_, _, _, _, rfl⟩ := hc
      simp [varL, ArithCirc.size])
    have h6 : lbList.length * 5 + lbList.length + 1 ≤ 6 * n ^ 2 + 1 := by
      have : n * n = n ^ 2 := by ring
      omega
    omega
  -- Root checks.
  have hrc_sz : (circProdList ((List.finRange n).map fun i =>
      ArithCirc.mul (circEqBool (varR (R := R) i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
        (circEqBool (varR i) (varL i i)))).size ≤ 32 * n + 1 := by
    have hp := size_circProdList_le ((List.finRange n).map fun i =>
      ArithCirc.mul (circEqBool (varR (R := R) i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
        (circEqBool (varR i) (varL i i)))
    have hm := list_sum_map_le ((List.finRange n).map fun i =>
      ArithCirc.mul (circEqBool (varR (R := R) i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
        (circEqBool (varR i) (varL i i))) ArithCirc.size 31 (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      simp [ArithCirc.size, circEqBool, varR, varD, varL])
    simp only [List.length_map, List.length_finRange] at hp hm
    omega
  -- Edge checks.
  set ecList := (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => edgeOkCirc (R := R) i j
  have hec_len : ecList.length = n * n := by
    simp [ecList, List.length_flatMap]
  have hec_sz : (circProdList ecList).size ≤ 8 * n ^ 3 + 21 * n ^ 2 + 1 := by
    have hp := size_circProdList_le ecList
    have hm := list_sum_map_le ecList ArithCirc.size (8 * n + 20) (by
      intro c hc
      simp only [ecList, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨i, _, j, _, rfl⟩ := hc
      exact size_edgeOkCirc_le i j)
    rw [hec_len] at hp hm
    have hexp : n * n * (8 * n + 20) + n * n + 1 = 8 * n ^ 3 + 21 * n ^ 2 + 1 := by ring
    omega
  -- Cycle weight.
  have hcw_sz : (circProdList ((List.finRange n).map fun i =>
      ArithCirc.add (.const 1) (.mul (.const (-k - 1)) (varR i)))).size ≤ 6 * n + 1 := by
    have hp := size_circProdList_le ((List.finRange n).map fun i =>
      ArithCirc.add (.const 1) (.mul (.const (-k - 1)) (varR i)))
    have hm := list_sum_map_le ((List.finRange n).map fun i =>
      ArithCirc.add (.const 1) (.mul (.const (-k - 1)) (varR i))) ArithCirc.size 5 (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      simp [ArithCirc.size, varR])
    simp only [List.length_map, List.length_finRange] at hp hm
    omega
  -- Edge weight.
  have hew_sz : (circProdList ((List.finRange n).map fun i =>
      circSumList ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j)))).size ≤ 4 * n ^ 2 + 2 * n + 1 := by
    have hp := size_circProdList_le ((List.finRange n).map fun i =>
      circSumList ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j)))
    have hm := list_sum_map_le ((List.finRange n).map fun i =>
      circSumList ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j))) ArithCirc.size (4 * n + 1) (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      have hs := size_circSumList_le ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j))
      have hmi := list_sum_map_le ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j)) ArithCirc.size 3 (by
        intro d hd; rw [List.mem_map] at hd; obtain ⟨j, _, rfl⟩ := hd
        simp [ArithCirc.size, varP, varX])
      simp only [List.length_map, List.length_finRange] at hs hmi
      omega)
    simp only [List.length_map, List.length_finRange] at hp hm
    have hexp : n * (4 * n + 1) + n + 1 = 4 * n ^ 2 + 2 * n + 1 := by ring
    omega
  simp only [ArithCirc.size]
  omega

/-- Exact quadratic degree bound `(fermVnpVerifierCirc k n).degree ≤ fermVnpDegBound n`. -/
theorem degree_fermVnpVerifierCirc_le {R : Type} [CommRing R] (k : R) (n : ℕ) :
    (fermVnpVerifierCirc k n).degree ≤ fermVnpDegBound n := by
  unfold fermVnpVerifierCirc fermVnpDegBound
  have hOH : ∀ (f : Fin n → Fin n → ArithCirc R (n * n + fermVnpWitnessLen n)),
      (∀ i j, (f i j).degree = 1) →
      (circProdList ((List.finRange n).map fun i => circOneHot (fun j => f i j))).degree ≤
        n ^ 2 + n := by
    intro f hf
    have hp := degree_circProdList_le ((List.finRange n).map fun i => circOneHot (fun j => f i j))
    have hm := list_sum_map_le ((List.finRange n).map fun i => circOneHot (fun j => f i j))
      ArithCirc.degree (n + 1) (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      exact degree_circOneHot_var_le _ (fun j => hf i j))
    simp only [List.length_map, List.length_finRange] at hm
    have hexp : n * (n + 1) = n ^ 2 + n := by ring
    omega
  have hP1 := hOH (fun i j => varP i j) (fun _ _ => rfl)
  have hP2 := hOH (fun j i => varP i j) (fun _ _ => rfl)
  have hL1 := hOH (fun i a => varL i a) (fun _ _ => rfl)
  have hD1 := hOH (fun i r => varD i r) (fun _ _ => rfl)
  set lbList := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun a => decide (i < a))).map fun a => circNot (varL (R := R) i a)
  have hlb_len : lbList.length ≤ n * n := by
    have h1 : lbList.length = ((List.finRange n).map fun i =>
        (((List.finRange n).filter (fun a => decide (i < a))).map
          fun a => circNot (varL (R := R) i a)).length).sum := by
      simp [lbList, List.length_flatMap]
    rw [h1]
    have h2 := list_sum_map_le (List.finRange n)
      (fun i => (((List.finRange n).filter (fun a => decide (i < a))).map
        fun a => circNot (varL (R := R) i a)).length) n (by
      intro i _
      simp only [List.length_map]
      simpa using List.length_filter_le (fun a : Fin n => decide (i < a)) (List.finRange n))
    simpa using h2
  have hlb_deg : (circProdList lbList).degree ≤ n ^ 2 := by
    have hp := degree_circProdList_le lbList
    have hm := list_sum_map_le lbList ArithCirc.degree 1 (by
      intro c hc
      simp only [lbList, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨_, _, _, _, rfl⟩ := hc
      simp [varL, ArithCirc.degree])
    have : n * n = n ^ 2 := by ring
    omega
  have hrc_deg : (circProdList ((List.finRange n).map fun i =>
      ArithCirc.mul (circEqBool (varR (R := R) i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
        (circEqBool (varR i) (varL i i)))).degree ≤ 4 * n := by
    have hp := degree_circProdList_le ((List.finRange n).map fun i =>
      ArithCirc.mul (circEqBool (varR (R := R) i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
        (circEqBool (varR i) (varL i i)))
    have hm := list_sum_map_le ((List.finRange n).map fun i =>
      ArithCirc.mul (circEqBool (varR (R := R) i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
        (circEqBool (varR i) (varL i i))) ArithCirc.degree 4 (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      simp [ArithCirc.degree, circEqBool, varR, varD, varL])
    simp only [List.length_map, List.length_finRange] at hm
    omega
  set ecList := (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => edgeOkCirc (R := R) i j
  have hec_len : ecList.length = n * n := by simp [ecList, List.length_flatMap]
  have hec_deg : (circProdList ecList).degree ≤ 6 * n ^ 2 := by
    have hp := degree_circProdList_le ecList
    have hm := list_sum_map_le ecList ArithCirc.degree 6 (by
      intro c hc
      simp only [ecList, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨i, _, j, _, rfl⟩ := hc
      exact degree_edgeOkCirc_le i j)
    rw [hec_len] at hm
    have : n * n * 6 = 6 * n ^ 2 := by ring
    omega
  have hcw_deg : (circProdList ((List.finRange n).map fun i =>
      ArithCirc.add (.const 1) (.mul (.const (-k - 1)) (varR i)))).degree ≤ n := by
    have hp := degree_circProdList_le ((List.finRange n).map fun i =>
      ArithCirc.add (.const 1) (.mul (.const (-k - 1)) (varR i)))
    have hm := list_sum_map_le ((List.finRange n).map fun i =>
      ArithCirc.add (.const 1) (.mul (.const (-k - 1)) (varR i))) ArithCirc.degree 1 (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      simp [ArithCirc.degree, varR])
    simp only [List.length_map, List.length_finRange] at hm
    omega
  have hew_deg : (circProdList ((List.finRange n).map fun i =>
      circSumList ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j)))).degree ≤ 2 * n := by
    have hp := degree_circProdList_le ((List.finRange n).map fun i =>
      circSumList ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j)))
    have hm := list_sum_map_le ((List.finRange n).map fun i =>
      circSumList ((List.finRange n).map fun j =>
        ArithCirc.mul (varP (R := R) i j) (varX i j))) ArithCirc.degree 2 (by
      intro c hc; rw [List.mem_map] at hc; obtain ⟨i, _, rfl⟩ := hc
      apply degree_circSumList_le
      intro d hd; rw [List.mem_map] at hd; obtain ⟨j, _, rfl⟩ := hd
      simp [ArithCirc.degree, varP, varX])
    simp only [List.length_map, List.length_finRange] at hm
    omega
  simp only [ArithCirc.degree]
  omega

private theorem ite_one_pos {A : Type*} [Zero A] [One A] {p : Prop} [Decidable p] (h : p) :
    (if p then (1 : A) else 0) = 1 := by
  split_ifs; rfl

private theorem ite_one_neg {A : Type*} [Zero A] [One A] {p : Prop} [Decidable p] (h : ¬ p) :
    (if p then (1 : A) else 0) = 0 := by
  split_ifs; rfl

/-- Exact per-witness evaluation of `fermVnpVerifierCirc`: it vanishes whenever `decodePLDR e`
fails `ValidPLDR`, and equals `(-1)^n * (-k)^(numCycles π) * ∏ i, X_{i, π(i)}` on the unique
canonical witness of `π`. -/
theorem evalRing_fermVnpVerifierCirc {R : Type} [CommRing R] (k : R) (n : ℕ)
    (e : Fin (fermVnpWitnessLen n) → Bool) :
    let P := (decodePLDR e).1
    let L := (decodePLDR e).2.1
    let D := (decodePLDR e).2.2.1
    let Rv := (decodePLDR e).2.2.2
    (fermVnpVerifierCirc k n).evalRing MvPolynomial.C (vnpInputVec MvPolynomial.X e) =
      letI := Classical.dec (ValidPLDR n P L D Rv)
      if ValidPLDR n P L D Rv then
        (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
          (∏ i : Fin n, if Rv i then -MvPolynomial.C k else 1) *
          (∏ i : Fin n, ∑ j : Fin n,
            (if P i j then (1 : MvPolynomial (Fin (n * n)) R) else 0) *
              MvPolynomial.X (flatMatIdx i j))
      else 0 := by
  classical
  set P := (decodePLDR e).1
  set L := (decodePLDR e).2.1
  set D := (decodePLDR e).2.2.1
  set Rv := (decodePLDR e).2.2.2
  let x : Fin (n * n + fermVnpWitnessLen n) → MvPolynomial (Fin (n * n)) R :=
    vnpInputVec (MvPolynomial.X (R := R) (σ := Fin (n * n))) e
  let φ : R →+* MvPolynomial (Fin (n * n)) R := MvPolynomial.C
  have hvP : ∀ i j, (varP (R := R) i j).evalRing φ x = if P i j then 1 else 0 := fun i j => by
    simp only [varP, ArithCirc.evalRing, x, vnpInputVec_natAdd, P, decodePLDR]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hvL : ∀ i a, (varL (R := R) i a).evalRing φ x = if L i a then 1 else 0 := fun i a => by
    simp only [varL, ArithCirc.evalRing, x, vnpInputVec_natAdd, L, decodePLDR]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hvD : ∀ i r, (varD (R := R) i r).evalRing φ x = if D i r then 1 else 0 := fun i r => by
    simp only [varD, ArithCirc.evalRing, x, vnpInputVec_natAdd, D, decodePLDR]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hvR : ∀ i, (varR (R := R) i).evalRing φ x = if Rv i then 1 else 0 := fun i => by
    simp only [varR, ArithCirc.evalRing, x, vnpInputVec_natAdd, Rv, decodePLDR]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hvX : ∀ i j, (varX (R := R) i j).evalRing φ x = MvPolynomial.X (flatMatIdx i j) :=
    fun i j => by simp [varX, ArithCirc.evalRing, x]
  -- Evaluate helper list-product over `List.finRange n` as a `Finset.univ` product.
  have hprod_fin : ∀ (f : Fin n → ArithCirc R (n * n + fermVnpWitnessLen n)),
      (circProdList ((List.finRange n).map f)).evalRing φ x =
        ∏ i : Fin n, (f i).evalRing φ x := by
    intro f
    rw [evalRing_circProdList, List.map_map, ← Fin.prod_univ_def]
    rfl
  -- Evaluate boolean-indicator product: `∏ i, (if Q i then 1 else 0) = if ∀ i, Q i then 1 else 0`.
  have hprod_ite : ∀ (Q : Fin n → Prop) [DecidablePred Q] [Decidable (∀ i, Q i)],
      (∏ i : Fin n, if Q i then (1 : MvPolynomial (Fin (n * n)) R) else 0) =
        if ∀ i, Q i then 1 else 0 := by
    intro Q _ _
    by_cases hQ : ∀ i, Q i
    · rw [ite_one_pos hQ]
      exact Finset.prod_eq_one fun i _ => ite_one_pos (hQ i)
    · rw [ite_one_neg hQ]
      push Not at hQ
      obtain ⟨i₀, hi₀⟩ := hQ
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_one_neg hi₀)
  -- Evaluate the 7 conjuncts of `validIndicator`.
  have h1 : (circProdList ((List.finRange n).map fun i => circOneHot (fun j => varP i j))).evalRing φ x =
      if ∀ i, ∃! j, P i j = true then 1 else 0 := by
    rw [hprod_fin]
    have : ∀ i, (circOneHot (fun j => varP i j)).evalRing φ x =
        if ∃! j, P i j = true then 1 else 0 := fun i => evalRing_circOneHot_bool φ x _ _ (hvP i)
    simp_rw [this]
    exact hprod_ite _
  have h2 : (circProdList ((List.finRange n).map fun j => circOneHot (fun i => varP i j))).evalRing φ x =
      if ∀ j, ∃! i, P i j = true then 1 else 0 := by
    rw [hprod_fin]
    have : ∀ j, (circOneHot (fun i => varP i j)).evalRing φ x =
        if ∃! i, P i j = true then 1 else 0 := fun j => evalRing_circOneHot_bool φ x _ _ (fun i => hvP i j)
    simp_rw [this]
    exact hprod_ite _
  have h3 : (circProdList ((List.finRange n).map fun i => circOneHot (fun a => varL i a))).evalRing φ x =
      if ∀ i, ∃! a, L i a = true then 1 else 0 := by
    rw [hprod_fin]
    have : ∀ i, (circOneHot (fun a => varL i a)).evalRing φ x =
        if ∃! a, L i a = true then 1 else 0 := fun i => evalRing_circOneHot_bool φ x _ _ (hvL i)
    simp_rw [this]
    exact hprod_ite _
  have h4 : (circProdList ((List.finRange n).map fun i => circOneHot (fun r => varD i r))).evalRing φ x =
      if ∀ i, ∃! r, D i r = true then 1 else 0 := by
    rw [hprod_fin]
    have : ∀ i, (circOneHot (fun r => varD i r)).evalRing φ x =
        if ∃! r, D i r = true then 1 else 0 := fun i => evalRing_circOneHot_bool φ x _ _ (hvD i)
    simp_rw [this]
    exact hprod_ite _
  have h5 : (circProdList ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (fun a => decide (i < a))).map fun a => circNot (varL i a))).evalRing φ x =
      if ∀ i a : Fin n, i < a → L i a = false then 1 else 0 := by
    rw [evalRing_circProdList]
    by_cases hle : ∀ i a : Fin n, i < a → L i a = false
    · rw [ite_one_pos hle]
      apply List.prod_eq_one
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hc
      obtain ⟨i, a, hlt, rfl⟩ := hc
      simp [evalRing_circNot, hvL, hle i a hlt]
    · rw [ite_one_neg hle]
      push Not at hle
      obtain ⟨i, a, hlt, hne⟩ := hle
      have htrue : L i a = true := by cases hL : L i a <;> simp_all
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨circNot (varL i a), ?_, by simp [evalRing_circNot, hvL, htrue]⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨i, a, hlt, rfl⟩
  have h6 : (circProdList ((List.finRange n).map fun i =>
      ArithCirc.mul (circEqBool (varR i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
        (circEqBool (varR i) (varL i i)))).evalRing φ x =
      if (∀ i : Fin n, Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) ∧ (∀ i : Fin n, Rv i = L i i)
      then 1 else 0 := by
    rw [hprod_fin]
    have hterm : ∀ i : Fin n,
        (ArithCirc.mul (circEqBool (varR i) (varD i ⟨0, Nat.zero_lt_of_lt i.isLt⟩))
          (circEqBool (varR i) (varL i i))).evalRing φ x =
          if Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ∧ Rv i = L i i then 1 else 0 := by
      intro i
      simp only [ArithCirc.evalRing]
      rw [evalRing_circEqBool_bool φ x _ _ (Rv i) (D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) (hvR i) (hvD i _),
          evalRing_circEqBool_bool φ x _ _ (Rv i) (L i i) (hvR i) (hvL i i)]
      by_cases ha : Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ <;>
        by_cases hb : Rv i = L i i <;> simp [ha, hb]
    simp_rw [hterm]
    rw [hprod_ite (fun i : Fin n => Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ∧ Rv i = L i i)]
    by_cases h1' : ∀ i : Fin n, Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ∧ Rv i = L i i
    · rw [ite_one_pos h1', ite_one_pos ⟨fun i => (h1' i).1, fun i => (h1' i).2⟩]
    · have h2' : ¬ ((∀ i : Fin n, Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) ∧
          (∀ i : Fin n, Rv i = L i i)) := fun h => h1' (fun i => ⟨h.1 i, h.2 i⟩)
      rw [ite_one_neg h1', ite_one_neg h2']
  -- Evaluate `edgeOkCirc i j` assuming `L` and `D` rows are one-hot.
  have hedge_one : (∀ i, ∃! a, L i a = true) → (∀ i, ∃! r, D i r = true) →
      ∀ i j : Fin n, (edgeOkCirc (R := R) i j).evalRing φ x =
        if P i j = true →
          (∀ a, L i a = L j a) ∧
            (Rv j = false → ∃ r : Fin (n - 1),
              D i ⟨r.val, by omega⟩ = true ∧ D j ⟨r.val + 1, by omega⟩ = true)
        then 1 else 0 := by
    intro hLoh hDoh i j
    unfold edgeOkCirc
    simp only [ArithCirc.evalRing, evalRing_circNot, hvP i j, hvR j]
    cases hPij : P i j with
    | false => simp
    | true =>
        simp only [↓reduceIte, sub_self, zero_add, one_mul, true_implies]
        -- Evaluate `leaderEq`.
        have hleq : (circSumList ((List.finRange n).map fun a =>
            ArithCirc.mul (varL (R := R) i a) (varL j a))).evalRing φ x =
            if ∀ a, L i a = L j a then 1 else 0 := by
          rw [evalRing_circSumList, List.map_map, ← Fin.sum_univ_def]
          obtain ⟨ai, hai, hai_u⟩ := hLoh i
          obtain ⟨aj, haj, haj_u⟩ := hLoh j
          have hterm : ∀ a : Fin n,
              ((fun c => ArithCirc.evalRing φ x c) ∘ fun a =>
                ArithCirc.mul (varL (R := R) i a) (varL j a)) a =
                if a = ai ∧ a = aj then (1 : MvPolynomial (Fin (n * n)) R) else 0 := by
            intro a
            simp only [Function.comp_apply, ArithCirc.evalRing, hvL]
            have h1' : L i a = true ↔ a = ai := ⟨hai_u a, fun h => h ▸ hai⟩
            have h2' : L j a = true ↔ a = aj := ⟨haj_u a, fun h => h ▸ haj⟩
            by_cases ha1 : a = ai
            · by_cases ha2 : a = aj
              · rw [ite_one_pos (h1'.mpr ha1), ite_one_pos (h2'.mpr ha2),
                  ite_one_pos ⟨ha1, ha2⟩, mul_one]
              · rw [ite_one_pos (h1'.mpr ha1), ite_one_neg (fun h => ha2 (h2'.mp h)),
                  ite_one_neg (fun h => ha2 h.2), mul_zero]
            · rw [ite_one_neg (fun h => ha1 (h1'.mp h)), zero_mul, ite_one_neg (fun h => ha1 h.1)]
          simp_rw [hterm]
          by_cases heq : ai = aj
          · have hall : ∀ a, L i a = L j a := by
              intro a
              cases hLi : L i a <;> cases hLj : L j a
              · rfl
              · have := (haj_u a hLj).trans heq.symm
                subst this; rw [hai] at hLi; cases hLi
              · have := (hai_u a hLi).trans heq
                subst this; rw [haj] at hLj; cases hLj
              · rfl
            rw [ite_one_pos hall, Finset.sum_eq_single ai]
            · exact ite_one_pos ⟨rfl, heq⟩
            · intro a _ hne; exact ite_one_neg (fun h => hne h.1)
            · intro hm; exact absurd (Finset.mem_univ ai) hm
          · have hnot : ¬ ∀ a, L i a = L j a := by
              intro hall
              have := hall ai
              rw [hai] at this
              exact heq (haj_u ai this.symm)
            rw [ite_one_neg hnot]
            refine Finset.sum_eq_zero fun a _ => ?_
            exact ite_one_neg (fun h => heq (h.1.symm.trans h.2))
        -- Evaluate `distInc`.
        have hdinc : (circSumList ((List.finRange (n - 1)).map fun r =>
            ArithCirc.mul (varD (R := R) i ⟨r.val, by omega⟩) (varD j ⟨r.val + 1, by omega⟩))).evalRing φ x =
            if ∃ r : Fin (n - 1),
              D i ⟨r.val, by omega⟩ = true ∧ D j ⟨r.val + 1, by omega⟩ = true
            then 1 else 0 := by
          rw [evalRing_circSumList, List.map_map, ← Fin.sum_univ_def]
          obtain ⟨ri, hri, hri_u⟩ := hDoh i
          obtain ⟨rj, hrj, hrj_u⟩ := hDoh j
          have hterm : ∀ r : Fin (n - 1),
              ((fun c => ArithCirc.evalRing φ x c) ∘ fun r =>
                ArithCirc.mul (varD (R := R) i ⟨r.val, by omega⟩) (varD j ⟨r.val + 1, by omega⟩)) r =
                if r.val = ri.val ∧ r.val + 1 = rj.val then (1 : MvPolynomial (Fin (n * n)) R) else 0 := by
            intro r
            simp only [Function.comp_apply, ArithCirc.evalRing, hvD]
            have h1' : D i ⟨r.val, by omega⟩ = true ↔ r.val = ri.val :=
              ⟨fun h => congrArg Fin.val (hri_u _ h), fun h => by
                have : (⟨r.val, by omega⟩ : Fin n) = ri := Fin.ext h
                rw [this]; exact hri⟩
            have h2' : D j ⟨r.val + 1, by omega⟩ = true ↔ r.val + 1 = rj.val :=
              ⟨fun h => congrArg Fin.val (hrj_u _ h), fun h => by
                have : (⟨r.val + 1, by omega⟩ : Fin n) = rj := Fin.ext h
                rw [this]; exact hrj⟩
            by_cases hr1 : r.val = ri.val
            · by_cases hr2 : r.val + 1 = rj.val
              · rw [ite_one_pos (h1'.mpr hr1), ite_one_pos (h2'.mpr hr2),
                  ite_one_pos ⟨hr1, hr2⟩, mul_one]
              · rw [ite_one_pos (h1'.mpr hr1), ite_one_neg (fun h => hr2 (h2'.mp h)),
                  ite_one_neg (fun h => hr2 h.2), mul_zero]
            · rw [ite_one_neg (fun h => hr1 (h1'.mp h)), zero_mul, ite_one_neg (fun h => hr1 h.1)]
          simp_rw [hterm]
          by_cases hex : ∃ r : Fin (n - 1),
              D i ⟨r.val, by omega⟩ = true ∧ D j ⟨r.val + 1, by omega⟩ = true
          · rw [ite_one_pos hex]
            obtain ⟨r₀, hr₀1, hr₀2⟩ := hex
            have hr0i : r₀.val = ri.val := congrArg Fin.val (hri_u _ hr₀1)
            have hr0j : r₀.val + 1 = rj.val := congrArg Fin.val (hrj_u _ hr₀2)
            rw [Finset.sum_eq_single r₀]
            · exact ite_one_pos ⟨hr0i, hr0j⟩
            · intro r _ hne
              exact ite_one_neg (fun h => hne (Fin.ext (h.1.trans hr0i.symm)))
            · intro hm; exact absurd (Finset.mem_univ r₀) hm
          · rw [ite_one_neg hex]
            refine Finset.sum_eq_zero fun r _ => ?_
            refine ite_one_neg (fun hcond => hex ⟨r, ?_, ?_⟩)
            · have : (⟨r.val, by omega⟩ : Fin n) = ri := Fin.ext hcond.1
              rw [this]; exact hri
            · have : (⟨r.val + 1, by omega⟩ : Fin n) = rj := Fin.ext hcond.2
              rw [this]; exact hrj
        rw [hleq, hdinc]
        cases hRj : Rv j with
        | true =>
            by_cases hall : ∀ a, L i a = L j a <;> simp [hall]
        | false =>
            by_cases hall : ∀ a, L i a = L j a <;>
              by_cases hex : ∃ r : Fin (n - 1),
                D i ⟨r.val, by omega⟩ = true ∧ D j ⟨r.val + 1, by omega⟩ = true <;>
              simp [hall, hex]
  -- Evaluate `cycleWeight` and `edgeWeight`.
  have hcw : (circProdList ((List.finRange n).map fun i =>
      ArithCirc.add (.const 1) (.mul (.const (-k - 1)) (varR i)))).evalRing φ x =
      ∏ i : Fin n, if Rv i then -MvPolynomial.C k else 1 := by
    rw [hprod_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [ArithCirc.evalRing, hvR i, φ, map_sub, map_neg, map_one]
    cases Rv i <;> simp
  have hew : (circProdList ((List.finRange n).map fun i =>
      circSumList ((List.finRange n).map fun j =>
        ArithCirc.mul (varP i j) (varX i j)))).evalRing φ x =
      ∏ i : Fin n, ∑ j : Fin n,
        (if P i j then (1 : MvPolynomial (Fin (n * n)) R) else 0) * MvPolynomial.X (flatMatIdx i j) := by
    rw [hprod_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [evalRing_circSumList, List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ArithCirc.evalRing, hvP, hvX]
  -- Assemble all parts!
  unfold fermVnpVerifierCirc
  change ((ArithCirc.const ((-1 : R) ^ n)).mul _).evalRing φ x = _
  simp only [ArithCirc.evalRing, h1, h2, h3, h4, h5, h6, hcw, hew]
  have hconst : φ ((-1 : R) ^ n) = (-1 : MvPolynomial (Fin (n * n)) R) ^ n := by
    simp [φ, map_pow, map_neg, map_one]
  rw [hconst]
  by_cases hv : ValidPLDR n P L D Rv
  · have hec : (circProdList ((List.finRange n).flatMap fun i =>
        (List.finRange n).map fun j => edgeOkCirc (R := R) i j)).evalRing φ x = 1 := by
      rw [evalRing_circProdList]
      apply List.prod_eq_one
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
      obtain ⟨i, j, rfl⟩ := hc
      rw [hedge_one hv.rowL_oneHot hv.rowD_oneHot i j]
      exact ite_one_pos (fun hij => ⟨hv.edge_leader i j hij, hv.edge_dist i j hij⟩)
    rw [hec, ite_one_pos hv.rowP_oneHot, ite_one_pos hv.colP_oneHot, ite_one_pos hv.rowL_oneHot,
      ite_one_pos hv.rowD_oneHot, ite_one_pos hv.rowL_le,
      ite_one_pos ⟨hv.root_eq_dist0, hv.root_eq_selfL⟩]
    split_ifs
    ring
  · have hite_rhs : (if ValidPLDR n P L D Rv then
        (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
          (∏ i : Fin n, if Rv i then -MvPolynomial.C k else 1) *
          (∏ i : Fin n, ∑ j : Fin n,
            (if P i j then (1 : MvPolynomial (Fin (n * n)) R) else 0) *
              MvPolynomial.X (flatMatIdx i j))
      else 0) = 0 := by
      split_ifs; rfl
    rw [hite_rhs]
    by_cases h14 : (∀ i, ∃! j, P i j = true) ∧ (∀ j, ∃! i, P i j = true) ∧
        (∀ i, ∃! a, L i a = true) ∧ (∀ i, ∃! r, D i r = true) ∧
        (∀ i a : Fin n, i < a → L i a = false) ∧
        (∀ i : Fin n, Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) ∧
        (∀ i : Fin n, Rv i = L i i)
    · obtain ⟨hP1, hP2, hL1, hD1, hLle, hRd, hRl⟩ := h14
      have hec0 : (circProdList ((List.finRange n).flatMap fun i =>
          (List.finRange n).map fun j => edgeOkCirc (R := R) i j)).evalRing φ x = 0 := by
        have hnot_edge : ¬ (∀ i j : Fin n, P i j = true →
            (∀ a, L i a = L j a) ∧
              (Rv j = false → ∃ r : Fin (n - 1),
                D i ⟨r.val, by omega⟩ = true ∧ D j ⟨r.val + 1, by omega⟩ = true)) := by
          intro hall
          exact hv ⟨hP1, hP2, hL1, hLle, hD1, hRd, hRl,
            fun i j hij => (hall i j hij).1, fun i j hij => (hall i j hij).2⟩
        push Not at hnot_edge
        obtain ⟨i, j, hij, hfail⟩ := hnot_edge
        rw [evalRing_circProdList]
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨edgeOkCirc i j, ?_, ?_⟩
        · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨i, j, rfl⟩
        · rw [hedge_one hL1 hD1 i j]
          refine ite_one_neg fun h => ?_
          have ⟨hA, hB⟩ := h hij
          obtain ⟨hRf, hno⟩ := hfail hA
          obtain ⟨r, hr1, hr2⟩ := hB hRf
          exact hno r hr1 hr2
      rw [hec0]
      ring
    · -- At least one of the first 6 indicators is `0`.
      by_cases hP1 : ∀ i, ∃! j, P i j = true
      · by_cases hP2 : ∀ j, ∃! i, P i j = true
        · by_cases hL1 : ∀ i, ∃! a, L i a = true
          · by_cases hD1 : ∀ i, ∃! r, D i r = true
            · by_cases hLle : ∀ i a : Fin n, i < a → L i a = false
              · have hRfail : ¬ ((∀ i : Fin n, Rv i = D i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) ∧
                    (∀ i : Fin n, Rv i = L i i)) :=
                  fun h => h14 ⟨hP1, hP2, hL1, hD1, hLle, h.1, h.2⟩
                rw [ite_one_neg hRfail]; ring
              · rw [ite_one_neg hLle]; ring
            · rw [ite_one_neg hD1]; ring
          · rw [ite_one_neg hL1]; ring
        · rw [ite_one_neg hP2]; ring
      · rw [ite_one_neg hP1]; ring

/-- **Zero-Black-Box Characteristic-Free `Ferm_k ∈ VNP` Theorem:**
Over **every** commutative ring `R` (arbitrary characteristic, including `ℤ`, `ℚ`, `GF(2)`,
`GF(3)`, etc.), **every** parameter `k : R`, and **every** dimension `n : ℕ`,
`fermionantFlatPoly R k n` lies in `VNP` with witness length `3 n^2 + n`, arithmetic DAG size
`≤ 36 n^3 + 50 n^2 + 52 n + 30`, and syntactic degree `≤ 11 n^2 + 12 n`. -/
theorem fermionantFlatPoly_in_VNP (R : Type) [CommRing R] (k : R) (n : ℕ) :
    HasVNPWitness R (n * n) (fermionantFlatPoly R k n)
      (fermVnpWitnessLen n) (fermVnpSizeBound n) (fermVnpDegBound n) := by
  classical
  refine hasVNPWitness_of_arithCirc (fermVnpVerifierCirc k n)
    (size_fermVnpVerifierCirc_le k n) (degree_fermVnpVerifierCirc_le k n) ?_
  let isValid : (Fin (fermVnpWitnessLen n) → Bool) → Prop := fun e =>
    ValidPLDR n (decodePLDR e).1 (decodePLDR e).2.1 (decodePLDR e).2.2.1 (decodePLDR e).2.2.2
  -- Rewrite the hypercube sum using `evalRing_fermVnpVerifierCirc` and filter to valid witnesses.
  have hrew : (∑ e : Fin (fermVnpWitnessLen n) → Bool,
      (fermVnpVerifierCirc k n).evalRing MvPolynomial.C (vnpInputVec MvPolynomial.X e)) =
      ∑ e ∈ Finset.univ.filter isValid,
        (-1 : MvPolynomial (Fin (n * n)) R) ^ n *
          (∏ i : Fin n, if (decodePLDR e).2.2.2 i then -MvPolynomial.C k else 1) *
          (∏ i : Fin n, ∑ j : Fin n,
            (if (decodePLDR e).1 i j then (1 : MvPolynomial (Fin (n * n)) R) else 0) *
              MvPolynomial.X (flatMatIdx i j)) := by
    simp_rw [evalRing_fermVnpVerifierCirc]
    rw [Finset.sum_filter]
  rw [hrew]
  -- Biject `Finset.univ.filter isValid` with `Equiv.Perm (Fin n)` via `encodePLDR ∘ canon`.
  let enc : Equiv.Perm (Fin n) → (Fin (fermVnpWitnessLen n) → Bool) :=
    fun π => encodePLDR (canonP π) (canonL π) (canonD π) (canonR π)
  have henc_inj : Function.Injective enc := by
    intro π₁ π₂ h
    have hd := congrArg decodePLDR h
    simp only [enc, decodePLDR_encodePLDR] at hd
    have hP : canonP π₁ = canonP π₂ := congrArg Prod.fst hd
    apply Equiv.ext
    intro i
    have h1 := congrFun (congrFun hP i) (π₁ i)
    exact (by simpa [canonP] using h1.symm : π₂ i = π₁ i).symm
  have hfilt : Finset.univ.filter isValid = Finset.univ.image enc := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isValid, enc]
    constructor
    · intro hv
      obtain ⟨π, ⟨hP, hL, hD, hR⟩, _⟩ := validPLDR_unique hv
      refine ⟨π, ?_⟩
      rw [← hP, ← hL, ← hD, ← hR, encodePLDR_decodePLDR]
    · rintro ⟨π, rfl⟩
      simpa [decodePLDR_encodePLDR] using validPLDR_canon π
  rw [hfilt, Finset.sum_image (fun π₁ _ π₂ _ h => henc_inj h)]
  unfold fermionantFlatPoly fermionant rawFermionant
  simp only [Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [enc, decodePLDR_encodePLDR]
  rw [mul_assoc]
  congr 1
  congr 1
  · -- Product over `i` of `(if canonR π i then -C k else 1)` equals `(-C k)^(numCycles π)`.
    have hprodR : (∏ i : Fin n,
        if canonR π i then (-MvPolynomial.C k : MvPolynomial (Fin (n * n)) R) else 1) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n => cycleLeader π i = i),
          (-MvPolynomial.C k : MvPolynomial (Fin (n * n)) R) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [canonR]
    rw [hprodR, Finset.prod_const, card_cycleRoots_eq_numCycles π]
  · -- Product over `i` of `∑ j, (if canonP π i j then 1 else 0) * X_{i, j}` equals `∏ i, X_{i, π i}`.
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (π i)]
    · simp [canonP, genericFlatMatrix]
    · intro j _ hne
      have : ¬ π i = j := fun h => hne h.symm
      simp [canonP, this]
    · intro hm; exact absurd (Finset.mem_univ (π i)) hm

/-- **Negative Control (Necessity of Root-Leader Consistency):**
Without the root-leader constraint `R_i = L_{i, i}`, witness uniqueness already fails at `n = 2`
for the transposition `π = Equiv.swap 0 1`: two distinct `(L, D, R)` assignments satisfy all
remaining `ValidPLDR` conditions (assigning both vertices either root `0` or root `1` with
`ℓ = 0`). -/
theorem witness_nonunique_without_root_eq_selfL :
    let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let P : Fin 2 → Fin 2 → Bool := canonP π
    let L : Fin 2 → Fin 2 → Bool := fun _ a => decide (a = 0)
    let D₁ : Fin 2 → Fin 2 → Bool := fun i r => decide (r = i)
    let R₁ : Fin 2 → Bool := fun i => decide (i = 0)
    let D₂ : Fin 2 → Fin 2 → Bool := fun i r => decide (r = π i)
    let R₂ : Fin 2 → Bool := fun i => decide (i = 1)
    R₁ ≠ R₂ ∧
    (∀ i, R₁ i = D₁ i 0) ∧ (∀ i, R₂ i = D₂ i 0) ∧
    (∀ i j, P i j = true → ∀ a, L i a = L j a) ∧
    (∀ i j, P i j = true → R₁ j = false →
      ∃ r : Fin 1, D₁ i ⟨r.val, by omega⟩ = true ∧ D₁ j ⟨r.val + 1, by omega⟩ = true) ∧
    (∀ i j, P i j = true → R₂ j = false →
      ∃ r : Fin 1, D₂ i ⟨r.val, by omega⟩ = true ∧ D₂ j ⟨r.val + 1, by omega⟩ = true) := by
  refine ⟨fun h => by have := congrFun h 0; revert this; decide, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro i j hij hR
    refine ⟨0, ?_, ?_⟩ <;> revert i j hij hR <;> decide
  · intro i j hij hR
    refine ⟨0, ?_, ?_⟩ <;> revert i j hij hR <;> decide

end PNP.DeRugy13FermionantCore
